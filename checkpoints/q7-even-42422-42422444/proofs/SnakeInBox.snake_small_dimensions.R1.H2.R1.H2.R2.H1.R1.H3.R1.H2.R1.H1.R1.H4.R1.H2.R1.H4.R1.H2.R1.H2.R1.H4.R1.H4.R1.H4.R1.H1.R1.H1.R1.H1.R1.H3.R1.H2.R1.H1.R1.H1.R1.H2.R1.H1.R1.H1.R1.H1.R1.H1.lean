import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s43761 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954863182198259723) (lf 999917871512141912) (lf 90117)) (node (lf 90067113590792198824411146) (lf 16643981370) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1728595) (lf 8412724221582542372950) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 1130514570432561222) (lf 16712130791) (lf 16712130791))) (node (node (lf 1155211) (lf 868376) (lf 1155211) (lf 1155211)) (node (lf 1387137825643986964) (lf 819749694074175532) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526963769429) (lf 1103489670241091596) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211543) (lf 6272559594774731063308) (lf 3211543) (lf 3211543))) (node (node (lf 116558702747794) (lf 126450951569432) (lf 116558702747794) (lf 116558702747794)) (node (lf 1581121) (lf 1008923970718318644) (lf 1581121) (lf 1581121)) (node (lf 15504007363) (lf 134702523695130) (lf 15504007363) (lf 15504007363)) (node (lf 3375437) (lf 972859988789952534) (lf 3375437) (lf 3375437))) (node (node (lf 120956816359564) (lf 9150539909450900865052) (lf 120956816359564) (lf 120956816359564)) (node (lf 14564253833) (lf 123151745499194) (lf 14564253833) (lf 14564253833)) (node (lf 61030076833871) (lf 134701315129382) (lf 61030076833871) (lf 61030076833871)) (node (lf 3416479) (lf 972878685722574886) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1204359) (lf 112159514902604) (lf 1204359) (lf 1204359)) (node (lf 97318390292645) (lf 136353133035596) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531270608053633044) (lf 8855473106447699329120) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136905573990584) (lf 134705073340496) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 6346382602072256233604) (lf 125351036878872) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 100617327796375) (lf 1116987273641672748) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909840411) (lf 137998641659924) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326241) (lf 972854491231813644) (lf 3326241) (lf 3326241))) (node (node (lf 819742003734659206) (lf 136349911810076) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 13356277955) (lf 864791188308705334) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 16443179040) (lf 1892455) (lf 1892455)) (node (lf 3359063) (lf 7969885235038023893014) (lf 3359063) (lf 3359063))) (node (node (lf 1335331) (lf 1080949679992946716) (lf 1335331) (lf 1335331)) (node (lf 927853687049044106) (lf 136347495776314) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129856716849) (lf 1130522265135022122) (lf 62129856716849) (lf 62129856716849)) (node (lf 774704900767711243) (lf 999892582744703018) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 2483134469) (lf 131948912263179) (lf 2483134469) (lf 2483134469)) (node (lf 3288719399) (lf 15301640282) (lf 3288719399) (lf 3288719399)) (node (lf 52232641470535) (lf 1130493675550572552) (lf 52232641470535) (lf 52232641470535)) (node (lf 3252619) (lf 5534689829625983565832) (lf 3252619) (lf 3252619))) (node (node (lf 1695903) (lf 1116998268757737496) (lf 1695903) (lf 1695903)) (node (lf 4228341803) (lf 1080963973643681844) (lf 4228341803) (lf 4228341803)) (node (lf 6510338127) (lf 137998642053140) (lf 6510338127) (lf 6510338127)) (node (lf 3178801) (lf 101164465848332) (lf 3178801) (lf 3178801))) (node (node (lf 10330573015638421438472) (lf 1008892084880834588) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 13758931139) (lf 8486421108292781178934) (lf 13758931139) (lf 13758931139)) (node (lf 1108012517094375590) (lf 1103473179177041956) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490145) (lf 90166933094432) (lf 3490145) (lf 3490145))) (node (node (lf 55528894275619) (lf 12885426228) (lf 55528894275619) (lf 55528894275619)) (node (lf 130305886822541) (lf 8855473088855513284672) (lf 130305886822541) (lf 130305886822541)) (node (lf 679987) (lf 134701986414640) (lf 679987) (lf 679987)) (node (lf 1105978) (lf 104465953521726) (lf 1105978) (lf 1105978)))) (node (node (node (lf 1122439) (lf 954848888546885656) (lf 1122439) (lf 1122439)) (node (lf 1369155863667154990) (lf 136354877866086) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 135804653068487) (lf 137997836943368) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195149) (lf 855785093397463048) (lf 3195149) (lf 3195149))) (node (node (lf 12013723795) (lf 1008923970718318616) (lf 12013723795) (lf 12013723795)) (node (lf 35738356244535) (lf 1080969471201902644) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287299617) (lf 134702523662358) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506497) (lf 765693307493105684) (lf 3506497) (lf 3506497))) (node (node (lf 1286173) (lf 85767947239452) (lf 1286173) (lf 1286173)) (node (lf 56630687883331) (lf 105560230330426) (lf 56630687883331) (lf 56630687883331)) (node (lf 16175177933) (lf 1103500666968145956) (lf 16175177933) (lf 16175177933)) (node (lf 3457393) (lf 828753601907441700) (lf 3457393) (lf 3457393))) (node (node (lf 1324114368627269666) (lf 12214550582) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 7449731143) (lf 1008922871206723668) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 16443179112) (lf 1728691) (lf 1728691)) (node (lf 94565113888779) (lf 122058139566174) (lf 94565113888779) (lf 94565113888779))))) (node (node (node (node (lf 155659) (lf 105557411708939) (lf 155659) (lf 155659)) (node (lf 94569476931722) (lf 123158187999296) (lf 94569476931722) (lf 94569476931722)) (node (lf 14430150867) (lf 8855464093750886432854) (lf 14430150867) (lf 14430150867)) (node (lf 16577781943) (lf 134703462809670) (lf 16577781943) (lf 16577781943))) (node (node (lf 1155085) (lf 94561892663320) (lf 1155085) (lf 1155085)) (node (lf 11437512780695877238806) (lf 963864884029112364) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12691792317210438565912) (lf 1130514566540247052) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3326231) (lf 7231790286609372577804) (lf 3326231) (lf 3326231))) (node (node (lf 1237015) (lf 100066027552796) (lf 1237015) (lf 1237015)) (node (lf 4362477601) (lf 125351037190196) (lf 4362477601) (lf 4362477601)) (node (lf 57731139264549) (lf 1130512368456482842) (lf 57731139264549) (lf 57731139264549)) (node (lf 3178833) (lf 738672809240461334) (lf 3178833) (lf 3178833))) (node (node (lf 12819095703) (lf 9150548916650155622428) (lf 12819095703) (lf 12819095703)) (node (lf 13289160840) (lf 136347495645242) (lf 13289160840) (lf 13289160840)) (node (lf 7449927759) (lf 134701315325990) (lf 7449927759) (lf 7449927759)) (node (lf 3441023) (lf 7453376409769309945894) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1335435) (lf 1008922871206674443) (lf 1335435) (lf 1335435)) (node (lf 130303739125925) (lf 125358553464916) (lf 130303739125925) (lf 130303739125925)) (node (lf 121510599237781) (lf 1117019159479009382) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007261) (lf 134706147213392) (lf 2007261) (lf 2007261))) (node (node (lf 7527046286980775231620) (lf 954863182198259736) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9076653869361651925158) (lf 8855473077860397006892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558295504352788506) (lf 1130496974890811412) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309861) (lf 738667311682322444) (lf 3309861) (lf 3309861))) (node (node (lf 7896026205551422750854) (lf 7822194192156302082076) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 13624729795) (lf 100061598400566) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 138001863180320) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227993) (lf 82470352060438) (lf 3227993) (lf 3227993))) (node (node (lf 2886000675) (lf 112161729380396) (lf 2886000675) (lf 2886000675)) (node (lf 113263322349706) (lf 918839884214009920) (lf 113263322349706) (lf 113263322349706)) (node (lf 1657386792661942320) (lf 1130534359763107882) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 954848892238331932) (lf 101166881767472) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 4630814725) (lf 123152416636939) (lf 4630814725) (lf 4630814725)) (node (lf 4228243499) (lf 16643981402) (lf 4228243499) (lf 4228243499)) (node (lf 103367511432038939215151126) (lf 1130500272620437512) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3449251) (lf 666607518621007880) (lf 3449251) (lf 3449251))) (node (node (lf 11879456905) (lf 1026932871938015256) (lf 11879456905) (lf 11879456905)) (node (lf 34638576050203) (lf 117653516009524) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025162959) (lf 134700107366420) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309873) (lf 1071933684510949388) (lf 3309873) (lf 3309873))) (node (node (lf 50031738724379) (lf 1080949679992504348) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907840311491) (lf 1008906378532306998) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500755045) (lf 1130500274499485732) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424613) (lf 12348882976) (lf 3424613) (lf 3424613))) (node (node (lf 10773348923200854310916) (lf 737332) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1062970472097464460) (lf 1008918473160212556) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007267) (lf 138001461477438) (lf 2007267) (lf 2007267)) (node (lf 14228217940) (lf 107764488405060) (lf 14228217940) (lf 14228217940)))) (node (node (node (lf 1122313) (lf 85769020735512) (lf 1122313) (lf 1122313)) (node (lf 132503030833297) (lf 819749693805723692) (lf 132503030833297) (lf 132503030833297)) (node (lf 8191327264458147414166) (lf 1130485979237498892) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3326221) (lf 1071957875511640072) (lf 3326221) (lf 3326221))) (node (node (lf 7748434236364146507923) (lf 1080981565829988376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362592311) (lf 1008918473160097844) (lf 4362592311) (lf 4362592311)) (node (lf 123709958095064) (lf 1130514567211335702) (lf 123709958095064) (lf 123709958095064)) (node (lf 3227973) (lf 999900282278887444) (lf 3227973) (lf 3227973))) (node (node (lf 15944730714125) (lf 1116978477548388380) (lf 15944730714125) (lf 15944730714125)) (node (lf 1468229559387799623) (lf 112156226453562) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 15906480301) (lf 134701181108260) (lf 15906480301) (lf 15906480301)) (node (lf 3424627) (lf 792723701350400036) (lf 3424627) (lf 3424627))) (node (node (lf 127005875298467) (lf 12214681654) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040714443) (lf 9150593983432754987092) (lf 16040714443) (lf 16040714443)) (node (lf 2007253) (lf 1130514569895690302) (lf 2007253) (lf 2007253)) (node (lf 9328607284) (lf 909835983359918150) (lf 9328607284) (lf 9328607284))))) (node (node (node (node (lf 548883) (lf 123154631229498) (lf 548883) (lf 548883)) (node (lf 1417261) (lf 131954281152576) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 123152416637018) (lf 14430134419) (lf 14430134419)) (node (lf 1693419988264484952) (lf 138002265931850) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 9887797121270128132100) (lf 1116987273641295896) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105015777091751) (lf 94565114003500) (lf 105015777091751) (lf 105015777091751)) (node (lf 136903762043093) (lf 1130525561656688652) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195163) (lf 7969660049559096819724) (lf 3195163) (lf 3195163))) (node (node (lf 1252030384833749010) (lf 116558702215196) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 106115624272048) (lf 1080987063388209204) (lf 106115624272048) (lf 106115624272048)) (node (lf 1603338648727339044) (lf 134700510019610) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3293521) (lf 7969786155846221561878) (lf 3293521) (lf 3293521))) (node (node (lf 35736342732825) (lf 1080949679992815644) (lf 35736342732825) (lf 35736342732825)) (node (lf 50032947060803) (lf 1080987063388209210) (lf 50032947060803) (lf 50032947060803)) (node (lf 16108085478) (lf 1130500274902138922) (lf 16108085478) (lf 16108085478)) (node (lf 1105944) (lf 1071947978161913894) (lf 1105944) (lf 1105944)))) (node (node (node (lf 1597603) (lf 1035945568885194763) (lf 1597603) (lf 1597603)) (node (lf 130304007577741) (lf 136353669906516) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002018649834406036) (lf 1103463281693196296) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 210014640652382) (lf 1103512765085892696) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1187979) (lf 6040272920) (lf 1187979) (lf 1187979)) (node (lf 9076653868811560468630) (lf 864791188308672564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304989) (lf 138001058529300) (lf 15101304989) (lf 15101304989)) (node (lf 3260711) (lf 828759097855049740) (lf 3260711) (lf 3260711))) (node (node (lf 18143619768329) (lf 774704904928591900) (lf 18143619768329) (lf 18143619768329)) (node (lf 8338874188302428700867) (lf 100062672142390) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127008828350631) (lf 16844980256) (lf 127008828350631) (lf 127008828350631)) (node (lf 3440987) (lf 999881587628425238) (lf 3440987) (lf 3440987))) (node (node (lf 15235063971) (lf 123156845821996) (lf 15235063971) (lf 15235063971)) (node (lf 42336231399437) (lf 963875879414054976) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507124990128) (lf 1103489672657010736) (lf 132507124990128) (lf 132507124990128)) (node (lf 85771235967004) (lf 8781623053369664536624) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 13221568645) (lf 1080989262411497483) (lf 13221568645) (lf 13221568645)) (node (lf 7449600047) (lf 131956428636256) (lf 7449600047) (lf 7449600047)) (node (lf 122610110881991) (lf 1130511267736879112) (lf 122610110881991) (lf 122610110881991)) (node (lf 3383707) (lf 675614717875765256) (lf 3383707) (lf 3383707))) (node (node (lf 1812111379) (lf 963886874261880856) (lf 1812111379) (lf 1812111379)) (node (lf 483357) (lf 126450682773556) (lf 483357) (lf 483357)) (node (lf 123160269340830) (lf 1130488178931875862) (lf 123160269340830) (lf 123160269340830)) (node (lf 3359031) (lf 675621314945531924) (lf 3359031) (lf 3359031))) (node (node (lf 10404369013426366930954) (lf 7527091322972686172188) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 15369674949) (lf 1035927976967716918) (lf 15369674949) (lf 15369674949)) (node (lf 1621361844068098150) (lf 1130507971080994852) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3457383) (lf 1071964470836232224) (lf 3457383) (lf 3457383))) (node (node (lf 125355869642914) (lf 868404) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436465227) (lf 9150611993433217990732) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 134703731900490) (lf 2023651) (lf 2023651)) (node (lf 15435874315) (lf 111063023091786) (lf 15435874315) (lf 15435874315)))) (node (node (node (lf 17716936713) (lf 426008) (lf 17716936713) (lf 17716936713)) (node (lf 131954281685136) (lf 954857684640104492) (lf 131954281685136) (lf 131954281685136)) (node (lf 9076798001593970114710) (lf 1130493675819008012) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260687) (lf 8191327221019652587528) (lf 3260687) (lf 3260687))) (node (node (lf 46732801155093) (lf 7114276888) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228309039) (lf 963886874261880884) (lf 4228309039) (lf 4228309039)) (node (lf 15101296856) (lf 134700241584150) (lf 15101296856) (lf 15101296856)) (node (lf 3227975) (lf 891794097059708948) (lf 3227975) (lf 3227975))) (node (node (lf 2214830093) (lf 8412634117704157593628) (lf 2214830093) (lf 2214830093)) (node (lf 15503777987) (lf 1080976068271767610) (lf 15503777987) (lf 15503777987)) (node (lf 62129856929871) (lf 1103478676869480486) (lf 62129856929871) (lf 62129856929871)) (node (lf 3408249) (lf 90166933454884) (lf 3408249) (lf 3408249))) (node (node (lf 126456052375686) (lf 14227767354) (lf 126456052375686) (lf 126456052375686)) (node (lf 1071978770998051014) (lf 1080980466318524500) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147479) (lf 134702925938750) (lf 8121147479) (lf 8121147479)) (node (lf 6040223755) (lf 1071965570348154950) (lf 6040223755) (lf 6040223755))))) (node (node (node (node (lf 1204357) (lf 7114014731) (lf 1204357) (lf 1204357)) (node (lf 3020251173) (lf 125358016593996) (lf 3020251173) (lf 3020251173)) (node (lf 46734814781461) (lf 126450951569498) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775325369) (lf 138002266128458) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 112711552868493) (lf 116553870114840) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802102669479) (lf 8265096202707324796972) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272277) (lf 1103464382010146836) (lf 15101272277) (lf 15101272277)) (node (lf 3178785) (lf 7969669056758351577100) (lf 3178785) (lf 3178785))) (node (node (lf 100615985488019) (lf 125354795368476) (lf 100615985488019) (lf 100615985488019)) (node (lf 1597507) (lf 1117019159478976564) (lf 1597507) (lf 1597507)) (node (lf 1099008066820260004) (lf 137999715434528) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3424597) (lf 1071957876451164182) (lf 3424597) (lf 3424597))) (node (node (lf 1297071879269613592) (lf 1008892085552283676) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 99739700883462732043010058) (lf 126450951569466) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040902862) (lf 1130511270018580522) (lf 16040902862) (lf 16040902862)) (node (lf 116557561364504) (lf 972878685991010346) (lf 116557561364504) (lf 116557561364504)))) (node (node (node (lf 1409359877) (lf 126452897726554) (lf 1409359877) (lf 1409359877)) (node (lf 1062946280693907596) (lf 126458199326806) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1761367) (lf 1130488177992351752) (lf 1761367) (lf 1761367)) (node (lf 3187075) (lf 1130534363252768862) (lf 3187075) (lf 3187075))) (node (node (lf 1302667) (lf 131948912001048) (lf 1302667) (lf 1302667)) (node (lf 136352328261814) (lf 100061598367796) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826911) (lf 1103490770289606676) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 909828289194442764) (lf 3195179) (lf 3195179))) (node (node (lf 48930482233365) (lf 918820090991247388) (lf 48930482233365) (lf 48930482233365)) (node (lf 11953868503918561476612) (lf 8412580088802280210486) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 135805189808295) (lf 138003608223776) (lf 135805189808295) (lf 135805189808295)) (node (lf 3318163) (lf 828753601236353050) (lf 3318163) (lf 3318163))) (node (node (lf 12013887651) (lf 131952938975276) (lf 12013887651) (lf 12013887651)) (node (lf 1495237412451287052) (lf 105560230543424) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974947) (lf 138000521101360) (lf 974947) (lf 974947)) (node (lf 1105972) (lf 909831590682116158) (lf 1105972) (lf 1105972)))) (node (node (node (lf 11074183301) (lf 774704900767711256) (lf 11074183301) (lf 11074183301)) (node (lf 62126769446957) (lf 131956697071716) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804250415255) (lf 137997836746760) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260681) (lf 8191093033839028895752) (lf 3260681) (lf 3260681))) (node (node (lf 10403094675) (lf 1035944469373550616) (lf 10403094675) (lf 10403094675)) (node (lf 434221) (lf 918839882200645684) (lf 434221) (lf 434221)) (node (lf 1843297) (lf 1130493676490096662) (lf 1843297) (lf 1843297)) (node (lf 3244351) (lf 972858889278324756) (lf 3244351) (lf 3244351))) (node (node (lf 711654513434574986) (lf 864776894657544220) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 117111747289221) (lf 963875879145439290) (lf 117111747289221) (lf 117111747289221)) (node (lf 1630363545429098538) (lf 1130512369127571492) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3457387) (lf 999917870841004064) (lf 3457387) (lf 3457387))) (node (node (lf 125355869642884) (lf 105565330604086) (lf 125355869642884) (lf 125355869642884)) (node (lf 5302214727) (lf 963886874530332756) (lf 5302214727) (lf 5302214727)) (node (lf 2056403) (lf 134704671424600) (lf 2056403) (lf 2056403)) (node (lf 94564040146955) (lf 12348883024) (lf 94564040146955) (lf 94564040146955)))) (node (node (node (lf 106507) (lf 737304) (lf 106507) (lf 106507)) (node (lf 3959873587) (lf 1026915279751774252) (lf 3959873587) (lf 3959873587)) (node (lf 48934106603545) (lf 1130500272888872972) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195157) (lf 5682263784414951669772) (lf 3195157) (lf 3195157))) (node (node (lf 117108525670547) (lf 1080987063388209176) (lf 117108525670547) (lf 117108525670547)) (node (lf 12886466742) (lf 116555346772020) (lf 12886466742) (lf 12886466742)) (node (lf 7181492323) (lf 1130493676758532122) (lf 7181492323) (lf 7181492323)) (node (lf 3162443) (lf 81370840432660) (lf 3162443) (lf 3162443))) (node (node (lf 86321998758028) (lf 8412670146501176623132) (lf 86321998758028) (lf 86321998758028)) (node (lf 127008023044291) (lf 1080980466318344250) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129856897071) (lf 1130507971215212582) (lf 62129856897071) (lf 62129856897071)) (node (lf 3506553) (lf 882806693175001126) (lf 3506553) (lf 3506553))) (node (node (lf 58827831877675) (lf 15301640250) (lf 58827831877675) (lf 58827831877675)) (node (lf 1513271052884099148) (lf 1035945568885227606) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 974903) (lf 134703328395332) (lf 974903) (lf 974903)) (node (lf 100059450884107) (lf 118754235842640) (lf 100059450884107) (lf 100059450884107)))))) (node (node (node (node (node (lf 155653) (lf 100064886997046) (lf 1071975465952804952) (lf 155653)) (node (lf 90068884478223274941366282) (lf 112163071557696) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839167571) (lf 1008923971389489238) (lf 5839167571) (lf 5839167571)) (node (lf 16712130775) (lf 134703462613062) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269899) (lf 16107044888) (lf 1269899) (lf 1269899)) (node (lf 1499191) (lf 864785690750566444) (lf 1499191) (lf 1499191)) (node (lf 53332287332377) (lf 1130511268005314572) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227927) (lf 6493920523659648335884) (lf 3227927) (lf 3227927))) (node (node (lf 116558232961156) (lf 1117024657037197336) (lf 116558232961156) (lf 116558232961156)) (node (lf 4362592305) (lf 1080981565829988404) (lf 4362592305) (lf 4362592305)) (node (lf 15504007331) (lf 138001058578458) (lf 15504007331) (lf 15504007331)) (node (lf 3391821) (lf 82470351667222) (lf 3391821) (lf 3391821))) (node (node (lf 10671579287) (lf 963856088204754972) (lf 10671579287) (lf 10671579287)) (node (lf 14564237449) (lf 126450683035706) (lf 14564237449) (lf 14564237449)) (node (lf 61030076833839) (lf 137999850012710) (lf 61030076833839) (lf 61030076833839)) (node (lf 3359103) (lf 999900283486847014) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1335431) (lf 1008918476045942860) (lf 1335431) (lf 1335431)) (node (lf 97318390292621) (lf 117661971955796) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522401300) (lf 1080987063388291168) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056429) (lf 138003608223824) (lf 2056429) (lf 2056429))) (node (node (lf 7526974222789667537028) (lf 126450682724376) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105015642742935) (lf 8486511174787770613804) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224275530) (lf 1103472078591655956) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178789) (lf 1071933684510359564) (lf 3178789) (lf 3178789))) (node (node (lf 963857191810515078) (lf 774704901304713244) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 13624713411) (lf 918834384642457654) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616135) (lf 16845832224) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424599) (lf 7969903249436533407766) (lf 3424599) (lf 3424599))) (node (node (lf 2617548835) (lf 11543150636) (lf 2617548835) (lf 2617548835)) (node (lf 927853687049044106) (lf 7896125303430559924288) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129454063665) (lf 1130525563669954602) (lf 62129454063665) (lf 62129454063665)) (node (lf 774704907143184412) (lf 1071950177185366058) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 4630618117) (lf 131950724382810) (lf 4630618117) (lf 4630618117)) (node (lf 4228259887) (lf 15435874394) (lf 4228259887) (lf 4228259887)) (node (lf 65427317907527) (lf 1130494775062216712) (lf 65427317907527) (lf 65427317907527)) (node (lf 3260675) (lf 666607513789169672) (lf 3260675) (lf 3260675))) (node (node (lf 927828394321723526) (lf 954875276826345496) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 4228341787) (lf 105557411708980) (lf 4228341787) (lf 4228341787)) (node (lf 6376087639) (lf 1103500665894404116) (lf 6376087639) (lf 6376087639)) (node (lf 3211569) (lf 7969876222341210996748) (lf 3211569) (lf 3211569))) (node (node (lf 1269787) (lf 1026906483658752028) (lf 1269787) (lf 1269787)) (node (lf 14295802051) (lf 963870381855916086) (lf 14295802051) (lf 14295802051)) (node (lf 1108016365720617126) (lf 1130494776941264932) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3514795) (lf 101166210138144) (lf 3514795) (lf 3514795))) (node (node (lf 55528894341157) (lf 13690830900) (lf 55528894341157) (lf 55528894341157)) (node (lf 1062970472097464516) (lf 1080969471202246720) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1666396739890462770) (lf 138000521297968) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 1138746) (lf 909834889216999492) (lf 1138746) (lf 1138746)))) (node (node (node (lf 1237127) (lf 1008892084880637976) (lf 1237127) (lf 1237127)) (node (lf 1369155863667154988) (lf 16107044970) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 122609976533143) (lf 1130534357481406472) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244301) (lf 972878683709308936) (lf 3244301) (lf 3244301))) (node (node (lf 14161207443) (lf 1026938369496236056) (lf 14161207443) (lf 14161207443)) (node (lf 35738356244527) (lf 1116998268757737524) (lf 35738356244527) (lf 35738356244527)) (node (lf 1585320401457315920) (lf 138001058545686) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3547567) (lf 909828289731313684) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236565) (lf 1008892084880883740) (lf 18143888236565) (lf 18143888236565)) (node (lf 1468220762757849154) (lf 1080969471201902650) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 16175177901) (lf 1130522264732368932) (lf 16175177901) (lf 16175177901)) (node (lf 3482023) (lf 7453250307880231714852) (lf 3482023) (lf 3482023))) (node (node (lf 1324114369164140578) (lf 123157516910646) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 7449862223) (lf 8412724220483030745172) (lf 7449862223) (lf 7449862223)) (node (lf 9224480056518695862450) (lf 138004682702958) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1080958476085461003) (lf 130854232637544) (lf 1080958476085461003) (lf 1080958476085461003))))) (node (node (node (node (lf 286731) (lf 112159514787898) (lf 286731) (lf 286731)) (node (lf 11544125578) (lf 125357211287616) (lf 11544125578) (lf 11544125578)) (node (lf 14295916739) (lf 9150666042126304673878) (lf 14295916739) (lf 14295916739)) (node (lf 16577650871) (lf 138001997692998) (lf 16577650871) (lf 16577650871))) (node (node (lf 42334217805837) (lf 954857684640038936) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015777091763) (lf 94564040261676) (lf 105015777091763) (lf 105015777091763)) (node (lf 12691900407449987481624) (lf 134699570298892) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3490073) (lf 7305577262904345001996) (lf 3490073) (lf 3490073))) (node (node (lf 30238247673875) (lf 10469457948) (lf 30238247673875) (lf 30238247673875)) (node (lf 1441187619047604256) (lf 131948912263220) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 55531981545509) (lf 1130514567479771162) (lf 55531981545509) (lf 55531981545509)) (node (lf 3211601) (lf 828753600967917590) (lf 3211601) (lf 3211601))) (node (node (lf 14966579351) (lf 1008892084881145884) (lf 14966579351) (lf 14966579351)) (node (lf 14497136776) (lf 1026943867054456890) (lf 14497136776) (lf 14497136776)) (node (lf 7449927727) (lf 137999850209318) (lf 7449927727) (lf 7449927727)) (node (lf 3473791) (lf 909818391173873702) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1597579) (lf 116555346771979) (lf 1597579) (lf 1597579)) (node (lf 130303739125901) (lf 126458065109076) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311307415701) (lf 9150666050922397696102) (lf 119311307415701) (lf 119311307415701)) (node (lf 1941725) (lf 138004682096720) (lf 1941725) (lf 1941725))) (node (node (lf 385035) (lf 105557411708952) (lf 385035) (lf 385035)) (node (lf 9076653869361651925142) (lf 1080958476085968940) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287405265141786) (lf 1103478675661520916) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162407) (lf 828753600296828940) (lf 3162407) (lf 3162407))) (node (node (lf 18143619768341) (lf 7895981168451274506268) (lf 18143619768341) (lf 18143619768341)) (node (lf 15235342531) (lf 1008906378532044854) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563847118798886) (lf 138001997414432) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342681) (lf 8191327228716233981974) (lf 3342681) (lf 3342681))) (node (node (lf 11208532131) (lf 116559775957036) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 8855355995265201438784) (lf 1679437) (lf 1679437)) (node (lf 1657386792259289136) (lf 134702523875376) (lf 1657386792259289136) (lf 1657386792259289136)) (node (lf 85771235835932) (lf 7969876242132420296752) (lf 85771235835932) (lf 85771235835932)))) (node (node (node (lf 9463472261) (lf 1080987063388209163) (lf 9463472261) (lf 9463472261)) (node (lf 7449468971) (lf 125359358771296) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215052822) (lf 134702523547656) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3482023) (lf 675614713043927048) (lf 3482023) (lf 3482023))) (node (node (lf 96766755176584) (lf 1035940071326973976) (lf 96766755176584) (lf 96766755176584)) (node (lf 532539) (lf 6040272948) (lf 532539) (lf 532539)) (node (lf 123710025162911) (lf 137998642249748) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326257) (lf 675621310113693716) (lf 3326257) (lf 3326257))) (node (node (lf 50031738707987) (lf 1116978477548339228) (lf 50031738707987) (lf 50031738707987)) (node (lf 125908377182403) (lf 1035927976699183158) (lf 125908377182403) (lf 125908377182403)) (node (lf 66528037642343) (lf 134702523777060) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457381) (lf 130854232637472) (lf 3457381) (lf 3457381))) (node (node (lf 125905692565667) (lf 15033172020) (lf 125905692565667) (lf 125905692565667)) (node (lf 8707854107422429315212) (lf 1117004865827717196) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007251) (lf 134703329247300) (lf 2007251) (lf 2007251)) (node (lf 1138778) (lf 972886383511928902) (lf 1138778) (lf 1138778)))) (node (node (node (lf 145137145552900) (lf 1080949679992307736) (lf 145137145552900) (lf 145137145552900)) (node (lf 132504104607889) (lf 94561892728876) (lf 132504104607889) (lf 132504104607889)) (node (lf 9076798002144061571222) (lf 1130488178260787212) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162383) (lf 882780300735184904) (lf 3162383) (lf 3162383))) (node (node (lf 1220629) (lf 1117010363385823256) (lf 1220629) (lf 1220629)) (node (lf 34638576148527) (lf 1026932871938015284) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709958095064) (lf 137998776270870) (lf 123709958095064) (lf 123709958095064)) (node (lf 3342661) (lf 101165002719252) (lf 3342661) (lf 3342661))) (node (node (lf 1946378253) (lf 864776896402423836) (lf 1946378253) (lf 1946378253)) (node (lf 12027736550504854511682) (lf 1026932871938015290) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1957999) (lf 1130534359360454692) (lf 1957999) (lf 1957999)) (node (lf 3506547) (lf 855785095276511268) (lf 3506547) (lf 3506547))) (node (node (lf 100066766635142) (lf 131953610063926) (lf 100066766635142) (lf 100066766635142)) (node (lf 14966972615) (lf 8855464092651374805076) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 138001460625470) (lf 2023543) (lf 2023543)) (node (lf 105557411659787) (lf 8781560015069509140550) (lf 105557411659787) (lf 105557411659787))))) (node (node (node (node (lf 548899) (lf 125351036928011) (lf 548899) (lf 548899)) (node (lf 26941055131685) (lf 136352327729216) (lf 26941055131685) (lf 26941055131685)) (node (lf 963886882651390098) (lf 1080987063388209242) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 206716307161192) (lf 1130522267282505802) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 9887797121271134789642) (lf 100059182432280) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 105015777091735) (lf 1080958476085575724) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272279) (lf 134699570495500) (lf 15101272279) (lf 15101272279)) (node (lf 3244315) (lf 8191020978444014092300) (lf 3244315) (lf 3244315))) (node (node (lf 1252047977019793426) (lf 117658213859356) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 12953567416) (lf 1080989262411497524) (lf 12953567416) (lf 12953567416)) (node (lf 1603338648727093284) (lf 137999044902938) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3342673) (lf 972878684648833046) (lf 3342673) (lf 3342673))) (node (node (lf 53328528777241) (lf 1116978477548650524) (lf 53328528777241) (lf 53328528777241)) (node (lf 58829979623499) (lf 125351439925306) (lf 58829979623499) (lf 58829979623499)) (node (lf 131957436235982) (lf 134702523826218) (lf 131957436235982) (lf 131957436235982)) (node (lf 196619) (lf 8781650069469870669862) (lf 196619) (lf 196619)))) (node (node (node (lf 7158066364012550996100) (lf 117654858416139) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 14362034262) (lf 130303739076749) (lf 130303739076749)) (node (lf 9002984002601856041108) (lf 1130484879457419272) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 210014640652350) (lf 1130534362850115672) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1187975) (lf 123151745237016) (lf 1187975) (lf 1187975)) (node (lf 136902151184567) (lf 918834384642424884) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832804045) (lf 1130507970007253012) (lf 14832804045) (lf 14832804045)) (node (lf 3309863) (lf 792710507210866700) (lf 3309863) (lf 3309863))) (node (node (lf 48930482233367) (lf 8855211860285916020764) (lf 48930482233367) (lf 48930482233367)) (node (lf 1613893) (lf 1080963973643714614) (lf 1613893) (lf 1613893)) (node (lf 135805726941383) (lf 134704670638112) (lf 135805726941383) (lf 135805726941383)) (node (lf 3473755) (lf 8781650060673777647638) (lf 3473755) (lf 3473755))) (node (node (lf 11476983971) (lf 125355869110316) (lf 11476983971) (lf 11476983971)) (node (lf 44535388872717) (lf 8855401031261475225664) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507124990128) (lf 1130512369932877872) (lf 132507124990128) (lf 132507124990128)) (node (lf 11543830572) (lf 999895881279586352) (lf 11543830572) (lf 11543830572)))) (node (node (node (lf 10000375941) (lf 131948912394251) (lf 10000375941) (lf 10000375941)) (node (lf 1450033) (lf 136354475212896) (lf 1450033) (lf 1450033)) (node (lf 122610110881943) (lf 1130512367248523272) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178761) (lf 101164196823048) (lf 3178761) (lf 3178761))) (node (node (lf 1812127763) (lf 116554273030168) (lf 1812127763) (lf 1812127763)) (node (lf 532533) (lf 7114014772) (lf 532533) (lf 532533)) (node (lf 123160269275294) (lf 134700240994326) (lf 123160269275294) (lf 123160269275294)) (node (lf 3408183) (lf 828747003763834900) (lf 3408183) (lf 3408183))) (node (node (lf 10404369013426299748362) (lf 8486322014807327686684) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 14295801989) (lf 8855473083357955145782) (lf 14295801989) (lf 14295801989)) (node (lf 61030076604459) (lf 1103489671851704356) (lf 61030076604459) (lf 61030076604459)) (node (lf 3309929) (lf 972888576092618784) (lf 3309929) (lf 3309929))) (node (node (lf 1026915284114751620) (lf 16107044916) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465223) (lf 8855473095452583051340) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 138002266783818) (lf 2023635) (lf 2023635)) (node (lf 16107044875) (lf 972888582535184458) (lf 16107044875) (lf 16107044875)))) (node (node (node (lf 9731907717) (lf 475160) (lf 9731907717) (lf 9731907717)) (node (lf 3691421747) (lf 963864884029063212) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 1130494775330652172) (lf 1777753) (lf 1777753)) (node (lf 3293455) (lf 8781623031379431981064) (lf 3293455) (lf 3293455))) (node (node (lf 46732801187861) (lf 1026943867054456856) (lf 46732801187861) (lf 46732801187861)) (node (lf 11732417495893935570990) (lf 1008922871206674484) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 1859683) (lf 137998776467478) (lf 1859683) (lf 1859683)) (node (lf 3260743) (lf 909808493958610964) (lf 3260743) (lf 3260743))) (node (node (lf 1946329101) (lf 8486421093999130017820) (lf 1946329101) (lf 1946329101)) (node (lf 14430101703) (lf 116554273030202) (lf 14430101703) (lf 14430101703)) (node (lf 62129856929839) (lf 1130500274633703462) (lf 62129856929839) (lf 62129856929839)) (node (lf 3424633) (lf 828755801064947750) (lf 3424633) (lf 3424633))) (node (node (lf 1035927981061849222) (lf 14362001466) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 62128917192783) (lf 9150666041026793046100) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147447) (lf 138001460822078) (lf 8121147447) (lf 8121147447)) (node (lf 125351036878859) (lf 972888577166475338) (lf 125351036878859) (lf 125351036878859))))) (node (node (node (node (lf 1335429) (lf 9329000506) (lf 1335429) (lf 1335429)) (node (lf 24741897609229) (lf 126457528238156) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972254741) (lf 1080990361923141722) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905708437720) (lf 1130534361910591562) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 112710479093893) (lf 117653515960344) (lf 112710479093893) (lf 112710479093893)) (node (lf 135802102669463) (lf 963864884297777196) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711885013) (lf 1130485979774369812) (lf 16711885013) (lf 16711885013)) (node (lf 3211553) (lf 828747003226963980) (lf 3211553) (lf 3211553))) (node (node (lf 118208171532435) (lf 126454307012636) (lf 118208171532435) (lf 118208171532435)) (node (lf 4765294659) (lf 131948912394292) (lf 4765294659) (lf 4765294659)) (node (lf 1099004218327990436) (lf 137999849668640) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3473749) (lf 7969849206241004863510) (lf 3473749) (lf 3473749))) (node (node (lf 1297089471455658008) (lf 1026906484061798428) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 99740291179273090748661770) (lf 1080990361923141690) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974385) (lf 1130512369530224682) (lf 1974385) (lf 1974385)) (node (lf 123151744958475) (lf 101166479114282) (lf 123151744958475) (lf 123151744958475)))) (node (node (node (lf 2483101701) (lf 126453166162010) (lf 2483101701) (lf 2483101701)) (node (lf 1062944631225090188) (lf 131955757547606) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232775721031) (lf 134699301470216) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195139) (lf 134706147213416) (lf 3195139) (lf 3195139))) (node (node (lf 1695883) (lf 136347495383064) (lf 1695883) (lf 1695883)) (node (lf 16644513974) (lf 1008906378532012084) (lf 16644513974) (lf 16644513974)) (node (lf 53332690034775) (lf 1130512368053829652) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244331) (lf 101164465651724) (lf 3244331) (lf 3244331))) (node (node (lf 48929945329673) (lf 954848888547082268) (lf 48929945329673) (lf 48929945329673)) (node (lf 11953940561512599404548) (lf 8486367065097252634678) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1108016365720846534) (lf 16442523680) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3375457) (lf 972878684917268506) (lf 3375457) (lf 3375457))) (node (node (lf 15235113123) (lf 136350985551916) (lf 15235113123) (lf 15235113123)) (node (lf 112713566560397) (lf 1080969471202115648) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 1103500667773452336) (lf 974931) (lf 974931)) (node (lf 425995) (lf 104465953325118) (lf 425995) (lf 425995)))) (node (node (node (lf 13221666949) (lf 85765396856856) (lf 13221666949) (lf 13221666949)) (node (lf 1369129474381430828) (lf 136354743648356) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 122609976631495) (lf 1130522262853320712) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293449) (lf 738665112659066888) (lf 3293449) (lf 3293449))) (node (node (lf 12013707411) (lf 1080980466318344216) (lf 12013707411) (lf 12013707411)) (node (lf 434205) (lf 954868679756480564) (lf 434205) (lf 434205)) (node (lf 53332690018385) (lf 1130494776001740822) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277119) (lf 81370840039444) (lf 3277119) (lf 3277119))) (node (node (lf 86871888846986) (lf 918820090991296540) (lf 86871888846986) (lf 86871888846986)) (node (lf 125908377182341) (lf 105559156588602) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630363545428901930) (lf 1130514568150859812) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3506539) (lf 118754235842592) (lf 3506539) (lf 3506539))) (node (node (lf 1368103) (lf 112162400469046) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 8265105231896812109908) (lf 6375989323) (lf 6375989323)) (node (lf 2056371) (lf 138003206307928) (lf 2056371) (lf 2056371)) (node (lf 94567328858156) (lf 999917876880851032) (lf 94567328858156) (lf 94567328858156)))) (node (node (node (lf 221195) (lf 15033171992) (lf 221195) (lf 221195)) (node (lf 12282388643) (lf 1035922479140732972) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769431) (lf 134702523580428) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227925) (lf 666609712812425228) (lf 3227925) (lf 3227925))) (node (node (lf 117108525670533) (lf 1117015860944044056) (lf 117108525670533) (lf 117108525670533)) (node (lf 12886466718) (lf 1080980466318344244) (lf 12886466718) (lf 12886466718)) (node (lf 15504023779) (lf 1130494776270176282) (lf 15504023779) (lf 15504023779)) (node (lf 3195211) (lf 8191327227616722354196) (lf 3195211) (lf 3195211))) (node (node (lf 120956816408724) (lf 8486457122796149047324) (lf 120956816408724) (lf 120956816408724)) (node (lf 8486466157489704943750) (lf 117653784674362) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211023) (lf 1130511269750145062) (lf 7584211023) (lf 7584211023)) (node (lf 3539321) (lf 891813892429758502) (lf 3539321) (lf 3539321))) (node (node (lf 32438747488291) (lf 15435874362) (lf 32438747488291) (lf 32438747488291)) (node (lf 12396716473473078771788) (lf 117654858448982) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 7986798679) (lf 1130525565414785092) (lf 7986798679) (lf 7986798679)) (node (lf 100064886734902) (lf 1071975465952673872) (lf 100064886734902) (lf 100064886734902)))))) (node (node (node (node (node (lf 286725) (lf 1008906378532012043) (lf 1071978764487688286) (lf 286725)) (node (lf 90068884532267570048622602) (lf 117660629778496) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107603027) (lf 8855446079352376918102) (lf 6107603027) (lf 6107603027)) (node (lf 16712130743) (lf 138001997496390) (lf 16712130743) (lf 16712130743))) (node (node (lf 1400971) (lf 16643981336) (lf 1400971) (lf 1400971)) (node (lf 34638307581975) (lf 918828887084318764) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865689) (lf 1130512367516958732) (lf 66526426865689) (lf 66526426865689)) (node (lf 3277079) (lf 828743704692031500) (lf 3277079) (lf 3277079))) (node (node (lf 954848892909928580) (lf 94568469331996) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362592289) (lf 1117010363385823284) (lf 4362592289) (lf 4362592289)) (node (lf 1035953273856082082) (lf 1130507970409906202) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457357) (lf 7969732112650693017622) (lf 3457357) (lf 3457357))) (node (node (lf 12819095707) (lf 8265105201110486532124) (lf 12819095707) (lf 12819095707)) (node (lf 14497136836) (lf 7114276922) (lf 14497136836) (lf 14497136836)) (node (lf 7449960527) (lf 1130522264866586662) (lf 7449960527) (lf 7449960527)) (node (lf 3383707) (lf 101166210678822) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597575) (lf 112157300195339) (lf 1597575) (lf 1597575)) (node (lf 130304007577771) (lf 14227816532) (lf 130304007577771) (lf 130304007577771)) (node (lf 119311307530389) (lf 9150666047623862812768) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056413) (lf 16442523728) (lf 2056413) (lf 2056413))) (node (node (lf 7527046280383705464964) (lf 131948911951896) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 135801968320663) (lf 9150593961442522431532) (lf 135801968320663) (lf 135801968320663)) (node (lf 1558297154224275482) (lf 1130493676355878932) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195173) (lf 6272631652368769122316) (lf 3195173) (lf 3195173))) (node (node (lf 963870385950048390) (lf 774704901707366428) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 14161584323) (lf 954863182198292534) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616103) (lf 138001460477984) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490135) (lf 909809595080851478) (lf 3490135) (lf 3490135))) (node (node (lf 2885984291) (lf 11543199788) (lf 2885984291) (lf 2885984291)) (node (lf 113263389532298) (lf 8265060184905422045248) (lf 113263389532298) (lf 113263389532298)) (node (lf 1657386792662138960) (lf 134701583761450) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 85771235524636) (lf 855785096081817648) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 2483200005) (lf 136347495645195) (lf 2483200005) (lf 2483200005)) (node (lf 7449485359) (lf 868442) (lf 7449485359) (lf 7449485359)) (node (lf 52232641372183) (lf 1130496974085505032) (lf 52232641372183) (lf 52232641372183)) (node (lf 3318163) (lf 828743704423596040) (lf 3318163) (lf 3318163))) (node (node (lf 9731940489) (lf 963882476215304216) (lf 9731940489) (lf 9731940489)) (node (lf 3959775259) (lf 112155286782004) (lf 3959775259) (lf 3959775259)) (node (lf 6376054863) (lf 1103503964429336596) (lf 6376054863) (lf 6376054863)) (node (lf 3244337) (lf 909804097522712588) (lf 3244337) (lf 3244337))) (node (node (lf 32437539397651) (lf 1035913683047710748) (lf 32437539397651) (lf 32437539397651)) (node (lf 15369543875) (lf 8265105215404137693238) (lf 15369543875) (lf 15369543875)) (node (lf 9076870067985174806694) (lf 1130496975964553252) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375461) (lf 118759604551712) (lf 3375461) (lf 3375461))) (node (node (lf 55528894275589) (lf 14227767348) (lf 55528894275589) (lf 55528894275589)) (node (lf 990904631520952460) (lf 8265096220299510841420) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023669) (lf 1130534360165761072) (lf 2023669) (lf 2023669)) (node (lf 13690830859) (lf 107764488208452) (lf 13690830859) (lf 13690830859)))) (node (node (node (lf 1368199) (lf 1026906483658555416) (lf 1368199) (lf 1368199)) (node (lf 106114751766673) (lf 16643981418) (lf 106114751766673) (lf 106114751766673)) (node (lf 135804653068439) (lf 1103463281961631756) (lf 135804653068439) (lf 135804653068439)) (node (lf 3260685) (lf 999900281473581064) (lf 3260685) (lf 3260685))) (node (node (lf 12013756563) (lf 1035945568885194776) (lf 12013756563) (lf 12013756563)) (node (lf 4362592315) (lf 954875276826345524) (lf 4362592315) (lf 4362592315)) (node (lf 1585320401457315872) (lf 1130507970141470742) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3178821) (lf 101165002522644) (lf 3178821) (lf 3178821))) (node (node (lf 18143888236557) (lf 85769020981276) (lf 18143888236557) (lf 18143888236557)) (node (lf 1468229558850871362) (lf 1116998268757737530) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 15906676941) (lf 1103503965503078436) (lf 15906676941) (lf 15906676941)) (node (lf 3359091) (lf 765702103586127908) (lf 3359091) (lf 3359091))) (node (node (lf 1324114369164197927) (lf 125356540198966) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 13893198023) (lf 8486511196778003169364) (lf 13893198023) (lf 13893198023)) (node (lf 2040053) (lf 1130511271360757822) (lf 2040053) (lf 2040053)) (node (lf 1116987273641295883) (lf 107759119499332) (lf 1116987273641295883) (lf 1116987273641295883))))) (node (node (node (node (lf 548875) (lf 6040272907) (lf 548875) (lf 548875)) (node (lf 94569476931722) (lf 126456722931776) (lf 94569476931722) (lf 94569476931722)) (node (lf 14295916691) (lf 1026943867054456922) (lf 14295916691) (lf 14295916691)) (node (lf 1117028512710705334) (lf 1130534361642156102) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 9887652997285959254020) (lf 963864884028997656) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 101717107957927) (lf 1008900880973905964) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622509781) (lf 137998105182220) (lf 123709622509781) (lf 123709622509781)) (node (lf 3522841) (lf 7453151215494289850380) (lf 3522841) (lf 3522841))) (node (node (lf 47832447000599) (lf 105563585773596) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115691389105) (lf 136347495645236) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731139018789) (lf 137999044706330) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244369) (lf 7969741119849947774998) (lf 3244369) (lf 3244369))) (node (node (lf 14966841503) (lf 1035913683048022044) (lf 14966841503) (lf 14966841503)) (node (lf 14497120392) (lf 1035951066443415610) (lf 14497120392) (lf 14497120392)) (node (lf 132507192058063) (lf 1130534359494672422) (lf 132507192058063) (lf 132507192058063)) (node (lf 3506559) (lf 8781559997477323096102) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1335443) (lf 1080980466318344203) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 14227947604) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510330671253) (lf 1117024657037197418) (lf 121510330671253) (lf 121510330671253)) (node (lf 137455329968348) (lf 1103503968992739416) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 647215) (lf 112155286781976) (lf 647215) (lf 647215)) (node (lf 9076626847213796245654) (lf 9150666019036560490540) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305045) (lf 1130500273425743892) (lf 15101305045) (lf 15101305045)) (node (lf 3211559) (lf 7453250294686092181516) (lf 3211559) (lf 3211559))) (node (node (lf 13745439023113) (lf 774704903854850076) (lf 13745439023113) (lf 13745439023113)) (node (lf 14161633475) (lf 1026920777309962294) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526599) (lf 138002265882656) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359067) (lf 972859989864153110) (lf 3359067) (lf 3359067))) (node (node (lf 11476967587) (lf 117659287601196) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921925) (lf 954868681233039424) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192107185) (lf 138001058758704) (lf 132507192107185) (lf 132507192107185)) (node (lf 1026906483658555403) (lf 972874282441506864) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 10000343173) (lf 1117015860944044043) (lf 10000343173) (lf 10000343173)) (node (lf 4228243495) (lf 126458870415456) (lf 4228243495) (lf 4228243495)) (node (lf 119311441748167) (lf 138001058430984) (lf 119311441748167) (lf 119311441748167)) (node (lf 3514795) (lf 828744803935240200) (lf 3514795) (lf 3514795))) (node (node (lf 1204243) (lf 112157300195352) (lf 1204243) (lf 1204243)) (node (lf 483381) (lf 123151745237044) (lf 483381) (lf 483381)) (node (lf 123160269340878) (lf 1103512760522489876) (lf 123160269340878) (lf 123160269340878)) (node (lf 3391797) (lf 828744804740546580) (lf 3391797) (lf 3391797))) (node (node (lf 10404224881745549475850) (lf 819740897981153308) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 14295867589) (lf 100062672404534) (lf 14295867589) (lf 14295867589)) (node (lf 66528037642341) (lf 138001058660388) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506533) (lf 972885277557686304) (lf 3506533) (lf 3506533))) (node (node (lf 125905692565637) (lf 15301640244) (lf 125905692565637) (lf 125905692565637)) (node (lf 1062970472097415308) (lf 8486529206778466173004) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007219) (lf 134703463465030) (lf 2007219) (lf 2007219)) (node (lf 15033171979) (lf 108864000032838) (lf 15033171979) (lf 15033171979)))) (node (node (node (lf 145137145552900) (lf 1116978477548142616) (lf 145137145552900) (lf 145137145552900)) (node (lf 105564995944592) (lf 864785690750517292) (lf 105564995944592) (lf 105564995944592)) (node (lf 9076770979996205891734) (lf 137998104789004) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211535) (lf 7969903241739952013320) (lf 3211535) (lf 3211535))) (node (node (lf 29139004497941) (lf 123151745499160) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228341815) (lf 1080976068271767604) (lf 4228341815) (lf 4228341815)) (node (lf 15101313244) (lf 1130522263792844822) (lf 15101313244) (lf 15101313244)) (node (lf 3162439) (lf 855765300040679444) (lf 3162439) (lf 3162439))) (node (node (lf 18143888187405) (lf 8855301932278463594524) (lf 18143888187405) (lf 18143888187405)) (node (lf 13893165251) (lf 1035940071326974010) (lf 13893165251) (lf 13893165251)) (node (lf 62129856929895) (lf 1103475378334548006) (lf 62129856929895) (lf 62129856929895)) (node (lf 3252619) (lf 999900283352629284) (lf 3252619) (lf 3252619))) (node (node (lf 126455045701766) (lf 12885426234) (lf 126455045701766) (lf 126455045701766)) (node (lf 16040714439) (lf 1035944469642133588) (lf 16040714439) (lf 16040714439)) (node (lf 991351) (lf 1130522266477199422) (lf 991351) (lf 991351)) (node (lf 116553870114827) (lf 108858631127110) (lf 116553870114827) (lf 116553870114827))))) (node (node (node (node (lf 9518817198302440800260) (lf 126452897726522) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 3288703019) (lf 117661435084876) (lf 3288703019) (lf 3288703019)) (node (lf 1744981) (lf 1117015860944044122) (lf 1744981) (lf 1744981)) (node (lf 206716307161176) (lf 1130525565817438282) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 95118293082253) (lf 3892740120) (lf 95118293082253) (lf 95118293082253)) (node (lf 135802505339063) (lf 8855301941074556616748) (lf 135802505339063) (lf 135802505339063)) (node (lf 136904298930391) (lf 1103512759985618956) (lf 136904298930391) (lf 136904298930391)) (node (lf 3277083) (lf 666609717644263436) (lf 3277083) (lf 3277083))) (node (node (lf 1252047979033067543) (lf 10469720092) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12953567408) (lf 1117018059967332404) (lf 12953567408) (lf 12953567408)) (node (lf 130307497435301) (lf 1130534358689366042) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375445) (lf 999900282413105174) (lf 3375445) (lf 3375445))) (node (node (lf 53330676293661) (lf 8412724189696705167388) (lf 53330676293661) (lf 53330676293661)) (node (lf 58829979639883) (lf 1080989262411497530) (lf 58829979639883) (lf 58829979639883)) (node (lf 16108085454) (lf 138001058709546) (lf 16108085454) (lf 16108085454)) (node (lf 9328558104) (lf 828759099868315690) (lf 9328558104) (lf 9328558104)))) (node (node (node (lf 1089541) (lf 123151745499147) (lf 1089541) (lf 1089541)) (node (lf 792728653582860428) (lf 123159664394326) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002017000365523092) (lf 1103464381204840456) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 210014640521278) (lf 134705073422430) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1302673) (lf 125351036928024) (lf 1302673) (lf 1302673)) (node (lf 12886417590) (lf 954863182198259764) (lf 12886417590) (lf 12886417590)) (node (lf 14832803997) (lf 1103489670777962516) (lf 14832803997) (lf 14832803997)) (node (lf 3326247) (lf 855785093665898508) (lf 3326247) (lf 3326247))) (node (node (lf 48929945346057) (lf 85765799706652) (lf 48929945346057) (lf 48929945346057)) (node (lf 55531042021443) (lf 1116992771199549494) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805726941351) (lf 138003205521440) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490139) (lf 101165404782618) (lf 3490139) (lf 3490139))) (node (node (lf 12013854883) (lf 126455380754476) (lf 12013854883) (lf 12013854883)) (node (lf 1495239061920104516) (lf 1008911876090445888) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175186096) (lf 1130514568956166192) (lf 16175186096) (lf 16175186096)) (node (lf 11543085067) (lf 8781650074967428808752) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 11074117765) (lf 136347495776267) (lf 11074117765) (lf 11074117765)) (node (lf 35737416622125) (lf 126459138850916) (lf 35737416622125) (lf 35737416622125)) (node (lf 135804250415303) (lf 1130514566271811592) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211529) (lf 972852292208558088) (lf 3211529) (lf 3211529))) (node (node (lf 3422773267) (lf 1008922871206674456) (lf 3422773267) (lf 3422773267)) (node (lf 532525) (lf 131948912001076) (lf 532525) (lf 532525)) (node (lf 1008928926440472734) (lf 137998775877654) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3424567) (lf 7969687075554907602964) (lf 3424567) (lf 3424567))) (node (node (lf 87421711769747) (lf 819740901202378780) (lf 87421711769747) (lf 87421711769747)) (node (lf 15369543813) (lf 1080963973644107830) (lf 15369543813) (lf 15369543813)) (node (lf 58830516477995) (lf 1130511269615927332) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391851) (lf 118753162035232) (lf 3391851) (lf 3391851))) (node (node (lf 125355399856260) (lf 16643981364) (lf 125355399856260) (lf 125355399856260)) (node (lf 6376005711) (lf 9150621000632472748108) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 16443179088) (lf 2023603) (lf 2023603)) (node (lf 94567328546860) (lf 111063023288394) (lf 94567328546860) (lf 94567328546860)))) (node (node (node (lf 79174032212100) (lf 14227767320) (lf 79174032212100) (lf 79174032212100)) (node (lf 3959857203) (lf 94564040212524) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348821) (lf 1130496974353940492) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326223) (lf 8781650052977196253192) (lf 3326223) (lf 3326223))) (node (node (lf 83417800140907063963435012) (lf 1035951066443415576) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106115691372703) (lf 1026937269984591924) (lf 106115691372703) (lf 106115691372703)) (node (lf 6913040483) (lf 1130534358420930582) (lf 6913040483) (lf 6913040483)) (node (lf 3293511) (lf 7969903248337021779988) (lf 3293511) (lf 3293511))) (node (node (lf 86322065875085) (lf 918820093004709916) (lf 86322065875085) (lf 86322065875085)) (node (lf 15503843527) (lf 1008922871206674490) (lf 15503843527) (lf 15503843527)) (node (lf 7584211047) (lf 134702523793446) (lf 7584211047) (lf 7584211047)) (node (lf 3449251) (lf 828759099599880230) (lf 3449251) (lf 3449251))) (node (node (lf 1400875) (lf 737338) (lf 1400875) (lf 1400875)) (node (lf 62128917192781) (lf 1008923970718351446) (lf 62128917192781) (lf 62128917192781)) (node (lf 974951) (lf 1130534361105285182) (lf 974951) (lf 974951)) (node (lf 126450682724363) (lf 999910174930747466) (lf 126450682724363) (lf 126450682724363))))) (node (node (node (node (lf 1597573) (lf 131948912001035) (lf 1597573) (lf 1597573)) (node (lf 3288703013) (lf 13691076684) (lf 3288703013) (lf 3288703013)) (node (lf 1531272257522516036) (lf 131948912394330) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 136905708437688) (lf 134704670638160) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 112711552835717) (lf 6040223768) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015642841255) (lf 8265105209906579554348) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711950553) (lf 1130488178797658132) (lf 16711950553) (lf 16711950553)) (node (lf 3244321) (lf 7969687071156861091852) (lf 3244321) (lf 3244321))) (node (node (lf 118209782145171) (lf 10469851164) (lf 118209782145171) (lf 118209782145171)) (node (lf 5033730115) (lf 136347495776308) (lf 5033730115) (lf 5033730115)) (node (lf 9003074083391570215076) (lf 138000118136864) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490133) (lf 7969876227838769135638) (lf 3490133) (lf 3490133))) (node (node (lf 1297089473536073756) (lf 1035913683316555804) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 99740291233317385855918090) (lf 1117019159478976570) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856913489) (lf 1130514568553513002) (lf 62129856913489) (lf 62129856913489)) (node (lf 125351036649483) (lf 909820590197129258) (lf 125351036649483) (lf 125351036649483)))) (node (node (node (lf 4630585349) (lf 7114276875) (lf 4630585349) (lf 4630585349)) (node (lf 1062946280693858444) (lf 136353804124246) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232775720983) (lf 137997836353544) (lf 52232775720983) (lf 52232775720983)) (node (lf 3219847) (lf 138004682096744) (lf 3219847) (lf 3219847))) (node (node (lf 1302663) (lf 963875879145439256) (lf 1302663) (lf 1302663)) (node (lf 136352328261814) (lf 1035927976698888244) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510338139) (lf 1130514567077117972) (lf 6510338139) (lf 6510338139)) (node (lf 3260715) (lf 972878683977744396) (lf 3260715) (lf 3260715))) (node (node (lf 48930482233353) (lf 963856087936040988) (lf 48930482233353) (lf 48930482233353)) (node (lf 11953940565910645915652) (lf 864791191127326774) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1108016365720846502) (lf 16845176864) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3408225) (lf 8191327230915257237530) (lf 3408225) (lf 3408225))) (node (node (lf 8338730055520019054755) (lf 12214255668) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121509793849485) (lf 1008911876761583680) (lf 121509793849485) (lf 121509793849485)) (node (lf 811091) (lf 1130522265537675312) (lf 811091) (lf 811091)) (node (lf 1138740) (lf 972881985465417790) (lf 1138740) (lf 1138740)))) (node (node (node (lf 13221798021) (lf 819740897712504856) (lf 13221798021) (lf 13221798021)) (node (lf 1369155862660497452) (lf 15435907174) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 122609976631447) (lf 1130525561388253192) (lf 122609976631447) (lf 122609976631447)) (node (lf 3326217) (lf 828753600028393480) (lf 3326217) (lf 3326217))) (node (node (lf 14161191059) (lf 1117009263874179096) (lf 14161191059) (lf 14161191059)) (node (lf 368669) (lf 963875879145439284) (lf 368669) (lf 368669)) (node (lf 53332690018337) (lf 1130496975025029142) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309887) (lf 828753600833699860) (lf 3309887) (lf 3309887))) (node (node (lf 85772310036618) (lf 954848888547131420) (lf 85772310036618) (lf 85772310036618)) (node (lf 8412670172895966150788) (lf 1008911876090232890) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1630361895557480490) (lf 134701180911652) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3285391) (lf 122052770775072) (lf 3285391) (lf 3285391))) (node (node (lf 56628540203047) (lf 116560447045686) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449731147) (lf 8855401042256591503444) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 134705074077790) (lf 1859795) (lf 1859795)) (node (lf 1008900880973791243) (lf 118759604682840) (lf 1008900880973791243) (lf 1008900880973791243)))) (node (node (node (lf 352267) (lf 15301640216) (lf 352267) (lf 352267)) (node (lf 12282388627) (lf 1080958476085526572) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348761) (lf 138001058463756) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326229) (lf 6051198665889813790732) (lf 3326229) (lf 3326229))) (node (node (lf 85771907383428) (lf 125351439925272) (lf 85771907383428) (lf 85771907383428)) (node (lf 105565935550622) (lf 1117009263874179124) (lf 105565935550622) (lf 105565935550622)) (node (lf 15369789635) (lf 1130496975293464602) (lf 15369789635) (lf 15369789635)) (node (lf 3244363) (lf 999880488116797460) (lf 3244363) (lf 3244363))) (node (node (lf 120956816408716) (lf 954848890023739420) (lf 120956816408716) (lf 120956816408716)) (node (lf 14564253893) (lf 1008923970718318650) (lf 14564253893) (lf 14564253893)) (node (lf 7584210991) (lf 1130512369261789222) (lf 7584210991) (lf 7584210991)) (node (lf 3187075) (lf 909828290939273254) (lf 3187075) (lf 3187075))) (node (node (lf 58827831894059) (lf 868410) (lf 58827831894059) (lf 58827831894059)) (node (lf 1513271053890756686) (lf 1080981565830021206) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7986798647) (lf 134703328591940) (lf 7986798647) (lf 7986798647)) (node (lf 864791188308672523) (lf 122052770775120) (lf 864791188308672523) (lf 864791188308672523)))))) (node (node (node (node (node (lf 548869) (lf 100064887128118) (lf 548869) (lf 548869)) (node (lf 90068884532267569981440010) (lf 12885639232) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107619411) (lf 9150593984532266614870) (lf 6107619411) (lf 6107619411)) (node (lf 16577781975) (lf 1130525565549002822) (lf 16577781975) (lf 16577781975))) (node (node (lf 1663115) (lf 94561490010136) (lf 1663115) (lf 1663115)) (node (lf 11437512784544503578646) (lf 954857684640153644) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769369) (lf 1103492968776024076) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293463) (lf 7010429357724455305228) (lf 3293463) (lf 3293463))) (node (node (lf 116558702747780) (lf 10469408796) (lf 116558702747780) (lf 116558702747780)) (node (lf 35738356162593) (lf 123151745499188) (lf 35738356162593) (lf 35738356162593)) (node (lf 1876069) (lf 1130511268944838682) (lf 1876069) (lf 1876069)) (node (lf 3490125) (lf 8191093041535610290198) (lf 3490125) (lf 3490125))) (node (node (lf 14966579355) (lf 963856089278496796) (lf 14966579355) (lf 14966579355)) (node (lf 118760544960648) (lf 131948912263226) (lf 118760544960648) (lf 118760544960648)) (node (lf 7449960495) (lf 1130525563401519142) (lf 7449960495) (lf 7449960495)) (node (lf 3408255) (lf 1071957877524906022) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1204363) (lf 963886874261880843) (lf 1204363) (lf 1204363)) (node (lf 95119232770189) (lf 123159530176596) (lf 95119232770189) (lf 95119232770189)) (node (lf 117112149942421) (lf 1080990361923174502) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007277) (lf 16845176912) (lf 2007277) (lf 2007277))) (node (node (lf 7527046286980976582794) (lf 136347495333912) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7010591510958326464662) (lf 1035922479409578028) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558297154224209946) (lf 1130494775867523092) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227941) (lf 7453223273088327909388) (lf 3227941) (lf 3227941))) (node (node (lf 963870386419851398) (lf 7084324429206577840156) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 15235326147) (lf 963870381587251254) (lf 15235326147) (lf 15235326147)) (node (lf 57731273252903) (lf 134703328296992) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211609) (lf 972859988790345750) (lf 3211609) (lf 3211609))) (node (node (lf 6644080675) (lf 105564659515436) (lf 6644080675) (lf 6644080675)) (node (lf 112163810721930) (lf 8486421113790339317824) (lf 112163810721930) (lf 112163810721930)) (node (lf 1657386792662138928) (lf 138000118644778) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 85771235573788) (lf 101166881570864) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 4630683653) (lf 1026943867054456843) (lf 4630683653) (lf 4630683653)) (node (lf 3154468903) (lf 16107044954) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151174) (lf 1103478674856214536) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3350935) (lf 7969660047360073564168) (lf 3350935) (lf 3350935))) (node (node (lf 11879456909) (lf 1008918473160097816) (lf 11879456909) (lf 11879456909)) (node (lf 34638576115755) (lf 116553870164020) (lf 34638576115755) (lf 34638576115755)) (node (lf 12913153249393756520526) (lf 1130525562193559572) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3260721) (lf 999876090070286348) (lf 3260721) (lf 3260721))) (node (node (lf 50029725442067) (lf 85769020932124) (lf 50029725442067) (lf 50029725442067)) (node (lf 117111747289283) (lf 8855401025763917086774) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129454243941) (lf 1103478676735262756) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391845) (lf 122058139484192) (lf 3391845) (lf 3391845))) (node (node (lf 10773132750418740527108) (lf 14362001460) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1062962225558880396) (lf 9150548943038434689100) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056437) (lf 134702926594110) (lf 2056437) (lf 2056437)) (node (lf 14228185172) (lf 999906881764573252) (lf 14228185172) (lf 14228185172)))) (node (node (node (lf 1630343) (lf 1035913683047514136) (lf 1630343) (lf 1630343)) (node (lf 132504104607917) (lf 136355548954736) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076798002144061571270) (lf 1130484879725854732) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293453) (lf 101164197412872) (lf 3293453) (lf 3293453))) (node (node (lf 14161240211) (lf 117654858416152) (lf 14161240211) (lf 14161240211)) (node (lf 35738356211759) (lf 963882476215304244) (lf 35738356211759) (lf 35738356211759)) (node (lf 1585320401054597152) (lf 1130512368188047382) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195205) (lf 972878684514615316) (lf 3195205) (lf 3195205))) (node (node (lf 2214830107) (lf 1080949679992553500) (lf 2214830107) (lf 2214830107)) (node (lf 1468229559387742274) (lf 954875276826345530) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 15906676909) (lf 1130525563267301412) (lf 15906676909) (lf 15906676909)) (node (lf 3391859) (lf 828759099465662500) (lf 3391859) (lf 3391859))) (node (node (lf 10847144912193109418018) (lf 126456051843126) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14966972619) (lf 8855446078252865290324) (lf 14966972619) (lf 14966972619)) (node (lf 2007269) (lf 1130512370872401982) (lf 2007269) (lf 2007269)) (node (lf 3892740107) (lf 1071964470836527172) (lf 3892740107) (lf 3892740107))))) (node (node (node (node (lf 286739) (lf 9328869434) (lf 286739) (lf 286739)) (node (lf 11476942986) (lf 12885770304) (lf 11476942986) (lf 11476942986)) (node (lf 14430134467) (lf 1035951066443415642) (lf 14430134467) (lf 14430134467)) (node (lf 2039929) (lf 134703731048522) (lf 2039929) (lf 2039929))) (node (node (lf 9887797112474035109892) (lf 1008900880973791256) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 101717107957911) (lf 1035922479140782124) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564384981) (lf 1103503963892465676) (lf 14564384981) (lf 14564384981)) (node (lf 3162395) (lf 666609716033650700) (lf 3162395) (lf 3162395))) (node (node (lf 47832446984211) (lf 112160655638556) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115624272048) (lf 1026943867054456884) (lf 106115624272048) (lf 106115624272048)) (node (lf 1603338648727339076) (lf 1130525562596212762) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3260753) (lf 7969759134248457289750) (lf 3260753) (lf 3260753))) (node (node (lf 999903581552459926) (lf 85769021243420) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1663051) (lf 123152416636986) (lf 1663051) (lf 1663051)) (node (lf 131957436235982) (lf 1103478677137915946) (lf 131957436235982) (lf 131957436235982)) (node (lf 85771235328024) (lf 91266445082662) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 1597587) (lf 1008923970718318603) (lf 1597587) (lf 1597587)) (node (lf 130304007577765) (lf 131955623329876) (lf 130304007577765) (lf 130304007577765)) (node (lf 9003002018649834406084) (lf 1130480481410842632) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7449862207) (lf 134704670769240) (lf 7449862207) (lf 7449862207))) (node (node (lf 148439304617994) (lf 116553870163992) (lf 148439304617994) (lf 148439304617994)) (node (lf 9076653869361651826838) (lf 100059450884148) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305037) (lf 134702523645972) (lf 15101305037) (lf 15101305037)) (node (lf 3227943) (lf 765688909446594572) (lf 3227943) (lf 3227943))) (node (node (lf 48929945346069) (lf 8264916049926136627228) (lf 48929945346069) (lf 48929945346069)) (node (lf 15235375299) (lf 1035927976698921014) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 16442327072) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391835) (lf 8781623039076013375510) (lf 3391835) (lf 3391835))) (node (node (lf 12013838499) (lf 11543461932) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921869) (lf 8855392024062220468288) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175186156) (lf 1130507971886301232) (lf 16175186156) (lf 16175186156)) (node (lf 85769020735499) (lf 972874283515314224) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 11074084997) (lf 125351439925259) (lf 11074084997) (lf 11074084997)) (node (lf 7449468967) (lf 15033253984) (lf 7449468967) (lf 7449468967)) (node (lf 119311441748119) (lf 1130507969201946632) (lf 119311441748119) (lf 119311441748119)) (node (lf 3547567) (lf 7969669054559328321544) (lf 3547567) (lf 3547567))) (node (node (lf 1543675923) (lf 1117004865827602456) (lf 1543675923) (lf 1543675923)) (node (lf 483373) (lf 125351036928052) (lf 483373) (lf 483373)) (node (lf 1008928926440472734) (lf 1130534358286712852) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3522869) (lf 7969669061156398088212) (lf 3522869) (lf 3522869))) (node (node (lf 10404368996933625331722) (lf 7084369465202851627036) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 15369609413) (lf 8855446061760190873654) (lf 15369609413) (lf 15369609413)) (node (lf 1621357445551800420) (lf 1103486373316771876) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3408231) (lf 107759119400992) (lf 3408231) (lf 3408231))) (node (node (lf 94569074278532) (lf 15435874356) (lf 94569074278532) (lf 94569074278532)) (node (lf 1695823) (lf 8855464088253328293964) (lf 1695823) (lf 1695823)) (node (lf 2056439) (lf 138001998348358) (lf 2056439) (lf 2056439)) (node (lf 15301640203) (lf 1071965575314260038) (lf 15301640203) (lf 15301640203)))) (node (node (node (lf 17716813828) (lf 11543085080) (lf 17716813828) (lf 17716813828)) (node (lf 131953275011216) (lf 918828887084269612) (lf 131953275011216) (lf 131953275011216)) (node (lf 9076798002144061472918) (lf 1103472078054785036) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3244303) (lf 972852292208951304) (lf 3244303) (lf 3244303))) (node (node (lf 46731190542357) (lf 125351037190168) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228341807) (lf 1117004865827602484) (lf 4228341807) (lf 4228341807)) (node (lf 15101313240) (lf 1130525562327777302) (lf 15101313240) (lf 15101313240)) (node (lf 3211591) (lf 7969876226739257507860) (lf 3211591) (lf 3211591))) (node (node (lf 2214830101) (lf 8265060165114212745244) (lf 2214830101) (lf 2214830101)) (node (lf 14430036163) (lf 112157300195386) (lf 14430036163) (lf 14430036163)) (node (lf 7584211051) (lf 1130496976098770982) (lf 7584211051) (lf 7584211051)) (node (lf 3375481) (lf 101166076461092) (lf 3375481) (lf 3375481))) (node (node (lf 1035927981061849222) (lf 13690830906) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040845519) (lf 8855473099850629562452) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 1130525565012131902) (lf 8121147495) (lf 8121147495)) (node (lf 116557561364532) (lf 1071965570347958342) (lf 116557561364532) (lf 116557561364532))))) (node (node (node (node (lf 1138821) (lf 126450682773515) (lf 1138821) (lf 1138821)) (node (lf 26941055131661) (lf 13690945612) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933972369429) (lf 1080989262411497562) (lf 48933972369429) (lf 48933972369429)) (node (lf 206716307046488) (lf 134703731245130) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 112710479126669) (lf 105557411659800) (lf 112710479126669) (lf 112710479126669)) (node (lf 101717107859607) (lf 9150503889449974857772) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885015) (lf 1130534357749841932) (lf 16711885015) (lf 16711885015)) (node (lf 3293467) (lf 8781316788803793485836) (lf 3293467) (lf 3293467))) (node (node (lf 1252047979033059346) (lf 123155772080156) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 12953518256) (lf 1080990361923141684) (lf 12953518256) (lf 12953518256)) (node (lf 1099008066820260036) (lf 134701180551200) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3391829) (lf 101165136936982) (lf 3391829) (lf 3391829))) (node (node (lf 53330676293657) (lf 8486511165991677591580) (lf 53330676293657) (lf 53330676293657)) (node (lf 58829979607107) (lf 1117018059967332410) (lf 58829979607107) (lf 58829979607107)) (node (lf 131957436235982) (lf 1130507971483648042) (lf 131957436235982) (lf 131957436235982)) (node (lf 3892510731) (lf 792726999885283370) (lf 3892510731) (lf 3892510731)))) (node (node (node (lf 872488965) (lf 123154631229530) (lf 872488965) (lf 872488965)) (node (lf 1062946280693907620) (lf 125358687682646) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9003002018649834291348) (lf 1130485978969063432) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162371) (lf 138003608305758) (lf 3162371) (lf 3162371))) (node (node (lf 1695889) (lf 7114014744) (lf 1695889) (lf 1695889)) (node (lf 136352328261814) (lf 963870381587218484) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832738461) (lf 1130511268542185492) (lf 14832738461) (lf 14832738461)) (node (lf 3162411) (lf 882806691430170636) (lf 3162411) (lf 3162411))) (node (node (lf 18143619751945) (lf 864776894657495068) (lf 18143619751945) (lf 18143619751945)) (node (lf 55531042086981) (lf 864791190053584950) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143297191) (lf 134705073340448) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277151) (lf 972862187813208090) (lf 3277151) (lf 3277151))) (node (node (lf 15235080355) (lf 11543593004) (lf 15235080355) (lf 15235080355)) (node (lf 1495239061920104460) (lf 1035933474257322048) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16175169712) (lf 134701986218032) (lf 16175169712) (lf 16175169712)) (node (lf 11543863340) (lf 1071953475720249392) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 13221601413) (lf 10469212184) (lf 13221601413) (lf 13221601413)) (node (lf 62126769446959) (lf 15301689444) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311441649815) (lf 134699301863432) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227913) (lf 74773770272776) (lf 3227913) (lf 3227913))) (node (node (lf 10134659219) (lf 1026937269984591896) (lf 10134659219) (lf 10134659219)) (node (lf 532509) (lf 136347495383092) (lf 532509) (lf 532509)) (node (lf 122609909481630) (lf 1103472078725873686) (lf 122609909481630) (lf 122609909481630)) (node (lf 3522871) (lf 101165002129428) (lf 3522871) (lf 3522871))) (node (node (lf 711654513434574986) (lf 8855256896282189807644) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125908377247941) (lf 954868679756480570) (lf 125908377247941) (lf 125908377247941)) (node (lf 1630363545429098570) (lf 1103490771363348516) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3441003) (lf 6979977248) (lf 3441003) (lf 3441003))) (node (node (lf 1026915284114751620) (lf 12214288438) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449747535) (lf 9150666036628746534988) (lf 7449747535) (lf 7449747535)) (node (lf 2056419) (lf 16845832272) (lf 2056419) (lf 2056419)) (node (lf 94567328596012) (lf 118759604551760) (lf 94567328596012) (lf 94567328596012)))) (node (node (node (lf 1138699) (lf 14362001432) (lf 1138699) (lf 1138699)) (node (lf 3557187619) (lf 1008900880973856812) (lf 3557187619) (lf 3557187619)) (node (lf 66526426882133) (lf 1103478675124649996) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178773) (lf 5534689831825006821388) (lf 3178773) (lf 3178773))) (node (node (lf 83418980732527781374738436) (lf 123152416636952) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105565935550622) (lf 1035944469373550644) (lf 105565935550622) (lf 105565935550622)) (node (lf 7181475939) (lf 137999044313114) (lf 7181475939) (lf 7181475939)) (node (lf 3342663) (lf 972858889278717972) (lf 3342663) (lf 3342663))) (node (node (lf 121506572181645) (lf 7896161312436369653788) (lf 121506572181645) (lf 121506572181645)) (node (lf 15503909063) (lf 116555346772026) (lf 15503909063) (lf 15503909063)) (node (lf 62129856897103) (lf 138001058676774) (lf 62129856897103) (lf 62129856897103)) (node (lf 3473785) (lf 855785095410728998) (lf 3473785) (lf 3473785))) (node (node (lf 58827026571307) (lf 15033172026) (lf 58827026571307) (lf 58827026571307)) (node (lf 1513262256791076940) (lf 1026938369496268886) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 974935) (lf 1130512371275055172) (lf 974935) (lf 974935)) (node (lf 136347495333899) (lf 1071967769371410506) (lf 136347495333899) (lf 136347495333899))))) (node (node (node (node (lf 1138823) (lf 136347495383051) (lf 1138823) (lf 1138823)) (node (lf 26941055082509) (lf 131955086458956) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531272257522515988) (lf 8855464099248444571744) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1121531563521802424) (lf 138003205521488) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 112711552966797) (lf 123151745187864) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015642841239) (lf 9150548925446248644652) (lf 105015642841239) (lf 105015642841239)) (node (lf 1117015867454570708) (lf 134700106776596) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3277089) (lf 101164465258508) (lf 3277089) (lf 3277089))) (node (node (lf 118209782210711) (lf 131951865233436) (lf 118209782210711) (lf 118209782210711)) (node (lf 5033746499) (lf 1117024657037197364) (lf 5033746499) (lf 5033746499)) (node (lf 1099008066820014244) (lf 138000520839200) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3539285) (lf 882787997316579350) (lf 3539285) (lf 3539285))) (node (node (lf 1297089473536073752) (lf 8855473069064303984668) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 99740291233317385788735498) (lf 131948912394298) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856913457) (lf 138000118448170) (lf 62129856913457) (lf 62129856913457)) (node (lf 7113736203) (lf 972870984980430890) (lf 7113736203) (lf 7113736203)))) (node (node (node (lf 1409392645) (lf 9329000538) (lf 1409392645) (lf 1409392645)) (node (lf 3288719403) (lf 15033172058) (lf 3288719403) (lf 3288719403)) (node (lf 48934106488855) (lf 1103472077786349576) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227907) (lf 5460866824533992112136) (lf 3227907) (lf 3227907))) (node (node (lf 1695879) (lf 105559156588568) (lf 1695879) (lf 1695879)) (node (lf 16644571321) (lf 100062672109620) (lf 16644571321) (lf 16644571321)) (node (lf 6510338135) (lf 134700107169812) (lf 6510338135) (lf 6510338135)) (node (lf 3309867) (lf 999900281742016524) (lf 3309867) (lf 3309867))) (node (node (lf 10330573011789929414664) (lf 85767947190300) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11953940565911115702276) (lf 9150449851752004452406) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1071983720075411622) (lf 138004682096672) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3440993) (lf 999889283538255904) (lf 3440993) (lf 3440993))) (node (node (lf 1351717) (lf 475188) (lf 1351717) (lf 1351717)) (node (lf 130305886871693) (lf 1035933474525855808) (lf 130305886871693) (lf 130305886871693)) (node (lf 811059) (lf 1130525564072607792) (lf 811059) (lf 811059)) (node (lf 12214255627) (lf 999903583229689918) (lf 12214255627) (lf 12214255627)))) (node (node (node (lf 7231862348606289805445) (lf 85765799510040) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11216124835161333678124) (lf 131956831289446) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 118211661586583) (lf 134699302060040) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178765) (lf 7969759126551875895304) (lf 3178765) (lf 3178765))) (node (node (lf 10403111059) (lf 117653784674328) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 105559156588596) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 1130500273559961622) (lf 53332689952801) (lf 53332689952801)) (node (lf 3350935) (lf 747678908983590932) (lf 3350935) (lf 3350935))) (node (node (lf 86871821664394) (lf 963856087936090140) (lf 86871821664394) (lf 86871821664394)) (node (lf 1630279) (lf 1026926274868150330) (lf 1630279) (lf 1630279)) (node (lf 16175177957) (lf 137999715794980) (lf 16175177957) (lf 16175177957)) (node (lf 3408241) (lf 1071978764487606304) (lf 3408241) (lf 3408241))) (node (node (lf 1324087980348203042) (lf 117659958689846) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 6375989319) (lf 9150548947436481200212) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 138003608961118) (lf 1859763) (lf 1859763)) (node (lf 1026915279751708683) (lf 1071975470918910040) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 614411) (lf 15435874328) (lf 614411) (lf 614411)) (node (lf 3557072917) (lf 1116987273641361452) (lf 3557072917) (lf 3557072917)) (node (lf 66526426882073) (lf 1130507969470382092) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162391) (lf 6124985642184786214924) (lf 3162391) (lf 3162391))) (node (node (lf 954848892909928580) (lf 1080989262411497496) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819284126) (lf 117653784674356) (lf 12819284126) (lf 12819284126)) (node (lf 15369789603) (lf 1130500273828397082) (lf 15369789603) (lf 15369789603)) (node (lf 3342667) (lf 101165136347158) (lf 3342667) (lf 3342667))) (node (node (lf 990878240020267148) (lf 8855392004271011168284) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13356277897) (lf 117654858416186) (lf 13356277897) (lf 13356277897)) (node (lf 7449960551) (lf 1130514568285077542) (lf 7449960551) (lf 7449960551)) (node (lf 3219847) (lf 101166210482214) (lf 3219847) (lf 3219847))) (node (node (lf 58827831861283) (lf 16107044922) (lf 58827831861283) (lf 58827831861283)) (node (lf 1513271053890756684) (lf 1117010363385856086) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 7986667575) (lf 1130534361507938372) (lf 7986667575) (lf 7986667575)) (node (lf 918834388870463542) (lf 130849266532432) (lf 918834388870463542) (lf 918834388870463542)))))))
set_option maxRecDepth 524288 in
private def p43761 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8443118253046e083c01690d31a2a01ec8829102a20f119c09151058c7a0204107802321e60f3c85080c3031a38e2881c241015e42b433783010c820be435790898506077a0ffc63d03b20844113822d1b52371403e823f03fe063471c90a1015e19bc32086af2112363485690b122030c0414182f883ff18f40ec822d1b8a089c6d4823f00fa084417d830103fd42f685e86aaa11301940d5908903d543fe1ba853aa1f7096c82181de8d031df4355463d8c7a02e4880463d992e076487c8d3f00f2188c87d8da9047643fc88080bd031a06240c28e3919ea34540b2863d026204ac881463d81a6428486c80af048e36340f58283022219fc34086390c7a1a64348819b097a053a880c1d9220243e2881cccf18c601645eb50ff83b243e487f9101a06e0bea87fcc9703b234fc01690d31a2a059487d8da90c4608ec0d58d8d048e00c403c80c1031a06241d48e3919ea386c85080d321fb128487450fb992e076487c8d3f00f20844110820f1ad600b4018804121a634540b2808d0cbe18e434790fb05f603040c68189075238e467a8e1b01a612840a750fb83b240dc87cc623047208f487ac08521e943ce0ec8623016202d417d826521e608e487bc23d21eb06b410750f383b202d417d82651b8a0c0484c80b70162084404c83a51c560c5c70d829100fe363412090a6a0470eac5e883bb1c1a37fc71583d3063643bc71c83e709a6135c26c8439204543c63be86eca1df0f4c057866b0cde18e432087090de20fdc25d8362a1db1a44875c77f0cd943a60a7869121cf18f4872c66d015d07660ec8de2a1c71a640cd50d981a643623d8c6250102020c0be87b103f21e9a870c2fb01860c041e790df833202bc86bd0a90d31433e041815aa14b42940b28081192d42762ed85cf00c60194156909c83b326bc6d481d9003e008403080b3017a423463182fb1a2a0c3469f90a5219e37120ecc1d91b8a0c3417d90cb816a09b20ecc9af1b5207641098d6b042e325c02a8081047e34fc86b8c63219e058405080b52132056c14182930522345467a8d8d01a606a486550cf847e01f4867818d0312061471c8cf51a2a428486ec13121b7034c05790d98cd619b433786390c7a190434c86910d06066c0a784bb0225433e17f82fb05260c0467a8131219d435e02a90d5818a01d2869c1852119434606b8120a19f066434e90cd8c82195c03850cb82620444864c1df218f1a14862c75d0d61430e08890c180d642fe33f90bd8efa194a85dc69b0cf31dfc33c50b78f0a1d9281bc30d1bc526be042820a935b021c81b47b38c8a1aca0ecc5d90b9e26bc0ec87b3031a061471c8d15098612844d68e1b17a211c23d9c7b305f542be02580748f6f1e043aa47b39bc60c044db89a50f6e082c6d481fd0f6a0c346e281ffa14e38aa0ecc9b7134a1edc1058da903fa07fc3d987b5135e18940c490af1a2a0524482817d02f6035c0ec90b7062e42e61498120a16f062406382ff01860a0c15183cf1b1a42d60ef90878d6602bc322867283b3421c17c41d183a2006c0ec50b3810642ba858c1a903bd42be06f815ea15b096c855c0af0d8242a63be866aa14f096c36086390cd602bc1e883d3213d42960b0816302ca333c64b90a380a60282850c3df07b6427e7068bd11c35427605e82fea1371d846b55099816a0bfa84bc0650ec306ac0f5464b8c961d8284ac0c921270c5c17d500da01a1842848c01d0062073a847c6250bb2171c1a8842ea11b020c0af508ba03a134a808c5ed202142261488de2a10f0a4c6f150858bae173c29e50838b32030417d46d78bd20d34259842e8c9f193c36b5081836a06dc2f1507f8bca126c30d507d883e41ee38e86150c9b19343bc46518ca21e0a83cc19309c941de04b83cca0eb17b431a46cd8f021b32328c6510ede1852839c6050bca0acc30f50718bda1852837c1b100651cfe27284030e7e41b638c841ea0d717e431a46d18f0a1b42834c7170f021cf2833c405083d41960868286a0c7180c2f284970c351da63b485c28e331dd438c468b8c9a1a2a830c7150e5b1e1439646d58bca186a324c6490daa0a1a82fc4a50b861cc43ba8768a0bb1c54390c7850e41416e13580c2a0b300b40178504a0af17fc23e9055821a1122829c5d70b924062828c4b30aca0d5c1e1504f8c224136271904b8ee61dd439f50498bce145c315842e9f57100c20e4ec39d86087c7d54209810a06b41044bd780c22f56064807497a7036c07e43a186520e825e8c08707ca0ca41d44bcf81ae03f25e6cbcd179e151c2a68bd4979f2f5c2a48bd2979b2f445e7854b1799411e07e802d03a9411612e90438d561df4360504187d6062c23184cea07f1bcc81ec75d0d0940ee05d80bf006506c60d781b10bc540e60438c5d206f0f9c1d4503580ce186c300860306f540ce2d7903187de030a817c0dd082540b61e883faa057018403a502981ae03fa813c4af0799188624e8620a04b1794310502386c640861fb901f8dda11be3be87088743021c1f283a088d311bc2e98468a03b189427844d198aa128462e44cd89a20304266501b8be6121c30a5019896e18b280bc3930ab54056309851120271dc43a3c7810e8d4046309900f8c6640363b7900b8f0a1e0a804c5f108fe18520acc0e702b115ce205840d006515c62b88573015d401e25d84070945) (q (ReplayFast.packedGroup 6 0xb401890d3238a471c03d8793026233428e2c3cf07ae0f741d48e10910347248e283d707ba0f848c68ce90262161444051cb9b3a2f446cd51c980fa1e4c0988cdca38b0914057866b0cde18e432086530d5e470c66e813100d62204002857f03c1470e12280af0cde1904357866b0c721b048e1510d80ee076412281ff0bae173c8e28d2d17a2151469583e10a521f4452e91c70ade34748869156a38b091403f83dd015e19ac33786390c821b0435791c51a3a471e042820b041e08440d09102a38b09148e1d0b1229e0a0c2ba82f923830c0413051bf87ae46f61ee83e1231a38428ddc1a90a52079a8dcd0b103ca14a46cd51b7815e46d689990b0a3671db435751b199ba32a462291af825a04428c9d1931ab546b610f82171a8946ae34e91a98eda195a03bc077234f06248d2c29305fd01de0ff91a500ee01ec03e8cfb1ade06148a451a583fe336c0ec919d048a02bc335866f0c72190434c86830de2346c8ce91a5026204ac0998c43194e36140268381070640ac6be8d7b016a02dc6c5831b2332148c1b551a5a3220444089828308720be4180819f09b2133425f8d86a347154c6bf51a1826206628cfcd7f17a235f28cec3d71b05466e0579135022d464606680d32321466621c844509ae361a8cbc5a10b3e389a8cac5250a52382a8c9c211042626bc6ce5191a1a633ea8c7c0c105fd46365e88e04977f2efc2ba8bc0a31715d412e51898d72444412e5187842631c25aacb550aea2d428c2c03900d5460e6bf85291c0146063bf8660a2ff0a0c858517d99f6342c2948bd11a1142de70291451c451d1628885c3216e1d128bdc055014145e63bf86b8a26744cc357514587d64512554cd7f208a453a553caa9154d45de0b280af011e45d6335877d0cbd45ce02b80a4a2e3020402580a0a2df15bc5cc516d98362e6c0a4899ea2d71894025804d02fd45a601b864500de078432980130c721bb41b24aa98ade2aa28aec3dd07c23802323c6f7015e191c33a46458d561acc31c86450ca61bd48ae51678c82459633780aea2c709148898d9b188a45861f0915f815e19ac33786390c82194c378915da25201ba8adc0af06ca19bc8acc76d0de1454e35987390de9309e03e824522a60f5c2d08c27173607e48abd0ab04b9455631c866b015d454e6c18e05229e0f8435986450dea0d941b4831f087238441f384d6a2a30684107514f835207828a6c31f088a0daa8a5c52906c94526846802d041d451e0ef90b10342083c6c8514588c6135a8a1c3dd07c236d45e88db2a21f154c18f84a1073d2aae554857f1555424e5e88e0683ff07fc87c89af03b2424c8878d94a25f1a0c088511b819a034c8698cfca21f07640ff909300ca01f4887831705f20bec14182a3016a06340c28ce31a46446c897812b00ea013465851419a122f44685513f81a644b289eca6303f227fa89dc06b0006044212fc25f015d44961eb8c58a22b023412d866122231dfc361510f83b207fc8498daca1ff013403a5093a1f226bc032862505220be417f81eb060202e4060818d030a00c40d081ab02fa0ea48498d1f19fe31e46a48d911b7e36d40b284a1043624b2849d093221e4444109821718e1424e312817d18ea351467e8d1d1b3a368c10f8165094224b20ffc06503fe06ac88a81ff03b2424c87f818d0312061418b82f90506449289cd135015d44b689680aea2631db43414bc1978615fc5e051258102442c6d69125226144de2228ce2941f283c2b78a10a24b0154892511b848a338c68180d30222446c89ac68322671db43375131a226338c897cc4d048a348c681911b0262034c896c671225740f408850ffa12607fc0d5808100ca030c0f685d70b9e43fa12fc67304be1b2632286c8a253001c1b251198aa633a2889c07b00fa33f20ffc1ff05f60bfc1488316a1b71df433f41ff83fe188c040910b046e076405a818d03120614889807d049644640328cd919f234646b383e32252436c0958131194a31040298074a25302040b081630142014c652511983b2020488581ff2226092c03e8189031a02d488c8d1f19be36fc1f191231892449e025912580ca01d2891c03b02624486035911f815e42a68548652a2330764040910b03fe444c0c680650426445488c511d888a045a88cc24b00fa446436086390cd6446e6ef83e3015d4466125825d0b42375a88bc065222b0a440f5511380ca07ac1488d948d2b1d7434a5111849601f41ee85530406439c35c41ff8c460204885823703b207fc14881e9221244448868d94a12702d484951118c4629742ba85b314c544360fc857f13f544264db857f136907fe01690d30062006c3118081221608dc17c909905fe0c0405080c1031a06240b083a903fe337c66e8cef19b2091403e910c83ff188c11b81ff2212443e125807d1b6a356c70a910d84260f8c85651098aa643f64db863d859e27f20ffcd9119fa368c6ce824500f6034c1f190fc83b3188c0ec863d010207fc81b9109046e442e0d9820ea21340dc8798de2a20b0c040cc50f3861a0a4417c503783fe35ac6c681a30c7a020487981d9220a37141118da900fa091c81b82ff05f60a0c18681df0d5e1db484e866f01860f3c057503783b218f41118da9048e01f40c68e39214202bc33786410d5e42c4141903705f144160ff8d6b1b1a068c31e808103b2) (ReplayFast.packedGroup 6 0x2c29080af0b322d161f190a093c349cc93189e124ea2d12899d13303c92d1693190b3030a176c2e781db0562061c06086250bae18bc26184bd1a7e16642a084ed06ee2d124f0d263216606142ed85cf03b60ac44f05273a4c606140c380b9237234946f7813100d6194c32b877d0eda19fc34e8111022a033425f9272a4f30b9459452779a5a2f4469552758d3e1a1405c81310222045406684bb24e705740b0819aa4e31d7436d526d9a3a48f468c5267817204c40888199019a499a931d26324d9435e05790d7033d49b60c290b319aa3394126926d062a497c18391f905da20228fcd0b319aa06146728307030e33bc93480af0cd61df436082610b3647e2936d0b3030e33bc934818519ca093406080b924d602bc335877d0cbe49b4634803724e2483464d80d902ba058404783ab074a33a41d78ceaa4e342cc9368c69006e061c6779269030a3394126926b224149be180821104d949b6859818719de49a40c28ce5049a335493580af0cd61df432991ad193600e409b806aa4d701f403c8cdd249a31a2934c3db07be33a45e88ce6a4c7061405c828523723494098806b0ca619543be877f0cd619fc3309263015609041238daf1b2e4714926820f042231fc016808d24cf05840ae5263830a349409881871bde498c65980cf022611146f38bd11bd201fc932c3db015d498e0c281871bde46b463f8079015e49861ed83d507be473292fcdaf050a337a882c0b50c4608ec68c910504d9497612381a900fa19c435880af03ce14842c08599214238e292dd1d316c143ae00a80af21d618ea35fc7390d7d35266a490f51b21496614991eaa4ab495468a523d835a48f292bc0630316114c0915255859236a2929c3a91b691ba63b686e8a4a306b411c524f81ae220237bc6df0ded493604082230415492e8ba80aea493015411381ad039d43b616480af21da0532237c0af08de0fda923c0af07fa11be237866aa48b03440678cfb2166336a921cd91059236ba920c085221548fe0b0816522f631f291ec08504420832906c12d241948ee18682b0a4730a4418a51f191720b3445251178356445a69ad1f11a6948de1668b94a46b035c0318189024148ce164814ca463183c15f522f806e00e46528c6722f632b2916c08d00da48ae8d48662a453034c088522785920802912c40709761292911c18505f54886202841ca43f01f41004b1b96360b345cf521d8c4616ba0adc0830c4a09b405a80c702b6486e84680d90301486604186250032016402a91f2a42f188c107823aa42b0b341698b60a42706640889211a2621a72907d08d01b242cc83a8c9b241b04dc66a520b80c201345ea52098de20d92903c7130dbe19a2902c6bf0e72199a901c037007631ac67c9201818e08b413651ff928e47f61668964a2f70204063822d22f547ee16688b6a3f342cc06081870b2a47de677862f19e942a6854806ca3eb006402591f3830205728f8d1f119aa04f461b51f1826a04cc61e4d3599da34d40988c5aa3df02d405e90fea3db0c7c1b1507d880a121483e464d8c9a1c728f5c30d05f12afe1668abea3d317b430951e78106057c0ad8625005a006406c81cf045a060203bc0771ae51cbe3c0872ea097139482586148ee71dd43b951e58ce602ba8f1cd05216633928f0d0b31a051c9639287430f191c5e3c08716a3bf27f48eec2cd13a1476e1d48de8a3ab083c6cb51d3860247548e951d9a3aa2d828ebc30d1a05475617682e51679474e1748b30a3a3166c2c851cf8bee12fc31a51cda31a37a28e4cde907ba37d28e2c083041547060c282fea37f068410650b3830642ca8d6c083235946e60418037007231fc65991ad81b205d40ae5075826204b465047838f0a1e0c83a519f99fa154c6855095816a4252268c4d118712a861fa83931c212a7e55084c3153d465e31183ef154d464e069919aa30f08fc1208d6ea2570fbc269511b9b46366c88d911ca24b0c7c00a510d87be0f6c8cf5109818a45c2881c0d921a542e60d581ce924b0b344924ec3816a02e48514d639ac63b0c633816318d53b0e0b681651939358e6508cf702d231b2555c0610c4601d405b8aa78b6e1652440c063031242e235bc5910b32166c1e7825e8c73094c31c4589a25619c435880af0b12079a320c77d0d6d18e60ec824503fe175c2e7910d110246fc553807f015e19ac31c86c10e122aac2a286410096013c87c89af221246b48c38c748c83443444081d900ee46fc553824500fe02bc33586390d821c24555866f0c821abc03080752132031414190f9135e46e2555c06103b209145558075016a0bec8cb91c0955701dc0ff81d90c4a0064025804d21a6060455586230bae173c2d8853d232e3434713852522d92aae02590f900a2013c0ff81d90c46175c2e785a10b660e041fe83f90a7a13841d68aab1d86358a553c881221a076403b81ff154e440c5e885d70b9e0e0429e8e19203a384c29284e114992a9e030807703fe076431286230bae173c2a285b3154e449404383a9074a007419190d50799449670891830b42297a553c0610c4a188c05b80bb00ea0074025804f00a243e41e683a7232a464c553510397a23842440d10d03b201dc8d38881224a076403b91a7221a22048818c4500fa470a881c0850416083c108802d0342434c881807b187122064408085041e))) (q (ReplayFast.packedGroup 6 0x44c33f877d0ca649fe0988070a4eb1a4c348876d0efe1a0c34d811324cf066c8fcc43909b2133235ec30103e60a0c17c82e91af107ce18081310212043c0f982e319f601ec914867f0d0a1df43ae86530ce21af405791f91a86483601d806aa3f302d405c806b006a00dc639917b014235cc1139186a27700dc8fc46bd8182176c2eb85cf233a44346c68d870b3206341588d7924f2474c1ca8d7f17a21502171c131021e49141718cff0d7a33e491e8cfd048e430a35ec131021e03040d190c32276093c39c8d150d664832171d24505c604c4914867f0efa194c35e8c7924bb00dc03552458262090486146bd826248a4342875d0d6219fc3be865301821af4861806b049e001401d8d7b241b078c2908598a3f305940464d7b9b5248f46b546bd826248a4342875d0d7a1ac4338807b018202d40d48247015e079c290826d0b320844101820124ba1604164818d1be91ff60608d490352091c05781e7228614843b0c5991b8907ce0f98625021e05f4171c13105c648a433f877d0ca61a143ae86b102620304861806b0482091c1278005007635240f1924d0a4216646d442e38262043c8618241048e33fc9268cfc83e71894087817d02c204c408480c1017233ec03d80d3245219fc34286830efa1d743b686530ce21a4c0a6814f03e635fc1d283bb251a35ea0f9c07b0bb6173c2508d87031a0ac46bc91d305c60e54057410f818202e42ed85cf216606140c387fd23f2043c0f982b11af2361c68d928f252235bc8e2820f042200b4018815d075205846bf807f0ec20c1c93c8d7324ea49343ae8c730cca02323b0c131251e0664909869f248a1d746538665235a023463941f3a3f2061c85980c1248207cc88292890ec1441631285cf0bb201f403f8d1d1b3a472c5e8844508e213b46cf84df105d1d860f99241021e47e40c3818521661d846cb8d1d02624834057866f220a1db4001912ea41b490468e80c10c4a173c2ec82511b52166429b84ed1b3e11c46cd84df088a0bbc5be5105a3f2490468e8131030a365c0f9810f016a02e4335866f0efa1db432f86990d06044493380cd06020c1c0ae8d9102c209b494e821101191d868fc8185216602e4882920d0262349493f8ca1049200dc06c80af02ba19ac0b0877d0cbe0234108821b0ec23462882c10f23f206148828003237204441249138a20b07cc08791f9030a030405e80b9220a0574016802f019a0ea408886850eba19c437980af0492092c0f68de91bea148429b914d1bcd44160c29105254205840f9810f23f202bc335866f253a1df43b6922d0d321a0c10b81152536347a950c249047e36ba882c16103e647e48ef8187030a42cc06086250b9e1764882929d015e092412581fd1a4a37d42cc853709da37ac2388de7253f137c2228b7ca53b043c8fc866b0cde1df43b686990d06044408a80cf24fe4a6e25f819aa4ff31b48d68ca0a20b058492091df011248b410881f7043602bc335877d0d3244143b0c1ab2432073a0f9d241021e47e40c38185016a02e46f78d391b4604c403e824903e602bc335866f0efa1db432f86990d06499c0888301060e033400180cf1b7e0574663826d02c246b4108808d192107ce0c392991c2a2f4470383d31c45043e8fc87fd030e061406080bd01720a0c3b08d871bde34e492081311b4601f4124927f1ace00ec0d2912300d6194c3be86ed0c6e4a6470a8bd10752381c018831903e60054290810f06cd4a6606083d907ba381c71c92978a6e1662949c5531c291d868fc87fd030a030405c87611af2346c098910d251e4a446b791c5041e0844016803102ba0ea40b08d7f00fe4a4c3bf8661011a31cc9268d73060e4a5612190aca52719b434d80af05ce0662948c7fd251e44348fc8d1b026206146bc807d04924482947c037007231cc8d68ca6a51b00f4036476181821d84944c3e307aa0f7c85092838b3214dc7024761a3f206143b086ed0efa194c941803b25124a346925289a50600ec3b086ed0efa194c92091f925123474946c13100d54a2e1288da8a5131d84378876d24d719bc93552838ec21bc43b6866f0506061493f92831aa249ae03e8249015d426e18382608ec30a0c8fc80bd213649ac3b09287818202e46ad8bd10752356418c9285888a0d8a941d24124fe3512935d09b24820a0c8fc8185018202f405c81eb00620ea46968de91b3a01f4935509ba4820a0c8fc91df030a01fc84d85531b2e3474128927f2503448c6a2527f817a1d8284dc28323f202f493f92810a42453484d85370ec2356284dc283017a426a940c0c1017a07cc2cc81ab1ad549fe03f924123f20614060927f0b3201fc9208521229a14dc6f38d2b24d6366a93fcdf51a7e36a4935c2492245498e29081eca3f342cc0c38cef24d2061467287fd19b6490466e824919aa01f4057866b0efa1c24060862f19ea16542cd8ceb13c3137c1fe47fd830e0614859926313c23394677824d24d21ff493580af0cde1db43579151817242c40ef915119b91ff6859818513c233941268cd524c6176c2e781db05620c5466f83070ffa47e293ec0b92162077c939d1511a39430e89d87390d66077c0078005218527869318187017249cc12689e11a7204c489d87390d6642c40ef927ba2a2368a89dc65b0d0e44ea4f0d273049a498c06089e10eba19c435881df03ca) (q (ReplayFast.packedGroup 6 0x1acc5e8873919d219cc2c0c3d1015d15de2b8810f19a201ec12685770d661ce433980af072a0f5c1f0918d19d115de12682e903bd11be035818b19b615c40878cd100f60634672824d0bb6173c15880c108de078429085810b32337c67a852919ce2f4467483dd015e19ac336877d0efe197c35c857719ba0b242a982068b0315c40878cd100f63394129831523b248fc67a8581177d15c605c81a10352083c66e446f80d6062c0c68ce5021e334466d846f00f609342ed85cf0562030435986ab0e721df433986c10cce497c18a826123b2166c2b8859519e9199e0c5806b021e334403d8cdb031a339412686b30e7219cc05786af0eda1aec33380c10bae173c2bb8cdd03520b24103858519ea16642a08ceb17a20f446744577821e062c668807b19aa02e4105924d042244ec634446f80f6093406080b922a21acc35787390eda19cc36c80af05e60b2466e820f00620ea467483d119d501ae2ed85cf021201ac2bb8a171a9a0b7c158846ea4db18bc6d4446f85be0424087818f050a0934939846f24fa1acc35787390eda196c36c82f3059249b493bc03b00dd2cf61ee83e124ed11be142927305be0c54171846f167949fe108820aa08703042cc85950a42166c82181e4a4e7043c67b4d4d9a9a01ac6924bbf849e02bc335866f0efa1db436086af04c207842cd856d0a422efa91fc241018216642ca85210b360784821d04304c1353603592791a72285c2bb810f018233dc6a6923f0482091c1278d1f1a3a34fc4d782670b2948fe0878cf700f6030405c8d23061a347c91f8d3f0b321654290859b04c21b143b686af03c2453c939523f9a3e0f8c8e391c31a39285e035810f247e49e450b8cf6a4f306346924a17821201ac91f8d39060215dc06080b90c4a176c2e786231a9a0ac493c927f0482091c92f8d97041e49340188c7f075237ac1e48de9075e128450b527fa3aa034c94e81e10d661ce437a92a51bd2128493f52a5818202e45e883a91bce0c6422283df06d54a7606085210b3237d42928df2a4ff01ec34b82d7029d1d9e3c087670b8549e68ea80d300f649e40ef86b30e7219cc3438117088a379c5e892651bd149e606080b90c4a188c12082471b5e365c107924d006231fc1d48deb079237a41d789da9a9b034c2bb806b0c4a188c17c828324f234b42508d4d0482091c68f8d1d249a31b469883c9075e285a6a6c0d324f234b41ed807b1a9949e606080b917a20ea46958031088a083c08b8d1d0d0a091c862d0c5216148fe2bb81090bb6173c16f8285056234d617289d688df0a14126810900d211bc69a92290d0a1d74358927ca32306a416490d984220802237c07b08de34ac69883d31a9b02bc337876d0d5e49f2237c07b17a2114469684cd072a0e4c26c846f1a61327638483f68aef01ac68d42eb85d249e2171cb3705da2d6a0f9c62f1af101ae175818d03e601ac6c39191026201c432986570efa1db433f869d022612fc0cf406ba4fe0b8c0c68131033e06640b08c9d0cfe1a143be875d0ca61b0433886b100d600d40008005006e15dc6df84df1b7115de06080b50172090412d8261015e0784108859b0aee02842ca8c96993b04c40cc8161033e4364171818d021e32746a690cd0d89327667c8d0f097e044c06680cf193a016407e50d985c604c408780b9241a194c32b877d0eda19fc34e86c5033e06646a68cff0482096c1088213041633f26a6c161031a034c0b18165022612fc6df8c91198e090412d87fd84223b0a171c2e30506063409891eb1bbe1ff46a6920d0cae1db434e819f09be375a3fec10f1a0601ec098923d247e365486c8247015e0f541ed83df231a374a171c10f248a1ff467f8d03061a0b8a3fed245026201ec0699229242619fc342816102ca1df43ae82e30ca619c4358920d0ffa0c3463e917b1a990bae0f98131021e0bac94e9245254a34146d780d32452484c33f816102ca1df463f865300da45ec01d8d50a54b0bac94e8131049a430a94ec2eb0212043c0c781f3026233ec6bc80d324524a74909868318e605840b1876d194e1b6476192a51ade092435ec2c905e50bae084810f031e07cc35e8cfb1af2059c17552a5842249341138d731a86090c01d825b00d64a8e8d486c485d74a74639810f19f607cc09880b903324a2434f82eb05921d746b786c704164934108825b1ae54a760878cfb00f607cc09880b902ca0664944869f05921d746b786650416084401b808ca513034c03d927502991af6084810f031e04c431282851a0a034c35e816102f605f4944819900a60c5434e869f0eda1d7432b86830e1e044c21c84cd09b201b405a80b9007600f46a88de5045a029413783ab0776166c6f5902d1bd11af608782851a0a01ec8ea8109016a02e46f59291006a00dc01d803d18fe35446f280a1014645ec10883bb24be37a412083d1215907ce0988109021e02d405c830103e60a0c17c86bd050a341403d928923aa37ac9488035006e00ec01e8c7f1aa23794051917b0776497c6f4824107a24a6e88f8070a523043c68280d300f604240c78131018202e4312806d0ca61df431b867f002a044c18c8439075213346f484f1063a0c7c6f2837d1bcd475605c81a103524752944c13102c24a240cd927f8d3a1db432b927ea513043c14182f9050a34140698109031e04c426c84cd0872) (ReplayFast.packedGroup 6 0x491a507c76100d6043c5078d0521e6340a507ca0f1a4a1d8403590f31a45283e06085950b3616642908a0f097206348a08deb0262034c94883650dda1bcc3be875d0e121a141fe91f902254a4600380132521283e3b0806b141e37bc8edd0f31bbd283e06085950b36166429091db03124a9c0698a0ea3b7030405c8deb09be0ff4386876d0de20d9418c831f23b54a9e3b0806b021e063c93dd0f319c5450e8d4870c941f04c48a1476180d6043c0608a0f19fe1d846d78189031a07fc68f8cdf1b7e166494b813101a614846d983df22871114089903f06d11d8650780c10c461d848a18aa71b891d860359241141e3644124810f19fe0b2488980c1015e19b43bf86910d721d846d98bd11b6a4a5c6e292538aa6081c102800f05ba05326e1c249059200440098153072e081a3b0c10f00d649048898a0f1b220924057866f0eda1bc406080b91b861d841b28319063e494a3b0c0c10a42148c3b04a0f8182188c5538a0ea27b191c1b44a0f941e01ac0ff8d2524f601ac92081ff03e6283c08791131a7e2cf4057866f19ee347418a876d05922d843788553227949ee0358a0f03fe0c0c692513d967a030405c857f1a5a2f441d4913d1a55473606080b91c2a2f441d48e07227b0c641b24de397a238525e1c44523352eee03592411b2e043c88980c1017200ec0d2801504060c642a991da941f01ac060846f0b2a07fc5dd8a0f060e37d42cf8df2941f11bc03580c10b2a07fc18a8bbb141e49040f9810f0c4644f45e18d151b52428411b81ab00d6490408792551a2a02f40f58de305060a5c1798cf50db204c4069912f8eda44ba5e1c10f00d649048898bc2a27b043c0359241222637d45e1c57b2159283e060859504b22f0c5078df4978709644f6825901821654087806b2482283c92a4bbb80d60304237859503fe0c54920810f239a44f45dd8b63178607e46d48cfd1b2e18bc0a5814905da368c0c58cdd242704c4909513da4820c1c89e8d96a39b01ac92080c108de16540ff81f3062a043c8e6911304be2d8c5e1858524aa37d28e6c3071bea49ec1eb83dd07c2473293dc10f00d649048899156a4c304c4914515da2ba38341ec8e1aa28337bc0c58ce4a21b001403750a1860e0b24541446f8c4616da0f9d2a10486365a035c06b1a36043c67d807b214211bc6c3910d015e19ac3be8709018207cc2ca859b13c2360a035d0a1018207cc2cc852108de043c0358d0f00f6450406085990bae173c2a08e2317a20f4470a5141815e19bc3b686af017249cc8a7927a80d7428406081f30b32148408780b900d645048c5820f006206841d4927300fe342a8c5d11319fa452e0d49272a2830f6c1ef914080d701ec03590a1018207cc2cc85210172175c2e7854106be2f448a581a1001e06a410791cb07b61284057866d0cde1dfc3b686910d5e054c17681e4a29749cc1ea913b87b638426a6c2c9170101ae85080c103e616642908d4d031211bc03591e323aa37bc03d926124e542866a6818908de01ac087862522760934120824723c634946f78d971b5e49340be8c7f09da42846f5513b9a9a0624237810f0c4a33ec68d8d791b0e09241218d6f1ae649340be8c7309da360c850c16509be245a0f9cd4d031207cc333c667049e09446bc46679b1a09346fa41f39a9a0624237810f017207cc6c68d151a7e37d471c90a100f602bc335877d0ca6199c6d48bbf841e06b493b8d6a8ccf043c68a807b214202bc336877f0d721a4406080b501720b240d48201042242940a681510022128470d8bd1074a38341d590ef1c5507ce6a6818908de043c0f98d871bde343c3338da305922efc1ee83e12127424c70a4bbf8cce368c0d4810f1a1e01ec06080b9015e19b4337877f0eda1ae437882070aa638545e883a91c0e0c648a54667821e343c03d80c10172083c01881ad0752359c70a803b07ba4ab20f9cd4d0312199c5df913b03e6462c0c4862f23a9462e1f1807b015e19ac3be86c1031249cc31780b91b2e36bc1058211231544ee6a68189021e18bc6824bbf9a9a0624333831507c6043c03e92a719f6341467b8cff03520c1c5df466787c6043c06080b92276477c957911319fa467c057855317a20ea4337917d0cce3422957c10f249a31ac03c8037255b02bc955c66b0efa194c037513b9a9a062489d862f1a4944ee1f1807b015e4a9c335877d0cbe35340c4862f00f602e46cb820b249a084489d8c7ea55318bc6cb52a7817203046a6818907c601ec05792a707520c645e8866f0eda1bc49548d1b229634aa954cd4d017203040c483e300f602bc95383a5075619ac3be87090c5e37ac26f83f6a54f18bc91f8de8a4d349a469252a58aa62e12934cd2d0592154c2508b849a9b01ac0878cd108de33bc05c80c11a9a33741078031075233a4250862519aa33ac27684df147d3536035846f19de49a466d8571021e334403d80c1048e353467a929d8b3249f62909273a10e07826a6c06b19b6091c2378cef24d2043c6688d4d19d248fe25091518aa60b145c24d4d821e334403d80c101722f441d48ce70632285e294915a8ce733d42eb85cf040e2e6435c85450efe2f443368ce907ba02ba333c3190aef1db4904446f80d6062c66d8571021e334403d818d19ca09342ed85cf056203042eb846f23a60bac2bb8cf50b3214840f0854119d6)))) (q (q (ReplayFast.packedGroup 6 0x2f449494cb7828a32da94cc0c1250e2d1470392991bc54a1e94b8e0707aa3812887c16100d649040a287fd0312283c12482c9021e444c057866b0cda1df43bf87090d722eec8878e071c7249ee69c8bd102c6059470a8cc71922154c76182110409443e5078cb7894218bc84f4bbb828a01ac0608595252e166c7038d2b13c23812507cde71bde2f442508de88ffb472c2508da2828b043c03592412226283c95b81451a2a33f465b824b015d05163fe8a0f00d649040a28bbb170a443c0c68d971bea4b442a98de8a21f05145dd8b85221e283c1af810f0bae173c0c781d90afe14ec5c14bbb828a443c3fe8bbb24f6063493c92b119c949ee88792b7141e043c03592412226063c0ec927b015e092c96e80d319b949ee9698bbba21e4adc50781471776063496e9286828b051488787fd256e283c087806b2482444c96d927b015e4b841af85cf0bb211c40c792bb03b149ee88787fd0ec2043c0359241222619b43bf8691029e034c93d8ce4a5b7051488787fd256e283c087806b2482444c0a592db015e4b74970c18d25bf365c1258df4a5bb01ac920810f018202e40c781d90496347466e8da3088a128496a8d9d0d0a0ea43ae83190de60d8a96dc7fd0cd619bc3be876d0d321a0c96984b9031a499e93c91410262499c96a52d38cde1db4341866b0efa1a64887876100d6043c0c790f31a464b4c880c1310332440491452d3a21e4adc03580c1017a02e467784a1194233a2887c7fd256e283c087806b2482444c08481892282365c6fa824b015e19b43bf86fb25a2443c6f452d1821e01ac9209113256e1ff45078df51b2e092c05780c1017a02e46504145829205145dd818d141e2eec0ec818906be01ac92085cf0bb211c494392bb849633746d184450b0e2fea943cbbb03121d8403590f3256e043c9209113015e19bc3b686831a46338c96a84451bbd2eee0b087fd256e283c3b0810f00d649048898d971bea3494125816302ca02bc6598c7f0cda45ec761877f1aa2084431d86b917751ff695b8a0f021e01ac9209113251602bc3fe8cb6a3ef444c943815301a647da943d25505924af2934c10f00d649048898201040a06946b58d670aa64a1a917d2bd1b5132de95b8a0f00d6030405e80b9258a328695d83a88ffb043c035924122264adc507928b015e19bc3b686830cd61df434c87fd194236a468e9289257932863fe810f00d6490488992b7141e4a2c057866d0efe1ae434882c919420532641c3ab07491ff6087806b2482444c95b8a0f251602bc336877f0d721a443b080b5017a02e40b087fd1906358c68c82c92596054c00780d1040232dc10880570141346668e81631951320e3fe810f00d6490488992b7141e4a2c057866d0efe1ae43488c830592054c650c011001e080410892d099070584087806b2482444c95b8a0f251602bc335877d0e12194c3b080b50172367c68e816518ea45ec02980a31a8a0eac01d83f7032601b23fec161021e01ac9209113256e283c94580af0cda1dfc35c876104a6052496992691906001401d922f1a8a31c43fe82009907043c035924122264adc507928b015e19ac3be86530c4a3464276818b1906059c66a8ca125af04b40364c839a3213640359241021e444c507928b256e02bc336877f0d720524969926902c219ac3be8709016a02e464181671a6231b40518d2987560fda68cc06b2482043c8898a0f25164adc057866d0efe1ae40a4866f0eda4b4c934814702c21a0c694818b099a10e468c92d719aa328496cc12d02254b5e0b192d519353466087806b2482444c96c92d518da347496b8d18a5b333746348cd925af3b0c86cc1a521b14b560988112a4d3059468e8d19034a086c1004d29941e043c0a4816105be063c694816302ca49a4667862f198d49a606b80fd190701ac9208a0f25164adc3b0810f222602d405e805b00a631d49658c829a5301ac9208a0f25160b7c95b8761021e444c06080b5017a02e469f8d1d1a724b2c9348d2906460ea2969c06b06be02f42eb85cf035614ec0f652d1821e01ac9209113256e283c94580af0ce21d7436d866f0eda1bc43b080b5017a4b3e1b28521259b07c4136828306020bca965c0af0ce21d7436d866f0eda1bc4336877f0d720c6c1b2852103da07c40d08283040249bc17952c9803607b2963c44519d14b160359241021e4b0e8ef919f1a294b062a9839ea513043c0359241251233f295fc06b248234740878cfd18ea05943178da32513062c66e813124524a241708198a57b18bc6d1528b84924a2a95dc66f0eda1bc418c803124c60d9295cc28303d54ade50792b587c20f4c71552b182624a22507c35f018202e40348a0f07b20f4c70891cd87520c8c1c44a0f941e03042cc8521021e01ac92080b9239a4ac41b28319063e0ea469652b1a2261bc43b6866f015e4abe1248d1ca39b02e4060806b2482043c88985990a42283c95685950b364ac495783fd09b2473437886f30eda1d743378685015e092467e8da30316133466e843902624ace0698112a39b0da41b28439063e13348e652af941e03042cc8521021e01ac9209113255d4ac605c80c100d6490408791130b32148450792ad0b2a166c4f092af9b3e09248af52ad8e1a1c4c3b686df0de219d41b280af06320c7c12492a787523672948d11319fa3434124924789be) (q (ReplayFast.packedGroup 6 0x6a41b292631afd32260b086250c46084464480a1014e015c1e14c899c220f54644808b097a0fda851c161016e02ec0b18165197a428c64450ef894201ec89292b721de472a892ce1107aa440200fc14902964b6c00f8cef00d644946f782ff05f60a0c18092131a714a9e2cd8260803f188c00f808707d20e9431283a906460f3401292d2803f007c25092db0296052403591191bd20bfc17d82830602484c696401f89420b249558023003e009405f820f254d4b6e0a592db224a37bc8d38ddea5bf388c03d83d125be368c12391b6a5bf388c1e8838f00f6050c3128623238e36fc9268c91079205f41d7890ea24b01ec1648da3010a442c95b820f1b0e38540d081ad049a359c01d8e2307a249cc05785210cda16643bf83ed0c76449470352db80c64aac31184a12562021c1f483a50c4a0ea419183cd00c64b4e035859501864b1606385b6a56337a48d38dd2a557128403d82c925561ff4042910b041e068495892b7810a083c01883e907514ac67008e111afe0fb41ea824d25394aae16490eea46715042cc50ef87be128403d806b0c4a188c880808707d20e941d483ab00620c6419183cd246643bc93dc20f1b3d43be03d90eea467090c061820f018e3642880cd9d010a442c1078d7f035a093486ecd5b177702bc01d92aa873b49046cf41459c72111467a410f87760e22035c06b021e03040a2839d1a122f4494b92c4967b339c6cd8de701a61d861648152873b2cf40a2810f00d6490488980c1073a06340c5926717761d8486e8bd1220248cc348877f0cda02bc93a91c905922e1495885851a7d48ce0a7815101a60b246725101818201ac0a2818d24ce043c920911324f648cc057476197760e740c68b3d028a0584880876125a62f448e482c9170a161495b52d39c1a457486cc3d723191d860b09101177603040358145073a0634933818b167a1d840879241222602d4057866b0cda1df43bf86530d221ae437d92d121b22f4493480d302a60b246928de902624b74960526999ca33a46e192c0a1b3379c16490d8a2032eec060806b028a0e740c692670316490493d9100977703040358145073a0634933818b24824a5c6cd90dd1bce0b24934439d80d649041ce8bbb0182051493381d904961d8494cd0f31b290e765dd806b0ec2051494c8b3d021e490488980af073a43cc0c481d925b64b4c6918bd1021e01ac9209113015e19b43bf86fb0cd61df43298b3d19c604c496e92c11ba54b76003806ca5b705146e752d380d64a4e9208d94873b19b43bf86fb0d721a44889839d02a2053c008910f0592379c6fa8bd1258237a21cec0b50172058488792d12526379c6928bd102c605946f48cb318fe154c029839d0756028a949c2c921b22e145e8862f25254b4669f8df5214a0b241088153001e0802887d22f1b2d2eee03581452532043c920911301822eec887871303121b7c93392bf8cea02ba95dc62f1c294a26164855305ba081288cccef094233a2761ce390942427a65bce0d0c5e381a59ec14500d6030465b818d03163b0c9339119251243745e8929723920b2493a92b1167949d667a83dd19d143760c5818d028a043c0359241222634ac67390dd01a604c493a5289a482366c94b927aa4cf499c124824b1bce4a5c6fa5267a482365c6cd9297251544667618cb7031606340a2810f00d6490488980c1015e19b43bf86910d7243745e892972466499c0a6800f01a6081c88c8cf4a4cf32dc76192330cde1db4341866b0efa1a640c684b902960b2493352338cde1db4341866b0efa1a640c6806b2482365c9448d1ca1bb339c6cd8de701a648ca761ccb70316052486e80ad24d23b0c59ecb3d1a7d3b0e0359241028a49ec056814902c21d84087911302c6059495b83d707ba46346748cbd191204c48bd8ec31ab6084401d81a504021aec3b6865700d94ade84f928187a238aa31fc76d0c7d49ee8e583dd1b5149a60a28761021e01ac920911301824a5c6958ce71b3604c486c90cd0d75437665b818b031a01ac92090dd24d249e694592dea4d332dc0c6818b21ba05240b081450ec2043c0359241222602d405c80af0cda1dfc34886b90df6440486c8bd102ce34fc93c8d2d1b86154c1cd82050756022c10880a718d943660b08d2b02c6059465d8c8522f63b0c86c8d58a203043c0359241222602bc337876d0d0619ac3be86990ec2365c68e8cdd1b524afc8bd9280a1bb05840a28761021e01ac920911301824a5c6958ce71b36379c0b28249190a45ec8918d58996f0514087806b2482444c3fe9299196e063c88781d9049602bc335866f0efa1db434c868324d2437467791011a714376934806b248205143fe810f196e063c88781d904964a6488984a124f62f4469690dd19d149ee0a2810f00d649048898d2b21ba339a934c10f00d64904889814525321ff465b818f221e076412580af0cda1dfc35c8161029249a493d8e06a4d305240b0810f00d649048898761028a4a643fe8cb7031e443c0ec824b015e19bc3b686830de219b43bf86b909424adc5e88d2d19d2058c0b28cbd191245ec761821124d14ade0a38d2b19ce130c96a510f8ec201ac087818f21e6051406092971b9d32de0358145253249043fe810f2226062450782c9049202bc887866b0cda1df43bf87090d221ae45dd814d001e081c65b8e071c72) (ReplayFast.packedGroup 6 0x1ae43848e2323b60d9429081ed034215fc10351db8496021c18c8013074e081c1d5856f07f1205671c824b1c0e0f8403585d70b9e361c2a281a90a52079c40a836905060a1421c812719dd457e00f85871c720c0c5e88e0707c2021c03d8da32216361c127852917a2457c70351c38a462e628b6cd871c72175c2e78e0721bb15145bfc52917310c0e00f85871c7238541ee83031bde2dfc85acd8723b607fa5bfc01f0b0e38e45bf8da300f635ac8e18dbe9ad701ac96f82fa96ff01ec03580852216361c10782ff049e068414190b48607007c2c38e3907ba01ec12880af0cda1dfc34886b9060649046d1855305924a24103800f02990c0e00f85871c720f7403d8251015e19b43bf86b91b0e0c0c6d18553059206a410343038b0e007c71c83dd00f609440578b7f1b7e0c0c2cf8e3686070944057866b0efa1b04181826096ff0214336877f0c7619ac3be865f0b0e01ec926820b041e324410881a1006e0e46971808d0722051e0a380148b0f161c00f90dd22da35ac6fa824b168a01ec057866b0cde1df43b687090de24bc40ff8a0f16fe37aa978c01f168a01ec2c390dd22da35ac6fa824b015e19bc3b686f10cd61df438492f125ed4bce0438d290ada4bca694c0871a514bde6f592f5a1e6375a979c3fd07f212ec1d5836306320e9a694c36506d20c6425d8d29074d4bae3178e2aa5cf35f42918d8aa2db161c00f916d1bea092c86e8bd1168a01ec057866b0cde1df43b6870925d64b9c979407780ee35da973c6af0de22dfc97352f39bea379c6be91c31b654bae00f8b4500f6161c8b68df5049602bc337876d0d5e1bc4335877d0e1243745e892eb25e32f440358b7f25df379c17d92ed861a373a975d2e71c094b6e0358d7925b60bea974c28305fd4b9e125806b1b0637ac0d4852905fe0a0c0f3516d803e43742c38d6b80f618bc6b551678646031c1e64d6b84922d14057866b0cde1df43b687090de22f447068b451c562dfe04384c3097a0d8c1fb831907560e9a2c3d0dd17a2007c5a2807b00d6173c2ec8d6b1bea459c92087fd1b2e0bfc17d828305460c0466e84711a3a034c2229213233605242c38b7ea2cf459c00f8d6b1bea4374035916d0cce091412782fb1ae64b6e1868d76a2db021c1078031074e0eac10582110b9e2f442eb8545168a01ec31180af0cd61df432f870925c64b6c926809f0b6612f4973916d07f6360c2948e04a5cf15bc2ba916f029226726fac1d91be9459e6b590dd17a2007c5a2807b1b5235bc6cb824f22ce1a0c03582ff0506446c66e91a71b2935ae00f8d6b25cb49049364d6b803e0b7c33390dd168a01ec057866b0efa197c3178d6aa5c700dc04852db98e63214811c52922bd35ae043807b00d636a4105820f042200c40d683a71ad60eac811803b0122325a86ec4a1003e386c5a2807b00d643746ce824b015e19bc3b686830d5e4b6c5be8de905fe0a0c151911924c234b296dc24b00d635fc3178de922ff45fc17f50dd810a442c1078d7f035a093c86e4b7d8c5e386a00fcb7d003e021c5e883e9074a0ea470383ab0632388c1e985950b32166c29083f9203e0d926b3c3d922bd007e5be8e151c460f4400f8d671b4616642908b7d1c2a0f4403d806b254e37bc17f92db258a381c94b8d87048e452a962c3d1063e0d92953c5990a420f4403d8249015e19b4337877f0eda1a4435c86f10d5e370c1b28e07252e453c6c34d678b2a166c5be807b00d60214885820b041e361c1088023018609a46df824122ad007e5be8e151c4602ec05b83ed1c0e0c7c9628def1ace007c6d14dfb8efa148436092a70b21007e03582fb05fe2df470a831f07a2007c03d92db06ca14842c8859b1bf608fc6df92df861a377a6fdc3d1015e19ac336877d0efe1c2435c8dfaa5b70a0c70a83d100f61bc4379876d0eba19bc34280af048e361c1518d3924c244626b3c06b05fe0a0c03d910b041e361c0d081ad1ace00ec03786530efa18dc00a814725bd4b165be83ed1c0e0c7c05b80bb07a2007c03d92b11b460924057866b0cda19bc3be877f0eda1c2435c86f106ca14842c8859b1bf70fe41d58393075a0ebc1028dfb192245ce1089172a563442c1078d87035a09345dd8d66a1df08541004c898e120fe25bec06b0c4a188c5be85951912021c1d290ef075132265be8595003e3224250806b0c4a37a470882fb08de44942768d2d1023137c4085125a0b60c3484e4b7d803e322425086250b9e17641f683e91c024ac42389119088a12f42768b7c991301ac31286231912021c1f483a507521654877c02506464b140614c89a1de092496d84a1003e01ec88c8e1101a60f54057866b0cda19bc3be877f0eda1c2434886b90de21abc0a68c890b2a16642cd852125c2380494b8d7f050a06a40f34c899c220f5405d80bf016e0fb4700926319120802877c4a100f64494877808707d200941d450a1842e428296dc063003e01ac312862321de092496d808707d20e941d480c30b2a0c8c962d2c507994b6e250807b1c220f54057866b0cde1df43b687090de21abc96d85950b32166c29092e11c024a5c8a78d7ea5c30f541fe84bb06d14b6e03d84a11c220f54057866f0eda1bc4336877f0d721a44335877d0e12018c03580bb016e0fb47009263040232240a680cd00224b4e1b192ab8872048a931c1a10026))) (q (ReplayFast.packedGroup 6 0x51e00f83ef0b1e051c982924103fe365a982c01f07de051c2c78df507d60f3c0a192530cc14a668b78b9aa4a74c448b1c245049e35ca330c0691b2235bc2949162828f163c0a392412532365a0a3c58f003e0fbc6fa83e707d60f3c05d807b00d6175c2e785450cc2494c97e8147249a35bc127864726094bf6312862301120ebc1e48b6ca4a736748c18de9041645bc17d826717352db65b7857f16d919862c7801f079e01ec035814924a619840a3924d1b2e0bec1868d94828f163c00f83ef1bea0f9c1e78c75028e31ca929c58f003e0fbc6fa83e7079e36746bf8147849e051a330c037063e0ebc04786630cc21db43bf86f10e164362919c285231b154c59850dd87d6381270fc06501851a8e7088e2b0aa61a8a709c5d70b9e48ca45bc6910d72494a351c35f0bae173c86e8d828b1f007c035858f071e0f9c26986a3116e00948c68aa78c460f5c553909e916f1a8c00f806b0b1e0f9c269862307c20f4c7158aa7004b021c1d48323004a0e9431180c3018e409a351c58f010e007c1f383a900d6134c1d283ab0632135c21c86a3049201ec057866b0efa1c24337876d0de20d8c26c83f72319163e351801f00d6163c1e784d725fa22dc700914508a233a470981351c3e4a5c70d83d71c21387e6748249260635fa45bc01f0d46163c97e82c907a20e5403583cf09ae12e40358e0508a222dc98e81351c3d4c861838b60a63f01c4851d1ab033d163e3518249003e01ec03580af0cda19bc3bf876d0d221ae434190a30b1e494c700914507d633a426b80d30872114408981351c25163e85186a3049201ec057866f0eda1a0c335877d0e12007c03592df09ae10e4719931b1b0a163c2c38e01228a33a298dc06b09a6136493e4e3380d64b7c26b84391c1a4c6c22880d3022604d4719527da50640b62ca859b07f9163e00f806b25be134c26c84d708721a8c124807b015e19bc3b686830cda1dfc35c866b0efa1c2416484b91b0a06a410383930b0e4c6c93e858f0b3640b498ed0b719d54c6e706914519e9161e03d8586a63313641fb52df87d60fbc70650a38d46092403d80af0cde1db4378866d0efe0b2400f806b2146135c21c8363259f1ae4348807b0022004c0a6926385ba0802851c6a3049201ec057866d0efe1a4435c92df24a64c64032866f0eda1bc416492630402084485182151b69428e05b806500f602bc338875d0db619bc3b686f10cda1dfc34892cf00f600440a690a31a594c6696f835f0d46092403d80af0cda1dfc35c869124a635fc989d1832295494e164824900f6494a3aac7550f021e1c31852df8d46092403d80af0cd61df4384801f00d64c4c96f8e1b07de1654269859b1c224c5e26c83fca5bf0194351824900f602bc337876d0de219b43bf86b90d2219ac3be87090592007c0358dc325be4b1486c83630a420eac1c983af08724b2440d820509ae084405b83ef014a325a989c35f003e175c2e793131c360fbc91953138d46092403d80af0cde1db4378866d0efe1ae4348866b0efa1c24164801f1b864b7c03590d906c60e4c21c820709ae06a41f78d8ca5bf01ac98992b587de38aa86cc36323f20fda351c01f0d460e3c96f9317256e4ad486c909ea62f0e3c8e583d31b3d4b7e1f38087075200c4107806b07ce134c26c808707520c641d283ab071e472c98a86ed0efa1c241fb8d9e8d474b7c35183d707ba3842351d2df04a2007c03d806b015e19ac337877d0eda1c2437886830d4649046ce93091b3645141f58cdd09ae034c21c8451022604d46d0531580d64c4a984c31f2482367c96283630872133426c857507f91a8e96f8251003e4bc40a39315003e01ec3514d8580d635f48a283eb19b6135c069843908a2044c09a8d848d47094435180ae9b7b497c6de8cdf1ab304d408a46a3810a01ac312820b041e08440d081ad261219ac3be86c10d4609446d98d590076071c169825aa62b0944988c07b015e4c3c988531389ae10e41b15311810a19ac3be8653041e06b493b8d42a61f0214294930d841e0e460d09272828f021403d80af003e01ac91e924d0416083c10881a1028e4c2c1c88e00a6171894984c3eb260f135c8af84d2872319b43bf863b0cd61df432f807b1ab2321401d8390828f01ec057866d0efe18ec335877d0cbe4c1c01d91db1afe31cc18f8146a60f19b43bf863b0cd61df432f807b1ab631c418f8037028f051c04652f184a201ec057866f0eda1bc40358d9d1ade4c146cd914507d64bc466e53058a524b146cf52df803e4b7c70d92811b52021488582df0cce01ec057866b0efa194c5df52f189ae034c142843923352efe0428bbe9af719bc3b686af1b5202148858d8d05be199c0358d7b0346083c0ef8023005a0a0c142812119e94b7e03d806b07de134c26c92df24824a5c2ca8d9b2602166c97886ed0efa1c241fe8d9ea6070a148615301a5fa380497fc3d11c094bf61ec83d31c214bee121824d1ae54b7e03592dea5f3188c55352f79afa366c042820f03420782978c06b07de135c21c91ed22014b7e1f7928989ae134c31285d70b9e16642a0915f88a213c22c3c0d306070a148cd401f803e161c1818bd11c0e457c40a8def216b38e485a824b07c201ec0d491db8a5249ca40ac07b05922f4471c8e0707c2092c057866b0efa19bc3b686f10d5e2054032866d0efe) (q (ReplayFast.packedGroup 6 0xd7c99a85290a8a1bb460c877d0ade4cc286cc01f00f60fac1f783e71bce37d46f48529063e4b149a186ef1bef1dfc37d4c8586c201ac64283cf07a60f5c1e89289213d32161b0806b0c4a37dc26b84d32512199c8af8c84a04702140614c8580d6135c21c928900f602bc337876d0de24cd4336877f0df619ac3be87090ca6134c26c8e0d07ee0eac6428e011c6f021c1d24c85803e01ec71b83af258232149268d9a9bef0d8400f807b07d60fbc1f38667015e19ac336866f0efa1dfc3b687090df61bc46fb8d7d1afe363418f933f21b137de03d80af0cda1dfc37d86b90cd61df432985cf07de175c1f5854507ce02fc00f90231c0237dc71b8398a04701ec057866f0eda1bc4336877f0d22007c03590230592054c5c180cd0022034c2948363255633d2811c07b015e408c6bd4361803e01ec1b0919126964d046bc8de700ce2f446f493550cce37d4057866b0cda1df43bf86530df638dc9a1535580d616542cc934f0a42365c1239350a6970f541e89092a68346441b093550cce32dc03d80af17a219b43bf86fb003e01ec9a0934b181e4b0495d534b97a219b43bf86fb003e01ec6bd862f26954d5600f807b00d6384c2ca859900ce166c290934f26aa361c6b78249059202bc33583770efa2dec38484bf07f94d5603d9353849a4d46057866b0efa194c037800524e54d3e042820b269b09a4061519186c2007c03d83cf2322379c5e883ed1bd2199c6fa80af0cda1dfc34886fb268600440a982d1029d4d0e96083991b2e0ebc9268c7ea3230f3c1b0801f00f6464433380af268632da9a5ce151b460e6492683af19214d16336877f0d721a4403d909f1af6370c9a253499b0e4d1e3178d8ca6872f44336877f0df64d049a2862f079e02ec00f807b26854d16336877f0df61a441e780b70176007c03d909f1af60e6416483ab075a0ebc0a88dff192e058402b80a2a6874ac470a92c11b454d06335877d0ca638da8c8c3cf017601ec1f483ed1c0235f412680af0cd619b43be877f0cbe1a4435c86fb1bee0e640038dc31b3649341058c85042202426fbc24d016e02ec03d83ab075a0ebc6fb8c85249a015c6cd9191014938de003806e86c3007c03d85d70b9e0d7c1e98e371c26199c2a283611bde35e46fa8529015e3064335866f0ade1df43b687090de20ff425f933486c30d7c71b8e130cce0f4c03d8361015d4cfe96083af267b35bc9268c72a677363499cc5271c7935365be8e1486c30f4c1af8e130cde1db437893350cda1dfc37d86910cd61df438486530b9e175c2a28c0f06c2021c1d283a907560c641fc857506c90d8631284ed07a60d7c00f807b06c20d948c18529073e361c68d856d13c1303e31284ed003e38e469f8d7b09be35321b0c01f00f6001c008831f06c201b40a78d2d0326303a99ac35f06c60da418c831f262a460c70d4e3787a60d7c00f807b0bae173c71b8def1af24cd46fa86670a8a14a40578c190cd619bc2b7877d0eda1c2437883fd097e0da299ac3d3003e01ec1f48de9063e4cd496285271be54cd637786f10efe1db437d866f073202bc1d7824723ef31fc9268d969c6f0f4c1af807b1c6e199c1f880af0cda1dfc3489339087247dc05f801f00d64cd28fbc07b015e19b43bf86910176007c0a191f7028a4ac410784450342476c66d53398cde1db4378866d0efe1a44335877d0e12194c05d83d3003e01ec1b183690632001c00883a700da054c0a783ab05920fdc6bd81930a52346a880c66d0cde1dfc3b686910de24ccc1b14e3787d20f4c00f807b0c4a188c2768e37015e092412691011b0e35bc68d924d09be0f246398bc9875e2f2271bc3e9017e0f4c00f806b0cda19bc3bf876d0d221bc4999836306ca10e499a8cf399e6149c6c3844519b533ce71b844519e54cde05f93358246346605d807b005a033406b820f02a6053c1648d18a667007c03d8011063e054c1649100a32713c42288d9b19ce092c8c952ed80d6188c94b85951bce0bec97685b6a6631c241fe53238c4616cc2eb85cf264636ca997c4d309ae18942ed85cf05f60bfc278830d08a60ab2996cde7228a11446728ded01a604d4995c0af226a044a994c06b2511051e15182fe803f051c00f806b09ae134c3129327892613c2992c0c71c3d163e1e985950b32166c290858ea5b70f841af806b09ae10e496d8319063e4c548c18368a62b021c1d452db87c24c522c7c369203e0ff20a3c58f003e175c2e7862307d60fbc6fa81471bce437496d8db30b6607fc991c5a10a8a4bbe52f857f14c54b6e035858f003e0fac97781478b1e007c1f78df507d6175c2e78623028e37ac96d85b303fe360c2a2852914ba15bc52f52db80d6163c0a38deb184f0bec1868dd6828f163c00f83ef1bea0f9c311814725b616cc61381ff1bd236bc2a985a1058a2e7a613c01f07de188c96d85b30b1e37d40a3824b07ce0fac1e7807b0bae173c2a28c27260a02ba988d2990aea2e7a613c06b1b6a460c61353058cde1db4378866b0efa1c2418f92c506c614a421c8d73099a168498b52db8b1e007c1f392db260a37a48798dd2a60b4c142c7801f07de37d40a383eb0c46154c9888b990aea16bc5cf53118bae173c29d5305858a051a96dc58f003e0fbc6fa814704960f9c1e7807b00d602bc337876d0de21abc96d81a90a524b140f392e91bd1) (ReplayFast.packedGroup 6 0x490400f807b00d6205426b84d3087200941b18d7b00221d8240ac01f00f638e46d1881524ea3852691c35f06c249042c78d231bdd163e03584d709a610e426c858e9a47007c0348da3254e0b246f18e14994332dc1b0924100ca007c03d8d2324f202bc336877f0df6303c6cb8df524ea37a40438ca0981f12e43178c0ea39b0b2426f8d1c9a4732dc1b09241003e01ec2ca859b1a4644dc6924821875e208289bc4b91a7a491a691c361196e166429085950b36490425c835f003e01ec034862509da348c6d38d1d015e0b243e58de3901e4732691c4df13c220dc9564cb786c249040358cb705fe43cc14182a31bc6373c67181d8984f309c69c4ce380f6365412580af0cde1db43418ce3245204c46914dcf87da373a713d211033d378e65b836100d60bfc151828305f60c048799241003e01ec6f181d91c4e44dc1f3919d049602bc335866d0cde1df43bf876d0d321bec378868324c610e426684d924ea34b46748131033d49d618f92c0a4c70d8c008831f022e33a28cec36121e64a4a89bd0b51b45389e1af801f00f6173c2ec84b917ea11c412580af0cde1db437891371c4d378e65b836121e60fbc6ef85d9196e0d8403582ff0546173c1af83ef08e218942769241003e01ec5fa8de3015e45440fe8c11097e2fea8a8cb81227712fc5bd4de387d232dc1b0806b05fe0a8c337876d0d06378c6968ce90262034c85bc4450225378e337876d0de219b43bf86fb196e0d8403582ff05460bec05b80bb00ca007c03d831f258a0d8c1cc8521088a0eac1d78591259231a413380a497eb17642e7835f08e218942768d1d19ba137c2228bf4996f378c1b09241196e007c85b91339b2e379c6fa8bd122a237a285bc361248232dc93c807b015e378c00f8623268a18bc6ff82c9170a15bc2d78b869bff368c1f58d9a9bc70d849208cb724f2007c03d80af1bc619b43bf86fb1bfe37bc6fa83e71bd20c7c9a14dff86c2490465b927900f602bc338875d0db619bc3b686f10cda1dfc35c86911bc602dc032801f1bfe0b240a98011001e0d94100852104224b326ffd2411b460f9c6bdc66f0eda1bc4335877d0e1249046bd93091b39378e65b8361003e01ec03580af0cde1db43788dff1bea42dc6f18dc8a16f12e41af85cf0bb211c467284451c4f2fec2bf83689bff01ec057866d0efe1a441af84b907e202dc05d836100ca007c71382c9259605440a9862f1bfe058406680d10646333c1d3805b069a03fa713d2e506c1378e032829703d607c40168521025210e41b44cb786c2490400f807b07da32dc6f38d9b1ba70b2412480af0cda1dfc34886b902a2054c0079262996f01ec6e980af196e378c1248dc89bc70d849208cb71b2934f631284df09da34f26e9ccb707d20fbc33587cb0efa148438485910b360ff46ef83e91b9235ae25f9100996f0fa41f78361248201ec65b8d6b015e369e9578d249ad732dc1b080650f9614840f882971a4a34e466a8445220132de1b09241003e01ec31284ed196e02bc69e84df1bde09246d14d3d970230440fe82ef1b2d32de1b080650cd619bc3be876d0e121a0c3e585210b2207c42cd8283052e2784613d26119dd1f2e337876d0de219b43bf8691258a0d949998de886c301ac2ed85cf06c20bec17f830d055a1f2c1e78c27196e384c8a28e26996f07645a283e1216d309e1e783d3265e4d2a5dbc5531b291f2e6138bb706c201ac17d801f0c4a4cbc27687cb1a36361c26f8c11106e44942ca8c130ade07623e5c06b05f60b7c00f8d3d1bea16543e59124976f2edc613c36100d6309a5dbccb706c22edc0ec806b05f60c346bb806b05f60c3469e930b1b9d34f66d3862509da34f46b54da780d60bec1868d229a7b01ec12780af0cd61df4384801f09be30442b789e0996f2edc1b081d900d60bec1868d7700d60d8417f828300f6093c2948c7c976f01ac1b082fb061a2edc6eb4c7da26602ba5dbc36107da01ac17d830d1b9e0d8403582fb061a35dc1f7836100d60bec1868ddf06c20fa405d806b05f60c3403d8bb7048e32dc6e9831f18fa4b1265bc5210a4e1644133820b1b4d31f603582fb061a007c03d86ef0efe1bec1cc83af1b2a493463e4bb780d60bfc14180af0cd619bc3be876d0e121bc4357883b169b0d9400981e69077148429385911a7a166c4f0436186c22d346f548399bea35e42eb85cf06be14a42a288391076030a50bcdf5063e285a5a6c361003e01ac2ed85cf176e0f3c65b92891bc638145e89145056249d4715919d050a16145a64de387c238aa65bce27168a38e41f083dd1bc632da713c3cf1c262f4489d8e22976f0d8403d806b1c4e2edc9448667015e19bc3b686f10d064a7496d8d851c4e0d845db807b00d64a2433380af0cde1db43788683253a4b6c26b84390972161c98e529d80d6135c21c93351c652ede00f85d70b9e02ec1f583ef07ce4ad486e8d831c2215142948c191706154c172856f25e22edc60d915f84ce082a713c07b06c2389c8af90d8a32314f41bd515f80d6384c2ca8067269e360c6cf824d03524a72713c3611c4e43669758e229c4f0d8403d83e907da38446c18e05063e0934057866f0eda1bc41b28c858a4e389a1b0c361190a0f3c1e983d707a24ca484f4c85990a35e41b0801f00f601ac86c84d709a64ca421c84d90cce37d499685d70b9e))))) (q (q (q (ReplayFast.packedGroup 6 0x2fee03d80af0cda1dfc348866b0efa194c1cf8077003e050c5dfcca10c5e2eee92a8bbe9087175c2e78e0d0a8a35aa3b3c0250c460e7c2d98077003e01ec6d78db31b8a2eec1288085221602bc6b9866f0eda1a0c3b38bfb00d6135c231843908a236f23b3c02507d62fea1cfc077004a01ac3b382ff073e4be41488dce873f00941cf92f900d60bfc141807b07da35f412091c7015e46d46cd476780ee009400f807b10861d9c92092f903e60fb46f38d9b015e0b24336877f0d221ae40a9800f21dd1d9e01286230b6e320a3a7c7670e9d320e03b88430b2a007c03d80bb07da35f46f3824d015e19ac337877d0eda1b043578c830a4216442cd915704c20844175820b050642c46cd4c839afa453c97b4843804a0e7e6d983ed25f101de012801f0bae173c311835f073e16cc03b81ff206e15146b582631ae614a42b78c1880ef0e7c671924124f2007c01286230b662eec03b807b015e19ac336877d0efe1c2437d8d491bea365c2d0927510860fe46418de89a930e7c671924124f201ec057866d0efe1a44335877d0e12194c00f80250c4616cc5dd807700d635241648bbe9a9336a42d083fd0c5e13642698da299c700941cf8077003e01ec33380af06be173c2eb85450cce188c2d9806b0cd619bc3be876d0ca61bc435793350872135c6718d6b028a018c6a44d6b8b42098a6a4c43900d636340a2806f000a077c141812699c736bc60dcdc517f718bc6df439f804a01dc97c43619bd2154c60e4077803e009403b924106c207fc93c807b015e19ac336866f0efa1dfc3b686530d221bc41cf82c5177f007c03d8153000601ba5ddd2431b8a2e14330c56f170d0e7e31185b31b2e36446d485a1183a18bc2bf8da3258a0f9c6ce436187d20fbc03b924106be009400f806b0b9e17641b082fb05fe0c041418291054611c4330839f047e1f2c5fd81fd16f50e7e012807b015e19bc3b686f10d06498c3e58ddf073e4b1a3e5cdbf088a337a330c35f1b46367466e831f2236111434486f706c50d861f4802500f6188c1b092a10f950d861f480772482009403d86231b2e364412187ca84c730742bf8c1a80ef0094131865700f601ac05783610cde1db4357866105fe40dc14191bb00ed198601282630cae0d840fa807b015e0d7c2e785d70a8a188c2d98bbb0cc2361c6bc8d8d07ce0b24982918325312eee0fa80250cae19849a38d788cc301ec057866d0efe1a44335877d0ca6007c0a1935100de14a40018df524aa054a32bc66722c640da1b0c0250286098c1b0807b015e19ac3be865324a62efa1b0c35f0cc236a2131c3ef004a01ec035836105fe0a0c1318d871b7e090405791b519c5098e012826303ea195c35bd187048e35ca32bc26300d60d8417f828305f60c041f4802500f602bc337876d0de21abc32b839f216235fa1cfc07b015e19bc3b686f10cda1dfc37d866b0efa1c2400f831f258a0e7c1b185210872164435b859b03f244ec1fe46579b6a0c7c1b18dad088a469c66f426380d60d8417d830107d202ec012807b1776083c105802d035a08446718d49048235fc6a1803b00de194c32b877d0eda1bb436292c504c614848e84d49817e00940358db51a920c7c01d806f0ca61df43768363087211140918cde99c702ec03582fb06022eec1058211015e19bc3b686af215a01ac17f82830176451c6b94bbb9b2235bc12080af26a237ec335436187de02ec00f807b06c237bc9588da30ec30b244fa436187d202ec012807b0ec20d8410781ad19c635e46d78d5104822eea671c02500f6188c97d87cb815e1f2c2908cb78b6e16423b0c3e9016e02ec012807b254202bc33587cb0efa148438485910b360ff41fc8d6b075637a46d783af075a455c63f91731bc90d861f48025003e01ec0358d911b2e090c057866d22021dfc21c84450d224cdc66e402580d60d849208761079e309c65b9283168a338c6fa83dd0049338e5a2801f00d632849858e04996f309c1e783d907be00967118e11004a134a613c3cf07a60f5c1e8934b213e134c94b80251c01303e86e87db181e37ac3178ca0981f38ac3edc3ed1c091d863b0836125ea1f6a40ac3ef1c451f6e3b083612482007c03d8deb1ba6367a3b0ccb706c2490403d806b0c4a1d8416f82ff05060a8c3ed881525da076460784d709a610e48c94c0f80f6368c613824b227120563ed876106c201ac17f82a305060bec87982df196e490400f86250972338c2768df5252e1654695912509be20da3edc76106c201ac17f82a3196e173c2ec835f233a1f6c40a90b5107f135c269849308d92056879858f1bbd1f6e3b0919d06be0d8403582ff05460a0c17d90f305be32dc920801f0c4a173c2ec84b919c613b42388df522a216548928267107e07e43ed4761996e0d8403d806b0ec2499c057866b0cde1df43b687090d0620546078d7b1bde4c2c6f34d7ba482007c0358ca109ae134c71980251a460b245c2855326163802691c4391b36118c2288cdd1b42034c09a81129943381c6d18e3917a20b249528e14981f4a5c98d8e06902b01ec65b83610ec2499c057866b0efa1c24920801f102a303c8994815996e0d8494b927d09be34aa3b0ccb706c2490400f807b00d632846919279015e19b43bf86fb0ec2365c6fa8def24ea134c0128de88ec319bc3b686f10cda1dfc37d869106c2) (q (ReplayFast.packedGroup 6 0xfa41f783ed190a198468688151c2242cc0af807f19d611c4066844516f60bbc6134c85803e0fb41e780bf017601ac5dd8d0900fa0924859815f015e339c06680d90cde32ec3b6812d0d06044469182851af9198600f83ef07da0fa41e780bb072e01ac2e785d90cc229146858e1500fa0924859815f19d211c4066844516f6309e176919a8cc3309c92083ef079e02fc05d806b0cc242cc0af802d019a03640f68521258a0e7c37982490eba368c66e8ca90d0a111496c466180fe309c920801f079e02dc05d8cfd049219841cf80af07560eb41d785210cd6341c63585910efa015c052865304ce480c0374c27803e0fbc1f483cf017601ac6428d7f148a342c70a824d00fa309a642c3ef079e02ec0358c852166057c016820f19e609246b5c24d1add33ce18f807f073e02bc337876d0de233cc1b14c85803e0f3c67d824d073e290e2938d12872f007c0358625072e341404190cf02be008406c8aa9003e478c682808300d6057c06c8cb3025a46e48ef83cf07d20fbc1f68de91bde32146f34397803e01ac31283971486338e6868bbf8106433c0af802101b22aa667180c294870e5c00f806b0c4a290c55492971a12020c867815f1c3e03646714aa9872e384c5e88a430b2a16642908aa9049201f40359289269602bc335877d0e122efc9a88d7e977f166c8ef839307f1290e1cb85950b3616642908aa9049201f400f83d30b1e02bc521866b0cde1df43b687090de24b841fc8d0f1c2a0eac04183a4872f007c1f783ed07d20f3c05f80bb1552092403e806b015e19bc3b68683072e348c5df8d0d102a42cc0af8ceb019a03646a4c44525b23302691c01f00d63424859815f19ce00b406680d9197604b495c8110977f007c0358a431a163854859815f19d2033406c844525b232f21cbcaa900fa09241e780af0cda1dfc31d83ed07d202ec1cb8c891b062efc708439780fa007c8ef806b1a1235f4700815f03520e5c06680d9002a00e465d4c89803e0fbc1f483cf017601ac5218d0b1c2a35fc613d0b302be33a40668bc3850a2f0a554c01f00d6189455492411b3e33f46138083219e057c06c8c891c3e338e06381809913007c67e90b319ba020c035815f01b232a4096803923be0fa41f783ed148a368c5dd8c85872e320e2228c1d80da0d8c60cd0f10ca52fee00f806b1a0a365c0419148955301ac5548e130b321654033835f0a424d3c8e58d9f1ade01fc1e89352955302ec1f483ed15522eec522824d177f01fc1e7801f015e19bc3b686f11486343440a8c85216645346754bbb803e01ac68491491b352aa600f806b19f645246b74a45803e01ac68591491b39290e8ef83930cc301fc1cf80af0a4219ac2c8877d0b3632221cfc07f0c8e4b121cecd791bea175c2e785451bce14a460c42e3860e2d6a012c2eb05c5007e012801e80ef0c1c171401f803e01dc8de8e2a804b007c0128361879e4be200fc025003e0d841ce866103b207fc32b839f0bae173c4fa8a450afe07e42a9856f14862aa43edcbd10a8919861ce836100ee009403582ff073e08fc330828300f6360c15192f919d61f6c40a80d3178519861b0839f047e01ac1ce82ff050601ec8db439f873a0d8403b806b05fe0a0c17d83011b3e021488589af041e360c10881a1048243ea1cec0771bd60e7c1ce8077004a007c1648b850c4616cc3308e2a873f0e7c92080771b3d0e7603b807b06c200941cf924103e602bc336877f0d721a441ce8deb00ee009400f807b0592203c0a98151001e03440b082010422085c1098cc1191a357c97c8059016e0282421d1a31b191d9e106821122ad0e7e1cf8077003e1d846f5439f86c201dc6c18d9f1bd60934042820f041606841088c8286c301dc0128db880ef009403b83cf07a60f5c1e892f9213d02a61648285165101de012801f0c460e7c2d980a903fe40dc03b85a1148d01de03b8025073e02a40ff90372646195c03d8d73015e01ac337876d0d5e0d846c88085041e0bfc0d0908886c32f446da801f0aa62912054c0250c460e7c2d98077003e01ec0358767177e02a4920927906c202bc337876d0d06210c2d0862f170e32841648d2309ad210e1cf80a9248249e403d801f00ee009431185b30ece0d84057866d0efe1a44335877d0ca6050c5dd40a9873e199c3b380250c4616cc03b801f00f602a46fa8d7906c216846b580850a42455c9398211237d02a61cf866700f602bc335877d0d821d9c01286230b66007c05485a1170e0b9413040a9908602141cf866700f602bc335877d0ca601dc3b3909f1b1a01bc03d80af0cda1dfc37d8691003e00d40038003000a00dc1cc814f1906325c1d58161042202a2421c39f0cce01ec057866f0eda1a0c336877f0df61ae4348801f00ee009431185b30ece210c5e88bbf00d62fec26b8d851c664bc423184390b0e49a25dfc767004a188c1cf85b300ee007c60e924124f22efc1b0cdf51bce365c2d08bd106c12efe03d80af0cda1dfc348866b0efa194c92080250c460e7c2d98077003e050c67183eb177d338e7068d9b0b420b245c34c1d803e01dc1cf80250c4616cc3b3884317a2199c05d807b19c637d46f485a1183a455c2a982110416365a671c01f00ee0e7c01286230b66210c1f580bb17f6083c10581a104224d24641c07b015e19bc3b686af003e42b40ef828305d5) (ReplayFast.packedGroup 6 0x84412e85a11a1920c6035806702420a0c1d2d10d03bd051605f815b23be051492083031b0a020c035815f01b242cc945835f22ba0e946718d9c874b4a2c03f80af0cd61df434c865323be42cc2c4808300d6057c06c90cf02c20e942a990751a7e1f2e18381988b13210c67a43039b6a36442a98dc4828b02fc3338c85010601ac0af80d9019a00b42e790b306be1764644883f017e199c6428083216601ac0af802d019a0364644835f22ba20c4057866f0eda1a0c2c480bf02b6199c64290b31062020c035815f019a0d7c8ae83030f9647141088144906317642e7835f08e2175c2a2807f1c3633a470a9183088a20c20a2c35f0b9e175c2a28145215a455c294916f05c231f23e5cdb524be337c3e5807f23350c0e6428083216601ac0af802d019a0364644835f22ba0c0c9178aa900fa4c4a644c20f1a5132161af915d003e34546c28d0b19f601fc987439799ce0e5c65d4a459afe33a465e8397850a04b48614303863e0f6403f92fb010601ac0af80d9019a42cc057866b0cda19bc3be877f0eda194c31d86830d5e0c0c1cb858999b6329c8cc92d8872f020c035815f01b2033485981a9002a00e464d828521610c0e041806b02be036485983a4817f02fc0ad92f8817f056c03580bb079e0fb418190b302be00b406c820f03e602fc7008ce7197601fc64240bf82b602ec035830302be00b410781f301b242cc05f839703da14842c441f3a54207cc6c8458999e6367c708807d1acd0e96654839f19b90e5e05d806b02b60c0c0af802d041e036406690b3079e4bec522807d015e19ac3be8653072e33ac660839f825a46121cbc15b25f602ec035830302be00b410790b3019a0364522807d0bb6173c1588c89062a0092181c01f07de0fb41e78cff1a1634346878d09048601fc1cf80af0a4219ac2c8877d0b361c244f08cf682b7007c8ef806b02b60c0c68291e31bea020c0af91b9005e0364659812d072e01f412585531bd20ea41e79120872f2fec181c15b00d618943118589060649045df8d85010e0e941d491671c3d0c0e181815b0b1201ac5df83968d0b33d46d48d8d050a348c86286849af718bc8494b45810601ac0af80d9019a42cc8ef807f07ba154c6b78ca91af63372554c08300d6057c06c80cd216636a471c8d2300fa2d1489c458f8ce202ba1cbc01f00d6342468a930b072d0c0e0ad86670b12007c035858f09ae10e4181838f010e0ea4018802f0632423468a8cfb22fa0f841b586f50e721acc107801f229e33f22c7c15b0b12007c0358303010e0ea4017908d0b1d0c0e2c4806b1b422efc5544145810601ac0af80cd216633d40a283029b43056c333858900d62efc1af915d003e345467d8d0b0a520e7a5dfc625177d361600f92c2977733749098d1c9553007c68645898b122aa405d801f23be01ac95a83e71a1a38440af8553005a49ea554c15b21b216261e780bf0176056c035858917763614920928b155242cc0af802d019a03640f68da1071e2f448e58ce7197601f40968dbd815e36b60f5866f050644ba6d0c37507e136162c4815b0cce36125ddc0bb23be01ac96f930b07ce2eec2a98e009b0b0f3c05d806b155242cc0af802d019a03641078d29071e2f448e58d7d19ce32ec03e8d7b850a04b48964d29879e477c522807d015e19bc3b686831a46154c6bf8ce917f232f2691ccf5199e2fe46c64a45879e02ec0348a451ade337403f8285015e44d48d84aa9879e02ec00f91df1a1234545e8919f1a1648f4926820b00fe33e46358211015e00ec1d791750121162605f80bb02b601ac55490b302be00b406c820f25160bbc0f685210b120f9c679c3cf01760e7c5228ce399d232f4663c07d190b00e409691208b13056c55482ef017e02ec035815f005a07b4290820f25160f3c887807d015e19ac337877d0eda194c3788365000e483c03642ef817601ac0af802d041e036406690b305de0f9c2c448438aa633722c4d28b079e477c2c48c8300fa02bc337876d0d06210c2948cf5199e2fe614291ae8b130f3c05d839f1c3635fc5228ce90b1232f2177d0b30b9e0d7c2eb8545017601ac0af802d041e4a2c06c80cd005e0f3c8ef85d907e211c41d383ab190a0bbc887807d015e19ac3be870907f20fdc26f8bf90ada34fa5fcc4bf17f132169458e391b46361c6778cc70b1301f40d48285025a1622177d28b23be0bbc641807d015e19ac337877d0eda1c2437883f725e612ec67a830386063632641cda90a5235ba177d28b24da01f41774aa9803e477c68a8aa92482320a554c01f1a2a09441e791df19f614a45548c83a33e309e1f383969553007c926916918d5163e68a83978c5e343a177c0af0cd619bc3be876d0e121bc4694415b803e01ac312815b1a0a020c867815f00420364554801f23c63414041806b02be0364659812d23720f3c1f483ef07da37a46f78de7063e320a0adc01f00d618941778ce305de0e5c00f806b102a163c0ad8e13184e4c2c9a5415b8b2a007c0358065252e387c82d8d0904d2056a613c2ef0b2a16642908397003e01ac2ed85cf1c26019c9a7905b004a0ac4859866199f609348c5458f8b2a0d7c1e98e130b1e198240ac6250c46020c040808718d60f244108d0a8cc3007c92080650b3601ac70f905b04d2056c687929119ed0bbe1cb801f00d6173c2ec80bb079e))) (q (ReplayFast.packedGroup 6 0x136c62c42ef828a02fa0fbc145222636740fb8da907ba0bbc05783971b390bbe6ce8da907ba051417780ae898f16745a943a9a15e31d21cbcda907ba19bc3b686f1221e451426b8d9b08720c7c641836a85df36a41ee866f0eda1bc49548dff063e320c1b241f7803e3114064806303ee384c2cc80c3004e0ddc09141f79b3a367c1e8814522260fbc1f681f7015d07f602590d483ef36746cd831f19fa368c25083d1003e3114889866d0efe1bec1cc83ad075e366463a805121a905160a28249048e35e20a2cd6b1b2d02fe1f783cf016e444c057866b0cda19bc338877d0efe1db43ae87090d221abc36d80bf028a07dc14181fd23be34146858d0d19ee343c01284df07260fec2cd827083ff12846ef41fd879e02bc336877f0d721a44335877d0e120fbc05b827104da166c108815b059237ac69289e11bdd07de1e783ed015e19bc3b686af03ee33ec68481a91486079a0fbc3cf015e19bc3b686af0cda1dfc35c869107da0fbc05b826d0422056c1648d791bce37cc0d4852703cd056e100800f0352054c6bf84a11b0d05161f780b700c6007c0a2828302b607dc61c415b816e018c00f815b189e07de03a80190241056e05b8063003e048400c8d1900ea13420a2c30107da0fbc1e7815b0d7a33ec6868d0f028a34220adc3ed07de0f3c6bc8deb1bde379c0a2c1a91076079a05fc6710eba1cdc336877f0d220f3c6cb8d9d19fa367c6d18d1d0942137c2638439266d01ae1f78e12803f02fc0fb801f00d60e5c0ff406b817e07dc00f806b05fe0a8c14182fb060249040438145219e057c4188bbf02c203341f48bbb049607620a2c06b017e1aac00fc1f7010e01ac0ad801f02be00bc1d483cf07d2195c33f401f83ee056c5e880bf003e175c2e78cfb1a1233fc120814503b215141f0852923161f448e341f7817e0bbc03582ff05460a4417d92410d6e0c5c41f808300d6057c06690cf02c202fc88182ff05060bec18091df0c4a2efc9078bbb0302092c0fe81f703b222c444483ef013e099c27688ad11722a84459483f817e01ac17d801f23be361467e823f03fa07dc67f883f0b2a449413387d6907f343467b8cd10c4a173c2ec83ef07da343c23884ed253e342235bc0bf05de01ac17f829105f61adc18b8831810601ac0af80cd005a433c0b080bf05fe0a8c14182fb060249040328bbf241e2eec05b83cf00fa43840578dad19a91ade05f82ef00d61aae17f8291003e340a342d22323820c3415642ef817e01ac2ed85cf05de0bec17f830105061a1404190b3219e057c1568161005a0334186820f0d6e2eea342c0bf00d60bec00f8cfb0482475c67f42ef85de02fc8ef86850b0a0762342c2ef079e056c97c42ef85de19fe041806b02be033401690cf02c242cc05f82fb05fe083c1808283241e2eec03e80af0cd619bc3be876d0d321a0c0cc811119a90bbe0ad801f19fe342c67d82ef07a23432177c01f1a1601fc05f806b015e471c3378cfd0eda1abc8bf415b817e007c03585db0b9e0bec17f830d23c20ab205fc01f00d6056c05f8d051b5e020c859815f005a00bc06680d905de37a45e883a9074e379c1e783e907ce0eac5fd820f24f237d403e8831015d0bbe00f80bf23c63414041806b02be0364659812d019a0084016815b23be01fc1778d792482365c0f985531bea36f4322c3cf07b24a5c6f342ef82b602fc6d7801f23c63414041806b02be0364659812d230a194c3be867f0cd6090403f80cd015e044c1e783db0872135c6f740bf82b602fc1778065248207cc1cb8bd1010e0e3c00f806b0c8a427c684815f005e0ea41f38d7a8c8b021c03586850c8a057c01780cd01b20ea41d383cf07ce0eac60d86ab106202bc03e8cdd220a368a418c66b0cde1df43b687090d061d9c6758d491c451d9e2d083f88d5736a467a8cc7199d191600f806b19a2444c68a83e1015e19bc3b686f10c8a4c5418c83630872111426b8d0e8d0b007c03590b3222634541f080af0cde1db43788645262a00bc18c92d28c8b007c6138d14872f0fa497c42ef82b64bec05f8bd1010e007c03582ef1a1235f4859815f01b20e5a177c15b017e4bec0a2808700d619140af802f07520bbc1f390d88c8b4bec0a2838f003e345467d917d07c20e7e9a8864505d7002c0f0414597a2007c03583e9256e4c540178323211a341c6848cfb19fa00f403786530efa1aac521914e817f02fc17592411b0a020c035815f01b2056c859928b028a0e7c6748cbd1b3a00e4096807d215202bc1e78aa71c210e7e05f82eb24823614041806b02be0364859928b00fe0e7c41880ae873f477c92085890cd61df432986850aa60e7c65446858cd61df4329839f199d0bae0ad80bf028a199c3b3808300d6057c06c90b3148a02fc333815b028a1d9c85985db0b9e0ac434282eb10630f7494042eba38a01fc041806b02be036406690b3015e19ac337877d0eda194c3418d2310620bac9478cdb25ae329a175c07f015e19bc3b686af0cd61df4360865f0422477c12e90ad0ada0bac93981e5072600140d18285012233641138c689063337c6568bf91ae51a16041806b02be036406690b3168a1a123b3c01f1a2a361467f8d0b1a1233ec03f83dd010a007c8ef80af0cd619bc3be876d0ca61b04357883119a20a1463e81df0ada06843b34831810a007c418802d041a) (q (ReplayFast.packedGroup 6 0x37a46bc8df51bce475418f863f19ca034c1ce85531b2e47dc91e8d51008243aa1cec5cf1af203047098df51bce14a400f8c4f0bae1514312839d173205244ce91ef02f518fe6bc80c11c2637d46f385290b9e175c2a286250212450469284a1073a154c6cb91f7249a05940be898c83ef173c05480c11c26175c2a280b90bb607dc6bf8e1b2306206c0608e131c360e5e0c592ba83ef02a40608e130cce173c2eb854522ba01ec05c86250bb60e5c158882103ee07d491e924d0416083c0be821103421aac4188d7d19b6346c99e8d43063e034c0b28041002a18fc0464831850a476c67346ab8d564b9c8ca86ab965e2d2c0a4895283ef173c2eb854503ee1aac6be8d6f1b160b242a991c29043173c2eb85450c4a363467a8e0d050a38f42938b2f169649540a4924d02fa254a40dc2b119d20a145978b5105920b942b78d9d1676457c5a946ab850a1aac1648cdc83ef07dc40ac2c923191ffe00f8c4505921ffa1cbc0a90182384c05c818b10060e5c408910e8fa301048bb40a98152007c40a8c38815302a400f8815189d02a603d87d1015202141058211249a48f440a881a901f203c2bf8b549037007c1f88c54902b02a40428811900e083a1f8c01f18c60f741f8480f96962d441c98b4090172534172894e900f03243394803803e318c3fdc62f18b91f460548085041e007c3fd80b70fa219cc61c47d181521fec1f680b7010a083c00f87d10ce6313a3fdc085041e008c9a785948fa301ec054808504160844926923d26021f4470980b7010a19cc107463f8c7e198a3e8c01f07e23152339c0230b0f006c03a43f1803e310c62c8c41185e093402083af017f492c04840a9a226189405f80a925861fec33985871bd237d42a983f1260e19fe1af8a0f1061161e2ed85cf0562051416485871afe33a470d81a901a60a14598862f0afe38540f383eb09ae1acc21c87390d0e045a2c3c2c906be176c2e782b1028a161c1f8867f170a16242a982851b1919fe1af85870cfe1f421f8c3eb07e11f462509119050a361a2c3c2c916522cc41ca84a10b12154c6c68e3925be135c21c85868ce71fec05492c30b9e007c2eb85450ce6313c6f48d791bce37d403080c90a52154c3e8839c8ce7173c05485d70a8a1fec96185db017e0ac416486731afe33a470d9183050a2cba339c7fb01524b0c2ed85cf017e0ac40a291130ce51aae1428ce719ea16245bf46738592457440186730d563632339c1a9050a339c67a85890a5219ca401c5cf0bae15145988b2f0aa6363499c8e0c8fff007c6218c372466318a3fdc0a92586176c2e780bf0562365c6b78cdd1b520a140fb930b257919fe26b845121150bbe1bf83c283ef175c2e78d9b0a8a320c1618b2e8153176c2e780bf0562007c31286230152477c6828d0b187233ec67e8cd11a1a0184064828503ee0fb4061808105de20520fbccfb19a20a142e785d900d634242388d0f088a0b0459340a9817e07dc33f806706be0fb42cc80a906ee135a054c5db0b9e0ac4312862301520324061808107921fec6f48a0f1bd6208463f47fb85921fec407881b101644641c982851afd19fe2ed85cf0562051488985d900d611c433f8de91bce37bc6728445094228ca33fc06b1c260b242ec85cf08e20f3c31284ed0ffe446433f80d31afe38045e18e148fff2ca48a88d87050a33ba33fc3cf094244646c38d3901a60a1459580af0cda19bc3bf876d0d221a0c0a68193022102a62ed85cf0562007c6218c37189e134405441f78bb6173c158801f0c4a188c6228d971b3a35bc66e806101920a140fb83ed01860204403880305df0f241c987fe83ef33742e785d900d6366c2388da3088a12845a140bf83ee02fc961867f05de45141af8145102237a45078df50aa620c66f78d250c4a13b46f584df182120468a2835f2586444c4088d7b10470f743554811a28a0d7c76186568e6f059464b46579c72189432b42ef8b9e175c2a282ef0192018c39b8de91af2379c6fa88390a52154c3e8cb99029226748b580748e6f18943e88e1b0c5e1cdc70a47d18c4a0e5c39bc4d309ae114c278439785920e5c2a9862f22d90e5e2e785d70a8a383471c84a1072d195e27686571c551ade2a993108cff07dc05f83cf028a444c1f891450cfe37a46bf8e011c360b2429480af0cda19bc3bf876d259e482233fc0bf222607dc17783f1228a0f3c0a2867f1af2285c6f3467f879e02dc164867f170a154c057866d0efe1a4435c92d102a119fe16483cf0d560f3c05b80631b1a34fc0d480af0cda1dfc34886b90402081c1088393214a053400180d122ee333c64b805321a90fc61f8835f0cfe35346f4467f8c4a13b41e781450cfe37bc71c86aba1ce22da33fc4a1181e195c6928df509be154c6084657859218bc5c084df1a7d0e5e164862f26762e0a177c01f0bae173c6218c4f18aa318c1648553170a13448a2854516fe314a05fc063028a007c312862305de477c6858c391a1a33dc06480bf1c26030c8a28081102a13b468783c90726137c41142ef83ee018c00f82ef1c2645141cb8c5d0192030c00b801f18ba018c03a43978c4a4514276835f00c6007c1cb84d1141e128406482c91c2234b440880c2872f18948a284ed00c6007c1cb82c9189e37ac69280c909be20dc061439780c6007c4078b8122a2030c22b80c918b6) (ReplayFast.packedGroup 6 0x188c35683f10d6e01840ca8081018a030c1f585b30a8a080416486a30b0219b43bf86b90cc206a445b8d8c8cc3081c2a98d3f060e2d8c2d18e3c840336a468e8d9f060e16845e041958152051418a86ad0c4a188c11c817d0d7619840548145062a1ab4312817d0d760fc42ed85cf032a06a416492fb00f60fac100877f0cda1604351c6a31c090806164807b0d7222dc1008217192d1aee31182391a3a31d41838165124e0b3c4ac46b7803e318c6228c3d0aa60b2499046ada5f6176c2e783031ae636449218dc516c218bc17488b723a636fc3bf82b10d5a45148dd8db2828b0514042820b042202a497d807b0d6e36d4696830706c242b235bc0a9028a1adc06092f88d6f188c042820b041e06b411e80230036084497d807b003e0d8435d83ef0186031435b8c488d770c5497d807b08de435435bc01f187a0c1c856446f8c4a347c6df84a109da36e426f8bb505ca2e020a2c14501821654054846e8cc3346c8508c72828b02a40a28d9d059236d431283151a5a0c1c33086b396b6189470a84c3097a2d645ae8697892613aa333c01f02b631221f8c0a9062a0b8c0ad86250c4608e40be83f10592199c34b84a11a724284648469796b62a2c183821718d9199e68f8c791b7e0594250896087e3364463a8d1d1b46059418384a112d50b8e00f8c45189230f426882c905c505160a28d6f059202a46b98625062a346c1838b5b094219846c3415b8096018486a41458152051497d8625062a056c1f8866187de18fe269861ba64e135a1f8c0c500f60e7416481a9098e19b43bf86910d720804108917107e205840a8814d01a64462263c58124ca388a1f8c04b018a020403086250b9e188c2ec9171014a05ec1e180d707060dfc883439d8c4a13b46c88d1d1b46367c18384a109be2ed20adc0a9062a18942ed85cf0c460f240be815b07de065626984d709e2114c15886ba82b7188c11c862509da056c164881b094225845b48b8116b62a2c045819518d9056e31284ed1b2231d468e8da31b3e0ebc18384df1749051697d807b003e310c62c8c4518920f4405786710eba1b6c164801f0c4a30f4355830707de134c26b86bd09e20a142298c36815302a405c81451a0a342c67d807f049a056c9618d15247a493410583dd19f231ac1088041017e0ebc686415b99f60934685807f018202e42cc8d0d0a420f449868d0b1a1a0f4406085990a4219820a2c0a900f6056c6bc91d5028a199c6fa91c91be6149493941f79bd637a4312862318fe0f240be83af02ca25d20a2c15b1bd2007c62781f70c4a171c2eb86231bd637cc0a281f5247a49348fb8d510a320f241d78a1906fe14346f2414582b637a46f583d1015203042cc85211af2475403d814524e50e5e0278bd68323012c5eb415b815202e42ed85d70b9e056c0c88d7f1c360e5c1588ce9050a0e7429e8e190a4a18fc2638e10873b386c2eb85cf05922cc42bf853d165d0e5e0ad81911c360e5c0544191815202e41ce820b04221894926817d247a07d42ed85cf03220ac40ad81f700f6171c2eb862307e20f242d7853d0a320e0430d8697101e0bb441082851b064bf499e46978c4616bc7158c971c7a0ebc5e6439d8152176c2e781910562056c1ce81f68d0f47bc6b1439d8ffe175c2e786230d7616bc29e87d105921adc31186251b1a33d4142839c8caf48bc1648657194218bc4b087371a7d195e2508ec31a7232442a9816512c90646054818b02b6199c0fb835f0172200c0c8881100f61ff417088231c710b86250862f0cad064606080b5017a047c2eb85cf00ea00748c8415b83ee01ec05480c10172176c2e785990b2a14842cd815b1afe093417082b119d2034c142863f059206a40f386b30d5e1ce43b68d2d0d0e1a5c36c8111029a064435e463f9b3a082c13382ef9a6a2762170ce1106be062c6968e152696491a0adc0a90182165405a80bd0172007c31285db0b9e188c0ad82b105de4934105820f0792099c00d817d0c7e0b8403a8c4285c30a1466a8c6910420594170890c8c7f009431f814910150bbe2ed85cf02b60ac405481f700f602d405c801f0c4a188c0a286bb0fa20b244188cdb1886360c069804b07a202bc336877f0d2205340b082ef014520c605a80bd003e20c414290af186d20c60d480c10b3214845988b2903ce0e5484347d1816a02f400f90af18891aee3128623079205f43e882c90c7e20841428d831a361aec639482199aa33ac35d8c688fa3367c68e8d6f18ea33741d78165050a25421cec2ef0c7d056e05480b5017a02e40c5815b247a4934107801b00ea01ec00f8c43185e317462c8c3d188209341ed83af0fa1056e054818b03ee0d7c0ad839d0ffa0b2435580b5017a42ba3fec62509da367c68e87fd1b46137c5a482ed17010e760c5862509da03042cc835f0c460f240be839d0592206c250837722a1206e6488d391c461aee0b283af12b51aae31284ed003e134462e8c59187a137c5c0463f96622ca41c98b2282b70514054818b0c4a13b406085990a4207dc1af80b5017a188c141811f0c7e42bc1e4815b073a361c16484a122a118fe00f84d118ba3114164915082b701ec312862307920e7416481a903ce1acc35787390eda1a5c35d86d902b649bc35e439d8c4a13b46cf8d1d18ea1ff46d184df179107de03d80a90182384c8ae866703ee)))) (q (q (ReplayFast.packedGroup 6 0x51400f8201189d0c1602680830c4a47d2171c3c301490b860c090ce828b01dc0a28201819201840fbc0830c4a01d48578019009a47ca0a2d1df2166020c00f8c4318aa30dc12682850152318c2a98c45041e00b484681870ff502a603f801f18b20f44057866f0eda1abc05481e7034206a41078c448153007c290859907da31842938c5280ef02a4685807724824b0c1818d09063e0f646828cfd0492444c6868cf7015e19ac337877d0eda1c2437883650a4216442cc859b07de278468740a9828a37a403b92411b2e02a41008df50aa6349400f8c4f00ca07f40fb42019a4a49046cb86251bd64be41f784ed1bde128426f82c517010516054831500ee490431181451b6a34b46ce830705922d8435991970402386a102c1ab03a9051603b80a9062a05149208205060a0b2417182e100ca01d431280b5016e18fa182c6230b6636446d48d1d1b3e0c1c2d082c316c50b861ce82e1059236fc69c83070ccd0b8e3128623009a012c8b580511ac60f2c4b089650726256a102c07701520c5492081f32226188c97c83ef073a11bc263866d0cde1dfc3b686910d721bc46e18cb724820c0c290839506ca381c7028d2b1c1612842d19136828b490400f8c4905c6465c35b40a9840a01dc054801f028a313a102c205003e315403b80a90289081603b9241222602a40a2820484170ddc23641458c4616bc0a24205a48249e400f8c6310463112054c0a900ee007c1f783030b2a16642cd8521040a313c6f48d250c8a37ac6f3831f06ca1bb43be870907fa0fe427083ad1bda0e0c6f2420580ee02a41f785990a4216542cd83032482444c1028d9d1c22380412483d3015e19ac337877d0eda1c2437883fd23f20da2102c07701520fbc2cc85210b2a166c181924122260654064830504da082c164824904220e542cd80af0cd619b43be877f0e121a4435c8205244e003c00281a502a60e4c05f83f91abe08b4646420b872a4904032820b1b3d0c1603b8303072a490488980a907de16542cc8521032a166c180839106090e561ec92fe872309240648065015e19c43ae86db0d7a0a0c2c381ea860b0324181924100ca367c980820b9b360c7c1b286ed0efa1c241fc83af0751065600f8c4518b2314c12483d1063e456a054c0772482444c0548de91b2e37bc1ed84a1032a37d493c85530cfe379c93a90e70df506566f783db003e313c0648d25248201941818deb1bce34f418f80af0cda1dfc37d8399075a37940288074815301dc92080a91b3a0b2400f8c550192385469680650c4a13b470884df00ea0134025916b1ac6258a054c0770152200c064924100ca18942eb85cf032a05f432b835f0a76161c0f641958192449a054c0772482444c05480c906060c141c8820b04da09c4108859b072a375c057866d0efe1ae4348866b0efa1c246ef84a10b0206521cac0c904e2166c136821124820e4431284ed015e19ac336877d0efe1c2434886b9072a388c6cf84a10b030b24913800f02a50e5692083951b460b249138205001e0fe41c98152872b49042e785d90942009414b8471167a45441648bf4841749041c8830504150e461248da71b46367c2508d3c860b0f3c1ec928686070fb494b420b81924904889814504ce082c7118d9f09421d82105c0af0ce21d7436d866f0eda1bc4336877f0d721a4431284ed2482082c25089f5239a28fa105d24100ca368c1648dc3259a148429b83651c0d06564f08d1c828b0e5c064924100ca188c13790af047502a600f8c4505921aaa03bc14519f6342c03f80a91a0a4bec67f91df062a33dc183819500ee4b0c68a808507ba02bc335877d0d8242b484d82110ada0e4410640779a0a0c1c67d91df0bb6173c10583d9072a342403b82830562410c8a2420b80fe0c0c1058d0c860702bc335877d0d82426a105c5a31a25065605481451a0a0c5467f8cf7060e343c67b801f1872018468591df0c4a188c68684ed09be2ed41c98ba503fa0f220a2c145015237a418a8d25032a37d46d785d70b9e188c2d8853d1be6167c1848bc0832b465c6928daf1bde128418a86251bd613b426f8309176905160a280a925f601ec2ed85cf062a065405c820b1afe36d470d8d2d060e2df470a818b056233a48ec828516420b242c2856f1b3a49fc12f420b832a02e40548315028a176c2e7858103160ac4181820b060a346c66a82851a6a1ab2182c2110bb6173c158802525f601ec182830723b20e5485643058bb6173c1588d7324be0c1435643038bb6173c158831525f60c0c3518d1b1a3a34fc66a828510291a8e012807b060e47641ca8589015e19c43ae86db0d46154c6b782850d591a8e6c68da9050a1af2181c3032486496a2c0c0a9028a160460d466796b62d8425083f18aa638e20cac0a9028a4bec03d8625032a36d4696830707e22df470a863f079e1a8a1f8cdb51a5a0c1c70d83150c4636741648b61040315bc2d98b62832b02a40a2819507e216041008667003e056c61e46ad85862c82333d2fb060e01ec33383dd0d47021410582112159199e183807b0c4a18fc04292b5041608448534581815205142c0815b1005160618a862502fa160469f862f1a71198687f8d628b030c1c2c0862f1922059416189588b0338e464b84a102ca25aa1f8c6670403021431190f7041506560548315028a4bec03d85d70b9e) (q (ReplayFast.packedGroup 6 0x18b23acc4b30c59075e0d881d68ea746a40374751809e40aa3a5c5270e930c6c1b2474387da030a3a0c23f2312080a39cc34f0aca414c28b4737a1b648a239ac327064a178a1e0c05504660f04052472b80da42fc9144729809a40aa391c6ab09c51c4e12087128e3b040c25a817c8e27010410f86fe855f182c15442a7854e17541574707a2a60d92382c0651b791c0e03f90e88dff01e488a40bf80f202fa37dc07d244d1be61ea89e08de312e488246ed8486426a375c3db22991b9e03c922c8dc7179481a46df80b2411a36ec3d306c91b6e03c92e289a3007c26846218bca18820a6c07b0299024603c8090840701f4101414f80f6053a0a9c07b02a5023603c808c873701fc1cd415180f605421ccc07f0731023e03c808e812701e404946d987ea0ed2103c07d040d1b3e03190fe8d7b1dd43b446bb8eea1c8a35cc7750e911ade3c087028d671db439446a78eda1a9a33dc76d0cf518de3be86368d5f1df437c46ad8dc61b3a346c6e30d191aae3a187408d531d0c39a46a58e861c72351c7430e0d1a7e3b187588d231d8c3a8468f8ec61c12343c7630e95190e3c286428d0b1b7c39546838dbe1c4a33fc6df0dd519d639c87528ce31ce4354466f8eba1a7a31dc77f0c7519b63bf86e68cd71dfc35245c38ed6170a321c7650b85005632180148c7718ec00a46378c6e0052333c60120fd198602c8bd2814b020405245198bce14620f5c06503d50e8e04383a2874f021c1d341ef80ca07ba0f6c06503d907c603281f0841b021410644318bd210c2090c0630241049e03181268253018c09440a38102028a050c0810141029e04080a6824b018c092412380c6048a28bc5e70a2d147e2f3851e8a37179c28d451d8bce147221bc5e9086d10ce2f48432885f17a421744358bd210d230ec5e50c39187e2f2861e82b3020c0ac41578106055a0aec08302b901161c78044841f021410746578c021b52322c01f18c518fe00f8c5c8b13007c62d4587803e31622c2c01f18a9160600f8c508ae3007c62444c7803e3112237c01f18850fc600f8c408753007c61e439d803e30da1cac01f18650e4600f8c3886f7007c6274303803e3182171c13d03350b8603190d084c701ec0688163029907fe270931e83fb090c183825a83ef444435c41958ad20f0a057c285245102a602980fc80eb019c1bd406b8e721b72022c0250bb6173c02290b30d0901168ef8025008a0bfc06082f900d626bc1338595210a07641318025008a0bfc0c691eb00e901ae8ef8025008a47ac100806b0152012c01282ff018202e417c90990c4a188c709859506fe099c17140a9976e0762035c025008a47ac68180450c4a00940be806b23d60bfc10080c105f236542a990370b2a099c343896103f224b203bc4bf153501ae01282ff031a47ac0ff4045804a011484e81f7019201ac0428587041d01d60ff8d0280d707dc0128045213a01d4035862502fa032487f8d6323fd01d6012909d03f901ae01285cf0bb6011415681890c4a175c311817d00ea4514035854503b24b0c2a98d6f1a3a31d46cd81650a5226341c983c912e501d6312802502fa07dc0648045213a188c03a8cf71a1e31ac1e48d0d09da137c1d7866112dd01d6312802502fa07dc06485cf0bb60114156818905f6427403a8077015234e203bc62502fa032403b80a9894219843d540778176368c0ca8077192101d601281f70192173c2ed8045055a062484e807f01860f3c03a8d1b1a72347463682470942154c81b83ed1a6234ac05783af063e19d41cc86df0dfd01d601281f70b9e176c02282ad0312427403a80a884c715bc13140a9804a011484e81f7019218940be86231b2a43fc6b1896103f202a449640758192030c1e7807f09420e4c6c38da31922091c8bb803500e907de022820080ef16540b282670f621e8a022c28323be0114012830d05f6063405a80bd017201fc03b923d249a26bc1078211003601d400f8c39187a13446208c2f01a601040b2808d029e197c0f9c77d0d1d01de012830d05f602d405c807704da02f4857862301530e5c11d4077803e310c62282470aa602a46314045804a0c3417d818d0182496466d8cd10ae233bc88c83db00ee01145dc82cb170901de0129259061a0bec0c68cd122323354312924d02fa31a40b2896b05962582022c07f19ba162412385990a42421c0f3402580ee00940fb8200804b01dc00f839100ee007c181804505c249040f9831500ee07dc03f90b3003e312461b8c3d060e0e5461980cf02560e740c38c5d07b602bc335866f0efa1db434c8683033e04440898283097600921cec01f216630dc03f90cf02c2066434e869f0eda1d743418671022602bc21c83cf07b6135c62e4395803e31146248623235a30bc11c821705822a0a1c8c1f7189d0c0e0fb8c5485c301dc85985db0b9e0ac40228315056907de0fb830500c2189403a90d5016a0b820fbc0d923de42320a2c0cf02560442022c14500ee011400f8c4f060a01945ea4045828a019403b8045019207da0cac3f11b45057e017835c808b051403b801f18aa0654631801f248231141ee824900fe02bc336877f0c76007c03f80830c5e31740c3930b02be479c62980cd01b2310418f8c33034a011400a419580fe4904032808306060654290859903da0304016815e8403007c626414580ee) (ReplayFast.packedGroup 6 0x1b419d866d0ca937be13383168217042c8754ded9676023a6f5c12b1cad37a630282b30c39379e07884229bcb4a8c12e4de385be0ac26efc66d0671375e73181331c99374e0958e4c9b9f373c09881371d99373e76b812d1dfd37160f390c7022d310e621873a9b8718d4391c7230f1936fe2b3851e9b7b13ec2a047598ac21d626dcc4031b6a417482b4db581e230f26d9d02b003607aa6d7c6590de64b741b14dad8306115c0914da9849e07826d3c4b5085d36861fb8d9f8ea61c3237ec3d1075a0e6419c86e90df9366e05b85989b330eec6cbc3230745365684081ea82a712840a94d9181a6045a6c6c32f0bc5362e00d80fc9b0f091c0f34d8580b60d74215838a9b07038c22f81289aff05d40834d7d85a62b526bdc5e312f30fa419783a291431a7c3994865914235ec43280f112f135ee07680f311ad2286450894301de2bd26bcc0630246009c0614d738ee21d1c2874d6f84f2052482f4d6b8812182c2f14d6789361b5a2dfc5bf0501357e27b850e9a9b12c42764755897a35342de85bb0eaa155a6a8c59103b1353625e8c531a6135262f686109a8718ac69fc17d02f6014c0524d3d89f6145a69cc60b08cd34d62b78bfb89ee2fec2ab4d31897a128a696c56d09f2155a695c569013e08e2456c34506aa00ca0afc01902bd1fa612985a68faf22b403747d58faa1fa43eb4d298e2a349639084489a4703bc67b4d1f892e187a68ec24722a9346e300861c8fab0b3c3ea4d198b86344e352841c9a1f020401380170106040c0bf4d0d896e0f22683ced71da6059474247d5859a1f52682c499085d340e31582388f4f020404187a68fd30b643f4420b8c0e082a674c4ad091a2ee2672c2ed20211fbe043808107911ea627b85108f4f12c40be47a58e3a1e9a3ccc39309451e5624190668f1f1e3c3d2879501e61e623d2c0ef01da1fba3c7c78f0f4a03c43d447a799ca33a43d34ce585a2339267fc5ff20c933de2018479083d33d62ff810d08f203bc224905d083d1c760408027002e020c38e817899e718ac0be4cef948a08ea593c3d9164d33ae11d877b802e00a40ea46498c921e22327c6150c9e1dea674c2cd0f49339e25e84a48db700dc036922b0db5187e301861e99cb0b6c3f44ce382d23a82323c64706c5337e0d981ec99b742fc0884cd9837206ec2f14cd580fa08fc8f24cd1835607b2667c52906d1331e069932a998301fc1ed9154997b09348b24cbb80a632de0638223014932ce760803f1dd532b63c1876e995313dc80a4ca7a026184a650c3af075a3a2264dcb530ab1325e2d38c918c961dda646ce91026a39da644c3d3154e0da23a0c5530e81321601b83af011d320e250839898ff0164081414d81a6053263cd22b011931d61e8932a8ec7011c3b14c73819e034c73c4c6d81ca4232635c63b0ca931a602e803298c71404630c6090bc502661328569013208e20fbc23f04b607dc90f4c5d847e0694109820298b70f84291836498b316841304c558306037c09442f7830a0bda629c6a90f1a1ccc34f856f0aae16e43184c518462313e06380a4989b12dc04f81809893274c4ea854d1399311661e84bf0e2a310e805863098830b7c1894c3d880611d420f4c33880630ca3a2c4f50e8930e623a8c37897e473c27286ab0f1930ce23a91cf083e1c643c44c2f895a10ba613c6050c39041e06c81568203041c00c8100983715bc3194c118b9e18b2607c5dd0a2d2fee28786b98d721d5a5fcc55f0b6d2fd625e84e497ab1c5c3a3850f0b7a1072255c4c309552f4e201871708392f3e2f3862c979b027c1e64bc98c1611c25e1c60b05552f061a88bbf881210ca5ddc351086d2ee62048430902f0d5c28e47f58fea0b3440b455b8ade156a5dbc35120912e9625e84a6973301ec03f8b45080a41b43984b838cda1c2a5bfc0fb08692df627f84fd00652da624c84e896c3099c18a4b5d84ce16ca5aac07f00f20eda5a4c07f00fa2d225a9c7730ead0ede1fa83b696a31cc45a5c7730c292d2627b855c968b101425442eb8dea45643d982eb22c92d0e03f83dd22a92d0600c81ce8e07034c25087028e9f1d3c295469b83321a6c0464b3d80ae028a59dd1810ddd2c9e18f8aa986ca2a9e60c806e8dd71114375903f022d2a8601f8a831537051486d865e950705b40464a458bce0752521c03d00dd28fe121830723ca01ac1794a1789620602507c04b014527860c180df02ad27662b483ca933b02dc2ca498d830604824b9c285022125ae02183b301211d0610981a50e81259601780db01ba01d44a9c52d0a66178a4a7c5050bc5253625985e90c592436040817e917312d431648b780fa092487648b1895e0f0a456d0bd03c102be14290c9015d1af635e87310945210e25d819a907f068c90690bd03bd20ee16c80f490730f548aa483780c606240614831806e0ecc411c06d2456023a410c059179d206e0c58120902b0ecc1fc4811803240aa407d0db21c5202e117862c9007158431647ff8ac608ea3fec18d20611fee24784090dad1f4627083f68f630c6c1b1469ba3021a6a3d5c1e100260d923d1c3ef0b2d1dfe33d91810efd1e161d9808e8f0312cc218477f81ea0b64046477d89c2066a3bac5e50c591db626e843d03364844089476b848214942cf8769a08a07823b2d15521c51d8e20d80f68ec30c8403a475d8466))) (q (ReplayFast.packedGroup 6 0x17bc5548d2c96a317b42408b51218942c68588788a1cf181c29d50e38bba174423350e1869e34f286ec3331a7941862e0841e9ad7401c8308c3c92db25b46b550d985b625fa86ac3e90b2943263b88612a18f1dc430b4bf18f6e1d7c2d245f58bea15d43184bed97da2fc24b6c2db05a625b25f6c57517d92fbe2b7857f17dd2f6625e84bf17b12b4e2b78ad2a18b1014698506b8822178a81cc405168a418420e4f9d882204745e44f6397aa1dc2762c05d03a93ab681583889d4f03bc83e4ea5803a075272bc2670b6d386e1f485b29b5b41ec2114d7384ca08f2656ccad059a0b4c5ab4cad958e0b2c56d4acf995a18524a3cacf128d35ae4a482d715c134de0e6851c9a2b0d3c1c44d0b84ce1f8a684c0f101e6218a682c2db12f91ae635c851099fb17b480a4b538ee218424b2c95912c9156e5a9855a99f70aec1894cf595aa0b444a44cef81b20412468c47b11a1333e166885e988b34ec71a84df1c492e362bf8b8c92c7311416d82cd12c5311656682d112812f365e682cd05b62572541ca8309b6138469b4bcd92760b445634b558d3e34b2569c57f162d2b3e16d91fc92b30b4c16d82cd12b1250e56782d1128525964b282d7059624d2541cd3309be38b24c6c2b71bb1251e56982d1128d259649b82d1158521562408483114d214e1f4931490a315246b9484b8c4e33ba37ec31d0df9211e2fb8c44815f0934057484587da2592420c0411c351d562b78754905b17a46b5482987c2333a404c40319e91f9601f8a828957101c25547e38ac216da37dc2490df51bc608486f08dcf00dc37347df895a34121ccc3d107311f760c381568fb300fc72b47cf896e2f320a3c189028d1ed606f8dac8f170324137475b85d241aa3abc18d05f91c0606f898c803f007c81c454580f601fc6858bd11a1201f467e924119f64adc68a85d70b9e1512354c15d005e433c06093150d4706140124159830e0562114c7010f761d5c35487b50f16431c03c807d00fe3ab48628567045221447538b490eb61a8c1dc850d1d891e2e35487b500f201fc2b1855f0f761e2c0e88ea68f17157c2b1878a8f6b1eec38087b50f9e431c2af87bb0e021ed43e786a9218a0eac03c807d0fb2083401883a68fb307443c58ea48ebb13e42ae46a98f761c043da87df0c5613b43ab875d05b21aa43ee84bd0fb11d76862862b0c4e188c03f807900fa159c2b1875d045621447b18b490eb61a8c1dc850d1f391f7e3dd87010f6a43141d587df016e38da3efd0c507561f3c3ef80a48f9f1d5c862807f00f2159c2b1885116921d6c35183b9066e20b43e7884b0d5212f4420475785b21d5a3efc01d074d1f3e3158b688f6b1c043dd84b90d511e2e3e781c30f69151629485450fe91aa616c875700f601fc3c587e30abe1f7c5a4875b0d52129c3ec478b80f601fc2b3856310a22d243ad86a9094e21023abc8530ac61f82380c7bb00f601fc3ab870109721e2c253883c8f5f0fd4271478b8eae431431587330d1e2d54424878b09e11cb616982cd10111c063dd87570f5e21243ab90c516aa1c0439687cd80f601fc5d2883c8f5f1eec315878b09d51e7e16d87ae8f171d5c24c882b093a124c42a879f1066193685f864d20111dce3f08567109d1d5e862862b00f601fc03c82d905b61f942b390af0eae1d6c3b986a30d522d541dc83330f16211c19b884510521f342178401095220d23e6c47321921f3442648458c5613b23e6c54d1a911e2e85784b9218a0b643f2856700f601fc03c875b0d3e1a8c354878b16aa0ee4253856f0f9a12e43158e01108a432427850d1893213c23f2c62b00fe01f42b7855b0eb61a7c351878b16aa1f7427884ed093a12e470087e4908f1eb46a68846a19312744238337093620a2863c2d90fc5431616c87b50ad21f1285fc0f119ed42e6247842ea16b174c36a50b18ee647a2857c07f00fa156a854c02d00320752853d155001a0d8a554cb530c29078e55481e2a14b182415690a18bbe150284fc1310a8542766488616a137013c85c509386360d9a845c3ef1e6f06342694d878352361a44bc2cd0596225a74ec0590209338e74e8ce31e6d42262568430a10f182427d853aa10b032413850758c16118c156506d89c20ff2832c1a3049a077a507c0c5141d40a60269028a0bf061c08340bf87ae02fa5cbc50300652c5658a82cd172d40362f6900d0c610e6618e83ad073141760d9820ca0930124286833aa08f037c4405045920a24640e18906a08709b42b18270a06f12c47084b838766010c1e9831b17061ec437791590cda1c3419c848307ed2e0e1d9804308f211f419c8b8307ed2fa623c847d08fe2fa281ad15906c535ce2f784f51ae6184a705ce0b0c2536a62948da89daf198c35381c89da712cc21a4ec38b96171423846518ca218c266ad21f0d7e335234dc16d0d353a760b681631d39097616a825c9d430b5c12d4e5782da023a401c4af100538f628b8e398bba10d2719c4b3081210d2715cc910b49388e14292449c37087c0484e198be2185270acc9123d1384e123914e8d8732b48f4466b8cd61b0a708c5630c593836099819e808b01142c24e0b8c861dba703c4fb0a3138162ee85d108d9150e12693028a7f150c2e8853e9c0317b43184bcd8ad22f326ffc6ab09c92aa60098005155137ee1d5835c9beb157c28b4df3807a) (q (ReplayFast.packedGroup 6 0x48a7dac5d90c593e4e05a92689ebf05540bd4f339e6642348ff4f33830a47fa73acfb51ebe3e4c73a92451e65331e2228cc69c373ef47ed862f1fbd2d5e70d8e36967f182484185e2966b2cd459f49ed859e2802177c9ed05dd2b6e56d82cd16ad4b1e15692c381c6178a960c0b505f52c7656b81f9163941ae305906aa10709ec8414a8d859a2a32841c27d0065403e2cc85b497030b345c049ed85d20bb44f64bffa10600925b2c5ed201d19462f68650967f2d941768b3e97c312fc5ff4bd997b22f8295ec18905f52e365c68b8ea577409495cc60505694ad6305841104fa178a958c4b50ae600cc07c8430a5434a8416582d3137d4a8695089c09a1b027c68652af89022c925f0cbdb09862f8246fc8df11da130c47052ad80b6040a882d10505a60b2c56b5105a20a2b8a59ac2e905ca2cd2955c11f1791036e06d80dd0bc5276625b89d8a5530afc15447c1859a1f02953c0d902f94a9604a817ca36b0afc8da52a3859a2802950c2cd13d942c68588e00a53f12c4316529d87d60e2a94cc47f11b5302e5f9890308f2302a35dc5ff080e0e4c2618d190d76128a94bc46d1036119a949c38b223640aa948c4b109e14a3e26191988abb07d41c7855ca5170afc1535289816a0bf2943c2bf05594a0e27b8556889317dc224528185b226da68cc4c31a3146be202840317f92a568d78a94a0ab182429e4d498ade325c6a44d19880e41525d6c5f91a312be657c8baca4ff12c499344958c06125436a527d8c0a451293dc5f724b218c257cc2d315f149e68c08092a4eb37dc385526f8c024512936c2d9137148b6203922ca4d302dc26b5267896a10c2450c5571142129a932c3790a75498e30385e3172f14045cb4de38ac20d341e144498e42402c20384c3089218d40848de2a4bf121443d525b868e10d292cc72508912d2e2a690b123312236243847b1119269e16982d9134d08762b7821c959f17b45674789a39e2d2c3c44d259a4a1dba92ac48f1771494e2b083cca49b481c1fb421d8a9a08723afc6af0cbd087610e875f0e8e1edc3d482190ab1404e809861699ab08fc66a524b8c22404e80987a8a487121423b88e0a45b17fc086922ca46717fc13985c2a45b48b425246b986ee14fa03bc07705b246c210ec4f70b4e085410e86b90ab146be16991ae952b2a545704c438bee15bc62184e4a45f12f425f8bfc80ef12f403b48df897a12fc46f455989ee156254ac2d9152948b635d8448a44f0fa46c69314a42322842ab474380ce1d0a1dac3930769347e15a8d1ea41f16dc1cb8388a41311ac23683eb09a5480e1998df4a3ff05ec0be91fd80a6040a694c4031a51403e8078614a3f30fbc26751f781c604928fac3710a75401e35d9006a3e70e3c1e151e787ce38da8f1c40f0bc547862b79190a3b719e437751d98e621c6491045f5897e17d282bc4070976415a8ebc3550a3547560df83330a3d474e2b785f90c611a461f383a28a571ddc348852aa3a313ec8e351cd828605ea3cac0f10f29470630391c0a3970ddc1c551c989f6146a8e3c37721cd47162af8e06a387157c28f51c186ee15028dfc68f0e3541368268614a37b0fd42b785a498c3179c27d8c60a3770e4c5a84ce7880a339a64dcc9b0c2546e65e88466a00315bc8084f5b9ff23d6c26f9000a36f12fc6dc51b582460a9a8d8c4bf097a2bfa629c39318a50b564e082d51345469e8d3889f08fe2c028d7ca7d05aa2b828d3c48708f6226a8d1c0c704dd467e05b84ce921b020c4864c7580fe31d28cec0b704dd46662b78e00a173102425a90b88eab0e4c3aa4e2b9c5635228cbc4bf08f61c8c7005195881242e28c9c4c31c01464664b91e8a1c31594870518d8aca0d5c28b500d897e11ec8064c53880e130c62984a2a31706c40e744a9828612a239fc4750e7d41e625f9078a3130c8c1d346bb8d761cc28c2c6150ef21aac25e84e297ef12f45fb49b1838626c28c1c6090a06178a8bfc4c3097a301a8bec4b301360d641e651778c5616ba600c4c3180145d62af8d3ca2e7181c2f1517180ba016421a516f8abe16ba8b6c5610b5d45ae0e18a2896bb158c5ae51698ac616ba689c5af208616d2653d04d1a9124de6538d5e8e9b344c3a64927924e24da536c1c3134d24de5368936924f0b4c16d8926a0ef12dc83b5167866e40e288ad1150c21107e078841ea2c70cdc5ea515f8b8a172429d515d888a3a4a8a9ca7105ba24ea6d9c0c91b65454633a86f48c8712fc31845fd84e617f4321514f8c120ab28a6c4f3037e14628a4c6030da9451e303837708cd249e16c8926926f248c16a8936a28b127436a51278bde449a6c6c32d1b194506703853f210e425a89dc4f90afe155a536c2d714d944e616c8928a26f0fa40614a6d85ba29b289ac56b0b5d44ce4568516a25f15ac2d851278a92184a39fc4bf0e7d449619b8faaa2370e14028838aa2330fa42cc51158ee21cbc803511385b60b344b4511181f200ca887c02f26292fde25f8bf6a21b12cc1ac8b7e969717b45a54b63859a2d8a885c02d041d34b60608d2ca20f0b2c5655105859a2d92880c2d316b70b345ad50ff98fe42340bf50fb84e60a0287bc34f0f9d41f6078907ca1e70afc6a550ef805e0074081432f865e4c5249fc2d1127d382e27c85ef1c1543b645084a8a1d306ec0d685189a5b083c01893149553) (ReplayFast.packedGroup 6 0x5c815516b8812123423650c982ca066a71cc0bb0172135a69bc35d071134d62b28516979f12cc1ab8e39102d26c61e683c906660e3c69a49ab869a0f32477c567179d235e2b3835b1a6d22ee11d88a9818e028a44cc5e71131227e19b8d5e91270e5c18b485d8bd2224c45480f310b91f560148085002e020442587d4913b26c45254899845a07423c7c78f0bd226aa3c7c5e70bd245aa161c78f058604e469d48558bd2289a161c2c30bca105e45382cd11750b0e3c784730bca17a446b889910aa227c20b9381113a12e48f486c30ee21cbc44a82c30949235e2f488750f1e106c20b90c90f1e11cc07586290bce17a443288d7082e120447991e90ee21cbc9c084b911de4e0e8e684a4a70318a427450c98bda4cec864537f83464df612081e09c4311cc5418e211a5d4dee87886e49c4313742708e20a6670eec1ae4deda3da0ebc6f647c98c4e16bc3e485c50b9640cc06183ed08cd2f96060862720651a5e264869693ab2f9424388d89303120424288f4921b2604078894a910b120424288f88f9317142e5806300ce11b23e3c62909e11e3e3c785e50bd221dc511848514791e3e23985e70f8e1f24242887d0a9a1524441878f10fd1f2623987c70bca275407888848f1f17142e483770a76172c23383ef08da062c313933300c603ac31485e9018624343c747c78bce17242e285e50bd2189c2e587c714521f24518854d0a9228bc515837708da14ec233818b07de030c999c5b701920e2a876c0472665405e30482b0914322841c990170b7a43b2450c3931141326e27c856d0a96326a9bcc09504794dde12981f4917317a445c432d865a4c525eac0db00652d4e5ea8b52a6eb159c11e53738ace1462835d06b006519ae11f81a50076084c12d866b038d067626f819ca6e3113c6ca5259897a3802827c5f10976413a31ac5f724b218d28e7c4030bee473c25f847524b14cfe25a933ea5fb012c97e536fa4d20c8c0124ff78bda24da674cce9095a12347c5c05b085d1e6620387989d370fbc2ca4a619f16298474d4feb8aca147a7f4c4b508693e36314817a9f1705b474d41e5849a07927c4c4b3086d3cd679a8f8b1fd214a47fb4f359e6a3e242918f8c9e6b149c2928fea9d3f3a4476a81651db11c1e1f081a306361c1a74dce9f02c63a6a530c1691e69297e52f8a5b14ce151c530536d94b627540e189ba94bf297c52c854b14a9297e2a4854d14bd462e027918a8d8f067433786c69baf375c09e81311e250a660f881ed053242029b5c02d01f94da606d80fca6cf034c0a7536582624c829b1c6a907212a4e53e82cd15254d860c58126a15709148558c5883ef069410981f69c4f389c088467f8cfe19a29afc04f03aa073c2b38516a6bb06cc0f552db81be4b6a9adc04d02054d661f2832900e94d5e175836526ab00340099272a6a70c8c34844e387c60f5c27146318ac608da260c57b098218c29a7c0d702494d2e0c48126a6931c5c85f4de59bca01ba9a3c3d107f11e2623d8788a68b12b45b443798a020de42a053438bde15fc31853418bc217542354a999532223c240888a9533121c2428a98a32315d42a58ce4862340448c882df06214cfe2b9842e898b13142c7529587aa4a5299ec41108d91a1e1ea90ac83eb13dc343869f03ea144296ec56f25ba0c54129919097e32fc42ab51b9935a46e28dfc73d0f0e138c2ce86308db311d436c91bf1f552f4e23b8bd29f9b14a42928fcca6771d1c38b851304fe108200ac31d00920052824c3ad20914b4621e92d0a6730f7c3d8533787a610fc3d851ed87b247b299ac4dd05c54cce18d933188360ce254dca9b0fb14cbe1a885671a794cb632c806c8c9317dc32491cea09717dc8255329859a0bca991c2df159d4c860cc91ab00d94c7e1a88df48fd3192c3f44deb825a37aa635cc6b00dd193e139864f051107d62ac81bf03ea08da5e9d07117a61dc2188c25306214c762b38e390a394c6e2af931386a234f28bfccd9041d378e29b81ec98b3091462c4daf82564b424ecc09f13b136a62598de2902f159440b47038ace45fa1e3c3db0e050f161e3862b07891c1e29487071b5130760988daf207a4b54008800318394c46027906ea61f09940614abf957e2cc2986c7470a254c2e203814909493d561d68f54a61316642d753079dce398c0968f12a60b083c11d4d73812a35ca980c0c10b29020e041808102f90f2e0408087079541ae841906aa5ff174c2ea80e8a5fb031405252fb89fa0d2c28b52f78bbe174415552f58a6a178a979c18d05f54bc63048540a5db0b344eb52eb881a42328bfc4ff03961462874d0e9041d30560c0817d01b231fa5f0d17f17c23052973c0c11c6e0092972c4ff25bd02fe02180bea3c7182c8f151d9a3b243125e2c48717894b8e14d85e29ba727241c989c29b9f373c7298dd31c894b861ab83cca5bf157c28c52d9810e4b625acc2cd16b1486e90d817ca5bb0b7c80852db8306048a87fc0b704d91e1602187849a5b34b488590fe968300b45a052d9864600ca96bc3a709fa0c8c28e4a8d85b22a325c4cb0d059a2e22723d2cb1db2391c0988ecea5a7044c0049154a5a3033c08952cf84ce08f2966c481115d4b2e72a8e4f026e3c0272ac12b025a3952964c2bb1bdd080e2a98202a1a700c4016908d21a60304934d3150049491615682a90312)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a3a3b5c59f0a4a31ec03e800b1d021dac10889ae98f709049399157034206a4108820d1d01215e29287d710ad14b6747852104821f5c3d2806904a6319c632935107a60f5c1ea8e8b1d2e3a4c0338e7b01961ff47438e231cee062c29647d78002002c3eb4c6f80fe0f449a8452d86e20ddc3d2852d0a42019c5f1828303ca1a04329806f006a048c0718b3e98b30eac1d04be38252360c070895296bf39dc64693029673097474a476799be3a0212ec76718b21d9c12285a104b91d9e29185a107a61b1436591590d06316c1b4876707fa0c6418f84bf07563a343488e928d8f0f4c74741fd83fa0c1c3634b2d8ac2350a430c86110c612044364a61890a121c5f1445594c2341a174c2e916720bb45af42e985d20b94596444d88aa11342f1498d88b61184840496f9e8a394c09a8efe925304d409d813d1d95248e6ae8d53076631ba455c60b08d5222e44588ab125203c449148ab81da03bc538488b9116216407988868947101c2514897912e22ac1698894902b205477983b11d1d20561d983ad1d191f966cf8f8c8ea704c408a40af826613841fe870d0e121c3c89891550cde48a41738e0c802b179413382bf1a4202bc00a85e904ce1d4c141939b26b6099c2f2875305060adc6578211190231ec057939b002a18a42b1859b1baa1f94670896f131a13c49d047e58fca19a434186650cde05b42f282b702561df44c68381070637346e583d3102932061338753050602bc6404753815e099c9c9875319d6099c05782690ac64e6400d804b260933ae027897a90ab0fb442a497b8bce081242acde30a6e00c403a4753815e099c9c98753002a09a413385630d9e25bc31485e5057e4e946ec84f110a925be314925719d6056c1c193a512f637742768c7b1baa06041e6816d0766137c4b74ceb8bca0afa647c43f0229321e1e9906c8ea71d4c2f28267057e02bc00a85c50b9a17a41338211055a4e6c63d8ce115424d6c6574753815e17142e682670ea60ab4640c15b27351d4e2f28267057d02be2f28267057e02ba0e3d21f059a071a057c5e9002a1d4c8fe82671a424e940578c8709b209a46ea81370bce17a42cd920d0cb21974337868303360ffc0b083ab19022192643c753015e00542f482670b3634848fe93a5026e21546ec8dd5241a321c32e90db0d06323c37c8ddc991f17942f4849f24ae10e46d78ce0990f00ec3298c871bb204f49064c878e12194c2f285e9093e01b437c81311bba114c6704c81967a372c2868de08ea7099c640875304ce084437381610bca17a415f8c868ea702bc01d826704223204647808d0ea6198a647c5e502c24e42643c101274a05b4690497b8bca25ea640c5e5057e31ea4bdc2bf1b95041602981049097015c2f385e91ebd1b6e1d68f8d0aa608863858df7073502be64380150bce17a41338211015e35746fc8d2f2402088402e8d371916212c6fd86da815f321c00a85e904ce08446758c95015e349c6408d370dce05840b68e9d196902be110884b0c52179c2f285e904ce158c02e835d079225ec2f3805d03aa008c2f4822110960d741d5801504ce08442cd8d37015e3a7436d8c65007201b432e86830df226b464740af8bce17a4425835d075618a4108816102fa1b9c0579023a19a1c32057c59b0df20fe464783cf030e02ba7afc3232665321e6438ceb84ce08b464ac5e521e5321e1338ceb007a0ccc00a86290ac6166c1e68f5f191631bc1108d37109601b432e86830df2323c64a83ef1f1a0e8c6434f8d875a4d1a64acc9507ae1a441fc83ad190d3d7e00a826704221794879803d0bd234dc03686e70caa05840b691811d3a25ac65f4d378bd204dc63f93a499d717944bdc2bf1a4121764e782cd13f5215e1279350815f179c1348563269a408c0408cea802b179413382bf002a215c06b8ce101b234049cf85e72152352c01682671a4204c417d80ae802b4e7c42b80d719c20054421c1311a410056060885701ae036468085e72152352c066802f003200b42f480af031a377400a8100829f40f434a866f0226210c0a740159a0201ec31485e70bd205840be8223013e364c1ae83a3034a372c6e8801509421a540a740af99c217142e682ab1b8e07ac6ba81a3015d215e0108027005a18a42e285cd0bca172c1348267057e4e944bd885701d2338469b80c31ebe06141558dc703d621741428d749a6f25ec13385e5057e179c8548d4b1a6e375242bc97b0bca099c15f93a501be34046908f8d02c6215a4bdd39f04ce17944bd4d37a73e00ec1e78069005e00642f385e90ac6166c9d3806d0cba1a0c1fc83ab1a6d4e9e1f685ae931b17944c653a58bca0afc65753a387fa450c03653a1995e215642a82c2a73f00641348267273121562f2939f10aa11dc529539f8bca17a423a847b14614e7623b8a36a737179415b8c4aa73340ac9c95397a40e0fe29cac3e322454e4e2f282bf1895212e018801d10954e462f4810112f70afc6908137195d2516008836290cf219c4bd80f1128929b64e08a6d1415139e1fa84e69d3f15949c84ce399c63a7a607c351181e1f7a9c8c4b306ae0f2a908c35123292eee256849917751ffe04080850ffd128e1c9921109454e3e2b49018a71b17542ef853aa71700dc37f53898c0a41fa9c3c567047142862ea90a0a70b39f42868e88a087410c2d753818162) (q (ReplayFast.packedGroup 6 0x148c3398d36865b3a5482481151d2e372c0f680af0c1214c4741859f1d0a3a5c1228e7b0182319c6328291051a3a1c2f186ed0d822d0c1964de39a4e3a1a66dd03d0cb201c208ace77016a336c0f681eb022a378c2908e8b1a6e448e9308e3e9a6f3a5481580af009e01447418e89270a0c6c74785a307a634da66dc0b5003640ac011ce7b004639da0dac3df22c1008e71f8131036a3a5c08a81ab1cfa00ec036865321b6448c0c2802318e6044a0dace3f026231ec0da8cdb0002000c01d912d1cfa09141258e83212748f47404cdb826206d4849806d0012336a849d395036a1cac8908e7904a20614743504983d619ce05a8672822b07b474a8de31d1607ac1418521016a424c9d490491d260f7c6a18e77088a0452824c18b031a39dc8248e7aa7533a548158383009e47249c2887ca127378c74581ed1d2a3a440f582830a4202d49d593a91d26062c73b8e7b209210fc647902b0d12014437b90931d114ea66f18e8b03d60f7c21d93a910ee047c73b53ab9d2206240c68e7708d23a4c21e8876a75310f40f681eb1bc614841418e8b022b045434486f722c14e9e74880b5273e38fc73d902b0266006c73b8e85274e39fc14b81eaa74f3a449cf8e3f1cf604cc73b81831cf201ec05a902b009e39f412681a324e63a4473d81331cee060c73c824d00f603042908e8f22a24e862cd8596a587062c749818925854e7e748813d1cf54e5674a8e7b027a3a147488c7b0ad6215c73f92611cee0a5c0f581f1262e06dc22b90e690af093c42b5261826239ea8b0c44506d106d614180b503d64d740d58e811cfa01f41259161036a19cc71f5161850607ac00d80b52056448e74a9049a2463a5c71f80c118ce31948248283212e39f401d81f103d6148429a853721023a2c593832ca093448c74b8e3f22c239f401d872b00da39e43298655030e436c3368e930ea6044421c8445087a00447458e910a6e0df49ac8e891d1a41247475161a2463a5c71f93951d1645840388e930ca6061c86d92611cf1448e74391231cf2061c9cdc62f1d254e669ae807d1d014e5629b8cd0a2c311141ef8c1ca2474e5471f807b22463a2c2919160a24704240a1818f00f64e540608e3f18ce31949cc80310356263473e80750a72448c84083dd065b0cb47465399a72a31ec069807b0e094e5671f824b04a209147408e871d0606cc0c481851cf639dc73c8131247a39f401d872b1b070a0c0f54c6f849e0f947478c6f1d1906d60c68e7b272a3a4a011c1b31d0206ac73e8029004606d429b854f1b063a2a0dac1b31d0206ac73e8439006200a401193471d16111474987fd036a032a9c8c1b31d0206ac73e8439006200a4011824b1d2e4ccc3fe8e93088a3a2c29b934787da01d2999c24b1d2e08fc741854f0369078e29381e29d3b4d74740479d87ce3a4a057c0c903da40ac73b8e95003a00d40278051270a472474282911d0e3a2474a8e8f019202bc1c08e8b07a60c6c74e86ef0cda0cec1d583a7102902be7478e7b1d2a1e940328e91070a1384099853706ea23cc3ce8e97018613bc1eb859d030e02bc73c531783d600b4092530380ca0a842f1873501c615cc20952d387a20c741cd52c38c5e3a1a944c5a31f19455e18e90489b8b0e04748400b850a002c8b2919b2366003c0f3400b8012002c6e250bd85463a1a2a7c07d0a6e3a2c74a80b7016a02c42a78e3f1dfe41b67478e8307a6168c11f8be38426455a2a7c03b00de153c32947578b463a3a2a7ce8f0a9e0f4c1eb8e8b0a6e3a5a2a7ce7b1d1e02dc05a90db21e200ec290807d18ce31942a78e8b19121b7403784390022196433791550492092c7438e970a5e14d40948e77026211140888e9305061d5c26a830109b2067a094c2a302521e8e07092c28a9f39ec747803b00de14840df86530cb6197434086750d061e8c73f85371d2e3a542ce854f20da4e141be8e908f47069412381e083bf032471f803b1d1e02d46338c65015a0f441e983d507ae3a347458e931d2e118c9ac8be30a6e0a0c73f81df089b42f403741b5819238fc73d8e8f25a639fc0da930303d906d60648e3f1d1e39ec9698e7f089a3a2c0da81ec889b39ec0648e3f026201f474780b7016a3074222920d08723a4c329865d22aa1a0c1258e970f46166c98b84d4836b032471f8e8f1cf64b4c73f81b5036e00c409880b718ce319403a844d08723a4490684e10ca619648d490db0cde49ac08a8e0d1d0e0a0c1809288a607319c63283d107a60f547468e8b1d2626349ac52d380fa04c4123883f2246150c14183d51d0a3a1c7499247861a1d5a914c131024239da6fcc439088a37e290fce950b46094c06590f31cee3a14149904726ba049c73c8e7f00f609048a8915d88c63a4a8a8c3d5248d452e74291171cf943ce73d8e8f01923a0c1c08e951d22168c09984e1110621ec2db862b09e13d7e386870922624b4a77fc0610192030a779ce85052e39fa634c73518d13b2e74282971ced3a761b285210a4e39fc33981ec9ca7495c7484e238316048a6fdc5271d2937e60948e769b9b0f5c74b4dcb835639f43398d9f836e06cc74081bf01923a0c11a821306fe3a5428d93851365360e3fe915c9a6f34dc1b24d538b460ff26a1c2971d0934de8a8854e9a5f0f9c1964d2785223a12683c07d229533ae17b8e7899032f447464c7b87ae) (ReplayFast.packedGroup 6 0x16747c6411182a6044481e865912f238fc0388c8d06fa290c744497982221a24341837f070239ec7478e891d2213844b989791d062ce44148dcc8223054c73b80cd0222448c055c381015639ea59cc1531cee051c066802700163bfc71f8e7b026204448968857a07a00049964853805a360a2a7ce7b0262430a1eecb391d1d081e42b8e9482a7081c7468153221d081e00582071d0e0f7408e82fe87bb40b4745910b1d2e0f740058153040e3a1c2a78e7f01be39e40a3802f00ea1484429502da2163a5c2a78e7f0a5240b2885c15301c603840178c6718ca166429089531d16452c816c54f1cfe051c1ec935690a701ec9748c7c858b0a4c7424153a2163a0406f8e7902a63a2c1f583e507da3a4c746923f1d2d054e2a78e7f22163a041e780df1cf201ec0a380cd10a63a5c1f783e91d263a342c78695058a054a429c3cf028e14a4683420781be39e4066802d040e40b434a885307de0fa48948e9290a7081c2a78e7f01c603840168c6718ca214c29089531d16378c0a3802f1a0e46961ec914ba62a3a32429c02f040e037c73c807b028e153c73f885323ca1afc066802d041e3a040d488b705ba1bea894ce8d02a60b246f14853a2523a4c1ed88531d1944a6894913d8d8e3a2a894c463268d40b610380df1cf201ec07180e1028e319c632858f065a3a4c74783d307a23a2c746846312a64d626f1c20f1d01081e74b80df1cf2153c73f8147005e00b41078e8103520b246f182070aa63a344d6939a9bc701ec0a3917918f643922a7cd430a9d14e629885390bc51d9e01681ec8a9f00b40f54147a05a00b40f5902d028e3a5c1288de2854b1d9c08b4147a05a0334016854f07da0fbc1f48e8b1d263a340a381ef05060a9473b8445223a1d9e81f91ec854b00b4816814703de319c63280e3054a0a8c743917f0ecd051e2a7852107d23a341f78e9307da3a2c81680cd005a002c1078e8104923a1c17f814705061bae3758e768a9f40b40108027005a002c061820f1d02092474381ed0a9e452a860c1ed209314bc97a502d9cfe091c8858e809c4f002c8d24dc59c7e136c74a807107ca0f5432e868307fa166c2ce9370902b002c091422187ae3a3440a89730aa60c741104c6f8a4a31ba3b3c2491d0100260988dc500da194c8d490f121b61d4c08884390012004469b8e9710aa3a2c1e986dd24d614843b34dc58002001c001803b022239f4344913119a21bdc29086dd1d1614dc74b8d3787ae09448b24c8f9d16323c2918e94991f3a2c18d83d306ca456438686f90b3a3a52639c08707ce002c77f838892f31bdc744800b18ce31940a78e8b07a6321c99b87b10fa2168473b843908760eac74b8e9312f2048c9b08e8504fa038c9714be39aa63a520a7c4e11d2a168c0a749739d1a20541e883f690530fb43b6c00b0f4a3bfa3a5c00b061a0bf2101c13d00d9079e125820282cf01f45f140bd87ae02f2011c00b048a008a05ec4e10b3a3d7c1fe40239dfe3a0a005ce8f00160f547498023209238fa011c0bd1d1637140118e7f1d1e002c1ea8e93031a3a1c0c58e77050a39ec0c38c73017a3a2c1e88e8d09c204cc4b98e270d12323c341859b029f31641ff400b9cf6053c71f800b1d0e06240c2818d1cee39e46398e9303ce1d2c74881670ed91d2e0a78e3f017a0e0474541e7817a3a2c0998dc480173a3c3a5814f1c7e002c73d80bd1d16008c73f824d0b1e19bc0f38e7703163a4c26f91510b36323c0cf83811051323e05a8301060e09c474148298316323c74941e7804639fc005824d22ca46cc05e8e8b050a079c0078381225a02ae0998e90801702f474580231cfe01ec0558e79030606140c38e771d0e3a4c005843d1b89053e73d80231cfe053c03d8001001239e40c181851cee3a1c09890c112e5053e73d874b004639fc82493511d2609347438189030a4c5c73b8e7918e601c432c8167029d1d2e29080231cfe030474a85250b323a5a05ece8f004639fc06083d3017a39dc0c4818303163a1c73c8e931cf6093403d874b1c7e45442cd88291d2e0e7c290859690533a3c3a58e3f004639fc05e8e7707a6060c73c807b03123a1c1269165235245649ca8529225201b23a5ce8f07a602f473b81831cf201ec0118e7f1cf60624743824d22ca45640c58e93018245442cd874b1d2210ec1b488290a424dc2647d3a725863a5a05ece8f07a6008c73f80bd1d2239ec64784451d2606340c38e871cf231cc126828500f645948969159026238fc3a5c3831d2a1d2c7444c8f9d1e0f4c6478e87030a39e403d8d37227a34dc7478e7b191e3a1c0c68e9309be0f4c0118e7f0182093c74b836922b21c348164d37804637ec73f4c8f9d1e0f4c0118e7f049a37ec00540bd9cf63a3c2708133017a0b5e898869d0efa0b5c0cf40bd8266008c73f8c8f017a34da9b8c5971d2d4c5e0c4909f9cf604c473b5049804639fc0c5818d1cee19cc7434d37850a3a1a339d09f1cf5045631585b6817b06240c2818d1cee31cc85b8e928047008c05e8e3f1a86412205ec02318ce319405e9395273e3a5c742829703e24c5c29a9370817b02f4011818b1d260624743806d235204549ae8e8124d60cb61ea8e8e822b350c01140bd804602f405c8c6718ca00ec01e8e7d1d1206ac0f681eb0c120a8408c8c688047008c82481151d2e02d474a832d1d16))) (q (ReplayFast.packedGroup 6 0x3a540118e9710523a0c74785a30f4a018401085210a6e39fc12086890d8a1b2c8d9868303c206840d18e7d009e00cc190c32106521d0474446898d123a040118e9710523a0c74a82211d1e168c73d800b0dda487c743468980463a5c4148e831d2a14dc73f852104423a3c2d18e1323661b140a3c14721e639da110c0231d2e0fb43d280610016030a011ce950f4a018401080230a4214942918e7f1d16337c7408e8f07ae16741108e7d009e06ac019831906420ca474486db1d19088674a80230a463a2c2928e7f0a4208846cf81ec84433a5401185210a463a2c74785251cfe337c74087a51cf6002c1bf83811d123a44270822107ca387a011ce8f00463a443448e8b1d2a0974741859d1cf60e0c74483dd191e4564749870d18e61d02011c7490fea1a247458e950b3a0f843d28e7b190e1c34341915906ca0da418f843b1d1a3a4c1f38023257d1d263448e8b1d2a097474180c90b3a0f842b587a51cf6002c29f8e1f0e923a241c18e91190e1c348ac836506d20c7c21d879d1d191d263448e8b0ad614fc74a87a50016097474180c91c3e167473d83dd191e4564749870d07ce1d067c68e8c8d131a241ba86891d2a3a3c2ce8e7b07d63a4c26f874118420e0427747418ad61a247478e7b07d63a4c26f8741226a18ac2b1818115460b744cb4741a2ee13b2344c7a500161d0473f86891d06032470f46898e8239fc6e58e7b0d123a1c1838e8f07ae3a542cf82530ad63a3c2da87d321551d0674a876d1d0631ec3b541479cf6008437681471d0d1c1612083d30a4e354c386915923661eaa35fc3e91dfd15560108814888739ec01084df09c2394c74943dd87a61d22163ce7b07a60fbc74984df17c506ce7458e7f04820f3c6fd935682cf3a5c1f48e8d07de3a4c18f807f03420f3c010800b03b606ac0d98e7d1d0208fc109816723ca459466a85a30d7e456462e836306ca15546fc8443088211143a78e77058e42f21d2ce830b460fb41f28e971d1a07b40d581b31cfa1d0474042f787d6319c63282f700ea26340f642f7806207b2175c1311d95081e0f88e7b1d1e00267428283052e0a4473b80091d0d054e01d82031cf5051e4408e84822f0904010800b235246cc03883a5191a0a0c09040afa11a39e2055c69d2352080a010c02f01563a2c01083cf2349008608b80af1cfe081c14181531d0e02ac7458dfb015e39fc0108e79028e00b468392731d02068c10682f71cfa48f41088301215a3a0a103c0ab1d1602bc1038e7e82a702ac74581531cee02bc73f8285040f0bac6fd814722ca46cc8ac80af1cfe02ac5a68e8a822f081c749802f00fe26b474640af815e02ac74581531cee033401687670a420da4379903d03d60a0c08b40af9d1e054c73b83dd0e0a3a5c05791228e0b008473c80e701ca00b46338c6521810f7674780211cf2039c07281531cee051c066802d18ce31941ee8e3f015e3a5c82482eb03de0a0c89640af81563a2c0a9802d03d63a54057825d1d050f760a98e7708723a3c0a380cd005a1c141038e93005e002c03f80011d1a01b41f383a30cba133c1d586832631081e01682071cfe360c1038e7f02a639dc0558e8b088a051c066919b06d701f49208e8085d700b403e8de2840f054c73b80ab1d1611140a381119bf60bac9aa836a804302ac74586c7040e3a1c00592e900f6044473f80210a42051c63e420787ba3a0c0888e7f02a639dc142820687bb044473f81531cee01ec0558e8b028e0334013800b07ba3bfc71f8e7b1d1e04c41e98e85198e44b47498283050a491c74343dd87ba3a5c0a98e7700f602ac7458147079e0fa41f792bf1d1a3a4c37b874a80430f7474b81531cee01ec0558e8b028e1f5c95f86f700420fa41f78e8d1d261d2e18f92848043002c1ee8e97004e00843a547d787ba3a5c010802700160f3c3a5cd9b0185081e016874b040e378a3a5c0ab22790f760558e8b0e960f74741474b82a639dc0888e7f10a63a141428e870fae1d2a429c0ab1d160f840a3807b257e1bdc8f287b3022239fc2948b4c8faf02ac74583e1022239fc294807b028e0a0c8f292bf0f661bdc5a6411182221d9a344cd2703d5081e03d82c9147e39ea088c0ab1d161b1c0a980ab0286044473b807b1d16051c066800b0b1e40f4429911d1b223a4c21c814f87de135a088d2ff271a14ec2ee80e8817b039407385388157044473f814f1c7e02f40558521028e1f5c9a8411190a604420a7c1531cee02ac010802700160dd487980c2817b3a3c1e88c8081573a3c017820700ea215c749845102a602ac71f8c8d087239dc0a380cd18ea3202055c02f040e01d442b8e9308a23a4421c81531cee051c066837f015639ec74a8e8909c202f40898e970d1220a43418e83029e25ca42bc02f040e01d4208843902a639dc0a380cd09720f5442b8e3f070202ac73d8e951d2211ac277932b1ebe1be426e86030fea152c4264857805e081c03a843902a639dc0a380cd12f2044c42b932a92f3054c84f420782220a0c0a98e77028e033401683cf07ca0fb40f78e8d1d2e39fc03f8979265639dc05582071c7d25e60a98e77079e0fac749814707ca3a3403f91550ca60444086843d1d220df41c08e89251a38fa088c1531cee051c0668111079e0fac1f283ed1d263a347478e9700fe4afc8cd8683087a3a441be8e891d2a) (q (ReplayFast.packedGroup 6 0x4c73b80231c7e0a0c088854f1cfd044674780678d8e3a2c1ea83d71d263a5c29b82f68013004c73b80231c7e49840048e7f06d6004c73b80231c7e4484001803b225a39f414190968013004c73b80231c7e49840098e77004638fc0338e8300120c0408886590cb619bc3648e7b04b60b748d040098012002c17d4111804601c471f40678012004c73b80231c7e430c7428283061a019c03d8cea80cf008c94d8e3e8013004c73b80231c7e3a1c73d81310012150c73f40098012008c71f80670076425c73e406780ce4554329811080cf00240098e771d0e019c73f82850f7d019e9cc800980ce39fc0048e8e8223008c0378e3e816706ac63440098046002471f4067802639dc74380230ce638fa009c0231c7e00840058555087239ec05990f100ce004c914813d05d63a147488e7f0526115c7438e8b049a429a033ce8f0aaa0f4c1ea915d1d15004e0888e7f00260a0c059868100c63a3c033879323520b1474381e51a6e14846cd8e968223350c009c555004638fc0888e7f040e181c00941119cf615540888e8b08c63a3c22b8e9109c213bc08b83771499045e73d8e8f0aaa044474584571d22138423184ef1d2602cc01185211b8a3a3466081dd13c5044605990f11d1e155421c83d31bf60da2009c0b321e2018c00985550872008c71f8c6718ca081c84b85211cfa36540f5845f03423a2c0ef8368816715540118e3f18ce31940888e7f040e181c0598e91089e42040f581111de502ce2aa8063004638fc0888e7f040e181c3298e7b016602c40108c6718ca04f40a9928d1cfa3a2484b81ab054231a2088c65300cf39ec74785550872008c71f80671d22115c74583d3022209347428e271d0d019e09e8070802715540098e8b08c63a4c22b8e91004638fc74180671cfe045c3868e8f07aa136c5f140139d06019c73f82410aaa10e4090865321e21a046fd81e100260d9a090c021001604840118e3f1d06019c73f85550872018c05980b10042319c632860b02ce3a4c22e84531d22054c0378e7d007a09740d88c691d11059e12083df0221019e010800b1a860482031c2a51d02021412781e31d16019c03181671cfe0904005826122ca01fc74683e501850a96127806302ce39fc120807d22ca09860118e3f00c6059c73f91a914863a240f18e8b06fa045a12ec021001604841478e84849f3a3c1968e9300c6059c73f8241004638fc12e824f16be3a1c0f18e8b00ce0f5c1e88e971d1a021c3fe424f849e078c74584511d1e008c71f81e31d16018c0b38e7f07a23a34296935884bb078c74580210016048c231824f865a3a4a0f1ce8f00c6059c73f8241004638fc1e98dfb073d059e747806500c6094c0118e3f00163a543d280c303c60e94745825d1d2e059c1f783e903de3a4c74682831d96111415291ed00062a9a0f1ce9503c60dd474541e38a42018c2d1825d1d2e0fbc1f48e931d1a4b148ac870d0df239ea031ce8300c63a520e4c03d0fc900260048e7a8367068c094c03b00de0724338865a80c7008c71f80630a42093c03187a5001614942938e970e863a2a031c0630251051e01d844c80c7018c73b80231c7e49843c8412982523a5c3d2800b0366051c73f41b3836604a43d2800b1c3e0dd4745938d1d1e008c71f87a50042319c63281e31cfa425c0d5860918d23a241ee803d154d06ce0118e3f0366093e1038e7e844342040f641e3804638fc01d83cf0042002c593806f1d1a194c1f390f11d260da48b08ecb1bf106ce0948e970f4a002c0a3c0c3049e008c71f83cf073e31bc74541298f4a008c71f800b1d1e030c1f683e91d163a3496286f50f6604a4593803b1cfa334473f8e13212504a63d28e8f004638fc1f48e8d07da3a2c96286f70cba1bd43d983ef1d260f3c0948e7f0a6a01bc0118e3f0042319c6328003007a00ec7448e7d212e06ac634828305421baa094c0231c7e008400581e300e20a0c9148e7a804706cc290812900461a2474140239d1e04a40d98521028e3a2c0118e970f4a018400583d301860fa41638e8d0e1a0c7c2bb41298366008c74b82211cfe14d42978e9501923a0c74785a3028e3a2c1e985211cf6002c6338c6504c239dc2218d530e1a1c448ac86c906d21bb421c81291d0d09861108e7f1d2a03247418e8f0b46051c74583d30366148473d8061004209846a9870d0e221c248ac86c906ca0f741b486ed001a0c7c7448e8722aa3a34028939125b109860d980231d2e3a3c0648e830a42051c7458e951cf6136426f8e9304c2090c8458e8684c30f4c13090f122aa00341b242618b461b0418482608443051c7458e8f07a6032474181b30a4209049ab41b3828e3a2c74a82211cfe149c0d980c91d063a3c12086cb87a64d5a0d9c1471d163a541108e7f0a4e008c74b87a51cf6018400586cb03663a0c35f8e8f01863a341e983ef063e3a4c1b2901f0df106ce0a387a500c2002c0d980c28d97051c7458e95044239fc29386890eae3a0a344c1471d16008c74b87a51cf6018400586bf1d1e030c74683d307de0c7c749836509be456438683f719420c86028902a8443337c0f68cd11d02006c73e902b00fa051c7458e95019241b20a3ce9500463a5c4148e8304423a3c2d183210e221b240a343218d123a540118e9710523a0c1108e8f0b4639ec190934721e61be48ae8e768d13) (ReplayFast.packedGroup 6 0x17442e9849b176d0d2e27e9091069614726fcc4ff0356146244ec89d1395262e4c584c31309378e31385ae960f16742d18fb0960346c45808b069baf0bd41894a87859a2a1a550cf311eba3b1c5508efc87f73d742708ffc812302441fd4bd580f644fa4c9cf5107663a8a4c4c4df17a90f864c984c313110da61f083689b9b182c2368e050bb217846cd4dcb8726459a6e2c3d1075e0fdc048d2070121370e24c84ad086d367e2b984349b37478c835424f854a093a533c1610fb91dae2f8876a817b0dc405e8032840b334410281ab14ce14bc9af4a679b36425c0278a6719a1366e6688205035614c49af4d95a4f21c2a6c8c35103a921861528860975f2ebc1698afa9b1711dc2408a3494cf06ac84381d49427299c4dd825914253616058902a8a2b0f5c2d083fc840b49041cb909b009e081428a902b018a08e26c1c0d723de048a102c04f0409326e2f78c9a9a8701540ea4d3785a20b344a54d27826a336c0894d2580de301c01c80089a3311dc94c4d0d87d20e8a59dcc21167625aa683c0852061330603d9154993b10f49594bd587a2330464e4b0189862c022abc3ad0aad137626e8f5709b63d6a030c061009a2f5226ec4dd1eb5249616d82d91249340e028835c90d70bac43580f3114933d67fd859f1f5933ae0c48313219533a68598178839b159c0e687031159331e0c383e7221e4232650c5d50bbe14f264bc3e91b2d323e0c390ce991b0fd42d54c838902419a640c48f020131f60998e40839b073428b40e9823a03a20e6cb7d039a147a63dc7032265217e63d885f112931ee07680ef158d24362048c2e90db21b448680ef01da2bf2436c8dd10da03cc4534c7584e208d2639cedb1bd63c0a612c5df04412f162428bc497e730942418bf2915f0a3c236485f915e2574078885e915f03cc07688ae98df09341248f7298d30afc1104c6799ea259e16682db12cd31962ea85db0bc245fa0aec0e502b931766168ac905a224f2616c2db059a257a3acc5e90eb1190e2fb8642985712649484c29875a4b4a610c3d30f61307611191a2873f181c1cf46bf810e1afa609c4b324b53046040932491631584458463184ce18c2603c03700dd0de63038378825f04bc9684be988764ce25e0c48f17812f8e2b192ce97bf10246744bdb8b9e175c2c8854107da16525afc06126212d4e13e92c6969b17dc68c41ff827a07fa59cc12f1ca92cb62579326959b09ec8c14aad83a207540d68d02954b01648374aa3845a008a54bc3db075a137c1cc927507ed28fe25784f093db157c2c683752281275607d80f9172d265e2b2834f0785263619b848116a5260620085dd240610724bfcf630c2d25e625f8dc292e7158c45c496f9ace174c83f49418aca0d5c97d8df50bba13fc7f4910d222123ae0f68cd109fe146246cc26b17f109e608682788eaf158c1338757259d18063008dbd212e381a46ac095019523461c6876107150bb621c84cc84f30bb413c8648918713ec74d853a914707a40de48679a4a184242bcc970c2512962029067094a03ac8e64853895a4342414c3770c0e10242334815896213aa3f2d02525721b523ebc4730ca11f4e3e98c2b0afe30b23e9c56f0aea30a23dfcf4b1e3204c473447b38c0e11b23d5c34f1be91e76259842e8f2713ec8b9479188da035c94b422184420ab23c6cf431e1604c472e476d87a60fe233fc043067219fc047476b88f6492a3b3c0630a791d5e0e881d50ac649423a5c45325b51d2616689fe8e830b344fc473793da26ea395c49902051c466c283888deb0f4c60e461b831a1bd484583ef0c351bd6258908a8b5b16b431646eb8bbe09f413d88ad1be91b6e184850520b2362a363c34f1fd50d9e1f383668d83219c36080ef01e6228a360c8d901da2bda2acc56f0ab11a261d08386815702ac99a467382721df485d87628ce30f6c64145bf82fa014c0bd457780a6028a2aac5631659153e2fb864324f6211c3c6812b1bfd150e1fa85a48a231d1c36685bf0a2114d62b18e568a5b0cdc287444386b23b4a1d2c4fb23ad0e7e280926486d70ddc6de436786464c52196c5630b6d0c26017801d01f90bde07780f112810bae17580ef01e22522175c97f01da2bea163caad154a0fd454b42a597d20a94242848717b501960438065226d0b164c089d48027004c7598ea904263aba152cbe9180e2fa42418bde850b16742d08fb284c348bc609424f849e23ec46e847511d509760c3908c82774c1c12e8ecd0276393212ec135025e3912127c24f24862352127c48111a1085e46188c70902233a103c5d30bc20aaa059c065016507966eb896e83c70d347c441df8ace14720eec5d10ba62eda0b3c67b01ed054e1668af282430b7c5b241178b8a3042088c2cf159902be0c684d480cf15a468640638bbe17441544023818e0154052901922f500861dd91888027004c7cb821b1ed1004e10f82171ec9002e5e883c48013002c14180671cfe004c73b800900c6425c73e93331d39002e0098e77004638fc73d81310042002c038908d0ca61cdc73c40679d0a004c73b80231c7e39ec09880671cfa00ec004824d1d0e0904741830d0042002c15a82830e5602ba033c00904823a0c12390928013008c00480cb00c500260888009002639dc0118e3f1d1e39ec1ea806702623a4c73f8e85248e150c74341118012)))) (q (q (ReplayFast.packedGroup 6 0x1840ae860f0d6a02bc26a818b25151ad6304860f06ee4bc4850928708270ddc3d2811d08a601ce88d8b9680c3057430488150c1e01cc24f80610b1a0dd45f585010a7505165028b6505ca27ca030c07302ba183c127849f057e3f6c7eb83d51bb214843d2841300c2319414e8f991f7a01f41248e1b10aa446c7e58e810632456a030c8150a0207a46ed8dd90c120a0c3d2814510aa0e2c1c2911b02b61cd41ae93031d7a01841d58f131e8a2a6c77341458c12376c6ec88150a0207a47eb8fdb0b360a0c3d2853b06e2386c1518f131e8a1be43869131028a3b9c06d8061255a0e32280c5310a5e0e2c88d8bd70b69104e0ae860f00e6127c15f824f1fae376c6ec8fdb102a1824290859b05063e042098b5318ca3e646c386b50d061be47a244139fb618242ef850100c60ab496d81891e764c540918fd301ae128458088df1dce03c45124325a05e391c46f418fa42a2742039c81500e6048605b858d1a2501ce1bb8609064a01cc2f082a108e101ce19281e9102a01cc297856b0c1e0afc1bb818f08e6104c22781211785111e0ad823a882707a4107859b0f4a4aac17d839f1dfe08048248dc71bba37546c98d2100fa103e1249150873f4be482483798c4e16da0c7c3770f4a451c2e585d9031d01ce19281e9102a0ddc7ce86090f4a0e7c87380330bba3d2c95580c300e616d41c48c111cfe4ab46748926864b0ddc85092f121c611cc30782bf0c1214fc154856b0241063e88d8d9a82bb0de4207856b088e21540ae84b90fae0de41c5911b1f2640aa0aec815081e111c2c687a51a9a0c94150829d082618ac2db815d031e3d32209c5cd0bb620546a685ad065a249a192c40f088e14bc1bc88550c1e0afc2b5860909da189431485e3064a2aac15543258f46038c05a8413003a0c9475644478c1e0afc1bc8d0304fa111c97982a7031646d2223c4ef081e0de430782bf1a9a15ac239844712b22702223cdcd088e2d9417289f49b9b0b4c4e34d038c1e0afc40a840f0b1a15ac1bc86090f4a0aa415688371f262aae16f87c789de135e2398b64881f20542d7862b0ac616d4276837921fe432c26b43798f4a0ddc249838b070a1f1c88d8a3f1a06057c815803106f2103c1cf80c91b9a2aac1508e889eab257c26189609ea70afc155818b09ad350e11b8d4304713d4600a90ca9e9b39fc4934f4b8bba14c42384ecb88123d2c15f8eca9e9714dc3d9811f22553b2e8458eca9e63047407e4f1983d20e7c20487a5023a00cc8bb8ef29e0714fc65090749de73e2c2184ecb8c120aa4153846321413b1e2f6918488bf177422f92f09d532a9421a4beb8b1a0dd429f4789a0e21dbc390900b0bda1e2432184bf05be15ac650853f06be405c084844a91ff0d0c0194815902a15344ff860f1d95111e203860911fe130c2ef844696ff0fbc0614725896a1784740835316fd111e2f6860925e214f41af856b088e1c9470048f997d6301423f88f897d7121c23d88e897bf03e455248158c1e297c76388150c161e941bb85ed17d612b48ca8bdf22d60d0c08e8033172e3c0a5f5ca4110fa2fac7538a28981304746e64beb8c1e297c40a83771d8e124c3d2891910fa12c45f58a29232a49545ef834313aa3c0c7414beb8bda29043078f18902b205475448ff8986101c15482ad05be042431a4815902a30242f88ec7096223fc5898ef321a22faa78cd07d1891205651b85f11d8e21f478c900914521dbc24c900b102a12e48cc8a569e33183c43e8c4920fa2902763cec714953c0e0f492f09d8f3b1c91b8b129de741f460b4ecd897e33dc38b91be9d970b346244a0b93f20b2c50547b981f21ee2763ca4110fa121c2f684bd0ca216748264ec581ae338a75dc0d705593ae6304853d25e23ade1ba859496a72d4c9224eb385ea030a757c4bf08f61942754c60f1892243616d891889d312b4274448d891a2432274c48d09d13a8e18982ff031a353274ec09f096e05f2324c10d0c9139de2b78e76895312dc254474d88f61d3274bc4091d113a567a68f551ea53a4e7498e95075e0eb475b4e959f860ecc75c4e939d763f441d88fc49d230aec18b4e8f846e08ec06382709d1b06c47624e8b8e0205ea6cfc18502f5029e06380a68f731ee46cf4d078f72341a6e6c7b91b9902f63dc80bc9b371ee46cd4aa58f722a920e6c7b9039931ee3dc8c7a93ab1ee44ea49418f722502375c7b90dd52e5e3dc8b969d131ee49314b3f8f722cfa5bec7b916f92f963dc8be49d0f1ee499f4e858f724c3a741c7b925613a063dc9082915b1ee44564e7f8f724d323fec7b90ff939f63dc905a9cf71ee481940c38f72030a019c7b9006515ce3dc85728e9b12ec82546fd8dfa16922ddc5bd0a59143e19b898d0b7216ec3a6850e8fd31ddc3f483148f3b12143ce44a9813e27640bf838f095139e62b4809f047539de32593770b4d2fee1c98bfa8297052c875479da2c6431a1a3c3470f391bee020821b034a023490286fa9cd307a482a4e5781ae048a3d1c7a302451f0618d83388f731f043dc46878d0e169272ac47b209d394e098812b1861393625684f09c8311e47d54e3f87a60d8a71ec0a502f1389e2b388b89c3f10ac956452b89ea14aa702c4771f5524ce49982db14f9261626184bd029226126ffc56506ae12cc71e40e781ce05ea6fdc4b5086d155e2ab85a4976f) (q (ReplayFast.packedGroup 6 0xd263f1826722da179c8ba91c50b1a0d2440183c924d11e2607c8fe8808b123c3c4846a80474b6c762400b80c2157c2f387a50046002c0228351263e4bec2ee85d70ba22f7c7f4495998224a4a156ca0905a6272a005c00b0c1e01843d286eb0abe179c28f851906a217742eb85d114c20ab409084cd12b231a415f849f01ae3b9c7ed88df160203c45ec49598abe147c1a888d9093e10ce98485af07da4a4a156ca610abe2b744934023801601842af860f008a0d4498f92fb238617742eb85d109fe0ab4606843308e607b401182bf00c60b7c89a8b64804701140308351263e17742af860f00164bec8e185d70ba20ab46068433178211cc0118beb16c22d0409180c126110ab63d286eb0bce256463440458016183c030855f130202dc5ac8045093e4a4c1b68c10808b1e94375855f0c16011415f82ad023a073487f85b6808b02dc1b992930c16157c29a8bf90b5e2d048488cd1072e0fa44ac8045089e2b3a5acc0b700c2157c307851f14c20d541a2902b15ba127c608838a95bb030405b87a506e639ec7ce4acf8bce1e940d88b5f115a0e22530c55f0f4a147c97288ac93030184005892692ef25dc513848710e925de240925e92b31e94375855f14c20ab41868bf8924f157c9844789831a482222fcfab12b202ce56e82cb1591008e29a88d90f4a1bac2af85e70a2e470c2ee85d70ba213fc493918b159e20dc2d783ed0711002e030855f1a7a18248e287ab09f64c6c3d286eb0bce183c0058023057e0804630845f16a6127c12780b301b6038c298c4cd02761e22011c55f1a7a0d141aa89ed238a4c6c3d286eb0bce236429882f524d20c545b08023039e2d0463f8df919d2405a005c0610abe34f430491c50f564c6c3d286eb0c1e040400582bf0402117c24f824f170213343c4c8df1fb5002e030855f1a7a0d544f691c50c124c6c307800b0f4a1bac46c853105ea14d40e787891bf20dac127478993da157c69e834524d2318446c8b3d263604041aa91c50c12073c6fc8dbd202e0df44f08ce30c1236f41bb931b20e21dc44b187170f1226044bb4045808a2fe24a0cb5915b91eae1bf82051b79002e3d585d10bae17741a786c721c21e9437585e718ca31a44a08ca1071a0e140ad800a9943328424f49418abe1e946ff8941181932863d584fd0ba2175c2ee85e7023a115c5af8d1498cb1eac2e885d70bba1b1c870855f0bce14d42d7930923160fb468a4c11a68e16ba606c0d701fa01645e14c0185b6246a555c60b08120512530c7a514c237d402e8e8115560ac2530c5df14c12fae16f830d225e2d92493c5df124d2f0e3d2851f0a320d6c5be4b819cc63b9c09b8f44959f07b41544aab8abe23aa530ccd10561249e2e882ad91d60ab222fc4fb0c12179c3d28c61256a02cc22f92868793157c312931505f62fe41e4822d2195205682c92b48f670d0c74147258f4a158c73f85b680c31c9403087679416152442e41d3806200740e947258a5e205235acc01181916fe2478373252516d6530887c8a730e84012443185b210c2298c7a50185018640a80610a5f14d4280c431059a135e16c89a4886326fc16789a2882702d405b84d2873f02d48cf42a1890e11ec43b429d8c120aac08c8d7880ef01dc4b141458bd2178c3128430822b0dc454d40618c1e205403084130ad60afc2f487a5028a0b7c150811503d20a7417d839f0ae6135c88d439f8b1a1e941cf9049219608040ad8397242d045615087a5102a018430787b3082616340a282df0ad60afc97890a50bba062441b812301ae135c1c5843101920452150c7a5102a1824030860f0f66104c2c68145057e0dc442a92c1106e140415641458f4a2054030860f0f66104c429853110aa07a42b582a10ae6051488d42a1902a1824030860f0f66104c2c688530a620afc42a852f0ad60a8415585db0a72051623986b5028914e62f487a5070a446c1a18b3e854317a415090490c4a4dbc1008d83086914c63078061057e18243d282a921420dc4280c72512c9104e40a8413016e344a209c60f102a01843d982bf0c1216fc16f876710a614c429d850108e62b3c2098b0105a62812298c60f0f4a20542da8061057e1d9c14e81e9243a17a41b885310a722a6c49383530f4a3bfc73f8c11071a0744212805e8ecf182465092bd055916fe307881500c21ecc15f86090f4a16fc9c6853b05564b6c4b284b513aa05ea2dfc8150c1e0afc3b3921d00c21e940f483710a62182430788150f660afc2df8964953717a42b98b3e93830d4c1c6804d086d16fe2f484b50e4a178c155857325b616fa3b3c6090ecd1ece204848f057e451c3d988531d951ece204848f228e0ddc3d98f191e05249e05a90428faf08141c4439f873e16d235ac65108272c040aec4c3097e2e02090cd8b144611ec51340d385962b1a030c815024201840ae860f0f4a1ad4209824f093e1f5c150828d1e26135405a81871e7601ec0698fd725260a347a2829d1f7a0a84789828306e221547408fdf07ae094489681e50256013477347d782ba183c2098061015e18247a944138d6a018425c837708261784150938d0f6615ac3eb441386ee1ad4030815d0c122054209853b124e182430782bf21160aaa493c7a5023e117422980c3073e03248e5441380c21ad440a850108e6104c25c86090c1e0afc99182aa8d6b) (ReplayFast.packedGroup 6 0x148416c82db05de002c4928919120a1da42b38b32924b153448f4913893217a45dd84fb211e07749b447ad9a322f7424288e88b530bbc2d487ad12261c949978a0c92272b3c3d6ca090a9630042d48a090f5a438499793130c56484416d82d9135224bc1fa892a8f5b282416d854d123116a617789670b520bbc30787ad0b52241c48985a913a2282400582dd1396270c4d183f50ed228444e349138b522b3a3d6d0e118911e864e58481138916a617789670b520b6c504854d21c224622d4c2ef12ce0b6c504854d001616a448c89250ed204822d4c00b14120b6c16c89090be60b4c30a87710eee1dbc38b864b20161eb42d485671a7a24443b483331f56244a2d4c7a1135224c449783f50b511eb616c82db05a628242a68971132a0fd43d64b4785b644e2495c2db05b224ac4988a11122d2cce16d89111226246c86e8bd293d7002c4f54ad1960611fc452495785b6255a4b3c72512ce152c600496785de259c3924acf85de266e3078c488f5b17cc30a876f20161ddc32582db122e1eb44cd85a98982306c2b782f1215a16a2508c56f232d28261778c66883b46bc20e42fd85fa2eca4bbc5f10be62d1a3c4c4ad14211da638181eb06d50bf61698b0285df0bf4568878905de2cca3b3c48f177d1ad61a891c285df140429a82fd0ac64c4c29085e90016183c15b8ad1096a2de417782f91b9216b42b182110b363e945c08b591eee0684120876885fb0bf42808ad121ee28243b3432d97ee1ad217ecad102c21404108859b0016183c3d28535056e28245e185e7039a1c0c01781ef074e2b3c06083cf05fa009481b832d12ee48041778fbb1f723ad41d78d9507f125de00580c105fa141c8e1897705de3ef47bb8f6b070606cc7304bc394122cce28087678a6a1d9a567cacf14132b44280832d04d22ccc239929114112cce2808b790ad614d45994b81a6ba07ac0d5823696f345a42804b59841e350a599c2ef16c92b76587848115e92b46280853512c90cb61968500959f14042b19308955f11ac1be84708f13157c3d284b5263e0d441ad85dd0f122df2456c8ad1be92a3e6a69291097211cc30782bb26460c4a53ecbd1071121fe242887e941b28344834a7b896a2842530ca61059e0b345344a6195020b645574a118c0e0ddc24784090f224952177c00b05dd28262398a090241283616e82d114d50dae303836a886310c448282db134528261bb929293db1d243c1494d8ad225324d3d26d01bd260656082cd166525662f48e9692670b6c484490da6020bfa475c10100111eae49987ab05ba2522461c2dd05b224d2442c0f1090a18542c487710a1a1c5c6f3487993660b644e64877921a2732401c0d71c451f8e06c8cf28faf031c2bb40ff81b603fa22fc45f0e490b564d382d48f8f015402c818088bf0b4c22f47ab85b224ca3c1ca7b059e2b423a4c2d9059a2a3a211c88517ce121c46d40bd95da27441c98b0a801702f4429800a81c7488443c8e411465037e53e82cf15a901861668b788017002c03080e30e4a04ec298848501e217b430a87710e2e16240df842301be147a2c4c6150ee21c5c36690610501108e1998422827728ac2a58a2e81c7018406f87c700c213ec304800b0f4a04ec63d80e308e60a441bb8411023a11b2148c291144611fc43a429188ee121443b40e38c121f1c0308d3d00ba179c3d2834509f6038c3d5833321c21d242c483a706fa00941488dbc8e932cfc20090710ee21c5c20e82a7938a0a7616689f0827734f402e84fb039e39a414e859481c71e940308d3d068a1f1c02e8e810c121eac27d800b0bce1d2445682a708e6080459f87d701b6038c09d887508ee21da153c6090f8e018469e805d0f4a002c3a488ad0f56018469e8061068a0ccc30480bd00161e0c31282a70b111e0e3d28e8100c213ec30485e7167e1f5c06d80e30556373c16f887510f221dc91084c30f061c523a4c4fb0e911f5e27d86090bce1e941bb8d9b03d236f206ec0dd25591f1e03084fb26e61402153c2a709d91d260f48eb88e4b273c2a589d288bf117c50844558ace31ea05ec00b017a1152375c62b0a2d194605a826e8a6321fc2a5888288bf152c5064455864a152c42e434980ea4a4a192c74913a502f603080bd2626037e2b38500817b002c030845506aa02f4815837f01bd02f6030800b09f60d24307849f07160dd405e86090b2a14f205ec0610bce11541aa87a509f60d1400583490242183c24f8589167e0e2c304828303d200cc05e80cd01b6038c29882bf06020c9222ac06100160d2427d86090c1e146c24f838d009e40ac102899d0a790d2627d86090f4a0ddc6de81e9069222b44618f9c86931f5c28d4325899a0c947ac8f3d1df63cac738816324250a9e1be88c2853b13ec3048df91cd20fb46de40df933a421a005c00b00c2157c60785010bce1e940e680190b6e09a4815860f0a6a0afc100903702020d2405185af005e0a743f1934707120ccc4ac847311d615ac3288b6520e20b7c3b882a70e2e037c22a8f5508be0b3449d429d80c2157c00585b70a0209a429a87a5039a16bc2b586eb0c1e34f430491c513da1eac39283c9057e0a7416f818d0f8d1f8e2af84930822047445584c926110f2624991ca86b700641ad8bc325f6179c3d285170bba175c2e88ea88693179c8b687e3069244641338bff1005))) (q (ReplayFast.packedGroup 6 0xbc446c91c3167a2f8c506443385e210cc9508b4705e2038c2f986110ee21c5c8e1853506662252219d2a108e647142af88d908650bc6178892d168e0bc43d590d915f51eae17889d305e20b6c4d0894904e6038c3d58567132210147058e07133d0bc6178890905b626f2178c2f105b62d1c48882f10be60b6c3dd898f20fa21a23ddc0e325420c46307856f05760c42343c5671c0d0bc695089d101c617cc309876f20161ddc32583010f76241c16e8c1b23a647842b782f10d0d24b64ab8ac089cf379c2734895910e0b6c16c892c90b72254168885a9703241c55ec2d1137d24b6910892c89f32aec5608ab3157a274427c8ab8968f0d446df843090b321642428887968e454a42cc88705b60b6442c4887910e0b7442d4b7999be3a3a5b1c60b0bc611b4149802496b7083c45d4b3188fa41e2597c735129d219e2f8886693e327c42f14085810a02040588c74953b00a4015850493e306f42b9423982b60e5c11c49bb893e4a4a4c6c9211442022c4dd494f8362253a414d35d1e19015602a88289263121c966456d8ac624c227cc4f90ad922864f889f7131a27ba0a4c149114122ce24288b28adb15b41c983f517e127fe5988b2b1646220c59749fb93c60fd44ed48d193fe27dc4fe89fb110627ba447d34b16c12236468934490f726ec16e892088ff2234447847f15390a861508a3508fe21ea5accf411e1204c472d48ad96fa22b25aacc0308fe23da567c181159e05ea5a6d22302f9234694e88d096671c6c1c98b5481430f3402980a1078602dc1974aa9a3e62aa2497c92f07852c1e9578b2a959f015c5634a238ac218523d6c7ad181528265118a091c912b1e0c080a5016a4232543cbef17d90cc62f083308b2f02dc2cb48bb917608da53dc547120529c63e98d5094930e841c24a3b97e6240a1a0c341071128ae7338f4902623c5a163c7d317c2401210dc21b058d154e7f985531f3d26564ca8a64944731cc09b81311da128467a78e6b02623c7a504cdeb1ca1280e5e384c3179527d60fc8c9a826b3e0409a8f0a8a47148c29285271f9d148e7bd85231f0d27ae7ec8fc907663b022a9c553200527962508a96938300e401b80089357397c73985531cd926a68028fa10aa63fd2365c6cb20063ebc2d08ff884c348bc13043318bbe0cc24caca2107262922130cc05098609824bbcfcf1f0e149c7f1497198c62e5c59f45bb8b764cea273c3f50a86139c2d584e3048a437a254d067244203ac254423b810a020411d487f89ee24dc43f87a892cf2d6c56f49318ffe39fc9bc80c2925f4d641c344ad895a4842495c33301d637ea48fc33717f52416169887091f30d343e748c381f603e45be41f5a25e07d2442d2950b4921ae43582eb11b5220e2b6854290ff06fc199845e8fa3049c62a934f016a38f23dcc4f90bf9193e2f9864e8a1f12042874769859e230a06ec42701b91c960c290ce8a9702dc2a547218816304a381c62326091b66312804b009a060230ac4b3135516262b283cc8abb0f4c3e8454b81762f92298d34f1d15117e73c855d13b1107665489d086b7159428c42fd813a016c1e642ef80b60d72156d1e91cee1dda144c60706ee1024247929680bf026c02f416b837e492a09dc47309e2093a090c49f1fb9038e17782890a021c0c2b380e302d61c9415682fd13d617cc09d812111050bf6392800b0a96279c2f98a2b0a62048607884850b12475409042ad8f4a0d4425a92fb06b61ee40194121855a27ac09d812111050ab6005854b13ce14c451581218be612146d640e385de002c28082890ed24cbc30780e30ace05ac15681211a7a0ccc17e8977083a01860308afa85fb183c005828901c614043b4856702d60ab48708d3d06664cbc153845f059a27f44fb89ef13e60bf44fa445f938e27444e589c313920bf61c986d8855b30ac15d890481c70a24177800b055a0b542b3845f181e34f43b4833301c62ebc5e982fc81c7002c2f6828910fe18543b8876f0e2e1c8407189dd10ea288c5a68a24855b002c14482ef05aa159c22f932f0ed234f41568baf12ee23e4199841da0f61072156c2890016183c15e82d5055a438499787690242127c36883f51fad1b464e182d314051b2e5838cf481cf12c49538a1681b718ac31185e301b6039a326c44b14e20b3c563444b85b22a1a144c2ef0512112c0b5860f185628bc6248883252219342498a3a85130bbc14489eb0512247a254c33309510a26177860f14be0bbc307816b189209cc225888314a2121c80d876f0e421b2c51d905705111b2e80d87710e2e17cc0058a7b145e22143ca8c168897183c1778c490a9a1d02144c5f30c2a1dbc368852117fa043467f8289049a098430a876f0e424134365844a924b24945b18ae0924b0b2c6be491f8a9a002c4f249138ade190a43fc54b05de0a44489887f0275244e24991d106ee267494949058962438418b89051c0e0e946288a1702fa03640814905982a1f1c414c22d189d16a6092934f081a42221dcd34b06250776247882882d70bbc4828725120a27442d482ef0016183c62490e109f6241c0ee82dd138a270c4d187690ace271c69e8477066638144e4871b07261a3c81c816b077107762f38499095a2eec84781dd13824da2482c2ef05b6241448f854b1235241616d85a905de241424c84ad138224944898918920b) (q (ReplayFast.packedGroup 6 0x1cbc4e889550a2643ec0ef833301d625f43b38dc3131e261c4cc8e55075a34c227dc4fb2609128e06d896488ff130c2514421866e10821d2c3a510b510ce23f82d9234d0d1e2818432860b102c1a341f9976e41fa0b4d02b0db2056c027801b0e06013431285d900a210d4652888b041a35146aa801d0c460f341d38d5b18e20ec41828cf902d225d40fc895a8fff11f4766414b80f6052a022c409008916fe05b85be8f8b17dc4bc46b582c2217a26ec4b909b9169e44c8aa285e30a6415842c582fa440c0c0427584e609d44eb40db81c60b1428082110602018c06d86b505e21e6419285a70f7747a43bb864b0f5746f48ef4799859a27da178d2370f3247a43bb864b059a0bc23ccc2cd16d51bf68f487770c961dc40ef8a270dfa47a43b881df14591bf68de8a2e8d6b1ad461580db23d21dc4162850104220c0437e879903be169a3ccca2d25ba28ba37ec0db058a018c1668b9525ba2e4a06dc6b50a02158c13380db12e62d5c01282df225e404206dc7990d6a140416280db0bda1bf23ccc2c500c61d0237ec2cd11411ad62ab82c48b771ea45b745a7a3d21dbc80587770c9617b450f8a1d0f8a306c8f08b4b0ade22120efc74703bd155e16d84e7859a242a225c2cd13dd0e9616d8cce82af00640ab434596aa11ec24388e6858b038c16291e90ee21ddc3a387b70c960e941a289d11abe1ea402484e7082a112c5748aed169615bc25e86fd2505112e8f487710e8e357c3db84f70eee192c22589d289cf47a43b887470eee192c2ab89c2868b0e9428082c5068a47a43b8872f0e8e12c42d384e713a2357c96e8333091a2da458184b90f321eea2d3c3a5168e2bb2273d1e90ee21d1c4e8889f09cd0e9628083a5058915fe897925881b7099c06d83148aaf227c2ab91bd15e507d613381f48aaf2c442878afa868b47a43bb864b0ee21d1c1d289d109ee357c1a287b718ce112e2b78556874b099c2b191e90eee07d44e8434592720b4456242c581c61404162834500c62bac4e892dd1626158c1338be312e6056c5848b5707261612162c06315d647a43b8871715ea0b145878add16122d4476383ad24410b161a28063058a2d1c589434580c6250a178cb8b237a2e4a16ed1bd13a10b1625887a70ac62d842768d730ffa2d72110c9b30a9a26e20efc3370b75048619b851282232274240844b0f41036e16f8888810b222c16e904480c7018c34385a680c70e942d38a770242036c042806301c6183c2c88423058a0afc45140858242169c2b3806301c602140ef84ff0afe094c44140858b4e036c30780630242038c17885e706aa02149b9811116f904862d3806301b60bc42f3860f25be1ffc0e685d102420d14127412180c6169c3ff81cd25be036c17880e30bce183c088c5d102220afc08e812081bb04741104063874a12c406d82f10c1e018c1a88499177648443ef80fb01f20afc2ee81df01ba081c96080a51699037671184ea80c71ad406d82f10bce183c2d3856710d2077c2ef85d109fe2de415f811101ba018c3d592449107083c11b4869874a169c06d860f0d6a12c417883551a1e4dcc5be93730ba2159c2f382bf02222de403187ab82320bea35ac7ab0749169e06d82d489f7014c5ad43a581b625921a2c11d02230afc46840dd83da182c46892bd00c5036e1788883022213ec8e483a51c0e4dcc3158623068a0d4430484fb0bce343c59f8e8101ba036c563817a8223220c2d383510222159c11d8a748223169c1a8888321721ad40718c2b0542044242bc5dd11863fa22d3c88301c6140429a85a704a6267c42b88830a0214d42d3899f04a6038c2bfc6170eee192c2bf45a790d214022bfc57f0b4e255c1668b6d191a2e324abd1e113a115fe30b876f20161ddc32587710e5e255c58d857f059a268458848899112353242bc5ed058a108c2ba885692af2a1c2d3806091a317742eb8c24914715d47f1488989721b0a441c4311106099c071894725ba319a441c43110d3159c87482368ff312d407d81808f07009418682008e930b34335c2d9111113e62588d3e8223427408844e790d22742219c27b11450c4696b8024822304444d341f78cd60b340fb42f185e2038c3a483110d6a30ac55f898108660b345918b2b1c2a46f2219ca0d08650c463a488830f06159c18880e309ce2c1c70382cd09f1139e3a480e30622220c55f898105e24a8418081610c2e10cc2738777059a0ccc32591c913fd139e30b87710eee1de438b864b0d5610cc1668b2516462cac3fc84e688672acc2198aba91074a8429a878394c21d2618885010f061ad43a4457f97362e1c5c8857f24b11d262b3874906491e0e95085010622159c3c1874981c617cc30987770c96166c703874890bb293c1fa8a1c8f0714d45178a63143e291c8dd8a508e9321748c888d08223044416682d9151a1d245488883150904464e8811112ae220c3c1431185e2179c258899114de038c9508baf24da0c449404baf93a20c444e949918ace26443164b47a5ba274253bc9911c4d29d625a81df11864c72537c7ab05e1283625a9211234d268605e90c51615267e2b385e7253e26462eb937292af29bc1678ac4925b29d41678aca912b11cc9484869a5ba2bea3ddd2dd16151eae2af85e7253e175c96f4111822229da219c5ed0c2232448de42f185e224cc21982f1a542) (ReplayFast.packedGroup 6 0x395c78549b78f1a04dc22988031db926c672b8edc934b1f6476e49a19e8639743c6813705c23b724cacccb199218b24a8c09f13611b0e00586c2907f04dc41f4875922227140768874855f3a0415748f98bae159c1a785168fdf1fbc5ce48b383261632432ca5f1fc51fbe1668b188fb721dc52c8a4b146e1f6c39d900b1226295a3edca59149628dc25f87db14321ebc23e887c8fb7292c51b88f9145211d44a18a408f8f219410b886c85d32cd410b82e88ebf3b047ec8e671fc227ac01b83d501211c8e7ec8cb31faa37147604643897e1c8c32145ef863a0ec4338875f011d14ae2f7852b224d160e00d936a8573183c005811105710e6e2c1839a87f316741fc47b396fa34d2176c69d22620bb4959475987de13b23abc1d126da35a239ac7c7039d1af607190108c03036c4ca45ad880e130c35e458d890625422b6cd3d06fa1802213c1bf01b50f1e4e0806c85e317442ef82f125ed0d1606b873515490c0e0c0817d01b24d6a109c41308d1081e22b81248107038c10b8609010507ae02e8057260907a625a92671bf61034567408383d2158c04181eb096a17a410386170ee21d1c109833305573ed421a42138a26357c0df89d101b64852103c563096a17a423992671bf62ee42ec8333253e3fdc1a241e983d6141c0e880db05a9020e283821703d6020c21392a101f203ec2f482ab0b1a0c0a041c1eb042e12d4283860f010610bc2ec81e901b625cc0e841e9896a10bc20584090bb203e407d85e9057e22cc0f48e83207602c405c8d79040d020e07c80fb03d6085c2f485070c1e109410982ab057e4874566808313aa47d40194083805602ec04142ab81f217a406d877b243a0f1a109c5e9042e03ec07c842503d6141c307858d06060afc2c684b50bd2141c04180311146083c3ab80b5258215b4109848f1cad084e15585db0b5a3e6c7b78fa91f821ecc10982e513491d5e07d84b50bd2166c81582010b5a399c7e48f9b1ede3ea401e823f04263792041c425096a020c07c80fb0bd227547408033167e07a493492bd229d0c0e06d877b03a20f1c451875724d2025475941eb83d61f6c88685610eb20c0c5eb85b68fb7158425a85e90bb217848be87ef042e15cc0f48da9244e1f6a4cfcbe102220cb24cccc110711264623d91148a9f11d425f84030a9d078e24c81e2931f0ddc30387908363118422d81b0930f0ecc81083dc93070f441d683f6928b01f468e43dfa1b643c422283df128a42da4c0c125024e006405a902a9253391c4948981167204e47254981925231f4721497d88f211f45134979816a09c24bac9e3021a28d24b4c30901fa3a0475d405f81f6017a446c499111909862d082609167174c459495b9ef60f7c7c146c190d615d43604957a056081484a82a891af297c18141cb8396235c3ef495586a2215c28b44fd893641ca06ec5e70bba175c27e80dc8be713343e98be11ce9147625e85f281bb182c74080dd0065072e2b384ff0396147246bc5dd11ae15ca4a8cbf520d2419a34bc697018503a613e80e882932c344a58a7f15de2b5c4e88b1d02911eee30487ba92871f3c0338333071e4762498cc3d20d22cc20e1c9b90386274a495c3a90b0e0fc4442863e912b27440e189b690df2254437490b8f46416409148d19b1a0e9a461c48f048e22ee07d83531fd122ce2ee85e116a5228669b8ad705b625a21acccd91175017e1ac805e913f357c4e84895838621c23f4c4c326151eee8a780d724891ece2838a6c88672b4c4e840e9882203a220ec0c10b31081e17d8206848f1ecc743421782224a820bdcc4905b20882088c0e3042e04441a68503042e1f3c281860f083a05ec08887fb042d05ee3dd8503042e04440bd85ed096e10cc30887710e8e091c87e8d5f22060ccc0be8da90d97056c53e417b896e367c1a6817a848f091c87e417b896e1b2c0bd46fd869a0f12365d2eb1da5154e36585531eb6308a1e3c8a315490446281821702220bfe626809f096e05f406c8569255a0f320f5c56120a504460f590fd134e044416f900082231bf40f589a721fa0bfc088877123d10446283874702221ea217fc6170ade1fa2123d2dd134d07ae28182170c1e12dc2b0816105760c4c4d7918f05fe367c0c68185031243bc8f7931523fe0804016862d03d6364c6ee8d0119c237446ba8247078d221626f889c8f77183c67d46fd951e140a20ec2bb1d45085e06d81bf0a061eec239841d042e33f42dc86130ee21444495930c842f10743dd8885112a1bf410b48958f762254281441d883a036a3ddc0db037e221445086170ee21d1c3d4889f059a2dbc5c787bb173d228e0188ea49143227c28380db0a0612c43e381d5037e220c30b87710a2203ac50b817b0466434c45c860f0a06036c283888309620aec60a822d062d227e06d86cd837e1b3210bc60f178a085a44cc93111662dd2444d24f208e05ea442c60f0a0e4b24441c1d101b521a630785071891140e95080e30a050cc61b8833090bf12bc8684503886247a43bb85030ad2251c73b8c670a0615a40fa485b92922c2c57d8b110902320c673816317e917ce25f89828a07038c42d850310be17cc25181bf202a0b6c27b897490bf0b6c4a8485b9386140e071850305b6128c20ec1bf0bda1072366d01313a1140e2f684a3037e038c8f490150ee216f427b87470d9a))))) (q (q (q (ReplayFast.packedGroup 6 0x4d47bd878d01c2114c40d8f81053e2e0c7bb81071d5504d622884630269033621c8f7f03fe0f4c7bd837d08c63e04785837f1cba04d47a18e5d1efe138416b86530cb2436c33792d525660b8c0668a671e710b5e0388e5c83ff3dfc0ff8f81070639740068f4283ff07fc1738e5d05ae04f47a142e788e600042ea85e105ce0dfc23642e7800217542f0829f01c2118c94b42d783fe000472e82d705ce3c2a16bcf7f1e86138416b8f4308723dfc3a992d50506000c17c8301000d0b9e14f80e1103507fe7a18f7703fe397402882e707063e02173c1ff1cba03247ba83070486041c7558079087200047bf80b501621384173813902663b74785846305c23dec74083190c8d0b9e03c90d683ff041c755807908723dfc01b800d1f02138409e80070406194c32c90db22aa19bc17390c905c6356479c816113c23c2a083cf7f018a031c72e8f751e860c1c00681ff1f01003622883991ef5001e270813d2146080a000cf7f0002041c75585791ef2162c0038d751aee0f5c1e983d11f0e3dec7be845b08c20eec6bd4007820e3aac0068f81000e39747a1813d1efe13840638f75068a1b749d143458b1610e42bc8f791e86001c72e80011efe02c46ba8d77000600e401d8edd1ec219c47bd86f51e16119422e83448ce3162c21c80071cba00347c0800108c6349c785458b9f2600022bcc00d000e0ccc1c64107820e3d0a1ffc3d11ef9094e0008f7f0756094a0e4cd751aee18b2083c0071cba00dc0068f8100023dfc10186552302041c7bc85790391041e0038e5d001a3e0401b82030caa46047bf80b507661e143ec8a0c800f02d40628eab1e86001c0b0816d02ca041c76e4007818a3aac7bf80071ef20ecc0068f811e8613840648f750f0a19a434186dd07fd001e00380af86fe3dea003c0c51d5600347c080011efe02bc7bc85791efe0f4c7a180c51d5600347c080b50aba1c34385915923021f6476e8171000e0d8c21c843f138105c60628eab03923d0a057cf43018a3aac7bf83b300861574386870b22b21ba48c093370f8243b40478f0b082a3b740b09028801b3dfc0068f7b015e3aac0b880c91eea3d0c2c58f790766010c7c285a30eda1c2c8c081c88b170e0c0b8c0af001a3dec00081711e850e6e21c8c2084a70ebc7be83b326a63de20b8ceab1cba3dfc1e9839b0732032c38681711ef2094c1fb857987560ebc2a8d3531ef9072605a87d9141a023a0b8c171106102be00080c51cba032c0388f7f000200347bd80c51cba3d0c1cc80c71eea0f4c05b865b0cba1b2434181c907fa136437680af1eed0e6621c84530dea3c2a0e4c0c71eea1b747bf40cb9e8626dc72e400d80023dfc1be84511ef23e140068eab018a031c72e8f751486168c32d81c90cea3df49ac852101c61542006c0b700023e141be8f7908a23dfc1d9800d1eea032472e80cb07f23e1c1cc93591efa4e847c643f987ae0fe21cccf791efe0ecc0008d751aee254c6978f7d07a20fdc129c4d9073d032e7a1870d0e1646a48c08a371349003604482530702032a000cf7f1f06000426f8f4280033e0c1cc8f7b00023aac7a180791efe0f54006915122ca0e6c72e80c90dba3dd2006c00d1efe0f542c58e5d01923dd411f8f73145e1c3438591591bee46042bc8f7d063e0ebc8f68671088a3ce48598f0a8af33dfc2bc884121ea3d822bcc3ab076615e22c5c00d1efe0f541cd870d07ee0eac1d783b31efa15e664b8f78873700dc0348f7f016a45648d4925d04061e3409b8f811dba035c72b8439184206d670f8f78801b3dfc1ea8f87001a3dd40648f431cba15e47be831f075e0fdc4c4870d0e1606d46fb839a8af33e1c0068f75019239747a18f7f143e15e437c870d0b1606d22bcc00d1eea3d0c0648e5d1efe0f5405b8579130e3de40da870d13630fdc1d58d96836b02d48ac91a906d206d492e84391e1604dc4d84a1f9e863e1c03c8f7f22a216747c2400d80f23dfc12285a122a23d0a000c3991ef63e0c7bf80c71eea3d0c0008f7d00fe00347c382450b424542006cf831efa01fc7a180c71eea3dfc0068f73047e454436ec5a31f0900367be80c514823dfc1ea80b70ca619748788683258a0ff429093a08003031c7ba8f7f07aa0004329865d21e21a0c00683f70a2a0c641d585979a1a3e1a000c0c71eea3dfc1ea8001144d00367bf80c71eea14547c383d507fa166c36e85210b2d00060628e5d1efe0f54386870922b2287c41c8001198200343c68f3906c610e496d4a1f818e3dd405b823f1ee6287c1d18031041d287e0628e5d0776290c7bc43999f06287c1cc8bd11ef9291e0b28f38946f3d0c01b8069016a291c92e43999efe0f5405a8a370e1a1c2c8d48df723020e647ba80c701923aac7a18e5d075e1f6401b925d1dba291e101878d1f02115c72b43999efe090c11f8f77148e3aac1cc8f79180e1c961bf8e5c87330e643c284a102c21c9479c4a479ee60314520ce5d24ee49247b04a379efe0fdc1d78eab018e289c7ba4a1f9efe3e0c1ea8a1f1d5603140638f75145e39747a18f7f07aa1c240008cc1027a1e3479c87b51f0100063868709235220e4000806c945f289c7bf4a2d8d06289e6a98f84943f3e0c03c8f7f07aa455438483f7143b0eac1d789fe941b274c76e49ff87423df2407c16d101e36ba4e9c16102ca041e0838f389383) (q (ReplayFast.packedGroup 6 0x3e0c0068803093e3c2c0a692b326ce06d446d8f8d1ad50a7e7a1829f02723c2a14fc37d1ef60e0c72e86f5087211142668f8284e339740208cda84af4d4c7c14253814a04020dac0410002397401e928d2642194c32c83010cde066c1f9915502e3095c1388f74829b15543ba40a5836a029430f814d04a60d447c28f811efe01040b891cb1e86138447988f50a9223ea0b8c0a5029a05c412942559192233c2a488ca84a73e047bf80411ef20e141d08f7d075a231c103c4e11e8505363fd81b4814b3dfc20a8001085610947bc848f014a0eac0a681fd8e5239720dcc54914f505360208d751aee00f494686550cba19b434187c106720cfc7bd8319063a3df47c2808726b20fe42868f871ec221142998aa4814b05342158f791efe0104000848f118a23841d983f51d5623a402980a51bde22f4169889a829b10ac7bc8f7f082a01040fe8f7b063605340ff8e5d007a06e494641ff80021ca20a6c42b1ef200041d98eab00a615dc7a1816102ea3ce40a6902b1cb9053621c8041007a4a3499086530cb207cc337819b09be3e0c4018f0b059605320fec49b08563de47c281fd075a27fa0fec04101c6233a0dccddf0ca906d602084cd11be3e0a0cfcbe1042e0cb20ced2ad1ef1062624c8100808301047a1417180020c8209cc0d71c3d041e1088dc481ff108c8128a3a81ab108c51d4093a72e023a020c001008239740498f0b02561ca476e40cd800240aa05cc3b30cfd024e7c280930082397406680b91efd03360208e5d00023e0409c86cf1db902e696d843903061ed41c1874b1ef63de47c1895b1842137c8ac870d1aa61be41fb8f750b3a0eb47c386bf1ef9024e0208e5d0002024c76e813901723e02065c001017320441c18f791e723b740b192571f060e047bf895b09be04cc0ad8eaa8127010472e80010d9d01060348137027a1e3476e8f8101ae032c7c180410126115c103812325b61eec0608f390ec24d647bc8f7d09422a5c7bf4093808201a409e8f81019604dc76e878d01ae3dec0668f390172024c080841508563de418d80fd00a63aac0b2867f018b0ecc7bf4093831205840608f391f06035c70f8f79007a03fc09282a90bd6181404990ef23fa127c7558cf3204e17bc1d18f7c81273ce44ad8f83085205f420a816103123ddc7bd810708820314049831b007a06247bb807b02e20d9406a865500dd03560d68f6103420c6c7bb807b0cda18ec19e80d50a161434317874e82e31bbc8ac866d22ca1f0412183ab19763dd2083cf7b007a2a9c3d840ff9eee3ce44ad8d751aee10e4227845922fe041a05cc0cd00d204f47c080cb026e3b743c680d7024602e4755848f23f902e679c895b1ef6059406b8123087202e2066c069027a3e04065895b026e3b743c681831afe3aac066816113c103367bd92db0872035c05cce1f1ef21ec437791810f0a3dfa020c069027a3e040658f83026e3b743c680d70bc217540208eab006e03fc14f827b1eee387c7bc80b91ef6256c06690b31e7103360b281431eee3e0c066820f018b3dcc63780c48173035c6ba8d7708ae048c96d80b91e7205942f78f7d06522a947b0820f0df63dca07fc0411d5601a409e8f81019604dc76e878d01ae48d4380934f040e3ce421c8f7b12b60594066c1b51e723ddc01b80791f0617bc3d88f7d22b249ac8b28f7304a24adc7c340418bbe1754034813d1f02032c09b8edd0f1a035c6ba8d7700a601040c481831e7203349a7820702e2123c07f417192b63dec21c807b1eee014c0408161020e06e4019831906c645648b282431eea0546111820c820f3dec7b988b724d6004481a40cd83063ce403d81891eee014c0408f8301ae09ec740811f01fa0c640b080931ee631bc16480c516f612847be83291ef6256c32340c589860b2403d81510d2a1312049cf77041a08441118f75061e0c1c0fe8a0709762812020c0530102177c2ea80cb0f1a35d46bb89a10f460a7c13d82af0872115c7bb83191ef6256c1b1915924d6083c7b94001816202d400085d51e86010475580c51cba024c0b080cd026e268476e805312d103360208eab018a39740638f75019a3e0c7a18f7f09be0f5400080b500e2194c32c865d0cde1a0c636819f0df23ce412b8cc08127010475580c71eea03347c18f431efe137c1ea8093145a1a82049c0411d56041c0638f75018a03347c18f431efe137c00080b5033a066c1838f77053e2682020c0cd1f063d0c7bf84df07aa01e412983f70e161c2438791810cde05c40ce808f008200dc41c8f611cba0e5c7ba8255012505c60b88edd1e8602d44e941719efe03347c18f4309be0f5401f816d02663de40b8924d011d05c67bf80b707560ebc6cb8f7c826b48ac4b54133876649343c241079efe03347c18f4309be03143c6819b0d3a46a416b40cd819a3e4a072c3811ef503360008f7f087203347bc81070266397494686530cb243c486d866f18423dec22884631f023c2c9598f3901ca3d0c2708a6705c504ce08380cd1ef210e47bf80c5026a3aac7a18f7b08a2118c7c08f0b09c2203c76e804d0266198c33291310d6619bc959848903363ce420a816119dd04ce7bf878502c2059482f8f38820f041c7a181351ef611442318f8102663c2a09ac0cd1ef2031475580431efe0ecc21c8c210dde46040b84107819a3de40008f7f1cba) (ReplayFast.packedGroup 6 0x34479c818301263dfc01f80011f0a0e0c7a18f8109c2023c2ce85a31f0e3dd435f8f7d020e09ba047cf7f00220dfc7bd83831f0202ac7a140898112023c1c580031dba00fc02080b9011e056472e408f80220dfc7bf801101123e0405c80031dba00fc0208f7b011e0eac06b80f70cfa1a149a98f830876136c24440d79efe024c04480b900220c8c04783ab01ae3e1407f859d0b2d03fe7bf8f7b07a6000c76e803f00820ff4386877f0e15035e20a8f8109b20fd407f408f9efe3dec0448f8100063b7401f808f0cd21a0c2ae8f42817302247bf80031dba00fc0208f7d075e023c331867b01ee004402080031dba00fc7bf8f811efa0ebc4118e5d011e19a434183d107ee11d46f680ae811302e472e80031dba00fc0448041078e035c37340b9870600467bf8f790f0a198c33d9159008220c472e80031dba00fc0828f810022106405c80f501ca1e1433186e922b2197c1d9807902260c6c61083dd067618dc2fd81c10a8e09dc3a240b980063b7406780d11e163ce43da92db07363dea008c7850cc619ec01f80b9002203da082c7850cc619ec20d8763002202e2049cf7f00063b7401f8041020a3e040498f7908361e1405c86630022059a049c59b1efe000c76e803f029a3df41d783d1012505360a6872500063b7401f804102b33164411414d820a166c7bf80031dba00fc7bd83d301260eac1d78f7d06461a447bf8f7b07a63e042cd804100023e0c26d93a306423972055c04109c2321c055870e82270f4c0a64105820a03942cd8f7f00063b7401f83d302263de40a6c3b30125044e1c181058b363dfc0018edd007e010472e88311ef24974411865d07560ebc3418f7d04ae1be47a140d99f063d0c0018edd02da137c08940d78caa19e441d40cd97d2476c3b140c58872111496d8f0a801b00341bf800d1efe39740018edd00721364020800106fa01b47c286590cba1e943378683018a03341e780c2819b1e9400083fd0b3a1d0c7c340c589b213bc054c0031dba01040c38f431e72058c0cd400d801a3de426c80031dba01047a183811cba4a3432c866f02de066a052d28d2286260a006cf791f02000c76e841b00823e1481280e311b9000e001800d019a03147bc80a51e16035c7bf814d1c9a40a472e8171020902967bf81ff1cba02a406c8f3902ca3dec0628f79008235d46bb80a5251a0f5c3298f8721b6211421c92b2815300340ac8f390152397402680fc81533d0c0628f79019a3e04006800309b201040ba86590cde43240548eaa820b0414755415982b20334277800282b30314066800d00060564617810082eb00f4101416580020334062835f0e520e1a062c0c5019a07fc1c540c58e4a3dfc0b28eab018a28740b8c04124ba197434186590cde003400184d907ee0f547c187dd1e7243247a1416580820dfc72e902302c90316006800309b200040628eab0aee001c7bf4165801a3dfc000857700061364099400780820dfc0038e5c818b036479c800309b20dfc72e8f851efe03140b28f42819b000c0068188814b003400184d900820534946914307ed003600184d9008205840068eab00a63d0c0528f7903361a748d4928d019a3972052cf4302c2000c26c804103361a748d482d71efe05c47bd83d31e86000c26c804102c200041c180a51f0105c6392800d1d563d0c00184d9008205840cd869d235200046ba8d77241a3d841e0929e82670eac1dd83ff07ed044e020925d0cb202ae337819a801b02ac0068f7902c2000c72e84d91efe3e14062c0370082208c92e83ab075e19747be86831b2e325c1e78f870b3a0ff2055cf431efe000c0068f7900020e0c7c0816109b201041bf8f7b07a6029603886cf1e1501c60cd843f00e21a62006c161000613640068f81014a0e047bf8f7b07a604ca052c161008239744188f7e801b00347858161018a010c020800110461b3c72e400d8086058405286f30cca00340478f7b07560ec44ff40a582c2000c26c80410cde066c7a1400da66e3dfa001cf7f000600341038f808007094c7bc800d1f023dfc02080011e86000c1bf86cf1ef63e14785843f07a601c434c87091c1a321c6a983010b3642147ba4071a1e2436c1b180110225000e7bf8f4304a63de402d8e5d000601c40b88eaa80e301040008577000f0eac1dd8f7d07a2408c1fb40039cba3dfc7a180031f06094c7bc800d1f0201040b080711d5605d479c877d000e0bb47854071808200dc92e86552302023c64283ab0aa1001e0018f83001a41041c54003814a000c78580d704a60672001c00702c200347c08041087a09c472e807121b6044c7a18003015509c60068f81087a04247bf84db0972094c7bc804104e1001e0038f4284e30dfc23488e080e301043298070800f3dfc0068f8109b612e41298f7900b6029402080071e1610f44708cef08d23ce41bf8271193905c6052804119de291c43140079efe0f540068f8109b6094c7bc804100021b3c72e829f0df20fdc2cd83ab167a3aac03c803724ba001c329830102e220e214fc0412045094e12981ff1cb9094e006833300d20e320fec3eb030e133a0dace5d00824332006cf7f000207f40068252829b00041d583b30aee3aaa006c041053e3de4946865d0d061964337865303e6436c0348f43014a03ac0008d7702c220c4755817502ee3ce403d819b09be))) (q (ReplayFast.packedGroup 6 0x3446c902a808f13741fd8f5a801b001c006800f81922fe2006c007001e013c5be845504da2fe2003c00f009e40ac0588b7d00e2145c31592110c46115410487b3040a0dac05b8593072e056c83185e7008e0e14278836f074200cc0d88303000e038c42c800c800f1f4c04480071ffd011e043800f009e40ac0588b7d00e2145c315921108aa08243d9820506d602dc2c9839702b6418c1c0849318fe060403687d30112011c7ff40898fa62884529892113260fd40c9890280db10e4071806d0112038c28b862b03021b0477885291dbd02267f38ff11d923edc7d182151675021e007804f205602c45be8455040a0dac4f64071801e013c81580b116fa11541a892ad205602d40ad908d02f210c2013c027005a3022020c041000101b67c78fff0a523fb2023cf910a4e3fba020cfcd12ed00fe2ba856f14b900467498a20801f056c1cb802d041e4e1c5a0400d89de154a003c0e310f5000e28f851906aa0c840588b7c80033d0c0078f7f09be00347be83db00063b74020803f1ef600047bc8047063a0eb405283f71cba1c341c086e926623e02000c03f1ef6024c755800f1efe137c0018edd00020df41bf8f811cba00440038070807f024c755800f1efe137c0068f7d0082000418f803f1ef2021c7c0843b1c7e1bcc8ac866f0e1a01b43be403f801a3df418f800f1efe137c1ed8041075a02941fb8e5d0e1a00fc8ac8e3e810f024c755800f1efe137c0208001070606d434e870d00da066a038c161167900fe00780030876031422280871f01004601c820323560b8a007c00d1efa003c1e88f7e801f003c7c3803f1eee00447c08f83001a3df403f80031dba00040388e5d0072080c044865918de19bc68380ab015101c60018edd1f06003c7c38001007e3ddc0478c6f1a0e061c79c816301a2062c78580111f0201047bf84e10ce601c40578f78811f3e0c0078f8707de00447c080031dba00040498eab0102023c0b18f39030e030a055c4e11efd023e0068f7d00fe455434c80410efa3dfa007c00f01263aaa044d11f0405003e0078f79007e3ddc12880111f023dfc0068f7d00fe010400084e1257e1d94341806d82c204cc59e400f80223e0401f8f77001a3df403f825100da397418e80031dba106c023804122ca43945a1867b0dd245e434c833907560ec4755804b141e4bf40b082110f961d8c7ba800f196e079c7b9406da23e05d201fc0111f023dfc0008f8301263aac04087fd1f0e00fc7bd800d1efa0c7c7c2859d18b645643868c86807f0004040818d07d6030a008cf8301123dec0068f7d00063b74036808f002210e422991ed007e3c2a047c0031dba01b47bc8047001a3df40448f7b063e0f6402084d9093a3dfc1d683f70e1a45643748f8507ba0cec2908507037222c412a406d801a3df40448f7b063e0f640018edd008200041c18e5d1f0a00e403687a5036a194c34990f106ca148c3fe8f7724d63dcc683818703163ce4785816304c60b2c9b2401181123de40068f7d1efe0eb47bd8f8500223ce40c3808f0eda1c348ac83dd23f2148a047c7a5000216745bf8f8680231e940068f7d1efe0eb40018edd008e0c7c1ec807f00820004068816300223aac055928907f2023c7ba8f871ec21ff48ab8f770dca22dc31b8f7303420542055c16301a2011c386870f0cf619bc07a82d30331023e0068f7d075a00043b692890b363dd4116826e811300347be807f00063b74020837d08a23de4023831d1efe0f441d683811cba3e14052928d1be61364329865d0a1a07cc3418f6103fa4a2479c8f75247a0344131912118d607ec7b9400d80063b747a1800d01123aaa006c08f1e86000c76e804100023dfc71b80c107ce3e0c00684df033605840b180a302ae3ce201fd03f1b5d003601f8f79001a010434e91a9251a39740728699008200fc7bc869d23524a3472e91591f063d0c0068003184203141ef808781963c2a01fc0031dba00840558eaa801b00fc066800d06fe3de2006c00d02c2021c79c80031dba03447c08f7f0ce63d0a006c0cd01723aac01f804b019e3e0c0438f391f02000c76e80410002028c1dd8f891efe3de426d841b01b2122424584390c1e003406b886081b3000c76e80d100821c9c33c876301af058c7a140cd81723aac01f804b019e3e0c7c080031dba00047bd843b019a028c1d583bb1efe3de4610937b21d903360678f831f023dec0018edd010e3ce406880b91d5601040b080cd00423de201fc0cf1f060e3c01f40cfa3ce02e4755808f877e0ef40e44087810e3e0c04781610fba00bc4d6408f9efe3e0405c8eab010e3e0c1f38d991ef2000c76e804121663c2c06787630cee43c499b8bd11ef5021e7bf8f8100063b7402084db01ae3d0c0cd869d226204bc785818309b601040cd86a10d061a64043838f00021be404780c281af02e47558161071e00fc50783bd221215a40e440b980063b74055c1730021024e0018edd011305b4008403f9f023df40018edd1cba00e40208f7f09b60f5403693a30ca61974878868307ee0eac0478089007d023e8788f7d07ca0fa47bd8f87087615d41b440899f023dfc26d8e5d07aa01040018edd007201b432e8683136100fe7bc8be907423dea008c0891cba00440018edd1efe00fc020882307560ebc7be83230d220362044c01100063b7404480cf1e16) (q (ReplayFast.packedGroup 6 0x6768a4819b938e0b344f941998a5a16f42104189824a022c00c88a8830f173c36a4185a1de0e3417792ad0fc614620bac0b704d6403a0b9d0a918fd05c623e87c482df374c4e8416b8542214c14841679c9e3c341bf85271e410596204879082b34aec83f4157832602e20a9c9d101c61ea20a8c87501de03c4483414f83ca053643882cd10e505263529232804f0064013413381de22ca070c351039501560708054825f021c58f40d98d5218948698735045a486c0c2921903aa036497341138bee1ffa022c48d0089041e15882df0d85041600591e881ff1e644e540f78812230a07acc791a49035e2b78642814f401c82b407180e2126c20b4071814e01c48f840a781c6029c98f85d70abe22e41d240a781ae029c43840e58abe255206bc3a501ca0d343e780d681cb225c23986170ee21d1c43884270f5247ea038c49900e223dc239848f11c238643b7900b251e23b2048c66b10e101c623985ed00e2038c308876f2016024407289130bea2334870890081cb0d442478473118a239c259856521c22aa4472409188e6038c24780e50122239c2f686110ede402c26087710f6e1d1c3d485591a92306c10e81a505823352048c4730bda038c308876f201640342be891301ca1dc439782170506024447840e588e617b407186110ede402c24788e3122623f2038c47307ea123c0718ca700e212fc47340dd884e1ea206bc74910e1029e16688b4812311ec72a92250976101c1f98bd510cd023e2b789d081174d2c18a406da4760aea02ac28f024900262cd806d01ae2fe40048d4d09b2214c277849d00aa029c048808b131a3afa045c59b00da035c5fc80091a9a136442984ef093a01540538091011e166c03680d717f200246a684d910a613bc24e8055014e0244249808a8123018c071923d072e3f647338f9b1e923b047f086f900fa0f54386870922aa46a44a2824924ba00047e08a2b0546425a02ac59b042209a4080809100c6038c02a83970e4646243af4091820208442cd886d1dd23b941ea87a5039a006401780a320560e9c0478e451dc600dc1d780908013035c277849d001214d415f400981ae13bc24e8d4d17f2214c03680a70b36040415f830d01ba002403c80e510f5022e1f08a9f0116280a072c06301c648f476d8efd1df23b842078eec81bb1da444540d781ca035c2af80f501ba06345b092a081bb45bc0728f9301ee037403684b9029e061c20e84f924de444c0a440f781c6037425c90b081eb3e4c73d40e58992035c49384cb0abe39ec2db80c90791035e71c855f0b5e000c1e480d681bf224416c88a681bb15ac8b7406d869e4384596806d0d8d036647c88ee81af02ec2cc40d18bce1e4a067d36d1a950336437887c819712dc2b48950818b0ddc3038289091e4cf205ed34f23ee3b4a05cc47d097e310a057c4b5242102a669490be814b46341ab8e9f10ad023e43688ea811316a474c408781be023c57d8087011215ac21980a906662f4c8e88b028113038c8f4876f20161dc43978ad51616023c57d90b119ca49648c984b915822c4458180a5071e2f440448b451f3a12c40a191fe8153021c2b38d3d0865029604385670bce1af416f8025253e02264a485ed011e2bec5858ea71149021e04480a51606023c57d84771c321dc438b8087162221ac61e4089811e2bec0528b0308ee2c4c70c87710e2e449457685f10111021e0528b03011e2bec23b8b131c321dc438b912515da12bc4528d231292353425c8087161502964cd80a516222c4c0478afb114a1e745968aec814b0294071808f15f6120458986170ee21edc3a3850f15da274427b87a91abe06fc199896d08be2a52052c08f15f6120426c8b130222002c287861715da1dc43bc87170e5e1edc35580a501520ccc4e884f7134e117c42d40a9811e2bec2408b130222002c4bf40a5811e2bec2408b130222002c366408f98ce023c58984b5014a484458140a5814a2c444d38eaf265e10ca047c08f014a2c4405480af1606044400580db037e1dac4e840af8152044400580a51622229424386170ee21d1c85c8333113d02a60528b1115c202a458188a5032e121c43486170ef21aac27284b9217207741998851162d02a657080a5162222940cb874d161502960528ad101522c4c24683330bda02ae4e880e3126d02a62568ad1014b023c2f680a51626085c005892501b605ac4e840a5a0e21dc43db808f13a202f489d8b17265e037a047c08f18cd024e2f880e313220e3c828408f81c647a43b887b70e8e17b44e8808f16261ea443f81c2811f43dc4d340898f6e1d1c07189d110fe037a043c7170e5e33dc25282ea80e315bc715406d97f20e5c2af8df5241e0cac4cc403f880a12a2007c03f25dd00360a98b74800f296452b89f9136627d452a40038f4a0034007835507060dfc00390630bce0c8406482bb057e009c001862b09e20c544408212801f001c3638dbf20c6018c39b400d800e003c006851b239213fc0f6400d801e056c00680070d8e018c831835507060c84064937520ba01b4315831709e2284c7d38f671f2a086c758406d8a32381c6fc80dd03dd003e0ad800d000e1b1c031906306d6003c81583210a3e36fc3159211009a0c0c436898d0011003e3f780b70b260104510837f07423a4a006c00723860d54007902a800f013c6c28007009e) (ReplayFast.packedGroup 6 0x18ac31281268177123c3fd804500b6182c20485e924aa03b43b38aab24ce18ac312835301d208ec4ac81288083123c3fd804500b6182c20485e9002e02ec416804124aa03b4933862b02510106204860b0176005c022805b105a2a7436d80f7036e123c02082b108da22ac17a837301a34a4426940418bd202ec30587fb00b623442048017008a20b454e86db01ee336431881b7096a027408f90b3254a01041b980c280831fec06d80408177123c3fd805b0c16102431185d70c4a08ec0a2842f1de64624051802501f235cc17a869724121b3c09f4017891e1fec02d860b081217a4105837703ba047400b85d7028a479c5b1802501a242543674017891e1024105811d0ff6016c30585e918c62b340a8801701ee25c4779862b024d005e24784090416047c08e81dd002e02ec07e927f09a5054692a87670c560d4c11d8032808316443f780411e6a180415f413f81a20c8c8dc4127824e13ea068c20111020092022c05b027e20b420480d10c1617a45e0835121720544410804505e105461a890b917821fec02d813f105a13fc2b384fa827f189490840a3814603f2094c505129e049e00d8358813b124430586d480b7027402d827d04f6123c3b390b9027e03f204ec05b04fa09ec09384b30ad20f2c04e8e33006603f419489d8824f016c13e827b0812027471980fd024e3a72092c8a32609016e02d827b04fa23fc1a8827b04fa016c38e80fd0252495202dc27b013a016c02e805703d604fc31584910302049204ec4090ad202742218059260904fe2048ef30c5612d40f58bbf0cc213ea094c62b03aa08ea093c27d04ba4aac846412589462282076c3430ecd03a605180e90c16104408e8c8f155d028e00c802d0146364408040a3990204041a684a32292228204ac0f10299023691c8316811332bc658862c80ab09e45344043a3ee01542f140378202008e0ad8302800b06740a68005006e008c23e804310be258a021c08913920224002890720e626f401b819d0cce273c0fc89cd09ea101c02184c31ade26fa044d073033a00dc333804303f2001404482db04e6246448d890f122a247427a83930b59022600290731265008e01180a3006e022400283090b06067421c9073269e053433381ef011a26f44e7810d1e1a04940b783a71e4902264a685d91acd008e04a8037000a067421c9073011247dc3c080228113067401b814d012a06d4086907308723b3c0768f011252064c0b6815b0112272a092c5270a4a3c849a38f2e814700142184095800a022e2738906806f00140a6819d20e600dc0458909120e245c8db8910811700dc0ce814d12fa00140a8810105b605344e581931db100de0a6800502a204040ce843920e600dc5e6808d137a241c08688091d9e12e4092808b024d023600285568047067421c9073024a0624011408b804613ac00c80b5095e028a01bc14d000a067423c8bcc800b05340ce8005006e4a444be4037833a0534002847d01fe12d42784005800a07e40028657029a06748398037137a273c08681f10daa17440458f2d011a3c3476785270a4a43bc7908f2f07da1b8a046cf2d1e0203ac965813702b6059c37581808117067421c9073024a049c01780b501820d2201bc29d20e6067400286570086053413a8036808717ec2ff89e6806f03c485f871f0d5a0a0435282cd0806141c2e181a7006e04344eb403785b203c485f871f0d5a0a043468129027d00160c380050896270a002c1b9030e067421c9073000a00dc6768043011625cc07d81e88117010c002808b030e06e40a69073033a10e401b86570daa17440ba808d00b24d6c0298184811b24a40ad83211d323c741d88a491e45010e002808b20e6067421c8187006e195c0a68043011a4ab44948175064102360dc9073033a10e40c3803719da195c0f8871d12e6074436a85d50ba2091c4d781bc808700140459073033a10e40c38037008642d46d340438cae053408180431251022e0c386570e3a00b400c802f1d06057c1c6804382ea40aa01bc125111e070a002c187029a067421c9073064a00148fb8c55269e0494093853126c22604045926702f200bc06084b102be30741d185951d2a00dc73789ab10b900de09b8ed51df63bbc77a89e51ded00160dc8161204a41cc180808d061a3c440e380051e0a07240ad8e4f02ee08ac0fb8f0e800b0c04839902503720c3478880050422058484b87511e1a393c0bb8241046606c2002c2111e22058404a8e9903923c1484b8f0d04821bfc12d8005008600dc3628f1d236607840b38f2c83933a6478881bf0e2620a411a41c78372071c192408d864a06e404681c783a23c149488f2707ea2272046c315037233b40b0814d042209940e481cb1e0a071c4e681cd02ee08c41128e991e1e02340d28ed6839b053419087291bf63b3c0788a28838f0c5413281b5037205340ce81c702b60c843948e991bf63c7450b833707622894053800c838f06e40a68ced062a072c78282650392084478d816102ee08c41128e991e1e023412481a50cc6197c3538641038d05de0a68929037233b40c388b90eea43bc17781771e3a3a641d886891e45072e13290a90ea208bc49488b918fd072601a902b1c9e00ec01b8f05045a3a620e1c0190fa106e60ce814d021a06d683992ed137906c69c58e98830f17940c3938f0a01)))) (q (q (ReplayFast.packedGroup 6 0xb42e481891b6647020c4c1890182179415d814d0327312c69086290c4e04dc098808905c233820c4d2a104ca1f542f282bb029a312c1898d21106e04c4670409d8c52179c2f285e90c4e040404e41878b9247020c2c5e7002a07442f281851bc2352c071936c830b179415d413d9ea225e203ec5e70bca17a467880bf193100b601685e70bca297c03e802d024d04b62f385e50ead049e2f285910fa638ea08fc843189501f601680e3001f16440078e3a805b1e9403e802d023e3bfc2a581271d85047e2f4807d01921b3c00a86290bce17940e8811f0706056c929826d11064db40c08d69017e328a08fc02d00fa03243e4406da6da328a016c07d0c52179c2f285e90c4e00b48f7815b01120c0c05f8de0805b005408f90cb005a17142e685e500d9047e2f2811f057633aa04ec7c7011101f603e809c824f0fb46f1409d8bca005431485e703a232549c982bf019a29b46908131027a065c6708dd9113a114c276407d8bca179c00a81d1005a166c2e285cd025a02743f7807d26da30fc6a08d4b061a345c1588d4f027a09346b0845308ae35946ab81270a4e389204ec015025a179c0e8800b1ad2005409685e9013a1e3c4e2409d80160a0c0168d89002a179c0668485060206145b2824d20ca1ac404e92712652268a0c2c56b1bc504b62f285e703a20aec6a5936d022221e2016c015030a33442f385e903e207b400d802d020604b461f8c4b019a0a5c61a8e53187504b600a812d0016061a096c0150bce17949b6807d1a96328c09b812d052e334a0c3c5e71bc235a414b8a090199061640381ec82f3120c4a1417781de24c20bace591e7e04c4783416f81fe282c0058cad0a1e1b420b6cb67059a2b920b3d0a901b5053e0a7850082cb14744c54151800a1f920a7c535254103f612187cb0cde03f20a2c105059a1dbc16d895f0892258209fc913237a2b9a094c56525c101e603c91e4824f01e48a8410b80f2042a08ec0791979046e03c92be81fb01e42c740f780f2097a076c079215903a630485950a75037e2b388f906210346068892c81af440456540d1859a0b6454540c5a3fe040205fc86d00161f1a053c5350c3a346c0028de90c06174423980a7062e0c4c16f80c50c420e5c9b98325029a1f6c2a380be818b001424e8de90c3a180c1dc831305be029c00284731a3614d406280bf029903160f880010a4a05342c887be817f279c51c8a4d021a192425f85c10c69029e6f4861d0c060ee478b821106020c5c7a48265014e056c8158ec1006a0134775812b0d35029e6f4861d0c060ee4515814c80ff0fd406b407d81be241429a88c080f7027c50b4079814e01e403d85ed014d01ee30980e3014d01e603c807b0ee21edc06880c480f71dc4397807b00fe01f416680a70c1e04bc0048771059a272c397807b00fe2e943f8407d903a00244fb8ba5101901e6950807d0ee203b40538111109e029c08880e904221dc4076877313a2179c05f8079253e1e7a03cc7710d6e01fc03c8849076e1e7c87b882481d31dc407480ed8f6e42ba074c63d0fc103465a480e880fb01f43b8872f01da034442440ed8e5e1f3203ec0a700fe01f42ad810481a301ec03f883d168a12ac253882b106612e427440a7814e0342074d1dd1031034639687eb05961f9a062c813059a1fca05fc54521a6083c2a290b300fe01f466e8d9d0de2331c6d140a7814e02fc05dc49d0009029e05d80a7017f1fdc166881e814f02fc06880e9018a0344002807f0936125c4138de9014e2002074c00509361fb2068c229000a11cc03d807f00fa2d1481c873306661a7c06889d116921fcc3ae8d3d0fe9034603f807b168a1cc438c8795018b0b343cb40bf8fe20b3440640bb909a20d400284731bd220144e580bb105e1244006879b01e22e6205dc00508e601ec261922d0f35028e0cb8bf4813b0b6402dc2cf137d011665f8cab0b423332020cfe31d823ea47e489eb1fb2091405f4011802e00440ee87890512031408d85bf09a500460088045002e4a8402d8111114100460208973008a005c950805b022200441a887d30b220aec432405ba54214d40088351091e102402d926710ed016e2c892a1008a00441a880410ff6005c2f4842d00b60aec52f8fe30fa6202c06d405ba542011400b8e90808b123c00b80051a3d0046950848f2292004400b82bb11260e32008c017013a347c00b87fb0ece42e402d809d091e0c2400883a10d220e8c344804508d100463eb84a30021027602d8767091e0994394838c80b7465431590b90ff61d9c00b848f047a283c2bb80b505c2452415d814e80230adc0084045816e1b3a020c48f002e1fec31291952312009417c9149231e173c20485db0bae0514847898f02ca16641bf8b5d11ad005e204860b00b6011400b87fb091e01041a1809d0bae05141d380250c16028c557846d07d6063406886de81470174305811d027e0a4c4ab409d802e17a402d80450082182c2048e8c808346543b390b90c4a016441686db091e1024798820a802f011402d860b081217a400b80410052020454e87030bc5010600b80a321720d0c20488bb017603e4020809d0c1617a401980e919be420415f8623088e0802074c041013a016c30592870082027402d811f0c160bec95440a38176123c20480e9085e3bcc05140e981761fec30584090bd2) (q (ReplayFast.packedGroup 6 0x17a4436824f0002056c50b402d801e000400a85e70bca189c6b0936d02b608f200cc0010c5217a401b8627002a006411e800f0bce1794036400f8ad6003c25c90b1005a17940da400f801e17a40008629004500660ad8000801f006401a8001002a18a42f285e90c4e003c2398381093e16dc7618109007232ac64f8cc5197e32e44ca84df0e0a168c00589cb0c9e2d3a01cc5e70bca17a405f8c45001a34244e5400f805a006401a85e90ad600540078039007636ec6998e2d1c3a0f54541800d13960bdc07980fd16c900ee2f4841b1c42003201cc019198618a42f385e90c4e16d415c8994801f17a401c8e21001a00ec0078cb4807717a400085c50bca172c1bf8467049d00e600a85e70c4e36ec70e8a830b6e38bc2d182b9183d00d631484ec805b00546d58de106f2019c6ea40198bd20402000c001002a0de2007c4770585000600c8015001e14840168001188e363c6b88e130d02194c00a85e70bd249dc0378d47006a00e4854810319550006016800f0a42006400a85e70c4e01940e890a90422350c00d81a1007600046c0824126fa46cc34086c50ca6096c18080568003005431385e703a2350c0d0801b042242a419285210c5217a42d180010602016403780390206265202cc6530cb61a04364937d04b608fc6b640018bca189c00a85e703a2350c0d0801b2152148402b86530d024df415f800080af17a4037803902064e9201dc07d064900b60169249035a291402e8059006a179c0e8821100320c9401d807d00ae3604645824100de03d432d86c91d41015e2d18dfd148619548c0896b192500ee00a8db7188e31dc6d88135148500b60078521003200542f385c90b8a17942f48627064a01946db8c471a8e35c401d81a30a8200b46e08211047a061c93b81b306e2194c2a6850d0d0228c451e8db103c2015c1be80ad06ba36ec1d584751b410196192806500fb315c2d18c5e80cb006419280651b02168c6c44065801e0c94032803b0a4211349bf40659aba168c6b4402d801e148400c85c90b8a14f42a08325005a01942d18c571b0235740a3937e80cb17942f3832505aa005431486271a8e4db4441854d21aa0f0c032837d1b7500b62e485c50032003c29e856b002a14846e08e251b1235a4096937f2366404485883d50239003e2f285e714be003a00cc0150bce179431381db00fa297c66f8dc11c4a00640168d69046e4db44dc89b513661684295402d802a179c31381ab005900662f3821103a2006203ec07d18be01f4044809d0bce0b540e8852122be15ac7128e09025a35a41e980db00760eac6448eaf1b410226044807d0a6e389471d85a10649027603e8c5f00fa382403e8521002a189c7128389013a08f46b4884b007601bc70b8c192589022603e80151b8101f603e85e5002a0aec91c82be80fb00546d5852100fa0c942cf85a31c5214dc70183890112027602e897a811300542f385e50c4e357401d8b271c1e212c645823d043e08849b6407d98ae019e2d1832480cb179c2f285e914be296c5148377273900b66a181d08033369410c8d68802b1f5400a801901c6378200cc065002a179415d800b1a76064c2f282bf061a37c415d8283005a18a42f38627052e048c72b8d89003242a44ca824d17ae35a441f8c5e80cb17a400a85e5005a18a4313813d00ca0aec0058d3b00ce04044ca81930306062c6888e3502c613b40b240678bca0aec0058d3b0c5217a403391ff0306064a033c5e50576002c69d813d0bce059c854815502323a746b48cf101120332032cde10626002c0c6809d1a9a067200ac0650bca053431485e70bd2019c00a81d1019e4db403e8c3f032200dc181886d194501f668b85e5057618a42f48137023e328c0c181190189019e03280670bce179462482cd0361019e2f2814d0c5217a43138d3b1bc2022415d8cf1030604648ff810110da2652032c5e500ca179c033936d002a030c03e8a5f024d01f6032802d0c5217942f4837522be1d644dd40678bca053401686290bd2019c23984f10549019e03380150bca0534032802d0c52179c2e385e90c4e030c06385a721521d4463f8c15024601f44368188818f00b431485e70bca17a46b48d6114be127c1ba875922bd019e03285e5005a18a42f385e903a209bc64a8e7d0276378c3ac849f1ac101962f2802d0c52179c2f480b5016e0324063813b00ce09ac1328065026205349b68d17187e047c09b8e57194504c62f286290bce189c06d83cd037203340bd86290c4e317c69d8e2f026e04c44ca813919e106e62f28d691a9606d600582ba80cf032405a802d029a179415f8d21272604dc0338e57274906c62f28a00833b0c4c0c6819d1bb9069e2f28a20833b179c2f2899e830b1bdc08d40658bce1dec74281d0805b01940c3802c823f179c2f48137026232640b98cd680cf047c6704065830a019414b80671a76064e678814d011318a431381310256317c905899480cf061403282970bce1794005814d00ce00540e8936d1a2e335c098812b187e482c65140678bca06142f3800b25463122032c02d030a4a8431485e70b9217942f486271bc2002c067801504ca31245188377238e05340788089020243bc6eb806500ce00dc38840cf8bce17940e880ce831330c40988c9e830b179c0c481d1030a19442f282bb1a9603343c581928313) (ReplayFast.packedGroup 6 0x188c003801b01020744218809b0ae626bc1a3401b800218241a6808109663b4c5668057003610c2003c34d09660f0c009800300a2012c42f87fb14be0e341c4807100ea03048ce8019000e109450440078002297c311828314560a6416a81d10be62d64192800725ba2252009c003003a004c1b68340803b0074017802b0062000c42f84b30ff6158445681d300830004266892b0c59004e00985650695004e001834d0966004c53e83c28027074c3908013060a01c4239840b06320074015803100060144025885f069a1fec1d58623077e010452f83890656014c266804f1ede3f847a488851fb1013e20a829b14222d6402483390dca1abc5ac84cd001e013c44e820d097a3b1c7fa89a91851014e000862305aa4da404b8eb304de0c52020c001003a00bc015833112e1004e001834d14fa0f12001c0510096217c1a684b302b604a41e28053262a00c40e9820d0ff60d340ad83c5262a0074815839f09662f5c1978bd10252288c0748a5f0026010400182c680a7056c05b902b0ff210c2028c4fd05a9013e26681d117c24db40ba404b8096013c026815b2056288c4ce404f8002012c1a687fb071a0e242128bd107da21546d486fd17b6020402988450b262e5c5668114809700041a684b30ff610d439085d30bb217849138da90dfa056c1c48eb7268d011e1668b00804f178474080531da5006e02f89d51535006672b8123081a10d2001d231000604143bc868b0016056c00c80db14461fec00d902b016a02dc42984d5133a00041a6815b09660f34311938110a6288c013878b00d2023418a828b052a26bc4f880ff029a177436b8ed3070203ac00981411526011c26f82852009011e7f68f8f1fca3ffc3838f70803700040ad801901b6288c3fd84b3069a009c3c5800b0506006c00e804d009610dc0f18435179e0e0426685d30bba178437e9227262a14ec060890b03da08341588013058a01dc550402782b615a430a40198ea24e04429804f020a1dbc80587770c96002c3078027139600641c1848f00ba14d4097804703aa06b404c805080bb07445a088d90f6604bc028c13f13a1009e3a880b510a6013c0ad8003059a27dc00c8383091e009c0e881cf09fe145c315921b0861009e1cb8205009e4e040ad8027008f159c8748238804f228c5568e81062a0a54162814480331d4405a8853016e002c00c84d5008d0066000860b0ff610240088883211e462a001c00300320b34429814d090e27da00cc01908e6053444c848525222f3200cc2cd0007000c0ad816b08121044438935b0f42285c2428bcc800700040b580030c16006423981050ede402c013836f06ee0dfc40a806500a2019c2f1828d051e01749a0406782b605ac30584730016177c2828067037606dc5eb8013046a2a6427784b908c6041a028c7fb2172128a013c001270205ac001860b003211cc013846d00a20a3c039800100ce0e1419983270a0a06ec5978bd702b604143b887470016004c11a889f14f1019e00d801d0a09017625c805c80cb00043a880b116bd01760b589d110e2121424389cb0fbe38049a1856b0d722bda028c0010c1622bc2f1401982d611cc00085d90bae176c02e85cf00a200645b1802506e60a4c80e8f3708d5006600c8bd1147e34e4209875080bb00041bf8d3906ce2d8a028c15b0c4a188c1e686250946006490d86a302f9012e31286230db2014402583cd09450166000862c80af00048b881d680770004258856900f64e3c04f8e9d05fa434c0ea9304806f099c2b1857f001f00dc831800e8073100c0a490be801f00dc007849d204a003c01b849d000a49f415a400f8076003c57f89cb10e22ae413c8aca801f00ec00782cd1651003e01b800f000a126c519815d0bf200dc002847300720034476810d015100e601c91b7029900e6469827916e5003e01d84cd007200dc0078bb1176a2b7c59b84bf117e11f40868db9195a12d424d85311e5500ee01c8037007637a445f403b807200dc01d8de9176100ee01c803700762ed456f805727122b6a02bc47d0506153c6da80f1059a1c5c619873d04a2138c022c2f300d601e201dcde9006d00e61699106806f00dc06b80370596259a01bc0d1006e00ec1668038807700d45c440399712038c01b92dd170900de29a8b0b059a2e1a01ac9d101c64b72016c01d17ad00668c48a48802b159c2b68004801f003c166893e801f258416d8aca80030064239800f0002005431485e70bca17a431385cb005a00dc2d980350872082c1618a5f132900d631485e90032179409d402d8c5200042f48037001e005431385b10032179c2f2802d14be38ec6e08e25132a168443580d524fe1eb2016c629000217a401b815b001e005431385b10032179c2e485c50bca471c29e92db0f5a2604102817f008a0a5c6a5823d0109006600780150c4e16c400c800f1c6200546dd8e2f0b3e0c9200cc00f002a179c2f28627003216c48af802d09b2297c00780151c7637047128e09048a14541e98683023500b600c8001070617942f4849f0872003c8af80150c4e16c42f385e514be003c00a8e3b1b8238947048dfd048a0f5c0c28c2080330e04000400f8002179c313800f009e074452281ad0471003e0078001002a18a42f385e50c4e00641c1815b047a0f349b68923034d006600c802d058610e4075800f0bca))) (q (ReplayFast.packedGroup 6 0x6e004801f00360c9200fc0e30012005c30b87770ef2192c35582cd003e27ba018c0170012136439c80af01c60a8430b87770ef2192c35582cd0f8627bc0728325003f150c64682d905a6091427180ec802f005c001801f002e1ef45c080e5064a038c8f487770c9600243d589c2803f002c4e640178016273400484d90f42005c4e1801f064a0fd4763800e803f002426c87a1003741c43b7900b254200dc2804017957a1ce4483400d81160b6c55e4009a542002c00689cd1396002401a8324801b4a8416685010aae00744fb400b842e002c08287710e8e00cc006801b0945003610b81050ee21d1c005800d0a0212d4020801702a61444075803b0466060200bc0310bc206fc2ec85d30066007c10b800b001e005c307803d031e0e4c15f8fd4808300c42ec88b9001900ee018800d081212d410b81050ee21cbc3a3800b001e10043d4851302a60ccc28882d301d6370c01e8941177a12ec9c14031842e4a8408287710e8e002c006803301b606fc289833300623fa40a980eb0a2100c600581050ee21d1c01980db003706fc3d48946802f006c08881050ee21d1c00b854d0066036c0df87a90075005e020800d0066140400b80110062020c02180e317462e9c8f4876f20162ea400784c32685010e0108972806300cc0188b70802f140c0058033094606fc08287710e8e1ea45b7800f0a0604143b8872f001a140400b8033059a2b9c3f4893880830c0400d400d801a085a00dc0330da10036019800d00361b4408287710e8e002c29685b90081006e00681050ee21c5c3a3800b0036066419b852d024216e413f80aa803700cc06d8033001604143b88747003606fc2dd403d8066036a00dc00d003604143b7900b0ee21edc019803d0bda010402182cb1756306c160855880870b2c5d44041820a1dc4005833703be02aa01ed1dd020a1dc43a3800b00660372006c00d006605b2006c03d003604143bb864b001614046568061003a003416e81050eee192c005801b00c2140401e8cad003a003416691bd16ed00f60058033020a1dc43a384a3037e1ea468281528037002c08287710e8e006c0df852f006600f4090800b020a1dc43a387a902a60b4c5d4403d8a5e002c08287710e8e006c0df87a915f1006e2808033094614bc2b1860f007a006c15f820102b61b645eb823c807b00cc297850702dd00ee8ee8b6e8067085c08287710f6e002c280803b00660b343a385ed10fe27f201dc5570067085c0828777001614042b489d1006607d410b89d10a02002c2b482ad010d00ce10b81050ee21d1c0a981bf0f6e274428084f70016357c199845f12c900c61668086804300c43118021047a056c0188623004208dc9208211060215c4100846f04820c5431c836101d90086018803b04ce00c400e809f02b6088c263815b006618fc1f885cf0bb20ea401091ad21660e541ce812b0402237c186853908e100861d4863f034a003c1c884d11c6e008486a83a7079e161c2c086450632137c024824b029627da01dc6250c464c14869817c806300c41cb8625062a056c162403184020c04018837b004a00ec312822d01b205f201dc2110ae2090c01d8e370b0e0f3c1f480f70b42191201dc6250006027c6968d2a80631894311801d04220c04162830d222e222404f82270ae211bc8c384c70c72186c31f80310b362d5c07b83db0b0900c60d485d90b2a24341e783ed1792011c66a401d803a43dc25888ef0a6a159c05d80311c0e018c53880de806300743d380e1096223bc60a815b045a00f200ec4b1003a056c0738a1709e20134395401d80620c546a684b1017600f400e8e9b062e1e9c46a803b008202ec18b83750a7e023415d403ba4fe35340188315007612c4446804307d60e240af8f32808700c446a83150f4e3acc01880bb1d21010675982ba807b0c5c18a85710c72186c6a64031807600c46a68033a3ce1e0a018d29109620164118817d001e050c11780bb007611cc24c80db162a28c45328dcb144100be24b8004805712f400740298ad212bc02c40278f5e150c64683e3048a03b2000c0010085007e00088d0803b0004708401b800240da00cc001271d004e000929e800f1ad44ae80f11269000e4b787fb001e004c42f8019000e000a00cc0131141000e0098003003a2282009cc2b014a12cc00980030302027c00c401380061fec266801b033e004c00f401b80021fec00d802900060d3425990e10aca215c40b860d20ee0aec3a881af0402178c212892e80271fec001819f099a0aec013856903a23db4009936c804f000c1a687fb017a0aec78a8fc7060203ec0b090772056399401e93651e8d007e17c802680370d3400f84b300360f2c2c480fb01f200cc00181250031006e2b485650035007e001809f003e159400c4027857a0ba47df401f80061fec26688b9003e2f8410b80a50659007e0ad863e803b085c43b401b8006006639b8013842e21e2003c0ff01263172001c0030ad218541a684b30d960652001c4b30ff6217c00180070ac236a45e88d1503a20102003c0010026000c025885f069a12cc3fd80071d3e43842b28129132e24bc01393150182006400d8cd105562d0498a919d084a045c00082b1154a161c00f81d904c215c200dc5651d3e0d34259835b179e215c050400780060d3453e801300060d3425983c30dfa) (q (ReplayFast.packedGroup 6 0xc000802d1396065c00182e5000a2b52000c00105ca2b22002c0b913a1000e00280070016002400189cb15f6120c00880151605002e00380090006272c00582a701de120c00880151279002e00380090006003400589cb001e0a9c0128011a39e04ac61b400f8042065c18586e10d56028c007400d8006005400389cb00220bfc006401182e2271a006c00707ea00745738ae5032e30e2005c027005200ca001c00300162982001c003001a002c55b400d800e00340058ab4801b27442fb800d0c6600c4569400d88f200340058ac1003e2aca006c787001a1cbc38b803f001d002600d80090022272c01581970026005c017873f003100be00380d28057006c004802f0056001c15380111396005c0008035811e153a019c473005500be00380090036008c57d80111396065c2c6800e8037006c016c00b004d006e1928007059a1e6416982a7000a0054000801b186615f42bd8044804b005400040098052009a002c0090506001200ec01d0049009e0028008804300cc4d1401d87ea008a00dc2d30002211c1534009801200bc0168017004e00d407f803700020a9c00e802110e209e400d4021803a36e40a6401d80420b3400e4037805e00d407f802d004e005c239814d032e139439e8717006e26f44ef90bf13b900de0168473029a065c272873b20161d6a01ac02f01fe00b400b84bf033500be017802c806709641924003892a000a018d26f000500be24e8002805b4094001402b8daa000a014c6050005009e24d8002800300044a0402580022b62011c00115c100860008ab0803b0004590401b80022b0a00cc0010165005e24b8002802b418c0014011a28a000a005d27d000500266138002800f000c000849b02b1001615a80018036000419282cd0a6a135a000c01100020a7400d40018036025400d82db0042053400080030036001c002800b002a003c004891d0f2a101448d87b90e2900560018567003600640078795080a002438a871f002e286a002c0030ace00142398015003a003c202906700121c5438f8a4d002f1ab40114015802a005a005c00707ea003c2b3801b0f2a101438d87150e3e1a3c35690fb004606fc28f868706660ed452e40078006005c159801b1212007400c800f0012278c4ed89e90f2a2ccc4f340018006053401080170566002c000801d003200944fd80030032006c0028473083e1c5c39e8007005e009c1fa91b71429009e00e801b146a00e427b8a4e804b000c0108001003a006400d814d000a11cc005841f0e2e1cf4003871b0c960b640128003005e053400580170566009c4ef811313c5009e001801b000a11cc20f871f0d5a009c13990fb0a122eb2013c003002e0acc00d850d066e43ec4ed4025800600bc00b82b3000a006c239801106023be42d285ab269e43bc0b982451e520bbc7b889751fca07140e0802709c60cd408589da800f000c00c801d000a11cc5258a1900561eba000c00300360b6c00b82b3000209cc48440018006006c0028473029a002c20f871f0d5a0a040178003002e0044080801b05b6001400382b30c32009448488770072043428484f300023b42012cc2d0035008e00d90fb229a17f2010c0030176000c00d82cd005e024400d82cd13ee000c00d82d9059a005c1598021150246dc00d40218042006a00bc0031bd2000c30e86030036029c00b8021859a0b6454440178006029c008864d0006029c00d814d002e298200dc0211386053c00189d1003602ec4e5800508e601fc00189d1003621c400284731bd22b0435d800e8037006c4e340218006008c00c805b004202ec53589cb10e237a402a40218046006400d8ac9059e29ca00cc0210031008e0018023002202ec685916d139621c42b58887003600942a7893c8047000c00d80110176272c438802316062bec0bb89488047008c48380030176272c4388025803605dc4e34023800621c4008801b15e224ec05d89cb02ae274200dc02f0005005600180050c32451448b400780060044002800f093a00bc26680150202006c31f9363072a2614003401b8006005435485cf0c3a18943118011020200142eb8de90706056c28b83cd1ac6006c8f5909921f241140b4401b804a0c5401683a6802b18940088023000618946f4802f0a62003c002849d099a004431f839d002a0ea4095839521de006c012910309a1006e3129315074e03041f2810f243500460088002802f17fc086827326921b4c6208286802b130c25e88e080270544001c0430062000a003c0070299004624d8004801337a400a4003800600d40974003800600ec007859b0026002400880330036005c624891e8007003c0208047004200a44e58003006605e40a640118076166c00980090036005c27b8011007a11fc007401f98a6003a009c049001e159c097801f139601040238021002500d629a8037059600d200fc01b0eaa00ec00f90f70095007e00487550076166c01a82d1003e3124065404b803e006c025803302660532025c755000600ea024c0470a6a010a018c2cd006100260048b14808f0024882404380121cda020c009114100f60048b0480770024577403780122b8a01ac00915ad00ce0048afc80630024500401f8012252a00dc00923ba2e8200bc08f025d002e202800e8013002c00b8741002e155c39c80090062005c00d84810539) (ReplayFast.packedGroup 1 0xa7814d000e000400480f1054d000600a8007054e000c01689cb0002001401a8022800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43761 : (runProg 6 (evenMask 217) (s43761,get4 s43761 0) p43761).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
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
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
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
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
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
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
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
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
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
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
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
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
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
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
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
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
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
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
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
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h8 h15 h20 h28 h30 h63 h64 h76 h80 h84 h87 h90 h93 h100 h104 h109 h116 h117 h127 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s43761 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4331,(R Z7849 u116 116),(R u1 Z4 1)⟩,⟨Z1044,(R (R (R Z5113 u20 20) u84 84) u93 93),Z1044,Z1044⟩,⟨Z2083,Z5796,Z2083,Z2083⟩,⟨(R u121 Z3046 121),Z6632,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5208 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2254,Z6070,Z2254,Z2254⟩,⟨Z3424,Z6889,Z3424,Z3424⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4894 u76 76) u117 117),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1606,(R Z5383 u90 90),Z1606,Z1606⟩,⟨(R u121 Z2547 121),(R Z6254 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3671,(R Z7198 u80 80),Z3671,Z3671⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5019,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u100 Z1853 100),(R (R Z5559 u93 93) u109 109),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2837,(R Z6430 u104 104),Z2837,Z2837⟩,⟨Z3875,(R Z7593 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4524 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1103,(R (R Z5146 u20 20) u84 84),Z1103,Z1103⟩,⟨(R (R Z2161 u46 46) u58 58),Z5844,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6678 u104 104),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z294,(R (R Z4793 u76 76) u90 90),Z294,Z294⟩,⟨Z1381,(R Z5290 u109 109),Z1381,Z1381⟩,⟨Z2310,(R Z6112 u80 80),Z2310,Z2310⟩,⟨Z3475,(R Z6942 u80 80),Z3475,Z3475⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4919 u20 20) u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1689 65),(R Z5418 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,(R (R Z6310 u28 28) u80 80),Z2613,Z2613⟩,⟨Z3716,Z7274,Z3716,Z3716⟩⟩,⟨⟨Z811,(R Z5051 u117 117),Z811,Z811⟩,⟨(R Z1919 u109 109),(R (R Z5582 u93 93) u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2888,Z6480,Z2888,Z2888⟩,⟨Z4055,(R Z7685 u116 116),Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4639 u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1135 7),(R (R (R Z5166 u20 20) u84 84) u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2200,Z5976,Z2200,Z2200⟩,⟨Z3322,Z6731,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z331 71),(R Z4836 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u30 Z1449 30),(R Z5324 u90 90),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u63 Z2409 63),(R Z6152 u104 104),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3545,(R (R Z6999 u28 28) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R Z572 u28 28),(R Z4945 u90 90),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u100 Z1739 100),Z5459,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R Z2663 u116 116),Z6350,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3762,(R (R Z7409 u80 80) u116 116),Z3762,Z3762⟩⟩,⟨⟨Z873,(R (R (R Z5075 u20 20) u84 84) u90 90),Z873,Z873⟩,⟨Z1969,Z5644,Z1969,Z1969⟩,⟨(R u57 Z2947 57),(R Z6526 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R (R Z4134 u20 20) u84 84) u93 93),(R (R Z7739 u28 28) u116 116),(R (R (R Z4134 u20 20) u84 84) u93 93),(R (R (R Z4134 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4741 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1207 u8 8) u20 20),(R (R Z5185 u20 20) u84 84),(R (R Z1207 u8 8) u20 20),(R (R Z1207 u8 8) u20 20)⟩,⟨Z2232,(R Z6024 u116 116),Z2232,Z2232⟩,⟨Z3373,(R Z6839 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z427 65),(R Z4869 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1554,(R Z5349 u90 90),Z1554,Z1554⟩,⟨Z2472,(R Z6194 u28 28),Z2472,Z2472⟩,⟨Z3618,(R Z7116 u116 116),Z3618,Z3618⟩⟩,⟨⟨Z652,(R (R Z4971 u93 93) u109 109),Z652,Z652⟩,⟨Z1779,(R (R Z5517 u93 93) u117 117),Z1779,Z1779⟩,⟨(R u126 Z2812 126),Z6386,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3829,(R Z7491 u28 28),Z3829,Z3829⟩⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R (R (R Z5094 u20 20) u84 84) u109 109),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R u7 Z1996 7),(R Z5761 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),(R (R Z6562 u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4239 u117 117),(R (R Z7766 u28 28) u116 116),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4371 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z5120 u20 20) u84 84),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u121 Z2112 121),Z5804,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3059 121),(R Z6646 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z247,(R (R Z4770 u76 76) u93 93),Z247,Z247⟩,⟨(R Z1365 u28 28),(R Z5226 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2264 u36 36),Z6080,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3430,Z6893,Z3430,Z3430⟩⟩,⟨⟨Z493,(R (R Z4906 u20 20) u84 84),Z493,Z493⟩,⟨(R u30 Z1620 30),(R (R Z5391 u90 90) u109 109),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2564,Z6268,Z2564,Z2564⟩,⟨Z3689,(R Z7213 u116 116),Z3689,Z3689⟩⟩,⟨⟨(R u71 Z748 71),Z5027,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R Z5564 u93 93) u109 109),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u63 Z2842 63),(R Z6442 u116 116),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3883,Z7612,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4563,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1109,(R (R Z5151 u20 20) u84 84),Z1109,Z1109⟩,⟨Z2175,(R Z5864 u117 117),Z2175,Z2175⟩,⟨(R u126 Z3205 126),(R Z6686 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z298,(R Z4803 u76 76),Z298,Z298⟩,⟨Z1389,Z5304,Z1389,Z1389⟩,⟨(R (R Z2320 u46 46) u61 61),Z6124,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3495,(R Z6957 u116 116),Z3495,Z3495⟩⟩,⟨⟨Z545,Z4927,Z545,Z545⟩,⟨(R u65 Z1698 65),(R (R Z5423 u93 93) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,(R Z6320 u80 80),Z2632,Z2632⟩,⟨Z3727,(R (R Z7285 u104 104) u116 116),Z3727,Z3727⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5062 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5604 u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6492,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨Z4084,(R (R Z7695 u28 28) u116 116),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4659 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1143 7),(R (R (R Z5170 u20 20) u84 84) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2212,Z5988,Z2212,Z2212⟩,⟨Z3333,(R Z6746 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z366 71),(R Z4853 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1461,(R (R Z5331 u90 90) u93 93),Z1461,Z1461⟩,⟨Z2432,(R Z6162 u116 116),Z2432,Z2432⟩,⟨Z3550,(R Z7036 u116 116),Z3550,Z3550⟩⟩,⟨⟨Z609,(R Z4949 u90 90),Z609,Z609⟩,⟨Z1744,(R Z5481 u109 109),Z1744,Z1744⟩,⟨Z2668,Z6360,Z2668,Z2668⟩,⟨Z3778,(R (R (R Z7451 u28 28) u80 80) u116 116),Z3778,Z3778⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1974 u104 104),(R Z5725 u109 109),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2951 121),(R Z6536 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4152 u20 20) u84 84),(R (R Z7746 u28 28) u116 116),(R (R Z4152 u20 20) u84 84),(R (R Z4152 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4747 u76 76) u117 117),Z141,Z141⟩,⟨Z1224,(R Z5193 u90 90),Z1224,Z1224⟩,⟨Z2237,Z6036,Z2237,Z2237⟩,⟨Z3380,(R Z6847 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z436,(R Z4873 u76 76),Z436,Z436⟩,⟨(R u63 Z1560 63),(R Z5366 u90 90),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6212,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3635,(R Z7134 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z657,(R Z4977 u93 93),Z657,Z657⟩,⟨(R (R Z1790 u3 3) u36 36),(R (R Z5534 u93 93) u109 109),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨(R u126 Z2818 126),(R Z6394 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3837,(R Z7520 u116 116),Z3837,Z3837⟩⟩,⟨⟨Z958,(R (R (R Z5098 u20 20) u84 84) u117 117),Z958,Z958⟩,⟨(R u71 Z2019 71),Z5772,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6580,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R Z4260 u90 90) u93 93),(R Z7821 u116 116),(R (R Z4260 u90 90) u93 93),(R (R Z4260 u90 90) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4396 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1076,(R (R Z5124 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u121 Z2125 121),(R (R Z5819 u109 109) u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6656 u104 104),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4782 u76 76),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1372,(R (R Z5231 u93 93) u117 117),Z1372,Z1372⟩,⟨Z2271,Z6092,Z2271,Z2271⟩,⟨Z3443,Z6897,Z3443,Z3443⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R (R Z4911 u20 20) u84 84),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5400 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6286 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3694,Z7244,Z3694,Z3694⟩⟩,⟨⟨Z770,(R Z5033 u109 109),Z770,Z770⟩,⟨Z1876,(R Z5569 u93 93),Z1876,Z1876⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6452,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨(R (R (R Z3978 u20 20) u76 76) u84 84),(R Z7626 u104 104),(R (R (R Z3978 u20 20) u76 76) u84 84),(R (R (R Z3978 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4603,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1118,(R (R Z5155 u20 20) u84 84),Z1118,Z1118⟩,⟨Z2185,Z5958,Z2185,Z2185⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6698,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4818 u76 76) u93 93) u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1393,(R Z5314 u90 90),Z1393,Z1393⟩,⟨(R u126 Z2390 126),(R Z6132 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3503,(R Z6982 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z551,(R Z4933 u117 117),Z551,Z551⟩,⟨Z1706,(R (R Z5427 u93 93) u117 117),Z1706,Z1706⟩,⟨Z2655,(R (R Z6332 u80 80) u104 104),Z2655,Z2655⟩,⟨Z3737,(R Z7290 u116 116),Z3737,Z3737⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5066 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1931,(R Z5617 u109 109),Z1931,Z1931⟩,⟨(R (R Z2926 u116 116) u128 128),Z6502,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨(R Z4108 u117 117),Z7729,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4683,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1149 7),(R (R Z5175 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2220,Z6000,Z2220,Z2220⟩,⟨Z3341,(R Z6762 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z392 1),(R Z4859 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5335 u90 90) u93 93),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6172,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3572,(R Z7051 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R Z623 u15 15),Z4955,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u100 Z1752 100),(R Z5499 u117 117),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6368,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨Z3789,(R Z7467 u80 80),Z3789,Z3789⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),Z5741,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),(R Z6546 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4171 u20 20) u84 84),(R (R Z7754 u28 28) u104 104),(R (R Z4171 u20 20) u84 84),(R (R Z4171 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u20 20) u36 36),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R (R (R (R Z166 u3 3) u8 8) u20 20) u36 36),(R (R (R (R Z166 u3 3) u8 8) u20 20) u36 36)⟩,⟨(R (R Z1233 u84 84) u87 87),(R Z5198 u90 90),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨Z2241,Z6048,Z2241,Z2241⟩,⟨Z3386,Z6878,Z3386,Z3386⟩⟩,⟨⟨Z456,(R (R (R Z4879 u76 76) u109 109) u117 117),Z456,Z456⟩,⟨(R u63 Z1571 63),(R Z5373 u90 90),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z6226 u116 116),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3645,(R Z7156 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u30 Z666 30),Z5006,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u100 Z1794 100),(R Z5539 u93 93),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2828,Z6406,Z2828,Z2828⟩,⟨Z3859,(R (R Z7559 u104 104) u116 116),Z3859,Z3859⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R (R (R Z5105 u20 20) u84 84) u93 93),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R Z2024 u104 104),(R Z5783 u117 117),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3021 57),(R Z6594 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R Z4283 u90 90) u109 109),(R Z7832 u116 116),(R (R Z4283 u90 90) u109 109),(R (R Z4283 u90 90) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4407 u93 93) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u30 Z1081 30),(R (R Z5142 u20 20) u84 84),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2145,(R (R Z5828 u109 109) u117 117),Z2145,Z2145⟩,⟨Z3107,(R Z6668 u116 116),Z3107,Z3107⟩⟩,⟨⟨Z289,(R (R Z4789 u76 76) u90 90),Z289,Z289⟩,⟨Z1376,Z5270,Z1376,Z1376⟩,⟨(R u100 Z2279 100),Z6102,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3469,Z6913,Z3469,Z3469⟩⟩,⟨⟨Z531,(R (R Z4915 u20 20) u84 84),Z531,Z531⟩,⟨Z1659,(R Z5410 u90 90),Z1659,Z1659⟩,⟨(R Z2608 u116 116),(R Z6296 u80 80),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3710,(R Z7256 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R (R Z779 u8 8) u15 15),(R Z5038 u117 117),(R (R Z779 u8 8) u15 15),(R (R Z779 u8 8) u15 15)⟩,⟨Z1893,(R (R Z5577 u93 93) u117 117),Z1893,Z1893⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6464,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨(R Z4012 u76 76),(R Z7648 u28 28),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4630 u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1126 u94 94),(R (R Z5160 u20 20) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2189,Z5968,Z2189,Z2189⟩,⟨Z3318,Z6708,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4823 u76 76) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5319 u90 90) u109 109),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2401,Z6142,Z2401,Z2401⟩,⟨Z3519,(R Z6995 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z559,(R Z4941 u90 90),Z559,Z559⟩,⟨(R Z1734 u36 36),Z5437,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2659,(R Z6340 u80 80),Z2659,Z2659⟩,⟨Z3756,(R Z7322 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5070 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5628 u109 109) u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2939 57),(R Z6516 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z7735 u28 28),(R (R (R Z4126 u20 20) u84 84) u90 90),(R (R (R Z4126 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4734 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1197,(R (R Z5180 u20 20) u84 84),Z1197,Z1197⟩,⟨Z2225,(R Z6012 u104 104),Z2225,Z2225⟩,⟨Z3355,Z6803,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z418 65),(R Z4863 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5341 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2454,Z6180,Z2454,Z2454⟩,⟨Z3609,(R Z7078 u80 80),Z3609,Z3609⟩⟩,⟨⟨(R Z647 u109 109),(R Z4966 u93 93),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1756,(R Z5512 u93 93),Z1756,Z1756⟩,⟨(R (R Z2741 u54 54) u61 61),Z6376,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3806,(R Z7483 u80 80),Z3806,Z3806⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5089 u20 20) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R Z5753 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2959 121),(R Z6554 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4223 u109 109),(R (R (R Z7761 u28 28) u104 104) u116 116),(R Z4223 u109 109),(R Z4223 u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1248 57),(R Z5202 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2246,Z6060,Z2246,Z2246⟩,⟨Z3413,Z6885,Z3413,Z3413⟩⟩,⟨⟨Z473,(R Z4886 u76 76),Z473,Z473⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R Z5378 u90 90) u117 117),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u57 Z2518 57),Z6240,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3661,(R (R Z7165 u104 104) u116 116),Z3661,Z3661⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5015,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1805,(R Z5548 u93 93),Z1805,Z1805⟩,⟨Z2832,Z6416,Z2832,Z2832⟩,⟨Z3863,(R Z7589 u28 28),Z3863,Z3863⟩⟩,⟨⟨Z1032,(R (R (R Z5109 u20 20) u84 84) u93 93),Z1032,Z1032⟩,⟨(R (R Z2053 u8 8) u36 36),(R Z5791 u109 109),(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6610 u104 104),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,⟨(R Z4315 u93 93),(R (R Z7844 u104 104) u116 116),(R Z4315 u93 93),(R Z4315 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4340 u109 109),(R Z7851 u116 116),(R u1 Z5 1)⟩,⟨Z1046,(R (R Z5116 u20 20) u84 84),Z1046,Z1046⟩,⟨(R u57 Z2086 57),(R Z5798 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3047 121),(R Z6634 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4765 u20 20) u76 76) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1341,(R Z5222 u93 93),Z1341,Z1341⟩,⟨Z2255,Z6072,Z2255,Z2255⟩,⟨Z3425,Z6890,Z3425,Z3425⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4901 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u30 Z1608 30),(R Z5387 u90 90),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u121 Z2548 121),(R Z6256 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3672,(R (R Z7200 u80 80) u116 116),Z3672,Z3672⟩⟩,⟨⟨(R u71 Z742 71),(R Z5021 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1859 100),(R (R Z5561 u93 93) u109 109),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2838,(R Z6432 u104 104),Z2838,Z2838⟩,⟨Z3880,(R Z7594 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4528,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1105,(R (R Z5148 u20 20) u84 84),Z1105,Z1105⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5847 u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3197 126),(R Z6680 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z295,(R (R Z4794 u76 76) u90 90),Z295,Z295⟩,⟨Z1384,Z5293,Z1384,Z1384⟩,⟨(R (R Z2316 u46 46) u61 61),Z6114,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3488,(R Z6945 u80 80),Z3488,Z3488⟩⟩,⟨⟨(R Z541 u76 76),(R Z4921 u90 90),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u65 Z1692 65),(R Z5420 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2619,(R (R Z6312 u28 28) u80 80),Z2619,Z2619⟩,⟨Z3719,Z7279,Z3719,Z3719⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1920 u117 117),Z5599,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2897,Z6484,Z2897,Z2897⟩,⟨Z4056,(R Z7687 u116 116),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4640 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1137 7),(R (R (R Z5167 u20 20) u84 84) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2206,Z5980,Z2206,Z2206⟩,⟨Z3323,(R Z6733 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4849 u76 76),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u30 Z1450 30),(R (R Z5327 u90 90) u93 93),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u63 Z2413 63),Z6154,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3546,Z7012,Z3546,Z3546⟩⟩,⟨⟨Z599,(R Z4946 u90 90),Z599,Z599⟩,⟨(R u100 Z1740 100),(R Z5473 u109 109),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2664 u116 116),Z6352,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3763,(R (R Z7413 u28 28) u80 80),Z3763,Z3763⟩⟩,⟨⟨Z882,(R (R (R Z5077 u20 20) u84 84) u90 90),Z882,Z882⟩,⟨(R Z1971 u104 104),(R Z5647 u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6528 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R (R Z4136 u20 20) u84 84) u93 93),(R Z7742 u28 28),(R (R (R Z4136 u20 20) u84 84) u93 93),(R (R (R Z4136 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4744 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1208 u8 8) u20 20),(R (R (R Z5187 u20 20) u84 84) u117 117),(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨Z2233,Z6028,Z2233,Z2233⟩,⟨Z3375,(R Z6844 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z428 65),(R Z4870 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1555,(R Z5350 u90 90),Z1555,Z1555⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6196 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3620,(R Z7131 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z653,(R Z4972 u93 93),Z653,Z653⟩,⟨(R (R Z1787 u3 3) u36 36),(R Z5518 u93 93),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨(R u126 Z2813 126),Z6388,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3830,Z7506,Z3830,Z3830⟩⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R (R Z5095 u20 20) u84 84),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R u7 Z1997 7),Z5768,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2964 121),(R Z6568 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4243,(R (R Z7768 u28 28) u116 116),Z4243,Z4243⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4380 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z5121 u20 20) u84 84),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u121 Z2117 121),Z5814,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3060 121),(R Z6648 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z267,(R Z4774 u76 76),Z267,Z267⟩,⟨Z1368,(R (R Z5227 u93 93) u109 109),Z1368,Z1368⟩,⟨(R Z2268 u36 36),(R Z6082 u104 104),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3437,Z6894,Z3437,Z3437⟩⟩,⟨⟨Z496,(R (R (R Z4907 u20 20) u84 84) u93 93),Z496,Z496⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5394 u90 90) u109 109),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2570,Z6272,Z2570,Z2570⟩,⟨Z3690,(R Z7217 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u71 Z749 71),(R Z5029 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R Z5566 u93 93),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u63 Z2843 63),(R Z6444 u116 116),(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3884,(R Z7621 u116 116),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4575 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1112,(R (R Z5152 u20 20) u84 84),Z1112,Z1112⟩,⟨Z2177,Z5866,Z2177,Z2177⟩,⟨(R u126 Z3207 126),(R Z6688 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4813 u76 76) u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1390,(R Z5307 u117 117),Z1390,Z1390⟩,⟨(R Z2321 u61 61),Z6126,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3498,(R Z6961 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z547,Z4928,Z547,Z547⟩,⟨(R u65 Z1701 65),(R Z5424 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2635,(R Z6324 u80 80),Z2635,Z2635⟩,⟨Z3732,Z7287,Z3732,Z3732⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5063 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,Z5605,Z1924,Z1924⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6494 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,⟨(R Z4092 u109 109),Z7708,(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4663,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1145 7),(R (R Z5172 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2214,(R Z5990 u28 28),Z2214,Z2214⟩,⟨Z3335,(R Z6749 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4854 u76 76),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R (R Z5332 u90 90) u93 93) u109 109),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2434,(R Z6164 u116 116),Z2434,Z2434⟩,⟨Z3551,(R Z7038 u80 80),Z3551,Z3551⟩⟩,⟨⟨Z618,(R Z4950 u90 90),Z618,Z618⟩,⟨Z1746,(R Z5483 u109 109),Z1746,Z1746⟩,⟨Z2671,(R Z6362 u28 28),Z2671,Z2671⟩,⟨Z3780,(R (R Z7452 u28 28) u80 80),Z3780,Z3780⟩⟩,⟨⟨Z897,(R (R (R Z5081 u20 20) u84 84) u90 90),Z897,Z897⟩,⟨Z1975,(R Z5730 u109 109),Z1975,Z1975⟩,⟨(R u121 Z2952 121),(R Z6538 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R (R Z4160 u20 20) u84 84) u109 109),(R Z7750 u28 28),(R (R (R Z4160 u20 20) u84 84) u109 109),(R (R (R Z4160 u20 20) u84 84) u109 109)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),(R Z4748 u76 76),(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨Z1228,(R (R Z5194 u90 90) u93 93),Z1228,Z1228⟩,⟨Z2238,Z6040,Z2238,Z2238⟩,⟨Z3382,(R Z6861 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z440,(R Z4874 u76 76),Z440,Z440⟩,⟨Z1564,(R Z5367 u90 90),Z1564,Z1564⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6216 u104 104),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3641,(R (R Z7135 u28 28) u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u30 Z660 30),(R Z4983 u109 109),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R Z1791 u3 3),(R Z5536 u93 93),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2825,Z6400,Z2825,Z2825⟩,⟨Z3840,(R Z7522 u28 28),Z3840,Z3840⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z5099 u20 20) u84 84),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u71 Z2021 71),Z5776,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,(R Z6584 u104 104),Z3018,Z3018⟩,⟨(R Z4263 u90 90),Z7822,(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4399 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1077,(R (R Z5125 u20 20) u84 84),Z1077,Z1077⟩,⟨(R Z2131 u109 109),(R Z5820 u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6660,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z271 u8 8),(R (R Z4784 u76 76) u90 90),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1373,(R Z5232 u93 93),Z1373,Z1373⟩,⟨(R u100 Z2273 100),(R Z6094 u116 116),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3445,Z6898,Z3445,Z3445⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R (R Z4912 u20 20) u84 84),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5405 u90 90),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6288 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3696,(R Z7253 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z771,(R Z5034 u109 109),Z771,Z771⟩,⟨Z1879,(R (R Z5573 u93 93) u117 117),Z1879,Z1879⟩,⟨(R (R Z2874 u87 87) u117 117),(R Z6454 u28 28),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,⟨(R (R (R Z3979 u20 20) u76 76) u84 84),Z7631,(R (R (R Z3979 u20 20) u76 76) u84 84),(R (R (R Z3979 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4607 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1121,(R (R (R Z5157 u20 20) u84 84) u109 109),Z1121,Z1121⟩,⟨Z2186,Z5960,Z2186,Z2186⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6700,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4819 u76 76) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1427,(R Z5316 u90 90),Z1427,Z1427⟩,⟨(R u126 Z2391 126),Z6136,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3505,(R Z6990 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z553,Z4934,Z553,Z553⟩,⟨Z1712,(R Z5428 u93 93),Z1712,Z1712⟩,⟨Z2656,(R Z6334 u80 80),Z2656,Z2656⟩,⟨Z3738,Z7291,Z3738,Z3738⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5067 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1937,Z5622,Z1937,Z1937⟩,⟨(R (R Z2928 u104 104) u128 128),Z6508,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,⟨(R (R Z4122 u20 20) u84 84),(R Z7730 u116 116),(R (R Z4122 u20 20) u84 84),(R (R Z4122 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4711 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1182,(R (R Z5176 u20 20) u84 84),Z1182,Z1182⟩,⟨Z2222,Z6004,Z2222,Z2222⟩,⟨Z3351,(R (R Z6783 u28 28) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4860 u76 76) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6174 u80 80),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3574,(R Z7058 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R Z625 u15 15),Z4961,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u100 Z1753 100),Z5500,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2735,Z6370,Z2735,Z2735⟩,⟨Z3799,(R Z7475 u80 80),Z3799,Z3799⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5085 u20 20) u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1984 7),Z5744,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),(R Z6548 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4179 u20 20) u84 84),(R Z7755 u28 28),(R (R Z4179 u20 20) u84 84),(R (R Z4179 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u57 Z1239 57),(R Z5199 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,Z6052,Z2242,Z2242⟩,⟨Z3388,Z6880,Z3388,Z3388⟩⟩,⟨⟨Z459,(R Z4883 u76 76),Z459,Z459⟩,⟨(R Z1574 u15 15),(R Z5375 u90 90),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2507,(R Z6228 u116 116),Z2507,Z2507⟩,⟨Z3647,(R Z7158 u104 104),Z3647,Z3647⟩⟩,⟨⟨(R u30 Z669 30),Z5007,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u100 Z1796 100),(R (R Z5543 u93 93) u109 109),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2829,Z6408,Z2829,Z2829⟩,⟨Z3860,(R Z7568 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R Z969 u87 87),(R (R (R Z5106 u20 20) u84 84) u93 93),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2038,Z5786,Z2038,Z2038⟩,⟨(R u57 Z3022 57),(R Z6596 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4291 u90 90),(R Z7838 u116 116),(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4408 u93 93) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1082,(R (R Z5143 u20 20) u84 84),Z1082,Z1082⟩,⟨Z2151,(R Z5829 u109 109),Z2151,Z2151⟩,⟨(R (R Z3118 u116 116) u128 128),Z6672,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z291,(R (R Z4790 u76 76) u90 90),Z291,Z291⟩,⟨Z1377,(R Z5277 u109 109),Z1377,Z1377⟩,⟨(R u100 Z2282 100),Z6104,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3470,(R Z6922 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z532,(R (R Z4916 u20 20) u84 84),Z532,Z532⟩,⟨(R u1 Z1663 1),(R (R Z5412 u90 90) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2610 u116 116),(R Z6300 u80 80),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3712,Z7261,Z3712,Z3712⟩⟩,⟨⟨(R (R Z780 u8 8) u15 15),(R Z5043 u117 117),(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨Z1894,(R Z5578 u93 93),Z1894,Z1894⟩,⟨Z2878,Z6468,Z2878,Z2878⟩,⟨(R Z4023 u76 76),(R (R Z7650 u28 28) u116 116),(R Z4023 u76 76),(R Z4023 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4632 u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1127 u94 94),(R (R Z5162 u20 20) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2194,(R Z5970 u80 80),Z2194,Z2194⟩,⟨Z3319,(R Z6710 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4824 u76 76) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5320 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2402,Z6144,Z2402,Z2402⟩,⟨Z3521,(R (R Z6996 u28 28) u104 104),Z3521,Z3521⟩⟩,⟨⟨Z561,(R Z4942 u90 90),Z561,Z561⟩,⟨(R Z1735 u36 36),Z5438,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2660 u116 116),(R (R Z6342 u80 80) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3758,(R Z7358 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5071 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1957,(R Z5629 u109 109),Z1957,Z1957⟩,⟨(R u57 Z2940 57),Z6518,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R (R Z4127 u20 20) u84 84) u90 90),(R (R Z7736 u28 28) u104 104),(R (R (R Z4127 u20 20) u84 84) u90 90),(R (R (R Z4127 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4735 u76 76) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1203 u8 8) u20 20),(R (R Z5181 u20 20) u84 84),(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨Z2226,Z6016,Z2226,Z2226⟩,⟨Z3357,(R Z6804 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z421 65),(R Z4865 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5342 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2459,Z6184,Z2459,Z2459⟩,⟨Z3610,(R (R Z7080 u80 80) u116 116),Z3610,Z3610⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4968 u93 93),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1758,(R (R Z5513 u93 93) u109 109),Z1758,Z1758⟩,⟨(R (R Z2743 u54 54) u61 61),Z6380,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3808,(R (R Z7484 u80 80) u116 116),Z3808,Z3808⟩⟩,⟨⟨Z917,(R (R Z5091 u20 20) u84 84),Z917,Z917⟩,⟨(R u7 Z1992 7),Z5754,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2960 121),(R Z6556 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4224 u109 109),(R Z7763 u28 28),(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1276 121),(R Z5203 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2248,(R Z6062 u28 28),Z2248,Z2248⟩,⟨Z3415,(R Z6886 u80 80),Z3415,Z3415⟩⟩,⟨⟨Z484,(R Z4887 u76 76),Z484,Z484⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5379 u90 90),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u121 Z2535 121),Z6244,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3663,Z7167,Z3663,Z3663⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5016,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1817,(R (R Z5551 u93 93) u109 109),Z1817,Z1817⟩,⟨(R u63 Z2833 63),Z6420,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z3864,(R Z7590 u28 28),Z3864,Z3864⟩⟩,⟨⟨Z1034,(R (R (R Z5110 u20 20) u84 84) u93 93),Z1034,Z1034⟩,⟨(R Z2054 u8 8),(R (R Z5792 u109 109) u117 117),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u57 Z3032 57),Z6620,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4316 u93 93),(R Z7845 u104 104),(R Z4316 u93 93),(R Z4316 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4343,(R Z7852 u116 116),(R u1 Z6 1)⟩,⟨Z1047,(R (R Z5118 u20 20) u84 84),Z1047,Z1047⟩,⟨(R u57 Z2089 57),Z5799,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3048 121),(R Z6636 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1358,(R Z5224 u93 93),Z1358,Z1358⟩,⟨Z2258,Z6076,Z2258,Z2258⟩,⟨Z3427,(R Z6891 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4904 u20 20) u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u30 Z1609 30),(R Z5388 u90 90),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R Z2556 u117 117),Z6260,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3675,Z7211,Z3675,Z3675⟩⟩,⟨⟨(R u71 Z745 71),Z5022,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R Z5562 u93 93) u109 109) u117 117),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u63 Z2839 63),Z6436,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3881,(R (R Z7595 u28 28) u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4539 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1106,(R (R (R Z5149 u20 20) u84 84) u109 109),Z1106,Z1106⟩,⟨Z2166,Z5850,Z2166,Z2166⟩,⟨(R u126 Z3198 126),(R (R Z6682 u104 104) u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z296,(R (R Z4796 u76 76) u90 90),Z296,Z296⟩,⟨Z1387,Z5296,Z1387,Z1387⟩,⟨(R (R Z2318 u46 46) u61 61),Z6116,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3489,Z6947,Z3489,Z3489⟩⟩,⟨⟨(R Z543 u76 76),(R Z4923 u93 93),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u65 Z1694 65),(R Z5421 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2620,(R Z6316 u80 80),Z2620,Z2620⟩,⟨Z3722,(R Z7281 u116 116),Z3722,Z3722⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5059 u20 20) u84 84) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5601,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6486 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨(R Z4060 u90 90),(R Z7688 u28 28),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4643 u109 109),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1139 7),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2207,Z5984,Z2207,Z2207⟩,⟨Z3326,(R Z6738 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z361 71),(R Z4850 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u30 Z1455 30),(R (R Z5329 u90 90) u93 93),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u63 Z2418 63),Z6158,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3547,(R Z7025 u116 116),Z3547,Z3547⟩⟩,⟨⟨Z605,(R Z4947 u90 90),Z605,Z605⟩,⟨(R u100 Z1741 100),Z5474,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2665,Z6356,Z2665,Z2665⟩,⟨Z3775,(R (R Z7449 u28 28) u80 80),Z3775,Z3775⟩⟩,⟨⟨Z884,(R (R (R Z5078 u20 20) u84 84) u90 90),Z884,Z884⟩,⟨(R Z1972 u104 104),Z5710,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2949 121),Z6532,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4147 u20 20) u84 84),(R (R Z7743 u28 28) u104 104),(R (R Z4147 u20 20) u84 84),(R (R Z4147 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4745 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1222,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1222,Z1222⟩,⟨Z2234,Z6030,Z2234,Z2234⟩,⟨Z3376,(R Z6845 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z430 65),(R Z4871 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u63 Z1557 63),(R Z5363 u90 90),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6200,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3632,(R (R Z7132 u28 28) u104 104),Z3632,Z3632⟩⟩,⟨⟨Z654,(R (R Z4975 u93 93) u117 117),Z654,Z654⟩,⟨(R (R Z1788 u3 3) u36 36),(R Z5519 u93 93),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨(R u126 Z2815 126),Z6390,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3833,(R Z7510 u116 116),Z3833,Z3833⟩⟩,⟨⟨(R (R Z942 u3 3) u20 20),(R (R Z5096 u20 20) u84 84),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨(R u71 Z2016 71),Z5769,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6572,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4247,(R (R Z7810 u104 104) u116 116),Z4247,Z4247⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4391 u93 93) u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5122 u20 20) u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2119 121),(R Z5817 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3069 u127 127),Z6652,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4775 u76 76),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1369,(R Z5228 u93 93),Z1369,Z1369⟩,⟨Z2269,(R Z6084 u104 104),Z2269,Z2269⟩,⟨Z3439,Z6895,Z3439,Z3439⟩⟩,⟨⟨Z503,(R (R Z4908 u20 20) u84 84),Z503,Z503⟩,⟨Z1637,(R (R Z5395 u90 90) u109 109),Z1637,Z1637⟩,⟨Z2576,(R Z6276 u104 104),Z2576,Z2576⟩,⟨Z3691,Z7223,Z3691,Z3691⟩⟩,⟨⟨(R u71 Z751 71),(R Z5031 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z5567 u93 93),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨Z2857,Z6448,Z2857,Z2857⟩,⟨Z3885,Z7622,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4579,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1114,Z1114⟩,⟨Z2180,(R Z5869 u117 117),Z2180,Z2180⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6690,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4815 u76 76) u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1391,Z5310,Z1391,Z1391⟩,⟨(R u126 Z2386 126),Z6128,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3500,Z6976,Z3500,Z3500⟩⟩,⟨⟨Z548,(R Z4929 u109 109),Z548,Z548⟩,⟨(R u65 Z1703 65),(R Z5425 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2651,(R Z6328 u80 80),Z2651,Z2651⟩,⟨Z3733,(R Z7288 u116 116),Z3733,Z3733⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5064 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1925,(R Z5613 u117 117),Z1925,Z1925⟩,⟨Z2908,(R Z6496 u28 28),Z2908,Z2908⟩,⟨Z4099,(R Z7723 u104 104),Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4667,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1146 7),(R (R Z5173 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2217,(R Z5992 u28 28),Z2217,Z2217⟩,⟨Z3337,(R Z6754 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z387,(R (R Z4855 u76 76) u117 117),Z387,Z387⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5333 u90 90) u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6166,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3564,(R Z7043 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R Z620 u15 15),(R Z4952 u93 93),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u100 Z1749 100),(R (R Z5484 u109 109) u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2677,(R Z6364 u28 28),Z2677,Z2677⟩,⟨Z3782,(R Z7464 u80 80),Z3782,Z3782⟩⟩,⟨⟨Z909,(R (R (R Z5082 u20 20) u84 84) u90 90),Z909,Z909⟩,⟨(R Z1976 u104 104),Z5738,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2953 121),(R Z6542 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z4163 u20 20) u84 84),(R (R Z7752 u28 28) u116 116),(R (R Z4163 u20 20) u84 84),(R (R Z4163 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u36 36),(R Z4749 u76 76),(R (R (R Z163 u3 3) u8 8) u36 36),(R (R (R Z163 u3 3) u8 8) u36 36)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5195 u90 90),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2239,(R Z6044 u80 80),Z2239,Z2239⟩,⟨Z3384,Z6870,Z3384,Z3384⟩⟩,⟨⟨Z452,(R (R Z4876 u76 76) u109 109),Z452,Z452⟩,⟨(R u63 Z1566 63),(R Z5370 u90 90),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6220,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3642,(R Z7143 u116 116),Z3642,Z3642⟩⟩,⟨⟨Z663,Z4988,Z663,Z663⟩,⟨(R u100 Z1792 100),(R Z5537 u93 93),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2826,Z6402,Z2826,Z2826⟩,⟨Z3854,(R Z7528 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R (R Z5102 u20 20) u84 84) u93 93),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u71 Z2022 71),(R Z5779 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6588,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,⟨(R Z4275 u90 90),(R (R Z7825 u104 104) u116 116),(R Z4275 u90 90),(R Z4275 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z4402 u93 93),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u30 Z1078 30),(R (R Z5139 u20 20) u84 84),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2136,(R Z5821 u109 109),Z2136,Z2136⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6664,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z287,(R (R (R Z4785 u76 76) u90 90) u93 93),Z287,Z287⟩,⟨Z1374,Z5244,Z1374,Z1374⟩,⟨Z2274,Z6098,Z2274,Z2274⟩,⟨Z3446,(R Z6899 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R (R Z518 u3 3) u15 15),(R (R (R Z4913 u20 20) u84 84) u109 109),(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5406 u90 90),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2605,Z6292,Z2605,Z2605⟩,⟨Z3707,(R Z7254 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z774,Z5036,Z774,Z774⟩,⟨Z1885,(R Z5574 u93 93),Z1885,Z1885⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z6456 u28 28),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,⟨(R (R Z3988 u76 76) u90 90),(R Z7633 u28 28),(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨Z35,(R Z4623 u109 109),Z35,Z35⟩,⟨(R Z1123 u94 94),(R (R Z5158 u20 20) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2187,Z5962,Z2187,Z2187⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6702 u116 116),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4820 u76 76) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5317 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2393 126),Z6138,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3506,(R Z6992 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z555,(R (R Z4938 u90 90) u93 93),Z555,Z555⟩,⟨Z1720,(R Z5429 u93 93),Z1720,Z1720⟩,⟨Z2657,(R Z6336 u80 80),Z2657,Z2657⟩,⟨Z3739,(R (R Z7297 u28 28) u80 80),Z3739,Z3739⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5068 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5625 u109 109),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6512,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,⟨(R (R Z4123 u20 20) u84 84),Z7731,(R (R Z4123 u20 20) u84 84),(R (R Z4123 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4715 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1184,(R (R Z5178 u20 20) u84 84),Z1184,Z1184⟩,⟨Z2223,Z6008,Z2223,Z2223⟩,⟨Z3352,(R Z6789 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z404 1),(R Z4861 u76 76),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5337 u90 90) u93 93),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2452 u127 127),(R Z6176 u80 80),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3575,Z7064,Z3575,Z3575⟩⟩,⟨⟨Z626,(R Z4962 u117 117),Z626,Z626⟩,⟨(R u100 Z1754 100),(R Z5503 u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2738,Z6372,Z2738,Z2738⟩,⟨Z3803,(R (R Z7479 u80 80) u104 104),Z3803,Z3803⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5086 u20 20) u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),Z5745,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),(R (R Z6550 u28 28) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4192 u90 90),(R (R Z7757 u28 28) u116 116),(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4758 u20 20) u76 76) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u57 Z1242 57),(R (R Z5200 u90 90) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2243,Z6056,Z2243,Z2243⟩,⟨Z3390,Z6882,Z3390,Z3390⟩⟩,⟨⟨Z461,(R Z4884 u76 76),Z461,Z461⟩,⟨Z1585,(R Z5376 u90 90),Z1585,Z1585⟩,⟨(R u57 Z2509 57),Z6232,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3649,Z7159,Z3649,Z3649⟩⟩,⟨⟨Z683,(R Z5008 u117 117),Z683,Z683⟩,⟨(R u100 Z1797 100),(R Z5544 u93 93),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u63 Z2830 63),(R Z6410 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3861,(R Z7578 u28 28),Z3861,Z3861⟩⟩,⟨⟨Z1023,(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109),Z1023,Z1023⟩,⟨Z2044,(R Z5789 u109 109),Z2044,Z2044⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6600,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,⟨(R Z4295 u90 90),(R Z7840 u116 116),(R Z4295 u90 90),(R Z4295 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4411 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u30 Z1087 30),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5832 u109 109) u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6674 u104 104),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z292,(R (R (R Z4791 u76 76) u90 90) u109 109),Z292,Z292⟩,⟨Z1378,Z5278,Z1378,Z1378⟩,⟨(R u100 Z2285 100),Z6108,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3471,Z6928,Z3471,Z3471⟩⟩,⟨⟨Z535,(R (R (R Z4917 u20 20) u84 84) u117 117),Z535,Z535⟩,⟨(R u1 Z1666 1),(R (R Z5413 u90 90) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2611,(R Z6304 u80 80),Z2611,Z2611⟩,⟨Z3713,Z7268,Z3713,Z3713⟩⟩,⟨⟨(R (R Z782 u8 8) u15 15),(R Z5047 u117 117),(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,⟨Z1895,(R Z5579 u93 93),Z1895,Z1895⟩,⟨Z2884,Z6472,Z2884,Z2884⟩,⟨(R Z4027 u76 76),(R Z7676 u116 116),(R Z4027 u76 76),(R Z4027 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4635 u109 109) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1128 u94 94),(R (R Z5163 u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2196,(R Z5972 u80 80),Z2196,Z2196⟩,⟨Z3320,(R Z6712 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z327 71),(R Z4829 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5322 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u63 Z2404 63),Z6148,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3522,(R Z6997 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z564,(R Z4943 u90 90),Z564,Z564⟩,⟨(R Z1736 u36 36),(R Z5439 u117 117),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2661 u116 116),(R (R Z6344 u80 80) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3759,Z7392,Z3759,Z3759⟩⟩,⟨⟨Z859,(R (R (R Z5073 u20 20) u84 84) u90 90),Z859,Z859⟩,⟨Z1959,(R Z5634 u117 117),Z1959,Z1959⟩,⟨(R u57 Z2945 57),Z6520,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7737 u28 28),(R (R (R Z4128 u20 20) u84 84) u90 90),(R (R (R Z4128 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4736 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1205 u8 8) u20 20),(R (R (R Z5183 u20 20) u84 84) u117 117),(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,⟨Z2228,Z6020,Z2228,Z2228⟩,⟨Z3359,(R Z6808 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z422 65),(R Z4866 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5343 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2461,Z6188,Z2461,Z2461⟩,⟨Z3611,(R Z7097 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4969 u93 93),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1763,(R Z5514 u93 93),Z1763,Z1763⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6382 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3823,(R (R Z7486 u80 80) u116 116),Z3823,Z3823⟩⟩,⟨⟨Z935,(R (R Z5092 u20 20) u84 84),Z935,Z935⟩,⟨(R u7 Z1993 7),Z5758,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),(R Z6558 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4227,(R (R Z7764 u28 28) u116 116),Z4227,Z4227⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1277 121),(R Z5205 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2249,(R Z6064 u28 28),Z2249,Z2249⟩,⟨Z3420,Z6887,Z3420,Z3420⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4890 u76 76) u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5380 u90 90),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u121 Z2541 121),Z6248,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3665,(R Z7170 u116 116),Z3665,Z3665⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5017 u117 117),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u100 Z1846 100),(R Z5552 u93 93),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u63 Z2834 63),Z6424,(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨Z3866,(R Z7591 u28 28),Z3866,Z3866⟩⟩,⟨⟨Z1038,(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),Z1038,Z1038⟩,⟨(R (R Z2055 u8 8) u36 36),(R Z5793 u109 109),(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨(R u57 Z3033 57),(R Z6622 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4319,(R (R Z7846 u104 104) u116 116),Z4319,Z4319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4356 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1049,(R (R (R Z5119 u20 20) u84 84) u109 109),Z1049,Z1049⟩,⟨(R u57 Z2095 57),Z5800,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3058 121),Z6644,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4768 u76 76) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1364 u28 28),(R Z5225 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2261,Z6078,Z2261,Z2261⟩,⟨Z3428,Z6892,Z3428,Z3428⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z4905 u20 20) u84 84) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1614,(R (R Z5390 u90 90) u109 109),Z1614,Z1614⟩,⟨Z2560,Z6264,Z2560,Z2560⟩,⟨Z3677,Z7212,Z3677,Z3677⟩⟩,⟨⟨(R u71 Z746 71),(R Z5025 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R Z5563 u93 93) u109 109),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u63 Z2840 63),Z6440,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3882,(R Z7596 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4555,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1108,(R (R Z5150 u20 20) u84 84),Z1108,Z1108⟩,⟨Z2171,(R Z5863 u117 117),Z2171,Z2171⟩,⟨(R u126 Z3204 126),(R (R Z6684 u104 104) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z297,(R (R Z4797 u76 76) u90 90),Z297,Z297⟩,⟨Z1388,(R Z5303 u117 117),Z1388,Z1388⟩,⟨(R (R Z2319 u46 46) u61 61),Z6120,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3491,Z6953,Z3491,Z3491⟩⟩,⟨⟨(R Z544 u76 76),Z4924,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u65 Z1695 65),(R Z5422 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2623,(R Z6318 u80 80),Z2623,Z2623⟩,⟨Z3726,(R Z7283 u104 104),Z3726,Z3726⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z5060 u20 20) u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5603,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6488 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨(R Z4068 u93 93),(R (R Z7692 u28 28) u104 104),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4651,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1141 7),(R (R (R Z5169 u20 20) u84 84) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2210,Z5986,Z2210,Z2210⟩,⟨Z3328,Z6744,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z363 71),(R Z4852 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1458,(R (R Z5330 u90 90) u93 93),Z1458,Z1458⟩,⟨(R Z2423 u15 15),Z6160,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3548,(R Z7034 u116 116),Z3548,Z3548⟩⟩,⟨⟨Z606,(R (R Z4948 u90 90) u117 117),Z606,Z606⟩,⟨Z1743,Z5478,Z1743,Z1743⟩,⟨Z2667,Z6358,Z2667,Z2667⟩,⟨Z3776,(R (R Z7450 u28 28) u80 80),Z3776,Z3776⟩⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5079 u20 20) u84 84) u90 90),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1973 u104 104),Z5723,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2950 121),(R Z6534 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4150 u20 20) u84 84),(R Z7745 u28 28),(R (R Z4150 u20 20) u84 84),(R (R Z4150 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4746 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1223,(R (R Z5190 u20 20) u84 84),Z1223,Z1223⟩,⟨Z2236,Z6032,Z2236,Z2236⟩,⟨Z3378,(R (R Z6846 u28 28) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4872 u76 76) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1558,(R Z5364 u90 90),Z1558,Z1558⟩,⟨(R (R Z2480 u46 46) u64 64),Z6208,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3633,(R Z7133 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u30 Z655 30),(R Z4976 u93 93),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R (R Z1789 u3 3) u36 36),(R Z5532 u93 93),(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨(R u126 Z2816 126),Z6392,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3835,(R Z7512 u28 28),Z3835,Z3835⟩⟩,⟨⟨(R Z943 u3 3),(R (R Z5097 u20 20) u84 84),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u71 Z2018 71),Z5771,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6576,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R Z4259 u90 90) u93 93),(R Z7817 u116 116),(R (R Z4259 u90 90) u93 93),(R (R Z4259 u90 90) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4392 u93 93) u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z5123 u20 20) u84 84) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u121 Z2123 121),(R Z5818 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3071,(R Z6654 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R Z269 u8 8),(R Z4777 u76 76),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1370,(R Z5230 u93 93),Z1370,Z1370⟩,⟨(R u100 Z2270 100),Z6090,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3441,(R Z6896 u104 104),Z3441,Z3441⟩⟩,⟨⟨Z509,(R (R Z4910 u20 20) u84 84),Z509,Z509⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5397 u90 90),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6284,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3692,Z7234,Z3692,Z3692⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5032 u109 109) u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1871,(R (R Z5568 u93 93) u117 117),Z1871,Z1871⟩,⟨(R (R Z2872 u117 117) u127 127),Z6450,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R Z3976 u76 76),(R (R Z7625 u104 104) u116 116),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4595,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1115,(R (R Z5154 u20 20) u84 84),Z1115,Z1115⟩,⟨Z2183,Z5956,Z2183,Z2183⟩,⟨(R u63 Z3231 63),(R Z6694 u116 116),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15),(R (R Z4816 u76 76) u93 93),(R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15),(R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15)⟩,⟨Z1392,(R (R Z5313 u90 90) u93 93),Z1392,Z1392⟩,⟨(R u126 Z2388 126),(R Z6130 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3501,(R Z6980 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z550,Z4930,Z550,Z550⟩,⟨(R u65 Z1704 65),(R Z5426 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,(R (R Z6330 u80 80) u104 104),Z2652,Z2652⟩,⟨Z3735,Z7289,Z3735,Z3735⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5065 u20 20) u84 84) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1928,Z5614,Z1928,Z1928⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6500,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,⟨(R Z4107 u117 117),(R Z7728 u116 116),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4679 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1148 7),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2219,Z5996,Z2219,Z2219⟩,⟨Z3339,Z6760,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z389 1),(R Z4857 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5334 u90 90) u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R Z2449 u109 109),Z6168,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3570,Z7049,Z3570,Z3570⟩⟩,⟨⟨(R Z621 u15 15),Z4953,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u100 Z1750 100),Z5491,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6366,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,⟨Z3786,(R (R Z7466 u80 80) u116 116),Z3786,Z3786⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5083 u20 20) u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1977,Z5740,Z1977,Z1977⟩,⟨(R u121 Z2954 121),(R Z6544 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4167 u20 20) u84 84),(R Z7753 u28 28),(R (R Z4167 u20 20) u84 84),(R (R Z4167 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z164 u3 3) u8 8) u20 20) u36 36),(R (R (R Z4751 u20 20) u76 76) u84 84),(R (R (R (R Z164 u3 3) u8 8) u20 20) u36 36),(R (R (R (R Z164 u3 3) u8 8) u20 20) u36 36)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5197 u90 90),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2240,Z6046,Z2240,Z2240⟩,⟨Z3385,(R Z6874 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z453,(R (R Z4877 u76 76) u109 109),Z453,Z453⟩,⟨(R u63 Z1568 63),(R Z5371 u90 90),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6224,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3644,Z7148,Z3644,Z3644⟩⟩,⟨⟨(R u30 Z664 30),Z5005,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u100 Z1793 100),(R (R Z5538 u93 93) u117 117),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u63 Z2827 63),Z6404,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3858,(R (R Z7529 u28 28) u116 116),Z3858,Z3858⟩⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5104 u20 20) u84 84) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2023 71),Z5780,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),Z6592,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4276 u90 90),(R Z7826 u104 104),(R Z4276 u90 90),(R Z4276 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4403 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1079,(R (R (R Z5140 u20 20) u84 84) u109 109),Z1079,Z1079⟩,⟨Z2140,(R Z5825 u109 109),Z2140,Z2140⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6666 u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z288,(R (R Z4786 u76 76) u90 90),Z288,Z288⟩,⟨Z1375,Z5266,Z1375,Z1375⟩,⟨(R u100 Z2276 100),Z6100,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3447,Z6900,Z3447,Z3447⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R (R Z4914 u20 20) u84 84),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5409 u90 90),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R Z2607 u116 116),(R Z6294 u80 80),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3708,(R (R Z7255 u28 28) u116 116),Z3708,Z3708⟩⟩,⟨⟨Z777,Z5037,Z777,Z777⟩,⟨Z1888,(R Z5575 u93 93),Z1888,Z1888⟩,⟨(R (R Z2876 u87 87) u127 127),Z6460,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,⟨(R (R Z3995 u76 76) u93 93),(R Z7641 u116 116),(R (R Z3995 u76 76) u93 93),(R (R Z3995 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4624 u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1124 u94 94),(R (R Z5159 u20 20) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2188,Z5964,Z2188,Z2188⟩,⟨Z3317,(R Z6704 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5318 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2394 126),Z6140,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3517,(R Z6993 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z557,(R Z4939 u90 90),Z557,Z557⟩,⟨Z1729,(R Z5435 u109 109),Z1729,Z1729⟩,⟨Z2658,(R Z6338 u80 80),Z2658,Z2658⟩,⟨Z3754,(R Z7303 u80 80),Z3754,Z3754⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5627 u109 109),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z6514 u104 104),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,⟨(R (R Z4124 u20 20) u84 84),(R Z7732 u116 116),(R (R Z4124 u20 20) u84 84),(R (R Z4124 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1191,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1191,Z1191⟩,⟨Z2224,(R Z6010 u104 104),Z2224,Z2224⟩,⟨Z3353,(R (R Z6791 u80 80) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z415 65),(R Z4862 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5338 u90 90) u93 93),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6178,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3579,(R (R Z7072 u28 28) u80 80),Z3579,Z3579⟩⟩,⟨⟨(R Z646 u93 93),Z4963,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1755,(R Z5511 u93 93),Z1755,Z1755⟩,⟨(R (R Z2740 u54 54) u61 61),Z6374,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3805,(R (R (R Z7481 u80 80) u104 104) u116 116),Z3805,Z3805⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5088 u20 20) u84 84) u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1987 7),Z5750,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2958 121),(R (R Z6552 u28 28) u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4200 u93 93),(R (R Z7759 u28 28) u104 104),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4759 u20 20) u76 76) u84 84),Z194,Z194⟩,⟨(R u57 Z1244 57),(R Z5201 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2245,Z6058,Z2245,Z2245⟩,⟨Z3412,Z6884,Z3412,Z3412⟩⟩,⟨⟨Z462,(R (R Z4885 u76 76) u117 117),Z462,Z462⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5377 u90 90),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u57 Z2512 57),(R Z6236 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3651,(R Z7163 u104 104),Z3651,Z3651⟩⟩,⟨⟨Z696,Z5012,Z696,Z696⟩,⟨(R u100 Z1799 100),(R (R Z5547 u93 93) u117 117),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2831,(R Z6412 u28 28),Z2831,Z2831⟩,⟨Z3862,(R Z7588 u28 28),Z3862,Z3862⟩⟩,⟨⟨Z1027,(R (R (R Z5108 u20 20) u84 84) u93 93),Z1027,Z1027⟩,⟨(R (R Z2052 u8 8) u36 36),(R Z5790 u109 109),(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6604,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,⟨(R Z4307 u90 90),(R Z7842 u116 116),(R Z4307 u90 90),(R Z4307 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4415 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1088,(R (R Z5145 u20 20) u84 84),Z1088,Z1088⟩,⟨(R (R Z2159 u46 46) u58 58),Z5840,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),(R Z6676 u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z293,(R (R Z4792 u76 76) u90 90),Z293,Z293⟩,⟨Z1379,Z5283,Z1379,Z1379⟩,⟨(R Z2291 u76 76),(R Z6110 u80 80),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3472,(R (R Z6936 u28 28) u80 80),Z3472,Z3472⟩⟩,⟨⟨Z538,(R (R Z4918 u20 20) u84 84),Z538,Z538⟩,⟨(R u1 Z1672 1),(R Z5415 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2612 u116 116),(R Z6308 u80 80),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3715,(R Z7270 u116 116),Z3715,Z3715⟩⟩,⟨⟨(R (R Z783 u8 8) u15 15),Z5048,(R (R Z783 u8 8) u15 15),(R (R Z783 u8 8) u15 15)⟩,⟨Z1897,(R (R Z5581 u93 93) u117 117),Z1897,Z1897⟩,⟨Z2885,(R Z6476 u104 104),Z2885,Z2885⟩,⟨(R (R Z4035 u76 76) u117 117),(R Z7683 u116 116),(R (R Z4035 u76 76) u117 117),(R (R Z4035 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4636 u109 109) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1132 7),(R (R (R Z5165 u20 20) u84 84) u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2198,Z5974,Z2198,Z2198⟩,⟨Z3321,Z6713,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4830 u76 76) u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5323 u90 90) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u63 Z2407 63),(R Z6150 u104 104),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3524,(R Z6998 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4944 u90 90) u109 109),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1738 u36 36),Z5441,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R Z2662 u116 116),(R Z6348 u80 80),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3760,(R Z7408 u80 80),Z3760,Z3760⟩⟩,⟨⟨Z864,(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93),Z864,Z864⟩,⟨Z1960,(R Z5643 u117 117),Z1960,Z1960⟩,⟨(R u57 Z2946 57),Z6524,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4131 u20 20) u84 84),(R Z7738 u28 28),(R (R Z4131 u20 20) u84 84),(R (R Z4131 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4737 u76 76) u93 93),Z87,Z87⟩,⟨(R Z1206 u8 8),(R (R Z5184 u20 20) u84 84),(R Z1206 u8 8),(R Z1206 u8 8)⟩,⟨Z2230,(R Z6022 u116 116),Z2230,Z2230⟩,⟨Z3372,Z6825,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4868 u76 76) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,(R (R Z5344 u90 90) u109 109),Z1553,Z1553⟩,⟨Z2463,Z6192,Z2463,Z2463⟩,⟨Z3613,(R Z7105 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4970 u93 93),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1765,(R Z5515 u93 93),Z1765,Z1765⟩,⟨(R u126 Z2809 126),(R Z6384 u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3827,(R Z7487 u80 80),Z3827,Z3827⟩⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R (R Z5093 u20 20) u84 84),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨(R u7 Z1995 7),Z5759,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),(R Z6560 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4231,(R Z7765 u28 28),Z4231,Z4231⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u30 Z1305 30),(R Z5206 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2252,Z6068,Z2252,Z2252⟩,⟨Z3422,Z6888,Z3422,Z3422⟩⟩,⟨⟨(R Z488 u76 76),(R Z4891 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R Z5382 u90 90) u109 109),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u121 Z2542 121),Z6252,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3670,(R (R Z7192 u28 28) u80 80),Z3670,Z3670⟩⟩,⟨⟨(R Z703 u94 94),Z5018,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1848 100),(R (R Z5555 u93 93) u117 117),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2836 63),Z6428,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3868,(R (R Z7592 u28 28) u104 104),Z3868,Z3868⟩⟩,⟨⟨Z1041,(R (R (R Z5112 u20 20) u84 84) u93 93),Z1041,Z1041⟩,⟨(R (R Z2056 u8 8) u36 36),(R Z5794 u109 109),(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨(R u57 Z3034 57),Z6628,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4328,(R (R Z7848 u104 104) u116 116),Z4328,Z4328⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43761 ok43761)
