import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s29893 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 105560230330392) (lf 286725) (lf 286725)) (node (lf 6862972516324592599178) (lf 9150666030031676768320) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1679437) (lf 1103472079396962336) (lf 1679437) (lf 1679437)) (node (lf 1121531563521802424) (lf 6493974572352735019030) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1207006484530044932) (lf 8855247889082935050268) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 1532083) (lf 136353133035596) (lf 1532083) (lf 1532083)) (node (lf 48934106603545) (lf 1130525564072607792) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244369) (lf 8781650066171335786528) (lf 3244369) (lf 3244369))) (node (node (lf 10134634630) (lf 954857686116761644) (lf 10134634630) (lf 10134634630)) (node (lf 12684992669) (lf 14630600794) (lf 12684992669) (lf 12684992669)) (node (lf 15504023779) (lf 675614717875765256) (lf 15504023779) (lf 15504023779)) (node (lf 1080958477897957420) (lf 999906881764573252) (lf 1080958477897957420) (lf 1080958477897957420))) (node (node (lf 15235063971) (lf 119858847760436) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172896167502018) (lf 1130534357481406472) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1957999) (lf 828753600296828940) (lf 1957999) (lf 1957999)) (lf 116557561544788))) (node (node (node (lf 1597579) (lf 116554004594712) (lf 1597579) (lf 1597579)) (node (lf 97318390292621) (lf 109958277021768) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 1103475378200330276) (lf 14966972619) (lf 14966972619)) (node (lf 3293443) (lf 7453367393773962166294) (lf 3293443) (lf 3293443))) (node (node (lf 1433745) (lf 954848890023739420) (lf 1433745) (lf 1433745)) (node (lf 9002839869819446395028) (lf 1008922871877861460) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426767385) (lf 1130512370872401982) (lf 66526426767385) (lf 66526426767385)) (node (lf 3219847) (lf 1071946878650482724) (lf 3219847) (lf 3219847))) (node (node (lf 18143888236557) (lf 125355869110316) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691421857) (lf 126459138850916) (lf 106115691421857) (lf 106115691421857)) (node (lf 1099008066820260004) (lf 747672311913824264) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 1080962875944468532) (lf 130854232637544) (lf 1080962875944468532) (lf 1080962875944468532))) (node (node (lf 125906229436579) (lf 136351522422836) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035937878814244998) (lf 1103473178103300116) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584161841) (lf 909804097522712588) (lf 7584161841) (lf 7584161841)) (lf 1026943869671735392))) (node (node (node (lf 10000343173) (lf 14630469656) (lf 10000343173) (lf 10000343173)) (node (lf 11879702699) (lf 9150620998433449492552) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 1130507971215212582) (lf 5839167571) (lf 5839167571)) (node (lf 3293461) (lf 909818389160312858) (lf 3293461) (lf 3293461))) (node (node (lf 1812111379) (lf 125354795368476) (lf 1812111379) (lf 1812111379)) (node (lf 1107986675349635222) (lf 131955623329876) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 50033349713947) (lf 138001997692998) (lf 50033349713947) (lf 50033349713947)) (node (lf 126453166161944) (lf 909818391173873702) (lf 126453166161944) (lf 126453166161944))) (node (node (lf 270363) (lf 7822320306140008218676) (lf 270363) (lf 270363)) (node (lf 15235326147) (lf 136355548954736) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941351) (lf 882780300735184904) (lf 135805726941351) (lf 135805726941351)) (node (lf 918839886428602432) (lf 8191327257303536304202) (lf 918839886428602432) (lf 918839886428602432))) (node (node (lf 1368227) (lf 8486484160886587736122) (lf 1368227) (lf 1368227)) (node (lf 57730333745221) (lf 1103473178237517846) (lf 57730333745221) (lf 57730333745221)) (node (lf 2007267) (lf 7453205263087864905748) (lf 2007267) (lf 2007267)) (lf 16107266160))) (node (node (node (lf 1188989885655097348) (lf 868376) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 12953460911) (lf 119860458373196) (lf 12953460911) (lf 12953460911)) (node (lf 119311307530389) (lf 1130512369530224682) (lf 119311307530389) (lf 119311307530389)) (node (lf 3309873) (lf 7453232291282698944544) (lf 3309873) (lf 3309873))) (node (node (lf 83417800140907063963435012) (lf 8043618180232095678508) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 32438948806682) (lf 15435874390) (lf 32438948806682) (lf 32438948806682)) (node (lf 15034212558) (lf 6493920521460625080328) (lf 15034212558) (lf 15034212558)) (node (lf 1035913685531148316) (lf 8191327239711350259754) (lf 1035913685531148316) (lf 1035913685531148316))) (node (node (lf 10625756967207516209176) (lf 8486457135990288580660) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 97926681115943860034904068) (lf 134702523547656) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66528037642313) (lf 7969660049559096819724) (lf 66528037642313) (lf 66528037642313)) (lf 1035937874786959432)) (node (node (lf 12416589961) (lf 8486403099391829803072) (lf 12416589961) (lf 12416589961)) (node (lf 118760746287240) (lf 137999446966298) (lf 118760746287240) (lf 118760746287240)) (node (lf 2007253) (lf 882806691967041556) (lf 2007253) (lf 2007253)) (lf 94565113888792)))) (node (node (node (node (lf 1161964990027153412) (lf 954873077803057176) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 837765199679471754) (lf 8412634141893413404744) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5167947789) (lf 1103478676466827296) (lf 5167947789) (lf 5167947789)) (node (lf 2056429) (lf 828753600967917590) (lf 2056429) (lf 2056429))) (node (node (lf 112711552868493) (lf 105563585773596) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550824083) (lf 116555346788436) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882121) (lf 138001461477438) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277145) (lf 7453250307880231714852) (lf 3277145) (lf 3277145))) (node (node (lf 18143619768329) (lf 1035922479141011500) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953575611) (lf 1026943867457142880) (lf 12953575611) (lf 12953575611)) (node (lf 15504007331) (lf 972852292208508936) (lf 15504007331) (lf 15504007331)) (node (lf 900818890849321012) (lf 999907981276201030) (lf 900818890849321012) (lf 900818890849321012))) (node (node (lf 8338730055520019054755) (lf 8486529193584326639668) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172895966150788) (lf 1103473177566429196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132507192058063) (lf 7453250294686092181516) (lf 132507192058063) (lf 132507192058063)) (lf 123154362794070))) (node (node (node (lf 7158066364012550996100) (lf 116555346771992) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739125901) (lf 9150566955237920948296) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040845519) (lf 138001058660388) (lf 16040845519) (lf 16040845519)) (node (lf 3227913) (lf 891795196571336726) (lf 3227913) (lf 3227913))) (node (node (lf 1433735) (lf 1026906483659030556) (lf 1433735) (lf 1433735)) (node (lf 12819308695) (lf 8486529211176512684116) (lf 12819308695) (lf 12819308695)) (node (lf 123709622493385) (lf 134702925938750) (lf 123709622493385) (lf 123709622493385)) (node (lf 102263909990424) (lf 7453277330577507614758) (lf 102263909990424) (lf 102263909990424))) (node (node (lf 17594132414476) (lf 1116987273641803820) (lf 17594132414476) (lf 17594132414476)) (node (lf 106115557105825) (lf 9150666049822886068324) (lf 106115557105825) (lf 106115557105825)) (node (lf 1892455) (lf 7305703361494888349704) (lf 1892455) (lf 1892455)) (node (lf 900822189384204346) (lf 909831585313407038) (lf 900822189384204346) (lf 900822189384204346))) (node (node (lf 12148056197) (lf 8265042167208377647162) (lf 12148056197) (lf 12148056197)) (node (lf 4899528773) (lf 1103489670777962516) (lf 4899528773) (lf 4899528773)) (node (lf 132507124990128) (lf 7453160227091591118868) (lf 132507124990128) (lf 132507124990128)) (lf 1117015861950873696))) (node (node (node (lf 11074117765) (lf 15033171992) (lf 11074117765) (lf 11074117765)) (node (lf 11745452199) (lf 13422641224) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 1103492970520854566) (lf 14295916739) (lf 14295916739)) (node (lf 3162407) (lf 118759604551706) (lf 3162407) (lf 3162407))) (node (node (lf 12013723795) (lf 1080949679992946716) (lf 12013723795) (lf 12013723795)) (node (lf 1515701) (lf 14630469718) (lf 1515701) (lf 1515701)) (node (lf 122610245066955) (lf 134703731245130) (lf 122610245066955) (lf 122610245066955)) (node (lf 1138712) (lf 792726999885283370) (lf 1138712) (lf 1138712))) (node (node (lf 221207) (lf 8486403092794760036404) (lf 221207) (lf 221207)) (node (lf 14161633475) (lf 1103464381204840456) (lf 14161633475) (lf 14161633475)) (node (lf 1108012517094375590) (lf 909801898499457032) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 1035933476740448320) (lf 1071978764487688286) (lf 1035933476740448320) (lf 1035933476740448320))) (node (node (lf 1892519) (lf 9150593969139103825978) (lf 1892519) (lf 1892519)) (node (lf 5973286921) (lf 134702523662358) (lf 5973286921) (lf 5973286921)) (node (lf 2023651) (lf 6493992585651732906004) (lf 2023651) (lf 2023651)) (lf 900805692213133336))) (node (node (node (lf 9731907717) (lf 6641602571436743295004) (lf 9731907717) (lf 9731907717)) (node (lf 132504104607917) (lf 8486529206778466173004) (lf 132504104607917) (lf 132504104607917)) (node (lf 1098997070630109332) (lf 138000118644778) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3195205) (lf 909828290536620064) (lf 3195205) (lf 3195205))) (node (node (lf 117108525670547) (lf 9150449846254446313516) (lf 117108525670547) (lf 117108525670547)) (node (lf 1126004373065261226) (lf 1117024657037197398) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 6510338081) (lf 666607518621007880) (lf 6510338081) (lf 6510338081)) (node (lf 10470121500) (lf 101166881767472) (lf 10470121500) (lf 10470121500))) (node (node (lf 123708011454609) (lf 116560312827956) (lf 123708011454609) (lf 123708011454609)) (node (lf 117111747289283) (lf 1103489669972656136) (lf 117111747289283) (lf 117111747289283)) (node (lf 61030076604459) (lf 720652908340920332) (lf 61030076604459) (lf 61030076604459)) (lf 954875280517398604)) (node (node (lf 101166211170440) (lf 9150539929242110165056) (lf 101166211170440) (lf 101166211170440)) (node (lf 1486237360156401730) (lf 138000520839194) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 8121147479) (lf 999900282278887444) (lf 8121147479) (lf 8121147479)) (lf 954862082686615576)))) (node (node (node (node (lf 1335429) (lf 1026930672914726936) (lf 1335429) (lf 1335429)) (node (lf 24741897609229) (lf 954873077937373256) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871693) (lf 1103489671583268896) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941693) (lf 7453250300183650320406) (lf 1941693) (lf 1941693))) (node (node (lf 112711552966797) (lf 109961632350236) (lf 112711552966797) (lf 112711552966797)) (node (lf 3557179412) (lf 8265123246295321624660) (lf 3557179412) (lf 3557179412)) (node (lf 66526963769429) (lf 134703731900490) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309929) (lf 792723701350400036) (lf 3309929) (lf 3309929))) (node (node (lf 48930482233365) (lf 9150566939844758159404) (lf 48930482233365) (lf 48930482233365)) (node (lf 105565935583406) (lf 1080987063388291168) (lf 105565935583406) (lf 105565935583406)) (node (lf 57731139018789) (lf 7305631303900850290696) (lf 57731139018789) (lf 57731139018789)) (node (lf 981883684142137396) (lf 999910180299456586) (lf 981883684142137396) (lf 981883684142137396))) (node (node (lf 55528894275589) (lf 125356405981236) (lf 55528894275589) (lf 55528894275589)) (node (lf 1468220762355195970) (lf 1130500272888872972) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1080995317645164718) (lf 792710507210866700) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1106006))) (node (node (node (lf 2483101701) (lf 123151745466392) (lf 2483101701) (lf 2483101701)) (node (lf 103915460010125) (lf 123158724870216) (lf 103915460010125) (lf 103915460010125)) (node (lf 7584096333) (lf 134701181108260) (lf 7584096333) (lf 7584096333)) (node (lf 3178765) (lf 8191327228716233981974) (lf 3178765) (lf 3178765))) (node (node (lf 9731940489) (lf 8486484144393913319452) (lf 9731940489) (lf 9731940489)) (node (lf 12819259543) (lf 125358553464916) (lf 12819259543) (lf 12819259543)) (node (lf 1117015867454554312) (lf 1130514570298343492) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 112159514787864) (lf 909828290939273254) (lf 112159514787864) (lf 112159514787864))) (node (node (lf 103914654638229) (lf 136350985551916) (lf 103914654638229) (lf 103914654638229)) (node (lf 869299194036617376) (lf 1117019159479009382) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 61029808365639) (lf 909828288926007304) (lf 61029808365639) (lf 61029808365639)) (node (lf 981886982677020730) (lf 891820485338775620) (lf 981886982677020730) (lf 981886982677020730))) (node (node (lf 125906229502117) (lf 918836585679126586) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028807) (lf 134700107366420) (lf 7047028807) (lf 7047028807)) (node (lf 974931) (lf 891794094777647124) (lf 974931) (lf 974931)) (lf 1117018061242564708))) (node (node (node (lf 13221798021) (lf 1117018059967332376) (lf 13221798021) (lf 13221798021)) (node (lf 16040583343) (lf 954875276960628812) (lf 16040583343) (lf 16040583343)) (node (lf 981901281160872082) (lf 134701315325990) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3326247) (lf 972888576092618778) (lf 3326247) (lf 3326247))) (node (node (lf 29138736029715) (lf 136349911810076) (lf 29138736029715) (lf 29138736029715)) (node (lf 2039993) (lf 1080987063388209238) (lf 2039993) (lf 2039993)) (node (lf 1126021967331868874) (lf 1103512765085892696) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 864776899690758172) (lf 101166479114282) (lf 864776899690758172) (lf 864776899690758172))) (node (node (lf 778263) (lf 918833285802065972) (lf 778263) (lf 778263)) (node (lf 55530505150531) (lf 1130491476527284232) (lf 55530505150531) (lf 55530505150531)) (node (lf 66527500755045) (lf 1071931485487693832) (lf 66527500755045) (lf 66527500755045)) (lf 954873081225707592)) (node (node (lf 12416508069) (lf 8855473085556978401338) (lf 12416508069) (lf 12416508069)) (node (lf 110514274869385) (lf 1130514567211335702) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056403) (lf 828753600833699860) (lf 2056403) (lf 2056403)) (lf 1080949679992307736))) (node (node (node (lf 1155211) (lf 774704904928591900) (lf 1155211) (lf 1155211)) (node (lf 16174686353) (lf 125358016593996) (lf 16174686353) (lf 16174686353)) (node (lf 52232775721031) (lf 1130507971886301232) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162439) (lf 7453340377673756033056) (lf 3162439) (lf 3162439))) (node (node (lf 117110136348821) (lf 109962706092076) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685107381) (lf 123159932829786) (lf 12685107381) (lf 12685107381)) (node (lf 123709958062240) (lf 6124994647185017716744) (lf 123709958062240) (lf 123709958062240)) (node (lf 900814492802809900) (lf 8191327243009885143088) (lf 900814492802809900) (lf 900814492802809900))) (node (node (lf 123158188531856) (lf 1035926877187522612) (lf 123158188531856) (lf 123158188531856)) (node (lf 125907840344261) (lf 1103492968507588616) (lf 125907840344261) (lf 125907840344261)) (node (lf 58830449360938) (lf 972854491231764492) (lf 58830449360938) (lf 58830449360938)) (lf 112159515033676)) (node (node (lf 58827831877675) (lf 119859653066816) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410416455883) (lf 138001863180314) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023655) (lf 855765300040679444) (lf 2023655) (lf 2023655)) (lf 1035926877187244056)))) (node (node (node (node (lf 1335431) (lf 112155958018072) (lf 1335431) (lf 1335431)) (node (lf 24741830492172) (lf 116561655005256) (lf 24741830492172) (lf 24741830492172)) (node (lf 129756131049612) (lf 134700912672800) (lf 129756131049612) (lf 129756131049612)) (node (lf 3195139) (lf 972878684648833046) (lf 3195139) (lf 3195139))) (node (node (lf 7527046286980976582794) (lf 918820093004709916) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101716973625493) (lf 9150566961834990714964) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426865689) (lf 138003608961118) (lf 66526426865689) (lf 66526426865689)) (node (lf 3309935) (lf 101166076461092) (lf 3309935) (lf 3309935))) (node (node (lf 50031738724379) (lf 123156845821996) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362584096) (lf 131956428636256) (lf 4362584096) (lf 4362584096)) (node (lf 57181383196708) (lf 738665112659066888) (lf 57181383196708) (lf 57181383196708)) (node (lf 1026919680415924276) (lf 118759604682840) (lf 1026919680415924276) (lf 1026919680415924276))) (node (node (lf 11611185315) (lf 1116991671688314932) (lf 11611185315) (lf 11611185315)) (node (lf 127007083520195) (lf 1130514566540247052) (lf 127007083520195) (lf 127007083520195)) (node (lf 1974385) (lf 999900281742016524) (lf 1974385) (lf 1974385)) (lf 1035947770391609434))) (node (node (node (lf 4630618117) (lf 136347495612440) (lf 4630618117) (lf 4630618117)) (node (lf 8707655931444491223180) (lf 9150611991234194735176) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 184725470445644) (lf 1130500274633703462) (lf 184725470445644) (lf 184725470445644)) (node (lf 3326221) (lf 909815090625380378) (lf 3326221) (lf 3326221))) (node (node (lf 11879456905) (lf 9150593952646429409308) (lf 11879456905) (lf 11879456905)) (node (lf 16577257623) (lf 1080980466318524500) (lf 16577257623) (lf 16577257623)) (node (lf 136354476007624) (lf 1103500669249847366) (lf 136354476007624) (lf 136354476007624)) (node (lf 119856096296984) (lf 1071957877524906022) (lf 119856096296984) (lf 119856096296984))) (node (node (lf 103364831715476) (lf 9150422829054728552500) (lf 103364831715476) (lf 103364831715476)) (node (lf 5033746499) (lf 136354877866086) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 7453340364479616499720) (lf 61029808136231) (lf 61029808136231)) (node (lf 102263910383674) (lf 1071964470836527172) (lf 102263910383674) (lf 102263910383674))) (node (node (lf 1368103) (lf 9150539925943575281722) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 137998775828502) (lf 57729259986953) (lf 57729259986953)) (node (lf 679987) (lf 1071938082556821524) (lf 679987) (lf 679987)) (lf 131950724382826))) (node (node (node (lf 1368199) (lf 1117019159478976536) (lf 1368199) (lf 1368199)) (node (lf 167133284016172) (lf 116561923440716) (lf 167133284016172) (lf 167133284016172)) (node (lf 48384216547348) (lf 1130500274902138922) (lf 48384216547348) (lf 48384216547348)) (node (lf 3309867) (lf 122052770775066) (lf 3309867) (lf 3309867))) (node (node (lf 46731190542357) (lf 810742498040643628) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711688377) (lf 1117018059967332438) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195727) (lf 7231754255613330292744) (lf 123710025195727) (lf 123710025195727)) (node (lf 85771235803164) (lf 7969876238833885413418) (lf 85771235803164) (lf 85771235803164))) (node (node (lf 35736342732825) (lf 954862082821095476) (lf 35736342732825) (lf 35736342732825)) (node (lf 55531042086981) (lf 1103475376321282056) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500755017) (lf 828743704692031500) (lf 66527500755017) (lf 66527500755017)) (lf 981894678989979720)) (node (node (lf 12416508041) (lf 12483117114) (lf 12416508041) (lf 12416508041)) (node (lf 972888033719779464) (lf 137998776467478) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1728691) (lf 828759098391920660) (lf 1728691) (lf 1728691)) (lf 954857684640038936))) (node (node (node (lf 42333143932933) (lf 810733700605444124) (lf 42333143932933) (lf 42333143932933)) (node (lf 1482931) (lf 1117004865827848268) (lf 1482931) (lf 1482931)) (node (lf 1777753) (lf 1103492971191943216) (lf 1777753) (lf 1777753)) (node (lf 3162443) (lf 909815092638990368) (lf 3162443) (lf 3162443))) (node (node (lf 954862087519248530) (lf 112161729380396) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12953559213) (lf 8855473103149164445786) (lf 12953559213) (lf 12953559213)) (node (lf 1859683) (lf 7305586267904576503816) (lf 1859683) (lf 1859683)) (node (lf 1008900883859898412) (lf 972881985465417790) (lf 1008900883859898412) (lf 1008900883859898412))) (node (node (lf 2886000675) (lf 12080300084) (lf 2886000675) (lf 2886000675)) (node (lf 125908377247941) (lf 1130525561388253192) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676941) (lf 7969714092754625363980) (lf 15906676941) (lf 15906676941)) (lf 116557292945492)) (node (node (lf 1342130966965346338) (lf 9150620994035402981440) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 927853687049044106) (lf 138003608223770) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121139288) (lf 909808495569223700) (lf 8121139288) (lf 8121139288)) (lf 12080021528))))) (node (node (node (node (node (lf 548869) (lf 1116998268757737496) (lf 548869) (lf 548869)) (node (lf 783720904639398026) (lf 131954281152576) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5167996997) (lf 1103473178908606496) (lf 5167996997) (lf 5167996997)) (node (lf 136905573990584) (lf 828750302432985110) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1207006484530167821) (lf 9150395794262824747036) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1466531) (lf 1008922871206690900) (lf 1466531) (lf 1466531)) (node (lf 53332287348809) (lf 134701986414640) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293521) (lf 828753601907441700) (lf 3293521) (lf 3293521))) (node (node (lf 18143619768341) (lf 8855392013067104190508) (lf 18143619768341) (lf 18143619768341)) (node (lf 7084401006900703232156) (lf 9150666044325327929434) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15369789635) (lf 101164196773896) (lf 15369789635) (lf 15369789635)) (node (lf 1116987274916986924) (lf 107764488405060) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 11476983971) (lf 1008905279691817012) (lf 11476983971) (lf 11476983971)) (node (lf 7822338331541218279556) (lf 137998104739852) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129856929895) (lf 7453232280287582666764) (lf 62129856929895) (lf 62129856929895)) (lf 1080980468130512980))) (node (node (node (lf 1335443) (lf 1008922871206674456) (lf 1335443) (lf 1335443)) (node (lf 103915460059301) (lf 1117002666804428872) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040714443) (lf 1130496975964553252) (lf 16040714443) (lf 16040714443)) (node (lf 3318163) (lf 7453376400973216923670) (lf 3318163) (lf 3318163))) (node (node (lf 1695889) (lf 8855392004271011168284) (lf 1695889) (lf 1695889)) (node (lf 9002857884217955877012) (lf 8855446078252865290324) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103971162662587912732344344) (lf 1103492972131467326) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 85771235328024) (lf 828755801064947750) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 15944730714125) (lf 8855473077860397006892) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389105) (lf 1080989262411546724) (lf 106115691389105) (lf 106115691389105)) (node (lf 1099004218327990436) (lf 7453250292487068925960) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 1116991672963498036) (lf 891817186803892286) (lf 1116991672963498036) (lf 1116991672963498036))) (node (node (lf 12148121765) (lf 7527172404258653405242) (lf 12148121765) (lf 12148121765)) (node (lf 1035941177416278150) (lf 1103478675661520916) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 62129789796400) (lf 1071933684510949388) (lf 62129789796400) (lf 62129789796400)) (lf 123154362876000))) (node (node (node (lf 11074084997) (lf 1026943867054456856) (lf 11074084997) (lf 11074084997)) (node (lf 11879702695) (lf 126457259802696) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 1103489671985922086) (lf 6107603027) (lf 6107603027)) (node (lf 3326229) (lf 909820588183601178) (lf 3326229) (lf 3326229))) (node (node (lf 10134659219) (lf 1035913683316555804) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974287171734) (lf 136353669906516) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 51683154083914) (lf 1103512763877933126) (lf 51683154083914) (lf 51683154083914)) (node (lf 9329000472) (lf 828759099868315690) (lf 9329000472) (lf 9329000472))) (node (node (lf 270359) (lf 900818887292551220) (lf 270359) (lf 270359)) (node (lf 13624729795) (lf 1103458883646619656) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720846534) (lf 7969885227341442498568) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 954868683447631936) (lf 999917871512141912) (lf 954868683447631936) (lf 954868683447631936))) (node (node (lf 15503515811) (lf 981886980462428218) (lf 15503515811) (lf 15503515811)) (node (lf 48933166948361) (lf 1130494776001740822) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007251) (lf 7969714097152671875092) (lf 2007251) (lf 2007251)) (lf 16644104312))) (node (node (node (lf 145140366778372) (lf 1117024657037197336) (lf 145140366778372) (lf 145140366778372)) (node (lf 16174686383) (lf 1008918473831350348) (lf 16174686383) (lf 16174686383)) (node (lf 117112149942421) (lf 1130514568553513002) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326257) (lf 7453250305681208459296) (lf 3326257) (lf 3326257))) (node (node (lf 83418980732527781374738436) (lf 837764095804915756) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105016045559979) (lf 131948912394326) (lf 105016045559979) (lf 105016045559979)) (node (lf 14967062734) (lf 828743704423596040) (lf 14967062734) (lf 14967062734)) (node (lf 85771235967004) (lf 1071950177185366058) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 106113677893777) (lf 954862084163272756) (lf 106113677893777) (lf 106113677893777)) (node (lf 112713432342723) (lf 138001058430984) (lf 112713432342723) (lf 112713432342723)) (node (lf 13282160193960349040712) (lf 8781316788803793485836) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 109960223342664)) (node (node (lf 828759099600830600) (lf 109964048269376) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1663051) (lf 137999715434522) (lf 1663051) (lf 1663051)) (node (lf 2007221) (lf 891813891221798932) (lf 2007221) (lf 2007221)) (lf 1116987273641295896)))) (node (node (node (node (lf 1106053) (lf 109956934729752) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 8855355999663247949896) (lf 1417261) (lf 1417261)) (node (lf 42336164282380) (lf 134702523744288) (lf 42336164282380) (lf 42336164282380)) (node (lf 2056381) (lf 7453232285785140805654) (lf 2056381) (lf 2056381))) (node (node (lf 95118293049477) (lf 900805693153017884) (lf 95118293049477) (lf 95118293049477)) (node (lf 1482805) (lf 1080980466318360660) (lf 1482805) (lf 1482805)) (node (lf 48934106505241) (lf 134703329247300) (lf 48934106505241) (lf 48934106505241)) (node (lf 3342681) (lf 7969759141945038684196) (lf 3342681) (lf 3342681))) (node (node (lf 48930482233367) (lf 94565114232876) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115691405487) (lf 9150612004428334268512) (lf 106115691405487) (lf 106115691405487)) (node (lf 1035953273856082082) (lf 999873890375385096) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 918833289358835764) (lf 108864000032838) (lf 918833289358835764) (lf 918833289358835764))) (node (node (lf 1351717) (lf 1026919678201331764) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167501956) (lf 1103475376589717516) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 132507192058031) (lf 7969759128750899150860) (lf 132507192058031) (lf 132507192058031)) (lf 123154631229526))) (node (node (node (lf 1089541) (lf 1080980466318344216) (lf 1089541) (lf 1089541)) (node (lf 97318390243469) (lf 119860189937736) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071978770998051014) (lf 1103486373316771876) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3260681) (lf 7969903249436533407766) (lf 3260681) (lf 3260681))) (node (node (lf 1695879) (lf 85769021210652) (lf 1695879) (lf 1695879)) (node (lf 12416508055) (lf 1026937270387376212) (lf 12416508055) (lf 12416508055)) (node (lf 136904298930389) (lf 138001460822078) (lf 136904298930389) (lf 136904298930389)) (node (lf 105562444922904) (lf 855785095410728998) (lf 105562444922904) (lf 105562444922904))) (node (node (lf 15944663597068) (lf 11543593004) (lf 15944663597068) (lf 15944663597068)) (node (lf 106115288670369) (lf 131956697071716) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029942616135) (lf 7453277314084833198088) (lf 61029942616135) (lf 61029942616135)) (node (lf 918836587893719098) (lf 8191327250706466537534) (lf 918836587893719098) (lf 918836587893719098))) (node (node (lf 15369412773) (lf 8486403096093294919738) (lf 15369412773) (lf 15369412773)) (node (lf 57729259987013) (lf 1103490770289606676) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175186096) (lf 7969669061156398088212) (lf 16175186096) (lf 16175186096)) (lf 15033524320))) (node (node (node (lf 13221601413) (lf 1035953265466703896) (lf 13221601413) (lf 13221601413)) (node (lf 12819226795) (lf 9150666034429723279432) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 1130514568285077542) (lf 14295916691) (lf 14295916691)) (node (lf 3211559) (lf 122058139484186) (lf 3211559) (lf 3211559))) (node (node (lf 14161207443) (lf 1116978477548781596) (lf 14161207443) (lf 14161207443)) (node (lf 16711622837) (lf 1026943867054456918) (lf 16711622837) (lf 16711622837)) (node (lf 137453853434066) (lf 138002266128458) (lf 137453853434066) (lf 137453853434066)) (node (lf 774704907143184412) (lf 909828291207708714) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 516123) (lf 9150485879449511854132) (lf 516123) (lf 516123)) (node (lf 15235375299) (lf 134699301421064) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720617126) (lf 972852293282758664) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 105562445267008)) (node (node (lf 15503515811) (lf 9150611983537613340730) (lf 15503515811) (lf 15503515811)) (node (lf 7047028745) (lf 138001058545686) (lf 7047028745) (lf 7047028745)) (node (lf 2023635) (lf 828752501322055700) (lf 2023635) (lf 2023635)) (lf 918820090991050776))) (node (node (node (lf 13490004101) (lf 7527046286976412385308) (lf 13490004101) (lf 13490004101)) (node (lf 132503030833297) (lf 1026932872340865100) (lf 132503030833297) (lf 132503030833297)) (node (lf 9002984002601856041108) (lf 134702523875376) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227973) (lf 972878685319921696) (lf 3227973) (lf 3227973))) (node (node (lf 117110136283283) (lf 105564659515436) (lf 117110136283283) (lf 117110136283283)) (node (lf 1126003273486450858) (lf 16107044950) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 53332622901280) (lf 675614712641273864) (lf 53332622901280) (lf 53332622901280)) (node (lf 810742500255236140) (lf 1071957878195994672) (lf 810742500255236140) (lf 810742500255236140))) (node (node (lf 105563922071696) (lf 981883680853770292) (lf 105563922071696) (lf 105563922071696)) (node (lf 125907840311491) (lf 1130511267736879112) (lf 125907840311491) (lf 125907840311491)) (node (lf 60480320979018) (lf 765688905285713932) (lf 60480320979018) (lf 60480320979018)) (lf 981896878281670732)) (node (node (lf 101166882275464) (lf 116561118134336) (lf 101166882275464) (lf 101166882275464)) (node (lf 1486246156249423938) (lf 16443179034) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 7986798679) (lf 101165002719252) (lf 7986798679) (lf 7986798679)) (lf 98961818288152)))) (node (node (node (node (lf 1597573) (lf 1035937872303685656) (lf 1597573) (lf 1597573)) (node (lf 26941055082509) (lf 8265096218100487585864) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 1103490771094913056) (lf 130305886822541) (lf 130305886822541)) (node (lf 137455329968316) (lf 8781415873493153955862) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 6346382602072256233604) (lf 7822338307344378200092) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 29140413874196) (lf 8486484175180238897236) (lf 29140413874196) (lf 29140413874196)) (node (lf 53332287332377) (lf 138002266783818) (lf 53332287332377) (lf 53332287332377)) (node (lf 3342697) (lf 909828290805055524) (lf 3342697) (lf 3342697))) (node (node (lf 48929945329673) (lf 119858310889516) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581121) (lf 1117015860944126048) (lf 1581121) (lf 1581121)) (node (lf 57181383442500) (lf 7453205256490795139080) (lf 57181383442500) (lf 57181383442500)) (node (lf 1008905281637974068) (lf 111063023288394) (lf 1008905281637974068) (lf 1008905281637974068))) (node (node (lf 10773132750418740527108) (lf 8855473082258443518004) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1468229558448218178) (lf 1130507969470382092) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 131957436039342) (lf 882806691430170636) (lf 131957436039342) (lf 131957436039342)) (lf 1138774))) (node (node (node (lf 4630585349) (lf 125351037157400) (lf 4630585349) (lf 4630585349)) (node (lf 130303739076749) (lf 8486529204579442917448) (lf 130303739076749) (lf 130303739076749)) (node (lf 7584096329) (lf 137999715991588) (lf 7584096329) (lf 7584096329)) (node (lf 3195149) (lf 1071939182069088278) (lf 3195149) (lf 3195149))) (node (node (lf 10805715085) (lf 981870487788011548) (lf 10805715085) (lf 10805715085)) (node (lf 12819161239) (lf 8855473099850629562452) (lf 12819161239) (lf 12819161239)) (node (lf 123159866671304) (lf 1103500669115629636) (lf 123159866671304) (lf 123159866671304)) (node (lf 116557561364504) (lf 972878685722574886) (lf 116557561364504) (lf 116557561364504))) (node (node (lf 103914654638221) (lf 837768492509249588) (lf 103914654638221) (lf 103914654638221)) (node (lf 869298094524989600) (lf 15435907174) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 61029808365607) (lf 972878683709308936) (lf 61029808365607) (lf 61029808365607)) (node (lf 1008908580441292858) (lf 909834883848290372) (lf 1008908580441292858) (lf 1008908580441292858))) (node (node (lf 125905692565637) (lf 9150503897146556252218) (lf 125905692565637) (lf 125905692565637)) (node (lf 4899528713) (lf 137998642249748) (lf 4899528713) (lf 4899528713)) (node (lf 974899) (lf 909808493555564564) (lf 974899) (lf 974899)) (lf 15301959780))) (node (node (node (lf 7231862348606289805445) (lf 15301640216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1450033) (lf 954875278302806092) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 137999850209318) (lf 1744981) (lf 1744981)) (node (lf 3162411) (lf 999910174259494938) (lf 3162411) (lf 3162411))) (node (node (lf 46730922074131) (lf 7527082324569524437036) (lf 46730922074131) (lf 46730922074131)) (node (lf 12953526453) (lf 1117015860944044118) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 134705073422430) (lf 1826911) (lf 1826911)) (node (lf 900805696709787676) (lf 1071957877793341482) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 778303) (lf 918833287144243252) (lf 778303) (lf 778303)) (node (lf 46734412161093) (lf 1103472077786349576) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273498697) (lf 5534689831825006821388) (lf 57731273498697) (lf 57731273498697)) (lf 954873081494143048)) (node (node (lf 11208532105) (lf 126456320278586) (lf 11208532105) (lf 11208532105)) (node (lf 119310502125705) (lf 1103500666028621846) (lf 119310502125705) (lf 119310502125705)) (node (lf 2056371) (lf 7453232284685629177876) (lf 2056371) (lf 2056371)) (lf 1116978477548142616))) (node (node (node (lf 1400971) (lf 9150359765465805717532) (lf 1400971) (lf 1400971)) (node (lf 8855301943827497320592) (lf 8855473095452583051340) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232641470487) (lf 1103489672657010736) (lf 52232641470487) (lf 52232641470487)) (node (lf 3211591) (lf 7453376406470775062560) (lf 3211591) (lf 3211591))) (node (node (lf 117110136283269) (lf 8265060173910305767468) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685107373) (lf 9150612001129799385178) (lf 12685107373) (lf 12685107373)) (node (lf 15101313184) (lf 6272568599774962565128) (lf 15101313184) (lf 15101313184)) (node (lf 954857688331354156) (lf 999895881279586352) (lf 954857688331354156) (lf 954857688331354156))) (node (node (lf 1335331) (lf 98963160743988) (lf 1335331) (lf 1335331)) (node (lf 125908377215173) (lf 1130514566271811592) (lf 125908377215173) (lf 125908377215173)) (node (lf 16175177957) (lf 6272613637970259607564) (lf 16175177957) (lf 16175177957)) (lf 1080976070084001868)) (node (node (lf 1342104577746755618) (lf 9150593972437638709312) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 120410282221763) (lf 138001997414426) (lf 120410282221763) (lf 120410282221763)) (node (lf 2039929) (lf 7453367392674450538516) (lf 2039929) (lf 2039929)) (lf 98963160465432)))) (node (node (node (node (lf 1597575) (lf 1035940071326973976) (lf 1597575) (lf 1597575)) (node (lf 26391299260428) (lf 1008916274136924232) (lf 26391299260428) (lf 26391299260428)) (node (lf 1062962225558880396) (lf 137999447556128) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3219847) (lf 999900282413105174) (lf 3219847) (lf 3219847))) (node (node (lf 7527046286980775231620) (lf 9150503880653881835548) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915996881045) (lf 119860995244116) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526963769417) (lf 16443179112) (lf 66526963769417) (lf 66526963769417)) (node (lf 3342703) (lf 1071957877390688292) (lf 3342703) (lf 3342703))) (node (node (lf 6107389979) (lf 8486529189186280128556) (lf 6107389979) (lf 6107389979)) (node (lf 35738289045536) (lf 136354475212896) (lf 35738289045536) (lf 35738289045536)) (node (lf 125909316706469) (lf 828753600028393480) (lf 125909316706469) (lf 125909316706469)) (node (lf 1035926879670681652) (lf 1071975470918910040) (lf 1035926879670681652) (lf 1035926879670681652))) (node (node (lf 12148056227) (lf 12080463924) (lf 12148056227) (lf 12148056227)) (node (lf 127007486189767) (lf 134699570495500) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584211049) (lf 101164465848332) (lf 7584211049) (lf 7584211049)) (lf 119856096428122))) (node (node (node (lf 4630683653) (lf 704536) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488486540) (lf 125357748158536) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 184725470445640) (lf 134702523793446) (lf 184725470445640) (lf 184725470445640)) (node (lf 3195157) (lf 972865486348091418) (lf 3195157) (lf 3195157))) (node (node (lf 11879587985) (lf 123155772080156) (lf 11879587985) (lf 11879587985)) (node (lf 855785096216887446) (lf 1117009263874359380) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1117015867454554312) (lf 1103503967784779846) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 123154362794008) (lf 7453340380972290916390) (lf 123154362794008) (lf 123154362794008))) (node (node (lf 103364831715468) (lf 9150449850652492824628) (lf 103364831715468) (lf 103364831715468)) (node (lf 13356277955) (lf 1117024657037197418) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526599) (lf 7305793433487435923464) (lf 131407143526599) (lf 131407143526599)) (node (lf 1080966174479351866) (lf 8191327255104513048646) (lf 1080966174479351866) (lf 1080966174479351866))) (node (node (lf 19730325538) (lf 1008908577555529786) (lf 19730325538) (lf 19730325538)) (node (lf 5973286981) (lf 1103469879702585366) (lf 5973286981) (lf 5973286981)) (node (lf 64877763379250) (lf 6272613642368306118676) (lf 64877763379250) (lf 64877763379250)) (lf 136348770959466))) (node (node (node (lf 1630343) (lf 15435874328) (lf 1630343) (lf 1630343)) (node (lf 167133284139057) (lf 1035940071327055948) (lf 167133284139057) (lf 167133284139057)) (node (lf 46734747664404) (lf 138001058709546) (lf 46734747664404) (lf 46734747664404)) (node (lf 3178801) (lf 130849266532378) (lf 3178801) (lf 3178801))) (node (node (lf 29138736029701) (lf 9150395803058917769260) (lf 29138736029701) (lf 29138736029701)) (node (lf 1531963) (lf 15301640278) (lf 1531963) (lf 1531963)) (node (lf 123160269373646) (lf 7453115184498247565320) (lf 123160269373646) (lf 123160269373646)) (node (lf 981870490002604060) (lf 7453376411968333201450) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 53328528777241) (lf 8043735278220454035508) (lf 53328528777241) (lf 53328528777241)) (node (lf 97926090784102505085681668) (lf 1130496974085505032) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66528037642341) (lf 7010429357724455305228) (lf 66528037642341) (lf 66528037642341)) (lf 981894679258415176)) (node (node (lf 12416589989) (lf 9150666026733141884986) (lf 12416589989) (lf 12416589989)) (node (lf 110514207752328) (lf 1103512760656707606) (lf 110514207752328) (lf 110514207752328)) (node (lf 9224480056518695862450) (lf 7453277320681902964756) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 94563771711512))) (node (node (node (lf 42334217805837) (lf 8412526031313100505116) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550840499) (lf 13691076684) (lf 12550840499) (lf 12550840499)) (node (lf 53332287348821) (lf 1130514568956166192) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195211) (lf 8781559994178788212768) (lf 3195211) (lf 3195211))) (node (node (lf 954862087049461892) (lf 954857684774584364) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953559197) (lf 126458467762266) (lf 12953559197) (lf 12953559197)) (node (lf 6913040483) (lf 7453160220494521352200) (lf 6913040483) (lf 6913040483)) (node (lf 1026915282369413164) (lf 104465953521726) (lf 1026915282369413164) (lf 1026915282369413164))) (node (node (lf 11208532131) (lf 8412697181293080428596) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289221) (lf 134699302060040) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676909) (lf 7453223273088327909388) (lf 15906676909) (lf 15906676909)) (lf 116557561380948)) (node (node (lf 102816082665643) (lf 126456722931776) (lf 102816082665643) (lf 102816082665643)) (node (lf 981897982156300426) (lf 16442523674) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 8121024600) (lf 972858890352525332) (lf 8121024600) (lf 8121024600)) (lf 1035930175722176536))))) (node (node (node (node (node (lf 548883) (lf 12885426200) (lf 548883) (lf 548883)) (node (lf 837765199746654346) (lf 136352327729216) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5167996941) (lf 1130494776672829472) (lf 5167996941) (lf 5167996941)) (node (lf 2056411) (lf 7453205264187376533526) (lf 2056411) (lf 2056411))) (node (node (lf 95118293082253) (lf 98966515908636) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466515) (lf 1026937269984608340) (lf 1466515) (lf 1466515)) (node (lf 66526963769431) (lf 138000521297968) (lf 66526963769431) (lf 66526963769431)) (node (lf 3342673) (lf 7453232293481722200100) (lf 3342673) (lf 3342673))) (node (node (lf 13745439023113) (lf 9150539918246993887276) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564735) (lf 131956025983066) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 855758700152045576) (lf 15369789603) (lf 15369789603)) (node (lf 837768496066019380) (lf 1071964475802632260) (lf 837768496066019380) (lf 837768496066019380))) (node (node (lf 12013887651) (lf 9150593965840568942644) (lf 12013887651) (lf 12013887651)) (node (lf 8412634141899923931268) (lf 1130491476795719692) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1648379043718709350) (lf 828755799320117260) (lf 1648379043718709350) (lf 1648379043718709350)) (lf 1117009265149542484))) (node (node (node (lf 1597587) (lf 1026937269984591896) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 13422477384) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 1103478676735262756) (lf 14966972615) (lf 14966972615)) (node (lf 3178761) (lf 7969885235038023893014) (lf 3178761) (lf 3178761))) (node (node (lf 1433739) (lf 9150539909450900865052) (lf 1433739) (lf 1433739)) (node (lf 9002857885867424645268) (lf 9150593983432754987092) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103972048137830297584074776) (lf 1130514569895690302) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 94567328481304) (lf 7453250308979743342630) (lf 94567328481304) (lf 94567328481304))) (node (node (lf 18143888187405) (lf 9150620983040286703660) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389089) (lf 1117018059967381604) (lf 106115691389089) (lf 106115691389089)) (node (lf 9003074083391570215076) (lf 8781415865796572561416) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 12080734260) (lf 7969903271426765963326) (lf 12080734260) (lf 12080734260))) (node (node (lf 11611185285) (lf 7822320309438543102010) (lf 11611185285) (lf 11611185285)) (node (lf 1035941177349128326) (lf 134702523645972) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175186156) (lf 6493929535256949604372) (lf 16175186156) (lf 16175186156)) (lf 123154631311456))) (node (node (node (lf 13221568645) (lf 1035951066443415576) (lf 13221568645) (lf 13221568645)) (node (lf 12819243183) (lf 1080973869248757832) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 1103490771497566246) (lf 6107619411) (lf 6107619411)) (node (lf 3244321) (lf 909823886718533658) (lf 3244321) (lf 3244321))) (node (node (lf 12013707411) (lf 9150620974244193681436) (lf 12013707411) (lf 12013707411)) (node (lf 1107989973884518550) (lf 1008926169741606998) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 51683154083866) (lf 1130534361642156102) (lf 51683154083866) (lf 51683154083866)) (node (lf 131950724382744) (lf 7453277332776530870314) (lf 131950724382744) (lf 131950724382744))) (node (node (lf 516129) (lf 8043681235024925491252) (lf 516129) (lf 516129)) (node (lf 14161600707) (lf 1130480481410842632) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365720846502) (lf 8191246156226359771144) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 981890281211904064) (lf 8781650096957661364312) (lf 981890281211904064) (lf 981890281211904064))) (node (node (lf 1433767) (lf 9150566947541339553850) (lf 1433767) (lf 1433767)) (node (lf 57729259970569) (lf 1130496975025029142) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007219) (lf 8191075026037589147668) (lf 2007219) (lf 2007219)) (lf 16644137080))) (node (node (node (lf 1188989885655097348) (lf 16107044888) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 12953460909) (lf 9150593979034708475980) (lf 12953460909) (lf 12953460909)) (node (lf 119311307415701) (lf 1130525563669954602) (lf 119311307415701) (lf 119311307415701)) (node (lf 3350935) (lf 8781415878990712094752) (lf 3350935) (lf 3350935))) (node (node (lf 83418980840614172431630340) (lf 9150422824656682041388) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224227824150620029098) (lf 136347495776342) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 7305577260705321746440) (lf 1843297) (lf 1843297)) (node (lf 1080949681804935196) (lf 909828291610361904) (lf 1080949681804935196) (lf 1080949681804935196))) (node (node (lf 123705863938193) (lf 8855392017465150701620) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111478853827) (lf 1103486371437723656) (lf 117111478853827) (lf 117111478853827)) (node (lf 13282196226605860044872) (lf 7231799293808627335180) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 1117002667811340360)) (node (node (lf 101166882275492) (lf 9150503900445091135552) (lf 101166882275492) (lf 101166882275492)) (node (lf 50032947060803) (lf 137999849668634) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023543) (lf 909828289731313684) (lf 2023543) (lf 2023543)) (lf 11543085080)))) (node (node (node (node (lf 1138821) (lf 981894675969933336) (lf 1138821) (lf 1138821)) (node (lf 26941055131685) (lf 9150503904843137646664) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871749) (lf 138001058627616) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007277) (lf 7969741119849947774998) (lf 2007277) (lf 2007277))) (node (node (lf 112710479093893) (lf 8486403079600620503068) (lf 112710479093893) (lf 112710479093893)) (node (lf 29140480991253) (lf 1117009263874195540) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426882073) (lf 134703463465030) (lf 66526426882073) (lf 66526426882073)) (node (lf 3318163) (lf 765702103586127908) (lf 3318163) (lf 3318163))) (node (node (lf 48929945346057) (lf 1116987273641639980) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953575599) (lf 125359358771296) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 6493974564656153624584) (lf 1876069) (lf 1876069)) (node (lf 954862086109429812) (lf 1071965575314260038) (lf 954862086109429812) (lf 954862086109429812))) (node (node (lf 55528894275619) (lf 8855464075059188760628) (lf 55528894275619) (lf 55528894275619)) (node (lf 1630279) (lf 1130496974353940492) (lf 1630279) (lf 1630279)) (node (lf 131957436235982) (lf 765688909446594572) (lf 131957436235982) (lf 131957436235982)) (lf 125353654517846))) (node (node (node (lf 872488965) (lf 1117009263874179096) (lf 872488965) (lf 872488965)) (node (lf 103915728511117) (lf 1008916274808094792) (lf 103915728511117) (lf 103915728511117)) (node (lf 6510190665) (lf 1103490771363348516) (lf 6510190665) (lf 6510190665)) (node (lf 3293449) (lf 8191264178321450680342) (lf 3293449) (lf 3293449))) (node (node (lf 1695919) (lf 1116978477548617756) (lf 1695919) (lf 1695919)) (node (lf 16577405079) (lf 8855464092651374805076) (lf 16577405079) (lf 16577405079)) (node (lf 136903762026697) (lf 1130534361105285182) (lf 136903762026697) (lf 136903762026697)) (node (lf 109960223064088) (lf 882806693175001126) (lf 109960223064088) (lf 109960223064088))) (node (node (lf 17594132365324) (lf 9150666019036560490540) (lf 17594132365324) (lf 17594132365324)) (node (lf 869299194305118384) (lf 136354743648356) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 61029942616103) (lf 792708308187611144) (lf 61029942616103) (lf 61029942616103)) (node (lf 954865384912748602) (lf 1071961172301643838) (lf 954865384912748602) (lf 954865384912748602))) (node (node (lf 15369281669) (lf 9150485882748046737466) (lf 15369281669) (lf 15369281669)) (node (lf 40136939708425) (lf 1103492969312894996) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175169712) (lf 765693303332225044) (lf 16175169712) (lf 16175169712)) (lf 125353654567012))) (node (node (node (lf 11074183301) (lf 125351439925272) (lf 11074183301) (lf 11074183301)) (node (lf 16040452267) (lf 131954818023496) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 1103500667102363686) (lf 14698569923) (lf 14698569923)) (node (lf 3227943) (lf 12348882970) (lf 3227943) (lf 3227943))) (node (node (lf 945853788350218387) (lf 10469851164) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1581241) (lf 1035951066443415638) (lf 1581241) (lf 1581241)) (node (lf 137453853434058) (lf 1103503968992739416) (lf 137453853434058) (lf 137453853434058)) (node (lf 810733704162213916) (lf 972878685991010346) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 778267) (lf 109963242962996) (lf 778267) (lf 778267)) (node (lf 8338874188302428700867) (lf 137997836304392) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870067985174806694) (lf 8781623031379431981064) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1080969473014235200)) (node (node (lf 15503581351) (lf 125356808634426) (lf 15503581351) (lf 15503581351)) (node (lf 57730333745161) (lf 1103489670912180246) (lf 57730333745161) (lf 57730333745161)) (node (lf 2023603) (lf 7453223277486374420500) (lf 2023603) (lf 2023603)) (lf 85767678558232))) (node (node (node (lf 13490069641) (lf 7822194192156302082076) (lf 13490069641) (lf 13490069641)) (node (lf 12953460881) (lf 8855464088253328293964) (lf 12953460881) (lf 12953460881)) (node (lf 1098995421161226388) (lf 138001058758704) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260741) (lf 999900283084193824) (lf 3260741) (lf 3260741))) (node (node (lf 99516339626117) (lf 8486403088396713525292) (lf 99516339626117) (lf 99516339626117)) (node (lf 1126004372998078634) (lf 16643981398) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123710025179297) (lf 5903633718300100444168) (lf 123710025179297) (lf 123710025179297)) (node (lf 837764098019508268) (lf 7453340386469849055280) (lf 837764098019508268) (lf 837764098019508268))) (node (node (lf 123156108116112) (lf 1008905279020646452) (lf 123156108116112) (lf 123156108116112)) (node (lf 125908377182403) (lf 1103490769484300296) (lf 125908377182403) (lf 125908377182403)) (node (lf 60480320978986) (lf 101164465209356) (lf 60480320978986) (lf 60480320978986)) (lf 1008918476045942860)) (node (node (lf 101166882259080) (lf 1116998268757917760) (lf 101166882259080) (lf 101166882259080)) (node (lf 1486246157188948034) (lf 16845832218) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 16712130791) (lf 1071957876316946452) (lf 16712130791) (lf 16712130791)) (lf 1008905279020367896)))) (node (node (node (node (lf 1138823) (lf 1117002666804314136) (lf 1138823) (lf 1138823)) (node (lf 26391299309604) (lf 8855392028460266979400) (lf 26391299309604) (lf 26391299309604)) (node (lf 129756131049668) (lf 1130514567882424352) (lf 129756131049668) (lf 129756131049668)) (node (lf 3162371) (lf 7453277321781414592534) (lf 3162371) (lf 3162371))) (node (node (lf 7526974222789667537028) (lf 8412634117704157593628) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3557064724) (lf 981901274113589332) (lf 3557064724) (lf 3557064724)) (node (lf 66526426865737) (lf 134704671424600) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244399) (lf 972878685588357156) (lf 3244399) (lf 3244399))) (node (node (lf 48930482233353) (lf 1008900881645305900) (lf 48930482233353) (lf 48930482233353)) (node (lf 35738356162593) (lf 15033253984) (lf 35738356162593) (lf 35738356162593)) (node (lf 57181383442468) (lf 7969714090555602108424) (lf 57181383442468) (lf 57181383442468)) (node (lf 1008905281906409524) (lf 1071967774337515594) (lf 1008905281906409524) (lf 1008905281906409524))) (node (node (lf 10773348923200854310916) (lf 9150620987438333214772) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1468229559387750471) (lf 1103489670241091596) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1080995317645164718) (lf 909828289194442764) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1008926172627337306))) (node (node (node (lf 1409392645) (lf 126450683002904) (lf 1409392645) (lf 1409392645)) (node (lf 6936768500368374268044) (lf 1026930673317609544) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 184724396539976) (lf 1103512761596231716) (lf 184724396539976) (lf 184724396539976)) (node (lf 3244301) (lf 765699900402040858) (lf 3244301) (lf 3244301))) (node (node (lf 11879456909) (lf 9150566931048665137180) (lf 11879456909) (lf 11879456909)) (node (lf 16577454247) (lf 9150621005030519259220) (lf 16577454247) (lf 16577454247)) (node (lf 136354476007636) (lf 134703328591940) (lf 136354476007636) (lf 136354476007636)) (node (lf 9060401176) (lf 999900283486847014) (lf 9060401176) (lf 9060401176))) (node (node (lf 103914386137229) (lf 8412553066105004310580) (lf 103914386137229) (lf 103914386137229)) (node (lf 4765294659) (lf 9150666050922397696102) (lf 4765294659) (lf 4765294659)) (node (lf 65428391780423) (lf 101164197412872) (lf 65428391780423) (lf 65428391780423)) (node (lf 1026922978950807610) (lf 8191327254005001420868) (lf 1026922978950807610) (lf 1026922978950807610))) (node (node (lf 125906229436549) (lf 112162668904506) (lf 125906229436549) (lf 125906229436549)) (node (lf 57730333745223) (lf 1103512760522489876) (lf 57730333745223) (lf 57730333745223)) (node (lf 811091) (lf 972858889278275604) (lf 811091) (lf 811091)) (lf 126453166194790))) (node (node (node (lf 1122439) (lf 126450951569432) (lf 1122439) (lf 1122439)) (node (lf 62126769446957) (lf 8855392030659290234956) (lf 62126769446957) (lf 62126769446957)) (node (lf 48933972254741) (lf 1103512761730449446) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195179) (lf 111057654333466) (lf 3195179) (lf 3195179))) (node (node (lf 29139004465171) (lf 7822230229749414133804) (lf 29139004465171) (lf 29139004465171)) (node (lf 136902151184565) (lf 15033172054) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332690034775) (lf 1130534363252768862) (lf 53332690034775) (lf 53332690034775)) (node (lf 918820095219302428) (lf 7453340383171314171946) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 1318945) (lf 9150503893848021368884) (lf 1318945) (lf 1318945)) (node (lf 55530505183301) (lf 1130493675550572552) (lf 55530505183301) (lf 55530505183301)) (node (lf 66528037642343) (lf 666609712409772044) (lf 66528037642343) (lf 66528037642343)) (lf 109960223178824)) (node (node (lf 12416589991) (lf 1080966172667363386) (lf 12416589991) (lf 12416589991)) (node (lf 119310502109321) (lf 1130525562327777302) (lf 119310502109321) (lf 119310502109321)) (node (lf 1859795) (lf 828755799856988180) (lf 1859795) (lf 1859795)) (lf 10469212184))) (node (node (node (lf 1663115) (lf 94568469331996) (lf 1663115) (lf 1663115)) (node (lf 1466419) (lf 9150621000632472748108) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 1103490772168654896) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227975) (lf 891800694129475616) (lf 3227975) (lf 3227975))) (node (node (lf 810733704834072708) (lf 918828889097732140) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12685107357) (lf 125358956118106) (lf 12685107357) (lf 12685107357)) (node (lf 123709958062240) (lf 6493929528659879837704) (lf 123709958062240) (lf 123709958062240)) (node (lf 94567328825388) (lf 891817192172601406) (lf 94567328825388) (lf 94567328825388))) (node (node (lf 2617548835) (lf 1080962874132316212) (lf 2617548835) (lf 2617548835)) (node (lf 117111478853765) (lf 1103500665089097736) (lf 117111478853765) (lf 117111478853765)) (node (lf 16175177933) (lf 828750301761896460) (lf 16175177933) (lf 16175177933)) (lf 1117004867103031372)) (node (node (lf 1342130966025822242) (lf 123158187999296) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 120410416439491) (lf 134703730999322) (lf 120410416439491) (lf 120410416439491)) (node (lf 66528373178456) (lf 891794097059708948) (lf 66528373178456) (lf 66528373178456)) (lf 1080962874132037656)))) (node (node (node (node (lf 1204363) (lf 1117004865827602456) (lf 1204363) (lf 1204363)) (node (lf 97318390292645) (lf 1026930672914841672) (lf 97318390292645) (lf 97318390292645)) (node (lf 129756131000460) (lf 1103512761327796256) (lf 129756131000460) (lf 129756131000460)) (node (lf 3227907) (lf 101165136936982) (lf 3227907) (lf 3227907))) (node (node (lf 1187979) (lf 954848888681562140) (lf 1187979) (lf 1187979)) (node (lf 9002857885867424759972) (lf 8412724220483030745172) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287234073) (lf 134706147819630) (lf 53332287234073) (lf 53332287234073)) (node (lf 3252619) (lf 7453340379872779288612) (lf 3252619) (lf 3252619))) (node (node (lf 1286173) (lf 1026915280154820652) (lf 1286173) (lf 1286173)) (node (lf 4362469408) (lf 8855473108646722584676) (lf 4362469408) (lf 4362469408)) (node (lf 130307497435301) (lf 7453232278088559411208) (lf 130307497435301) (lf 130307497435301)) (node (lf 98965375500340) (lf 122058139566174) (lf 98965375500340) (lf 98965375500340))) (node (node (lf 15369281699) (lf 9150666023434607001652) (lf 15369281699) (lf 15369281699)) (node (lf 927851487757353094) (lf 137998641610772) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 62129856913457) (lf 1071957875780075532) (lf 62129856913457) (lf 62129856913457)) (lf 1080983766665396314))) (node (node (node (lf 4630814725) (lf 1035947767908483096) (lf 4630814725) (lf 4630814725)) (node (lf 8707709974640019669132) (lf 1035937872572366920) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1513271053890715720) (lf 138001058676774) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 3227925) (lf 909817289648668698) (lf 3227925) (lf 3227925))) (node (node (lf 1204243) (lf 1026906484061798428) (lf 1204243) (lf 1204243)) (node (lf 1107989974287270054) (lf 14227947604) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1794139) (lf 1130525565549002822) (lf 1794139) (lf 1794139)) (node (lf 123154631229464) (lf 7969903258232626429990) (lf 123154631229464) (lf 123154631229464))) (node (node (lf 103364630315148) (lf 105565196386356) (lf 103364630315148) (lf 103364630315148)) (node (lf 13624713411) (lf 16107044970) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526567) (lf 7453367386077380771848) (lf 131407143526567) (lf 131407143526567)) (node (lf 1116994971498381370) (lf 972886378143219782) (lf 1116994971498381370) (lf 1116994971498381370))) (node (node (lf 161635054706722) (lf 1035930175722405946) (lf 161635054706722) (lf 161635054706722)) (node (lf 7047028805) (lf 1130491477466808342) (lf 7047028805) (lf 7047028805)) (node (lf 2023669) (lf 6493974571253223391252) (lf 2023669) (lf 2023669)) (lf 1138794))) (node (node (node (lf 1122313) (lf 131948912394264) (lf 1122313) (lf 1122313)) (node (lf 1369155863667154988) (lf 13690912844) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 48384216432660) (lf 1130507971483648042) (lf 48384216432660) (lf 48384216432660)) (node (lf 3211569) (lf 7453223284083444187168) (lf 3211569) (lf 3211569))) (node (node (lf 46732801155093) (lf 98967589650476) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576050203) (lf 126450951569494) (lf 34638576050203) (lf 34638576050203)) (node (lf 15034212570) (lf 630578721601978376) (lf 15034212570) (lf 15034212570)) (node (lf 1008892087766876188) (lf 8781541985277836836906) (lf 1008892087766876188) (lf 1008892087766876188))) (node (node (lf 53330676293661) (lf 8265096207105371308084) (lf 53330676293661) (lf 53330676293661)) (node (lf 97926681079912863791333380) (lf 1103478674856214536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454227529) (lf 7231790286609372577804) (lf 62129454227529) (lf 62129454227529)) (lf 1008916276754251848)) (node (node (lf 11879620745) (lf 131953878499386) (lf 11879620745) (lf 11879620745)) (node (lf 972888033719779464) (lf 1130534358420930582) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2040053) (lf 792714905257377812) (lf 2040053) (lf 2040053)) (lf 1008900880973791256))) (node (node (node (lf 1206988891270258692) (lf 8486313007608072929308) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 12148170915) (lf 9150666036628746534988) (lf 12148170915) (lf 12148170915)) (node (lf 48934106603593) (lf 1103500667773452336) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244363) (lf 8191327234213792120864) (lf 3244363) (lf 3244363))) (node (node (lf 954862087519248516) (lf 8043735273822407524396) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12685058221) (lf 1080983764853407834) (lf 12685058221) (lf 12685058221)) (node (lf 7181475939) (lf 7969669054559328321544) (lf 7181475939) (lf 7181475939)) (node (lf 1035922481624170540) (lf 909834889216999492) (lf 1035922481624170540) (lf 1035922481624170540))) (node (node (lf 11476967587) (lf 981883681927544884) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311429) (lf 137997836943368) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906480301) (lf 7969732107153134878732) (lf 15906480301) (lf 15906480301)) (lf 981901276328181844)) (node (node (lf 102815948431523) (lf 1116998268758081600) (lf 102815948431523) (lf 102815948431523)) (node (lf 981896882577490058) (lf 16845176858) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 136905708437720) (lf 101165136298006) (lf 136905708437720) (lf 136905708437720)) (lf 102261695397912))))) (node (node (node (node (node (lf 548899) (lf 918844280247222296) (lf 548899) (lf 548899)) (node (lf 837764100167843978) (lf 918844280918343752) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 42336231399437) (lf 1130496975696117792) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056379) (lf 7969714098252183502870) (lf 2056379) (lf 2056379))) (node (node (lf 112710479126669) (lf 9150449837458353291292) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550824099) (lf 1035944469373567060) (lf 12550824099) (lf 12550824099)) (node (lf 53332287348761) (lf 1130534360165761072) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227993) (lf 828755800930730020) (lf 3227993) (lf 3227993))) (node (node (lf 48929945346069) (lf 116559775957036) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362592315) (lf 136354072559706) (lf 4362592315) (lf 4362592315)) (node (lf 15504007363) (lf 909801896485797896) (lf 15504007363) (lf 15504007363)) (node (lf 864790093830291508) (lf 972886383511928902) (lf 864790093830291508) (lf 864790093830291508))) (node (node (lf 15235113123) (lf 123157382692916) (lf 15235113123) (lf 15235113123)) (node (lf 8412670170696942895236) (lf 1103472078054785036) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 201218144985190) (lf 7305676342096147333132) (lf 201218144985190) (lf 201218144985190)) (lf 14228217940))) (node (node (node (lf 1597603) (lf 1035944469373550616) (lf 1597603) (lf 1597603)) (node (lf 103915460059277) (lf 8855419050058031251528) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040714439) (lf 134702523777060) (lf 16040714439) (lf 16040714439)) (node (lf 3211529) (lf 8191246163922941165590) (lf 3211529) (lf 3211529))) (node (node (lf 1695883) (lf 116558702215196) (lf 1695883) (lf 1695883)) (node (lf 12819308711) (lf 123159530176596) (lf 12819308711) (lf 12819308711)) (node (lf 103972048137830297449857048) (lf 1130525565012131902) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 98965375057944) (lf 828759099599880230) (lf 98965375057944) (lf 98965375057944))) (node (node (lf 17594132414484) (lf 126455380754476) (lf 17594132414484) (lf 17594132414484)) (node (lf 106115691323553) (lf 15301689444) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099008066820014244) (lf 7231916385199915925512) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 864793392365174842) (lf 8191264200311683235902) (lf 864793392365174842) (lf 864793392365174842))) (node (node (lf 15369347237) (lf 8043681238323460374586) (lf 15369347237) (lf 15369347237)) (node (lf 1646665) (lf 138001058529300) (lf 1646665) (lf 1646665)) (node (lf 132507124990128) (lf 828744804740546580) (lf 132507124990128) (lf 132507124990128)) (lf 1080987065200279648))) (node (node (node (lf 10000375941) (lf 1117015860944044056) (lf 10000375941) (lf 10000375941)) (node (lf 16040468655) (lf 1117002666804592712) (lf 16040468655) (lf 16040468655)) (node (lf 14698586323) (lf 1130512369261789222) (lf 14698586323) (lf 14698586323)) (node (lf 3227941) (lf 111063023042586) (lf 3227941) (lf 3227941))) (node (node (lf 14161191059) (lf 126454307012636) (lf 14161191059) (lf 14161191059)) (node (lf 12953526453) (lf 1035947767908483158) (lf 12953526453) (lf 12953526453)) (node (lf 50033282596890) (lf 1130525565817438282) (lf 50033282596890) (lf 50033282596890)) (node (lf 136348770959384) (lf 7969786166841337839658) (lf 136348770959384) (lf 136348770959384))) (node (node (lf 778273) (lf 8265042163909842763828) (lf 778273) (lf 778273)) (node (lf 15235342531) (lf 1103463281693196296) (lf 15235342531) (lf 15235342531)) (node (lf 1071983720075411622) (lf 891787499989942280) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 1026926277485690944) (lf 1071975465952804952) (lf 1026926277485690944) (lf 1026926277485690944))) (node (node (lf 15503581351) (lf 119859250413626) (lf 15503581351) (lf 15503581351)) (node (lf 7047159881) (lf 1103478675795738646) (lf 7047159881) (lf 7047159881)) (node (lf 2056439) (lf 8781370836397368541204) (lf 2056439) (lf 2056439)) (lf 774704900767711256))) (node (node (node (lf 145140366901257) (lf 16643981336) (lf 145140366901257) (lf 145140366901257)) (node (lf 16174686381) (lf 123158993305676) (lf 16174686381) (lf 16174686381)) (node (lf 1098997070630109380) (lf 134701583761450) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3178821) (lf 7453277327278972731424) (lf 3178821) (lf 3178821))) (node (node (lf 99516339626131) (lf 8486367059599694495788) (lf 99516339626131) (lf 99516339626131)) (node (lf 1126004373065261234) (lf 868438) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6510338137) (lf 7969660047360073564168) (lf 6510338137) (lf 6510338137)) (node (lf 1116978478823964700) (lf 972878686393663536) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 123708011454621) (lf 9150539922645040398388) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907571876035) (lf 1130507969201946632) (lf 125907571876035) (lf 125907571876035)) (node (lf 13282196226605860028488) (lf 7453160222693544607756) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 13422878792)) (node (node (lf 96768164659336) (lf 112163071557696) (lf 96768164659336) (lf 96768164659336)) (node (lf 58829979623499) (lf 138000118136858) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121147495) (lf 972878684514615316) (lf 8121147495) (lf 8121147495)) (lf 900818886352863256)))) (node (node (node (node (lf 1204357) (lf 1008916274136809496) (lf 1204357) (lf 1204357)) (node (lf 26941055131661) (lf 112163608428616) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 1130507970812559392) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007229) (lf 8191102048734865047574) (lf 2007229) (lf 2007229))) (node (node (lf 112711552835717) (lf 9150485866255372320796) (lf 112711552835717) (lf 112711552835717)) (node (lf 3557179428) (lf 14227783764) (lf 3557179428) (lf 3557179428)) (node (lf 53332287332425) (lf 138001998348358) (lf 53332287332425) (lf 53332287332425)) (node (lf 3228009) (lf 7969786163542802956324) (lf 3228009) (lf 3228009))) (node (node (lf 18143619751945) (lf 11543429164) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819325103) (lf 126458870415456) (lf 12819325103) (lf 12819325103)) (node (lf 55531981545509) (lf 828750301493461000) (lf 55531981545509) (lf 55531981545509)) (node (lf 954862086377865268) (lf 972888582535184458) (lf 954862086377865268) (lf 954862086377865268))) (node (node (lf 55528894341157) (lf 9150611980239078457396) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687899719) (lf 1103478675124649996) (lf 56630687899719) (lf 56630687899719)) (node (lf 131957436235950) (lf 7969786150348663422988) (lf 131957436235950) (lf 131957436235950)) (lf 131950724382806))) (node (node (node (lf 1409359877) (lf 14227767320) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577741) (lf 9150593976835685220424) (lf 130304007577741) (lf 130304007577741)) (node (lf 7583932489) (lf 1103500666968145956) (lf 7583932489) (lf 7583932489)) (node (lf 3326217) (lf 909809595080851478) (lf 3326217) (lf 3326217))) (node (node (lf 927837190414745734) (lf 10469687324) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12819259559) (lf 9150611997831264501844) (lf 12819259559) (lf 12819259559)) (node (lf 136904298930377) (lf 1103490773510832196) (lf 136904298930377) (lf 136904298930377)) (node (lf 109960491499544) (lf 891813892429758502) (lf 109960491499544) (lf 109960491499544))) (node (node (lf 88521223348365) (lf 131952938975276) (lf 88521223348365) (lf 88521223348365)) (node (lf 869299194305118368) (lf 1080990361923174502) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 57731273252903) (lf 891813890416492552) (lf 57731273252903) (lf 57731273252903)) (node (lf 102263910219834) (lf 7969885260326791331908) (lf 102263910219834) (lf 102263910219834))) (node (node (lf 99517413499013) (lf 8265060181606887161914) (lf 99517413499013) (lf 99517413499013)) (node (lf 5973286983) (lf 1103500665894404116) (lf 5973286983) (lf 5973286983)) (node (lf 974947) (lf 101165002080276) (lf 974947) (lf 974947)) (lf 1080989264223535204))) (node (node (node (lf 13221666949) (lf 1080989262411497496) (lf 13221666949) (lf 13221666949)) (node (lf 16040452263) (lf 136352864600136) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 1130525563401519142) (lf 14698569875) (lf 14698569875)) (node (lf 3309863) (lf 909831583300042778) (lf 3309863) (lf 3309863))) (node (node (lf 1220629) (lf 9150666010240467468316) (lf 1220629) (lf 1220629)) (node (lf 16711688377) (lf 123152416637014) (lf 16711688377) (lf 16711688377)) (node (lf 137453652033738) (lf 134704670769240) (lf 137453652033738) (lf 137453652033738)) (node (lf 837755301926486044) (lf 999900283755282474) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 516119) (lf 7822338320538517733428) (lf 516119) (lf 516119)) (node (lf 1613893) (lf 1103469878763061256) (lf 1613893) (lf 1613893)) (node (lf 62129454243941) (lf 999873891047030792) (lf 62129454243941) (lf 62129454243941)) (lf 918844284206678088)) (node (node (lf 11879637157) (lf 1035930175990972474) (lf 11879637157) (lf 11879637157)) (node (lf 119310502125765) (lf 1103490770423824406) (lf 119310502125765) (lf 119310502125765)) (node (lf 2056419) (lf 738671709728833556) (lf 2056419) (lf 2056419)) (lf 1035913683047514136))) (node (node (node (lf 900799099506311300) (lf 8412490002516081475612) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16174817457) (lf 9150611993433217990732) (lf 16174817457) (lf 16174817457)) (node (lf 1098997070629994644) (lf 1103486374122078256) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3342661) (lf 101165808025632) (lf 3342661) (lf 3342661))) (node (node (lf 117108525670533) (lf 9150485875051465343020) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953559227) (lf 9150593986731289870426) (lf 12953559227) (lf 12953559227)) (node (lf 15101313240) (lf 6051207670890045292552) (lf 15101313240) (lf 15101313240)) (node (lf 864785695783780396) (lf 7305793455477668479024) (lf 864785695783780396) (lf 864785695783780396))) (node (node (lf 123158188531868) (lf 1026919677798563892) (lf 123158188531868) (lf 123158188531868)) (node (lf 117111747322053) (lf 1130512367248523272) (lf 117111747322053) (lf 117111747322053)) (node (lf 60480320782378) (lf 909804095509053452) (lf 60480320782378) (lf 60480320782378)) (lf 1035940073810214988)) (node (node (lf 1400875) (lf 12885606464) (lf 1400875) (lf 1400875)) (node (lf 113813212455107) (lf 138001460477978) (lf 113813212455107) (lf 113813212455107)) (node (lf 2040055) (lf 7453340371076686266388) (lf 2040055) (lf 2040055)) (lf 1026919677798285336)))) (node (node (node (node (lf 1204359) (lf 13422362648) (lf 1204359) (lf 1204359)) (node (lf 26391299309580) (lf 9150539933640156676168) (lf 26391299309580) (lf 26391299309580)) (node (lf 112713499443340) (lf 1103500666699710496) (lf 112713499443340) (lf 112713499443340)) (node (lf 3187075) (lf 909828289865531414) (lf 3187075) (lf 3187075))) (node (node (lf 7527046280383705464964) (lf 8486421093999130017820) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 99517816152213) (lf 8855419056655101018196) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972287513) (lf 134705074077790) (lf 48933972287513) (lf 48933972287513)) (node (lf 3285391) (lf 999900283352629284) (lf 3285391) (lf 3285391))) (node (node (lf 396334361072533512) (lf 9150593961442522431532) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 4362584112) (lf 9150666047623862812768) (lf 4362584112) (lf 4362584112)) (node (lf 55531914428452) (lf 720650714149552136) (lf 55531914428452) (lf 55531914428452)) (node (lf 1026919680147488820) (lf 999917876880851032) (lf 1026919680147488820) (lf 1026919680147488820))) (node (node (lf 10773348927598900822020) (lf 126455917625396) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 113812943986883) (lf 1103490769752735756) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407076245678) (lf 972878683977744396) (lf 131407076245678) (lf 131407076245678)) (lf 1026940571136852058))) (node (node (node (lf 2483134469) (lf 131948912230424) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488486564) (lf 8855464086054305038408) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 184725470281800) (lf 1130496976098770982) (lf 184725470281800) (lf 184725470281800)) (node (lf 3293453) (lf 101165807435802) (lf 3293453) (lf 3293453))) (node (node (lf 10805715081) (lf 1008892085552283676) (lf 10805715081) (lf 10805715081)) (node (lf 16577454231) (lf 126458065109076) (lf 16577454231) (lf 16577454231)) (node (lf 136354006204616) (lf 1130514570432561222) (lf 136354006204616) (lf 136354006204616)) (node (lf 9328836632) (lf 101166210678822) (lf 9328836632) (lf 9328836632))) (node (node (lf 87971467526284) (lf 837768493851426868) (lf 87971467526284) (lf 87971467526284)) (node (lf 5033730115) (lf 131956831289446) (lf 5033730115) (lf 5033730115)) (node (lf 65428391780391) (lf 1071957875511640072) (lf 65428391780391) (lf 65428391780391)) (node (lf 1035930178205564986) (lf 972885278631592004) (lf 1035930178205564986) (lf 1035930178205564986))) (node (node (lf 8412526040113556504708) (lf 8265096210403906191418) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964745) (lf 134700240945174) (lf 48933166964745) (lf 48933166964745)) (node (lf 811059) (lf 81370839990292) (lf 811059) (lf 811059)) (lf 15436177510))) (node (node (node (lf 1237127) (lf 1080990361923141656) (lf 1237127) (lf 1237127)) (node (lf 167130062790700) (lf 9150539935839179931724) (lf 167130062790700) (lf 167130062790700)) (node (lf 48384216547396) (lf 1103478677137915946) (lf 48384216547396) (lf 48384216547396)) (node (lf 3244331) (lf 999917870841004058) (lf 3244331) (lf 3244331))) (node (node (lf 29139004497941) (lf 8412526040109193527340) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622837) (lf 125351439925334) (lf 16711622837) (lf 16711622837)) (node (lf 6510338139) (lf 134706147213416) (lf 6510338139) (lf 6510338139)) (node (lf 954848892238331932) (lf 7453367404769078444074) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 6510092321) (lf 112162266251316) (lf 6510092321) (lf 6510092321)) (node (lf 55531042054213) (lf 1103473177297993736) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454243913) (lf 6272559594774731063308) (lf 62129454243913) (lf 62129454243913)) (lf 109960491614280)) (node (node (lf 11879637129) (lf 1116994970223198266) (lf 11879637129) (lf 11879637129)) (node (lf 118760746303684) (lf 134700241584150) (lf 118760746303684) (lf 118760746303684)) (node (lf 1859763) (lf 765693307493105684) (lf 1859763) (lf 1859763)) (lf 810742494416699416))) (node (node (node (lf 1155085) (lf 7527082315773431414812) (lf 1155085) (lf 1155085)) (node (lf 3959857203) (lf 126457528238156) (lf 3959857203) (lf 3959857203)) (node (lf 4353854988144777773078) (lf 1130512369932877872) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3293511) (lf 8191264183819008819232) (lf 3293511) (lf 3293511))) (node (node (lf 954848892909928580) (lf 9150503889449974857772) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953559221) (lf 1035947768177016922) (lf 12953559221) (lf 12953559221)) (node (lf 15101264032) (lf 828744803935240200) (lf 15101264032) (lf 15101264032)) (node (lf 981879286095626284) (lf 909831590682116158) (lf 981879286095626284) (lf 981879286095626284))) (node (node (lf 2885984291) (lf 1116991671688151092) (lf 2885984291) (lf 2885984291)) (node (lf 125907571875973) (lf 1130522262853320712) (lf 125907571875973) (lf 125907571875973)) (node (lf 16175177901) (lf 7453205258689818394636) (lf 16175177901) (lf 16175177901)) (lf 13691347020)) (node (node (lf 1342130966965354539) (lf 9150611986836148224064) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 8043708269824413548682) (lf 138002265882650) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121139304) (lf 7969903248337021779988) (lf 8121139304) (lf 8121139304)) (lf 1116991671687872536)))) (node (node (node (node (lf 1335435) (lf 13690830872) (lf 1335435) (lf 1335435)) (node (lf 103915728511147) (lf 1035937872303800392) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893198023) (lf 1103473179177041956) (lf 13893198023) (lf 13893198023)) (node (lf 3252619) (lf 7453340372176197894166) (lf 3252619) (lf 3252619))) (node (node (lf 1187975) (lf 8486457122796149047324) (lf 1187975) (lf 1187975)) (node (lf 9002857885867424759956) (lf 8486511196778003169364) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526963769369) (lf 138004682702958) (lf 66526963769369) (lf 66526963769369)) (node (lf 3187075) (lf 909817291662245924) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236565) (lf 9150611975841031946284) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691421873) (lf 9150621013826612281444) (lf 106115691421873) (lf 106115691421873)) (node (lf 1099008066820260036) (lf 7969741112153366380552) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 1080962875676033076) (lf 1071978769453793374) (lf 1080962875676033076) (lf 1080962875676033076))) (node (node (lf 125905692565667) (lf 131953475846196) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486430125394151096454) (lf 1103472078591655956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584210993) (lf 7453340366678639755276) (lf 7584210993) (lf 7584210993)) (lf 1117012563684425818))) (node (node (node (lf 9463472261) (lf 1117012562409111576) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488437388) (lf 8855473093253559795784) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728595) (lf 1103486373450989606) (lf 1728595) (lf 1728595)) (node (lf 3277077) (lf 101166210138138) (lf 3277077) (lf 3277077))) (node (node (lf 1543675923) (lf 9150611967044938924060) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974287270038) (lf 9150666041026793046100) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 52232909840411) (lf 134703462809670) (lf 52232909840411) (lf 52232909840411)) (node (lf 125353654517784) (lf 8191264187117543702566) (lf 125353654517784) (lf 125353654517784))) (node (node (lf 846764701413179532) (lf 7527172400960118521908) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 14161584323) (lf 16643981418) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941383) (lf 7969876220142187741192) (lf 135805726941383) (lf 135805726941383)) (node (lf 900825487919087680) (lf 999907975907491910) (lf 900825487919087680) (lf 900825487919087680))) (node (node (lf 19730841639) (lf 102261695627322) (lf 19730841639) (lf 19730841639)) (node (lf 4899512329) (lf 1103472078725873686) (lf 4899512329) (lf 4899512329)) (node (lf 2056437) (lf 828750302298767380) (lf 2056437) (lf 2056437)) (lf 1117024658312331376))) (node (node (node (lf 145137145552900) (lf 136347495776280) (lf 145137145552900) (lf 145137145552900)) (node (lf 132503030849709) (lf 9150566957436944203852) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311307530437) (lf 1130511270018580522) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244337) (lf 828753601639006240) (lf 3244337) (lf 3244337))) (node (node (lf 46732801187861) (lf 7084387488397454164012) (lf 46732801187861) (lf 46732801187861)) (node (lf 32439015923739) (lf 1117019159478976598) (lf 32439015923739) (lf 32439015923739)) (node (lf 123160269373646) (lf 666607513386516488) (lf 123160269373646) (lf 123160269373646)) (node (lf 1026906486276390940) (lf 909820590197129258) (lf 1026906486276390940) (lf 1026906486276390940))) (node (node (lf 53330676293657) (lf 8412670159695316156468) (lf 53330676293657) (lf 53330676293657)) (node (lf 97926681115941660810297348) (lf 1130500272620437512) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500738633) (lf 7453151215494289850380) (lf 66527500738633) (lf 66527500738633)) (lf 1026930675532202056)) (node (node (lf 12416491657) (lf 136351925076026) (lf 12416491657) (lf 12416491657)) (node (lf 118760746303624) (lf 134700912082970) (lf 118760746303624) (lf 118760746303624)) (node (lf 2007269) (lf 855785094202769428) (lf 2007269) (lf 2007269)) (lf 1035922479140667416))) (node (node (node (lf 1207006483456303108) (lf 810733701947621404) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 12148170899) (lf 131955086458956) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882133) (lf 1103503966308384816) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211601) (lf 999887085186564128) (lf 3211601) (lf 3211601))) (node (node (lf 1237015) (lf 8265096202707324796972) (lf 1237015) (lf 1237015)) (node (lf 12685058205) (lf 1117012562409242714) (lf 12685058205) (lf 12685058205)) (node (lf 7181492323) (lf 8191029983444245594120) (lf 7181492323) (lf 7181492323)) (node (lf 94567328989228) (lf 972885284000301124) (lf 94567328989228) (lf 94567328989228))) (node (node (lf 12013838499) (lf 9150566944242804670516) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182341) (lf 1103512759717183496) (lf 125908377182341) (lf 125908377182341)) (node (lf 1080994217999302828) (lf 738667311682322444) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1026937272601968724)) (node (node (lf 102816082649251) (lf 12885770304) (lf 102816082649251) (lf 102816082649251)) (node (lf 981897982089117834) (lf 138004682096666) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136905708437688) (lf 909809593067192342) (lf 136905708437688) (lf 136905708437688)) (lf 1116994970222805016))))))
set_option maxRecDepth 524288 in
private def p29893 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18142e78bd91f32153430d86090b4e14da30dcbcb0b8e173c3028bdd07d614c450182df177a2f647cc854d02f23f4c325861b0caa07d430485a713fe3e1412a8cc10a722cba5ecc6090b9e171c62585a70a8a3e146654bbd977a092c8044bbd8c0e0c4257bc24b0621280e16f8bcb059a2bda29bc6051896314c7cc859d188e14ac597453197ba14dc2b48bbd196e280c1f58bcb028605248168bd9064a18242e785c70b4e15144ff82550a622cba816c179203f07d460dc6550c36192c7e94bd98c12173c2e385a70a8a3e1460d453785be40245de82df1796092c29b8bc5828605245f04bbd94062f7416f83eb17962f645e2824b0a6e2ee65de814117712f662b48bd8a03b1954805825897b318242e785c70b4e15145ec8f858b3a14b45974cb797960b7c57b4c0580823e12501cbcb140630f25e1c02f00bd280e5ee8bcb07d60c145e18c05064a18242d38c530b3a0c645014bc397960b7c0a18bc28c3f2f0c0a48be48a6f174c2e38fed05810b7e5e5901d05bd14d66258539196d0b7e30f8bcb05be14d429b8c4a8c671a84319453797962f743028f99188e14ac629453597ba187c16f86050a5a14d47cc8cca8a6b2f74299c5390a5a330216fc61f17962f7416f8be50a6314b45fe42df97ba407c30f8bcb0a6615a48168c4f2052311c29a85310ad20b7a299cbdd203e15a430f85370a660b7e81784c10b760b7c7b6502f8c0a2c02816c605097e2c0280fc61f17ba2f2c61b8be70a72407c63050258092024a30fcbcb204a187c80e8be7203f40a480f501d8c0e01cc12582050412066480e461fa04a2f741f58bcb0c3d40ae0bc8fef03ea192c663c6a10ca9187e2cf861e8d2b059c199461fa052331c2b485850d2a187c326902b1fde313a815c6090b4e181457e8fef097e2f92663d0290c0a3e645fb814d198d40a6212900ea04f181c63b8b2ea04b18245e585c70b9e15345ee83eb204716a42cf8b36a043312c7c98fee8ce301c401f80928c47181c4e94617805a000c03181bd0c4a001c30b86710725000e324864f0c2e188c31286770005407e0a68c648007000c03146758d3a19d280ec2a903c9406e327868d0ced406630386050b3e2cbc57c89d103e2096432d86170c923fbc08d8be4a02f05cc1045015855232627f7c17903793f76097816a98ef07c44e84af78ba6171c16043eb87d602b45f4814d201e32021f5cbcb18722f741f5901518b201c430386050b9e171c18882cd1fde3f740578be9029a320421284210a9a31dc63d85390ad2273c08d8af6a02b01c4303824b040a089418882cd03c9404e30381bb1fa605cc62c824b04110fae5e583eb17b94046057801d02012e46061810087d730e47fb8fe918b205e40dd8b9117d20534640864b0c3619ec8078421084a31ec63b8569080a0ce41f5500f8c0a138a806c07d04ae18cc805c6a10cb91986311866097ab05240a68bd48007000c1c94bcb854e0acc5e5814917d940265f3814917893f86038812f1fc13f76305860701663f72803c60703060822802c3131ff9400e1228607200309941884fff8c9a06ea7f5cfeb0c913ff612b8f9103753fee34f86489fef182c3048607047608fc039824b1fed3fe611f8ff782fa08227fac42109c53fce34f86709fe3181c122832706213f7e30586071fbd3fbe2e985c700ae01641604fed8c0e0c941884feb8d3e189231dc6a10c753fa63038fe380e63f8a7bec0751ef93f9e311864e9fcb13f42b54fe3849608125eecbff02922f727e9c17903752f767e98bdc9fc3011c0494fdf814202e47eec33306213f6e0e485449fb317442df837308cd3e5e0d58f969faf10942714fd58912243a7e9c2a9193d3f46303825106213f3e3048fcd84de16b27e5c5e106de119a7e4c15b09d53f1e1a7841c9f8b179c2ac85f49f8704640934fbb8bc63eea7e0c253062d3efe22084589f7b17bc2ffc5dd059e17fa7ddc279053d3ee605684e08c0317bc3004fb78bba17fa7dac15f09d53ece0c080289f63057c18c4faf888a1312300c5dd05b218022fec5dd0bf93eb60b384f69f57181c17382e9050e080a7d4c023004a142a7d3c08702ca04ea7d2c5cf0b823d7a7d1c24b04013e8612482029f3f15e41bc84148ccf0d6c00486670d3e18527cec00f004a0e0a0bfc17f02fa3e327cdc2e71f1a01cc0be824b0405088e0be82230401136e21284da9ed30d0c7b44f9980ea107c1a183fe9f2f178c16982f7053929ce7cb8a730a9e156c53a4a7394fa15445394f9794de29b42aa8a689f2b3e1c1d88d429f2709647c8c6491f1f1a7c32d42eb8c0e0bcc1754f8d8c0e0baa7c5c2f90c253e26051816c9f0f0f1c1d78d46873b016c1ce4f8580aa02dc0374f8385e209ec14e4f81814e02ac014418182fe06042ed4f7f80b6107c1ce4f7d88420ffa7bdc0b702d53de62d285ad048e3dde21480ae9eeb031c2284f73816e01541ea806e9ee3030c07b4603895e180a7b7c5dd0c053db630389d89ed7091c2ca4f6980ea107c1fb4f6796e612fc5bc4f658bc606ac2934f63836a06840144f618602184a7afc2fb0c253d761f384c29eb7060c1004f5987ce15ba7abc5d10b8615f43094f5587ce131a7a9c5e915a312342fc4aa39ea62a8c23f8ad09ea712142488a8a9ea3112422580289e9f17e47a6c5b3051d3d2e26a844509852996217843314c9) (ReplayFast.packedGroup 6 0x313c640831106263ff432d8c649ffb02b40538607041208140b9820b1ff93f7e05390131871186e2718bb886c70d8c1ed43ed87da3f7c1828ff10c353f7e7ef83ed125e316c644853520013f7e0ea83ec981b30347f884f31fbe4082606c2450c0e0c441918ff118193f7e29a860509d22bc21f6c3ed048a181c18883231fe2050460643ed829631045dc860509c614d42128429084232846568ca50a720ce480b83ed0ce619ee350867a991f01cc12080ae87f701d41fd4c3388622c12135c26b015d2e4e05d816c87db0fb41f48c5d080a33045c94c0f865605aa5dcc14b029a329a5c2c53915f5273e30489b584a22ee229ad0150c0a14d4271461b8282186c1598c0e8a6f18141ffc07507fd14d60a59015084a10a429a8ca105be02b4303814b202a10946478535829640542148cad0842182429b89b50b5214d45e58ca518e215a46194535a02a10a430489b50b52052c6568537084210942e785c70c0e153429a85690236276229acc7b0a6a40624dac14b202a10844da89cf205a32924e7c11b029640542148cad1fbe14da4dac14b202a14dc21080ad0c0e046c4da8ca506220c8c64949b5a02a10a42e384250b9e15340a58cad015a181c2b489cf0a7240c229bc14b206640542148537029632b421285cf0b8e153408d86230a72277461c4537829640cc0a59015085232b421084250b9e171c2a6811b208626d45c28cc118ba3fc429b4b8582962e4c7f88141170926d63048077080a10644da50438a6a188a4dac6071369410602c8243015d2cbe2e785c7165d40fe312903d8d3e19247e9503b877e10d281cc24f17712cbe1238b2ea06f05d40dd50358c0a10a427149dd8c12181c2cf85a913b933061208cc0a043181c12290210621323e65083110646323a818cc4120620c42804d00907fd40ce4978bcb18b940c61918c3c995b2f74656502f805a0202816c2a71925409e1f58656a04b096c7c88fd2a02f0ce41d98392a02b05340a58ca7202a2f5232dcfd30c92000c34f85290cb6405c2c750218646326280bc59904b5402600d80aea00f181c039824d0412009c302842307fd4006302860705ba271a7efc6071fbd3ffe06d8bc517fd0fb62b483ec9fc30fac3404fdf8ad2276246fc2dd11bd3f3e1f5865e9f2700c402f4f8f862a096a32cc68d0cb13e1606181009ecf091c2cb410180ae0402335c69d0cd5332e0be823a998301c43038221040932de12385a49963316416e8c70925f01cc4974c538b9e171c6294c6987d618d2631c44509aa13125f1c24506212e761208208925f181c4974b338d0a199431c49ff8cb21a3431b49b180e202d41159024925f060c124820891c7110c329c49908b1188613b82908373194c7c7825681b7036c599892f17c6174c2e381c517ca0af416481b903de09343108bff17d2182430385a90ffb167c4ea462193360f9613b82e083ef3d4c57341b9a05a2f9a06dcb3317c606e406d8be4837307dc803892b0c16182411b81d117d9036e599892f0c1606e406d82cd065907de305860900e601c411d86fe81b72f945998be30c161814304860713fe2f8463489c311c61ce46318bed0c9e1934164868d0d3a24dc3fe86210cae07dc5f38209004e05cc0be823f016605ac0978091173a0ff44d880db01a22fdc1f2800898d324bc5f28b3317d22fbc5f1830718d1318e3038c6298d3181c3a582570cbe1a743268c639fa606ec80b8be693ff2ccc5f4892f17de0c544ff492f8c0e2f641888b3317c62fa44978be50c523fdc0388bd90c0e0c4c816825717ce197c104869d02e63ffa599cbe31665317e1918bec96672ccc5ec8607200224aa599c5bf0ba6173c2e386091256099c59e8c5f057a073c0e48bfd0a422ccc2a78b2698bf16fc2e7860903b60b445fe8521167e156c5934c538a8a15242138592988f073c15e4c338b3e2cf25f1c5bf0b9e18246238be318a60b246194c538c1616fc2e985cf0c120a746194c4797da18240ed82cd17d227fc12a85ad167930ce4cd818f0a422c9a611c1d1058930565e8833297b3094412282de97a302cc7f04bc597ce15a45fb4bbd816e3f7a4e8cf67169918a67f48629125e094c16f82510c12181c188831313a2109c5dcc5ad0b252cbe2a4859693a3095c32f869d0c9a27447e98c3c93a330dc63081bf0a5e31a2497c25305be09447e881c91f9e163a493c0b10ce118a631482510c0e2cba314c25305bd187e1928f7a8c372f145dc4537980e05045f345338d3e194a298c69d0c990fae34e862885bf2f2c16f861f05be2f2c2e985c7058214dc29882df17ba0fac5e586090b9e171c30d81df0b4e15142998bd116e6332c2ce852d10ae042460a8fed0496318c81390208a67062c30386051f3214cc49789270346167c4e88993140709dc147492f8c0a3e642998bbd166e167431181f118d1186e29b853107d62f2c5ee860b0c12173c2e385a70a8a186c6198bbd0b3a14b411b8c23204e249a30dc5cf0b7e182429081e70c16280c30d8bbd046e24bc2ce858318d20834493492f80ea24bc106821318c22e346348539016200fc58e80970a22103c62f4bbd8c0e092c597c2cd0621186e0ba85351996186c0de859d1f25280e02a86051f32332c30d859d0a5a24bc58e8ff70a2202c401f8cb107a201ba30dc20b041a3fa4631453797960fac29885c717ba)) (q (ReplayFast.packedGroup 6 0x185233cc69f0cf11996332869a8d231994349468b8cca1a2a342c6650d0919be332866e8d1b1a3434c46898d1a1a42334c6970d11186635086188c3b1a8433440098c3a002230cc6190011185630a800897fb01cc7d04bf980e63e8a5f8c4ed09b5088e039822287ef01d41fb409b80e2026a04bc071012d14862ef85208543178c15042a38bc60a8a1fcc07507f10ff603a83fc841301cc104420180e60802101c07304050816039820497df01cc7ad420780e6081a173c60705cd11a62f084688997181426544cd8c0a1332267c605099d0e7e02d839e80df0154037409580e20252049c0710125026603880988a3f177c28f45278bbe149a291c5df0a4514962ef852488df1784237446b8bc211aa233c5e108cd11b62f0846c853f178c14f42a58bc60a9214ec5e305390bb630382ec85d3181c17442e58c0e0b92268c60509a10e8602d83a08747016c1d1432387c60c8a311c0730c4514d60a5853497db17b42fe4be98bc63e0a5f2c3431efd2f860228f7296f305cc5bc4b7782e62dda5b9c17316e52dbe0b98b6e96d705cc5b54b5f82e62d7a5adc17316b52d460b98b50968b05cc5a24b4d82e62d325b3c17316cd2df60b98b7c970304bc5c041b9837207d25e2d03f17852e762bc861293bb277477b4b838c2615e416981b6970302cc0388095012605ac5c0857d05f208da5c0c0b300e20254049857d11c308c430946558cae238432a4b63841e36525aacb550242047c6af4b559aee048c6e04b37841e08346bd4b2fa01619524eec17903be3a7479488f3841a07d432a86a10cba2772326c8f30c9a052c7214afd8afa10524eec5a104b119364e881791fa6193434e865703ea08344eace3d03be391a4e8c17905ba306c0fc49af8a5e388a479c14b1c8122c6276816c874b016c1d2489789da1382324cf8909c10c8e08d82450c0e0c4419182651fd10c8e4e8811b06463fc430586490276225c06d860516023db408c88cc8c93046c2e385d305823fc432490030235225e08d85c71fe2182c30285cf0c1204ec4799029165e15345ee8fff0ad230dc6038b8d18c2048429c88b107ce106444b48f382363fc43038245062218244ea8be117f22f9c5c1841909e613a420289af03e2099447949d5981a046a4e8c61b0647046c303824506460c424dac1d90589238634e86a10c8e193432e8195037a153c12c47fd804a0e22311c6071739186e0b98b62823705cc08d861b169a07645f6461b823605cc30d811b125e182c3048623136a0b743fe81d903a608dc64988e10b5a2bf44e889dd193d27463038c85178a321c2cd89d491c30b74302860718da326425f88e1041a30a23fec9b505ba188c08d892f02e61ff44e88b3703a22d8a59bc17316be182c30286090c0e2d5411b8bf093a305cc57e89d08ffb05cc5af8b730c122e042d487fc936b046c497817316b6076462d46238236075c311463f804e0e22311c17303aa2d8a30dcb6703b2322208dc6090c7e046c5f4861b206a2ffc2d4859f17fe2f942e785c70a8a2cdc5fe461b823614d45f7411b8c7e18240a58ca518e2186c61c85a9195a31042e785c72052153465089b50a72046c3114c398c36329c25f8cad18e218242d38cab0b3a31923fec1730c0e2d6c16e85690ff92fce212854c966f14b459b4bf1841a23825c8c511163919c6039860b0c12181c7fc82048c9f109c2e785c70c1216b43274649816201543058671172204e231fc64902e618fa324c14b02e619225eac4451eb919263248b6697970984057465b84c602ba327c5490b1d19262e985c703c20af231fcb4d03c22fb230bcc530b1d05ce0b98bcb0c2d05ce324817287db1a5c31f417397aa185c1f6860717ca2fa432780731fd2092c104820b062205cc802464f87da2fdc30b86070cb62f9c1288311062640947e985990c9e164c2c7868d084e14a433b901717e52cbe2148b2e8c932f5430b864905bd2f5630b83ed0c0e091462f83108c2f0fb430b8bee95fb10a44e349cf8b3e10da30bc6050c2e0fb47fa85348c9318147cc83ed0846401c29b833d17e22fcc5f28be700660eb403186250d3e19246278fee8c2f185c1f68afd17e5185e4e78617125e196a5e2cc7b18b215a46434617939e185c1c685c70b9e15341f6860917fe2fa45f285392045185e1f68bef0c2e2f5232dc3ed1ffd185e1f686170a6a40a432d461798720fb406d8bff0c2e24bc5e284210a69185e1f68bff0766036c5f285390c2e2f142108c5c8c2f0fb46608617170531761f68534989f14bc5fe4c3987da2fbc4e7c9cf17ab0fb48078534970b3fcc3124afda05214d24e7c3ed085214d232dc3ed17e514d60a98bf887db0fb44e782df15fa2e141f68609139e16a432d853517aa10945dc4bd5936a33124e7c65b0c360fb44e78429084e053465e461b8c0a186c2148bb8970b0fb40a58c708cb70fb429a86050b9e171c304838d0cb616a45ea8bcb17ba15344da8b85187126d62cf8c648cb7196c1f68609136a2f5632d8afd8c0a186a4e3c6092071196e1f685350c0a182432d892f17aa2f2c2d489c702962ee46568c5d0842167c652856915f9271e30286071962271a5eac65b08522ee41598bd48cb70ecc1f685350c12196c2d4814b195a31942cf8c4f18e131963028b04989f30e47ef85390005196e05683b307da181c214814d1772) (ReplayFast.packedGroup 6 0x18bc342843a85632ffc05f8ca119820ac405c80bb0282344a158cc93056219940f08585024239a2332c32703c23dec08e85858372077474942b1856232ac02a824500e202bc0a0814d1cee19342128e7b1ce614e47f786510cca16142cd8e788fc305043f042b1995a0ac46554cc586220bd45e242b1864e3dec122813305623e341884cad829232b2650c0bf194233066588d06997b0cac7234cb183c2391a656c1e11c2d08b6116822f0c2532ae0f08d94994f09944934ca1994232960a58d389947015c0574ca1817e0784642c14b1ded27760a589dc97ff2ffc7584c798aea184a62dc1db1d092ffe720814b17fe3aea606c32702d52f161408f8c966f0c042bb823c8c3f187c75849ff81ee03f4062829c91e70cd41c8461f83c202fe05f861f1dc9238608080250739187e05f861f1d951a660de80070725196615b82b10bb5195621283a48c9b09447bb4637884a0e8a30fc0bf11c2391a0fac33b084a0e7205fc64d017e23ca0dcc21113fd02fe05f864d181a06e40a08e431ade05e410781f50cae0fac1548dff0c3e341c016810900bd187e72181791ade083c0fa81df1c7a00dc32a8e548a67102403f41b9981a02fc32681b91c8635bc71c8179041e07d432b865907d618dc2998d07005a018c817842f0d3114ce0ef861f1c7a04744ff41b98c9a06e429941958af2106205fc64d032a2dcc05f8ea91c8a34ac62d8ec518f20aa43508e151bb604145e240bf8c9a02fc72185338552052470840bf817e02cc60681950c9a14cc59b4c8186760e725fac33b07052f0e0138384966f06e471c40bf981a065432680bf0a67238468382a91bfe042472a903f0796019a0fcc5dd0c2502fe6068179032a2dcc32681b917ea341c71c832502d61a8408e8db3055200bc6ff8105017e2cdc5e186250c4e14cc31d81f914060382606cc0d1c810656326819511e5316e0a08e6691e7391415481491c29065632688f31d4a390c01f80b100de077c1d38edf1d1216840ca820b012e100462d81411cc5316e0ba85a1064a05c42728c5a832b05d412c865f0c8e14c40de852f1db60f4476b803d0a220652479c8e11c8205e40ef8e5511e638f263dc023036d3166073819b0051306e22a80e291c305040dc469f86760e920dcc1b90d3e3034326817911c23654107802d03ea1a6432b865907d618dc031842f205d23860bc83050552306c4704bad80be00b46ca48e18292359a0dcc1b90c9a39a415487e182923812119c23311c106e634f8c0d02f2193405987e1175a3214059817302f2379408281131c2e32447878c7b1d2606e40b884ed029a3c420dcc049046202cc18981b90c26082c04b857918c20402629c181036d2eb6059832502e205ac09782a9175a04140898e2b09da05347164c2987d6018a5d6c1491b511f863f08bac900320043094bad82e605e464886a118a6379259bc20d18511f860598179064a05ac0978b3716c602cc3f0816b026604bc0b98bc3175a184a59bc179166e08346e68c5397862d8e3128ffb03752cde0bc8c2903ea373432b83eb17851a7e60681790c9a0c1434f8c5302f20c1459b8c1b19b52cde59b8b6318b12cde0ef861f023a2cda34fcc0d1902193434f8c939a6231760a482a919f51a7e3268c0d18ba077c62c820b03be328401f8bd10462077c6498c910d3d32860a48e1698b305e462c869898bb07940bc8c5d203d322619a839298a735dc60dc20f18352cde0bc8b370d32314c4ff85a11b4108e621380ae846b08e43088234990f0dbc20a4c8597a204bc10581b9062605aa640cd13190231ec72e4c8183be39a263dc179041a407a638c2fb027108c602480b3046231b609980928d3f0ac414f869f18cb008c0804c618046032414f81b698bf0dc42bc8fa50a3d317601f80b30416025c200820d02f20c940ef8e9f02e201bc27283a70b42316e21e82c30d0131662d08f1298a7168474f4c4f82823982620c3eb00bd30e61e58ec0986f0cec1c34c2982ee00c40fa902700bd27fe01b817700fa27fc0fa4c1b863206e2606c64d17fe3ac2603c341067e176a400c0490466104c04b47e18466301c3f082551001301e0248233012e15d442e4bff85520524705469f8166025c5ce81b68327064c32386568d3340740fa464d8d32193434f4b81806e084c806464d8c9a2e0234dc35308ad193634c81790c9a1a6c6b7820f203d1a6e0bc869b03f207d416e820f1b3d193634c869f0c9a2e0672189d582963b52350c0471701193634c864d0d42275472789dd828239c24eac1791fa6192c66381f905ba051471c46a182f2046c05986a11a72393c6518fd30c963f9c663862d03ea082c1068bd11d3a37bc0248bc3012e024c08281130266387c77b8f25029a275479346a182361a8405981791fa6192c7f38cc70c5a07e40fa82dd041608346838bf517a238f46d980491786025c04981130266391c72881531ca6275608084ed00462e0c0b846a182f23f4c3258cc703f20b740a78dfe8c9b1a64326869f9dda39144e88ec48d37195c161c53103750aee15d85cd0585193634d864d1da91a7680d83928d371a640bc8fd30c96331c0fc81f5041a277416e89d48d3339040a58eba8d2f181c7cd464f815a193a349c3c91f0d180e2ee860280131a74004468f8d3a1a3a343c69d0d0d191e34e86468c7b1a7431e46158d3e))) (q (q (ReplayFast.packedGroup 6 0x16c02c90638a021522001c0030379418617982e6a0bf10d4614cc290d01417601f80b100dd19f620183e906b619ac33e505b814605c282cc0a30142165a82bc33d07ed4156049905385ea184a121c34b0bb5088612182210306080a197c2cd065d3a7e1778e9ea023015c808505180f604b2827c60705de184a826c5e70be9412e27e8512a0931454823c5af0bed2f765ee82510b1d41163089043827604e40238096a07b140428f4e538a42147c0288e52a073160c27f856aa06b0c042be8091047540ce1b3837700511ff600787fca063012c04d41b180e201cc2bd81b1047940b6038807304ca40a60d18234a04f3b446cd820f1dd1408e06c8fe69b0b084c6c2502180ea13326b2c4050806359280fc5ed1f6d407635c84d50d79406e24c86c2a0330d6428950178ae6184a80ac1ab0a41404e6df8daf02423562807c4910bf1403603a843f0886133c37b500b8aea3ffa803c0cf1ff140162548466a007069c11a500185f201c403982691f253ff617d80711ff93ffe03a8071083136ee27e85149b5b07c46abc0731b5a355c09081231b75355e6d6807100e6355c08f8d729ffb059c09d4ff9892236a27fac3e70ad53e0e2498f829fe701d47cd46a79fe63fd435380df0d653fd606c80d70e1d3fce35186cd01ba1b5a7f3c44109021162744c1f107ce3a227efc4fd03e23e961f385709f47110c24980dd08b13e86038813a9f37111c2674f8785fa3e1a7c9c577047536b603880731ad638d40928dac9f0f068c11e4e238bc6388a742c2f91d093e0e22184589af3048c6bc4f7f9bce39240918d969eef012c04b4185830a061c2ed4f73817602ba7b6c42707453d6e0be82009e67010c0374a3f8abe156c51f4a378aaa15642a88a369e5313f428b4f279dae3e326aec40508063572792c255062d3bde016840500fd3bb602680fa9dcb3f8421b4edf988218d2634cc6900f9306e01d8c1a9daf01cc12580ae9dab01440144ecb82ee08440f94ec18a0e3afe2f885da9d7b028c0508592965f095c59781f29d7714ac1c94e63883e398a754c27905fe0a7a752c0b5012d3a7e18482e89d3b110423d84589d2713ec28a4e8584ca0cca73dc1a3053903f62f78fb681f303f400780f89cf317bc2fe4e77869e115a739c5d50a3d39c62238fca9cd313641fc4e67888e119a731c343073d398616b8f6e871715cc2d643818702004c1c54e5d8b9e184a72ac04b081e394e19e83829ca3111c2344e4f84f63e32723c44708d93916048813c9c870de42364e4184de169a71ec37308dd38be05d8b629c5b1754290851f00a20cfc1c14e2b833a00a2711c2f70c25387e13c82a09c2f0de42924e1589a6132a708c47909dd38162ad85f69bff11fc22c4df982ce0cba6fbc49f0bf137be13a82909ba714140144dcd8c2216926e0c26f066536a622c8da18b6217e26cfc0ef08d9360e2828503005135ee7e3845684d7111c268425f84be09aa69cc2f30c2534c62f485f89a5713cc691c165015d347623c85f89a2703c41514d0781be04aa663c47f0bf132f60d5829c99630c1418c4ca582fa080a642c5e50bf13176132832c98b705740944c4f89fa15c2625c443098d31263088414981b0cec1e7839c97ff012c04a4b8587f60ffc19e841c8ce718cc33949ff86720ee44eec393170a018a4eac407007202024e8c03f012920062ed81810052140c0db453f8072102404040bf817e14fc76547e1817627fc7ee453f9c8614fc70882a913a914fe0a48e428a770c9c0b841b98bc2184a0b9c5bd0c2502fe0b98bff017e06e471c8e47021237fc15481451c9d06e605f8bff037205ca158c03100c506e60dc8f850fc108b601280c5018e0e9429d853f0bb506e611681b905522772116cde5021e39a20dcc1b91c0a043c6d441b9820a04246e040bf97fe05cc05f822d056236cc65e8e47017605ac08e812f03b635bc0dc8e3c856302ec08281131c8e37fc728832b02e213b472981530552393a116c0bf02e608b45ff880101763034158461f8a16176a158cc49056202ec0b5811d025e274430f4c49865632124ffc32906562f440978047045e08ac4ff85e1195530e661c8105022638aa61ccda9021a37da400c0bb100230361228327198a05aa400c2b1181a0aa40a48da9005e40f4312880100c5187e0ed861e981b0cac05d8171029637bc0898f2509da05347934bff97fe303468981411a0d303605f8cb103c205047344bff817e30e472380bf187230345ff8c84981b02ec6068c84987330e40f08d069873078462e8ca48c3f367c0dc8e9c845b39041168c4e868b0d1c1a285da845b3ac430f8d1d017e05cc6638dd3045a360c19580bb02d6047462d802d042201f431a83eb1872018a116cc4b189208b45e84cc7817639040898eb11d7a0cac0b884ed029a3afa660c2ff053932b6603838299570ca43094ca18266184a5ffc327048a33125b1cf7909dd0ac64e88ef682e705cc765817317fe0ac45b180be981f02ec6074b6383b63a240ba8b631f252eb613c829c856305cc05f8d2303c23b2a0b9cbff017e0ac40b98ca1207a18945d64ca183b640fc7c9805f005a35ea0b9d03f1f26017c0338033005e328405a8e93136232ac09a817290030f2c717417382e60f2c7998cc9100132ae1e58df89943076c1e58e9e992700b41df84090ccb0184634807e8b0b) (ReplayFast.packedGroup 6 0x82405480289ff3037c6ff4e7781be3fe24c1c5c3087e260c7ab822709de107423c8e76930725cc8728982a1d305f429050e588f6181430982271af534e626585c30c0a34e2870d0e121ca439e23f8d30a1cb313c59650e395ce37fc59f50e1989e2b6a510c48f08f628820d9c37d0366149286fc47921bb117422b80df088222aa86dc37107b543662db8290a1af233c06f8abea1ab0df420e50d383160a52868c0df0529433e2f385f8a19b069c29350cb989e2ac23a8c1a7047d092616187508307060c1248208a193123c248847b1445431e247847b101517f625985fca18b1214410496384ce16b24afc95f189e258a861c459218316e414850bf849a164a170c5710b6e13f41708934a137123c248894aa0ab181c82a4c5983523162630c0c318c1039601d80e4a0cf154435042298c1208a233ec3370cf908b6213822c93a301c44e8453b817614ea01bc03720cd0f0e84d83c2947f154451f50bd848a3dca85dc2f51c8942e62ba85aca16f153c749506984f641a2111c24b044506c617e81b097df09245f750b5a14a42b404b50b3809206da858c3fb07f2111c19e846ca15f07842d550ad8022004c855c203015a0fe2263c5b5098d42a630890a7899617647c650a58142028c101802707f1428e214824d015d428627f8570a13f1094606509d819e0a5284bc4a909dd424e0b384f2a1230a0415e4fe781ba3f9a847c5ed0bfd422e25684670b9617f2834c2f105c9039622a80e498db02cc6364fdd8bb20b027cac27b05e20b9a4eec4230b2309342c8400393ba000a71dcf131e4215a47684d7986b23ca2620cf4f11091b1e6208d791c751ace36386b308fe1ada79fc5eb0bd22ce279ec5f107413cc62ae85570ac22c7a791c3b320fd39d65218583149137d66b88f948d2735c43498d4a9ae30ecc6fa4d4f956a0d6453a4d498a9e15742ad8a40946728e451b8a3293a30154058864c90df02c44e8486b90d621bc1ac886c9a5b111c2654d218bb6301c68cc50900510fa619b840307d12ff60c18bfc9a2f02cc7ee458f807a0ef4288835c8b1b1634056858e9a17376467181dd1b953406025809299bb1204243848d15491aee7c5816a8d43179c2fb41bd8a7206f2161c2c31a020ecc35d42c38d760ecc16186a09707110c22b47e189960ffa206c43f08ad0b0e0a186bb07620ecc1d38f3d0586103468b9093013e015400d800b1e6241a43f083850c2615ec04b8cdc8fc33cc484980550c26104c66e440d85861aec1d883b3074e424c79e8055081a3cc43f08cdd1e46104c0b38e748fc33cf41d386bb07620ecc84980550036002c1c28cdd1e62027c0058f23012e059c2bd8e748c97192c0dd42e38c9606f2161c6bb0766422c3f08f3d006a0b8c1618d1709da01540a88d4e85870e9c849801b001600642068f31210641a419586131a160e14200857d17060ec41d9805900aa348469682c31a31342e1d883b300b2015428e8d211a9234b468c8405058510361d98d1685c70e9c20682e3003602ac29b86bb2126184c1d990691a2d1036055801b081a0fe2171c6bb21160ecc1718d16858705d4161906685c70154276814902a2342a111c2e304453106092811f1ae11aee35d805b2122310484b86ba9a8b39441c14c418d76351462042c3858618d2791c09f001605ac049809508263e2a6a2cd451e460c9484184ed0796016c0a88f3e9e47351402d83cb029e3c8a6a2c05b00ae3512846c255063941fe1df908ea0f3076c2904e75813e32840b54e29878a32ba620c6bb1882016c1e58e749a8b0f2c7144c418d760f2c0a1805b00ae38a2322cc410c8934460bc86188d77015402d86bb0d26350a35dc05500b61aec02b8cf91a2213b40a88d449a23015402d8d1100aa016c02b814319f13fb62ea846c99cb0de4739846c8d77015402d83a70d7641fc6a147e19fda3394350c05b00aa1a8469d83bd1a8d1a8602a83a907623502114c7e117a208a43504fed877e3fb2833c21301013fb61d98ce500b6423a674c5732079339679e908b074e006c00b800b19ca1194846838701f60a6429085cf20cd3396672805507660ec46744ce580b60154672805b00aa2dbc84583a720cd3cf679e83b320f13cf602a805b212234ba798c0ab0152006c29b8fed02350f0e1e18f2f079a3cc21e1c3c31e79426e1d683b9076e3cda845c05b00aa1a4c84583b3212d422e02d8055211542660c78294a12f016c6fa50959a8634fc1d58d4aa127006c00585e10bbe0e1a833c46520ce4236232908c86470c8c5b9509187963c2a847c3cb1e61423600d800b070e15e41c1508b9f2a352a844cd431e5e3cf61e28f3ca10f16cc1484df587920f2c79e4ce599ca0f2c6fa50858a021482833c017001603ec07b854b8bc6419a2a3c54b0b92151a841c09f02e142062be8091083941fe16884b8a0fb0bd4188507b831e146283cc05b00aa34bc1d88d3493bb001c00089dc9a03016c02b80551a020ec467c4d1780b6015468b83b11a2141de17a8138a0eb15cc28f50738c3a189a838c4fb0a2541be339807e9a9f0ecc1d88d4ea0db15ec30947899f9e096235dc6bb20da1e2424e8754a0db121c245875c8d771aec35684830d6933de699810b19ed41ae0818cf69b4f41ac084810f1b4d41ae6df81051c0541a604f817105f605b2168c2d101f9419e17f8612a0cb)) (q (ReplayFast.packedGroup 6 0x17c428f85db069e1032461c371083a147c49385d721b6016c4614e1186fa38aa461c5df06e2107428f85270baa172402488008e2f1c5c708913b12c6181c8b4916d11860bd488048c390fe21c4465818f11860d3c85c841d04a601dc10d516d8c0e2c9445e82f503f144fe16888be8e2f384489d83f112c61c5c8b4916d09de270c23c913ea2ef09bc85c516da26a45b417a91739216132c2ec82e70496080c00880878032021c76b516d916e124489f51699c220f8c4e19155a15a23024e1c60713851c5e70886070e2e270c43f47179c2244ec1f8896307c61c5a4e1c2f522a91c5e856871690f709c42d54717850244d443d871705ea242c173824b04063c9c0088087810e270a708c96322d238448b6917322ee45e60c790d0a2ef0b44494517596263a74572517385a22c928b6c0df1cee36a423c847f09de2b3a708c96322d238441f190ad22da453c16889f6a2db0a041f1916d22e3037c14a82910b6e15c40f7820d062e45be18282eca2db0b4448f4e11a2d2037c7089157852a0a442dc85b308b614442fb4e11a2d2037c8ab8e111b5145a68b4899aa2d70b444cc465b84e2196a8b4c3e3215a26428b3c049013545967f2821b0b02458e12985aa9157063c1ac88ab1196230e28b85b509f6115c461847917d922ae28b85b51156115a807c8c71176179c80748a9a2c6457c454913ea2c722540c79099227e458622a8f28a2bf0d64627840b042235e2485c2f5214d090e1a4824291eb23d448e835908b61104485515da10a151c0e785aaa2b7062c8425159887e132a8abce771619454e84c8a709d9738442fc41938846373203ccc4f06b2102c6bc807b00f205dc0c98ecaa2830f8c856d1411fc942ae85590ad216a454a8aac4cb0b86184a8a9c2f51385454621180aea29f0bbc140830905cd45362f89090a29701ec10c513b89960d2489d50ab8046009485548d991b2262c4a98359229301ec2055147809202528a2c18b0a4d450e06f90c0a28316042d2513f8bf216c42fd8f4f08ae1444460513d8bd227ba89dc3f92273108c2d2513783160a3a6e3c1ed10de08fa6dcc93507f1358e6dc8dc70242358a89ac44f099522a623f88a8a183430422d513388f239e2898c44106b2115a897c60705023b02896c343083e0fe2895c3d7008a0f7a894c4230b2d449e0d38236a24b27c47a589ee83670bcc0d98f8d0b8a43aa891c2510b51448613485aca23f01bc0f34fc785f23f1a88ec0751ea2119c234833d223703a4014511988ca04f288bc5e121d50b8603a82e10051445621185aaa2272b6c7a58af4a223156c2ae8a4685c30cf4170510f86f6367a885c2cd05751d960b584f287cb0b0c3b242e181ea11b20d9c1b305c20c0404883e521e204f477680fb047e00441208208a1e3008c0128209015a0ffa263cb0107c643cc58a43e585c206cc26390f107ca024418081ef07c615c42db813d019e0a42884c0cf08b143c655e8607060243c48844ff99ff22182884c3e522122c048858b270ab617ec886c49910c1442e7fc885c92f7006c4bd51098c0e0c04880c1f9167d43a6129831c9ff303744714a958bd22b6a263c1b305c2131c7fc49d984ce08fa4e1c0fb0279260e0e4854692fb009400980fa87cb181c18090f107c925ee05583fe92bf0d2c1ff493782e204ea1f2c1ef07c6257c1f181ef07ca110c0488301027a033c22d88b3869e4202263c42307fe0cf484043e592fa313c4bd42e18366260c0f783e305c20f9449b8c4f2202131c08c89cc87cb07bc1f18937189e2bd2170c98305c222cc46681ef13b204641f248b38366260c17089c311662a54865c0df0c41131e263857085c306cc4c182e1126f061c10480ad07fe24d61a590ca830f061c87442e183de0f8c4af8937189e0b8449a897b023221ea49bc93712fa21fc08c8c4aa20b11fc567504d8aaa41324c1d1051305441e1b8903ca20b181c17990f18bbe184a870c4d509d5432e19e851e930743c40d981ef07c6260c87090ca9307266c4c18abca207108c2c948ab88fe22aa880cc4f118143fe2ad85faa1fb421c2fb50fb9e962baa87cc371219942fe28090bea1ef057409650f589f6153c28950f39e962b9a3a8c2650ea143c62ee90eb85e6181c30950e5919a2af48758ae6a18f07ac10e81e8a17f17b42a148c99192037c55c47d581be03743ea50bb8926431a7fcc2670b5137d613385aa8d2737d43494f3b960e2ce45278aed071e135479d49839602110c4c14dff82ba13aa69cc4411ff1087e21185a88367087c0d94d2b849634aa113c4411bfd087e03a83f30122087c180813d0996113c113823f02fa013487242278482082400880fa843f024418083f107e601d40fe90bb0276132c06385d920c2087c00580fa843f00a485e804d047d06ce26585c30b9617542278d39044e087c55e83f1217e060c1f981ef00ea0f8c86581b321ca05f42928371073a1534560856f21bf160c55b4b2b890a34c2113cd390306132c22785d50b96170c1f883f300ea0f8c113821f217e437c0f78545189e2cac59085830add087e3028613043e42e2877c17d0a4943b62fa90e38bd225e2113c2270995437e0d990e921c93f1e132823e9307233406f90e2844f260c2e1843f0c0a184c1138fc70b86184c11384ef083a0d3c86f4fc795ce3f1c58a847b08ad43ae06f8e9ca1cb) (ReplayFast.packedGroup 6 0x23ac1bd833d081e0dbc7e083ff0846419c0e188e691d744f47cc88ea91cf239c88089e091d713f4475818f0bf2449423c83d713c523b617a84fd0aea25ec2f0807507c63f94627858103de419c7b3910f22ca0d3c207836f1f82144c794855f0316063c636823d11d93d9e17a8f66a24b157c28a50558bd22b22444c88907c6313c0f78fe50b0241541828dcd05d1341e03c90a91a0e2b5e2ba85e111ae2b5a889c5e71a39341e8548d0700f13d9e2ec8f669a0f0f8c889857506f2341c68e91198bce17a45704d1d9ce634727e0c2f522324472636c60700460a1c6364d1d9a3a119a6bdd0a91af637d61fe833d0692459403c4d7b823a42a403c85e10aea35ec56bd0eb15ad35ee8a690a907c63f942c08df507c63f0489283e31fca16042ba815d1af54596233916388da11e48afc0cf210d3f061f18fe50b0227d448c818f1b9a3f028aac92708394536854914d07f6108c6fa9154a2b3057418e5155a29a0ff401383fb015a080c2118688a29b01e42f0857521d645328a9c41d124e0f6a8a6c11d15ae0f8c10c9113a2262c3256bc57509e6436456b50a99a5a01e2149c2932152145a8a2c44708ce394419e804f07094506282819d0a41421e84385f8a27f179c53b419f8a0a067c290513b869e3ca262dc07b18b5070e0e18546a203157c45047ef8fde3d4c4b750d981461d92854c34f019e11b26f7c47908cd34860678dee98db17c46904935809a11b20d9c573126901e603c81b3157901e686c8c6d00f215d489c90a907fd43be2b985a4a1b301e463690ad87fa42a61a4834b214f177430382810bde176a625cc4b040541568b1831698db01e410c8c6c9a0f15cc7cc850122ba147c211836b07fd2a7e6838a9e9a5715cc49a83fc98db06cc5618079036631b46958575228134ae7cc83fb0846260c69550539e962a32807c28105d93fe67a58a8e9a57419c55b4d07890a2a1a636c1b315612f162ba85a4843315cc10c440d86b22e0a0d9c079036615d41fe83fb0aee02b401382030c222f120d9c1b318da10342ee88d7119931b603c81b31602266c7fc8b3e9897141487748f5933624ac59f88f5162906ce0d9840d00f208642ee83e322aa235e3039052836706cc46b807909e644e456bc97b00ea0ffc5c28013016631b482a80930b8a3e3469582e6955701441c348d780f2086446b4a6b83de3e324c5d0cf15f524862478b82923b07248a649019e9625e246bc1b3081a01e41f188d71202110c261814d189524065788b0715ea244c47ac49111b3063c7a748d7910a264417a8c4f03de2f12461ccc51f5522f623f8ad4915703746d447cb89aa2b6a206c079043210340d9899b01be2c9c84c892a836701e40d987ca88b70d6422d440d881a037c1f185a50b0222a686c856a9143063c6dd48998166024a44ac0d90ff121fe2de85c10a8521c62fe91288f9744e41fd440d87c642b420646899b9a2f12206c0791322086649a913907fd01e603c840d0aea15cc2bb861121521a243e58a531142240403d8aab031e248410c47cb881a15dc2ba90a900f2229c3448079081a15d42b983e315621f2c0c78a5900f645923e5c577120d1a264b48079881a15d42b9857707c642a403c8689117a21fc43888ab11311a262ba85730aee1a2446c80df2132037c47a468994d6262c48e807b01be04b456b81551d3a230a03cc3e311ae1f2c8af840d0ae615dc2ba90a90d1201e446b913f07c622a2344c7cb00f2225446b46778d1219da44ac07b01be341c0a0812c8f97235c03c840d0aee15d4854900f0ae615d444a818f052a03743e5500f80f2235c20685750ae6037c8a948d791ae103430883e31242313a46bc8d708190b3e1408e9f061217bc1678bfd057924860f790a691af15cc2bb892091a709bc2d54079a01e10342bb8575215210342bb83e305b615cc2ba886911ae01e446950a9a15642a2807c3e3081a15d42b9895722be2642708c4890bf1230e2798b088e2f09c42d6440da276258c20688c30e2e021c45348c38e2e103403a8963227644d446183f30492374c08e85ad1362384420e4cb7863a32dc10d4dd38a4e14841be8dd29f830a3c2db82750ae215ac0f785811ecf0b942d583051f8135ee87485a8996f049414a471787c6103438b4c4184de0cb238bcabd215a2ac2206c96322761c5c03a9135118635ec20645fd996e16b2206c96322761c5c03a9135118617f420648bb8b4a3d9c2d6440d92c644ec38b808700ea44d4461840d11762244468848f201e42140c58c409af735ec277408785ea44d41f8890b099617542ec869705ce1494125837d010e080a461c60706e2230c85dc51f0a4e0bd42eb8696881b44ec20684ef0e2e047403a860712c644d44618d7b896e16b426585cb0baa41e47db45b58be20b02206c7170bbe413c20680df0b6a27d474e89ee8b6b10343038963227601d489a8717023a230c1f185b48bfb17bc2fe45b58b6a2c5448c828122e116d685d80df22b21162206c60712c644ec2068075226a1c5c08e88c307e20f8c08e89a1130e266c4a681f9091e37342d68581048e15ac2cb85b5210a26c46bd50db88b211742dc834f228a0a4a206c40d01be01d43038963227644d438b811d118639dc6d48e2b88fe125450d440d80ea181c4b1913b226a1c5c08e88c30bbe181c4c3894d09220a047e289970a02)))) (q (q (q (ReplayFast.packedGroup 6 0x23221a6c1f70e3e03c487d89a101de03a417a90bf161217642e685d7050e119c25c8df500522c8c4cf8555069a265a591c9a10fda43b21a6c3990a92150c1a681c722052c260fb871f01e226843f682f5217e03bc0748b2308ce12e488385050a0614045848f81074a01541ed51078bbe181c64285daa20b02a410147eda09a1fb4246896c964717642ea82f51645413624f84850fd51c7e23784b908da112c22485d505ea405c87d81f70a461c7c7b18df580aa016c1ed471f9342172c23c871f20ca06746fa497592ea3d4c3fa471f8e3e41344cb510185ea3e7a6fac1ad1ea11c7e0d6871f1be943ee17a85731f81439604b813ea1bb0b9c17480732159436e3f18487121942fe04e81711f41286e17a90ad11d9203e407848d0942286a407c80f091220c2856c287051200a280bc07102793e7e09c813d016605c268ec3e71e9530ce1208202967b06b42914b11869a00a2567c5b30bf129fe2ef901683ef07dc53dc4471a5a262e267842109c1137e1bc83fd867a0fe20fbcacf03ee0ff41bc837309be29842168a2a89bf137c4c5837306f20bd43038a7b196e29fc26a844509063d74507498b86e629242418ae689bf0dcc1bc82f50c0e137c4c58a7b196e29fe588837914b929ee540842d149d262e8a7898a89bf0dcc1bc82f50c0e2cfc53d8cb714890ff60fb82f50c0e0ff426f8a61160e32dc61944df85ea137c23c846f01de29fc23c84670baa10fc59e87910f263d440bf8522967b13542438f5d103d29fe573848710c1137e26f8b3d229e34744c5c4d51e9613ac1f389e702be207a26fc2f50c0e32dc5408b3f07ce3d2c57643fd87fa3e7a0fbc1f709be0d3c1bc83731572262c1b98ab906f229fc588c431085a293253fca7f141e15842fd4ab9890a126c512498b85ea457c58890ad1572262a856c3e7081601dc09e4b118ae642b48ad8f4e89bf137c58890bf1a62347652e843115d52c462bc83fd08362c442f48d1c96231e4404680710af22c4285fc4852177127c41d50ada27e17e20fbc1f710c129162188a44a1570bd42ef8607202d3c467888f01080e3662708c5f1039214042a24b1388f211ba567c2f50c0e2b3c1bc837314ce28c42178b19196e2c6c56a85e91c212b3e58a8af105ea181c5898b1b196e2c645678a6707ce40e458785010a46062c34b8275051d32de2b981f896272c5457882f516262c645298a6707ce40e4587850122ca1764591c6970a452c4e2b98ce922262c3a588c51f161317542828503223611b2571d1370a452b3e2bc90ba95730a042b9869721092a862a485451443109c1ce44df8ae639cc8b243fd87fa108426f43fd85160ff2263c579220d0ff651084c705c20ff2531c2f514c50ff66968f9907c60ff448a830f220642fc550903915f63d2c5704aa1a1f62c121fec2f50bbe181c1f186130af20ff41a4833d225e45945a09039167128861708a21098d298e7b388c2944334b458c8f9905ea28841f19039122a0c3c88190bf161d28862ef86070c2615e41fe8349067a459458d49158502232617a82e6916f15e41bc903c8f470c140aa831a898f44043d184c7157a22dc55c82d1119122de48a88b722f22c22485c255196d200606781550271131e8808b15098e242c1a484cb1645131e88082f5098e44d41f891728f47445c3d1834f22020b841f18a2114c642b44004a63922a22dc8a48a629443445c3d1834f22020dc45508abd14420d3c86e4ab99cee2332550caa1228622da529c5df0af2235a485c3fd2156242a516c25522b120064008ab90862294a3d1c7a3222e440487248c99196037c8ba480191923a7457147a3898e0b8488b910100ea2a8458888b701be1e8c8968a63085e28b41eb847908b2110456747a38af244d486d8b130af21e8c2ef8607050217bc20e851f0a4e01242ea8800a1b7037c88290daa24b0c1418b511d8a02148a88bd101098e021e48590ab0af2021a880cd2d098d2cf653d8431167943ce1098294a15b10c453d4a45885a2912854c33d07f92c8e58083e321e528d6591855b0ac228d2591cb230abe2912833c48515cd3f0628f8f678bae14144764df5833a3d424f0c46f08f217ea480c5e90bed23ae023809291870de4444c5790a3d0b8603a80790bc242a44bd888911d62b5c1fd83fd015a009c012801306920b8410189e105ea230a444c901215222240e18df507fa0d241a590a7167d37d644490a91be9222603c90a911112b5e2bb90ea838742a403c81c3215a22264bd85e10aea235c89c83ff004e0094009834905c1070e03c85e10c0e01d4854897b038623ac1fd83fd015a009c01280130692278444482e091d723ac56b4a6b94d6313a344c5f10a12176a0e1c1c307c63f94627858103de1a226bdc18f1261239e0238219816a024a0e1c1c321520f8c10c8af316163d2c56c41c3a15235ec1fd842311a642a46bd83fd004e0fec05680790bc2181c03a88e70386240685489009af742a403c88eb03862b5c480c3e31201341e5fe82e492032604480898698db141428f48ed9f1a0b9c1258202838742a403c88ed0385278684982e091db23ac1fe8027067a0d24009897b11da458c88e48ed91d60ff40138349002600944bd82e091d717842ba904e91cf4364444c2f50c2615dc10188c2838742a46fa8d0700f242a42ba8d7b1112445c476897b1f32) (ReplayFast.packedGroup 6 0x374861494781ba0a5249ec34f0a2d24de24384ea8f57232449e8fb50ff107e62ba81f88e27262c265470d89fa15b234dc2f5128e23b22d9c42304860ffa11cc05b0471123e0c7828e850f181c4768f8d00460a1a228c5ad03ba0f6a167c34507490a1e0138451030907de00880231ecd07ce09c813b02ff011c07d408782fe07cc62581f7059e1c34043417f859e312c14381f30e26021e0bf8086859f123c0f982f504f61a5c5f48f8d1f2a177c3038a590c260b3c4ad87ab02e10b3e26690b5214a24da143c2cf1521021e2d981f7010e0a1c30382f503f2138405380ad014610847d59045099e0c942e58fb6859f0b3c34d893114c21a6c17a827b196e1a5c15180cf1f2a0c14167831704aa3a745744a61891e07cc16782f504f61a5c7ca8f8d17d2177c52c8a050d370bd413d86970d350b3e17a85f3050e09ec34b82ce94b30c94827904501464294509c4e10999279e24e8a16928b0b245f442cfa00e0a8a0f9c2f5059e17cc0f9827b196e251416785f303e609ec58c89e71f2e27d24f3c91904aa44947ca494594a60bd416785f303e609ec65b8945160a10c4530494583ee0b3c2f981f3128a29642188ac0928b1244221827b05ea207e22c8571819e0d36164829e859f0b3c1688b3e859f0b3c5838c4b128a2602167c2cf1636312c4a28986859f0d3416781f304f63e5a167c2cf069b294c1a682f5103e07cc3e28a050f8624c47ca8571060a3c945a0481f989607dc17a89e7103e25a24f3cc4b088625144ab88c91eb9251617a881f84f6207a490c42107f5207e16b8cbc8eb306ac291434d94a60d32247c2f504f615e44a2434d85ea07dc1a68e2b03e50d36625848f142615e47ff834d06d61d644c3848f142615e47ff834d06d61d6462581f712d2123c50985791ffe0d341b58759069e312c4c08921189625323acc5790eb20bd4727469b85962fa2247c69b14ce07dc34d8a590d3629847de869b141e123c4f38a5d103e13547da469b88020bd40fb8c4b0d3638ae13d8e2a8d37261c4c0896908861a6c4a64f6781f637d2625c28b15212b8e6fa8acf809604f22d9c2f5050e07dc7b382810b66429a50dd0330a3d0d365098579069a286a548c2d1050d200622c880109d526661a2854892ff160c12a85a2928f0044011894692bb0ddc2914657869e149a2d9c44f11da00444a3417f8af20bd47e0837d1ffe05fa144c0dd05210a1e0fb8a5303e60a1c14485b312aa2614218899c8b6716cc0fb82f503e60a2404384d312d2195c4b4849109d5256e82287ab814613822d9c1f70b660a268a782888caf0554803813885130a2432b8a5303ee07cc1438b4108622a0232bc28916350a1e17a8573050e021c32b85d9099e06cc38fc42107f1195e7c682e70496312a144c2f503e63d9c52981f70bbe181c0438657050e184c144871f060a256c48389eb1e4a2b0238fc2f505d201cc7dc8faa85130bd414387ab13ea246458c8255062e0c1418e8fab02aa028482242879ece15cc83a894506ee0d9c2ec828705123e041fc84ce8caf07cc17a8f6714a61c7c32b895b89222b3c6d480cf1bea04f40258ae2810f021c26646578cae299c518842f1631195e17a8f6703ee195a38fc1f7211629642168a188caf15cc7298e2d099d07ce0f9865712fe07dc4ad90e712d5195e0fb81f30cae259c5298955130a110c4cc871f1eb9195e0f981f70cae25a4248828103ee294c0f9908312d1195e0fb85b392ba439c4b645718ae625147e08287051240ca0f9ca5303e62c1c2b885b3163611ec57645b3a1f615c60fb8aa51576295c1f3905283e715c42d9400982ee002432b81f28b672a442d98ff89b43074c1ee45b3892236842488457069e17e42d985e715f6140457150d582fa30ca7fcc1f715352b1624c88aa952307dc54890e7158915c65298ff921aa15c287dc28121054356140849121053afe17a8ebe8ae30a0458a82f514ce0f9c7c681ef0ae216dc86a50e58ae6421286ac2f511da004414890c9819e37d284dc5730a4d3fe684d908b03ee2af41f38ff8a13707dc52c508b83ee2a9a34dc48f0d35420e17a844308b2033c75fc8ed002237d2715cf670d2e23b400880270706148a6fac139027a02cc04b4cb78ae62512625cc4b04062c8e008802707052c262ef85011d7d298e0d685269437147c2828503143505fe17a8f670af2147c290836b02fe286a4bdc97b0eb929162488e2a942715e404690d492f7124c24b8a2e92a7127c417494781f644023b1c7631296261424789668ec71d8c84d849b12811d8e4a3849512b91d764238815091e20b23aac3f10829005600a90dc89bf137c8648ab9105a337454644df8eaa38ac26f4759830e441450d475595062a942448a128e9f007c47644df945e11f4569407980f21052219c10105750d364bd841483ef0d3426f837f06e60db41bc82f503ee09ec07890170546068450d82c30e9e1d8c3ae875907ce3d2c3aa41f7869a0de41b9860705ea137c53f81f70865137e2238d2d099e108426f494591da061c7c6493f89fe160c2b6471f89aa25da1a6ca7b05ea0d34531871f04f603c414f846d202e0a8c16a8449089606d47b1809f2106439238fc34d21160d340fb860705ea32dc5318433930e267c49f84330e3d24fe52289529193260426a89788e3f24fc4a18d1d12890d36140834d0612)) (q (ReplayFast.packedGroup 6 0x13c1c180fb04f2301a2f7c5ef0699031606280c70bb50d3614282bc865f05c409b4317810a04ea185c5e715c101e618580ae803301e423c80191f5a021a00cc07908f2021c17a82810e9e0c5c2ba84f709de059447680191ef10c5e03c8479010e0c5c23e832f14920d32197c07908f20c5c043847d069a0cbc47888fb15132bac2448a4c91f723ec2ad88a0869b021c03c8479062e11f41a68a4f15da122c433431780f2125c18b4a6b884a0f7a18bc079062e44cc498431780f20d3418b4829a21a20a224bc49708fe126441d4a5d891a20aa24bc82f091a2a3a18bcac305020bd45338a5d04aa0c5c18282e6869b44cc03c41ff869a07fc24b84811445299e55f886309022ba252ec9ed0902200a1f7c419170a0fbc7be48f19faa23c2524ca49144f122457348fb929a12244bc4801892a200247ac01d0f451f6e47a847f09321f6a47ac8fb091a1f62414ca89091a20a2400c4a1104111f673888f4869b2a34416848b142d07fe40a847d107107e6482890d09021f8a03cc1f9050201e440081fe80f301e451381ff069a297487685510abe17840438af11386253484b84e3085210942d583df03ae151c4cb4a5d810e12a44a6855f21d9289e0ff85fb03fe156c49e49938aa2156c4c948f586de3f2c237844909ee13bc0978f7d082d07fe47a8b3f00f223d41a681ff134235ec513913b08dd289e1a688f5134235ec84e49c3810e0bd422388ed004e270a47ace7903ff01e42f081ff15e20a0447a8ebe938734b473484ce91eb01e4230808709560d3447a41ff850207fa47ac9a11af623d20ffc607010e01e42f082f50c2615fc25481fe9337070416041ff810e0bd434b88ed1f1a3e9c00881ff17fa09cc88f498b86760e82495c423189517fe0f58f3303c910362a98b34869b01e4197c27b069907e6043816705ea0c2419741f785a6370203cc28103f201e47cb892a80f3270c0fc85ff131607dc4cd8913081a23e44c581f71226110c5c1834f00f1266e0fc89c30bfe262c4cd8443081a2e0c1a78d0700f2255a4cdc1f9138617fc4c581f7131623644c0498b85ea178c578898b0bf217a452e45ff9f2e241c0fc88d912d107de2ff81f69257266c46c892a9387270c0fc49f189860a724e1d0ff127b17e447ec5e915d51ea61ac893c83f30a040fc47a3801a03ec80b45ed925a063c4ce41f983f217b20fbc2f503ee23b22f6c2f511da3e5c0fb41f983f2453c2f645ff8aea021c17a85ff003223b22f6c60712622bb456184410bda15d42a589a1031e15d4303854b15e226845618c7b05ea1a5c476801110ce03ec06e8b9e8bff0bd44e182e71f1a3e9c26c8ed68bdb24c45028b4104aa116406787a2850f19ec33f41f983f217bc25e85dd05ea0a1a0fcc60705ea021c0fc89f102ce299c2ff85ed15222c0447e8a6b15f21ea45134a91895e13da535c9130d362a4247eca6b11f92a4e05184e294d72a5c34d908f1525299e17a82e70616299a4f8c60705ea07e448a8305061e299c4f889131e4a2c12533c2f50e9e021c4768fa7003202bc1f884d9099924f61ab8a0c8f530d5c2a9904a8f470bd417387a302711a6e2a78583196d070e2468aca82af13fc2b640878386055c043857195b63d4c42941c39c56055e1408157162a1ea434d8a7b0ae20a2c0ab82f509ba299c56a85e90bee38142af8b19038628c240fc5071a311fb62ba8c868f530b440ab8b1a8d371ea440f869a8f531ea434d46898d1200a23d5c48d109115c60ab8b150f5615c453587ed09fa11e417a80f1054611bc0c5893c94d71eac2b8881f82ae22f4553480586d211b23d5c5710f53055c6988ad48ae3055c168898502ae0b4417a869b01e20a8c3d48c7b0e9e15c20abc157100a419c5354157900a29ac24f84850f56055c3ed8479031e0a5479480cf103d29ae3d5880510032364698890e8f57453c40287ab100241323d5ca6b100212f43d54cbd859a3102535c15714f620145958ac8838715d40e18c8693d7063c47a494589a613aa47ac295051e033c2db893d08d920168a788048527063c14985ba900b0b44402481f869e11ba402c2f51ece0b9a400c157069b0bd4078834c8ae306a40cd84c31ea211b423483650971130e0cd81a900510e662f881c90a0e0e642a44157a29e1a6c1688157128a12442b888f51002110c65e8b83081a0d3c4ab807921fe267a03cc57500f2105426983e3098520064898d07130115c64a2849105ea17ec2a885711002110c40f480190822bec0af85f1100115c64f888050ae23e0a4a2c9071f2e25a40c789531e9d200618c830514d5055e34d82f50d2e055c24888011256251446c899a90031a6c0ab849105ea3e340f78c4f07c6133c266843f09a620020abc2f505ce0c144f58157063138ae168808716591a6e1688b1b229e0b447158fab0d3626845838fa310cd1a6e34d85d90e251a6e7d5869a9f7315d420e4fab84f63e5e17a869712893d9e18288671f622812715c2d11585341e0c7909922c23d3a65ec4911e9e2e0c28885fa93170d646bc898b08b932de6dd85a3041a1c32535c2c914d52bc62ba88d694170d641ab8a0a94d70a04683909094cf2bc453383e714d531ee17a802311d9312e03a9008852710fc1494a91a11e2bea530c04d18f5296623d9130926f135449b498b819e062c15142cb8bde0b2c7db495b8926) (ReplayFast.packedGroup 6 0x16ee08781091b490a3614685ba837b05d40de4c63831e42da611c11918c52d8e1b99074967b15542fb4af18bae17241604a4588f234c24f1c095047d27662b989c186e640f23a8c2f90ea108a6306822883ef0bdc0fb495f8af6433234ec5791c2d067e2bd819e837b14e434e81bc8ebb0efc01980608eab43cc18e46ad809e3e7407b44df834e421225dc04100dd125617e8e7a838f071c2a244598a3e4504819441b85fa184a1f2c04f07050f0e0fd82e8873f09dc06b8290865f110c185c0d908b109261238f728367140480a40a9850a0a0c2f890650a020e648198b3d11e1027e7738e951702365a02bc5df0ae6015c17f81ab1ca5015e2b9800b00ae0c0404881a713b1015e005809f01520de402b40a985861d9a04fc5730bfa169467491290829015e2b9800b00ae402c2d68271096e2d8a02bc00b06fa15cc8a08af11d86027c1bc88fb0a4e147c2ea85d70b9211b407481930052015c05483110ec5064e03880750835027e0058ec306fa12ec0c9801700aa015c04f80fb02e209241f282c3148a1ab20c9c00b06fa15cc8a081930a3e175428181b3057200a489a875509c10ae603a84ce836715cc005819315e23b0c0d98414855b0f0c84a41b38ae6147c4af81b3015a0e7a0c9c00b1d860df42b9914106d60cbc0c985d50a020ab41d084bb09be0c2c4f141938326002c2b9914106fa3b0c1b5832f089e0ab626783f109c244d20c9c5730a42062c578849500160dac6958af10ae64504103800b06fa3b0c1b5832f0976177c26e83a10eba032c06180c903263e7c30585db055a0adc15c8e491e323b3478b8f071df23c3c75982dd097e14bc4e0475d80160dac57885732282081c290837d1d860cbc00e834f0bbe23c43ae85cb0ba21d8c61181db039e2e12611d12319891d8e61182be8ebb0334067830b157112563b1875d14061252197c0291d7e01c404e832e832739540c9813c9db7074c160458b84c6162c2d5419383260ffa1bec57306fa298a761c5731f992bc600585df15e1005617a8073014a331400a400b8ae6177c00583011cbb069c729ce5d0a4136ae2808d2b8be207245504cf58162025a47dc50306da147a258c2fb02ce3702055c10f020633d2005c5730b5a15cc0559085039e33a4005836d0a0217c455040aba15608140558505033a07041418188815709c42b990ab04de098c1cf8f77001602ac1bf836d0bbe12c4074846508c63e046d588fb026213c426784e2952f1d5c3644a918316280a47dc61302763fc408d44b18ae642ac1378263073e002c1bf836d074223ec2588479152232dc69582050616293c59c8a81167e2c1c5768af907ce0e3c76d4a919f02394a258c4690b9617542ec84b10a4123ee2b985df0c2618146958a90873f149c28f81cf03b63b0a055d0ab040a098c138826f00160db41bf80ab073e394c85f8a9701d2119403786930ece23c447d802881570dfc1b680a7015623c447d80ab06da0dfc05384b91491394e2cb8dcc995b175c2e482be952f0dfc6fa48fb8a0a06740e081888eaf123425087568a8320842508a10801715cc2d685730016147c2e485d70a4e42ac13782630963073c0ed8a96801715cc00585ac827f15042ed401b85f6059c09f400b801612c485588fb08f2394c3058cac8017002c00d8382995b098c138826f0ae6177c1888f2b0a42175c2e48cad001a2d8a795cf9d039e076c21948fb896209bc5fa82531d82055418e88fa9d8312dc27b4e539f3a15cc2ef86130b9e3afc7298a9086170c2c2fc44b18ae616b45fa82711eee12c25fac573210a14040e48ef1035a2fd2258cec1035a07740e781db07060cec25884df1e323c1c6998eb300070ee429780029d83098c13785730bbe14842e785d70b9232b402785a51d82165a778c5f10a9131ee63d80289d8f174c15e4ec38bae172454b4ec1a0b604da75fc04f01f50c2e79f830a934b06d44d24e8f85fe04ea745c2791d8108560f882149b4f3a646cd82111da12d7e6d38d0f20d6338a314cb5f0c522d12743c379083939f61b6844908d939a60398f8c9b0b3b0c6c28e869c573b34773820f1b2d363e82c85aa893701d424d4d8b85fe039c09e41b3836635f688a83fe848309047638d8f04223a3a120c241041a084c6c542419afa083c7454205848208126d5c1b307f13456120820099cf41642d349b79d2a365c1098ee68c533fa4314820f16b514ce01c8532935305f410346ad99ce1ab224dc33d0051125624d89a9092a26da24dc4910935339e68a8dc319ce04246d54e0784d208fa68acd1519fa043c7034d158206041468a424b8496082229bc53702350fde1a483f69a5f040416049a585fe269268cc2510b2d2be657c89309a0f39f479583151de132de2278c8789961c7c26749e389ba278a63dc0e9220126967b1827f1349312e2f888f10bb52ae622e8ac2934b039c14f480f9572203a24dc49b13492e161608b358196176a58ac0a106212be659f81f113bd2a961d883cb1a5d2466073802884ff09f413f802891e30a0c55248df9c9223c476688df1df1244e48c891309aa243a552c2850051279e7e8811a92f71354547475d92f61d744f38aa4952f0c4415e4a9182363fc409c4187830e0822524cf51005203a423449e39e762c6a47dca0513f63f144f148f19df23b9c18a8e6a91db210426a883a8e9f))) (q (q (ReplayFast.packedGroup 6 0x185c3d085750f661e1c3de8d790eed1e8617b8f3b013a414c0b680f11ece033c3d191330f42156c362879d0f4e3e0c3c146179e5640b430b47a18d7e1e5c3d08f830efd414e17b8f3b1e560b1c00e800d02ce03dc8b88f6720a545c600e8327039e10ca829c09d20a617fc0e487b32266157c2a88760a0a7414c84b4a37a2661f042ad87b28df744cc380855b0df5185e052807500e2388c08d83270c52074c16f85ad0c2d1e8e04e801d001a3fcc3d1816b01ee28dc8b6c2f71e7545a605380a50b5633dc2cb4a37813a1e8c0b582cd013a1e8c03a84cd003a3fcc35388b1001a03dc89986c91bce1dee24684990ef51e8e7f99133014e029403a8071004200740069021099e04042e585d50bb2284c0b384ed002a0c448b487a30c22106416282bf0ec607240ec8521074a22ec1c4869307ba28dc3b05169814a284c0b38021001a00541888075099e17642e5801d02020b2415f51659fe601c400e800d22c703dc74780faa2c301c4747515f85ea44fa8a6c267036d452603a807106e2105a509c0a700ea284a6e4c211041e3722734c2ef1cd13d862be8f6092c7099c4b18f9285af0b5c80f456d89fe160c0f8856c9f2701c40398f92a2870bd47d0507f877241fa7ffc5791ffd1e6e39881f10f3544fe1408e68a27b0c047d0513b80e60a04175513983b21522801c07100e6400a328c6910ca144de1338234a2670b443e2512f80e644ba62ec2f918b944be17782e89c9f01cc1788e4ea2531c043dc81f10e75449616e873ca24715d420c4bed97da1ec26e9c5791ba5258e30889629f8317242e68fc0a23f099c889c5770b593fb61bc8fed0d39411e22684ce913b22745bd48ed8bba17842f1899d11da2afa4c9c0b71e6525de1d983bf12ed26362ee85e1096d262630685ac92ef447c65f489d876632fa410c993131215544c647cda082151235ac5b7051d15062a086b508aa1f3406e88210bbe20cc289d0470a2520862ee88388f9b17742f189770bc61a8624c87ea8a8317842f189590a8217742f086a1093e2a32350c5e1104115062f08a830d4217742f0854115191a862f088210f9a1ad42ef85c10b7a183c2ee85e10c1a041c0888113151a2a1484e87db0d422a1c64d8bd718322dec0b281e103b2077c11b8ef10a8a0e6c12690108d4317842ee8a8d0d6a1a823e6c5e10bc61f348898499113a035c4ac511f996a0144883506f881e0e221c8c391080a41ba889c5dd0bc6444a88bc40520bd444e4bb85dd0bc22a3406f88ac986f011461b51078bbe178461b51058bbe17742f088c4a20315544274e2f8fee063c4284ab3892212644224aa9914a03744414953819e183c2f085e3202e1a9a462caaf157e153c55a48318bbe178441885550ab62aa2418c5df0bc22ab42a88ab28ef323142a788ce8d6b17742f085e30d6a25dc8808a8c84c7098c0e281ea8d6b1de424c85df0d6a20cc2ad88368d6b1de424c849108f217742f088310d661ad4717477988f2177c2f08a850ef61de42ad8a8b1c5e254c5414e2f8c1a38ba881c2490b4938be2d68e2f09ed440606e8838a1ff126441948ed81ba218a3e6c5e10bc61fac3e680df104121264768848a1f717c416250f385a63102876c2d918b942ae2f08f6086930d2426483fea14f1784852c2c1170a040284ec18f209142560fe82ea978700445e15091808e026a845c1a7210715ec290506b86f2119a124c42904913bd62ef8ca1082615ec7bb4ced829205046764e378c2204ea6e1c5e11a0b18143094cf5807e33d2447c04f08cd137e2bd84de91173414445888e9b6b15e42934d75818e132a6b6c2c91759358630781389a0b04944474adf9dea14bc75549a795be21642408ab4934707c44d183e7134d340e126820899ef0b34675c1c903c9337e1aa8512965f35846da81211b85223e6ba811f1ad9222e0918e368e1f1c3c379818f0efd19161288592822b33dc08a81091c31006e0aa801b08ca13da2ddc02301e901f6016807c82c30bec09d4145830a080200dcb2f0286006c0b081411a060aa40a28d0482c30504675401b89ca0c4c00d803519be043c3228160803705545978cdf09e613dc25484ab213e006c0a085ba8037055427b847900ee006c4458d31111d41a610782569f9f3f3c12b5067870a009407a506585aa3dba19cc339072536c6016806099c312ac3004cdf82aa13dc232812502420b346d745bb9b620ecc66f40ab8b7602ac6705053814e3fcc2714b2f82aa178482980b9165e0404166828500460ccc198860b05ee0be415b82b3170a079428d8fd4965f0b34832417782ee08345975065828605046fe505382aa011403783d509ed41363378638a02b010407d5009816e05c2803c41f06860e927fcc34b099e132c2918d11867a1c7a171cd1105c53fc682e81e29fd318442d64c8f89b213ba03cc2ef00f241a4647832c8f131e24031463f80a218fc0db4fd580a206da7e8c2f105453f160d585011f830a74308852091ff03c4754434b8baa132c267834b0e3d1f7647f87dd09221f627d5c905122e124c3f148ff893e126447f41f98fb607e2745c5e31d153e8e05b816c9f2f3d442334f2b85ee3caa7b3c2f703563caa79fc2cd05f20cb279dc2c71f753cae1638bac9cf7014424d4e558a7214b47854e53995605aa70bc259086e1a14331439186720e426d2c3210c25) (ReplayFast.packedGroup 6 0x35cc5c681591c461d1218dc7110d9a1c2c38e83e7024909d63638b2e817f09d4145800b226601d400e800d06363fcc05f811d01ea049432984430aea0c743f686bf0abe1aba329c0bf01ae44cc13a831b001a0074145811d01ea002c09290871fe6002c899900b0886127c32987950f4a0f9c3b6465388f213da221c6b90d620f9c361412580ea01c45aa83291c7204946b740bf801644cc03880bf088604dc7d080cf05ea194c31086a88ca744cc00580bf08863e8417a8071026e033c23c849f09ee188439944438d46123436c40bf84ea002c8998071088602fc09b8f4f219e062c87286e0888709d40058071088602fc09b445b895213da05fc0cf017d110e899807100e61b7c46c8f4f0d96062c89b431b8516003400e80fb08b6002c03881370d4e44cc18d8443052209dc8ab872d052a44ec387445b863644cc00582750516003400e80fb00e204dc353865308b61a8c24c86d68ca7406c3c0445b8652355c05380a500e215a46b18295031643942cb431ba266002c18d432980ea01c45aa8db284eb002c899832904ea0c6e145800d003a03ec03881370d4e421a13ad13304ea15842aa832908b60c6c7f9828b003a003407a86ab210e1acc06b86c30d5e1b0426386530d6e1ac480e8bd48d671b4c37186e1098e194c36a86dd07ce3d2c36c46ab8db61ae42dbc0d7210d116e194913304ea156c00586bf210e01c406780d7026e1b7a194d1330be60ca43bd86b288871afc24c877e865344cc13a85610ab60a2c00e800d063603d419486bf091a1e32194c4791c7a1d5c357431d86f2064a18dd13304ea155400580711c6e04dc7d080cf05ea0a4413b82950e6e456c3bb4275a2661b142db800b017e01c406781370d7902fe84391328017002c05f91330d8a3d4c3c740bf8886002c05f81310f4644cc03a80710ab615842aa82750d7e1d7c18d877f06de105a18dcac5226509d68a486af0ec21d6c2808889069e0de422d8752826344cc390855b0ac2155438c8709098e1c6a05fc00b08861e8c0aa913300ea01c400e800d063602fc39087110e16156c2b085550e321c2438d85010e3a422c1f386eb0262059c07a86cd0ca601ec3538d5e82631c1c12a8768817f0c6c00581552266027413a816b017e033c80b82f5060204c42ad8561063a423435587470e7e03743298742863b033c35286fb0de2037432986f282631d3439d8307063102fe0058275013a05ac05f829104ee457c3bb40bfa266002c13a87a302aa02fc098831d0e821dcc2aa876f0a02422c84688f8863b44cc1f3874b0f7215543da831d0a02095484586fe826344cc3a2879d0aaa1e64280908b211a1bda05fc32904ea44cc005807500e604c43dc80bf0aaa07243da4131a266002c09890870b6f12343c74131a266002c04e816b02aa029403a80730aaa16dc18e87490a02422c13986ef1bb63b1409881f1227e1c9a2dbc59d11510ca600582750f46055435586c50d721ac436183e705220c742db859d0ad509d618d816704ea0ca4006801d088603d400591330d4e194c35e85610d5e035c36946bd8d8a035c3724653895238f2194c00d003a110c18d816701ea1e8c03a8073059a36bc6ea8de50ca60c9c19482e91bbe0b74398872b07ce1ce2329c0711ab201d46f280731baa3764801820f0dfe1bdc1f388f884eb003400e84430636059c07a800b00ea01c413a86c50ee61b9406b82cd1bca10146ac42758636059c3d181552266156c35f86df0f2e035c1488fc304ea39a439a431b801628dc04e8171063601c429bc57b0ea10c6e0059133013a05b40b88443063614dc35e8f530f1514de36482fb001a127c864908686371c5439084310e15002e22187a302aa0274805800b0a6e05ac32982530f0e1e8418d82f50ed20c743be87408ed30c74383431b888614dc329900b013a05ac00587870f42094c3d18155001a01cc6fa80cf06360ba43b4877d0f061baa3bec07500e60c743a287470dde1c9c3a5818f1d110c6e04e853702d6110c329800d00161e1c3d0900b1bea033c129913f060a055418d83190e0d0c6e3be831b0ddd1e860388073166d1e1e006801f2299194e04e853702d6002c221800d003e194c0db83011f25194e04e853702d6002c221807100e608d432980cf026244fc3c186eb0c421bb23c1c7250efb0a4413b8295031e1cd23b4c70b0c421caa329d00b00e601c411a809d0a6e05ac0068fe91be9185e25484688a6f09bc005800d003e110c80081b722d1002e7618573013a05ac80584430f46055489985f3014e002c2d688bb04a633a41a78373063a1aac3a2874308b712645c14443814e029404e80210bc6393c30b816b05fe194c2218573062214dc30944438f46027430b816b05fe405c07886532016033c3c391330f42110c3be87690f02258c7ef86f288871e8c30b809d02d60bfc80b80cf0ca6402c89987830d721ac4221845a8f0712646d446538f46185c04e816b05fe405c06780f12266194c3d0855b0d8a1e7447187828f431afc3cb88e30efd194e3d1809d0c2e05ac17f901701e2033c89986530d561d1447187428ca7185c04e816b05fe405c06780f10362055489986530f06423437946538ca642343e046538d4a403432947879c9e44cc39686a911c61cc23bbd1330e6a156c39d46179e563d9c0c582f71e760274829816d01e2)) (q (ReplayFast.packedGroup 6 0xbf40d18d6c858f0bdc13c8f2b058e311c19641af835e1be239dc5db21f6032c0804739804a004c07a47378e6e036406e88808e6f228c06b89648e6b24b448b843111ed1ca666e87290932127c541405980ea016412791508e672acc54f473180ea108405746ff8dfe36446bf820d1b191cb646780d713391cae308832c8e5333745698cdd09262a32393c59b0b3e3bca392c4d515d51c8623684b48e3b1c74423882d08f620e238ec71d117a208a38ec49121891c6e2e585d9057d1b3617d8df884d309a41964115822a1b3238cc0df08b9106e30285e308351c563038bd906211c461b7846e8e1f0bfc689470b8c7a038a384c5d70b920af2383c251015d1c1602a83d514911c0620790a88dff1bfc76482111d211bfe109820f1d191bf62be841c8df728cc51f8d4914951be613d8fd08def0e9c5f246f380660efc03146b380660efc35946f18766018a2c2c58500c508e612382388d330ec429786770d0219d4298869883770ea4644400187d614c4031800103751b6e36d8d530292355236dc6f10db6356a378c14b1aa908261049061040514f614282b30de104fe29e813e8de341845fe82ec8ddf004c03746ed875223ca0c2c18504111bae2ce825a8dd3109c1d246e585fa3eea371c5f309711b860648b348dbf3fac0df4563980e3b521c9c563072519de2d0843a8ac719dc2b1434988420d2236ecf91037d1a3634686828db70aa46ac46d9880244b236bc3a9076634fa36ac29d1f76013407b46d390a62304558832f15e91b4624c849f15391b3e44590128d9b39ac687810d1c051b2e3ee8faa8d9306c441746c78d8e1b2443680dd10d11b2606b80d911a91b1e3ec87c701be1f5a361c4090806357a120c24111bd1ace61486b28d830cd475d46bf9a9e2c7a35eccd7197e14e462846b980a20e2235bc04b0bbe178419e906e8d67100c21b46b18f0e08f2357c3c908761aae7f080608d4f1a9c296852f19851a9e62a852b1889110e59984368653012c883431b913a0ec41e58b6c83671f3c44f80dd10f906c63ea8895110904c671182fb01f104ae05c804500dd04961d983a91a81036e13781ec803703c400d40bf839207aa00dc2ff202d002e8998071001602fc06d86af0036049409587110e421c748b28555026e1c6c36685011aae422c0f886ea8257006c35780db001644cc038801d001a04ac8b284430f3a15842aa875b0f32421488e8e3706e603da095c6af0362049416d801b01b6002c8998071026e45b43558555025606ac0d986110af20a8c2ec82b90db61bdc3a2876b00f61ae2092c01b00160494727873122ca45848b686cf0d7a1c9a092c01b01b602fc00580a7014a01c438887050e3a3fcc8b290770d4e1b341948d570ad2164c6b1401b817e002c00e800d097a006c09287050262450c07a412580361abc06d800b226601c400e800d1c9e1cec39c85610aaa1ca439b81ab098e421488e872b1c6e0dcc1f386cf01ee049200dc4bd00361ac4098c00b00e204dc06d80bf02620c6a358c00b00360b6c35780db226606c43558555025606cc3088653835635b2095c071026e1b843da8dad0df9006e06d80bf001601c400d812b0e423a3c372412b80361abc05f800b226601c400e800d0ac215540959162888706ac357412b80e204ac366871b0e1238dc4e0412b81e21b4c37081ab024f0dcc88e401b819e0b6c35780db22660074006811d023203d407b81b1063a194c2aa8fc30256006c358807b0d49006e18e84bd024e056c00d8f670885006e0d886fd0df21bbc280801b0eb1194e38091290ca61dca18ec57906391abe06d8a36824f056409346ab80e204dc37291291aad036e06d800b00e23a3c005807101b604dc8b28e37017e00740068711227a3e8407d86eb05ea1c1438e81f10d561c6418e870b07ce3d6485085811c221c6a355c71d226601d42af8fdf0e121fb438540db81b602fc39240db8016036c8b286ab0d661abc35e86b70d7e0b247dd46bf85fa1a940f886c28d6f002c03881590d6e0b2444546b78016459435b46bd8016393c8b28ff30e5a1aa406c81590d6f0b246df46af8d5e036a359c00b01b645946ab86af9fe61b5c89990e70db11aae8b686d11aae393c39386b70d5e07c43a544438e961d143a086a30e4d036e005900b01b6110c35586b71c9e1abc0fb874b0e8a1d043a38fdf0e4d1abe0fb86ee8d57002c80580db0886393c03a86b70d7a1aac47c86ff0dee1a9435786ec8d571aac35f86b28d5701cc3b5872b0d621aac08c81591c691afe038807b0d721afc361873902b204646b446b980e201cc35c879b02b235ca35fc07b00ea01c47ef83e70d5205646bb46bd8db61b3c36f86d50dc63f7c36546b780e201cc2bb8f868d6701d43cb87350d7e1eb4357c11902b20f9c71c46a383e2194a221d00b017e002c00e800d0885036e80580bf0016007400680db088703d418d40db8ae6402c00581b108861ba4727800b00ea036c47c86ff0d4a1bb41f3811917ee38e40ac8e230ddd036e727800b00ea01c435186ab00f6036c354873907ce35dc5cc81591c461c9a06dc00b00e204640f880db1ad21b0c0ac8e230e951aae39581f10ee11a8e72780730ca61cac358811917ce38d40ac8e230e81194e03a807100e601ec6c48d6b07ce046439c44439c9e01c403986b90db61dac37b807b0f36) (q (ReplayFast.packedGroup 6 0x3c0a66dccdb080a100c6c94cdb9dfa10246ca47698ed2100c2048cda9ac7252c3f3848d1285204651c8811091a2872503c48d140d357e0f48d5b03c904ae0f4812b03c9356e05c806e8e9b17543a6454d8baa17642a64a479b76291a6acc0f1165d2f2e1368bca9aaf05a427b4729816a026202ac0550e512eb602a8bac985301546144bff80aa2ffa44ac05511292c7602a8b1c8fa701543e94a1b80aa286a411c05510451e3602a878c8fab01543ea465b80aa196a3bec0550ef91dce02a877285470154151473180aa1cc23acc0550eb1207e02a881e8d130154344456380aa158a6aac0551cf51c1e02a8706989701546254d5380aa360a5e5c0551795353e02a8f9680f3015403c424980aa092222cc05508b1236602a88d898f7015463d449b80aa126a4d2c0551349292602a8a4884ff015413f48f180aa23c2261c0550985352602a90ac9a8f015486e4d3d80aa374a691c0551ee5346602a8ed69a2b01547934d1380aa42f212fc05504bd343e02a8d228c9b01543264d0180aa3de2672c0551ec502be02a80ae805301540144cdf80aa3d4266ed0e712853366873880a966f0f9c59b904a9987037c7df475f8bc609e43af4ca587ce3f9259bc59b1fc91ea650b87a9147127c602a89f096232cdc58841318c2204c2522c36908cd246604a812f01ea03e40638fca8a7f11d429f47c380aa03b448c46e18dc204023b4c76919b101561688054837b0cd40de4791859a07aa3b3c57503711a5617d86948e1f03c438785d908d10b0e7fd862500c5016e2bd90aa80ab1f0c3c88a450586016c02a83df0ecd32261a7907098c303c42374c59860202442be823e98ab03c417f8c4788da176414f4acf809e2b3a5fbc7971e59049679181251a8d28d62bc8ce4802f009400b8b2f18b235b24c3cafd124d232651a8b2522222cea264c8c9130d0fde264842107ed1a3672783108b0f2fdc346859f0b0d0b9617982e49667101421a8b3301013116254846e8e533d44236471d8e521c72614c6050bb62ffe227844d00511d866b287610812359a5fbc59f08752cf62f38b3c97eb2a8c5f3cb1715d211ec55f4719957e1c644ce4bd98972451252ecbef1fc60af2376c47f14b919ce22780cc8a7f1bb4339853e8deb01c411a86f4975b01cc8514b9989aa28922b5c4030ad52e3602283888fa31cdc3e880df0fe92e166e486da97072ce45a0854f16592d56492892d0a9e247a02fc02f021e017a59bc80f145e121c40a4b358b5a106405a8ab2965f0b247544b2385a612c258ec5d90892112c261870e9623203c41c8a23093a2b4a559c4191a021052554c0a302d52a7e21183f8953b0c04468454d8ebe1532541c44b01e928462258a1094c741ac2ea869c914f099c1c546c980e208d20d8c1b10d92229c06b896894ab007407a4a3f8602183c3058611016e1aea51bc40d1e311f4e0cc81a5005103663e98aa901b2035c4b347d3905a1f4c06f87f694671cb4431428984ee0a2250dc5d7050a286a50ac61106961492508c08f01e9282e0d3909a8ba717342e285d30bb20612092c3b1024925ce1f9904692c70be487640198a1a006223ec4a908f925761e582b091e715f487c441b8afa106a314cff70c5120c6418910491c700b40314015804200523cac5770f290256097809491bf171c2e7858d0a92109c3028f990c8a046a3a7cf9d0e9d236617a90dc91ab0a145c248bd801e318200ac00d00291e5617c8e0683ff1e540ff48a997ca106244fc0b317fd22560268fb2911703d407c804f1ccd01f6107807c91130bd41808d149103012c19e840f070921f618f861290db093465246c187561b02434c5cb1fb920be2b985890736457236bc82f075e1b5a417d08907760f2469d482381de03a440f48018af20dc420a47f3895a39e23eec57721551f5e3e380868fab15e41bc88fb20ea1754282846d221e446a3e3c57d11ad1f0617d826d02c60cca34fc3e10d3e0f7a2a1c50120c6150c12787b88f3b1e748b547bd88221c7a262c11909891e763ce89728f7310a42c947b58a021a723d9c1c922151eb62ef906c8617110418547a78aee3e2a3d2c55309f6337a3d1cbf519d1089e06c82268f430364828479d9ea61fca3cdc57b05f20994893426985f209a23ccced31b3a083c775479796722d042c18b3e8f2b1e5424488008f2b1e54246849914211e56404847f10151e3688185ac8f170b2407c4787817605c2171ce5f1c12042468d417982f20b8a3c1c03906b6413403f4781941628541aa8a548eff09b4199477d81de1194588477784a21dda3bdc4291a311dde09d816120f91dce2eb8285050640cc83a47718e72142c7d4801101e91dbe05d8e528edb0dc46da4769880a34f23b0cd651c411d7e1a2839c8eb702840b547598046009c5918dd3070d1d5e14c8eec836706cc3ab80d901be1fc23abc82701ae25823a9c0b3013105de16e817686bf1444032907306bd1d4609d804702711a2613c8e8b0d110256059804701291bee1a283a0881b1bec798840d0abe156458e440d9e622ca42868f31081906be07681ae8e9b1124695445988b245046c1903314c50bf62bb912085470bf413f82a28e97148c29385d70c220a8a1bdc37b08d91d26280895c8e8f0bdc795804d1e751d160ac83188e870c0409c47418a4218445d6473f9df63b4416e8e4c8df3) (ReplayFast.packedGroup 6 0xdfe22f85da84eb030c07a804d04e90bbe38f82e084eb002c293852106fe354a120c1cb0be6089c02b85730dc6203c2dc914106fa3b0c0b78571004a0e84120878b05de16b41388267012609d4349889085df01bc0f08d8e8483072c113857322820df42b885f300ae1b8c2dc8ec302de203c17780c3048206ac2eb87e91e6607746c74241844e15cc8a0837d0ae2030c2dc852702561f7c29e82b30bae060c3f4905d03ae08d412042ef844e15cc8a0837d0ae20a142f9805703961b8c2dc8ec302de0bbc0d580f90bae2d7c0e988690199175e2eb85590f9e209c3f88d391069175e3e487e7101634e44044571801615c2177c2270ae63b0c2938521025632b40e282ef17d20c42177c2270ae614842eb85d505de17cc02b86e30b7203e406647e99a66379c0878e6a8fbf0bbc0618e1e8b730de4739906a8ae300a46a9836b20e90bbe005852706d634f20e5c5f3044e15cc00585f119d2439428080510972203c17788fb1542072c0e98b77138d0bbe11387a3044e33a4280836b1a550a4e7d480c4844f089c1498b2115b6214c24690ce852720945048571044e15441778d592232379488f90970952134c3f487df0bf212344b8890914b62b740c78a03137a0a044e18ac71eba16e414947df90361fc43ef883510aa063c50187fb0502270c5ea883c85df157c2a88a09104a0bbc1138571223229a450f8ad1102529a6005845b1552196c22d85ab0eb6165a504c227141244642fc89cd939a43fc5424a3ba06233d41f049ab93562a1c246882694131544113911914122a1c5688826941344642a885f91357126423f883490e32f142ba887116690a4e27e82929323401c8a94845908a3d4c566482593222b2c4d585e7132237dc42944919086124441249ab9322089c5904991844e15446fc885a929344642fc48d3893e121441a488d86ca2922177c571111a0bbc1848cbc911b15c4113800b11a6363418682cd04de0bf425890b9132237040b48753015e16ac3bd842309de133423c888d22da252456a84651bca26ac2ac8cdb141126ae66d8a689293089c538488d89de11e45388ad5147615442af888d135637d41cf894894e31b4c2a88d30932309bc7f448d38ae2089c2f988d31b1a0c34137899122da07dc2d685750b2e10a42118f89099a03c438e8e0315b62c9c57a8b0d1a3a29c2701c55115c22adc8988a76932315c417e826f1b1a0c344698227223226442d685750b2e10a4211826b1c06214c6fb8b0c9c0715446fa8df99a62123424f8acc9a6334c45704df58ff61f7c41e881b1fbe21524c8c5f30ae2089c4698d8d059a0bf4137830d096a16b47f485751b82165c82c84271f12264489583d707be025c3fe9015027926466f289909b1b15c4166826f1b19234e46985709bcb15442af88131b933d4c50f4a3b947615645904dad9a5a10847cd4d959f0a0aea3a8c751012e05826c6cfe906592b56005845b15aa425a6b1c94305812cae75f901507c12b560b483270c9a16aa4fac1cb138d07362f882bd057e073480849ef8bc2181422385da938f178466f8c4a827f04fc2d541fd83fa08da4b7c6110b4d0c3e18780ae827f271c4c4813e928709e4154810101860a7a283c5d50a0e11a4447c0f31b59208e44784688fd3002c2ba876f89de1e3427b42278ae217cc4fa82270ede208c4a187e90912358a411c1c90be225ba3b7c28b044e15c44fa89ef0be61fa423c882303fe17843a6846908ce1ce40278d2b070a173c2ba876e904711e40e4800b03fe1d3423484671046379240fc4a114491fa61138d311b911a8635087e9091a2562350c47f0d41089e595857113ea27bc40f85f103922b546c68d950ff225e44b48227110936362b881c913ea27bc40f8b2b0016162c56a8d0f08b625e487389689ad3035c0ac8d688edf42e43b784f6965715c40e48ad513ea27bc2c5881f0be2002c59584791b1a365424b4d8d9a1e13da595c57103922b544fa89ef103e17c46c68b2b1b2b425c6ca84e29b1b15c40e48ad513ea27bc2c5800b1a1e116c595cd3110762b145474ad58b120e6c2a349f5839217c400582cd04de0bf467b80bf008627d4701899303ee06da4fac043059a07242f883991b1a380c0db496f84f20b246fc49439286157c4b7481f839217c413c82c9103e37d415e49ef95aa27bc59589f49b932b6c2af8a2495ab37243d5c7ab21762b523d5c4850f553726698883b1b922b52701c023050634ba6fcc81f057a2c545f185fe9beb162c1884dc982be37226abcd57015d3796695833b1de115c62b88de50ab62baa6f2c5710ab634c424688649bb710a412380ae9ba717644788d9f86ea367a6e4c4eb02a60c626d9cf5315150f761a283dc9b5b03ac0144ab182d20b341368330939b123423f8824932326445588853051227326d4c48d10a5365630285e1095239c4728888b069603126c9c4d9212536461ea846c933303a402a491d86120b3448e481f97d206a437c82f10bc60a04303800b0be2072416088bd13e2207c4cc4d8d84f245b46c480c3058136262618f2a95972b2c7a988429b0705a43bf4d7f99be29126bbc27b05a612526bac2f721e535ce1808091027535be58e84689ad709947f88fc69ad31d540964d67869e43d2589c34f019e2c4a6b2cd75111516ce2f085db0b66117c20a453f9e16366c78e8e1d0a7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x188e2248804847b182c304823f0c4608f23bec4610ef90d7e018835e8d13178c34446d584f21b52382c0450e0901e672780788eb300443ac4943879625da3eac9ab134d1f3e0598ef48e8326943ea46e59e060ea4785409781e2006c16987cf012d174e16986e501e635dc13285d303061d024a0c4e309dd24f62bb81b892132f9420a45d3892a068c0f1905d00de40a405085d287f33e6c6d683f891fb013c1c4474183461d0481448fb83fe12dc78c476f8aea402c3b744c38bb2112c22484c305411f3e58e88050f9d22ae41a9004827f3e240b680b7027e07aa3f3c4a908b61bb42778aa909c51a3610281e48a9b0dbc25c4507814a1a3214dc50705350dee13c85f10592072415e837b05810a6e13c85f10592072415e82c103960a6c1bdc2f712850a6e13c85f10592072415e82c105360bc44a1429b84f217c416481c9057a0b0438a85e317c62c5418880ad04a20dec4a1854d053617ec2f98479097711a40ff437b8592387c25d81e284ff006c3f3427d84fa223c1bd827e8a0f072c2f9850704f217c416481c9057a0b044a182f705e20bfc58a831117c605ac12880bf13060f4c78c889188f213dc38e487b8e3a12d478c4843a2720f6a41ec4790a11141e28382d30be209e40e4916d058203ac080483785a60bdc2ec844b089227c241ac37506ca223c66f86168a0f072c28385fa8a13072c2fd450788f217c413c81c905920af41608715214e1424080801d0a0d20be0e585f6904f069c13281ec82c3059c0b0409785fe0b4c0b386950f9e09941368013012e04ea115c22b1d491bb62548e671ce2323c7cd836507f106d60da87488b7306b43a4449f8dda2a2c24c8836890b15e42dc41c3890a127c0e1448590661214421482586e6426a40dc36f0839204e1ba880b809a11ba404c0f500520d9402a47fb802206644f147f5a0b221ea3f8c57506de26443f644918e66154436884908fcf03c46b747cf8faa06a40cd87ce8fbf17cc38e47d585fe330415280ed04fd1f3e17f87c304fe0a7a3e5c61121091f262be81b88f472a4c2794773a0fe0ec41de8d3a8e8341740f646578f962bd22aac0f90db5150e1a98a6c86ff177c28d837e88831c24370443f818a03da1f2c65509dd0a9e280906306762a82113c1ed054e079a0e5c2270396110421f83e506e6150c29091190e8215544b88ad10fe115861b984a90cad0f9621f84410396089c1f2899f0ac225321f2c2c90356387c2a183e508ca298a2a1c1ab0a8510fe22081cb044e1dcc1b98521087e195e00585230cae119a3b9c7730e8215842aa8441044e1e8c1b68dab1b911e8e3b987410ac215546e482270882072c0e48e110e9a237c5848d2108d91dce3a085550396089c3b9852110b51dce3a08561102d1d060e5874111fa17e42468aea8e83072c43246e3895240142918657889211fe22586928883110437181cb044e11fc2aa85610cae1d0416482791f8a3d4c543474192c214844a046578882089c24c865708fe1554371899708fe1b8c2b082270396148466e447f844e11fc16482791ece06ac5f48e1f1982194c3a08fc10c223d9402780f7018632b43afc2c1038a0c4223fc1cb0dc6267a220c1cb0ebe11044158555104d11063af82270dc611fc2aa87f1135620d416481ab1c3e1104884475f8dc6072c11385f103923844290906311be109c3af877312ca15844a04773844e072c29087a30396089c70885f10392418c21388df0ebe1fd4371c7c90ee615543e789ab0dc51f3e3e487730ac2072c1138521158a28623e4c7c90ee6155441385610396089c29088088f931dcc3d19119198e155441a47a38396089c3d185219c22072446f800b015214823d1c56119b11dce3b981cb1b6611fa3b9cac508ff072c41581cb0ee611fc41b4773839624f23b2cbff09a1195e16481ab1c3e194c06786110cae11723a5c2cd0e77099434a46e391562ada1f2c3e50c2235b2349c1ad033a00a2290c5010be2177c8318545073614822b8c0c71d7d0c8e88e84f7064613ca291c5230baa119a2a1c00b0a461d2c282c5030a0a223a120c24107b514862f886450e750c8e84f854284eb22ec21490d88397089c2b981cb04ea16b42d2800b0bfa0c8c88c88bb08523b2a191c271105e02ba13ac2750be6089c02b81cb0ae616b42d28ec304e20c8c235c4290ec90c8e2b988bb0ae623ec6d54275844e17cc13a911903fe17e213ac5f119d214040e487a306d62a820e5c2270ae6002c0e5914108b2003c191837319be09d4074846c84eb0c8c0e582270ae6002c22c800f2282337c1b985211eca09d4235847913b22522290c3230396089c005877313b20dcc21f852086470c8c29ec5f30e3a252208ac1151092115a290d09b07c2077c2b9851f21360f842e48eda88af38c40a48e56887f11e44a443238396089c2b9800b08b2003c8a085f30a421dcc2ef903d0be24394280882f03920d3c614818b0a7a06ac82b8323161210fc38e84570ae1175e37485a48ae33d3c4b4432386460e2a2acc5e9151d14f61e881d320c514862b98371098e1054290900707ad14861b88573098e1db41be90cd0a7a148400587d5096914f62b9841c8a43024c4d88d8e8483401c20b41cb8396090429e8817148628c42f38df687cb450400582c904f206ac7b285210542140c44783e48a7b1564587842d14ed) (ReplayFast.packedGroup 6 0x13742fa82ad0b1a1b0a1a1c2d3058e3cac14b81a305ee006c08087130582074c359800b1b1215741a183628d67137416986b3055a3c72359d1190be91a2600d84ad08c2119423c80eb05a60b1c79581ab03460bdc2f186b30b8e0b5415b87130ba612ae25583330afe3692255c1dd064e1a2216ac5e51f0a0aec0e783310b1a12ac32485d30bea0b52361c7971e911ace79581a30352026c16982c7052e06ac00d85e30cae040438982c1039e074c31486b30ba61a22359cf89059e0f6a344c4dd06d6212473f81411cb1195e7c282be8ba7072c5c145cd87aa07aa2aeca71082d150e1568f16893b127449844ab8c9234b224ec8d1119a4144540443f8f2e1e621b5cd351cde042470e433f867e0dac2a7865686d72bec26a8ae0867f2c3c2a78b0c85ab1e5c7a482ad96362c1c26a8aec854b33d41f984ce830b061411a429f8a862ab213fc91f0aba24b210cc415082e15f410c8c1482c705045a64097812e0f1c0b14263917e2bcc1978aae83ef19342d440ed877e0ecc77740db8d8635746f9409782c60eec1e48d4080b300941c3401b80b20b4c00d82f715160a9202cc2d30036036c17b80ed180a1dfc037401b9f7a025c83280db03ee098c169801b06d63ffc3a0401b85ee036c0fb826305a6006c7d6848316ee3cac0288059070e0084012833f0d1228da00dc01b01e21272131c1f701b63d9c13f838083ef0bdc32980db1f5a036c63081ff00b2058c1bd840d151d058e54283bd14d904fe5258a0d086228ba02cc05901b604fc04b816305aa0a7a09fd06500b2036c17b805703ee03c4387813f08d107de06d805700b207fc1c08b770aea388a02cc05901b6025c16a8c5502c72c8c259409781b612dc04b84b880b30b4c02c826f058e3db42d5405981b60b4c7d6906518aa07fc2cc82ad22da07dc13782c704c607ac0b18f850b5601642cb8429134613345188f350d663d021c2cf411e8a15a477040db85a6036a09fc5d1089201443b3838481b7036c17b813f13c609b405b8332853f0bdc7db8f6f0b9a119414f413f827e3caa0bdc43f1a3504fe0bd80db027e174c17b85e322da1d1c13c80eb14e212ac2318465119225041c28d7504de0d0431485db056a07aa4d1cd09029233f24a0ca7f06da2df40058ce4919315d46e189bc895705ec09f82f70ba645b45388fb904de360c16381eb0b563db402c812519b6283a0bdc17b01b645b407584ab0a3a0db46728e2300162df2255c0db02f645b423180eb0ba604fc02884ab1cc2066c6aa84cf058e10345be8e230afe0da446444ab88ca45b20bdc0db027e12ac23385cb089217542e88e6705ee311c14b80eb01e6178c852817b11933e044a040798406081c05080ad00f112ae06d82f7027e311c2e98a71035612ac17b8c4701d613942f18a4d17ca105c2bf904f1c46370c4d48b7d16d62d145ad8b73119200e41de89a31665293627282f7024a2a94526840d0b1a1dcc79c8da31aa2102401c905e954b073c0e48333081a16343b984ed02023d240a88e3294e326c460a413f9e56036c5388fbd097207dc1378a5b1f1205b404e88370b5611a42cb8297027d29c606d8ab7154a3ef424181ab081a29c46a58a8f131635c255bc0bf039e2932241c4831621174e2e980da954b3ef425c4a8f962216343b98f4694e3399c547848314e12a3e5888a3109ba3d0a241c80f09052a2e0ee899306650436759810d1c112a1e543852d0a5e3c32543ceaf0a563ae24eccd991d2e0844767443f87663aba06dc2f713b210fc06d81f705a6301415240db887e276416980da950b3cdc1e58d3e887f276417b843f03be264c6e0443f85a62a1483281ff16ee276417b85e31aea09bc0d581a903d645b436a80bf056a3ea421f4a859f7a12da42ec2251f1921567418d8104223a8a397c72f1579213642e884d10a927664ec85f303fe12dc0e58a7785a63c62538cf3714db0efc6a54a69804a004c07b4a5b814205b210ec21d21a9293617b82790be2290e15e82790be2358a518ca2b173228c250fc02f005a1b6a50ccd27075234a23b9ce75149904963b98124843315fc10c841693e32dac1d48b6e93c73ccc03780f30549265e55289e2893b0da44cb448393e21274241883893e3211c2458ad284fb0bdc41b846708d20da4075827d13e128262bc81b893c734d41d98f0a853b0a7458c492398ee248a4ecc9d908f241940ff49d985a63ef425b8861058f0bdc13c85f1058e07246b149658afa1aea466c8671636056c4684725885a29f214ec725160906d614e829f009a3dc20d0c373036a447414c81a0909b42dc42648618f2e2592372caa50dc91cbe43088cd065e2c02371c3730dc51aa6397848d0d51271e84b8fd707ad243e3f2848d121d270e6d48ada90671284244883292c30dbc4b049bd87de13ba4d3c447134b0fe419e84ce8a9b39442a68e468343068402a46b18aee01cc03886b1047500261f38009189d0dfe1bf8468933f38546ff41fd804e099c3e9857705e607f24cbc27d053d25de2f4882e92e32064244880690573df417047d181de03a46a947378fa21cdc41549658b1a3c6a176c1ab0ed9082610482ec92c340146248349212d25361bc8db48a0b1a7418e85051fd909f62ec827c8deb01cc37a401785fe005a3acc01f0eb1250e1d389428263182c098457188c615c2402c025196d)) (q (ReplayFast.packedGroup 6 0x9e4178869717d1157658a82bc8987196c85c446381e635fc4474273898611a2010c273004215d400d85a510e222ec2a5842313cd09c61388ce687c302d4673402192920b243628479003623fc1f087e7152e1a240e58021033606a466f84628043252416486c508f2006c47f83e10fce1a240e580210b96118e233834f20e2412c5138a3c87c325240e581c30f1e13ec2ae86c5129211e43c781c3039600842e58c8908cd00866b6860b0d8a0b2470f80eb129209e452e8d2f08f2070416488ff039609e42f18e1f21221e040108a970a16176c23183e103ae1bfc352848d0de91b160e586c5031644642fa88291b76273213ac61104e91b166b6861104f20b2466081cb04e6006c13a91190fbe17d213ac2750b491ace0e5887a8d53203c3b0451987aa11a208ac4dd0229127e188843284e70a6c28481cb0592006c13980731c9e1aa4283873e84e709cc0d4819b0316142424f84790396337c2348def069e1cbc28c86898be620cc40842738a12006c164849f08f209e470f8be901e603ac3d0877f04e6029c36285070202138c38d84ef08ce070c6b387b684e70b242848479093e387c07980eb0f42006c359872f101e357c34481c503da09cc54984ee8f43111c73384cf067a126c1fc81c106de357a3c7c8d310891b163c7848d0d891e0607580f30bc600a460386b2893f0a6c24f477f838207943b4c20517c61c240c447678396179e88c85f6893f14242f989cd093e1f542f38e048c53455431443698c1618441b4850b0052176c23181928ec317d42f388c713a62bec42d89fb02b23f0a361ca930d850da61b482431891057e0af815911711d1e21484ee8c6f398c31b826a858f200c16388868d3727f434d88e885a72bb44338ac309020b4c433474180f6085a06dc0db0ed204143b0472f86ca223a387c49f14cd150e43388d1126228140ac8542812f12dc04b46d59eda1692369c0450e2e01ba361c16b09ed1ace0798d4e8d13119460284f68c5318a40f64657939607c448f462991ce10721a2c3451f020b3a2e6d02117fe132a2bfcfe5167d158e7b7871c853f1e0414f455d83161452255c03113fd118605080a30b29107e28c8b2c86f7091c13943639582437c55e433f881a2fda185c30b067e2aba1abcf29157629e48988ae486a72c6c5768a8114b22b0a19fc35306ae29ba185c35506ae295a09fca65027d0bde31184cf07ea42c2169caed15860c2c46842c782b605644f942b78a9e218a14bccdf115509f68a28f9a84c736ec85b8b308433217c41f87ff10a220747ef87e2836b153c49241a3967636ec594409b8f2e3c7a03cc33f0539006e17b801b05a6026c6c18079096245dc1378dc11882444c1c5860302aa16ac2c08f2b0316068c36a801d0c9a13bc23c8fbb018e132c0da821910be20744168d7910a1086610c826309fa09f46bc8563113509f654c8ff514ad086649488cb15761e8453c41b583961cbc6dd86d28347026c16982f700f2310400d826f0b563cac0cd85810c060e2c8bb84a9212e0adc376877b05362fb43dd879f194a1dd203cd16d05ee0b4c04d8d830036178c795819b03460a5c03c80e70d9a1a540b38ffd0f860c340e781dd020202bc16083970b8e0f6c1b18f5f1eee38da03ccfbd1e560a5c0d581a30336062c17b82d30136360c538807904321b540da801d0aba0c34057827d09ee13bc19387b9084a260c1bd843e84fb0bdc16982190daa007404d8d831e560a5c0da855d061a02bc13e8fbd0336068c03c8a71019e11e416389491262107c20b834f1571107e3cb858d084213cc193879884fb0bdc16982190daa007400d809b1e560a5c0da855d061a360c05781ab0ffa09f42e6437b88c2252213ecf2b0356068c2bf82d305ee0a5c10c81b50aba0b1c2c6827d05be388a13ecf2b031606ac10c82d305ee026c14b81b50aba006c163914f08f21b543fe801d061a360c05781a314e23ef412981dd064e0f6c20f84ab109a252449882150ffd086604d8f2b033606a40d581a305ee006c16982b706f601d4005827d1c4615fc1b7821884fb09f408d45cd87ae10942774563865e297a2aec32d039e0aea2a1ca8115861e8446844ab86d6336c53944618faa127c85b89cc887f10fc498445782a2392a15bc01b106a20dc802409b813645b2078c4b50b9a015204dc2f700360b4c7de809b04de3704620830d056e05b407380f1096a1c740808f190016072c05785ab084610a426682ad08ad0d0e59f8a81158635e459642b780da02fc3fa409b813603c47de84b50e3a0adc0e5834287bb13742a1434385a60b1c16acfbd10c10ade04d82d31f7a03c443d427d8b1a0b7c0ee8b7c81373cac04d82d31f7a1c7425a82c70356174c53b409b85a60b1c79582970036178c1a1809b06de3f2c13e85cb0ba2175422480a7214a0e946d0409b80360d0c30080eb05a60b1c79581a90356068c0cd809b07ba172c15b8467069e0d9401487b70f561efc87a87b0856f0d0c79581ab0c020b4c16385d301d60d0c79581a30352026c1ee85c70b960b4c16381ab05ee178c16a82b70e2612aa16ac60105a90f7616982c71e560a5c00d865702020b040e781d30c520f74053869e87bb066c00d85e31b12158c1ee434381d60b4c1638f2b0356006c23c8465095a118434483430bca1acc2e9855c8d673fcc4b98d888abb) (ReplayFast.packedGroup 6 0x168a0bbc22b02ee04b62848479025905de28481770fbd066e1b18583221905de115850908f204b4115850908f205dc76183090396066c28085f10646420c51d83271fc61bfc3ed419b8a123b0c0cd41778a1211e4115812d02ee099400b817703961ca41508205059a03e46d3829682ef3cfc00b80f90a1211e4115831303960b3451d81e517fa1bfc3638ddd1bae36dc6e781771be10a8674f8c3317fa008c1668432852f1b1c6f5422b852e094c28481cb04de092c1158a890b4610bc3b94297839609f61668ceb0bcd09e6077813c84eb059c17d8750849717c40e482a72239068e0d18e46833f060c841819f04961c220c3c30d0612061a139c309049509c626e8f171e0e34cc1d98a30845725c42508a0684330ddc1b388d88357099416f40b9817208fa08cc96b023221e20d1c73907f1066e0d184990335068e4d58b3d10c9066e4d58b3d1581062680c84990b5e17d20c0c9b307ce271207bd0270a7d03c65378af307ce2c92076c1810c3d02ae024822a8043062484b40178156005c178827b059217c4010401781560b5c00b40218392290a00dc0c31a5d005e05582c901da005c0e482790b6a04042278712802f03b416480ab0042006c26e82ad04f217c40e485b5057a34bc2838be30046003c01280170186032c1888af7015a09443f080f104e61c741c2821881e303c425c40ed81da02ac2f88279059207240108d2f003a005c16940ed803602ac2f882790592072415e85b50e2a178c8528d2f1f0a17540078e1f0c2e2f8c0cd80be81570b2c05540eb81da2862055c0f7015603ac17f80210ca635b40c581a30aea2cbc07382ff1ada09e4164854b0356171c69740eb81d602ac37c88708357073c85c40eb81d6008416940eb81d6062c05581ab0042068a079ccd5037103ae055827104f20b2437c801b01d625cc7f9877f111d03ae6b6827100421e5c2c6801b015603ac4b0816f09ba0ab44668e8081d735b430880ab035603cc07580210f2e163413c82c90df2178c2068d5f1cb607045f783690c523b8c15a8465067e449423141ab83561412138c2c90042387c0c581ab03472cb42e981a284c726c42d6421991962bfc55d832f10bd06a636981e681570b44055419b83a61574037418994d61a7a055c0ab00420bfc3298d591ada062c1a1415f841e23ba055c0ab01ef0bc41648be904f6125434b40ab85a200842f180ab0c0a09e407b82190df2006c2a140f78156057c2e58c8714d2057c05580210df2033c07b86ed0939057e07b80ab00360b2413c80210bc63eec70f818b033606ac0d4818902be09d41318a13069630a2131c2c91c3e06ac05580210df23eec00d85cb099e0f8c38982750f2e15fc1a94189888e185c389412596be219a07bc2d1004204940ff84b701ee0e041858189019e29a41d08f2f08ba2a3455a838f142d062609282c90df2008407b830b070212dc0ff8e1f031626a41ab82ed1db103de09280ab0c0a0b2413c81ab0ca60a8430886ad01ed0496055801b05921be4010863704e2424407580f31f360a5c13e8bd908ca0fe401383f5040e06240c58263083e07140e981cf0b2e16ac092840d148d107e232849f014201bc3728a4e84c729bc45f891f15b22c7c1768a3900f60e3c6c34189859203cc010801b1ada357c0e2818904c50d4e5928b1f05da428214bc0ab0356194c1fc836d142909c60558447134a11b2131ca81149e10bc5a0412d86e6148a055c2d10036008437c80ab0a8503de29285c90de902ae01086f90d4603dc06780f30156066c0968297093904b601080ab035604b2055c0f700421be4067801b1ada02ac13a849c825b04b459641898c2209c41318dcc825b2a0452787a5167102ae16480f701e6008437c86a3019e09e400d80ab025a06243bf829683132cb40679091025a1e5c2c6840d1abe1b0c7508da317fa11947718f390422143c49488f71fea2442055c01b1ada184407980eb00421be435180cf04f211646a9852508ca1a2436181c103120ab426e816f090602ac3b48fe31a0d03de16882c90df2387c0d5818b1f76006c01080f7083e09d41a9865686170c2c3d4441f8592387c01086f90d4606ac0d4819b031601541a786a91659098e235859681ef0b2470f81ab0316008407b815f89262cb207bc01b00420b2437c8e1f035603dc3cb858d0d4606a40cd818b00aa098c14b82ad09ba05bc34d815f1d01098e1a7840d083d068e13181a28d7f2b645578e9d1615195e53788bf123e0bb48a544938d521afc85b8b3b14fa35e455f42ed8cae2c9210cc3f904863e6a096c21901ee057c24982ed025a01ec53e8a75136615b453c46a38f761b9c39e87030eea1a8c3cf46f58ca618442f1874f1ec91bc62408aae8d8b241452b807b11491aa628b8f2909f62cc234dc81d107220fc4238d1d10bd124e0af88ad117224dc45a42ed921a244448b82c7a1b6438215fcaaf09262c2a14dc09509ed03de50089f70d3627e2055c8e9110e2794163905080431be4010404f815636f468681051c01008614d8021009e072c2f982c90356141417688fa809f008432986111eca00840d582c91c3e013c13c8cc117d2006c35480f701863f043af82be8d5300840d582c91c3e2fa406782791982006c1b6846506e60fe40e586a90d871b0c27746a580621bc2344c36d111d008614d82c90042))) (q (q (ReplayFast.packedGroup 6 0x12e4166831300be41746cb8115061a0c247d18e6b04e214a42f881c906be3acc0ad820b04ca0d9c773415b859a0c4c1008ecd1fde14c432f90691dce077474a8f190422072c0ad42718972120c7d18a3704de0a5a08ac2cd090612e42f38a3704de045202fcfbd090612e4166805f146e09bc13882978a1e3f32138c4b909063e2432483a304e20a5c07c81b11bcd045677c83310c92054c78b405f859a17c40e4891d06be179c02f8ecd218e2fe202fc2cd03923acc69983131fa614c47fd865f0c4a17bc735805f1bce0e147c2888b022917be5c9816d01663b9c8348d968bcf0b3412545c9829639222e3c4dd16be212473681411c9516ce23c8fad0e39070e0e185b28a3f0dcc0cd851e8b7307bc49f40f1964a03c481c432f8af60be4132832f0f3516de2bd81a70bbe1e6c6b5892f1f1516ce54a85f481d7242407545b183ee13ca290c4c70a41122617d86cd05a212222d7c6e30152168c3e08c5f04e902a62ef80a88b473ef406c80f90a4224c44688a8100f61b6c493872922ce07b22c9cfe7157d1486400857906e22642244c4890f2e2f74504438f85a211fc2bc8379229e150c63683a10f2e16341038a4f15da2ce457c838f1db911de26a8476815317c405481c90a02384446f90a4891b164c38e84b50b46177c2f885b901521484280835f185212322d1d14f0afd164e8a7857f0b0717c405489c10392140430490a68aff1e5c0abcb3f15f2055c59c45718092226223fc5011c220724778842708fe09842c9447f839214042f885df1c22237c46a8ef1084e33ac349833b0a3e191439542df85be298c23f906a8abb06dc7ea893484f306dc85982788aa73e1409c449b8936106200dc5f100350a0e2ec8283050a208c234835701e90b2e168801701b21434165855301ae23422a9c859102a154c450885e8ab3005c16889a0836b06d4496454b8dc23ea408045438e72188a165c26f039202fc1658bbd0bfd0b2e13785e10be20bf419f80bf0e9a010c165453d84de092c620833114b63e242cb896e883f09bc17e85ab0b022be420f45239b2211a2289c4eb1635056e48b87e302b621ca283c2ad0a0d143e30883328a0f2c6c468886715da121c7e443f9869e005c28685d307f114166cf85e10596079224fc5e1093d12860778acf08d9127e132826d064e411443e44338bde10ca24ec5d50e2512560b487a289271a546c98bca891b13741568f4289131f0413a446b8baa1764852446388b61e3484b445d839217c4007806b06ea34bc0f485d912690e1614280c30709115e47785531249113e4ce854f132904fe09f8b170e4a292a0fec1fd00510fe61fc90711249107e3868b3e87f341ec8388994870b07242da437b809a06da00dc01b0b6909ce1b182f9046e08fc045905d19be0a84236812f04e60cc21bbc07300e208ea1b4c1c103320792095c12b03d2357c020846c849707242f8824a85e3337c17843678dba095a1b1c0730d91014e04581a500d60dd4077805286bf008c14181c11a5d0d5e4468d4e86a73f2c541871086a30dbc7e5871114221bf21a6c34d08ae37f21a6c149029a386a17fc2ff1e310d0e75f841c82e7171c0b9427d818607ca11ac36f212e12a48028c4509ee0d245e8841684570be47ab9004823312a411540d597863f52004c017001101963138064801304b413e8017001203540e58119032317ec2898b1321f904660e5890112a1035600b80090396144c06a811921fa037c2fb85e914a104664a790e712a1035643b889321fa11542fd4009802e04640e5834d046a072c16d909d209243f42898191019e0d3c1a88e470bee17a44578ae715920354004411986a6072c3ce83430396412c2fb85fb069e16c42f484791cce24cc4b581191ea90d0e1a1904a86a7072c28990fd069e033c4f0834d8396144c1ac85590bed0d0e2fb83590bd2256211ad0e30bed062628481890f55060e13282f91b8e07b40f2872b10de08d41848182864709bc2d590970b5a1dec395418983123cac096827d8fde230442989c30b6d092e3d9834d020106260e5818904ca09f20c4c18903963cac191824b213a21d43f2890f0b6d092e16684a9013223743fc8979049612346cb43238396061c2fd418983963cac0c4826519ee446424b85f483130c8c0c4433f84de33da197cc5d1b061fec139418992d2255c0c487f88647427487e890701be21d217fc7db139a427435042f188d2208c833846683fb007c0fe42df8892291216bc9ef0b65073614281cc85a703a43be42cb802e314a164c04712310a9e1418a1a85470f141af42a186ca1c1214bcd651ca1068e22389a50345039e01280e70545026681887532122026472387a28497221403d89568457399c4e3412d8ece137c0964127824e092a096c7670be24394280812d045644740e48e110a923af41e8837b03cd08ae125876684330a04173420583ce0aac0f6419f914e0c0a0c3c187091a122440b4187903e20ea0bbc2e1060504b600b822b02ee04b4280911d0e924214841860906ce0dcc28082fb0bbe23d4625857115c504b6115812d030d066e2ea87d108d9061e0bb822b059a066c2bd895f0f36061c10c819e833705dc0e58ec3040a094c1368275033617ea102c20506123f8c1668177039617cc0f6869519ea1bfc36585fa840b05dc16686cd0a79066e3998aa30336) (ReplayFast.packedGroup 6 0x36c166805f1f7a178402985050bca29ec4178068818b036c166805f00123ef42f080d51f0a2bc403580f5018a29ec2f2882f0a0d036e166805f001201b406a85e100d607040e281d319be03b418482af056a0acc05785db0ee20bec07482a100520d1412180db01de09cc0c282290a1d036e7de82cd22ee37042d5809514f610a406d81cb055a3c4454040ef823a3ef416683130b1a10ac26e82a501de03de3b3879681df3bac6ce8b811d3503b60e981c100d63ef4166872b06623e1407682fb05420d5c139812f18820f4c8a78a7b17de137404d81cb01ed03b616683311f0a01ac0e08cdf038a3ef439c86491f12132c07682690b2a01a40e58f1d1e423ba42cf829c81db453c16681c51f7a2fbc29e914f074a0b342ca80ec81ab1784035804d0382014c291404d99be146402a400980be3ef416680090be2072405f835f04ca07a40db845d01a900267de82cd009a002406ac71d096a0354193825680130b34004804d0bc2014c0778f8514f60b3426e834c81df099416680ef063e0c9c0f4827114f6171a077c265059a0aec080846d00463f540f44009809a09bc1328fbd059a073c00480cf01de1c7425a8f191d2a072c35f8115836a063c22740efa29e002402681cf0382099402f8bef022a03bc1ab846501d200a45e5839707b5045613682651f7a0b344758bcb1b5a04540c4836f0481045626e82ad13b224c2076c06903960ffc08a4009809a073c1328fbd059a002438e84b51e323a540e5809f0fd20c9c06ac5c91df1027e71787e2801301340e7826f04ca3ef4166809f063e0c9c159813916be171c723854d00120fe4428409f809a09bc7de82cd14f6137404d81cb013d01a6166809a809b0b3402681ea80a7172c235404d80d23ef416682b3009a1c7425a815a809b01a415a82af0382017c2f0804d01aa03bc0748357068a014a06ac2cd009a01a42f082b503821ce40f6837b05261f4a029c46507b50136034804d05660ad41578fbd059a2d7c2e389ef09f207b40c58867039614540e1404d8bc201a415a82af0382017c7de82cd00a629ec06a81ed05fa013466f85db0ee20d5c23c89490137163426e82ad013503561bd81ec80a701a419085e1056a0abc0e0805f059a0354076805319be01542ed83650a1503b60e082cd04f207b206ac5e11f120b3c0f6869f07b6117c1b280ec80d30b340f582cd1f7a01a406a871d096a3be40a78e18822b3c2c78e8e1d0e7e38ec23a89be81ab035417c82cd0e5606e206ac2cd00d21c6c0e0855d03d901a61668fbd0202032c38984dd00d21c7425a8f1702a63be2034c2cd066204040658713001e3e140e08fbd08d211e40f681b704d2055412e81cb00f2144a02fc2cd01aa072408a805f04da01bc007801302022bc4695405f822a0b3406a805f02d207247de81a30b6a21a476082cd0d2a17fc1428069092a23c407a82f683470b3474285f106be040400781b719ed045616680d50be2017c0b481c903462f2c08a8af109e610a45f94115859a03540b48e85039204540d1831f0202003c45e8d5e83470b3405f416981aa072408a805f059a05a419385fe81ab045402f8fbd059a035410f81a304de09b4206806f1cde003c08081a48347087c0d182cd1d0a0c241998fe920ba10342ff8eb703ca3ba4051846104460e8c7908ed1204e39542cf89232055087e0d182cd03d609bc2068e6f028239320d1c2cd0566068c0eb850f043e1c5c2d841a3859a0acc0d1826f043f10340f1ce6f034b050c70e41a386120b347428bef0566070428781a319ce16c20d1c40d03da0dac85990270fc9035608a805f059a05a419385ff022a0c9c02f816902ce3ef416680d520ba264c602806f008a004c1d081a308de07fc51b89b71dfe3dfc7dc879510d5068e18482b3064e059c16684ed01b6072c206879517de087c17684570ab20b2c5c240db9dd23a646cd82130a7d035602f8115061a05a405782cd1f7a059c19383210382035406d87470b55036e51b81ff03da0a5c0d287c905e1035608a830905660ad415781c106420c9c02f816902ce0c347de82cd096e13b44c686fb03c631e43d3875303463f8c0f689970b5603540db892b01ee01340e58a0d01b620520f1c40d03da3c744cb8e1d1e16062c23a8a1d2092288a08ac05f022a13dc166824b00be04545588fbd059a078c602806f001e040415d871b038a075c23480af0e5607fc3a38e41146d078e02f8115059a3ef40f1826f081a09720f1c2cd18ba2ac439583670576078c08084418046003c0db4367859a07040e280af0e8e169414bca3703fe07b40db8fd5101504567de81150bce0b34198826f081a0b3412ecefb0296393208acfbd096e178402f82cd09da04542f881c908821eca08ac2cd1f7a0974137811484e322f4080425d859a3ef41968fe90229087e6c28930822b103404fcefb02a63c7202fcfbd059a12e4241805f023a0bec08a821f146e14a42f881c906be027c16682579cd60504724409f859a3acc184830d06260c9c0df85310cbe095c82e8993013d095e77381e304ae082c7ad90b31c55087e18682fb059a09bc6e087c1015e3b9c2cc8c95062609c4766829704161f742bb8f6104ba0e04650821f0cba3bfc6cb8f0f0c66275214bc3091fc509c68128eb30566056e70c81491c91045616685e7188228da02fcfbd0906)) (q (ReplayFast.packedGroup 6 0x312034c4b703fe3eb407c80d91bcd017e7de84b909063b0c7de82cd08fe2182001c2cd004200f47de805f0b6e07ac0f4826f04da06b423f8489012623440348739074216343cb8d371d723c840018f0c80d3177c029846d0a3a32ac367403d80420b340e081c9007a075c0e9806900d61db43b3809901b61a5419785a281b707247de82cd0e3a12d406d82fd10c1036e76180da81331db43b38fbd059a1b8c4128cdf1ff2026a034c1c920ba14dc5fe82cd0a6e453c7de87671d8616343cb8af91da500f60108fbd0bbe0b3401e8069104e045407c81310132072c43d8d83173a09d204cc2cd017a3ef42d984b51d86026208ac2cd104e072437180ed9d861d9c06dcfbd059a1232034c03d00423ef41668069096e07fc07c8fad00ae1acc04cc2cd03920b52034c1c90ece07240108fbd059a017c2db806900ae1222034c2cd004216dc8a78bef1f7a00f40e4806904de073c473858d0f2e3b4c74d8d9d042224c2034c02100d215cc7f481b880d30b3402f85b7229e2fbc7de81c9071e02642c6843e80bf3ef425c82df1d8604fa01ec1c900420b3401e882700be01a40e4876680d30b3403480bd9d8616ba034cfbd059a1c7425a8ec310c1017e010803d03921d9c1b98e470dc607247de82cd00be09bc04d405f83820b340f681ad00a900f60108fbd059a00f425b81ff1bce017c166812080bf3ef40ff84b703920b3406c805710c100f60e48767059a008401e85b70392017c258848880bf0b34010803d0b6e453c5f781c91cfa0e840e08fbd00d2017c15782b503da06b466f837f00a901a613781cf146a02642c687971a6e3c8474d8f0d1b3a3b4c1dc821111dd017e16680210b6e453c5f781c91cfa0e847de833100be07b42b8838b132e28cc2c688ef1cea1e6202fc2cd0b6e453c5f781c91cfa0e847de8ce31bc637546ec81ed1bd615c41dc815f0db500f67de82cd0972120c72880ec80430b3402f83a71f7a00240108069229e036c07c81311b2a12c439d869502ce1f0413a855302c22f2c0bf804721263f8c01180bd050a0e143268425084206dc1608173082600f43cb81cb1d323adc78181bd1e1500f675c8f211d363c547828ed3150e0cdc01e817881b70084004805f024a0454193831f0272049402f8009059a0084034815b061a04541938265229e3ef406d825300da02bc02e80d9174a342c6f5805302d217c40a28af91ba905a66e881691bce13d43ea864d084a2a1a0b4c3d507a637846f185110a5e2c7a08ac2cd09ca3ef41d3869501b603641668313022904961668021024a00220adc2cd004200247de815b02d20c9c18f8bcb030616cc8498553085210945af89831292219a0c1c0090042056c0b48327059a3ef40c180db8396036a0c1c0d91b7e05046d7416980d21e420adc2cd024b1b340d88ddf029636ba034c0210012017c16681c900d203e44be81310926059c3668f750aa60abc15a816102fe3ea42ed8c0b02862f22034c2cd09ca0e9c189806903ae1a540d881159bb237ac2d0809f8cee1a0c330825a80d3071403482cd056607240e08fbd013e072c08a832703c5045634a80db836237aa04fc2b3013e0c9c092409f8d2a027c88f85ab0b2e07b47ea842707b5027e06c8dd91bd61684433899d0b262ba2034c2cd18ba01a404f81cb05fd027e1668c5d0d9a07240e28fbd01b2379c3ea80db04de073c5338deb1b96153c04f80ef8de22b6206dc2cd1bce3ef43958dd91aae16b43a38a670b3e37b2034c4790a120b3436681c91f7a0364034826f0ba637aa034c2cd1bbe0cc427681531bd10086166800909ca017c7de83a70bc212a47d6828300d20084029801b10460c8c07a80c305760c3422d8d57064e425c3a38425018a1e5c0e58eb71dd239542c340c59dd63ae479086991e190086166805f001212a47d680691f7a07140e48323004201ac0eb81d306a6453c14d81830312355c5f78747087d0086004805f039212a401040698c2e31142e5844b06ea0d7c40440099f7a0b3400480690e3a12d40629015018e036a076c12107b9036e78c81cb0e260f72062c2cd00be3ef403484b50e3a379c004806b01b60314132826f03ba3a5478c81cb022a2cb206dc2cd1f7a1c7425a80ed192a17c41cc835f11e2127461440c5859a017c7de8069096a1c74004806d018a036c18680af01de45dc17e85ab03ca18fc21383d681df3ef438e82cd096a03bc090c1cb1e3103be166871d096a2182076c4dd1e2e212426480dd153625ec55340db992a014c15d87090e261b8464283dc818b0b3402f8fbd00d212d438e8c95001201ac0e08f190396031415782b505660f743398c29068a00a41a083d6818b1c74166833102aa144c26985cd055901a602f800900d60b340348399039223c400d80d480d3178402f800900d63ef416680d500d209940eb914f00a63e1415d80c514f62f2c2f0887d064e0c7c13784dd093e3f2c09d83d30b1a104421540c5864e077407a8ca7004629ec5fc8507039639346cd8e6f1b4e048443a4069859a017c0048fbd00da035406d914f1b2a0c3405781e5018a01a48bb87dd0b5633d47ad842914f603b40e58f1d204e244a076c41f165901a6166805f00123ef403680d5018a03a406d81e51b2a3e14578830d015e01ac03483690fa60d5c1cb82d308420fd404d81cb1e3a054470e4069818a) (q (ReplayFast.packedGroup 6 0x397c71f812f1ba2035468d8113021a3aca06ac00703c6397c0978dd11c7e056c06a8e09020e3acc086800703c6397c097815b02663e7a0adc00720ba0e9c0f18e5f1c7e00e40ad8327043d056e75b8e5f06263a9c2d0815b1d722a1c37586630d22072c2b2415b826638fc19689d1049103560f18e5f1c7e402406a810d89da092206ac101004a001c03881e31cbe41740978c3d01aa00e461d83d701fb04cc30987cf08262e3201cc00703c6397c61d8c3d007241741e980171d660b246e881071c1203f4099810d20120404029802509de109430984e30f7a133a086c00703c6397c61e803920ba0f4c00b82c91d6603f41e8846f02ce158a07ec01700e2000c7bd4039800e078c72f8d1b007203f46e8810d17ca056a086c00703c6397c07e8dd117a2011c09780951a3600e4033810d1a2e3dc4115816c821b001c0f18e5f01fa37440978d1b00ce382408688b102a23ad20adcbd115fa025207ecd1b00723ab41df81051c1204040128e3f1d6e03f432a90070dd23ad47588eb9097e100c1f4828702b503f60f18e5f1a36041470480391d5a040407e800700e2019c1cd81cd1a2607aa07ece3f187630f402983bf17ca238475884251d6a134425f8a2a8073001c0f18e5f00ce30ec61e833b007237440898eb3079e427c0298be51e7a3ad471f84d11d6212fc75b81cb07963edc5144039812a04bc5e884130d75001e11680071d5a00e41258d1b048607d40bd81e31cbe3604080801d00ce3adc0e581c31d6208f4543854701fa2902125c1e31cbe040400e8023187630f40298f8500ce2f840ee8eb3002e39e4001816b08d204f451f888910aa07e2121c3a703ea078c72f8d810072040400e80671d6e072c0e18eb1047a2a1c2a38b390c0614ec21941c3880a070a0facf851ba238fc0038ead03ea0f3c1e882431d6507d60fa8249829a3ad2121c1131a3508f61238423194500e601c822d9c12088e0a48e3e813f2a8c7b78be68073001c75681eb00ce17fc7538eb70b42078c72f8be11d6600e41b9809f1ede0e2c5fa409f86e6180c1c5870e8073078c72f80671d4e3adc2d08039044605b40b584e50626027a111cd81000e3ab40f580670bfe3adc0058f851ba200d475385a10072047410184010202008c15087fc8407110c03f41c3805a018c313863300fe417c08e84e502d900e603383a70bfd001e0038037877a3ada003cd81000e00dc68d84090072078c72f86f320be189c27286330a6604745c94037800e346c7538d81047a102431a8681205e00dc4e7820b041e3a0c0e18eb8832f093410140079b02001c02180411d06374475b8511081200e40cb86470cd6163c1118360832f18d429981231c7d02060808e08800f019c0378d81081200e475b808103ba3a0c28880071d72166c0ad86810cea19ac34786c106c2159c757849907a63aca003c1e31cbe3adc005806700de02046c081dd1d0638fc288801700ba102401c8c3b187a092475a82430c8e19ac2c78361000e0cd422981971d5e03741e98dd1045a2caa121c4090c6a1a0429984350246139c08b4223800e03740cb40819d6e005c6c08ea703ca38fc2d08409086e102401c86810cfe19ac319853301020474091820b041e374475180f901b6114c2868360843f052c75541b587aa01146af81dd0bfd051e20487828163005c07d40a39f0a3822033c067016e02760f18e5e80cf019c6c080a30142027468d81e31cbe348c75382230802051c0338d81080a3ac42048d111d59019e10f80b10166346c0da8067028e087c051862f0d0a090c21d84e509c1090e05a824a836b397c0da8d1a8447087c75b88e30b423b920a3c1471d6a13a472f80b7017607aa0a3ceb5048636040a38e5f016e095c1118eb084af02dc68d802d043e417c051840108120ff4756424b9d4e168475b4243816a02c40f542419a361a94741423d87d6238a114ceb5029a38fa111cd1b005a445c10fc0a3074e087c75983bb075e3ab46408eae843f028c10f8eb7077a3034756421f9d5e0ec475b41e3828238fa0e1c86d1d4506d6171810f1f0a37420d9cbb31762184a0d2c2cd08fd068e84782fd12c616340d54189898e015a0c2c65b1fd10336554875b194603320c1c01709be229c0d388f303460b440c1894d01f236d425b81ff030a06246fd4185869e072c59c8a9d030a155c38c41a38bbe15ec72e41898e6e036459e81b2830b0bcc54e894b142e432c4d6416382c62d420c1c017034e060c01180910bbe0c0411e8b9c830702442bd908106f20c041a1813c81cf06bc13d82f51b162174073417d859a3a120bcc44f131d05a600885ba809f013c677820d19e5057e4e8877682b7166c21b4145897a137209fc02911e2266a098cf13080a366a095c017000504962fb85e9144904867a685f6822b0ecc50f806081db175c1ed40db82fa005c0db40c586e2015a05ec5cf211502a65f2898b082902660c78f2880d312a4388405f880640ea02cc00f00b100861d183a101461bba001c2cd0042000c02f8ec3015202643b3806881330b3439d88f3065d01a616680bc80bf017c76182cd1f7a21ec0e584b50e3a02a4430405f859a0dcc2c1895f01d900f64d4868c8007008476182cd0006008423f87668007008476182cd0042177c01e805300be3ef4034800309ca11fc0958f3303ba028c23083a30f2e) (ReplayFast.packedGroup 6 0x1247598455000e003c68d80211d620cdc01b802f074e3adc1518e8300ce187431d835b0802101c6c09147023a051c60d4049806e003c68d800503c6397c0108eb1000e0f3c756875d00be189433c83e9097a2fc426b8eb4806f008475880371d5a003c68d8007077e1d7402f86250c4e139433c804907d22e6475a4037800a0cec1ce84251d6a003c68d80211d62001c61d8c3d00a638fc26884bf1d6e0f2c406400f800a019c0e1800f1d6600140108eb1014637440038ead00760cdc1dd840308aa0d6c33e866d097a19a475b81cb094e1394099400f800a078c72f8021000e0f4c5f0905d1d5a336c20b8037100d001600281e31cbe08b40518067187a040400e80cb019204ac066400583c6397c11680050202032c71f810d001d001675980a3187630f400280531ede12ea007c713010100161ef811d03c6397c11680210146019c61d8c3d0202014c7548e3f003a003c012806f000640243018617099e01f41eb800501fa360203ec1e31cbe0084758800709da3ad475b84bf039620fa024c67b028a0fa201fc00b00ce16842cd8ea71bb63ae201ac74319e9008604e80211c7e053475a8421112d00861148035004236042078411007e028c6e88e831d663ab422a846f1d6e149c7b7851103962aba01fc0350042360401f8091014637442088e3f00ce30ec61e89b10092047c35d8e5e80933a9c0108d81006a3adc2d0803f0122028c6e88eb3081e3ab422a846f2226228a01fc0a31ba23acc0108d81006a103c756846f080238fc060800700ce00fc049811d1836078c32083ed0cc218ac3ae8d1b009207747538eb70296168418c825a8093028c0108d81006a103c2378ead00ce374471f80c1080200fc049811d000e3acc60d803b07761154321866f06c23a0c2888eb6807f028c6e88eb308aa00ec1dd8007007e012468d8e830eba189c30e863b06c203940c787d8806b0fdc2108e3f187630f41fd834b0292052c70486591d5500860518dd11c7e048c002c0a31ba2051c00280a31ba200d400380211d6601f419e80e1013e346c3328db10802189c31d80e308a6031c0f4805107be0e0a063c0a31ba200d400380211d6601f4070809f1a361b64332409f800a01f4115800500423acc03e80e10146374401a80071d5e0454200809f01c6190c3458d111d6a11c427384a2813f04542008eaf000a0084759807d067a027c238871f1d69027e063802100fa001419e81150802027c75b816d0b362a7c75c416d80423acc03e80e1000e10ec34086870396129204fc4531d661394218809e822b3abc0108eb300fa03840518dd1006a001c033807f040618d431c86750c7a1a14071843509ce11ec75a83950e623adc2d08a87048e3a9a070c3af0dee3aba03ec0211d66028c6e88035000e3ac4202807f0c6a18f4071816d000a001c0518dd1006a3acc758840500fa346c022845300fe18e43428077086a11ec1c88eaf06760f441c38195070501f61e486648043028c6e88035000e008468d807d1d623b7c77b407d8042346c00281e31cbe028c003807703ea3abc08a807500f900860da80059d5a00dc75685330c6a18f40038c931a36028c6e88035039a3acc0028453043e03840c68eaf07a60084259418d8a6618d433586750c621024111833503760d7430a818d216d087e0518dd1028f030471f40058a6618d431e8035028e001407141cd8a6618d431e8455183600140a340c78146374401a8007039a3acc0638ead0776115429981470c6a001438540c7839a3acc2cc80a31ba200d40638eb1080a05b410140c7818e0cec0e68eb30b32028c6e88035000e1bdc10f8eb509ce080c35784011a363da402283d11a89087e10f809c84570f445f2421f818e1bdc0338731043e346c1e8858b1cc5087e03a80071b6201f603e8e3e818f073475985990146374401a8eaf075e080c20084051d6201d419e81e31cbe1c7c7598599000e30f475a84e70d5e346c27780c6839b07342cc80a31ba200d403b821f1d5e0f4c5f28eb1080a01fc31886390cf21a1421c822b17c2427c72f84e91d6908ae27283d317ca3ac40038ead082e0fa425e84dd1d6a135440c421f8b32028c6e88035043e3ab4111c4090752080a10fc1cd036b019c0da41cd8146374401a80071a3607346d88665080a3ac403a8e3f028201f472f41f5879e2f920e6c1cd1a3501f63138633014637440918067029a052c75a8eab08423464689807c818f04ac804402180ce008406381c3808a070a063c4e5014637440038d1b005e3adc1e586ab0016019c21d86770b363a9c11c8eb88043031c75684e503ea346c1e984b7203e00820fac0070eba017c3178eb10d0a1b6481d405f8eba3f8402f40c79d5a3acc0518dd108aa001c7b780c7105907361e58eb680fb3a8c03e8ea683870f4403740a38446028a0bdc429015d02c60618041016105b61e38eb682b7261c20b413389ce136c75a40d581aa440442840d58aa20ada063c1cb1d6d020600384dd10923ad201cc0f901ea031c233400781aa001c0f18e5f00ce30ec61e81331a36020403380d503c6397c0b58313187a30ec003813300723abc10586bb046608bc7538fcf048102065e888991ba2003c0828080826721bc4b2892681ab001c0f18e5f025e374471f80d51a3604147048133029a3ad408080cb0e261372099c00703c6))))) (q (q (q (ReplayFast.packedGroup 6 0xdc06e802301ae04cc01a804d165204e43a182f50bda280c4ed404d81822ce42a78ad901aa01345858487009d013659c854f018210340348617088e03c201ac40d019e035400b803701ba030406b81cb02662ce4011800b009a03fc083806b0a9e00d44fb80790c2e311425485cb0bb211241ba809b149101e659c854f15b22c2c027c0790a9a013a03cc079161501ae06a80cf002e00dc06b80dd0046072c026810701fe03040998ae900d62c5c0818e4721c22c0a081cb1716722ba42f58b2909f6005c01b834f020500d61668034820713ac28b8473051901ae060840d0016185c62284a902ce172c2ec844906ea292404d8a00809b103406081331062002c026806b1616185c62284a902ce172c2e885d50bb211241ba8a490dc227dc04dc1c119620b12035cad901aa121c0358e4700f34384579406b881a2ca41b7804f886229ca026c40d018204cc59c883101aa153c57485eb009e0b3403c8b1720b6121c026806b16060dbc1fe894504d501e659d840d01822ce441880d5001601a430b8c45095229cc2e585d10baa11242238375215229243708b0303820f9c61c8cfb1c160f444d7406b962e2ba4723804d1605013e20680d500162ce457485eb009e185c62285cb0ba2112422583750a9604fa027cae9162e01345818e470a9a269a026c48709aa3d2c7d784c108ed00d600b81670012181404d402381aa005c01b80dd018220c406b80cf0222040c08781cb02662ce42068155025a0354011803508de33f470c81d9024900d62068b39001600d403583d507a6013472381c109ba01e4713852f1c1d00d63a1840d167200d472384dd00f233fa01acb5f059a002c1e7836506de0dd467c852f0e6a33c40e081c503a2075463d8201009d008e2068155002e00d409c81370e86182c098814508be0dbc7bb80b50202008c2ae8204828b11b42e585d50dc104c6005806b18ca013201ac1550e2204c401a813682671de445f4131967234cc1558d1f08d214b429784491a9a1ba46a1412d8016185c62283750952112c66f81cb03822ce4080812599fa38341e8852f1c4901a620680690181035606a88571096156c59c41238d6a145a08fc0dd218100e601c846e822b298c096408f811e0bba073c01d01cd04364ba899c81fb1b4415f40e585a20392076c031058640da072ca4f03960492071c2cd18b9015e2b9851f00ad03864b6897705a22612066c18f1215032e06581cb120226ea065c2d1139103265bd8cbf075a32d2062c1cb006e03040628b38818f1f8c46d80dd1209031606e80d48183072c46240a783962ce2052c75521ed028e06b88b8813f20f42568866812715cc28f408f80ce20aa03ec4af0c01014e02981cb12021faa025c07d00960e2c27b80a521ca140467483cf011e172c0e78548811f01f4047838b09e6136415c865a80973b0c04785730096027c05185df1a0a1814049828116120296047807d0ae613cc26c88ba8147028c16880568147028c047804b100a15cc22c40a3811e01f40389165026d027e2238e2c811f023c03e84f28127005c0cf408f8ae6023c05384e2811f2a4c680404b85a2023c02b80c50312012c3b6408f811e43942b9809f07c2060c1be8092813f023c03e84f30ae6439420c84211175023e03e84f3201615cc2ef808f0c16027c20c8fb9067a0d24210851b00a2312c45d409f8ae6098a047c07d09e615cc2ef8d0504c60fba03ec573014a16b405d808f09da0b4400b81db04de229c0ee861b14fe08c403e809f018a3ee203ec5730b4a01f42118db880fb023c0d685732282030405284ed0eca15cc2d6808f03b6077430d8a7f043a229c1378017018202ec051830300fa15cc2d6826f1551028e060808f014a15cc2d681db03ba186c0e7826f043a16942fe84ed08f20b442ef88d71a1e331402b84270b121c2415390a50bca17e400280a316722b7c29781531e1103062b980a50b5a13b4047900b2042076c005807500e23c747898e4d026212fc3b540a5811e15cc277878d0b5a01cc038800b03b6073c0ee8d351e32366c76880050792003a051c73f1e2606044eb408f85a2023a04fc177156502762818524811f005c877857307163b0c05d90e5011205ac02b84630ece219c56189a11fce2bb2044c0a5014e165a03ec30f201d019e033857500fa1814044861307e201d40c240898c1e17147c6407d80ce0fc403984c280cf15d420c80670aea01f446b8ab30aea01f43028613016a3fa203ec5c3099d019e2ba82f300ce099c03e823f046e02245d685a880fb01f42ba82f30c0a184c53f841b00ce023c1128418811f099c2e282f30d6215d411d82e5011207da040ca0516360574468407d87e201d412f90b880cf019c89a902109a21134891808f03f9019e00b82e080cb230c1bc831d0335018606c855480bf417409d405385a21fda025c38b03ba15cc83a8451068e03b2024c3011c8900fe0138013036d00de4108178804312d438e8cce801f40fc47140078142091c3e6400583c6397c01f840100a63ab4002803700423ac42028d81113e30f419d804b000e003c68d83a70146374401780610c4e18ec08e8e3f0182038c22987cf071100fe003800f1a3600dc1d380a31ba200bc030862f0d0a3adc0248eb3086a10dc273803f1d69014e01b83a7014637440078d1b005e001c03280a31ba2) (ReplayFast.packedGroup 6 0x30220a7c031079616843c4414d9952053c5eb41478bbe17740e58b54828304e400381ec827307240e88181193503fe07f81d116c103fe00381ed044e0aac5b2814f169103d60e58b288197144460040c9800e03fc5c78b87041a2e2a05dc5dd0bc212d205ac00703cd025e35386bc80e714bc59c4071975614bc5d04013803630640878866801f1b7c0314007800e17742f080bb0026039405a800f00e6109c64080f516d1004e0398007001e28840098d5a801f025c05a80bb000e177c2e085bd0bba1524206826700e22db40ee8139001d025e05d8096816b02ec05a4073817601cc04bc1d703aa2d82039c0c9000e177c2ee860d0196078403986d5081a326a039c0c9012e001c07285df0bba01cc20686a704ce2ce42af891a80e701cc065c0cb0176072c5bd40cb819202ec00385dd0c1a2ce406580a9028d03262e085bd0a8a032443f40cb8176001c2ef85dd0bc2032a064c60d000e02ec2ef85dd0bc2075c0e78b7f16f62d4c0e580c91152032e1c0830b16d103260e580bb000e2f945b885df0bba0ca41108b6916b214442b48b24817702ec003860d17ca03240a088a88193177c2f080070702032a05dc00701ca17742f080c9197e0edc05d40c98bc2001c07285dd079a0ee425b8cb8812f001c07285df0b8216f42f085e30416025c01f81dd1556073c55083a1019103d61e084b716e9032e00380e50bba17840ff84b719660f1466740c98192032c7148b6c81970eac1dc8b68812f032c07a820b000e039409c831b000e03942ee85e10652025a09cc0070c1a33d409c8be502830ca420a413983c232340f0800701ca0ec464d40f5800e03942ef85e10c1a03d45ca8381115210645cb833d07660e1c0228b4281eb001c07283bd1735032e03b800701ca177c2f0860d00e2032c00788a9070203d41de83cb16d103d62ef85e1000e183403b80710196003c454838101ca07841de8c8a801f03942ef85e10c1a0ef41e58caf001e2db2065c07100ee001c07285df0bba17843068cbf11520e0465a83bb017712dc6674071800e03941c6807100ba0ee444e407180e202d65bd807383c2326a038c00700b30ec4072400f870201643ac80450935001e00780070016326a007c00700e6002c03883a703aa07846288b7b18ce003c5cd40a79406032a003c3a70bba17842f18007017607540ed81e1029a03d405380f9017e2e7c5d080ed168d029e05d81e103aa04e45ab8007169e053407a85c10b7a171430785dd0bc2178c6b0813b12fa05ac05a8b4902162dd425a84f3014e151432682c4814f177432a80a716d904e600381391ac205ac5dd814917bd029e29780a68273001c3078139000e0534084816b02822eda0b5c60f0bc2178c13e40f58c1e178430685e318322dec0c1810f17ae03d40d9414d829a30640a08bfa8177001c2ee8c9b02d602ec5b08c0b0c1e178430685e302ee043c01a80f5818603d20b5c5dd193617042de81d7000a05ac646852f0a92029a0b5c5dd0bc20f4c4488c94829b177405dc1cb10cd001e2e085bd0176001c64d814d02d614a41cd8c8d0a9221fc0e781d70846309c5b084ab192105ae05d80070bba326c0e5814d10ce0e9c59c816b000a073c0eb8c2716c20604137817109ca05e20c0c5df0c1e17743068023006a3e145f58149179105ae297852d191a109c64e414d815e41040c0400786561e1c0ea8c0f0b8216f40a680070a920e6c687414d8bba006c59c81d509ca219c0f081db074e05340c2817916ae14bc296816b16fe196c7b54185983e14bc2968c2d030a30d20bcc95d0c5e1a140bc4185848e109c2cb41798bba2ce42ef85e3087616642a7803710623f9c56c414d874e05345bd8179006216642c240218bba1784010417782ee2f220c1c10903c22dea003c5c10b7a02b400341818b7a171412282bc82f317742c6879719ad05de5b08109181505b62f6829482d72db42138b7e829b30c40ed8c9a828f2d5c5b6853916fd051634e8379035a06744cc8692827f09dc1488a03019e062c2b68b39210a44742bc8ae2826f137c3cd85b9167104ce06588b901463f0c57740a381460382098c9cb031e24e2096d12d07ad0496168812180362ce208ac01b05a227a204ec36d013902ae05580b51eee149a088c5791d0d041e30c864a80cb121445b83790096282c03287f10971040e0888b07020e28ac08187f3153504460e590550bed041e1688b070a1221042458ac88207040c00b8980820721047f38ac881ff03fc108821318ad03fe610820f184903f63ab85e1112903d60f980f881e31d5c14c8a60818303545fa849101fa153c59c40bf8396036205cc59b0b423baa024c0cf0091022610b84050add01ae1668694809b2e8c2cf8bb4801b000c0068a54808701ac0448ec305fa0cfc02185f100990226035826f017d01ae13785ad0b5618240448002807b2ff401e401f999608fa00ec01f003a01aa04dc0291a92425203cd05d017201ba035c029217e03d2027ca01162e43dc4674035974a2e9c309401b8a1211e424b806b022a062c02781cb006a061c233846f1fb2204c2ea85d9089204842fb85e922321e4c4bc81a113ea006a035c9c3009f013c00b879d092e072c0c8404f809e1eaa034c0170219013e24b81cb20960d3c08c8186809b06dc166835e806b270c1b981868047072c06780d5002e)) (q (ReplayFast.packedGroup 6 0x2afc2d08c24805f001c30685ad003631cc2d088ec805b177c2ee85e108aa1444557402b800e18342d685df0bba31f40178c2e8027004400d80050002001c2ef85dd0c1a00b40ec801318fa30bc667802b07a216b4017ccb30b421444594402b989a333c2e085bd0bba32e42a48072802700b401780010bc202c40098bd702922fea009c5e10bba12d4002802d0002004401785e30bc202c407c802b002613ca017c001000a0764008801b0b8216f430785dd0c1a06cc5d783d307aa210c0388b38805b11e40088001000e183c2ee85e10c1a00b411f806d0e3a07e40648bad09dd00b62ee801b10ce177c2f0802d005e00cc01b8b9f0a2203ba01bc00108f200442ee85e10bc603e416480b1002613c438e4033800211e4008860f0bc218342f181b3059202c460c810b17ad00b623c80110c1e17742f0860d0bc600b40d982c9112100be0008479002217842f18ba9059202c4608810b179900b6000800503b211e4008801b000e177c2e085bd0bba178430685e307a216b42a480c1167213dc164807080230044072801b000a000400385df0c1e17742f0860d0bc6077c82e805f047e036405f8061173e2e8c10981d9005a06cc0d4827e8023006c0028001000e183c2ee85e10c1a178c05b81df180a01bc82e8011008a08fc01680c7032e0322016c60d000e183c11f85df0bba06cc5cf8ba317521b6c2888213123d00ae0008be10002055402e80070bbe17042de85dd0c1a0f4c2d688430043008c08b80d48027001400085bd0b8a057c4da400f99a6333c65f84710a8100162ee85e1000a12d464a85dd0bc21c72002c0010bbe178400280e519360ef41d88c8b186e3232002cc9b000e31ac00784e50002177c2ee85a100260f4c1ea8c8d19161a6400281d3184e144407a4013801600042de85c509ee13bc05b864d02f6093c15e40018002003e003898880030004028807f001e00842ee85a100250086007800100fe02d430785e10c1a178c2d08c1903663bb4061814317ad003e000805101fe039403f8037000e17042de860f0bc218342f185a1005a14a42a28549073600840f38c51001e06cc07c88f502ca1c1c015400f805e003a016c07f0002167c2d0808300a203fc01b860f0bc218342f18c5119ae00b431288e300c62e6c0178105036500b60168cd302a632a40a882a917ad00b67fd84291fa61644633402b8b7a17142f085e31dda030c3b14001800e00dc0f5807f006e03fc0288001005a00aa018c01b140100b6076801b0bba178c08688ed052900ae601802b00c618b43308f8f187e0aa40a18bc08057177c2f085e3005600bc01980311742310c60f80fb01f203c46b987fc8003001c01b81e7010600dc2ef85e100023144016820b01e2072c4768ba0805b00dc0008c5100a203fc2f085e3039623b45d080f9023a04bc5c4802d18d2238a000c05101fe01fc06882590002197a068c07f010617742f1810d00a203fc2ef85bd0b7e17842e1820b007e1104068800b03962afc07e886711da256c34c8bab01a6159432881be81a714a429686e9176903462ef85e30416110401f85dd021a062c2de860f0b7e178430685c301a2427455687af01fa213c06e81b281a317742f1810d0bbe2ca4068800f005e4262068c5df0bba3a4c5944083800e00dc0f5405181a22d1c0288b690bc2178c07c808308122d0c0bf812f1696030c676408396c203445a3808300fe00dc5ab80ff0bbe178470b843704161a040788531206e2d4a068c083003623b2041c08300fd014e0ba85e10bc603444a7805301a6041a068c5dd01660374068866680a301fc02880838b422dea028c07f016a01440898b4301b603fc2ef85e104b2197433186330d0a020c0cc8139080210143fe8d5516e104e608980ff00fe02d45a1805101b6385a041c5dd0bc604342ef85e10c7e240c4968401010639dc21e40db8bbe082c10780db16b1044e5bd81130d6e2dc405a807f006e2d5c07f85df0bc2168470b82590802197c35c867506762db42978338822702d42ef85e30416110403f85e10bc63bb45a38b7b0b42072c476410f975a08da07fc037000e079c1d385df0bc203fc0878b6915560cec5b683b116f5043e07f83bd16f5041609780f881ff250c05ac037016903162f085df0702183406240bf8bc2178c07c407f800e2d7403f85dd0167006c433407f81fe189c31980070c1e31ac03f8ba30226043c0828c7d18122f1c05f80b3055231bc0a98c7f116213b41668f9e817f001c5d1860f0bba17842f1813d017e320a03fc0070bbe17842f1897d01f2047409c8b8f005a14cc03f8c73080223f209cc5e10bc603e4003817f025e030c6048109178d03fe00385df0bc2178c3798c7301fe0ac44718063184a2e3c0178ba318d603c44be80f9012223f207fc0070de631cc2ef85e10c1a0e9c1d9838118ea031619488a8806f001c07f81c90b8a183c09c8141028e082c01b8bef044e0b9a01bc20b0192053401b85df0bba17842f180d500462e7c5e8804701f630040618109177d00de0e585e30bbe177401b85e1031e2ca42d082ab018a05ac06a414d800e320c618820d18cd051e0a082cd028204e400380ff0392177c30785dd0bc218342f18227055605340e58147018a035411f816b0b42053c5008b9f18560c543c5812f180105ae00385e117462f1c3c5812f0212) (ReplayFast.packedGroup 6 0x294c596404f878602ba026c01b1261012600d89a0808b44d40814041888e040a01ec03d063100fe6968102807b0c1410c403b8076182417d8265046e24bc11f808b18b21d2c01e8079034605f40f280950c0a1744192811b0e021c84096403d8076099462c861b02c61814192811b169a24845dc403b8c120bec01d81dd03a60ddc0ef832d0f8206ac32787068077186c30282fb034e00ec5b3811b1f32099401e80e5007e22044f8403f84ca0bec08d86050c12181c00f823b0ce243c40568d5521020fea01ec605007a248429a403d8c0a181c0018091206a43c43ab813c80770c940b140398c0e1eb201bc6d707b2039201ac2d1003627b2019c0490c4100060008f5e805f00043e3402d80022b5a015c00111ad00a6000904e80470004309401d934209dc4ef401380021f5a002cd251cca0424709400380360dbc00e81930fe6005c0098005005213741568023059a32640014023802e004c00287f300520ab426e886706de02040b7802308de371423c84eb0145008e00b8013000a1fcc014808106de007420e802310ce011c01c8479055a005c27581328053005c009800514f5004e23e8a7b0fe60dbc00e819308fa008400990810126005c3f6802309ba0ab47cc83db005200f47678f1d1e020bb42888e9703ba00fc6be402983c242bc88a858107fe0e640ab4021802e0b34001860509ba0ab464c401388fa29ec23e87f300460dbc00e819309ba0ab4015802d011a00bc6e9801308de11b402a85cb0ba217540e082d70a8a15fa009c47d0fe613741568017003a00ac016802f011a0dbc0c980cf01d204d422c8029037205cc596835f16f200840f080130e4e3352017c01d0fe60e64311858d0f2e04d4079402d803a206a015c0911035008e000801d21d608d43f980230206005c303836f003a064c00180870a86107403b802b011e1fb2015c08110ce00ac016908d0e5a013a016c917058e2432015c9ed126e27ca011c7f3002e181c1b7801d0326000c73880670952021c040802311b60384086893b145a220a011c7f31ce212a41b78e47019e11e4223802b004628043aa804e8057245c474899f10e5008e3f989eb211a27dc869876c803b1fcc00d8579165a006c3f9801d019e15f40118d7b002e2682011c017052a2682010c16d021900762be87f3003615e42ba861106de11b42e585d50bb22cb400e85811fb61e5a00ecb3f0e1a07bc7c68af8802716340208f85002e07641cc801d11be23c43e490fb0c8a09441888423010e056a008c7391cf9003e2ab80e480170d3c1aa811901c9001e21780e4800b08d425483508003003c008800b08f2183c2ee85e10bc6000407c88f507ae00141cd802f1122343c38e40058022002c23c800f0bc200041eb85e312fa17741f2871c800300040078005000e17742f0860d0b52002c387804d12a611e438e84ef00da00442ef83d7084a02bc017802319ae167c64140118002003c00283d110fe001c30685a7001617742f0870f0faa025c0ec80b91935003e0078005000217042de8011005607642a24011800a001c30685a901ca002c2ef85dd10fe10341d78cbe801f0394005800f191a0ed464d400f81ca002c0628c8b0782326a005c005000e18342d3800b000a00042ef85c10b7a17742f0800f0022333c0588c95175e07642a280228023000400981df0021004e002800107a621fc2ef860f0bba17843068c9b004602c401a401180020f4c1ea83a7000a004c0088cd68027001400083d310fe0f5400385df0bba178401181d90162025c0268b9f17222ea2008c001197e32d461881d9037a3142007c5dd0bc212dc00280010bbe17042de85dd199e10342a281d91929002e00280070c1a169c008800519a217746678013001e00440168c17000202dc2ee8ccf001601742ef8425015e0084017c0050b8216f40e3402d8022050c5e94013997221fc01d4011801e0014000801110fe00b41d383d5017613942768013006601142ce8037005e3042022c0070bba31d401dc1cb0a562ce201bc00102862f245e781d90d322f02009c01317ad00ce0028bdb02863072017c0011826302c19a852b03be032c1c9402d800a21fc003860d0b4e00042ef85dd01ca10345eb8cbf075232d45f0801382863062008c0010bba17841e984b6801f003c0088013131900ae06280e5000a001c30685a90bbe17742f0840d1cc6335c6418cb5082a167c14f401380020f4c5e78151197500465e981511999003e007838d000a21fc00081d9012e0492007cbc902a2325a002c001000a077c0088001001e001c30685ad07aa0f4c00280130036177c2e085bd0bba17842f188430046320c618802b018e05344ee8213082a33d45cd402b8022000400780070c1a16b400985df0bba00142e083d50b7a0f4c421802303b2314465f8cb5066a00ec00d8c310bc2178c06c83a70c1e08dc84089dd00a6100c664400f8026004400d8001000e177c30785dd0bc218342f1802b005a003c1e88c31196a11544b38aaf031e1c74482806d021e13ba007c013005a150401580110036000400385df0c1e17742f0860d0bc6219c2408967155e01b4618800f031e043c063402d999e00ae009802b000a001c2ef85c10b7a177430685ad005a1524011402d83b20002015c0130022006c00083d1005600bc003860d0b5a17742f08455005a))) (q (q (ReplayFast.packedGroup 6 0x19c016c0b302b242346b4810c8043013400d818f01e1000600080bf0041003602080608013005c024800900ce0034041803501be3a74046400d8012020c01a805501be01fa004c037001a02445488037005a09941b1874b006200ec1458008806300b401880d100a100de0168001006e00c42cc802d002a017402180c10349010e03a804280bb00c42cc805381ee0322021c015012100de00580850166251c5018070806300c4166802c806b00040164031805a010c04a402d805a00d4034803100a600b401a80c70c4200f40394031805a014c01a80b700d202b40798030806b020c01a8053010600dc07880672196024201bc05300ce00dc0498017007a017400d8049019a013202ec01700a6020c01e8521011e01240ff8cc2806f020c029805c806b014c036803700690176033805d0122432c078405d812e00f402682550e8207bc140916f1e49014e0298097010601740268f25060a017c48a809080bf025c02e804d00a2095416d82150316005c024805f00de006a02ec03d0122005c03a804880a70254016c083002e00b40244037a04602ca016c037002e00b405a811500d600d2016c083002e0124029802d1166024c1ac88a7003500b600b805300ba021c04480790059021e17a808680f301e402580a680f3006c05980dd213100b60168a0300f102261a7818b2136021600d818f0099017602684e5002a0d3c02e818b031e426c00d405d803a0a3a029d11f00a601741a7804d002e0224024808500cd0176029804b00360d6488f8017016606c402e804b0036430c14a84790ede03b202ec0bb00ba42e40ac90e88113005c07080b9014645e4868801b0316426a029d11f002e02bc02980f30161021e3038a7f0015021606f80a480ff1c74861407d87c6042203ac289016501be0f8893f01a61f2c090406b9fce02ca031c4d3007d0186084871f020500f6006809700ce0bcc05981590079016605b87450061013e7948050808b09540264037823e02ca005c00d0016021a017c0750211002e00b8049003600b40c78019012601446bc80830016048a016c00d0099008e020803f0212119c07f83fc8033003400c4015801a021a009c2f5216a3e9c0828d191a8d003630382f5001a15f4011400d801a004c00d828105d601440f784fd1f4a024a009c0130e96005417a802f005a013c09e80590216011401f8ebf202a44b401b83db096d0166009874b002a0bd4027813b00c2059402c406185ea0ba417381fb0bb2343c07f8102809f004c3a5801505ea022c042806101fe013c009874b002a022c03080ff010a0c3a030c045020603f404d405981fe0c3a016c2f504f63e540d780e705d6026c0fd80fd0212041c68783171a29004e01680130052024a01cc2f5198a0ba2014c09508620232006c2f50071000602c80170092016400080170052046c166804300c203dc2c68ded193e0032030d14f002e046c14a862100f201bc0d280d480030004035402980b2038c18480170092046c31080908003005c02c804900b200a4132826f0002098408d862100c21ee470840618036426448e8078805313cc00b8059059a0c9c0008029039217c4763812a80bf0124026818f024900a608d80c3225e1884037400184ca005c02c80b300be03e403e811d00520184000914f00c5018602c80f080530484014800f0eda0dc420e8c5f1361000608e80590166017c07c807d00c20004144914f00fd018613280ab00b2005c0b080cb00c1000613280f9023a017c055805904de005c03e8253023601442c680f701ca000404482950422018208ec059002e02cc02f80f900fa0484137811b0af2014407b84ff229e0124310807100fe15ac08f4063815e018c144807880fb0484137801702361584007810d0c4201f2014c26f002e043408d80290c4201ca07cc05904de163407b82cd1e4103962e79079193d01f68a7807280bf0164132826f002e0484024801b009a318c04a405980fa0b6402c816705f63ff402f861b0255016603e8ce1211e0b6400b811b01f237ac0728de1131601646f1411b823a046c00b81b08237033c08d412580a2013410a8090823b033c67080b30236005c06b411b82ce31c206bc04901ae019a08bc0d90121044e067804108d1043e04684d5011d03961de80e48207132c081410b899a040a084c4cf0205041e1fa8102820b0fcc08140ff89b2040a07ec44d020503ee302810281a33ef4068406585a20192021c0170085015e168805681d703ac07240f5916e0482079cd69016503c600b804881df0d5407240ed8176063c47c40e9885a039204fc4791f6a027a06dc4451eba024a06cc39f016502960ae80a48037006c596401d80360072010c01b0041035600d813081a7006c09f40d1803604da065c01b0d89018600d80608103006c04040c98036055a063c01b21ad031600d8af88187006c39140c180361e1205fc01b0f8902ee00d89548173006c45c40b78036233a05ac01b127502c600d8966815f006c48240ad803624b2051c01b122d025e00d8a04812b006c5a0409380362a02048c01b13bd023e00d8aec811b006c58d408380362b0a03fc01b136501e600d88e480e7006c4ed4071803626e2037c01b0e7901b600d888680cf006c46840638036236a02ec01b1105015600d88ac80a7006c452405180362cfa00cc01b0032) (ReplayFast.packedGroup 4 0x1ed4090897f00a1003e00480030016003c07a401d84aa002c004821b00ee044200dc00b0012024400d804b017e023c0878057088a1314033401b8122002c00480491406062c0938052801700cc049801b0052006c046800b00ce0004004808f006e017400e804d007a02446118041003e119c031809e803f0024000801d009a00f4048800b00ce006c046808f0066024c611804100ba45641298577069e008403b8fe90b56007c681823a804301f4205401d8016000400d8081011a019c019809300ba0c640a58c5a8037002c0338033012600dc02e800908b604640aa801b01220c6400e804d004201ec8a582dd0251007688f800b00ce000400e804d007a005c04880d90091007600580348037000401e802100360d3c027400b8076002c00480370066010c0468017003a0124048801b01260a4450180cf0042185c62283010ba20d3c49e8051166e025201dc00b001200dc021808d002e0124254803b0121010e02e800b01220c1c0598fb100b900de01b911f009a014407880330036024c0778098806b00d402e40378066010c049403380aa005c0248001006600f401b405d8002025a02ac017016600cc00d8049009a035c84c403381e2002c145801b01220074019848f0099010e00380948077044c3104037822e019a01ac0170063)) (q (ReplayFast.packedGroup 3 0x24020800100560bd400a803f0942008c07f84ed0212411471b8013014200e2007c0090016003c73e80cf03160a54024400f8012001c020806100070024003800b06f20c74007819b028a002c004831d06f2066c0208e4320d615e40018027020a22dc05482d2801f002c00481110016002400380411c8605a40598011001e00642bc8379063a000c000905d11d6239c02380a11a9208240758305008a0162007c0fb0016002400083031411001e007808f0016002400d84d3021e024c0258095212e001a00dc0db00a1003e00c800f0099006600580650011003e00d800f003200b405b400f80160024007801d0316) (q (ReplayFast.packedGroup 2 0xe00b8001012e002c001804b000a00c40264003800e000c007800d012603a4046400d8012002c5b185030019003e002804d011a019c5168094800b001c0018011001e00240058041005e015c01f810900c2041c6888027004a027423382070202184444b80b30276410c67a8ebd024e03dc06280048023) (ReplayFast.packedGroup 1 0x5a2005c05980030092000401e8091000a035c31040058012002c00180bd00b5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29893 : (runProg 6 (evenMask 217) (s29893,get4 s29893 0) p29893).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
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
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h15 h23 h28 h30 h40 h46 h54 h58 h61 h63 h64 h76 h77 h84 h91 h104 h107 h110 h116 h117 h127 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u15 (R u7 Z304 7) 15)
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u3 := (R u15 (R u7 Z311 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u79 := (R u15 Z705 15)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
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
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s29893 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4834 u76 76) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1070,Z5650,Z1070,Z1070⟩,⟨Z1924,Z6294,Z1924,Z1924⟩,⟨(R Z3120 u128 128),Z7191,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R Z270 u5 5) u8 8),Z4949,(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5752 u63 63) u127 127),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2246,Z6524,Z2246,Z2246⟩,⟨Z3691,Z7487,Z3691,Z3691⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R Z5273 u117 117),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R u126 Z1546 126),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2535 121),(R Z6762 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z4244,(R Z7745 u28 28),Z4244,Z4244⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5396 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1759,Z6028,Z1759,Z1759⟩,⟨Z2825,(R Z6961 u28 28),Z2825,Z2825⟩,(R Z4576 u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4859 u76 76) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1105,(R (R Z5676 u107 107) u117 117),Z1105,Z1105⟩,⟨(R u71 Z2018 71),Z6354,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3325,Z7266,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z321 71),(R Z5017 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1338,(R Z5770 u117 117),Z1338,Z1338⟩,⟨Z2262,Z6576,Z2262,Z2262⟩,⟨Z3868,(R Z7566 u116 116),Z3868,Z3868⟩⟩,⟨⟨Z654,(R (R Z5302 u63 63) u127 127),Z654,Z654⟩,⟨Z1635,(R (R Z5856 u63 63) u127 127),Z1635,Z1635⟩,⟨(R Z2608 u116 116),(R Z6816 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z4304,(R (R Z7768 u28 28) u116 116),Z4304,Z4304⟩⟩,⟨⟨Z899,(R (R Z5417 u63 63) u127 127),Z899,Z899⟩,⟨(R Z1815 u107 107),Z6118,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u40 Z2897 40),(R Z7025 u116 116),(R u40 Z2897 40),(R u40 Z2897 40)⟩,Z4652⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4882 u63 63) u76 76) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1158 71),Z5700,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),Z6416,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3418,(R Z7326 u77 77),Z3418,Z3418⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5046 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1391 91),(R (R Z5787 u63 63) u127 127),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2313,(R Z6648 u116 116),Z2313,Z2313⟩,⟨(R Z4032 u76 76),(R Z7621 u116 116),(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩,⟨⟨(R u15 (R u7 Z707 7) 15),Z5353,(R u15 (R u7 Z707 7) 15),(R u15 (R u7 Z707 7) 15)⟩,⟨(R u65 Z1695 65),(R (R Z5872 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2657,(R Z6861 u116 116),Z2657,Z2657⟩,⟨Z4428,Z7837,Z4428,Z4428⟩⟩,⟨⟨(R u91 (R u84 Z945 84) 91),Z5561,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1832,Z6182,Z1832,Z1832⟩,⟨(R u121 Z2951 121),Z7076,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4728 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨(R u84 Z1213 84),(R (R Z5731 u63 63) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2166,Z6468,Z2166,Z2166⟩,⟨Z3550,Z7417,Z3550,Z3550⟩⟩,⟨⟨Z461,Z5227,Z461,Z461⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z5810 u63 63) u107 107) u127 127),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2452 u79 79) u107 107) u127 127),Z6737,(R (R (R Z2452 u79 79) u107 107) u127 127),(R (R (R Z2452 u79 79) u107 107) u127 127)⟩,⟨Z4104,Z7682,Z4104,Z4104⟩⟩,⟨⟨(R Z784 u8 8),Z5377,(R Z784 u8 8),(R Z784 u8 8)⟩,⟨Z1738,(R Z5990 u28 28),Z1738,Z1738⟩,⟨Z2683,Z6897,Z2683,Z2683⟩,Z4496⟩,⟨⟨(R u84 Z1013 84),Z5593,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6236 u77 77),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7129 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4780 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4839 u76 76),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z1075 u117 117),Z5657,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u40 Z1937 40),Z6306,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u126 Z3197 126),(R Z7217 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z289,(R (R Z4990 u63 63) u127 127),Z289,Z289⟩,⟨(R u121 Z1280 121),(R (R Z5757 u107 107) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2250,(R Z6536 u28 28),Z2250,Z2250⟩,⟨Z3729,Z7506,Z3729,Z3729⟩⟩,⟨⟨Z551,(R Z5280 u107 107),Z551,Z551⟩,⟨(R u91 Z1580 91),(R Z5839 u117 117),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2548 121),(R Z6775 u77 77),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4268,(R Z7751 u28 28),Z4268,Z4268⟩⟩,⟨⟨Z859,Z5403,Z859,Z859⟩,⟨Z1763,Z6050,Z1763,Z1763⟩,⟨Z2857,Z6976,Z2857,Z2857⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4864 u76 76) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1112,Z5685,Z1112,Z1112⟩,⟨(R u71 Z2023 71),(R Z6364 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3353,(R Z7276 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z328 71),(R Z5023 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u91 Z1373 91),Z5774,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2279,(R Z6594 u116 116),Z2279,Z2279⟩,⟨(R Z3996 u76 76),Z7582,(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5308 u117 117),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1646,Z5860,Z1646,Z1646⟩,⟨Z2613,Z6832,Z2613,Z2613⟩,⟨Z4376,(R Z7785 u116 116),Z4376,Z4376⟩⟩,⟨⟨(R u84 Z904 84),Z5525,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u40 Z1819 40),Z6138,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R (R Z2928 u104 104) u128 128),Z7047,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,Z4666⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4888 u63 63) u76 76) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1167 71),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),Z6426,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3498,(R (R Z7358 u28 28) u77 77),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z427 65),(R Z5051 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 (R u84 Z1422 84) 91),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨Z2332,(R Z6666 u116 116),Z2332,Z2332⟩,⟨(R (R (R Z4048 u63 63) u76 76) u127 127),(R Z7641 u116 116),(R (R (R Z4048 u63 63) u76 76) u127 127),(R (R (R Z4048 u63 63) u76 76) u127 127)⟩⟩,⟨⟨(R u15 (R u7 Z716 7) 15),Z5358,(R u15 (R u7 Z716 7) 15),(R u15 (R u7 Z716 7) 15)⟩,⟨(R u65 Z1703 65),Z5962,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2663 u116 116),(R Z6872 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4452,(R Z7852 u116 116),Z4452,Z4452⟩⟩,⟨⟨(R u91 (R u84 Z952 84) 91),Z5570,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R u40 Z1836 40),(R Z6194 u28 28),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u121 Z2955 121),Z7084,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4921,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1223,Z5738,Z1223,Z1223⟩,⟨(R Z2185 u110 110),(R Z6488 u116 116),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3633,(R Z7447 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z473,Z5245,Z473,Z473⟩,⟨(R Z1497 u77 77),(R Z5814 u107 107),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R u40 Z2463 40),(R Z6746 u116 116),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨(R (R Z4120 u63 63) u127 127),(R (R Z7695 u28 28) u116 116),(R (R Z4120 u63 63) u127 127),(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨Z804,(R (R Z5381 u63 63) u127 127),Z804,Z804⟩,⟨Z1743,Z5998,Z1743,Z1743⟩,⟨Z2735,(R Z6917 u77 77),Z2735,Z2735⟩,Z4516⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z5615,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1893 u5 5) u39 39),(R Z6252 u77 77),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u57 Z3021 57),(R Z7134 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4789 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4843 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1082,(R Z5663 u107 107),Z1082,Z1082⟩,⟨Z1960,Z6318,Z1960,Z1960⟩,⟨(R u126 Z3208 126),Z7232,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z293,(R (R Z5001 u63 63) u127 127),Z293,Z293⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5761,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2254,(R Z6546 u28 28),Z2254,Z2254⟩,⟨Z3799,(R Z7520 u116 116),Z3799,Z3799⟩⟩,⟨⟨Z559,Z5290,Z559,Z559⟩,⟨(R (R Z1603 u79 79) u127 127),(R Z5847 u117 117),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨Z2576,Z6786,Z2576,Z2576⟩,⟨Z4284,(R Z7756 u28 28),Z4284,Z4284⟩⟩,⟨⟨Z884,(R (R Z5407 u63 63) u127 127),Z884,Z884⟩,⟨(R (R Z1787 u3 3) u39 39),Z6060,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R Z2874 u117 117),(R Z6990 u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R (R (R Z4618 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4869 u76 76) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1119,(R (R Z5692 u63 63) u127 127),Z1119,Z1119⟩,⟨(R u40 Z2044 40),(R Z6394 u116 116),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z3372,Z7287,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z361 71),Z5031,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1379 91),(R (R Z5778 u63 63) u127 127),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2289 u107 107),Z6608,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R Z4008 u76 76),(R Z7591 u28 28),(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩,⟨⟨Z690,(R (R Z5312 u63 63) u127 127),Z690,Z690⟩,⟨(R Z1657 u128 128),(R Z5864 u117 117),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2625,(R Z6842 u28 28),Z2625,Z2625⟩,⟨Z4392,(R Z7801 u116 116),Z4392,Z4392⟩⟩,⟨⟨Z908,(R Z5538 u117 117),Z908,Z908⟩,⟨(R u40 Z1824 40),(R Z6162 u116 116),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u57 Z2940 57),(R Z7061 u77 77),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4688⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4892 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1175 71),(R Z5708 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2131 u107 107),(R Z6442 u116 116),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3506,(R Z7384 u77 77),Z3506,Z3506⟩⟩,⟨⟨Z443,(R (R Z5056 u63 63) u127 127),Z443,Z443⟩,⟨(R u91 (R u84 Z1429 84) 91),(R Z5799 u107 107),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R Z2347 u77 77),Z6698,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z4072,(R (R Z7650 u28 28) u116 116),Z4072,Z4072⟩⟩,⟨⟨(R u15 (R u7 Z723 7) 15),(R Z5364 u107 107),(R u15 (R u7 Z723 7) 15),(R u15 (R u7 Z723 7) 15)⟩,⟨Z1718,Z5972,Z1718,Z1718⟩,⟨Z2668,(R Z6883 u116 116),Z2668,Z2668⟩,Z4474⟩,⟨⟨(R u84 Z998 84),Z5578,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1848,Z6212,Z1848,Z1848⟩,⟨(R u121 Z2959 121),(R Z7097 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4933 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1227 84),(R (R Z5742 u63 63) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2194,Z6500,Z2194,Z2194⟩,⟨Z3642,Z7455,Z3642,Z3642⟩⟩,⟨⟨Z485,(R (R Z5257 u63 63) u127 127),Z485,Z485⟩,⟨(R u126 Z1533 126),(R (R Z5822 u63 63) u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6751,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z4208,Z7727,Z4208,Z4208⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R Z5385 u107 107),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1750,Z6006,Z1750,Z1750⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6928 u77 77),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4540 u117 117)⟩,⟨⟨Z1032,(R (R Z5631 u63 63) u127 127),Z1032,Z1032⟩,⟨Z1899,(R Z6264 u77 77),Z1899,Z1899⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7143 u116 116),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,(R Z4794 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4850 u76 76) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5671 u63 63) u127 127),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6342 u116 116),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3319,(R Z7253 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z297,(R Z5008 u117 117),Z297,Z297⟩,⟨Z1328,Z5766,Z1328,Z1328⟩,⟨Z2258,(R Z6560 u28 28),Z2258,Z2258⟩,⟨Z3824,(R (R Z7529 u28 28) u116 116),Z3824,Z3824⟩⟩,⟨⟨Z609,(R (R Z5297 u63 63) u127 127),Z609,Z609⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z5851 u63 63) u127 127),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6804 u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z4292,(R (R Z7764 u28 28) u116 116),Z4292,Z4292⟩⟩,⟨⟨(R u84 Z891 84),(R Z5413 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1794,Z6080,Z1794,Z1794⟩,⟨Z2878,(R Z6998 u28 28),Z2878,Z2878⟩,Z4632⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4874 u76 76) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1125,Z5696,Z1125,Z1125⟩,⟨(R u40 (R (R Z2054 u8 8) u39 39) 40),Z6408,(R u40 (R (R Z2054 u8 8) u39 39) 40),(R u40 (R (R Z2054 u8 8) u39 39) 40)⟩,⟨Z3380,(R Z7301 u77 77),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z366 71),Z5040,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1387 91),(R Z5783 u117 117),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6638,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R Z4020 u76 76),(R Z7596 u28 28),(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩,⟨⟨(R (R Z701 u77 77) u110 110),Z5338,(R (R Z701 u77 77) u110 110),(R (R Z701 u77 77) u110 110)⟩,⟨(R u1 Z1672 1),(R (R Z5868 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,Z6850,Z2632,Z2632⟩,⟨(R Z4408 u117 117),(R Z7817 u116 116),(R Z4408 u117 117),(R Z4408 u117 117)⟩⟩,⟨⟨Z917,Z5549,Z917,Z917⟩,⟨Z1828,(R Z6172 u77 77),Z1828,Z1828⟩,⟨(R u57 Z2947 57),(R Z7067 u77 77),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4712 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4896 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R Z5716 u63 63) u127 127),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6452,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3524,(R (R Z7395 u77 77) u116 116),Z3524,Z3524⟩⟩,⟨⟨Z453,(R Z5204 u117 117),Z453,Z453⟩,⟨(R u84 Z1438 84),(R Z5805 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2429,Z6723,Z2429,Z2429⟩,⟨(R Z4088 u107 107),Z7663,(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩,⟨⟨Z770,(R Z5373 u107 107),Z770,Z770⟩,⟨Z1729,Z5982,Z1729,Z1729⟩,⟨Z2674,(R Z6891 u28 28),Z2674,Z2674⟩,Z4482⟩,⟨⟨(R u84 Z1004 84),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1866 u104 104),(R Z6228 u116 116),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u121 Z2963 121),(R Z7118 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4774 u76 76)⟩⟩,⟨⟨⟨Z265,(R Z4943 u107 107),Z265,Z265⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5748 u117 117),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2242,Z6510,Z2242,Z2242⟩,⟨Z3661,(R Z7477 u116 116),Z3661,Z3661⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z5267 u63 63) u127 127),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u126 Z1541 126),Z5829,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2507,Z6757,Z2507,Z2507⟩,⟨Z4228,(R Z7737 u28 28),Z4228,Z4228⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5389 u63 63) u107 107) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1755,Z6020,Z1755,Z1755⟩,⟨(R u126 Z2815 126),Z6942,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4554 u107 107)⟩,⟨⟨(R (R Z1049 u5 5) u23 23),Z5645,(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R Z1920 u117 117),(R Z6284 u77 77),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7161 u116 116),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,(R (R (R Z4798 u63 63) u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4836 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1072 u117 117),(R (R Z5651 u63 63) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u40 Z1925 40),Z6298,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7192 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z271 u5 5) u8 8),Z4950,(R (R Z271 u5 5) u8 8),(R (R Z271 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5754 u107 107),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2247,(R Z6526 u116 116),Z2247,Z2247⟩,⟨Z3694,(R Z7491 u28 28),Z3694,Z3694⟩⟩,⟨⟨Z547,Z5274,Z547,Z547⟩,⟨Z1547,Z5835,Z1547,Z1547⟩,⟨(R u121 Z2541 121),(R (R Z6769 u28 28) u77 77),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4248,(R (R Z7746 u28 28) u116 116),Z4248,Z4248⟩⟩,⟨⟨(R u65 Z849 65),(R Z5399 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1760,(R Z6040 u77 77),Z1760,Z1760⟩,⟨Z2826,Z6965,Z2826,Z2826⟩,Z4580⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4861 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1107,(R Z5678 u107 107),Z1107,Z1107⟩,⟨(R u71 Z2019 71),Z6356,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3326,Z7272,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z322 71),Z5018,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1339,Z5771,Z1339,Z1339⟩,⟨Z2264,Z6578,Z2264,Z2264⟩,⟨(R Z3976 u76 76),(R Z7568 u28 28),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨Z657,Z5304,Z657,Z657⟩,⟨Z1637,(R Z5857 u117 117),Z1637,Z1637⟩,⟨(R Z2610 u116 116),Z6823,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z4308,(R Z7780 u116 116),Z4308,Z4308⟩⟩,⟨⟨(R u84 Z901 84),Z5521,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1816 u107 107),Z6126,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7036 u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,(R Z4658 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4883 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1161 71),(R (R Z5701 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),Z6418,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3420,(R Z7337 u77 77),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z415 65),(R Z5047 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1392 91),(R (R Z5788 u63 63) u127 127),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6650,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨(R (R Z4036 u76 76) u117 117),(R Z7633 u28 28),(R (R Z4036 u76 76) u117 117),(R (R Z4036 u76 76) u117 117)⟩⟩,⟨⟨(R u15 (R u7 Z710 7) 15),(R Z5354 u107 107),(R u15 (R u7 Z710 7) 15),(R u15 (R u7 Z710 7) 15)⟩,⟨(R u65 Z1698 65),Z5954,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2660 u116 116),Z6865,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z4432,(R Z7849 u116 116),Z4432,Z4432⟩⟩,⟨⟨(R u84 Z947 84),(R Z5562 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1833,Z6184,Z1833,Z1833⟩,⟨(R u121 Z2952 121),Z7078,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4730 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R Z4901 u76 76),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u84 Z1215 84),(R Z5734 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2171,Z6472,Z2171,Z2171⟩,⟨Z3551,Z7428,Z3551,Z3551⟩⟩,⟨⟨Z462,(R Z5231 u117 117),Z462,Z462⟩,⟨Z1475,(R (R Z5811 u107 107) u117 117),Z1475,Z1475⟩,⟨(R (R (R Z2453 u79 79) u107 107) u127 127),(R Z6738 u28 28),(R (R (R Z2453 u79 79) u107 107) u127 127),(R (R (R Z2453 u79 79) u107 107) u127 127)⟩,⟨(R Z4108 u117 117),(R Z7687 u116 116),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨Z798,(R Z5378 u117 117),Z798,Z798⟩,⟨Z1739,(R Z5992 u28 28),Z1739,Z1739⟩,⟨(R Z2689 u20 20),Z6900,(R Z2689 u20 20),(R Z2689 u20 20)⟩,(R Z4498 u117 117)⟩,⟨⟨(R u84 Z1017 84),(R (R Z5597 u63 63) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1871,(R Z6240 u77 77),Z1871,Z1871⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7130 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4782 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4840 u76 76) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1076,Z5660,Z1076,Z1076⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6310 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u126 Z3199 126),Z7221,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z290,(R Z4993 u107 107),Z290,Z290⟩,⟨Z1288,(R Z5758 u107 107),Z1288,Z1288⟩,⟨Z2251,(R Z6538 u28 28),Z2251,Z2251⟩,⟨Z3732,Z7508,Z3732,Z3732⟩⟩,⟨⟨Z553,(R (R Z5281 u107 107) u117 117),Z553,Z553⟩,⟨Z1581,Z5841,Z1581,Z1581⟩,⟨(R Z2556 u117 117),(R Z6776 u77 77),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z4272,(R (R Z7752 u28 28) u116 116),Z4272,Z4272⟩⟩,⟨⟨Z864,(R Z5404 u117 117),Z864,Z864⟩,⟨Z1764,Z6054,Z1764,Z1764⟩,⟨Z2858,Z6978,Z2858,Z2858⟩,(R Z4596 u107 107)⟩⟩,⟨⟨⟨Z35,(R Z4865 u76 76),Z35,Z35⟩,⟨Z1114,(R (R Z5686 u63 63) u127 127),Z1114,Z1114⟩,⟨(R Z2024 u104 104),Z6366,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3355,Z7279,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5025 u107 107) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 Z1375 91),(R Z5775 u117 117),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2280,(R Z6596 u116 116),Z2280,Z2280⟩,⟨(R Z4000 u76 76),(R Z7588 u28 28),(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z5309 u63 63) u117 117) u127 127),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1649,(R (R Z5861 u63 63) u127 127),Z1649,Z1649⟩,⟨Z2619,Z6833,Z2619,Z2619⟩,⟨Z4380,Z7791,Z4380,Z4380⟩⟩,⟨⟨(R u84 Z905 84),Z5527,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1821,Z6142,Z1821,Z1821⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z7049,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,(R (R Z4672 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4889 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1169 71),Z5705,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),Z6428,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3500,(R (R Z7359 u28 28) u77 77),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z428 65),(R Z5052 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1424 91),(R Z5796 u107 107),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2344 u77 77) u110 110),(R Z6668 u116 116),(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,⟨Z4056,(R Z7646 u28 28),Z4056,Z4056⟩⟩,⟨⟨(R u15 (R u7 Z719 7) 15),Z5361,(R u15 (R u7 Z719 7) 15),(R u15 (R u7 Z719 7) 15)⟩,⟨(R u65 Z1704 65),(R Z5966 u77 77),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2664 u116 116),(R Z6879 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4456 u117 117)⟩,⟨⟨(R u91 Z958 91),Z5575,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u40 Z1837 40),(R Z6196 u28 28),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u121 Z2956 121),(R Z7085 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4926,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1224,(R Z5739 u117 117),Z1224,Z1224⟩,⟨Z2186,(R Z6494 u28 28),Z2186,Z2186⟩,⟨Z3635,(R Z7449 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z476,(R (R Z5246 u63 63) u127 127),Z476,Z476⟩,⟨(R Z1498 u77 77),(R (R (R Z5815 u63 63) u107 107) u127 127),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6748 u77 77),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z4192,(R Z7696 u28 28),Z4192,Z4192⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z5382 u107 107),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1744,Z6000,Z1744,Z1744⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6920 u77 77),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4524⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R (R Z5616 u63 63) u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1894 u5 5) u39 39),(R (R Z6254 u28 28) u77 77),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u57 Z3032 57),(R (R Z7135 u28 28) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4790 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4844 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1088,Z5665,Z1088,Z1088⟩,⟨Z1969,Z6322,Z1969,Z1969⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),Z7237,(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨Z294,Z5002,Z294,Z294⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5763,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2255,(R Z6548 u28 28),Z2255,Z2255⟩,⟨Z3800,(R Z7525 u28 28),Z3800,Z3800⟩⟩,⟨⟨Z561,(R (R Z5291 u63 63) u127 127),Z561,Z561⟩,⟨Z1606,(R Z5848 u117 117),Z1606,Z1606⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6787,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z4286,(R (R Z7757 u28 28) u116 116),Z4286,Z4286⟩⟩,⟨⟨(R Z885 u20 20),Z5409,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1788 u3 3) u39 39),Z6068,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6993 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R (R (R Z4620 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4870 u76 76) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1121,Z5693,Z1121,Z1121⟩,⟨(R u40 Z2047 40),(R Z6396 u116 116),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z3373,(R Z7292 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z362 71),(R Z5032 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1384 91),Z5780,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6614,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R Z4012 u76 76),(R Z7593 u28 28),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩,⟨⟨Z692,(R Z5331 u107 107),Z692,Z692⟩,⟨(R Z1658 u128 128),(R (R (R Z5865 u63 63) u117 117) u127 127),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2626,(R Z6844 u28 28),Z2626,Z2626⟩,⟨Z4396,(R Z7806 u116 116),Z4396,Z4396⟩⟩,⟨⟨Z909,Z5540,Z909,Z909⟩,⟨(R u40 Z1825 40),(R Z6164 u116 116),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u57 Z2941 57),(R Z7062 u77 77),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4692 u63 63) u127 127)⟩⟩,⟨⟨⟨Z87,(R (R (R Z4893 u63 63) u76 76) u127 127),Z87,Z87⟩,⟨Z1182,(R Z5713 u117 117),Z1182,Z1182⟩,⟨Z2136,(R Z6444 u116 116),Z2136,Z2136⟩,⟨Z3517,(R Z7385 u77 77),Z3517,Z3517⟩⟩,⟨⟨Z444,Z5197,Z444,Z444⟩,⟨(R u84 Z1431 84),(R Z5800 u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2401,(R Z6702 u116 116),Z2401,Z2401⟩,⟨Z4076,(R Z7651 u28 28),Z4076,Z4076⟩⟩,⟨⟨(R u15 (R u7 Z725 7) 15),(R Z5369 u117 117),(R u15 (R u7 Z725 7) 15),(R u15 (R u7 Z725 7) 15)⟩,⟨Z1723,Z5974,Z1723,Z1723⟩,⟨Z2669,Z6884,Z2669,Z2669⟩,Z4476⟩,⟨⟨(R u84 Z999 84),(R (R Z5580 u63 63) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1853,Z6218,Z1853,Z1853⟩,⟨(R u121 Z2960 121),Z7101,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4935,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1232,Z5744,Z1232,Z1232⟩,⟨Z2202,Z6502,Z2202,Z2202⟩,⟨Z3644,Z7468,Z3644,Z3644⟩⟩,⟨⟨Z486,Z5261,Z486,Z486⟩,⟨(R u126 Z1535 126),Z5826,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6752,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z4216,(R Z7730 u116 116),Z4216,Z4216⟩⟩,⟨⟨Z811,(R (R Z5386 u107 107) u117 117),Z811,Z811⟩,⟨Z1752,Z6008,Z1752,Z1752⟩,⟨(R u126 Z2809 126),Z6934,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4544⟩,⟨⟨(R (R Z1044 u5 5) u23 23),Z5636,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z1902,(R Z6268 u77 77),Z1902,Z1902⟩,⟨Z3071,Z7146,Z3071,Z3071⟩,(R (R Z4795 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4854 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5673 u107 107),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R Z1975 u110 110),(R Z6344 u116 116),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3320,(R Z7254 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z298,Z5010,Z298,Z298⟩,⟨Z1331,(R (R Z5767 u63 63) u127 127),Z1331,Z1331⟩,⟨Z2259,(R (R Z6562 u28 28) u116 116),Z2259,Z2259⟩,⟨Z3825,(R Z7530 u28 28),Z3825,Z3825⟩⟩,⟨⟨(R u15 Z615 15),Z5298,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R Z5852 u63 63) u127 127),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2596,(R Z6808 u28 28),Z2596,Z2596⟩,⟨Z4296,(R Z7765 u28 28),Z4296,Z4296⟩⟩,⟨⟨(R u84 Z892 84),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1797,(R Z6094 u116 116),Z1797,Z1797⟩,⟨(R u40 Z2884 40),(R (R Z6999 u28 28) u116 116),(R u40 Z2884 40),(R u40 Z2884 40)⟩,(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1126,(R (R Z5697 u63 63) u127 127),Z1126,Z1126⟩,⟨(R u40 (R (R Z2055 u8 8) u39 39) 40),(R Z6410 u28 28),(R u40 (R (R Z2055 u8 8) u39 39) 40),(R u40 (R (R Z2055 u8 8) u39 39) 40)⟩,⟨Z3413,(R Z7303 u77 77),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z5041 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1388 91),(R Z5784 u117 117),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2294 u76 76),Z6642,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R Z4022 u76 76),Z7599,(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩,⟨⟨(R (R Z702 u77 77) u110 110),Z5350,(R (R Z702 u77 77) u110 110),(R (R Z702 u77 77) u110 110)⟩,⟨(R u65 Z1689 65),(R Z5869 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2651,Z6856,Z2651,Z2651⟩,⟨Z4412,Z7827,Z4412,Z4412⟩⟩,⟨⟨(R (R (R (R Z938 u3 3) u20 20) u23 23) u27 27),(R Z5552 u107 107),(R (R (R (R Z938 u3 3) u20 20) u23 23) u27 27),(R (R (R (R Z938 u3 3) u20 20) u23 23) u27 27)⟩,⟨(R u40 Z1829 40),Z6174,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7070,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R Z5720 u107 107),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6456 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3545,(R (R Z7397 u77 77) u116 116),Z3545,Z3545⟩⟩,⟨⟨Z454,Z5206,Z454,Z454⟩,⟨Z1447,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1447,Z1447⟩,⟨(R (R Z2449 u79 79) u107 107),Z6725,(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,⟨Z4092,Z7667,Z4092,Z4092⟩⟩,⟨⟨Z771,Z5374,Z771,Z771⟩,⟨Z1734,Z5984,Z1734,Z1734⟩,⟨Z2677,Z6892,Z2677,Z2677⟩,Z4484⟩,⟨⟨(R u84 Z1007 84),Z5584,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6230,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z2964 121),Z7122,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4775 u76 76) u107 107)⟩⟩,⟨⟨⟨Z267,Z4946,Z267,Z267⟩,⟨(R u121 Z1268 121),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2243,Z6512,Z2243,Z2243⟩,⟨Z3663,Z7478,Z3663,Z3663⟩⟩,⟨⟨(R Z490 u76 76),(R Z5268 u107 107),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u126 Z1542 126),(R (R Z5831 u63 63) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2509 57),Z6758,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z4232,(R (R Z7739 u28 28) u116 116),Z4232,Z4232⟩⟩,⟨⟨(R u65 Z840 65),Z5391,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1756,(R Z6022 u116 116),Z1756,Z1756⟩,⟨(R u126 Z2816 126),Z6953,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4556 u107 107)⟩,⟨⟨Z1051,(R (R Z5646 u63 63) u127 127),Z1051,Z1051⟩,⟨(R Z1921 u117 117),(R (R Z6286 u77 77) u116 116),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7168 u116 116),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,(R Z4821 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4837 u63 63) u76 76) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1073 u117 117),(R (R Z5652 u63 63) u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u40 Z1928 40),Z6300,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7196,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z287,(R (R Z4951 u63 63) u127 127),Z287,Z287⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5755 u107 107),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2248,(R Z6528 u116 116),Z2248,Z2248⟩,⟨Z3696,Z7495,Z3696,Z3696⟩⟩,⟨⟨Z548,Z5275,Z548,Z548⟩,⟨Z1553,(R (R Z5836 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u121 Z2542 121),(R Z6770 u77 77),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4260,(R Z7747 u28 28),Z4260,Z4260⟩⟩,⟨⟨(R u65 Z854 65),Z5401,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1761,Z6044,Z1761,Z1761⟩,⟨(R (R Z2848 u23 23) u39 39),(R Z6972 u28 28),(R (R Z2848 u23 23) u39 39),(R (R Z2848 u23 23) u39 39)⟩,Z4584⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4862 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1108,Z1108⟩,⟨(R u71 Z2021 71),Z6358,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3351,Z7274,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z325 71),Z5019,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1340,Z5772,Z1340,Z1340⟩,⟨Z2267,Z6580,Z2267,Z2267⟩,⟨(R Z3984 u76 76),Z7572,(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩,⟨⟨Z663,Z5305,Z663,Z663⟩,⟨Z1638,(R Z5858 u117 117),Z1638,Z1638⟩,⟨Z2611,Z6828,Z2611,Z2611⟩,⟨(R (R Z4312 u63 63) u127 127),Z7783,(R (R Z4312 u63 63) u127 127),(R (R Z4312 u63 63) u127 127)⟩⟩,⟨⟨(R u84 Z902 84),Z5522,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1817 u107 107),(R Z6130 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z7042,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,(R Z4660 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4884 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1163 71),(R Z5702 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),Z6422,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3471,(R Z7347 u77 77),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z421 65),Z5049,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1393 91),(R Z5789 u107 107),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6652,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨(R Z4040 u76 76),Z7637,(R Z4040 u76 76),(R Z4040 u76 76)⟩⟩,⟨⟨(R u15 (R u7 Z713 7) 15),Z5355,(R u15 (R u7 Z713 7) 15),(R u15 (R u7 Z713 7) 15)⟩,⟨(R u65 Z1700 65),Z5956,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2661 u116 116),Z6866,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4440,Z7850,Z4440,Z4440⟩⟩,⟨⟨(R u91 (R u84 Z948 84) 91),Z5564,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1834,Z6188,Z1834,Z1834⟩,⟨(R u121 Z2953 121),Z7079,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4732 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),(R (R (R Z4902 u63 63) u76 76) u127 127),(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,⟨(R u84 Z1219 84),Z5736,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2177,Z6484,Z2177,Z2177⟩,⟨Z3613,Z7433,Z3613,Z3613⟩⟩,⟨⟨Z464,Z5233,Z464,Z464⟩,⟨Z1495,(R (R Z5812 u107 107) u117 117),Z1495,Z1495⟩,⟨Z2454,Z6741,Z2454,Z2454⟩,⟨Z4112,(R Z7691 u28 28),Z4112,Z4112⟩⟩,⟨⟨Z799,Z5379,Z799,Z799⟩,⟨Z1740,Z5994,Z1740,Z1740⟩,⟨(R Z2691 u20 20),Z6909,(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z4506⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z5606,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1876,(R Z6244 u77 77),Z1876,Z1876⟩,⟨Z3018,(R Z7131 u28 28),Z3018,Z3018⟩,(R (R (R Z4783 u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4841 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1077,Z5661,Z1077,Z1077⟩,⟨Z1956,(R Z6312 u28 28),Z1956,Z1956⟩,⟨(R u126 Z3204 126),Z7223,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z291,Z4997,Z291,Z291⟩,⟨Z1296,(R Z5759 u107 107),Z1296,Z1296⟩,⟨Z2252,(R Z6542 u28 28),Z2252,Z2252⟩,⟨Z3756,(R Z7510 u116 116),Z3756,Z3756⟩⟩,⟨⟨Z555,(R Z5283 u107 107),Z555,Z555⟩,⟨(R u91 Z1584 91),(R (R Z5842 u63 63) u127 127),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2560,Z6782,Z2560,Z2560⟩,⟨Z4274,(R Z7753 u28 28),Z4274,Z4274⟩⟩,⟨⟨Z873,Z5405,Z873,Z873⟩,⟨Z1765,Z6056,Z1765,Z1765⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6980 u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4600 u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4866 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1116,(R Z5689 u117 117),Z1116,Z1116⟩,⟨(R u40 Z2041 40),Z6374,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3357,Z7280,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z332 71),(R Z5027 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1377 91),Z5776,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2282,Z6600,Z2282,Z2282⟩,⟨(R Z4002 u76 76),(R Z7589 u28 28),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5310,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R Z1654 u128 128),(R (R Z5862 u63 63) u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2620,(R Z6837 u116 116),Z2620,Z2620⟩,⟨Z4384,(R Z7796 u116 116),Z4384,Z4384⟩⟩,⟨⟨(R u84 Z906 84),Z5530,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1822,Z6146,Z1822,Z1822⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z7056 u77 77),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,(R Z4680 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4890 u76 76) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1171 71),(R (R Z5706 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z6434,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3501,(R (R (R Z7360 u28 28) u77 77) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R Z436 u77 77),(R (R (R Z5053 u63 63) u117 117) u127 127),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u91 (R u84 Z1425 84) 91),(R Z5797 u107 107),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R (R Z2345 u77 77) u110 110),Z6690,(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,⟨Z4060,(R Z7648 u28 28),Z4060,Z4060⟩⟩,⟨⟨(R u15 (R u7 Z720 7) 15),(R (R Z5362 u63 63) u127 127),(R u15 (R u7 Z720 7) 15),(R u15 (R u7 Z720 7) 15)⟩,⟨Z1706,(R Z5968 u77 77),Z1706,Z1706⟩,⟨Z2665,Z6880,Z2665,Z2665⟩,Z4460⟩,⟨⟨(R u91 Z961 91),(R (R Z5576 u63 63) u127 127),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1838,Z6202,Z1838,Z1838⟩,⟨(R u121 Z2957 121),Z7089,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4742 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4927,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1225 84),Z5740,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2187 u110 110),(R Z6496 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3637,(R Z7450 u28 28),Z3637,Z3637⟩⟩,⟨⟨Z483,Z5253,Z483,Z483⟩,⟨(R Z1499 u77 77),(R (R (R Z5816 u63 63) u107 107) u127 127),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2487,Z6749,Z2487,Z2487⟩,⟨Z4200,Z7699,Z4200,Z4200⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z5383 u107 107),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1746,Z6002,Z1746,Z1746⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z6922 u28 28) u77 77),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4528⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R Z5623 u107 107),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1897 u5 5) u39 39),(R (R Z6256 u28 28) u77 77),(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R u121 Z3046 121),(R Z7136 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4792 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4847 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5669,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6328,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3317,Z7242,Z3317,Z3317⟩⟩,⟨⟨Z295,Z5006,Z295,Z295⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5764 u117 117),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2256,(R Z6554 u28 28),Z2256,Z2256⟩,⟨Z3821,(R Z7527 u28 28),Z3821,Z3821⟩⟩,⟨⟨Z564,(R Z5294 u117 117),Z564,Z564⟩,⟨Z1614,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1614,Z1614⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6789,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z4288,(R Z7758 u28 28),Z4288,Z4288⟩⟩,⟨⟨(R Z887 u20 20),Z5410,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1790 u3 3) u39 39),Z6070,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨(R Z2876 u127 127),(R Z6995 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4624⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4871 u76 76) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1123,(R Z5694 u117 117),Z1123,Z1123⟩,⟨(R u40 (R (R Z2052 u8 8) u39 39) 40),Z6398,(R u40 (R (R Z2052 u8 8) u39 39) 40),(R u40 (R (R Z2052 u8 8) u39 39) 40)⟩,⟨Z3375,(R Z7295 u77 77),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z363 71),Z5034,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1385 91),Z5781,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6622 u116 116),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R (R Z4014 u76 76) u107 107),(R Z7594 u28 28),(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨Z695,Z5334,Z695,Z695⟩,⟨(R u1 Z1663 1),Z5866,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2630,(R (R Z6846 u28 28) u116 116),Z2630,Z2630⟩,⟨Z4400,Z7812,Z4400,Z4400⟩⟩,⟨⟨Z910,(R (R Z5541 u63 63) u127 127),Z910,Z910⟩,⟨Z1826,Z6166,Z1826,Z1826⟩,⟨(R u57 Z2945 57),(R Z7064 u77 77),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4696 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4894 u76 76) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1197,Z5714,Z1197,Z1197⟩,⟨Z2151,Z6446,Z2151,Z2151⟩,⟨Z3519,(R (R Z7386 u77 77) u116 116),Z3519,Z3519⟩⟩,⟨⟨Z446,Z5198,Z446,Z446⟩,⟨Z1433,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1433,Z1433⟩,⟨Z2402,Z6708,Z2402,Z2402⟩,⟨Z4080,Z7654,Z4080,Z4080⟩⟩,⟨⟨Z758,Z5371,Z758,Z758⟩,⟨Z1724,Z5976,Z1724,Z1724⟩,⟨Z2671,(R Z6885 u77 77),Z2671,Z2671⟩,(R Z4478 u107 107)⟩,⟨⟨(R u84 Z1001 84),(R Z5581 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1859,Z6224,Z1859,Z1859⟩,⟨(R u121 Z2961 121),(R Z7108 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4750 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4936 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1235,Z5745,Z1235,Z1235⟩,⟨Z2207,Z6506,Z2207,Z2207⟩,⟨Z3645,(R Z7472 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R Z487 u76 76),(R Z5264 u117 117),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u126 Z1536 126),(R (R Z5827 u63 63) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6753,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨(R Z4220 u107 107),(R Z7734 u28 28),(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5387 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1753,Z6014,Z1753,Z1753⟩,⟨(R u126 Z2812 126),(R Z6936 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4548⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R (R Z5637 u63 63) u127 127),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z1908,(R Z6270 u77 77),Z1908,Z1908⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7156 u116 116),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,(R Z4796 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4857 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1103,(R Z5674 u107 107),Z1103,Z1103⟩,⟨(R (R Z1976 u104 104) u110 110),Z6346,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3321,(R (R Z7255 u28 28) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z318 71),(R Z5012 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1336,Z5768,Z1336,Z1336⟩,⟨Z2260,(R Z6566 u28 28),Z2260,Z2260⟩,⟨Z3854,Z7533,Z3854,Z3854⟩⟩,⟨⟨Z652,(R Z5299 u117 117),Z652,Z652⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5854,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2605,Z6812,Z2605,Z2605⟩,⟨(R Z4300 u117 117),(R (R Z7766 u28 28) u116 116),(R Z4300 u117 117),(R Z4300 u117 117)⟩⟩,⟨⟨(R u84 Z894 84),Z5415,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1813 u107 107),(R Z6108 u77 77),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2885,(R Z7000 u28 28),Z2885,Z2885⟩,Z4640⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4878 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1127,(R Z5698 u117 117),Z1127,Z1127⟩,⟨(R u40 (R Z2056 u8 8) 40),(R Z6412 u28 28),(R u40 (R Z2056 u8 8) 40),(R u40 (R Z2056 u8 8) 40)⟩,⟨Z3415,(R Z7314 u77 77),Z3415,Z3415⟩⟩,⟨⟨Z387,(R Z5043 u117 117),Z387,Z387⟩,⟨(R u91 Z1389 91),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2295,Z6644,Z2295,Z2295⟩,⟨(R Z4024 u76 76),Z7619,(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩,⟨⟨(R (R Z703 u77 77) u110 110),(R (R Z5351 u63 63) u127 127),(R (R Z703 u77 77) u110 110),(R (R Z703 u77 77) u110 110)⟩,⟨(R u65 Z1692 65),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2652,Z6857,Z2652,Z2652⟩,⟨Z4416,(R Z7828 u116 116),Z4416,Z4416⟩⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z5554 u107 107),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R u40 Z1830 40),Z6176,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u121 Z2949 121),Z7071,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R (R Z4720 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z4898 u76 76) u117 117),Z141,Z141⟩,⟨(R (R Z1208 u8 8) u20 20),(R (R (R Z5724 u63 63) u107 107) u127 127),(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6460,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3546,Z7405,Z3546,Z3546⟩⟩,⟨⟨Z456,(R (R Z5207 u63 63) u127 127),Z456,Z456⟩,⟨Z1461,(R (R Z5807 u107 107) u117 117),Z1461,Z1461⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),(R Z6729 u116 116),(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,⟨Z4096,Z7672,Z4096,Z4096⟩⟩,⟨⟨Z774,Z5375,Z774,Z774⟩,⟨Z1735,Z5986,Z1735,Z1735⟩,⟨Z2678,Z6893,Z2678,Z2678⟩,Z4486⟩,⟨⟨(R u84 Z1008 84),(R (R Z5585 u63 63) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1868 u116 116),Z6232,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7126 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4777 u76 76)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z4947,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R u121 Z1270 121),Z5750,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2244,Z6518,Z2244,Z2244⟩,⟨Z3665,Z7483,Z3665,Z3665⟩⟩,⟨⟨(R Z492 u76 76),Z5269,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u126 Z1544 126),(R Z5832 u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2512 57),Z6760,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z4236,(R Z7742 u28 28),Z4236,Z4236⟩⟩,⟨⟨(R u65 Z843 65),(R Z5393 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1757,(R Z6024 u116 116),Z1757,Z1757⟩,⟨(R u126 Z2818 126),Z6955,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4560⟩,⟨⟨Z1054,(R Z5648 u117 117),Z1054,Z1054⟩,⟨(R Z1922 u117 117),(R (R Z6288 u77 77) u116 116),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z7178 u28 28) u77 77),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R (R Z4822 u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4838 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1074 u117 117),(R Z5654 u107 107),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1931,Z6304,Z1931,Z1931⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7198,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z288,Z4989,Z288,Z288⟩,⟨(R u121 Z1279 121),(R Z5756 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2249,Z6532,Z2249,Z2249⟩,⟨Z3727,(R Z7502 u28 28),Z3727,Z3727⟩⟩,⟨⟨Z550,(R (R Z5276 u63 63) u127 127),Z550,Z550⟩,⟨(R u15 Z1556 15),(R (R Z5837 u63 63) u127 127),(R u15 Z1556 15),(R u15 Z1556 15)⟩,⟨(R u121 Z2547 121),(R Z6773 u77 77),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4264,(R Z7750 u28 28),Z4264,Z4264⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5402 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1762,Z6046,Z1762,Z1762⟩,⟨(R (R (R Z2850 u23 23) u39 39) u63 63),Z6975,(R (R (R Z2850 u23 23) u39 39) u63 63),(R (R (R Z2850 u23 23) u39 39) u63 63)⟩,(R (R Z4588 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4863 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1110,Z5684,Z1110,Z1110⟩,⟨(R u71 Z2022 71),(R Z6362 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3352,Z7275,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5020 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1372 91),(R (R Z5773 u63 63) u127 127),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2268,Z6592,Z2268,Z2268⟩,⟨(R Z3988 u76 76),(R Z7578 u28 28),(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z5306 u63 63) u127 127),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1640,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1640,Z1640⟩,⟨(R Z2612 u116 116),Z6831,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z4372,Z7784,Z4372,Z4372⟩⟩,⟨⟨(R u84 Z903 84),Z5524,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1818,(R Z6132 u28 28),Z1818,Z1818⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7043 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,Z4664⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4887 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1165 71),(R Z5703 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2115 121),Z6424,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3491,(R (R Z7356 u28 28) u77 77),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5050 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1421 91),(R Z5791 u107 107),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6664,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨(R Z4044 u76 76),Z7639,(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩,⟨⟨(R u15 (R u7 Z714 7) 15),Z5356,(R u15 (R u7 Z714 7) 15),(R u15 (R u7 Z714 7) 15)⟩,⟨(R u65 Z1701 65),Z5958,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2662 u116 116),(R Z6867 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z4448,(R Z7851 u116 116),Z4448,Z4448⟩⟩,⟨⟨(R u84 Z950 84),(R (R Z5565 u63 63) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u40 Z1835 40),Z6190,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u121 Z2954 121),Z7081,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z4903 u63 63) u76 76) u127 127),(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨(R u84 Z1221 84),(R (R Z5737 u63 63) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2183 u110 110),(R Z6486 u116 116),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3632,Z7438,Z3632,Z3632⟩⟩,⟨⟨Z472,Z5242,Z472,Z472⟩,⟨(R Z1496 u77 77),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R u40 Z2459 40),Z6744,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z4116,(R Z7693 u28 28),Z4116,Z4116⟩⟩,⟨⟨Z800,Z5380,Z800,Z800⟩,⟨Z1741,Z5996,Z1741,Z1741⟩,⟨(R Z2692 u20 20),Z6911,(R Z2692 u20 20),(R Z2692 u20 20)⟩,(R (R Z4510 u63 63) u127 127)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R (R Z5607 u63 63) u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1879,(R Z6248 u77 77),Z1879,Z1879⟩,⟨(R u57 Z3020 57),(R Z7133 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4787 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4842 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1079,(R (R Z5662 u63 63) u127 127),Z1079,Z1079⟩,⟨Z1957,Z6316,Z1957,Z1957⟩,⟨(R u126 Z3206 126),Z7224,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z292,Z5000,Z292,Z292⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R Z5760 u63 63) u107 107) u127 127),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2253,(R Z6544 u28 28),Z2253,Z2253⟩,⟨Z3795,Z7518,Z3795,Z3795⟩⟩,⟨⟨Z557,(R (R (R Z5284 u63 63) u107 107) u127 127),Z557,Z557⟩,⟨(R u91 Z1590 91),(R (R Z5846 u63 63) u127 127),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2570,(R Z6783 u28 28),Z2570,Z2570⟩,⟨Z4276,(R Z7755 u28 28),Z4276,Z4276⟩⟩,⟨⟨Z882,Z5406,Z882,Z882⟩,⟨Z1773,Z6058,Z1773,Z1773⟩,⟨(R (R Z2873 u117 117) u127 127),Z6988,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R Z4612 u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4867 u63 63) u76 76) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1118,Z5691,Z1118,Z1118⟩,⟨(R u40 Z2042 40),Z6386,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z3359,(R Z7281 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R (R Z5028 u63 63) u107 107) u127 127),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u91 Z1378 91),Z5777,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2285,Z6602,Z2285,Z2285⟩,⟨(R Z4004 u76 76),(R Z7590 u28 28),(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩,⟨⟨Z689,(R (R Z5311 u63 63) u127 127),Z689,Z689⟩,⟨(R Z1655 u128 128),(R Z5863 u117 117),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2623,(R Z6841 u28 28),Z2623,Z2623⟩,⟨(R Z4388 u107 107),Z7799,(R Z4388 u107 107),(R Z4388 u107 107)⟩⟩,⟨⟨Z907,Z5535,Z907,Z907⟩,⟨(R u40 Z1823 40),Z6154,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u57 Z2939 57),(R (R Z7058 u28 28) u77 77),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4684⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4891 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1174 71),(R (R Z5707 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z6440,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3505,(R Z7364 u77 77),Z3505,Z3505⟩⟩,⟨⟨Z440,Z5054,Z440,Z440⟩,⟨(R u91 Z1427 91),(R (R Z5798 u107 107) u117 117),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2346 u77 77) u110 110),(R Z6694 u116 116),(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨Z4068,(R Z7649 u28 28),Z4068,Z4068⟩⟩,⟨⟨(R u15 (R u7 Z722 7) 15),Z5363,(R u15 (R u7 Z722 7) 15),(R u15 (R u7 Z722 7) 15)⟩,⟨Z1712,Z5970,Z1712,Z1712⟩,⟨Z2667,(R Z6881 u116 116),Z2667,Z2667⟩,Z4470⟩,⟨⟨(R u84 Z997 84),(R Z5577 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1846,Z6206,Z1846,Z1846⟩,⟨(R u121 Z2958 121),(R Z7093 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4931,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u84 Z1226 84),Z5741,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2188 u110 110),Z6498,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3641,(R (R Z7451 u28 28) u116 116),Z3641,Z3641⟩⟩,⟨⟨Z484,Z5256,Z484,Z484⟩,⟨(R u126 Z1530 126),Z5821,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6750,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z4204,Z7705,Z4204,Z4204⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R Z5384 u107 107),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1749,Z6004,Z1749,Z1749⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6926 u77 77),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4536⟩,⟨⟨Z1023,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1023,Z1023⟩,⟨Z1898,(R Z6260 u77 77),Z1898,Z1898⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7139,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,(R Z4793 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4848 u63 63) u76 76) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5670,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6334,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3318,(R Z7251 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z296,Z5007,Z296,Z296⟩,⟨Z1322,Z5765,Z1322,Z1322⟩,⟨Z2257,(R Z6558 u28 28),Z2257,Z2257⟩,⟨Z3823,(R Z7528 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z5296,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5850,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6791 u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4290,(R Z7763 u28 28),Z4290,Z4290⟩⟩,⟨⟨(R Z888 u20 20),(R (R Z5411 u63 63) u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1792,Z6074,Z1792,Z1792⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6997 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4628⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4873 u76 76) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1124,Z5695,Z1124,Z1124⟩,⟨(R u40 (R (R Z2053 u8 8) u39 39) 40),Z6404,(R u40 (R (R Z2053 u8 8) u39 39) 40),(R u40 (R (R Z2053 u8 8) u39 39) 40)⟩,⟨Z3378,(R (R Z7297 u28 28) u77 77),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z365 71),(R Z5038 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u91 Z1386 91),(R (R Z5782 u63 63) u127 127),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6632,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R (R Z4016 u76 76) u107 107),(R (R Z7595 u28 28) u116 116),(R (R Z4016 u76 76) u107 107),(R (R Z4016 u76 76) u107 107)⟩⟩,⟨⟨(R (R Z700 u77 77) u110 110),(R Z5336 u117 117),(R (R Z700 u77 77) u110 110),(R (R Z700 u77 77) u110 110)⟩,⟨(R u1 Z1666 1),(R (R Z5867 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2631,(R Z6847 u28 28),Z2631,Z2631⟩,⟨Z4404,(R Z7813 u116 116),Z4404,Z4404⟩⟩,⟨⟨Z915,Z5544,Z915,Z915⟩,⟨Z1827,(R Z6170 u77 77),Z1827,Z1827⟩,⟨(R u57 Z2946 57),(R (R Z7066 u77 77) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4708 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4895 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),Z5715,(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6450,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3521,(R Z7392 u77 77),Z3521,Z3521⟩⟩,⟨⟨Z452,Z5202,Z452,Z452⟩,⟨(R u84 Z1435 84),(R (R Z5803 u107 107) u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u15 Z2405 15),(R Z6710 u116 116),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z4084,Z7661,Z4084,Z4084⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5372 u63 63) u127 127),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1726,Z5978,Z1726,Z1726⟩,⟨Z2672,Z6889,Z2672,Z2672⟩,(R Z4480 u107 107)⟩,⟨⟨(R u84 Z1002 84),(R Z5582 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6226 u116 116),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u121 Z2962 121),(R Z7116 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4768 u76 76)⟩⟩,⟨⟨⟨Z247,Z4941,Z247,Z247⟩,⟨(R u57 Z1242 57),(R (R Z5746 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2212 u171 171),Z6508,(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3649,Z7476,Z3649,Z3649⟩⟩,⟨⟨(R Z488 u76 76),Z5266,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u126 Z1539 126),(R Z5828 u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z6754 u28 28),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z4224,(R Z7735 u28 28),Z4224,Z4224⟩⟩,⟨⟨(R u1 Z817 1),(R Z5388 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1754,Z6016,Z1754,Z1754⟩,⟨(R u126 Z2813 126),Z6940,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4552 u63 63) u127 127)⟩,⟨⟨(R (R Z1047 u5 5) u23 23),Z5641,(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨Z1919,(R Z6272 u77 77),Z1919,Z1919⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7159,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,(R Z4797 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4858 u63 63) u76 76) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1104,(R Z5675 u107 107),Z1104,Z1104⟩,⟨(R u71 Z2016 71),Z6350,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3322,Z7259,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z319 71),Z5016,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1337,Z5769,Z1337,Z1337⟩,⟨Z2261,(R Z6568 u28 28),Z2261,Z2261⟩,⟨Z3866,(R Z7555 u116 116),Z3866,Z3866⟩⟩,⟨⟨Z653,Z5301,Z653,Z653⟩,⟨Z1634,Z5855,Z1634,Z1634⟩,⟨(R Z2607 u116 116),Z6814,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z4302,(R Z7767 u28 28),Z4302,Z4302⟩⟩,⟨⟨Z897,(R (R Z5416 u63 63) u127 127),Z897,Z897⟩,⟨Z1814,Z6114,Z1814,Z1814⟩,⟨(R u40 Z2888 40),Z7003,(R u40 Z2888 40),(R u40 Z2888 40)⟩,Z4644⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4881 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1128,Z5699,Z1128,Z1128⟩,⟨Z2083,Z6414,Z2083,Z2083⟩,⟨Z3417,(R (R Z7322 u28 28) u77 77),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z389 1),Z5045,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1390 91),Z5786,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2310,(R Z6646 u116 116),Z2310,Z2310⟩,⟨(R Z4028 u76 76),Z7620,(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩,⟨⟨(R Z704 u110 110),Z5352,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1694 65),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2656,Z6859,Z2656,Z2656⟩,⟨Z4424,(R Z7830 u116 116),Z4424,Z4424⟩⟩,⟨⟨(R (R (R (R Z942 u3 3) u20 20) u23 23) u27 27),(R (R Z5555 u107 107) u117 117),(R (R (R (R Z942 u3 3) u20 20) u23 23) u27 27),(R (R (R (R Z942 u3 3) u20 20) u23 23) u27 27)⟩,⟨(R u40 Z1831 40),Z6178,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u121 Z2950 121),(R Z7072 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4724⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),(R (R Z4899 u76 76) u117 117),(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨Z1212,Z5730,Z1212,Z1212⟩,⟨Z2164,Z6464,Z2164,Z2164⟩,⟨Z3547,(R Z7413 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z459,Z5222,Z459,Z459⟩,⟨Z1464,(R Z5809 u107 107),Z1464,Z1464⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6732 u77 77),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z4100,(R Z7676 u116 116),Z4100,Z4100⟩⟩,⟨⟨Z777,Z5376,Z777,Z777⟩,⟨Z1736,Z5988,Z1736,Z1736⟩,⟨Z2680,Z6895,Z2680,Z2680⟩,Z4492⟩,⟨⟨(R u84 Z1010 84),(R (R Z5586 u63 63) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6234 u77 77),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7128 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4779 u76 76)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R Z4948 u117 117),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R u121 Z1271 121),(R (R Z5751 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2245,Z6522,Z2245,Z2245⟩,⟨Z3690,(R Z7486 u116 116),Z3690,Z3690⟩⟩,⟨⟨Z493,Z5270,Z493,Z493⟩,⟨(R u126 Z1545 126),(R Z5833 u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2518 57),Z6761,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R Z4240 u117 117),(R Z7744 u28 28),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩,⟨⟨(R u65 Z845 65),Z5395,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1758,Z6026,Z1758,Z1758⟩,⟨(R Z2821 u117 117),(R Z6957 u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4568⟩,⟨⟨Z1060,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1060,Z1060⟩,⟨(R Z1923 u117 117),(R Z6292 u77 77),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7182 u77 77),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R Z4824 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29893 ok29893)
