import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s24454 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150593950447406153752) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 918839884616663104) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035941177349128326) (lf 16845684774) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16711884985) (lf 972878686393663536) (lf 16711884985) (lf 16711884985))) (node (node (lf 352267) (lf 7822284272944942678060) (lf 352267) (lf 352267)) (node (lf 102816082649251) (lf 7517061192) (lf 102816082649251) (lf 102816082649251)) (node (lf 46734747664404) (lf 9127067656) (lf 46734747664404) (lf 46734747664404)) (lf 3244337)) (node (node (lf 12013723795) (lf 1116991671688036404) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 917610) (lf 3959873587) (lf 3959873587)) (node (lf 15101313240) (lf 828744804740546580) (lf 15101313240) (lf 15101313240)) (lf 12214951990)) (node (node (lf 50031738724379) (lf 8486457137089800208438) (lf 50031738724379) (lf 50031738724379)) (node (lf 32438948806682) (lf 1130514567077117972) (lf 32438948806682) (lf 32438948806682)) (node (lf 7584211023) (lf 972878684917268506) (lf 7584211023) (lf 7584211023)) (lf 6862963498122637312024))) (node (node (node (lf 1335431) (lf 7084369465202851627036) (lf 1335431) (lf 1335431)) (node (lf 15369412773) (lf 8412724209487914467392) (lf 15369412773) (lf 15369412773)) (node (lf 120410282221763) (lf 16443113520) (lf 120410282221763) (lf 120410282221763)) (node (lf 17249018081) (lf 13154844740) (lf 17249018081) (lf 17249018081))) (node (node (lf 112711552966797) (lf 8412634126500250615852) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292621) (lf 8486529206778466173004) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526426865689) (lf 107761266884616) (lf 66526426865689) (lf 66526426865689)) (lf 83571943604235)) (node (node (lf 99516339658901) (lf 136351522422836) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557064724) (lf 1117015860944126048) (lf 3557064724) (lf 3557064724)) (node (lf 6778798116) (lf 9932374036) (lf 6778798116) (lf 6778798116)) (lf 1116998269764829248)) (node (node (lf 18143888236565) (lf 8486529194683838267446) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362584096) (lf 1130525562327777302) (lf 4362584096) (lf 4362584096)) (node (lf 974931) (lf 130854232637472) (lf 974931) (lf 974931)) (lf 7822239225953552613400))) (node (node (node (lf 4630618117) (lf 8412670146501176623132) (lf 4630618117) (lf 4630618117)) (node (lf 12282355879) (lf 112157702848584) (lf 12282355879) (lf 12282355879)) (node (lf 129756131049668) (lf 16443277380) (lf 129756131049668) (lf 129756131049668)) (node (lf 3195149) (lf 891820483057057854) (lf 3195149) (lf 3195149))) (node (node (lf 1695883) (lf 8265123224305089069100) (lf 1695883) (lf 1695883)) (node (lf 4228243499) (lf 9150566961834990714964) (lf 4228243499) (lf 4228243499)) (node (lf 52232909905995) (lf 693631310576697356) (lf 52232909905995) (lf 52232909905995)) (lf 1116976279532273688)) (node (node (lf 84022336846697872777953286) (lf 102266795671606) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 828762948696850582) (lf 1130493675550572552) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15504007367) (lf 891795194289324054) (lf 15504007367) (lf 15504007367)) (lf 15436177510)) (node (node (lf 2214846491) (lf 12482838586) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 137999849668640) (lf 13624729795) (lf 13624729795)) (node (lf 2056371) (lf 999900283352629284) (lf 2056371) (lf 2056371)) (lf 9150449835259330035736))) (node (node (node (lf 319495) (lf 1116978477548781596) (lf 319495) (lf 319495)) (node (lf 1450149) (lf 1008926169741606984) (lf 1450149) (lf 1450149)) (node (lf 16040714439) (lf 630578716770140168) (lf 16040714439) (lf 16040714439)) (node (lf 3195163) (lf 118760544075846) (lf 3195163) (lf 3195163))) (node (node (lf 11879456909) (lf 8412535051706494795828) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446957) (lf 126458467762266) (lf 62126769446957) (lf 62126769446957)) (node (lf 123710025195727) (lf 828755799320117260) (lf 123710025195727) (lf 123710025195727)) (lf 1008900880973791243)) (node (node (lf 48929945346057) (lf 12214403126) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288703129) (lf 1130496974353940492) (lf 106115288703129) (lf 106115288703129)) (node (lf 58830516477995) (lf 107762206408726) (lf 58830516477995) (lf 58830516477995)) (lf 136347495825419)) (node (node (lf 87045020344130017658339344) (lf 8265123232001670463546) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 117111747289221) (lf 137999715647524) (lf 117111747289221) (lf 117111747289221)) (node (lf 16712130791) (lf 107763280150566) (lf 16712130791) (lf 16712130791)) (lf 8486457120597125791768)))) (node (node (node (node (lf 286731) (lf 9150611964845915668504) (lf 286731) (lf 286731)) (node (lf 55528894275589) (lf 8265096213702441074752) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933166964805) (lf 1130500274902138922) (lf 48933166964805) (lf 48933166964805)) (node (lf 2105595) (lf 107763951239216) (lf 2105595) (lf 2105595))) (node (node (lf 1400971) (lf 864785693569187884) (lf 1400971) (lf 1400971)) (node (lf 837764100167843978) (lf 8265096220299510841420) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 117112149942421) (lf 93467615510536) (lf 117112149942421) (lf 117112149942421)) (lf 3277119)) (node (node (lf 29139004465171) (lf 9150503893848021368884) (lf 29139004465171) (lf 29139004465171)) (node (lf 12148170915) (lf 8486529214475047567450) (lf 12148170915) (lf 12148170915)) (node (lf 1859683) (lf 6051225691885624573972) (lf 1859683) (lf 1859683)) (lf 981886982408585274)) (node (node (lf 85232590957989897477251082) (lf 119858981978166) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 137451504222362) (lf 1130488178931875862) (lf 137451504222362) (lf 137451504222362)) (node (lf 7449927759) (lf 11006148640) (lf 7449927759) (lf 7449927759)) (lf 8043555118842196099096))) (node (node (node (lf 1597579) (lf 9150404801462079504412) (lf 1597579) (lf 1597579)) (node (lf 125906229436549) (lf 9150611986836148224064) (lf 125906229436549) (lf 125906229436549)) (node (lf 981896882577490058) (lf 16845832254) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 3162371) (lf 13289062470) (lf 3162371) (lf 3162371))) (node (node (lf 7527046286980775231620) (lf 8265096202707324796972) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130304007577741) (lf 1035940071595622476) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526426767385) (lf 118756383326216) (lf 66526426767385) (lf 66526426767385)) (lf 702645114081869848)) (node (node (lf 99516339626117) (lf 1008905279691817012) (lf 99516339626117) (lf 99516339626117)) (node (lf 1098979476296319140) (lf 125351842627684) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15906676933) (lf 7231916391796985692180) (lf 15906676933) (lf 15906676933)) (lf 13690830859)) (node (node (lf 144131132739452940) (lf 9150620988537844842550) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 140750441873584) (lf 1130494776270176282) (lf 140750441873584) (lf 140750441873584)) (node (lf 64877763379250) (lf 118753161887776) (lf 64877763379250) (lf 64877763379250)) (lf 819738702179123224))) (node (node (node (lf 11074084997) (lf 9150539909450900865052) (lf 11074084997) (lf 11074084997)) (node (lf 11879637157) (lf 1008922871206674504) (lf 11879637157) (lf 11879637157)) (node (lf 129756131000460) (lf 16845946950) (lf 129756131000460) (lf 129756131000460)) (node (lf 3162383) (lf 13288128574) (lf 3162383) (lf 3162383))) (node (node (lf 1433759) (lf 1008900881645305900) (lf 1433759) (lf 1433759)) (node (lf 7449600047) (lf 1008922872280514644) (lf 7449600047) (lf 7449600047)) (node (lf 51683154083866) (lf 7305604284502109274124) (lf 51683154083866) (lf 51683154083866)) (lf 864776894657298443)) (node (node (lf 100615582834835) (lf 837769593363054646) (lf 100615582834835) (lf 100615582834835)) (node (lf 1107986675685179542) (lf 138001058430984) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 16577781959) (lf 91269531746326) (lf 16577781959) (lf 16577781959)) (lf 16644137080)) (node (node (lf 4228112411) (lf 8043699252721969889338) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 16844832800) (lf 15235375299) (lf 15235375299)) (node (lf 9224480056518695862450) (lf 1071946878650138660) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1026904284635660312))) (node (node (node (lf 1368199) (lf 9150395803058917769260) (lf 1368199) (lf 1368199)) (node (lf 1515697) (lf 1117012562409111624) (lf 1515697) (lf 1515697)) (node (lf 6107603027) (lf 666607513789169672) (lf 6107603027) (lf 6107603027)) (node (lf 3277089) (lf 122060286967896) (lf 3277089) (lf 3277089))) (node (node (lf 1812111379) (lf 7084387492795500675124) (lf 1812111379) (lf 1812111379)) (node (lf 91882494649641645491191824) (lf 125359358771296) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 123160269373598) (lf 12349177868) (lf 123160269373598) (lf 123160269373598)) (lf 1116987274648551468)) (node (node (lf 48930482233353) (lf 100063074910262) (lf 48930482233353) (lf 48930482233353)) (node (lf 136901614280857) (lf 16442818572) (lf 136901614280857) (lf 136901614280857)) (node (lf 58830449360938) (lf 122055857782806) (lf 58830449360938) (lf 58830449360938)) (lf 6862891440528599253016)) (node (node (lf 2885984291) (lf 1026922977138868282) (lf 2885984291) (lf 2885984291)) (node (lf 954875284410613892) (lf 16443015204) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2039929) (lf 828759099868315690) (lf 2039929) (lf 2039929)) (lf 119856968712216)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7822194192156302082076) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148056227) (lf 119859653066816) (lf 12148056227) (lf 12148056227)) (node (lf 1663051) (lf 1130514568553513002) (lf 1663051) (lf 1663051)) (node (lf 140754267570412) (lf 8781623053369664536624) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 42334217805837) (lf 11543314476) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131661) (lf 9150539935839179931724) (lf 26941055131661) (lf 26941055131661)) (node (lf 1098995421161226388) (lf 12349145096) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293511)) (node (node (lf 46732801187861) (lf 8486457135990288580660) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388627) (lf 1035947768579670106) (lf 12282388627) (lf 12282388627)) (node (lf 7181492323) (lf 693635710636474388) (lf 7181492323) (lf 7181492323)) (lf 102261695397899)) (node (node (lf 102814874558611) (lf 12214681654) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356211759) (lf 1130496975025029142) (lf 35738356211759) (lf 35738356211759)) (node (lf 16040706222) (lf 11811553312) (lf 16040706222) (lf 16040706222)) (lf 7822230218754297856024))) (node (node (node (lf 7158066364012550996100) (lf 105563585773596) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 105560633327680) (lf 56628540203047) (lf 56628540203047)) (node (lf 5167988804) (lf 2056376) (lf 5167988804) (lf 5167988804)) (node (lf 3252619) (lf 13557497930) (lf 3252619) (lf 3252619))) (node (node (lf 81605370723245044590002182) (lf 9150539918246993887276) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693907596) (lf 125358553464916) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 136904298930329) (lf 6272559594774731063308) (lf 136904298930329) (lf 136904298930329)) (lf 83571943997464)) (node (node (lf 6641530511650192507012) (lf 1026919678603984948) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1499191) (lf 1117019159479058534) (lf 1499191) (lf 1499191)) (node (lf 1892455) (lf 972878684514615316) (lf 1892455) (lf 1892455)) (lf 1008922871206674439)) (node (node (lf 17594132365324) (lf 7822284280641524072506) (lf 17594132365324) (lf 17594132365324)) (node (lf 1597507) (lf 137999044558874) (lf 1597507) (lf 1597507)) (node (lf 2007251) (lf 13556596768) (lf 2007251) (lf 2007251)) (lf 837753098406936600))) (node (node (node (lf 13221601413) (lf 136349911810076) (lf 13221601413) (lf 13221601413)) (node (lf 12416589991) (lf 1117009263874179144) (lf 12416589991) (lf 12416589991)) (node (lf 7449731147) (lf 1130525565817438282) (lf 7449731147) (lf 7449731147)) (node (lf 3293455) (lf 14898937918) (lf 3293455) (lf 3293455))) (node (node (lf 1187857) (lf 9150611975841031946284) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 1026937270790029396) (lf 11745452199) (lf 11745452199)) (node (lf 122610245001371) (lf 8781343810401557757964) (lf 122610245001371) (lf 122610245001371)) (lf 85769020735499)) (node (node (lf 819742003801809030) (lf 7822284278442500816950) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 101717107974297) (lf 16845438984) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076870067985174806694) (lf 101165136592918) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 125351439925259)) (node (node (lf 10671579287) (lf 8265096210403906191418) (lf 10671579287) (lf 10671579287)) (node (lf 46734412161093) (lf 2007072) (lf 46734412161093) (lf 46734412161093)) (node (lf 2007221) (lf 7969885242734605287460) (lf 2007221) (lf 2007221)) (lf 1116976278525247512))) (node (node (node (lf 40133852274697) (lf 8264961094718503436332) (lf 40133852274697) (lf 40133852274697)) (node (lf 1400875) (lf 1117015860944044104) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 675614713043927048) (lf 14295916691) (lf 14295916691)) (lf 3162407)) (node (node (lf 5570224147) (lf 864790091615698996) (lf 5570224147) (lf 5570224147)) (node (lf 12953460909) (lf 136354475212896) (lf 12953460909) (lf 12953460909)) (node (lf 1843297) (lf 882782497342472204) (lf 1843297) (lf 1843297)) (lf 864790088797028363)) (node (node (lf 119309428007063) (lf 8412634131997808754742) (lf 119309428007063) (lf 119309428007063)) (node (lf 16711622809) (lf 1130488178797658132) (lf 16711622809) (lf 16711622809)) (node (lf 130307430383788) (lf 792718200034033690) (lf 130307430383788) (lf 130307430383788)) (lf 85772107743256)) (node (node (lf 11208532131) (lf 1116994970223198266) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 1130496976098770982) (lf 1630279) (lf 1630279)) (node (lf 991320) (lf 999900283755282474) (lf 991320) (lf 991320)) (lf 10201415704)))) (node (node (node (node (lf 1335429) (lf 8412526031313100505116) (lf 1335429) (lf 1335429)) (node (lf 12148121765) (lf 12885770304) (lf 12148121765) (lf 12148121765)) (node (lf 99739700883462732043010058) (lf 138001058758704) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7919747166) (lf 1507390) (lf 7919747166) (lf 7919747166))) (node (node (lf 112710479126669) (lf 94565114118188) (lf 112710479126669) (lf 112710479126669)) (node (lf 26391299309580) (lf 13691125836) (lf 26391299309580) (lf 26391299309580)) (node (lf 66526963769429) (lf 882780298319216648) (lf 66526963769429) (lf 66526963769429)) (lf 3285391)) (node (node (lf 99516339626131) (lf 123157382692916) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482805) (lf 8486529217773582450784) (lf 1482805) (lf 1482805)) (node (lf 15504007331) (lf 765693303332274196) (lf 15504007331) (lf 15504007331)) (lf 1026926274868150283)) (node (node (lf 8043618172539944263818) (lf 981884781439172662) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 96111964126363120197550110) (lf 1130512368188047382) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7584202800) (lf 108863999754272) (lf 7584202800) (lf 7584202800)) (lf 810731503327019032))) (node (node (node (lf 2483101701) (lf 864776897476165660) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912193109417990) (lf 1008918473160097864) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 130305886871749) (lf 138002265882686) (lf 130305886871749) (lf 130305886871749)) (node (lf 3211529) (lf 15973417070) (lf 3211529) (lf 3211529))) (node (node (lf 1433745) (lf 126455380754476) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 136353669906516) (lf 3288719399) (lf 3288719399)) (node (lf 136354006204568) (lf 81373255860236) (lf 136354006204568) (lf 136354006204568)) (lf 981868290979348504)) (node (node (lf 7822230220957885309060) (lf 1116991671688364084) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 531458844581576742) (lf 1130484879457419272) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 61029808136231) (lf 999880487445446676) (lf 61029808136231) (lf 61029808136231)) (lf 15033491552)) (node (node (lf 10537353356) (lf 8486367067296275890234) (lf 10537353356) (lf 10537353356)) (node (lf 13356277955) (lf 16845586458) (lf 13356277955) (lf 13356277955)) (node (lf 2023635) (lf 7969759141945038684196) (lf 2023635) (lf 2023635)) (lf 8265006119719660945432))) (node (node (node (lf 7231862348606289805445) (lf 1008892085552283676) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1515687) (lf 15435874376) (lf 1515687) (lf 1515687)) (node (lf 13893198023) (lf 16846274670) (lf 13893198023) (lf 13893198023)) (node (lf 3162391) (lf 1071978764487606334) (lf 3162391) (lf 3162391))) (node (node (lf 2214731785) (lf 6863008549512073887796) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 1117009263874359380) (lf 1450033) (lf 1450033)) (node (lf 1126021967331803290) (lf 891789696731185164) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 819749693805658123)) (node (node (lf 13745439023113) (lf 8486367065097252634678) (lf 13745439023113) (lf 13745439023113)) (node (lf 136902151184567) (lf 1130485979237498892) (lf 136902151184567) (lf 136902151184567)) (node (lf 2040037) (lf 972878684648833046) (lf 2040037) (lf 2040037)) (lf 136348502524010)) (node (node (lf 35736342732825) (lf 9150539925943575281722) (lf 35736342732825) (lf 35736342732825)) (node (lf 117111747289283) (lf 1130494776941264932) (lf 117111747289283) (lf 117111747289283)) (node (lf 8121147447) (lf 972878685722574886) (lf 8121147447) (lf 8121147447)) (lf 9150503878454858579992))) (node (node (node (lf 9731907717) (lf 9150404810258172526636) (lf 9731907717) (lf 9731907717)) (node (lf 90068884478223274941366282) (lf 1117018059967332424) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1744981) (lf 7969669054559328321544) (lf 1744981) (lf 1744981)) (lf 3309863)) (node (node (lf 10403094675) (lf 954862082686779444) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 136354743648356) (lf 1466419) (lf 1466419)) (node (lf 6510329888) (lf 999876089398935564) (lf 6510329888) (lf 6510329888)) (lf 98963160465419)) (node (node (lf 972861642219094152) (lf 116560447045686) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638576050203) (lf 1130496974890811412) (lf 34638576050203) (lf 34638576050203)) (node (lf 62129856929871) (lf 10335027226) (lf 62129856929871) (lf 62129856929871)) (lf 702645112269930520)) (node (node (lf 11476983971) (lf 1026926274868215872) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 1130511269750145062) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905775325369) (lf 972870983906476074) (lf 136905775325369) (lf 136905775325369)) (lf 9150566928849641881624))))) (node (node (node (node (node (lf 286725) (lf 8486529178191163850776) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 9150503900445091135552) (lf 1351717) (lf 1351717)) (node (lf 126457193447558) (lf 1130522264866586662) (lf 126457193447558) (lf 126457193447558)) (node (lf 9445854497302812229816) (lf 1071957878195994672) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 614411) (lf 105564659515436) (lf 614411) (lf 614411)) (node (lf 6862972516324592599178) (lf 136347495776328) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48384216432660) (lf 972852292208558088) (lf 48384216432660) (lf 48384216432660)) (lf 3260721)) (node (node (lf 12013756563) (lf 7822338320538517733428) (lf 12013756563) (lf 12013756563)) (node (lf 3959840787) (lf 16643981418) (lf 3959840787) (lf 3959840787)) (node (lf 140752589668568) (lf 7231799298206673846292) (lf 140752589668568) (lf 140752589668568)) (lf 1116992772475125814)) (node (node (lf 50031738707987) (lf 954863183674900534) (lf 50031738707987) (lf 50031738707987)) (node (lf 102816351084699) (lf 16845537300) (lf 102816351084699) (lf 102816351084699)) (node (lf 7449960551) (lf 999900282681540634) (lf 7449960551) (lf 7449960551)) (lf 774702703623634968))) (node (node (node (lf 1597575) (lf 7822239228152575868956) (lf 1597575) (lf 1597575)) (node (lf 99517413499013) (lf 1008911876761583680) (lf 99517413499013) (lf 99517413499013)) (node (lf 120410416439491) (lf 16845766704) (lf 120410416439491) (lf 120410416439491)) (node (lf 17249018049) (lf 972885284000301124) (lf 17249018049) (lf 17249018049))) (node (node (lf 6346382602072256233604) (lf 9150503889449974857772) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 1026932872340865100) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526963769417) (lf 7969876220142187741192) (lf 66526963769417) (lf 66526963769417)) (lf 1105931)) (node (node (lf 117108525703317) (lf 8265123228703135580212) (lf 117108525703317) (lf 117108525703317)) (node (lf 101716973740181) (lf 1117015860944175200) (lf 101716973740181) (lf 101716973740181)) (node (lf 55531914428452) (lf 972858889278324756) (lf 55531914428452) (lf 55531914428452)) (lf 1105992)) (node (node (lf 18143888236557) (lf 1026920777712959542) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738289045536) (lf 1130534358420930582) (lf 35738289045536) (lf 35738289045536)) (node (lf 811091) (lf 107756703432736) (lf 811091) (lf 811091)) (lf 8264961083723387158552))) (node (node (node (lf 2483200005) (lf 8486457122796149047324) (lf 2483200005) (lf 2483200005)) (node (lf 15503646887) (lf 1117004865827602504) (lf 15503646887) (lf 15503646887)) (node (lf 112713499443340) (lf 1130525565414785092) (lf 112713499443340) (lf 112713499443340)) (node (lf 3244301) (lf 13153894462) (lf 3244301) (lf 3244301))) (node (node (lf 1302663) (lf 981879283881033772) (lf 1302663) (lf 1302663)) (node (lf 7449468971) (lf 8412724220483030745172) (lf 7449468971) (lf 7449468971)) (node (lf 52232909840411) (lf 6272586616372495335436) (lf 52232909840411) (lf 52232909840411)) (lf 774704900767711243)) (node (node (lf 10256524826167014998022) (lf 8043618185729653817398) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1107986675685277862) (lf 1130494775062216712) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16577847527) (lf 10066591766) (lf 16577847527) (lf 16577847527)) (lf 1138794)) (node (node (lf 2214846487) (lf 1008908577555415098) (lf 2214846487) (lf 2214846487)) (node (lf 14161600707) (lf 138000118136864) (lf 14161600707) (lf 14161600707)) (node (lf 1859795) (lf 882795691482005540) (lf 1859795) (lf 1859795)) (lf 918817891968155672))) (node (node (node (lf 581639) (lf 6715425585324827770924) (lf 581639) (lf 581639)) (node (lf 12416491657) (lf 1026940568519524424) (lf 12416491657) (lf 12416491657)) (node (lf 16040845519) (lf 76974940848136) (lf 16040845519) (lf 16040845519)) (node (lf 3178785) (lf 122059079008326) (lf 3178785) (lf 3178785))) (node (node (lf 11879456905) (lf 819754095341912116) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446929) (lf 14630600794) (lf 62126769446929) (lf 62126769446929)) (node (lf 123710025195679) (lf 765688906628022284) (lf 123710025195679) (lf 123710025195679)) (lf 94565113888779)) (node (node (lf 18143619751945) (lf 981884780365283382) (lf 18143619751945) (lf 18143619751945)) (node (lf 136902151184565) (lf 1130500272888872972) (lf 136902151184565) (lf 136902151184565)) (node (lf 60480320979018) (lf 108861718052886) (lf 60480320979018) (lf 60480320979018)) (lf 136348770959472)) (node (node (lf 87046200935750735069642768) (lf 981886980462428218) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125907840311429) (lf 1130511269615927332) (lf 125907840311429) (lf 125907840311429)) (node (lf 16712130743) (lf 7969876236634862157862) (lf 16712130743) (lf 16712130743)) (lf 954846691000483864)))) (node (node (node (node (lf 286739) (lf 1116976278525526040) (lf 286739) (lf 286739)) (node (lf 10773132750418740527108) (lf 8412670166292385923136) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 40136939708425) (lf 138001058709546) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056429) (lf 7969876242132420296752) (lf 2056429) (lf 2056429))) (node (node (lf 1663115) (lf 864785693971841068) (lf 1663115) (lf 1663115)) (node (lf 837765199679471754) (lf 8486457149184428113996) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 119311307415701) (lf 96766150443016) (lf 119311307415701) (lf 119311307415701)) (lf 3309887)) (node (node (lf 29139004497941) (lf 116560312827956) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170899) (lf 1026940568922259546) (lf 12148170899) (lf 12148170899)) (node (lf 6913040483) (lf 6272586620770541846548) (lf 6913040483) (lf 6913040483)) (lf 981886982677020730)) (node (node (lf 85232590957989897410068490) (lf 123157516910646) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1126002723126591642) (lf 137998775877654) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7449927727) (lf 891803990382395424) (lf 7449927727) (lf 7449927727)) (lf 8264916047727113371672))) (node (node (node (lf 1335443) (lf 7084387479601361141788) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 1035933474525855808) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 981897982089117834) (lf 138001998348358) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3187075) (lf 972886383511928902) (lf 3187075) (lf 3187075))) (node (node (lf 385035) (lf 8412670155297269645356) (lf 385035) (lf 385035)) (node (lf 130303739076749) (lf 1117004865827848268) (lf 130303739076749) (lf 130303739076749)) (node (lf 136904298930389) (lf 122054918258696) (lf 136904298930389) (lf 136904298930389)) (lf 774702701744422923)) (node (node (lf 117108525670533) (lf 1008905280094470196) (lf 117108525670533) (lf 117108525670533)) (node (lf 1098979476296319124) (lf 1117018059967381604) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15906676901) (lf 96766955749396) (lf 15906676901) (lf 15906676901)) (lf 112157300195339)) (node (node (lf 17594132414484) (lf 1116992771199942710) (lf 17594132414484) (lf 17594132414484)) (node (lf 17181450424) (lf 1130496975293464602) (lf 17181450424) (lf 17181450424)) (node (lf 2023669) (lf 13153894432) (lf 2023669) (lf 2023669)) (lf 819738702581776408))) (node (node (node (lf 13221568645) (lf 123155772080156) (lf 13221568645) (lf 13221568645)) (node (lf 12416508069) (lf 1035944469373550664) (lf 12416508069) (lf 12416508069)) (node (lf 1695823) (lf 1130525565549002822) (lf 1695823) (lf 1695823)) (node (lf 3211535) (lf 972886377069330494) (lf 3211535) (lf 3211535))) (node (node (lf 1695903) (lf 1008900882047959084) (lf 1695903) (lf 1695903)) (node (lf 11879702699) (lf 9150593983432754987092) (lf 11879702699) (lf 11879702699)) (node (lf 51683154018330) (lf 84671790792716) (lf 51683154018330) (lf 51683154018330)) (lf 918820090991050763)) (node (node (lf 6715326495144419672198) (lf 837769593765707830) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1107986125593821334) (lf 137997836599304) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16577781927) (lf 93468555034646) (lf 16577781927) (lf 16577781927)) (lf 123152416636939)) (node (node (lf 4228112407) (lf 8412634134196832010298) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 138001863180320) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2040053) (lf 107763145932836) (lf 2040053) (lf 2040053)) (lf 1035911484024619032))) (node (node (node (lf 1630343) (lf 6863008545114027376684) (lf 1630343) (lf 1630343)) (node (lf 1450121) (lf 1026943867054456904) (lf 1450121) (lf 1450121)) (node (lf 6107586579) (lf 828743704423596040) (lf 6107586579) (lf 6107586579)) (node (lf 3178789) (lf 130856380121176) (lf 3178789) (lf 3178789))) (node (node (lf 5570207763) (lf 864790089333997620) (lf 5570207763) (lf 5570207763)) (node (lf 11216124835161333678096) (lf 126458870415456) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1008928926708908190) (lf 972878683977744396) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 1116987274916986924)) (node (node (lf 84122774184073) (lf 1116992771199664182) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526425) (lf 16845471756) (lf 12953526425) (lf 12953526425)) (node (lf 15906676941) (lf 130851950936086) (lf 15906676941) (lf 15906676941)) (lf 7084252369413516525592)) (node (node (lf 2886000675) (lf 9150611983537613340730) (lf 2886000675) (lf 2886000675)) (node (lf 1026932878448541828) (lf 16845668388) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8121139288) (lf 7969786166841337839658) (lf 8121139288) (lf 8121139288)) (lf 123155503644696)))) (node (node (node (node (lf 1106053) (lf 774704904928591900) (lf 1106053) (lf 1106053)) (node (lf 15369281699) (lf 123158187999296) (lf 15369281699) (lf 15369281699)) (node (lf 58829979623499) (lf 16845717546) (lf 58829979623499) (lf 58829979623499)) (node (lf 7986864191) (lf 8781650074967428808752) (lf 7986864191) (lf 7986864191))) (node (node (lf 80999653353768227677749252) (lf 981879282807144492) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 123158993305676) (lf 24741897609229) (lf 24741897609229)) (node (lf 1098997070629994644) (lf 972878683709308936) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3162443)) (node (node (lf 83417800140907063963435012) (lf 954862084163272756) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550824099) (lf 119854284488794) (lf 12550824099) (lf 12550824099)) (node (lf 15369789635) (lf 7305604288900155785236) (lf 15369789635) (lf 15369789635)) (lf 1116994971498381370)) (node (node (lf 120409073885339) (lf 12214730806) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362592311) (lf 1130500273559961622) (lf 4362592311) (lf 4362592311)) (node (lf 131407076245678) (lf 972874282441244704) (lf 131407076245678) (lf 131407076245678)) (lf 98966247473176))) (node (node (node (lf 1089541) (lf 8043645193033766928412) (lf 1089541) (lf 1089541)) (node (lf 10846928735012479320070) (lf 1116998268758081600) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5167988748) (lf 138003608961118) (lf 5167988748) (lf 5167988748)) (node (lf 3293443) (lf 999910180299456586) (lf 3293443) (lf 3293443))) (node (node (lf 1187979) (lf 119858310889516) (lf 1187979) (lf 1187979)) (node (lf 1062944631225090188) (lf 126458065109076) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 136354476007636) (lf 828743704692031500) (lf 136354476007636) (lf 136354476007636)) (lf 954846689523597323)) (node (node (lf 7822122132367603810436) (lf 1035926877858742324) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 34638307680279) (lf 136347495825514) (lf 34638307680279) (lf 34638307680279)) (node (lf 61029808365607) (lf 999900282278887444) (lf 61029808365607) (lf 61029808365607)) (lf 1008922871206674443)) (node (node (lf 86322065875085) (lf 105565599039546) (lf 86322065875085) (lf 86322065875085)) (node (lf 4765294659) (lf 1130511268944838682) (lf 4765294659) (lf 4765294659)) (node (lf 2007219) (lf 14496235552) (lf 2007219) (lf 2007219)) (lf 9150422813661565763608))) (node (node (node (lf 11074183301) (lf 981870487788011548) (lf 11074183301) (lf 11074183301)) (node (lf 11879637129) (lf 14630469704) (lf 11879637129) (lf 11879637129)) (node (lf 6375989319) (lf 1130534361910591562) (lf 6375989319) (lf 6375989319)) (node (lf 3178773) (lf 15972810814) (lf 3178773) (lf 3178773))) (node (node (lf 1140957193) (lf 9150620983040286703660) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 1035944469642133588) (lf 16040452267) (lf 16040452267)) (node (lf 120410684874907) (lf 765688905285763084) (lf 120410684874907) (lf 120410684874907)) (lf 85769423388683)) (node (node (lf 819742003734659206) (lf 105565330604086) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136901614297269) (lf 1130522262853320712) (lf 136901614297269) (lf 136901614297269)) (node (lf 16711999717) (lf 882806692101259286) (lf 16711999717) (lf 16711999717)) (lf 125351842578443)) (node (node (lf 14966579355) (lf 8412670162993851039802) (lf 14966579355) (lf 14966579355)) (node (lf 55530505183301) (lf 2056224) (lf 55530505183301) (lf 55530505183301)) (node (lf 2023543) (lf 118758262374436) (lf 2023543) (lf 2023543)) (lf 7822338305145354944536))) (node (node (node (lf 9739988966106397196292) (lf 8412535047308448284716) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 32438747504683) (lf 1035953265466703944) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698569923) (lf 6493929528659879837704) (lf 14698569923) (lf 14698569923)) (lf 3211559)) (node (node (lf 3422773267) (lf 864790092018352180) (lf 3422773267) (lf 3422773267)) (node (lf 11879686289) (lf 126459138850916) (lf 11879686289) (lf 11879686289)) (node (lf 53332690018337) (lf 909804095509348364) (lf 53332690018337) (lf 53332690018337)) (lf 918833285130780683)) (node (node (lf 119307280490633) (lf 918834386655871030) (lf 119307280490633) (lf 119307280490633)) (node (lf 1531963) (lf 137998641659924) (lf 1531963) (lf 1531963)) (node (lf 1957999) (lf 101165404782618) (lf 1957999) (lf 1957999)) (lf 8412417942723020161048)) (node (node (lf 11476967587) (lf 918839882200711232) (lf 11476967587) (lf 11476967587)) (node (lf 56629748359235) (lf 1130500274633703462) (lf 56629748359235) (lf 56629748359235)) (node (lf 141303956299993) (lf 1071957877793341482) (lf 141303956299993) (lf 141303956299993)) (lf 10201464856)))) (node (node (node (node (lf 1597573) (lf 8486313007608072929308) (lf 1597573) (lf 1597573)) (node (lf 11611185285) (lf 12885819456) (lf 11611185285) (lf 11611185285)) (node (lf 99740291179273090748661770) (lf 138000520953904) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7919747134) (lf 118759604551742) (lf 7919747134) (lf 7919747134))) (node (node (lf 95118293049477) (lf 1116987273641525292) (lf 95118293049477) (lf 95118293049477)) (node (lf 24741830492172) (lf 136353133035596) (lf 24741830492172) (lf 24741830492172)) (node (lf 53332287332377) (lf 891787497708175368) (lf 53332287332377) (lf 53332287332377)) (lf 3252619)) (node (node (lf 117108525670547) (lf 126455917625396) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557179428) (lf 1026943867457142880) (lf 3557179428) (lf 3557179428)) (node (lf 1035953273856082082) (lf 101165002129428) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 105560230330375)) (node (node (lf 8043618171440365453450) (lf 9150566945342316298294) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581121) (lf 1130514567211335702) (lf 1581121) (lf 1581121)) (node (lf 7584202800) (lf 1507360) (lf 7584202800) (lf 7584202800)) (lf 6863008534118911098904))) (node (node (node (lf 4630585349) (lf 954848888547246108) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 1026932871938015304) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713566560397) (lf 2056254) (lf 112713566560397) (lf 112713566560397)) (node (lf 3227913) (lf 999917876880851032) (lf 3227913) (lf 3227913))) (node (node (lf 1695889) (lf 11543593004) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 8265123246295321624660) (lf 4228259887) (lf 4228259887)) (node (lf 136354476007576) (lf 7969660049559096819724) (lf 136354476007576) (lf 136354476007576)) (lf 1008889888743620632)) (node (node (lf 1237015) (lf 7084387493895012302902) (lf 1237015) (lf 1237015)) (node (lf 531458844581576726) (lf 1130485978969063432) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 65427854647335) (lf 118757188632596) (lf 65427854647335) (lf 65427854647335)) (lf 15033171979)) (node (node (lf 86321998758028) (lf 864793390150582330) (lf 86321998758028) (lf 86321998758028)) (node (lf 13624713411) (lf 1130525562596212762) (lf 13624713411) (lf 13624713411)) (node (lf 2023603) (lf 7969786163542802956324) (lf 2023603) (lf 2023603)) (lf 8412580072309605793816))) (node (node (node (lf 1105927) (lf 1026906484061798428) (lf 1105927) (lf 1105927)) (node (lf 1368201) (lf 868424) (lf 1368201) (lf 1368201)) (node (lf 14966972619) (lf 1130534363252768862) (lf 14966972619) (lf 14966972619)) (node (lf 3227927) (lf 108864805060676) (lf 3227927) (lf 3227927))) (node (node (lf 3288473609) (lf 7084369478396991160372) (lf 3288473609) (lf 3288473609)) (node (lf 35737416622125) (lf 1117009263874408532) (lf 35737416622125) (lf 35737416622125)) (node (lf 1126020317460381850) (lf 9395503116) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 864785690750451723)) (node (node (lf 48929945346069) (lf 864791191127326774) (lf 48929945346069) (lf 48929945346069)) (node (lf 16711622839) (lf 137998104789004) (lf 16711622839) (lf 16711622839)) (node (lf 16644882660) (lf 999900282413105174) (lf 16644882660) (lf 16644882660)) (lf 136347495776267)) (node (node (lf 53328528777241) (lf 119859250413626) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907840311491) (lf 1130496975964553252) (lf 125907840311491) (lf 125907840311491)) (node (lf 974951) (lf 999900283486847014) (lf 974951) (lf 974951)) (lf 116558433779736))) (node (node (node (lf 684626317392527492) (lf 7084387488397454164012) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90068884532267570048622602) (lf 126450951569480) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48933972254741) (lf 693629111553441800) (lf 48933972254741) (lf 48933972254741)) (lf 3195179)) (node (node (lf 12013707411) (lf 12080185396) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 15435907174) (lf 3691421747) (lf 3691421747)) (node (lf 6510280736) (lf 1071933684510605324) (lf 6510280736) (lf 6510280736)) (lf 98963563118603)) (node (node (lf 972878684850667656) (lf 8043735279319965663286) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 34088820293674) (lf 1130500273425743892) (lf 34088820293674) (lf 34088820293674)) (node (lf 62129856929839) (lf 972862187813208090) (lf 62129856929839) (lf 62129856929839)) (lf 9150287705672744402968)) (node (node (lf 12013854883) (lf 1116998268757803072) (lf 12013854883) (lf 12013854883)) (node (lf 12027736542807803314182) (lf 1130512369261789222) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 17249018073) (lf 1071950177185021994) (lf 17249018073) (lf 17249018073)) (lf 8412724187497681911832))))) (node (node (node (node (node (lf 548869) (lf 1026904285038542872) (lf 548869) (lf 548869)) (node (lf 55528894275619) (lf 116561118134336) (lf 55528894275619) (lf 55528894275619)) (node (lf 126457663250566) (lf 1130525563401519142) (lf 126457663250566) (lf 126457663250566)) (node (lf 2056411) (lf 882802288551772208) (lf 2056411) (lf 2056411))) (node (node (lf 1155211) (lf 8043645201829859950636) (lf 1155211) (lf 1155211)) (node (lf 783720904639398026) (lf 136347495825480) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 119311307530437) (lf 90169080578056) (lf 119311307530437) (lf 119311307530437)) (lf 3309873)) (node (node (lf 14161240211) (lf 8265060178308352278580) (lf 14161240211) (lf 14161240211)) (node (lf 12282405043) (lf 16643981424) (lf 12282405043) (lf 12282405043)) (node (lf 17181712606) (lf 82473304375316) (lf 17181712606) (lf 17181712606)) (lf 12482723851)) (node (node (lf 85231410240267290920763402) (lf 954863184077553718) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 137451504287914) (lf 1130525562193559572) (lf 137451504287914) (lf 137451504287914)) (node (lf 61030076833871) (lf 882790193923866650) (lf 61030076833871) (lf 61030076833871)) (lf 7822194189957278826520))) (node (node (node (lf 1204363) (lf 100066027552796) (lf 1204363) (lf 1204363)) (node (lf 125906229502117) (lf 1026926275271098432) (lf 125906229502117) (lf 125906229502117)) (node (lf 927853687049044106) (lf 1130525564072607792) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17248821441) (lf 999906881764573252) (lf 17248821441) (lf 17248821441))) (node (node (lf 7526974222789667537028) (lf 116559775957036) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739125901) (lf 1026932872743518284) (lf 130303739125901) (lf 130303739125901)) (node (lf 53332287234073) (lf 108860778528776) (lf 53332287234073) (lf 53332287234073)) (lf 136348502523915)) (node (node (lf 99516071190661) (lf 981883682330198068) (lf 99516071190661) (lf 99516071190661)) (node (lf 99517816152213) (lf 1035953265735155812) (lf 99517816152213) (lf 99517816152213)) (node (lf 6778552356) (lf 7231871355800711905300) (lf 6778552356) (lf 6778552356)) (lf 123154362794056)) (node (node (lf 15944730714125) (lf 1026920778115612726) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362469408) (lf 137999044313114) (lf 4362469408) (lf 4362469408)) (node (lf 811059) (lf 108856349278240) (lf 811059) (lf 811059)) (lf 8412535036313332006936))) (node (node (node (lf 9463472261) (lf 954848890023739420) (lf 9463472261) (lf 9463472261)) (node (lf 127005875298467) (lf 14227767368) (lf 127005875298467) (lf 127005875298467)) (node (lf 129756131049612) (lf 1130514570432561222) (lf 129756131049612) (lf 129756131049612)) (node (lf 3260685) (lf 972885277557686334) (lf 3260685) (lf 3260685))) (node (node (lf 1433735) (lf 9150566939844758159404) (lf 1433735) (lf 1433735)) (node (lf 4228243495) (lf 8486511196778003169364) (lf 4228243495) (lf 4228243495)) (node (lf 50033349713947) (lf 828747003226963980) (lf 50033349713947) (lf 50033349713947)) (lf 810733698323546123)) (node (node (lf 10256632915856673923078) (lf 8412553067204515938358) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1107986675685277846) (lf 1130496974085505032) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 16040911047) (lf 972859988789952534) (lf 16040911047) (lf 16040911047)) (lf 16644104312)) (node (node (lf 4228128799) (lf 102262098165818) (lf 4228128799) (lf 4228128799)) (node (lf 15235342531) (lf 138000520839200) (lf 15235342531) (lf 15235342531)) (node (lf 1859763) (lf 11006361636) (lf 1859763) (lf 1859763)) (lf 954846689523990552))) (node (node (node (lf 1122439) (lf 7822230229749414133804) (lf 1122439) (lf 1122439)) (node (lf 1515685) (lf 119853881704520) (lf 1515685) (lf 1515685)) (node (lf 1071978770998051014) (lf 5534689829625983565832) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3211553) (lf 130855172161606) (lf 3211553) (lf 3211553))) (node (node (lf 1204243) (lf 819754095744565300) (lf 1204243) (lf 1204243)) (node (lf 11215908654132681342992) (lf 14630649946) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123160269373646) (lf 7969759128750899150860) (lf 123160269373646) (lf 123160269373646)) (lf 94567328989228)) (node (node (lf 48930482233365) (lf 1026920777310076982) (lf 48930482233365) (lf 48930482233365)) (node (lf 12416622745) (lf 137998105034764) (lf 12416622745) (lf 12416622745)) (node (lf 60480320978986) (lf 111060741341206) (lf 60480320978986) (lf 60480320978986)) (lf 6346382606463792283672)) (node (node (lf 1335331) (lf 981886980865081402) (lf 1335331) (lf 1335331)) (node (lf 125908377182341) (lf 1130512369127571492) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577781943) (lf 108862791794726) (lf 16577781943) (lf 16577781943)) (lf 954846691403137048)))) (node (node (node (node (lf 548883) (lf 1116976278525575192) (lf 548883) (lf 548883)) (node (lf 10773348923200854310916) (lf 954868681233039424) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166964745) (lf 138000118300714) (lf 48933166964745) (lf 48933166964745)) (node (lf 2105581) (lf 108863462883376) (lf 2105581) (lf 2105581))) (node (node (lf 1155085) (lf 9150449846254446313516) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 954875278302806092) (lf 1417261) (lf 1417261)) (node (lf 1098997070630109380) (lf 7969786148149640167432) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3162439)) (node (node (lf 46731190542357) (lf 8265096207105371308084) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550856883) (lf 9150612001129799385178) (lf 12550856883) (lf 12550856883)) (node (lf 7181475939) (lf 6493947549655459119124) (lf 7181475939) (lf 7181475939)) (lf 1008908580441292858)) (node (node (lf 102815008792731) (lf 125356540198966) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356244535) (lf 1130493676490096662) (lf 35738356244535) (lf 35738356244535)) (node (lf 16040902862) (lf 11140382752) (lf 16040902862) (lf 16040902862)) (lf 774702705905336344))) (node (node (node (lf 1597587) (lf 8043618171436002656284) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 1035933474928508992) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 138002266783818) (lf 1679437) (lf 1679437)) (node (lf 3195139) (lf 999907981276201030) (lf 3195139) (lf 3195139))) (node (node (lf 385055) (lf 954857686116761644) (lf 385055) (lf 385055)) (node (lf 792728653582860428) (lf 119860995244116) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709622493337) (lf 130851011411976) (lf 123709622493337) (lf 123709622493337)) (lf 819738704393715736)) (node (node (lf 117110136348821) (lf 9150593965840568942644) (lf 117110136348821) (lf 117110136348821)) (node (lf 1098977826827436180) (lf 1117018059967430756) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15369543845) (lf 101165002375188) (lf 15369543845) (lf 15369543845)) (lf 112157702848523)) (node (node (lf 17594132414476) (lf 1116992771199991862) (lf 17594132414476) (lf 17594132414476)) (node (lf 17181450416) (lf 1130500273828397082) (lf 17181450416) (lf 17181450416)) (node (lf 2056437) (lf 13288128544) (lf 2056437) (lf 2056437)) (lf 9150404799263056248856))) (node (node (node (lf 10000375941) (lf 126454307012636) (lf 10000375941) (lf 10000375941)) (node (lf 11208532105) (lf 116555346772040) (lf 11208532105) (lf 11208532105)) (node (lf 5302214727) (lf 1130534361642156102) (lf 5302214727) (lf 5302214727)) (node (lf 3244303) (lf 972888576092618814) (lf 3244303) (lf 3244303))) (node (node (lf 1695919) (lf 9150593961442522431532) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 8486529211176512684116) (lf 11879702695) (lf 11879702695)) (node (lf 50033282596890) (lf 7969687071156861091852) (lf 50033282596890) (lf 50033282596890)) (lf 954848888546885643)) (node (node (lf 711652314142883974) (lf 9150422830154240180278) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106115288719541) (lf 1130514566271811592) (lf 106115288719541) (lf 106115288719541)) (node (lf 15503777959) (lf 96767089967126) (lf 15503777959) (lf 15503777959)) (lf 123152819290123)) (node (node (lf 6375596055) (lf 9150503897146556252218) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 138001997414432) (lf 1613893) (lf 1613893)) (node (lf 2007269) (lf 7969876235535350530084) (lf 2007269) (lf 2007269)) (lf 83569997840408))) (node (node (node (lf 1122313) (lf 7084369473998944649260) (lf 1122313) (lf 1122313)) (node (lf 1515657) (lf 123152416637000) (lf 1515657) (lf 1515657)) (node (lf 14698586323) (lf 81372987424776) (lf 14698586323) (lf 14698586323)) (node (lf 3195173) (lf 130856782774366) (lf 3195173) (lf 3195173))) (node (node (lf 1812127763) (lf 8412580087702768582708) (lf 1812127763) (lf 1812127763)) (node (lf 11879702701) (lf 15033253984) (lf 11879702701) (lf 11879702701)) (node (lf 123160269275294) (lf 999900281742016524) (lf 123160269275294) (lf 123160269275294)) (lf 819754097556504628)) (node (node (lf 119307280507029) (lf 7822338321638029361206) (lf 119307280507029) (lf 119307280507029)) (node (lf 16711688377) (lf 1130525561656688652) (lf 16711688377) (lf 16711688377)) (node (lf 15906676909) (lf 738675003700281370) (lf 15906676909) (lf 15906676909)) (lf 702645109585575960)) (node (node (lf 3422904355) (lf 1035930175990972474) (lf 3422904355) (lf 3422904355)) (node (lf 1026937276495052932) (lf 1130525563267301412) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 991350) (lf 12349423658) (lf 991350) (lf 991350)) (lf 125354526933016)))) (node (node (node (node (lf 1138821) (lf 9150359765465805717532) (lf 1138821) (lf 1138821)) (node (lf 125905692565667) (lf 125357211287616) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979639883) (lf 1130525563669954602) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986733119) (lf 107764488110142) (lf 7986733119) (lf 7986733119))) (node (node (lf 81000833945388945089052676) (lf 1008900880974020652) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 125358016593996) (lf 26941055082509) (lf 26941055082509)) (node (lf 1777753) (lf 999900281473581064) (lf 1777753) (lf 1777753)) (lf 3195211)) (node (node (lf 83418980732527781374738436) (lf 954862084565925940) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550824083) (lf 1117012562409242714) (lf 12550824083) (lf 12550824083)) (node (lf 15369789603) (lf 84672327663636) (lf 15369789603) (lf 15369789603)) (lf 105562176553024)) (node (node (lf 6862900449933387776138) (lf 136351656640566) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576148527) (lf 138001058545686) (lf 34638576148527) (lf 34638576148527)) (node (lf 131407076245678) (lf 12348538912) (lf 131407076245678) (lf 131407076245678)) (lf 8412526029114077249560))) (node (node (node (lf 872488965) (lf 8412580074508629049372) (lf 872488965) (lf 872488965)) (node (lf 10847144907794593103878) (lf 1116998268758130752) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 42336164282380) (lf 138004682702958) (lf 42336164282380) (lf 42336164282380)) (node (lf 3318163) (lf 14497022040) (lf 3318163) (lf 3318163))) (node (node (lf 1187975) (lf 123156845821996) (lf 1187975) (lf 1187975)) (node (lf 1062946280693858444) (lf 14227947604) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123159866671256) (lf 666609714825691148) (lf 123159866671256) (lf 123159866671256)) (lf 10201653272)) (node (node (lf 7822230220957885309074) (lf 98963563561012) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 34638307581975) (lf 1130480481410842632) (lf 34638307581975) (lf 34638307581975)) (node (lf 56631493189671) (lf 882786895388983316) (lf 56631493189671) (lf 56631493189671)) (lf 14630838362)) (node (node (lf 86321998758028) (lf 8043645209526441345082) (lf 86321998758028) (lf 86321998758028)) (node (lf 5570601027) (lf 1130512368456482842) (lf 5570601027) (lf 5570601027)) (node (lf 2056439) (lf 14898937888) (lf 2056439) (lf 2056439)) (lf 7822284261949826400280))) (node (node (node (lf 13221666949) (lf 8412724189696705167388) (lf 13221666949) (lf 13221666949)) (node (lf 1450151) (lf 15033172040) (lf 1450151) (lf 1450151)) (node (lf 7449731143) (lf 16443441240) (lf 7449731143) (lf 7449731143)) (node (lf 3195157) (lf 999917870841004094) (lf 3195157) (lf 3195157))) (node (node (lf 2214731789) (lf 1116987273641803820) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 1035944470044786772) (lf 16040452263) (lf 16040452263)) (node (lf 1126021967331868874) (lf 101164465258508) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 1116978478823964700)) (node (node (lf 1253401) (lf 8043645207327418089526) (lf 1253401) (lf 1253401)) (node (lf 12953526455) (lf 1130525561388253192) (lf 12953526455) (lf 12953526455)) (node (lf 1892581) (lf 891813891356016662) (lf 1892581) (lf 1892581)) (lf 7517061131)) (node (node (lf 14966579351) (lf 8486457139288823463994) (lf 14966579351) (lf 14966579351)) (node (lf 55531042054213) (lf 138003608223776) (lf 55531042054213) (lf 55531042054213)) (node (lf 991351) (lf 122056797306916) (lf 991351) (lf 991351)) (lf 8412634115505134338072))) (node (node (node (lf 79791760533807327459983364) (lf 819749697295401004) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831877675) (lf 125351439925320) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698569875) (lf 828744803935240200) (lf 14698569875) (lf 14698569875)) (lf 3227943)) (node (node (lf 5570256915) (lf 9150449850652492824628) (lf 5570256915) (lf 5570256915)) (node (lf 12953460881) (lf 15301689444) (lf 12953460881) (lf 12953460881)) (node (lf 6510329944) (lf 9395748876) (lf 6510329944) (lf 6510329944)) (lf 954862082686615563)) (node (node (lf 119309428007061) (lf 918834387058524214) (lf 119309428007061) (lf 119309428007061)) (node (lf 34638576115755) (lf 1130493676355878932) (lf 34638576115755) (lf 34638576115755)) (node (lf 62129856929895) (lf 84666556350490) (lf 62129856929895) (lf 62129856929895)) (lf 8486204919017992585240)) (node (node (lf 12013838499) (lf 954868679756546112) (lf 12013838499) (lf 12013838499)) (node (lf 56630151028807) (lf 138001058676774) (lf 56630151028807) (lf 56630151028807)) (node (lf 16712130777) (lf 882798990016888874) (lf 16712130777) (lf 16712130777)) (lf 136349643374616)))) (node (node (node (node (lf 1138823) (lf 810733702350274588) (lf 1138823) (lf 1138823)) (node (lf 15369347237) (lf 136352327729216) (lf 15369347237) (lf 15369347237)) (node (lf 99740291233317385788735498) (lf 1130512369932877872) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7919616062) (lf 122058139484222) (lf 7919616062) (lf 7919616062))) (node (node (lf 112710479093893) (lf 7822338316140471222316) (lf 112710479093893) (lf 112710479093893)) (node (lf 26391299260428) (lf 1008918473831350348) (lf 26391299260428) (lf 26391299260428)) (node (lf 66526426865737) (lf 9127313416) (lf 66526426865737) (lf 66526426865737)) (lf 3187075)) (node (node (lf 117110136283283) (lf 12080463924) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557179412) (lf 1035951066711900256) (lf 3557179412) (lf 3557179412)) (node (lf 1876069) (lf 81368021467156) (lf 1876069) (lf 1876069)) (lf 105560230330379)) (node (node (lf 8043618172539877081226) (lf 8412724203990356328502) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356162593) (lf 16442900502) (lf 35738356162593) (lf 35738356162593)) (node (lf 925744) (lf 118759604551712) (lf 925744) (lf 925744)) (lf 7084369463003828371480))) (node (node (node (lf 1409392645) (lf 1116978477548503068) (lf 1409392645) (lf 1409392645)) (node (lf 12282290339) (lf 1035940071326974024) (lf 12282290339) (lf 12282290339)) (node (lf 130305886871693) (lf 138003608223806) (lf 130305886871693) (lf 130305886871693)) (node (lf 3293449) (lf 1071975470918910040) (lf 3293449) (lf 3293449))) (node (node (lf 1302667) (lf 11543642156) (lf 1302667) (lf 1302667)) (node (lf 7449485359) (lf 8486484175180238897236) (lf 7449485359) (lf 7449485359)) (node (lf 1117015867454554264) (lf 5682272791614206427148) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 1035911486239457304)) (node (node (lf 30238247673875) (lf 837769591081353270) (lf 30238247673875) (lf 30238247673875)) (node (lf 100617327796375) (lf 1130488177992351752) (lf 100617327796375) (lf 100617327796375)) (node (lf 531485236082262086) (lf 122055723565076) (lf 531485236082262086) (lf 531485236082262086)) (lf 15301640203)) (node (node (lf 10537304204) (lf 864793390553235514) (lf 10537304204) (lf 10537304204)) (node (lf 14161584323) (lf 1130534358689366042) (lf 14161584323) (lf 14161584323)) (node (lf 2056419) (lf 12349374500) (lf 2056419) (lf 2056419)) (lf 864774698452910104))) (node (node (node (lf 73735) (lf 9150611967044938924060) (lf 73735) (lf 73735)) (node (lf 12416589989) (lf 917576) (lf 12416589989) (lf 12416589989)) (node (lf 16040714443) (lf 5460866824533992112136) (lf 16040714443) (lf 16040714443)) (node (lf 3277079) (lf 118760409858116) (lf 3277079) (lf 3277079))) (node (node (lf 3288604689) (lf 100067638165556) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446959) (lf 123159932829786) (lf 62126769446959) (lf 62126769446959)) (node (lf 1826911) (lf 972854491231813644) (lf 1826911) (lf 1826911)) (lf 11543830572)) (node (node (lf 18143619768329) (lf 9150449851752004452406) (lf 18143619768329) (lf 18143619768329)) (node (lf 136901614297241) (lf 1130493675819008012) (lf 136901614297241) (lf 136901614297241)) (node (lf 61030076801099) (lf 1071957876451164182) (lf 61030076801099) (lf 61030076801099)) (lf 136348770959466)) (node (node (lf 53330676293661) (lf 123157785346106) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182403) (lf 1130500274499485732) (lf 125908377182403) (lf 125908377182403)) (node (lf 974903) (lf 882796790993633318) (lf 974903) (lf 974903)) (lf 8043735262827291246616))) (node (node (node (lf 106507) (lf 8043618180232095678508) (lf 106507) (lf 106507)) (node (lf 90068884532267569981440010) (lf 126451354222664) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48384216547396) (lf 84671522357256) (lf 48384216547396) (lf 48384216547396)) (lf 3244331)) (node (node (lf 14161191059) (lf 981883680853655604) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 15435956326) (lf 3959857203) (lf 3959857203)) (node (lf 141302345490649) (lf 118756651761676) (lf 141302345490649) (lf 141302345490649)) (lf 837769595577647158)) (node (node (lf 972878684850651272) (lf 8265096208204882935862) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 34088820293658) (lf 137998641905684) (lf 34088820293658) (lf 34088820293658)) (node (lf 7584211047) (lf 101165405028378) (lf 7584211047) (lf 7584211047)) (lf 6641602569237720039448)) (node (node (lf 12013887651) (lf 7822338327135587500096) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106338197510) (lf 1130514568285077542) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 17249018041) (lf 122057199960106) (lf 17249018041) (lf 17249018041)) (lf 1008889886529028120))))) (node (node (node (node (node (lf 155659) (lf 1026904285441196056) (lf 155659) (lf 155659)) (node (lf 55528894341157) (lf 8043735284817523802176) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035941177349128326) (lf 1130534359494672422) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056379) (lf 972874282441359408) (lf 2056379) (lf 2056379))) (node (node (lf 1269899) (lf 8412580083304722071596) (lf 1269899) (lf 1269899)) (node (lf 837765199746654346) (lf 116561923440716) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 119311307530389) (lf 91268592222216) (lf 119311307530389) (lf 119311307530389)) (lf 3244351)) (node (node (lf 1220629) (lf 918833287546896436) (lf 1220629) (lf 1220629)) (node (lf 12550840499) (lf 9150593986731289870426) (lf 12550840499) (lf 12550840499)) (node (lf 17181712600) (lf 7969669061156398088212) (lf 17181712600) (lf 17181712600)) (lf 12483387450)) (node (node (lf 85232590831888008332066826) (lf 9150539923744552026166) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 137451504287898) (lf 1130534358286712852) (lf 137451504287898) (lf 137451504287898)) (node (lf 7449960527) (lf 999883785980330010) (lf 7449960527) (lf 7449960527)) (lf 94568200896536))) (node (node (node (lf 1335435) (lf 819740901202378780) (lf 1335435) (lf 1335435)) (node (lf 125905692565637) (lf 1026926275673751616) (lf 125905692565637) (lf 125905692565637)) (node (lf 981897982156300426) (lf 1130534360165761072) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 141303889002688) (lf 1071964475802632260) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 7527046280383705464964) (lf 8043735273822407524396) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 9150611993433217990732) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769369) (lf 111059801817096) (lf 66526963769369) (lf 66526963769369)) (lf 702645106632753163)) (node (node (lf 117110136316053) (lf 9150566944242804670516) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973625493) (lf 1035953266137808996) (lf 101716973625493) (lf 101716973625493)) (node (lf 15369789637) (lf 91269397528596) (lf 15369789637) (lf 15369789637)) (lf 13691314252)) (node (node (lf 18143888187405) (lf 9150611981338590085174) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953518256) (lf 1130493676758532122) (lf 12953518256) (lf 12953518256)) (node (lf 679987) (lf 507936) (lf 679987) (lf 679987)) (lf 8486322012608304431128))) (node (node (node (lf 10000343173) (lf 954848890426392604) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 981901273039798344) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062962225558880396) (lf 16443293766) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3293453) (lf 1071964470836232254) (lf 3293453) (lf 3293453))) (node (node (lf 1695879) (lf 8412724198492798189612) (lf 1695879) (lf 1695879)) (node (lf 7449468967) (lf 1008922871877861460) (lf 7449468967) (lf 7449468967)) (node (lf 51683154083914) (lf 693631312589963276) (lf 51683154083914) (lf 51683154083914)) (lf 837755301926486044)) (node (node (lf 10256632915856606773254) (lf 8486340043499488362550) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076626847213796245654) (lf 1130500272620437512) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16040911015) (lf 90170020102166) (lf 16040911015) (lf 16040911015)) (lf 16643981323)) (node (node (lf 6375612447) (lf 7822338323837052616762) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 16845832224) (lf 14161633475) (lf 14161633475)) (node (lf 1728691) (lf 972867685371592740) (lf 1728691) (lf 1728691)) (lf 10201137176))) (node (node (node (lf 1237127) (lf 8486313016404165951532) (lf 1237127) (lf 1237127)) (node (lf 1351817) (lf 119854284357704) (lf 1351817) (lf 1351817)) (node (lf 1728595) (lf 5682263782215928414216) (lf 1728595) (lf 1728595)) (node (lf 3244321) (lf 122059347443786) (lf 3244321) (lf 3244321))) (node (node (lf 1543675923) (lf 9150404814656219037748) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914795126800) (lf 136354072559706) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1008928926708908190) (lf 7969786150348663422988) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 94565516541963)) (node (node (lf 48929945329673) (lf 100062672257078) (lf 48929945329673) (lf 48929945329673)) (node (lf 16711622837) (lf 1130514566540247052) (lf 16711622837) (lf 16711622837)) (node (lf 60480320782378) (lf 118757322850326) (lf 60480320782378) (lf 60480320782378)) (lf 6715317487938654404632)) (node (node (lf 2617548835) (lf 8412724206189379584058) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276964839618) (lf 1130514568150859812) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 136356019617974) (lf 118758396592166) (lf 136356019617974) (lf 136356019617974)) (lf 9150539907251877609496)))) (node (node (node (node (lf 548899) (lf 6641602571436743295004) (lf 548899) (lf 548899)) (node (lf 11611185315) (lf 9150539929242110165056) (lf 11611185315) (lf 11611185315)) (node (lf 48933166948361) (lf 1130512369530224682) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007277) (lf 118759067680816) (lf 2007277) (lf 2007277))) (node (node (lf 42334217707533) (lf 954857684640268332) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941055131685) (lf 954875278705459276) (lf 26941055131685) (lf 26941055131685)) (node (lf 1098997070630109332) (lf 101164197068808) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3227975)) (node (node (lf 46732801155093) (lf 8412670159695316156468) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388643) (lf 1035947768177016922) (lf 12282388643) (lf 12282388643)) (node (lf 6778806339) (lf 828747003763834900) (lf 6778806339) (lf 6778806339)) (lf 102261695397895)) (node (node (lf 120407194837147) (lf 126456051843126) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362592315) (lf 1130494776001740822) (lf 4362592315) (lf 4362592315)) (node (lf 16040902830) (lf 891809487940616224) (lf 16040902830) (lf 16040902830)) (lf 9150359763266782461976))) (node (node (node (lf 1597603) (lf 9150422815860589019164) (lf 1597603) (lf 1597603)) (node (lf 56628540137507) (lf 9150620994035402981440) (lf 56628540137507) (lf 56628540137507)) (node (lf 42336231399437) (lf 2007224) (lf 42336231399437) (lf 42336231399437)) (node (lf 3227907) (lf 1071965575314260038) (lf 3227907) (lf 3227907))) (node (node (lf 647199) (lf 954857686519414828) (lf 647199) (lf 647199)) (node (lf 1062946280693907620) (lf 123159530176596) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 136903762026649) (lf 5682263784414951669772) (lf 136903762026649) (lf 136903762026649)) (lf 837753102903230488)) (node (node (lf 117110136283269) (lf 8486529193584326639668) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098979476296204436) (lf 1117019159479009382) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9003074083391570215076) (lf 12349243412) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1117004866834595916)) (node (node (lf 15944663597068) (lf 864793387868880954) (lf 15944663597068) (lf 15944663597068)) (node (lf 140750441873584) (lf 138001058578458) (lf 140750441873584) (lf 140750441873584)) (node (lf 2007267) (lf 972886377069330464) (lf 2007267) (lf 2007267)) (lf 7084387477402337886232))) (node (node (node (lf 11074117765) (lf 10469851164) (lf 11074117765) (lf 11074117765)) (node (lf 1368229) (lf 116555749425224) (lf 1368229) (lf 1368229)) (node (lf 6375989323) (lf 16845979722) (lf 6375989323) (lf 6375989323)) (node (lf 3260687) (lf 14496235582) (lf 3260687) (lf 3260687))) (node (node (lf 7600842271574581133446) (lf 1026915280557473836) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040468655) (lf 1026937270387376212) (lf 16040468655) (lf 16040468655)) (node (lf 122610245066907) (lf 8191048000041778364428) (lf 122610245066907) (lf 122610245066907)) (lf 10470121500)) (node (node (lf 819738705199775878) (lf 864791188845625398) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12416639157) (lf 16442785800) (lf 12416639157) (lf 12416639157)) (node (lf 131407143297191) (lf 7969786155846221561878) (lf 131407143297191) (lf 131407143297191)) (lf 1117015861950873696)) (node (node (lf 6375858207) (lf 116560715481146) (lf 6375858207) (lf 6375858207)) (node (lf 55530505150531) (lf 138002265882656) (lf 55530505150531) (lf 55530505150531)) (node (lf 2007253) (lf 108862657576996) (lf 2007253) (lf 2007253)) (lf 83570400493592))) (node (node (node (lf 40133852209157) (lf 100067101294636) (lf 40133852209157) (lf 40133852209157)) (node (lf 828759099600830600) (lf 123152819290184) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14295916739) (lf 7969660047360073564168) (lf 14295916739) (lf 14295916739)) (lf 3309861)) (node (node (lf 3422740499) (lf 8486367063997741006900) (lf 3422740499) (lf 3422740499)) (node (lf 12953460911) (lf 15033303136) (lf 12953460911) (lf 12953460911)) (node (lf 122610177917086) (lf 1071957875780075532) (lf 122610177917086) (lf 122610177917086)) (lf 837768496066019380)) (node (node (lf 119307280507017) (lf 112162400469046) (lf 119307280507017) (lf 119307280507017)) (node (lf 136902151184537) (lf 1130485979774369812) (lf 136902151184537) (lf 136902151184537)) (node (lf 15906480301) (lf 765696601867157530) (lf 15906480301) (lf 15906480301)) (lf 7822122132363240767512)) (node (node (lf 6644129827) (lf 102262098444346) (lf 6644129827) (lf 6644129827)) (node (lf 1026937276964839556) (lf 1130534359360454692) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 8121139288) (lf 972878685991010346) (lf 8121139288) (lf 8121139288)) (lf 126454038577176)))) (node (node (node (node (lf 1204357) (lf 7822230220953321111580) (lf 1204357) (lf 1204357)) (node (lf 125906229436579) (lf 126456722931776) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829979607107) (lf 1130534359763107882) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449862207) (lf 111063023042622) (lf 7449862207) (lf 7449862207))) (node (node (lf 81000834017446539126980612) (lf 1035922479140896812) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26391299309604) (lf 13691076684) (lf 26391299309604) (lf 26391299309604)) (node (lf 53332287332425) (lf 1071957875511640072) (lf 53332287332425) (lf 53332287332425)) (lf 3318163)) (node (node (lf 99516071190675) (lf 119858847760436) (lf 99516071190675) (lf 99516071190675)) (node (lf 6863008549520194945170) (lf 1117012562409291866) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15504007363) (lf 7969687075554907602964) (lf 15504007363) (lf 15504007363)) (lf 12885426187)) (node (node (lf 8043492070650799079562) (lf 8265123229802647207990) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4228341815) (lf 137998776123414) (lf 4228341815) (lf 4228341815)) (node (lf 925806) (lf 107764488110112) (lf 925806) (lf 925806)) (lf 8486313005409049673752))) (node (node (node (lf 1409359877) (lf 8486367050803601473564) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 954875276826345544) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5167939596) (lf 138001997414462) (lf 5167939596) (lf 5167939596)) (node (lf 3178761) (lf 14899675230) (lf 3178761) (lf 3178761))) (node (node (lf 1302673) (lf 125355869110316) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 14227996756) (lf 3288719403) (lf 3288719403)) (node (lf 1117015867454554264) (lf 7305577262904345001996) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 981868287690473483)) (node (node (lf 7822230218758660702340) (lf 1116991671688314932) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65425170161687) (lf 1103463281693196296) (lf 65425170161687) (lf 65425170161687)) (node (lf 65428391780391) (lf 9932619796) (lf 65428391780391) (lf 65428391780391)) (lf 14630469643)) (node (node (lf 10537353364) (lf 8412580091001303466042) (lf 10537353364) (lf 10537353364)) (node (lf 5033746499) (lf 1130514567479771162) (lf 5033746499) (lf 5033746499)) (node (lf 2023651) (lf 828755800930730020) (lf 2023651) (lf 2023651)) (lf 105563317338136))) (node (node (node (lf 13221798021) (lf 8486511165991677591580) (lf 13221798021) (lf 13221798021)) (node (lf 12416508041) (lf 15301640264) (lf 12416508041) (lf 12416508041)) (node (lf 7449862223) (lf 16846143582) (lf 7449862223) (lf 7449862223)) (node (lf 3293461) (lf 1071975465952673854) (lf 3293461) (lf 3293461))) (node (node (lf 3288473613) (lf 1116987273641852972) (lf 3288473613) (lf 3288473613)) (node (lf 1071953480082866342) (lf 116555749605460) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1126021967331868826) (lf 76969974956044) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 810742494416699403)) (node (node (lf 18143619768341) (lf 8412580088802280210486) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115288719513) (lf 1130534357481406472) (lf 106115288719513) (lf 106115288719513)) (node (lf 2040039) (lf 12349259798) (lf 2040039) (lf 2040039)) (lf 136347495776263)) (node (node (lf 122056462254230) (lf 954865383100809274) (lf 122056462254230) (lf 122056462254230)) (node (lf 55531042086981) (lf 138004682096672) (lf 55531042086981) (lf 55531042086981)) (node (lf 8121147495) (lf 12349390886) (lf 8121147495) (lf 8121147495)) (lf 918817893981454360))) (node (node (node (lf 9740205138888510980100) (lf 819749697698054188) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90067113590792198824411146) (lf 125351842578504) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 981901281160872082) (lf 82472499068936) (lf 981901281160872082) (lf 981901281160872082)) (lf 3260711)) (node (node (lf 10134659219) (lf 918833285130944564) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544912) (lf 15301738596) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332622901280) (lf 972854491232059404) (lf 53332622901280) (lf 53332622901280)) (lf 1026919677798285323)) (node (node (lf 828746454143238280) (lf 9150503894947532996662) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 34638576115739) (lf 1130494775867523092) (lf 34638576115739) (lf 34638576115739)) (node (lf 7584211051) (lf 891797393312579610) (lf 7584211051) (lf 7584211051)) (lf 702645111867277336)) (node (node (lf 15235063971) (lf 12885491776) (lf 15235063971) (lf 15235063971)) (node (lf 12027628456416746422278) (lf 137999849865254) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16712130745) (lf 11409014826) (lf 16712130745) (lf 16712130745)) (lf 8412697165899917639704)))) (node (node (node (node (lf 1204359) (lf 6863008536317934354460) (lf 1204359) (lf 1204359)) (node (lf 12148056197) (lf 981890279399964736) (lf 12148056197) (lf 12148056197)) (node (lf 120410416455883) (lf 1130514568956166192) (lf 120410416455883) (lf 120410416455883)) (node (lf 7382745150) (lf 130854232637502) (lf 7382745150) (lf 7382745150))) (node (node (lf 112711552835717) (lf 112161729380396) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292645) (lf 9150593979034708475980) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972287513) (lf 972852292208803848) (lf 48933972287513) (lf 48933972287513)) (lf 3219847)) (node (node (lf 86321931657349) (lf 12080513076) (lf 86321931657349) (lf 86321931657349)) (node (lf 29140413874196) (lf 1035951067114553440) (lf 29140413874196) (lf 29140413874196)) (node (lf 6778798148) (lf 891794094777696276) (lf 6778798148) (lf 6778798148)) (lf 105560632983563)) (node (node (lf 1286173) (lf 1008906379606097974) (lf 1286173) (lf 1286173)) (node (lf 4362584112) (lf 16845553686) (lf 4362584112) (lf 4362584112)) (node (lf 974947) (lf 122058139484192) (lf 974947) (lf 974947)) (lf 819738699897421848))) (node (node (node (lf 2483134469) (lf 918820093004709916) (lf 2483134469) (lf 2483134469)) (node (lf 15503515811) (lf 112157300195400) (lf 15503515811) (lf 15503515811)) (node (lf 130305886822541) (lf 138004682096702) (lf 130305886822541) (lf 130305886822541)) (node (lf 3178765) (lf 1071978769453793374) (lf 3178765) (lf 3178765))) (node (node (lf 1433739) (lf 136350985551916) (lf 1433739) (lf 1433739)) (node (lf 3154468903) (lf 981901274113589332) (lf 3154468903) (lf 3154468903)) (node (lf 1794139) (lf 82472767504396) (lf 1794139) (lf 1794139)) (lf 83572212711448)) (node (node (lf 30238650343447) (lf 7822257256844736544822) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968320663) (lf 137997836353544) (lf 135801968320663) (lf 135801968320663)) (node (lf 16040911075) (lf 101165136347158) (lf 16040911075) (lf 16040911075)) (lf 15435874315)) (node (node (lf 1302559) (lf 9150449853951027707962) (lf 1302559) (lf 1302559)) (node (lf 15235326147) (lf 137999715434528) (lf 15235326147) (lf 15235326147)) (node (lf 2056403) (lf 972878685588357156) (lf 2056403) (lf 2056403)) (lf 864774698855563288))) (node (node (node (lf 188423) (lf 1035913683316555804) (lf 188423) (lf 188423)) (node (lf 11879620745) (lf 16643981384) (lf 11879620745) (lf 11879620745)) (node (lf 14966972615) (lf 5682227753418909384712) (lf 14966972615) (lf 14966972615)) (node (lf 3293463) (lf 122058944790596) (lf 3293463) (lf 3293463))) (node (node (lf 9731940489) (lf 8264961099116549947444) (lf 9731940489) (lf 9731940489)) (node (lf 35737416605713) (lf 125358956118106) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510338139) (lf 7969732107153134878732) (lf 6510338139) (lf 6510338139)) (lf 11543863340)) (node (node (lf 48930482233367) (lf 954863182198407222) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953526453) (lf 1130494775330652172) (lf 12953526453) (lf 12953526453)) (node (lf 61030076604459) (lf 972859988790198294) (lf 61030076604459) (lf 61030076604459)) (lf 136348502524016)) (node (node (lf 53330676293657) (lf 125356808634426) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377247941) (lf 138001058660388) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798647) (lf 972868784883220518) (lf 7986798647) (lf 7986798647)) (lf 8412670144302153367576))) (node (node (node (lf 221195) (lf 837764095804915756) (lf 221195) (lf 221195)) (node (lf 102815948431523) (lf 1117019159478976584) (lf 102815948431523) (lf 102815948431523)) (node (lf 48384216547348) (lf 101164196823048) (lf 48384216547348) (lf 48384216547348)) (lf 3178801)) (node (node (lf 10403111059) (lf 98963160629300) (lf 10403111059) (lf 10403111059)) (node (lf 3557187603) (lf 136354877866086) (lf 3557187603) (lf 3557187603)) (node (lf 140752589668568) (lf 675621310113693716) (lf 140752589668568) (lf 140752589668568)) (lf 864791193341919286)) (node (node (lf 1269787) (lf 8412670160794827784246) (lf 1269787) (lf 1269787)) (node (lf 34088820228122) (lf 1130512368053829652) (lf 34088820228122) (lf 34088820228122)) (node (lf 62129856897071) (lf 12349292570) (lf 62129856897071) (lf 62129856897071)) (lf 6715389545532692463640)) (node (node (lf 15235113123) (lf 918839884214009920) (lf 15235113123) (lf 15235113123)) (node (lf 113263053914246) (lf 16443031590) (lf 113263053914246) (lf 113263053914246)) (node (lf 141303956054201) (lf 12349472816) (lf 141303956054201) (lf 141303956054201)) (lf 1008889886931681304))))))
set_option maxRecDepth 524288 in
private def p24454 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b541cb868108961a6c33a82390b2216245de42db84960aba0ccc113033217042da82db1762194c17885ad04d21952329c2db176206642e085b5071e0e5c444887506aa195231dc39710e916b61cb838f12b50b6e1348249033217042da834505b60bc42d6887485b717042da834503320b6c4ad85ad872e30a216dc199071e30a20ccc5c10b6a181c43f82f11376194c1248269068a3e02089c19902260b6c32942df8726252216dc5c10b6a181c1248269068a252416d8f7f13750b6e30483aa8333044c2e085b50c0e3df41248f8305b6306c16f819913750b7e30483ac85b7181c3048f7b1f0609242e085b50c0e0b6c0ccc3930332252216dc2df05b60a3413982490c0e1c443878b97181a16b4147829117ee2f845b281eb04c63dcc13e8b4b16fa19f47ba81590d3618ec0394f83849217042da86090c0e0ea41a289bb1f0325247bfc39318513df65d681130c0e18244f782e11ef70eb44dd4f799e5e3dde298858c9edf30a42d6c24b04a22f841478c1a860728b461c4273810e181c14482870056032476041138b8216d4089827307020c0417e8bb904920e3c2d6830304963dbc1a5895a860709242e085b50c120c0a2d6c5c10b6a16b47b78e97068a238a2d6c5ad0b8223c44ad834f0651195612a834284e709cc32a8ed784ca2eba32acba7051e2eb4329c269175d09ce1cb838f049217042da860904e60c0e1a283ab12b509ce124860904e6256c13483ac84e717042da819984b20d2a089c37d06fe0c0c18082fd04e606641468bb1169609245cb865516ca3dcc5be8bc902ae09245cb8bc903863dcc5be805f0282196432e869d0d32194c33b81131db6010c5fb824d17c11956149829117c2097c60d419997622f241248b9701b205740cc424983a23b5a0cccf7500ba0a3403986370c721a7434f86710caa3b6c5fb811316ca0a4c1488be10492306a089c0870c0a181c7b98b7d0226067c0cc819b016e005c0514f73810e18143038f729eeb021c3028607006a00dc5b28b7d1ee703e40d9819a9ee3114c2278a2d176d3dbe1aa835f11c53db6180839706f93dae32a869f0c713da65d5855f176d3d9e23485a89d0f3a1c59e4f658a8a16527b1c2b705722fc27a6c453089e3d32767c0b7017a3b3a5bacb7502ae2e327b0c0cb0b213d5e17e831a96bb3d5c5ae8b609ebf0574039423b83d614e411d4f5d8d3619d27adcb9116f22d147acc15902813d5e14a829117b53d563338f538d3618ea7a5c0611e953d462af8bfc9e9f181422884551e9b2ff474c8bfa828f017c0588f19028d28b63028e99189128ae515857d14592d761478b5c9e9700dc0394f4997fa14e46224f478d3e1902769ced305cd3d163028ba9176e14e474c8bb49e8715f45804f41809e028a79fc08100c207ac797827984f219cc34f867a9e2f3c5c33a4f3d88be3c9279dc6490d3a18fa78ac085008a028a348c6070aee27b231ac45108aa3112315c6710cf218ac31a86370d223c5279cc64d01613c5678a80769e6f1a6c3474f358cf21a5c3484f3380c2018c5fd4f3183ca0a2a797c1eb04693cb606c8bc49e570edc1fe4f2980560a2a793cc1f1d32307276bc0871dad3c9630284ee9e473a646254f218cb6050278fc07300020502174c2e901613c7678c80b09e371a6c32d4a2d9462160c5164f198cb63c5e34d864c85d3194417486858c6a1a1278ac00507f13c4e03f808117553c4606d8b5097bf2f7c1478c0a9e1f1a7432c4f0d80be00e406c815d1da301cc0588ed10c6d2f8e12c8c0a96832f8c5a0840b17c93c2e30381f905153c2629883fc9dd33ba43384f078d3a19c2782c69f0cc13c0e15a8f0183e60a2a77fc45b09dd3bf634e868c9df7198477cc69f0c953bde30386051deb021c0cc4ef38c5618dc039463181621934318865b02853bc61198eef8cba1a6433b4eed828201cc775c6591dd31a7431b4ee78cca1a7c32a4ee584aa0eba771c0cd09dd3b8632f81eb046618d433c4edf8a1a158a76ec679016218d43284ed78c0e181476b4edb83d608ca76cc4ef18b53b5e07f819c9dab0b94769c0b10cfe3b4634e86489d9f01340514ecd8c0a114c2278ecb989a3a646294ec9891604da763c4950bd5234e4698ec58bb6186a761c2211d2d3b0630386051d7f021c0ce4ebd88be13ba2ebc5d70bd93aee25185ea9d730bd41d74eb78ba20c141954eb5819a13b2759c5e30b96188c1ac86029d6307dc01843698242172c183836906553abe09181b69d5b07741d04eab8bba1872754c5cf060e049c1954ea78c0e0e1c1c4831305093a962e48ea3805600b428d4ea185a20a1274fc56b07be110219cc5dd07260ce274ec017005a0fa20fac1f503e60e2a74dc32501f604c274cc08b08b20f042154e978ba20d7c1944e9581ee04c21c5c60707150ffe03583fe9d2710042a085490b913a4618383289d1f0304063803083ef07d40fb85c89d1b01ac22c83fe9d1703f423b4e89859e164a743cb4d09862d52274c6250c21139627480cb09c93a161148217006117be2ec84a70bdd3a0e20984c69d0307e414145bf8826159a2d8c5bf0b6239fe2b786109cfb01540de4e7b88261332082c0fd020a06da73cc5d50bd939de08281969ceb17642f7457b88de11c401845798af215ec0584e7385c21672738c301071a0dea737c1f905a2091a14bc2e1052d) (q (ReplayFast.packedGroup 6 0x3d040ae8bc717920fec5b982c1006a03e4058819b0c92067c34e863f01260a445f0464184a207c413c81bf00ba19040008f7502820b0478e468d80ba3b4215bc2c1056e306a320c1bf0196032402e82510a9e02c416082c310fd153e02e8b6487f72d6c7b98b7284a303645e9424b9f1207c413c81d3037e017461e8bd5182a036404082c1049602c4324864d0d3a1a6c331865b1f460e7461982511849092e0e980cb019218142a78c511d32312c22a859118b507c613c80ab03a606fc06580c9018602f402e8605066207c46028c3d17aa3e2406c815d182a30cc04082c104962fb401c8f0d00e618dc34e868d0a9e314474c842b189600bc1d883bb048e310c298840b07f5153e06580c9089a11446258c5b0723153c2ca41f184f202ac0df80cb019202f402e86050c0e07c47c78bf7178205745f18c2b1d9a2fc4139828b051a00ac017819b0856067c5fe808307221a7c320809316be3e5c5f9839d05763b521c8c64b0cca02c41c881e09d9b02ac6158be304f22f040ae8bf71f1e06fc02e808105823b42615c035006e2d7c7b98b7697c718147a641f183e22f6e22b8f311d9907c613c805d03e21a3434e863717b600e45f18c2b17912f8e5ed803903e21a3434e86371f1209e402e8be3178630ae06c8f5e98170b2460b4be383e21a3c34d864d037e01740368081058230ac05880d91e222f861288bc497b707c4347869b0c9a06fc02e8c0b04962f6c5f08bbf01020b045f14c0b83e21a3c34d864d1f1206fc605824f01022f84615c05d05822f1c5f1c0d901612d061ce82ea83e307c45f1824f019602f402e806d0c0a2f9c74c842b17ca0ec41dd8b4107ed2f6e7c48c0b04962f6a5f1c05d066207c47848f8918562f8a784c0cb0192030c05e860518723a642158c37005e0ec478482469857020413c81bf05823c3412c8bc683e33e2413c817f022606fc04181f10abe30345e182c91816092c7868bda83e30cc402e8fad03e214c47958c350a9e2f941258c2a986b2fbc1258c3483e3032c06480c3048e16540f88bee9f5b020c7c48279037e032c0648fb30b2a020c7c4805d0a623cac2a78c37179a3eb46074fb3987e2f5c60b8fad85823c327bec40b07f109e612481d317422e5c0558b8f04f23cc606580c91ddf151c2ca42db819202f43038edb04663cc45c840ab85b601b477780ab01b23c445e240ab8156074c12481bf00ba3eb41628eed1e8205745b98bd51ee62d6c03e8faf0cf21a5c7be4faf819202f43038edb04663cc45e14eed80ba3c7c34b86790466002c0018eec9ddf02ac0e981bf019202f402e86071f5a0b147778faf17aa057478f86970cf23b6c1198f3118293c7e02e863d0cbe3c7a777cfad058a02ac0df80c900ba03640698b5b1ee63e5c5b98bc302b2039c76d8eef02813ebe7d682c5015606fc06580c900ba3ebc34c864f0cee08cc11c80090a6202c42ca8fb188ae3b327d7cfad01563ea47d74f179e2e08e27d7c0cb0192185c2c88bd69f5b02ac0df805d1eea2f2406c815d00e618dc34e86590289250e3028607071e250a7d5cbcf1d322f327d4c65d037e01740ae81449f4f1a643444fa3837e02f402e86050c0e05740a081e101ca3e9a055c0ab05b709245cb80c905b53bce2c88ba296cb3bcc32440ab819202f402e86050c0e0cd47ba8bc901b2057403986370c721a7434f86490cb219047d180ab05720afc60d8c0d04e63e5c145828d16ca00ac0498fa7833e066a7d1cbc902ba06fc02e8fa316fa039c0a14fa5889e02c27d1cbc901b2074c61e81bf00ba3dcc5b2807d01623e86227845306053e7e60d833517253e7616f89ba9df300440588ef90c593c063038bdd181202247804f999f322ef214fc1f3053d3e6e03381d502993e661bc8c169f2f021430382a1050d3e562258f4f180e3e4e16785909e773cec0584f918c9602c277dc37901623bec0c24f8f81b22f027c6c0e901ce2ea41248b8e9f1730241bc8c1a9f130224785429f8c0e022414f82889e8305647a04f879eaa07827c2cf530c853e0e07681409f032c242098aa09eff020413b4f0b8c0e3c2a7bec6510162113c2298a2d179d3dee02e80d9038607840a08f1b0ccd3d060b18b8a9d77175475d42a7810a03841538f409e1707e4168828a92b71a5c31942db8492032c0e98591174209e630b8ba283332ec41248b968227044c0cc82db04f121fe2c88c3e85b70b6c61d46e584b230a231dcc2904da2d2a2d6cbe1049630a216dc2490c120b6c31d86e50b8216d4305834b068a0904785824b06aa0abc32942db8dca17042da860b0736194c16f834b068a090478582da85bf0e6c30382de84f3181c5d8827910fe0e6c16fc5ad05bd21fe3048199176209e431dc3ad0703181c4ad42798c7603240cc8bad17620aec08985c10b6a0cc41208ba9068601841aa827905a62ef45d281c5073a037438e8ed50c2e11545dd8f3d17690bf617e83808ca7181c43f838f111109e60308bab1e2607ac13c8eda8c770664089863b0ca62ea231dcbb10dca18243038f0b0c763dec43f838f11120d541d44f7b8c163dea31dcbb10c1618ec7bdc2af04962eba4adc5ad137518ee303863b10fd194e0cc8609045a0eb432946e58c16022404282b10dc919565de86171775194e5d28ba900c206645d68bb10576044c30381c5073a03744dd871d05ca) (ReplayFast.packedGroup 6 0x2f0c1d6869b06f226ec347855f066507be0c18bd700ba02ac09d81831f1215e45e48f13037e07bc5e1855f0c8a02c4326869b0d1e0cce32280cb017a01743028583179e3a642158bcd07620eec1fc840b17950c0e19b83330b5107be7898113178606fc1bc81ef0cf61a7c3258645016109ee74c8c5083df181c13d82e113dd07b60f781ed0b51060e09d8183073a1b920c1c13b019603242c88609075a060c1818f890af23164055813b1f123c4c0df805d0b023b52181c13b1f120c0c606828f0b590c0e17080cb0192164409d8f890156181c18189bb07023e641218a2a8607032c064859102763e242bb8c17051e30d20c1c6090276032c0648591075a3e2405586050c0e0c0c4a08a1f137a28c413a8c171756303430b818303020e5c60a81d5172205747bd49419f120e747b78c0c860704ec7c480cb019216442bc8609075a02ac0df805d06063c4c30382e9137a28c42c38f99187d0c0e1ce8c3f1282114422a8302928302ac09d8f891e2606fc02e8ed28c6b18d4626844d18a51a0e32480b08c8f0e741bc887a8af30adc15d8c0c8277032c0648591027510060f58278853f032405e860703ca07ac14f413b82760e561ca82c705922fda1cacc07058a30fa09dcc5904a204ec0558605072a301461e8bbb080230541bc857908a211542c2cf2318a115e62008c1503d602ac5dd807f037e032c05e805d0c0a02c4325864d0d3e1a6c33d868f04fa157c6288e990856312c1d883bb0a723df4621440181562eec03f81bf0196032406180bd00ba1814303828b005e07942158c5108a209e429885390802312a1cac61718750b6e2af89e284f33b7411a413b827607545cb8b8b04f22e541ce8269172509e609d81d5171e15e40558b8900fe2e5c1628b8b01b217042da834b037e032c064805d0c0a0b6c11a8531072a16545c98ba30a722e6474c8b9b08a202c4324864b0d3a1a7c31f867b04f22e441bc855f04f90e562bc80ab171201fc5cb81bf0c120b641d68381054e2e8c2c283948af3032405e860703ca07ac1458b9085b7017409d81d5172e02ac5c48b8f1716036416d807f058a17042da834b037e032c06486090cf219c434b869d0ca219fc3238f9f075a0bac1c085791de5191e0ea813b171603640558b8900fe2e3c5cb82c5037e017433c86970ca202c433a869b0cfa191c06580c904f22e440f5837904fa161c7794279815607545c4807f1716036406480bd0c0e0a1c7cb828d04f22d6216dc07f058a06fc06580c9017a181430382db0cf219d434b869b0ca21a1c058839906f22e44145802f08562e6c2288ef2827704ec5e946598c2e305a322c60508a211547d54641851a0a1a1cac2c700ba036c05886490c9a1a7434d867f0cea0bac11a85750a6228aa153c0cb0192164214fc28b1785092e1c9894083e30e4c4a141e98c0a181c4aa83971369075e02e8640827730ec0df81e90276057406c82c51dd904ee0f4813b0156075c0f8815d01b206fc064805d17522fdc0768f8304963dec32d8b5f033e068434d8b770d0e3b3c1538bf1058208de1bc839883d304ec05581d703e2057406c80c900ba0a7c5d48bf70666092c5af8237033e06845bb8ecf054e07a40558ba917ee2fc41bc8b7717ea18243058607075a0abc193831d11d10a9e146805d1f2e0a8c5f98bd9057600e417280731ea61a0211bc24b16be02ac5d481f102ba03640df80c9017a181c0f082370cd20e541bc869917e21a0c1438f97051a0b945f9424b81562ea403f81f102ba03640df80c9017a181c0d181e1046e19a41bc869917e21914143828d006a024a0f4c07f037e032c0648f97054e2fc45ec82c106f207a411b81a116ee3b3c14682770b2219ec603869f1e9e3e4211bc0ed00fe092c0c241f183e208dc14fc3351875092e30286610d3e19940f184f109c908de0f8839317ed07c60ae80d9015606fc02e824b03e22ea403f8f830cb2197434e86990c6e193c11b80b1053e2f64320c03900e50a7e06c80b7017a01740398033006a2d7c15380a317e60a8c7b14279806a2f6a11bcbf7073a3e545f941f182ba036405581bf16ca07c45d68237174e0a7c13c8baa846f057406c80ab037e032c064805d03ce3bb478f82c70d2e2ef433c823683e306fc5b281f102ba036402e8f830cb21a7431b864116c600d40394b6582ba036415c8eec8c8301740ae81bf1f06197434c86770cb21a7431b80d9019603243208eed00e60b1c001803916ca08de11b85310b292f6e0d1809296cb305c14f8bee8c8305740df80d904f30afc776424b980202ac0dc81f180ba05740df81f11f06196434e86370cba1a6433b815d01b206fc06580c900ba3bb403982b9057e0b1c00180391e0208dc7cb85310b2a305a0f8c15d01b202ac0df80c91dda0ae415f8bad1f2e2eaa055c1bf0196032405e86050c0e074c055827903e2092c7c78bf7180a2f046158ecd17e209cc145828d005600bc0cd842b033e2ff40418641073a2fcc7d48f970d322d7c32280928c8305746158f8f03c23dec3348f8d0d322ddc3228f7301262d7a125cf89049621fc5ed864090ff020460946419f1207c413c81bf00ba19046068bc301b205745b280b10c9a21fc34d80011e412d967c480cb01920b242c88c1690ff09e47c48bc302ba03642a7464184f209240df80bd00ba181430382510c82))) (q (ReplayFast.packedGroup 6 0x2eea164c0d301b227b2079c25101e509ee1ce89b481e703cc22580ab0c0a09ec7d0827d89de30f213dc27b06f2181c164860513b507a60f881e884f709ec13e42eb873a07a216dc6050b0909f6079860518b211542288c491d32313a13dc0f31826062e2258659181630d2079cc3b031603cc16483790c0e18144f1827b18b1062e5ed827c81e73b3403f805d13ca03cc13e8f890af202c4325869f0cf619845ed8c3b059201fc302860706f21c2c0c58189001603a40cf8277051a0a441478b8316d62fac5fc80530176028a13ececd13ca01fc02e82db072a02c4324864b0c9a1a7434f869b0c6e19fc3308675161e0e4461d82c9072a1814303837913c628b413e8f51180d09f6766807f05920de40c5800101ca181c30287090156017476d8f2f00e60cc41758155029609f21c8cc3b161e0b6c5af8c070a660e425afcb0f1d9a01fc02e82db072a02c4324869d0cfe27941648c1316be2f6406280cd0a62312c175c6050c0e160c2be82eb13c5312e2028c4c97b3022405886490d3a19fc3038b1104f20cc40f281f105120a341724b5f811227943038b5e961f0b6c1648b0e972f0a241468ed296bf0a2c5af8286961f16d42de83f10aa218146008b0f18b10b6e5cb80f3056e279416486050b8216d43048607180230ec0f581c906f20b6c1478beb04ca0d0c1d481f113692e5e4f286071802304c61d82c501120b4c145828703922d7e0f2828d05b527960798c228d2b181479342eb871e0baa1c8c61718090b6e03f805d0162193434d867505923b54119833103e10b366138617184909ee2bb89e4837f14442b240f3815609ec7c482cd01e6112c1c8859105b630fc22881be85b73ec416480ab05b63cf46244391889611340dfc391189d03ce76680f304f60b347c482c9037e164461d8b5f189506fe5cb81bf0d2a30ec30b82da8d2b31640dfc461189103ce0798c3b17b209ec16680f30b222d7a079c27b1f1201fc02e80f31dba0b0c058864b0d3e1a5413d82c900fe2f6c62b845b17ca06fc6274edd88c6315a079c27b1f120b2402e80f316be30ea079c07f0c0a181c22e8c4f187603cc6094ecd83923b32625cf89059202ac30284ef05b718143038c4b182a316c74c837905b631425ecc0ab0c0a13bc62b41bf876e06fa079c3790582278c05885610c2a192c34f866101e6062a588cf17016109ee61d80ab0c0a2c4422584ef0c0a2f647d88c5b08aa114413d8edc97b3112c7c94b1196222f6416486050b7a16d422f846317ca2e5c6008551161d2c467848f9301e92c3e29c8b0f0aee2c42784cf0901eb2d7c62b40f381ea03cc2d44f09819a072403f805d08ba11846278c0118920b14780c0b10c9a1a6c34789551e553bce04482cb019d109e04584269ddf017405886490d3a18dc03b800304f13b8e6028617180d3b76625861718993b360e08bc89d9718145e6c08b08550b261648c3a9293157c4a44b9788be3122164c251059116b66278c590abe16b24f6cbc3179a2d6a0f6c67b03d916b61f885bd0b6a181c4f68c00859318142d680ab1dfe0b221c8c08b0c0a10ac1dd8023084e182c1668b97019d0b262d680ab0c0a0b2422584ee85ab0b541c84ec9873a26ea322c05d0c892f860e4807f17c10b2616482c100fe072402e80b10c961a7c33d8ecd189e07b61bc82c100fe07b2622c6130b5110067a484009807118c5fcc2d51ddd2fd630284ef17cb118c62c42c98b5a0b2430280ab1dfd0b262d680ab17ea3b2c1648bdb9f12304a5ecc0ab1e490b2676685ad015618146098bd905923af462242c98b5a072403f8533098a0b22299c0ab0c0a3af45fd42c98592017405880ab0c0a3b8c04480ab0c0a181c143828b051a07940f98ebd0c9a1a6c33a86490d3a19ac164805d17ca00e4105823504660bec2994bd981120b2403f81c900ba02c4326869b0cea192434e86370156181c1f88bd917fa3d2411a823903ca000c1988335051601cc5cd80c517b52f6603f805d016202ac30283b71dba3b8c044864b0d3e18b4324869d0cd618dc03f805d0c0e0a1c145828d003200ac0f281f317b200e40088073041601dc0748155063210342058b7718063b245fc4edd8112017405586050c0e14e427780cd0516079413c4ecd8b5a2fd462c4ecb9e7a18d2621c3351dd930d6624844d189d30ce15d82c517e5302e1698f6497eb18140558bed88c613ba5f0c0ed066a051a5edc15502a127b62a8853913d92f361658f968b5b16b462b4bcb8aba16a22d6c5ad18752e5e0708448972b036c79645ad8b5a2d7e30b8c588a6f00d404b45338a6e14cc2d44a2b8c2e314a4f7c05d13bb3ddc13c45ad8b5a315a4aac5310b1d16b62d686090c0e137c28289dc8c8f0a44323407580ea250e0aa814c8b5b315c2d68c3a928311742c846598c0e0224169828b005e181422e842a8c8b14c413c45ad86f2130c3028607189e022c22e842b005e304c169828a8b03196460a40ab84a202aa13ecba3187e03b41bc818a83db157c26281ed04f910765d084c317350b0e0c182c2866f181476542c3981a0b0c61f433382b2050a09dc05d02ba050a055c13b04aa02aa0f6c61303d907be0898f69177906fe2af841c83070b0460540ab815604ec12c8c18815704ec7988183179207bc09d8f890af2060c0558f13037e0174304860717ae1914058864d174a) (q (ReplayFast.packedGroup 6 0x2434a8bb517f6036c124819d01f22dba004c2c9000630cc0198605011602ac3038009033a00b4215845b01e900266198033082203cc02e8bbd175a2ea47a2845501b601b476583bb1766102c777862b001208d2036c45b0ca900ce3028e9901e602ac02e845d0cb23b2c01683bb1d822ecc5d68bb517522eac01d840b01b601dc31b869d0ce23de2001c0f3022601b40018f8903de0924516806d00063e240f786050c0e021c055819d01f20b245ca8249030601740198b9b1702304401b81590102153c058844b1f6213bc628403380da000c7c481ef0c0a181c04380ab033a03e41648b950492060c02e8083006602c4225844f08a23b62019c0f302263e242bc805d0c921a7431b80330abe1c245bc40338c921a7431b805d0e122e1a001c25100da0b2407980ab0c0a0e5401982490006072c0e78ebd1731000e164806d04a20e5401986050c0e021c055819d01f22e541248bb900da0e541648251006609242e085b506960ccc001845118b1000e13980830c0a181c04380ab033a03e40728b950492017405886490c9a1a7434d86370cb614cc2a3800318562e3c2c28b768007020c02e80b10c9a1a6c33a86490d3a19fc31f828d01e6044c1738ed50aea07c413c82390826000c0f38335012e2e341518b588a8f01745c98b7b13ca2fca199c6050c0e021c055819d01f20394124865d16d500ce07980ab177a07bc5d68bb7176a2ea4041845100663cf40e7403381b60224079811300ba181c05886490c9a1a7434d86370cea00cc5c48335162208cc2ba81e5172d00ce06d80f3006603dc5b88f4b02c62e92019c06b011203cc02e833303ae01cc5d38033007607cc01883b917650cce055806b1285094603682c901e6044c1288f8903de09245ca8a2d030607bc3028607010e02ac0ce80f901ca09241f8863501e6044c02e8547010602c4326869b0cb615e42c0855f06662e1a2c0c05d06662de22bcc9ed1745151e02e8c1117362e0404081590c61100660f8c090abe309a128c0f304a2073c5af857884a30b24036839504a2181430380870156067407c80e5005609245ca864509de01b41ca82c904a2021c1248b950c0a181c055819d01ca03e41f8863500ba1a44058864d0d36196c4ee806d05920e5412882490d2218143038087015606740728b9507e218d4200854704e60a342c046918b6a0fc42de85510106314c7a4873e8b030fc42da85bd0aa2017462c8ed51da614e4348838d1621151e60f8f9f1726020c0a3440184a22e541f8863500ba151c2c08c5901021002322c607019a0a2c587425187e218d40798bbd176e2ea412881c51749094629c808301e62eb406d805d04f2079c76b8ba680db01b45fc806d0af201b4055860509de0b24036825113de021c12480ab172a1814303819d01f22dfc1698c3300ba19145f88c2b171e2ddc602808102b22f8c7684645859201b412889ef010e09240558b950c0a181c0ce801f01f22dfc169802d18662eec5b78407170607ac040805d0a621914797844f0cf22e845c28697066a056478f4b7f986616542a28bfb0af22dbe5cc8b6f16fd2eee5bc8b6f172127be61980f3015618145db8ba909de03cc5da8c0b175607ac0418bad01b6073c5dd8f7113dd2f6626085a884a301b45fc806d04a209242bc82c9172a181430380870156067407c8c330b220b4c2a38bb997fa2e0e5cd8b8116df0cd40ac8eec8af303cc055860509de073a2a3c3b7089a020c61986050c0e021c055819d01f20394124805d01621924325864d0d3a1a7c34d86370c5a196c33a85470af227765c7833316ed15e63028607010e02ac0ce80f901ca092402e81eb002200dc5b783351db5151e3028607010e02ac0ce80f904922de45c88bd917e1094603680f3176e2fe416480f3175a02ac30284ef01e62ea42c882d3175607ac22680830576036c02e81cf13b901b630380cd018218140558bb9033a00ac12480c700da151c12842b7856e15e460442518b8216d41238259068901b630380cd0182181405582c917720674015828b01f2039412480f308c6073c128844b00ba30cc03680810162192434e863704a230045cf8b8317b305647a54bb981e62ee2164c2c918752dae02e8ba3182e301c0e583351dc214ca16dc61705b519763028607010e02ac0ce80f901ca0924079811300ba020c228855f17e22de45c88159066a050432e86990c9e02c406c8bc285932dac055860509de0b220f7c0f303dd2dae1648b5f819a03040798113015618143038be508b62ee4627819d0abe00ac1458c1285930b2407a4b0f889603cc089805d00da0204058864d0d36196c299855f17fa2e6c4f28b808a6701745d18b8713ca301a036c44b019a030402e806d0a662fc45c88083066a02c478c8f5a945b072c5d18b9b13db157c5c849e5866a3d6232ac0f30ca90b2661d82511f2603cc23181cf0896030416482c1010202ac02e86050c0e02c4326869b0cb62ee4124819d173e039407c89db86662e0a384c0370b0b056403942c997b60b221c8c0f3015618143038bb1181a021c1c842c99f260b2416780f30182117423184610b0a1c2429981cf058a020c22582cf00ba3c02384c0f3015618143038bb50722303a2c2c0f3015618143038ba907222fc2299c0f3015618143038bb718220e46794819c839f072c0e78ba10492) (ReplayFast.packedGroup 6 0x2f747cf81e71de207920f5c24917162e4c5c681c501ba0e7476a828d051e09cc5c84009810605fc0898249010e000c2e085b50c122d2c5a38b3b0576017c0e583ad1e222cfc004839d04e63c2c146834b1daa105417540ab9f12018c38d8b99015615e2004c0830492000c5a38f1116762cfc02f81cb073a002459c80e702ae07ac0e98b55089e18c20f5c00304922cec02f80830c0a3bdc0cf81e10cd21a6432780b10896113c2778b548013000c5a28b470c0a182c3038f7301f22cd41588ec10522194c44281d310f615840048b5483cb039c0ab8140839f010c0084199805a005c1f6418580062d220c1c05f00c22e3a019c0030066060c59e8257175d060e0c186e50065060e3048183075a00cc7c48185183e2f3c608839d06f207c20c4c0dd01aa2d8a0c2c033030618241d6825b1f12000c5a381cf180607920c1c03304a601da055c46105a900ce0198baf000609b459e4033806602aa079c5dd0b5102ae001863a8067061407a8c33039201fc2e085b50c12181c1d68033017a03240558bfd183e314c5e78061073a03745158c5103aa0d2c5cd8381066a24ec1bc85870aee304432082e8815700cc06480bd0c1203d41d681850006181c05581d503060a1c0798b3f04da2f1a079c28d0b8216d41a581e9098a30cc0e4807f03120e7406e8381082a07ac2ae8199171e0c0c07941eb980e06660308ed4831317042da834b0c0e2fcc6138f9f01e60b7c1c78577129503ce0f484c50c0e03cc1c041838b8216d41a58609075a30cc303818903322f045e18bd717160cd40c1419983d2072403f839d01ba0e0420a857900be02c432786990d1206642af8be117e106660e48c07182e0cd411b41898c0e10047c58f9c815703d40c280ab059900ce07a81851866072403f860500662ff460f8bcf073a03740cc8a2b18a213bc22581888333307c5e7839d18a618241d6860718220de44dd8577137900ce07a8033184602ac0cc8bd281e71574079893a833330cc60080dd073a072403f860517ea1144277818980c2022430380cd050e0a3476a40ab81ea0614055819903123b8a0ccc19917a9062630483ad0312185c62b418981ba018461981c900fe316c7d884c301620624175864d06621a6c33a82630466079c5f7418b80c208d2076c0890c16181c78182868067182407a83ad030a0b5c0c580ed03ca0194019808501be033c22f8c1306f207aa019c0f5030a18241d6818b037200cc076860509de0de422f81eb8b5a3122019c6050c0e305c5e18b61073a068c419882b006620e20f2c0030c0e2d5c5a28b3f0abe0de476440ed81ea061430483ad03d6073c61980ed1dc5062e61986050c0e10045f98c091f16309c38789e31376185c1c981ed184a1a7c3398f3d047630720c2c1850c0e0b4c0448287051a03d461981c900fe07945fe8c1f179e01841ce80dd03163b520f2c0f5030a0b4c7b0860b01120b4c3038287051607cc15a81e500420a3461981c900fe000c0c581ef08c6033c06f8251168d07be61981c900fe308c12880df019e11847998c0100fe072461981ef0c9a1a6c33a8955046909460018b43167e3c44030839d1da9061615380f5030a094203dc06500f509466088379183e18241d68bcf073a07c630389b283d7182c30382b1037207ac1bc81f104a2130c5ea864716d909463028607136a21f41ce829116b507c63028607178a2d8c61281a3098620b20f5c60518122d845e18c1503460e742618832839f000c3028607168a2d1c59f8e8706f209ea0c2c18517e20de407a8bf30c0a182430383ad17820e744da84c317da30120ccc4c304da06262e085b50c120d0c1d481e8830b03d403b8c330c0a06645f680ed81be01840e4807f18260de40f581ef0c961a7c330867b04ee0a3478a81cf033e06240c280ed083907be6118bd318ae03747d241cf81be019478a81b701ee05ac0a641998c1203d41d686050c1611140dc8bed0c160ac430286090c0e1414609837918ae130c41689c913c226d443e809103ba2d6a0c1c379129103d6135807681e70ddc62240ab80062d5c30b8b5480ef000c5a840759e76025a036c81f072620aa019c377098a184c5e540098c2a0dd45ec400381e602ac02e86050c0e0b240018bb10332021c124819d172a00ac01680e501f2002461c842b019a112c22e845b07220a2c1618c3d0102073407a80b0801303cc00181991762181430380870156067407c8b7d02b20b245ca8f750226020c0048bf71f12303415b855f187e00cc34681cd180630f2019c44b089a0b5461b400981e6000c0cc800903862f22004c2c90006306c07981991762181430380870156067407c8b7d02b22e547a586370d3a192415c808300ba02c4225844f04f9000e16480f301561814001800900d23e2415b80770066181474c808b082203cc055860700da0cdc5da819d005a10ac22d82da80db181404580ab00ba181c03a806d033a2e5401680e501f210ac22580f510fe02c207ac05d0c9a1a6c32d89db173d01b6079805d175a3c4c5de80db08aa02c4326869b0d1e01b476583b107762ecc20583f680eb03cc055805d04922eb47898bbd01b6115405886490d3a18dc0368ecb005a0eec5d9803b081601d203bc45d17f10026302800301e602ac00480339dfe073a004c2c9186618140018e990116104407980ab0c0e)))) (q (q (ReplayFast.packedGroup 6 0x1bfa59dc30116752d0e2868520968302140438a2b93de28aa59fc46909be3a0a4f7c9ef1a3a069466b4a2b945635d259ec5d10c212cee0c0837c9673137c2644b35810a021c0dc4b11804a02f40a94b0f834e06846654a2d88d211fa515cd11034e331a4f7c1a1034632d24f6c1a519b91c2e26f870a93cb3bac0a049e380a2029a4f0c5831d8907fe13a837a83fb07f40ff85c8865f01840f3832e93bb368c0d18d8493b7079c10549c9824a09f24dec461049126ee024807a936b1434291495b80ae13524aac2e1073d252e7c280929293036c039494382063afa49dc3330c7118c602f8630910b145c2f285c88d23074407f815288b31164348487d8bc60d4c13b4833812210da416c565105709c412b481f8b3e1862154c2a901c2029a38dc2750aee37ea387c30d04ad1c2628585208dcb12c4281469f82420a7a34ec21904f51a6e0938361053d1a663118610827303e40ca41358272005c09a46978aee186a34ac07f0106132a349c46d056d1a461e081128d1f1814308468b80fa02041f7c20705350f9e1f3801b07dd1a26028843b07760fa2343c5c505911a0e23682de8cf70c1c1c5467988da0a8a14cc07d01020a6233ac307060519c605081bc8cdf0d8413e466d8baa3b1a334c22104f9199617d83930675198e1ef82c88acf15dc2b34661879a0ada32ec19305b5196e17c831c8997137c265462d80fe020c31646558baa17aa329c1df09f5194609582a28c9f145428980308c9b11b416645ab8b561842325c12d06050a6617082988c9304440d74647844209ea322c5cd0c2119062e786108c7f07cc142463b810601f4219463581060204317463385e20ea20d6c07f00fa07740d6462f8a1a15a2316c469099918ae0418451070118a602880a48c2b0aec1ce83988c27074407f8194899f15bc2234253899e094a301c0bb017216422d6c103060e06522c3c39d038a07922c2c1cb066a05022c0c4bf09cd15e625f84ee8ac3146c2e4455d878a0f0c2e442c181020b0477d432d9f4e0cb22a7c1e703ae3ba41194547860a09ea29bc50b0a4514ce069803500e514be186838a89b704cc09c80fb04f5136607b815289af078c04a8f470cc9135620a83ec898b117c12444939eaa078a248c3b908be0ffa20dc41b0c6d123e2b5844485570aac308448d805e0faa227c30106f910ae14680a6885307dc11541018056040414f822a884b14b41f6441d8382068401b81e488373c3c09d44198a5a105e1dc83ec882b0efc1de85c8880f0bec18d440581ee05321a4c46907a211f21a0c3410b760d22201c23907233cd41c8427980c209e2200c06b1d250ff60e18f0c87f70aec5a0413b838604ea1fcc1c316c90fde03e8536857f0afc79f439580063a1a039c05d00e508ce0308232812f01f404b418780fe061a1c8c06307f1024e03e80928713020c20d438780c60ff211cc0610471050e02f8142828b017c0a2414180be05021c2c0830831025603e809480231a6c00843818d3a1a0a197c69d065d0dde34e869286eb1a5c33743338d3e0cca19bc69f0cd900463178010866718b4008432f8c5200420f2c0d900ba0792196c37903920b041cc432b81123a82194c0531d3502a604280a8814f021405343038ba20cb2175c08b08490ba60458428848f01a4123428b81120a2a141c08905050a160448284850f022414342e781123a02144c08905110b96303838685bf173c24742db8c0a135a16bc60509b10b5630284da859b181426a414b80ce052a0a9c06702a5029604280a481470214051414d80ce0532164c5cd0a5d0b0e2e78492856f173c24642a38b9e124214fc5d1065509f62e8832e84f7174419442778b96180a131c6070711095e303838484a7021c73b4197810e065a0cac0870329066e043819a84a301ac201424980d6101211dc411001108de2e88e90846b0f0474641f180d239ba0f7c00316a507b60018b4c83d7000c5a241e980062d2a0f2cf8700e5073e07b814f80ce053a0cec0db1e9505460338150831315bc1574183857603741ce82e4822701ac20340f5852a082a076c6010975039605d84ec81571a5c34540758cea1a6c343403383963bb2004c009185a0024614803301ea00240c2808302fe17042da8249068a044c30483a903d2105403a8f89049a0adc05582b718322f1c0e5805f01ba0e745ef8ed48157020c1248b8b172607ac1ce80aa80eb00cc00480f5030a099c03a40b180fa035c14a803f0125002601980f50012000c5a6825717fa098c5f381e7187230cc1248b9b00be0cd411986710d3a19fc2e085b50696307c0bf81130c12181c1d68bcf01ba0e7449d82e504ea0a341398c10801309b400440758c120eb412481830b8216d41a58009010605fc0898c3303d2105420b841303d6072c07280c9016e01d45e28bc1177e0cd414f8faf0cf21a5c32886330162035c1fd80e7039d01d60e58c330492060c03a8f7303ca03741ce80b11daa1924146869d04e63c54331819f03d901d60c480ed00ea0e745ae8ed480eb2d8c5ee8c09052600fc03a40e58492060c61981eb010e1814303819d01ca03e40f78bc1177e2dcc19a81e7008608cc008895b0cf107be3028607010e067407c8ef7033e072c61982490306079406e839d01623b54324828d0d3a09cc33181ed83c2055c5ba828f16f107960c18bf316f6) (q (ReplayFast.packedGroup 6 0x403943fd89e632021fcc06700ca09a429a806b00ce01941fc8e2b1aaa05840bd86b487f3019c032840d02f62eb435a40af80d61914714840d1c6901de1038320800714ec00180770a0e01ac05783f91c5201ac1348e0c87f310345d98e34815f01a4057840d1bce019c6d98d6707f20cd472740af80d638a45e180af057213f406d806b07fa09946e843fd82c20ff40e58c4287fb01ac72440af857213f406d862100d602bc1fe8daf02c2153c19a8e4887fb0ae41fe8e790d4913f603580671ac502be15c80db0c42189405787210dba13f2390c06b0e4236bc0b0872798863922390c06b00ce350236ec06b073a392227ece790e4101de001853b00d60194652806519521914032807709fa102465086dd0c4a18841348c81191639e4390839d19391b760328b4f018a008c00980210c2214a413483eb191610fc2b786dd16d6318a322c065192114d663a8c9318fe05ec5dd44fd818e030c792407780ca32aa001c00300ca01dc655423b9d960022078c0c700ca008c765823b03d901de29d84fd0006019403b8b4f0c22000c0328c91018a0084078856f050a09a41328c891916321414786dc81e3000c0328bb1192214d42458ca1090e18040ba80c7016a008c00980f10c8a04b40528c630e4e0bac6534727885e1c9a322c065003e004c09886450e5e13440d98ca7085e318a397c0c700460bac16a46459cf21cba29ac60102ea12e2078c0c7018613ba001c4950a762ec429a806b00ce000c20580f1095a12ac6b18dad02ba2e82078c40b079a01ac033801f00262e9c6b18175026e04cc6d68327033e03640ae81c3178e373a001c0030a762ec429a802300262f2427e80f102ea12b471083ed16fe1912078c53b0a6a2ec45e484fd0006008c00980f1179e3882078cbb10a7614d45e484fd01e22f1424a8bcb0006007c009813702661744193819f0c222dfc06c80671ac2372c0e18bc681e3000c01180131b56366c24583ed07d205d40784bc9979236d25e7c48b07da0fa4078c56b01e12f265e28bc8979712ac5d04bc981b2019c00f80131cbe38dc6b4848b02ea070c21281331baa067c5e3c49303ad2f1600180670046004c5e2848b07da0fa42e6856b0c2213f46da815d1ad12f160338d6102ba36aa5e1c06b00d237925d8cb9b1a5e09a45d88d2a978318045dfce790e892eee0af86b497370194636453b8e7214d62788b9a81e3007c0098b3d026d03be15c805b1f2209e4199853b0a6a03bc07885a897730b146214bb384d2383a5cdc6a1173613d25d8c0691a4e0ae406d80671a0a34845be81c3188634da5d7cd5302ba365a5d6cd5902ba36725d3ce29174b102c71044258046004c2124ba3974635dc0d28cd89747069c0d08cc8974317c43604b9f80d6019c6a081591a3d2e6e2518744973313442754b978ade02842244b9583ce09e25c9c175091612f25c8c46908f92e3e5c78c6918ba068c6334b8f971e31840d28c7a971f069c0d08c5e971b081c2924b8987aa120a5c1c06702ed04fe0338065170504f609f813d1df12dfe01180130a520fb235ec56d0c211ac608784828463075c31b823107011a865c4837116fe2e345c4806b00d2019c032826904ca155c5c78ca91ace379c7308dd31b66383c0ae86b105721a8435e83f507f92e3e35a8739094a1c8a5c6c36d17132e2471b4b8b8bb615f430c4b89818e030c2764b879926057c63a4b7f818e030c2768b7e97072e045c18c6b00ce01945c2c15718e92e0e0338b8100ca31fa5c0cb8102ba058c6804b819a36056469f4b7f8c0238da392c15d1b3d1c561c98eaa8d631c9435881df0e292df60ae81631a092dee08a8f6b00e52de62b682250d0f1a1c13d4b7780ce01946ab8c9102ba366a30ac1c50c2909e615c827896eb170c2e3820096e70c341724b7183ce2dbe163818a96db011406f807a822711840894595817602e42ca4b6b851a0a441428c88921f0f242e4484186aa0eaa40cc14d06951e563ca88190ee6043c4204819821604443ef47958f2a2064086890e96cb181c3084b638bc60d6c13b4b5f87aa2d76286851e86a30d4475b4b5b898e168c2b14b59837206dc02680a696af142c28f4b558616047418144c789be131a158c56f01420ac25a2c393074127be02880a88e930ea43a1c2d90b311c0e381825c8e0f0214044856d044a0aca381c08501120bc436fc21905590dee10c827c84bb1c1c12e86df072e0dec13a874286f70c041bd470186020e5c0ff46fd852a3382367c3b71df1123e0458085091d097636787030c4609741d546cf8d9e1c02377c3970e351bb61eb851e86f3346c68781a3196509761b6874904ba0de436f82f1010a0224156820306be17b42ec8f570dd91b3e2ec85ec8d8f0bec18e46bf810a021c0dd425d84ba0de637e836b06be1abc37782fb166a1b1c085831c84bb2cd4367802506d600541af8131162202140438b4504ea0de45aa825d197a33040ab86be86f30dac1af8025002a04c45a2808506f227ba12ec2910526069c6b8825d1ad92d560428087195e0a441498d0d04ba34225a2c089168a2d540d181a51a312d565a28085011232c40d08cd296a7041c0dd4b498116021c5a44b5183762d36083831c9697143413a84130ad12d2623682d48a7f14fc2e44b47830235f25a2c0850112021c6618d6f034e342a37fc397071e) (ReplayFast.packedGroup 6 0x240602b83ec8edb11a4263475189be3aaa3a2c46916711ce624c84828837106c0bd47358042031414546998b961a62397c19303711cb60f982c88e57067454047279cf22b62390ce7916051be624b8a5a8def0f8c11382c88de7120c371c111109d1b762be8ec48d83044419046b589321952352c49709322a0a351c3d513691a2e0ed87ba8cd30444168c1dd035507e60fc82d10515199e24b849914bd197e24b87c68cb311fc32bc5a70639191624b849912010b060ee84fa839307540a9410183920b0206ac0f70201024e06e8092815f0354057413b8bb604ea31ac3d316ad001e01f80068c6315dc5ad46158072276a20ec16308390fee06e83fa8287074c0a140ad83a602b21fbc35f0cd1034e06983f68a7b01fc3028083176e3a645da808117563e245d48659177a16f42da853c8bff1814303819b005a3bd40658bcd0011163e183825686a304841a8425383a6094a173c2d105cd163621382eb08da153e1dd82a28a7b14e42a8873e8927124c215453b840e1482249c63b092514d6083832089fb064c197449381060204249856b09b31cac2b3872c8927124c3a9875109a3020c040856689271a2c268856f0925135e186834289a318d437144938c6a1caa215c63b0855114e255827688571bcc2b586f90c6a1bda212c30705c9106e0a884d902f90ff61eb89b487d31dbc3b6849d0ef50ede1fe89ed1af50e1e5c08c92870b2e0463a8b8102be31fa1bac7090a421434554419d8afa15dc53d4035806a0672197c46d05b504e60e981388657172420a81e18a3200c20e6c1f906550676069894b00e5050e22d8b98827f00dc4a440ef8b1a03342c740ed8afa186a04bc3370ce5025602880a280df012c03d405b85f616a200fc53916dd0006000801f01de019c04b840d1acd004e31086108003007c00080671a8500060a18067003e04fc077800100d2073401b8163002610b402d8d49197e09a404a80ed1a99016e009842d02c6036403380c7018601a402d806f1a9210ec1348d651a9a020c22683b70572067431b837707020e140e384bf09d635a2009c16301b200dc03380b500d2008c009806f1a920fac28e852d04d2351c6a681e703ae18e47a38337012608342158cbe839b019400f806718ed024e0d380928287019c00f806518ee03bc00f806f092a019c09f8001020e031403480230026008401b8d490c02350c5be80d9028612b41f684250a3a351c0f381d70c720cdc106828d04d2353414782851a95050e00f8067027e1b040a182691a99050e00f806700d2352409f82b904ca351c73a854e80df019c04b840b1ac1007e000806f02b2007a037c001003e055c037401f803e1ad2057c03d015d02b626881968157070c1f4401f815a01941ba8c8b00020cbc0a1806f01ba070c0aa80e70186019400f81cd0b0a0cd432f8f1b0156199c30a81e106e6067c0d0819518f90cbe03280ad06ea322c037839d039b019464e414380d2019464340ad81de000401b813f02aa02b406c838700e502b6205803701ce01a46d58d8d0286336c13280ad1b11050e0a182651b11050e0348d8d006e016c0f381cd087609a46d88d9101060edc49d819c815b079c03e80d303ae18dc7878f07065e050c1f980ad03150ff60d381a119990fa606e863086eb09a409fc001020e04fc03280670002041c0bb86b4839b02d4011801307d6029c0e6851d051a195c1ba820c872b38fc719855f1be10e1e073841a839b02d40118013014a0fa40cf81cc81270a54049422f84ca0c0a0a3c2e1074903be03580ef1b32051c1348d8e83cb072c5dc4147800201ac03380ef1a82039c0348d8b020e14d45cf819d0c6e3c3c2c28da481df051c29a800102c601ac03480671bca358c70680e701dd073623c811482eb070c0f2414780d609a471440ef88360672038c1c301b201c2076cf85033902560d380d5012902be0d384d68007170c1514001800201946488001000501be0328c8080072e6c057817501da00040328c9100061374037860d0a09025e033806518ed01be00080af012e000c07786110bfe01ba077c4dd018e030c0328023003e18147658ec1072a1cd204bc065003e004c2e885cf166e05d409b400180d601a40008de50002000c03580671c52358c0e682691c1a0ae406d806700d6358c6d6815d0e4d01c60ae849300e5001e14a80968003001c033840b01de2ebc07780710816000c229800700d2019c6b08de1039a1a8c1328269000103be003806b174e000c0578007081603bc03486b502ea349413484fd1a5103be24a80671aa6340c3008175174100066e58e0903ce00041f98278800f02bc5e0800680df12542f8874480030ae406d805b00023ce40378f3701de0e1c005822f028d08c60f38232828b09d4738413b8afa14f2006c57d07263b12003c0af000e122c697400780ca000c034806700b60ff42298c911aae375c0e684251b7a2ddc6cd803901b201cc31b8efd1e1e051409d8007001a08c41c343fd80d638a21fcc40b1c4502be001806507f202bc65484dd00ca14041fe87388a6b01ac0328ca4815f02bc26e806b00ce14d429d8d6302c21ad41b887450a02128c39c453b80d6398229ac0af00d2019c229840d1bce359c7078265039a036c27e8dd30d4601bc0f3827907e603ba27ec45300b60734351800181b60ae41c086310c6e))) (q (ReplayFast.packedGroup 6 0xa5c2a982e9178a2b8214bc08f036213f420882e9052d0c7e147859885d3132c263817f0b4615a41388262852f39e457341b189fa023c1748411052e0bec18f81b088672d34151431f85f615ac1ef843317720b2214bc99f052e265a174c70f063e109c5f782e88867170c61a431f87be15ac0118b730e1e064439680cd05022f341e38c1a852f15dc2b3856304e2168c266826283630c741748107078e153a080c5e3061a095c17281cd031a064461340c7895e1e32047c8bb011e04040d88433086a0a5c57a82070872031c088831f05f6264221cc35908720444330831f09322d6a21cc6b510c10a5e0478101036210cc21a8af5040e2c0421c8a19040e101c14b827108d614bc360882688d7101c35a817f09a62c0c334882717f61424290443988221b044294435919221645eb8b1a88672b5c4568845159e081c2198bdf06b21c9a219ca0d05c22f8214dc31f053602345a941b197ba1044047810115da2ad40d88beb07aa1db453241b1820210445f68411171a2faa080c10108660f340478411086a11ac3718b01082210e40888739036111ae464885917822a7221ac10108660f34047856b0b3610d437c83cd0de510d63038ad7115a21145268ebb15b211ac21a459b958e2ef442c446b85c23052219c101011e1044576846b0dc62c0435a81b1882206c442781110eae0d644b98433117506c6208859b022206c4444843313fd06c60ee81b11176024454b475791aa10cc555459b902620e443082e10b3615f42a9885e8dc722b4546884508670244219446b8ad639e4303846b0d322c0a235caed011e040455a856b0dc6213c50c81dd0eae06c221ac69914190cae170859882032f740478aed1cf210441958101166e154c21a410195b2154c080443582021db45714101957e0404569432b95aa2b5a168c2070e1106ae303803106260caa063c407104d023e04784fd08da0b6c0bf85cf082239e421a8aed018e0f341688571087210c40d58aaa887310c441f42d1879a173c21c846b185606ae0d582d088d7204c5c6885a8357188c5b240c7811e11b415b82a3020e2bb421a8e7905b605fc235866105a212bc1ac88bb0356076c40280c70f51198646a8077165511ae04784fd109d10d62088435079a0f7c2188a96886b023c27e846d05b639e4235817f08220a8c15b81071186213c0d581db0fae10d433088d48faf2aac25787d69187023c23684fd05b611b42b582a3020e05fc42781af0eaf0234224446b8ab22c82047c46b079a39e404784110eae30dc4618b8d161530de26385a315ea22ec10385228eaf0f344648b8d163511ae576846b056e2b8c24a84df09e911ae2088ae308ce131a047c08f07be07d61dd82e8811f104457681f5084e0ba4066844b005e2b8c1428b01011e154c57d810189be2e2a047c8d50eae2aac26f84c7099610cc6fe85a108d6023c04881010c3907d65768ae303ea0a8c08384110cae131a0fac56b0046022c20884670b860b24224804f0af607d4266c17f099926664618b0b178e266261ac3df054615ac01185c50a2a0f241728bcd01f2032c60d81968fe3137c30e478d82460b0a330c4af0f190b46168846d144a1fc444482070cc11fc6083810b0d0612bc3de466183560c7c0ed85a50f7a148c257866085a30b44083810b0d0612bc3f84c33978e26aa616c4a314b530ae5958b8d11a930a626f8ade984f0d2c26b835d029930161038c049337266c5e388c4984b179428c85c89847013460fc0e10145307626f8af0848b170c2dc82449837022c32880310776112460cc1b30545305e2d38c04848b09142a84c1583ba0e92602c31f180a148a609c3cd0545303e08581ae981b11b415b868318170eec604c05507d5301e1e689b4886b024421a81af180b0f3408382a29807080c5a14c01820e196a5fec393073d2fee2e58607061a178c2e4472d8e5a0a125fcce75040e21d25fbc46915cd2fd61eb8b9097e7143402d887090a7214c42c472d8a2a1cb25f8c3d1092e2e425e1c24317852fbe066802f05092fb6461876d11912fae585876d16352f9e1eb848097cb11a424b847e97c705fc1314359861a1c3c2f18359039a0d0a5f0c3a5053a069c1904bdf880e260a5eec19305b62f6e2e382e497b3127452a4bd7840e1b025eac8e311e12f4e1698256979f081c18d4537840e14da5e5c04f01512f261038b42978f081c20343fd87ae18bc21a829307f9243e1e3890e978b14442c18562818f081c0634bc38bca135a5e0c09108692ef60888bb4977714343764bb984060c6a4b9c6c712e52ede1018524976b195c2404bb3998e334430b8cce976315442ad47fb83ba07643fd4baf8bf61842345c68b10692eb60ee87768ca30f843284bab86aa0d025d4c0f902612e9e2e7868e974300ac016828b019a2f325bbc0c901962dda5cfc02d003604da584c5831611031e17d831e8047008c06340138b96004a58fc939163e24b25cdc5dd17330e4c30d4b7f879a2d72063c0c717992df624e865488bb11741698b77851600bc5e64b6f893a296a5b5c49915d9238e1c988e296b7169c23f4b399cea238a429c76d10a52cde3b68b14963f18c44934b1382fe0b9256ac76d162529f656b857d15a527b62bb858314f90dbe1b783aa93b715dc2c18b1e929715dc2c18ad49293137c556465f8936197a49dc4a31489) (q (ReplayFast.packedGroup 6 0x1872461c5dd11b90a6e103829a9133048c431c4af05bd19a633482e5180206da42dc4df0fd11cb626f8a108cd30b941838b35061a0a04272852b0e5a098c75382cb05a62f5433488538726218c42d88e48e5b0a0417283070a561394429872d1ca9214e14082e5060e214a42dc57705c2384a334c66911e5214e29584e50c0238720ddc1930cba0b5403487a8823f047c04e81ba909f064c1724845887a06e241fc207105b0c6c415c5a50a41209e28685648edb259c44c8bc711fd1c8e1ea8b908d4b043c36346a18ae21842344c1b70372152e02681368697152c52240238696008c212c1930849154e2a98a548ca71ea416a464589361eda117c22f053d13de1a7829e899b0d9434f434986c21a7a027c45b084d008e2ac8023060e3b0c027429783660c0a027c559052e15640118307009e13341a48ac715762a242358ac8869313342ac864509ee2c8454e8a6d16d60d22322ca6116fa2c1a27bc4cd0ab2008c183864509ee2df454f44f796fa11ac59144cd809e156401184f7099a194c5268ebb15b1194e344865308263aec54846538c623aec56d44f78ab213dc35286530caa2c52329c6a50caa2a0c5f88aaa89ef156427b8653092e195457344f78ab2008c26f86a1092e2fc432a8a0309ee077c38a87d906a225da350cb3f0d6a290a266cac1140e291c2518e75099a0d444bd46898b7e28da329c6b514d119165368a3908d629ba2a9c49f0fd5152e25287da88730c1c32b84390b1d133652386530fb911962bb8b9a886b176c52c44318afa16621a5c55906950f8e30683ae874b17741ccc5770c310d2e011828185022f72175c45b05d50a060c9806904c6022475a8ea683570dac0be408f83be0e92011c0230356013c140834b0732023c23481b7020e11fc352849714861334542439982fe1d14573434b953e29c459083d108610a065608acb15b216fc54841ab809e04163338654816b0f6c16440998ad602741f18448811f2c542638b1680eb01d41cc40678c8a242a011c56b0046013c5ee819300d213b4033841f05aa119c1e686670be211f455c4069817a10d2033c41f0881008e027802309660f8c1ed8297069601a47458067016a3a2c29385cd0c0e172418a836b026d019e1f183db020a019c32b82e50e720644348806502f604da033c315026e0e9c135817b00ce1a443b6406980460d2c027852d0a4e1afc27283e307b606dc04781bd031a064404c86890e4601a42dd85430a92152c23286a10042080414080ce80d317342a981ab1d1e01a403580c50b221542391c5e70aa61a865df87388bf317e4350434b852e013c01184b3079a1c3c0e686670e46041c1a5443988721ce2391cb7303220d5423b83a704d605f2333c6a10cce24ec55c46a1955e2f64578434b96e606340c8870f039a0d2c2e984830bd62ae214bc627052d195e04382e480670b1419a815901b600ca2fcc6670eae2ae20bcc6c104ad008e14b86270ad605e4011447796e60634109c14d0681008e2b58449010a027401182130e71008e01184408427145410982c882f3144c164826504c20e9a082c553016b15542f3408f820a11da027c04f07be0f741f2808f060e04b418182170169023e02783df0e46195c1f283dd011e139448c852b0d4205e43968e69090a122c35f87390aa617e471b4179824612bc75781bd13c6037c0bc817d06ba1a42391c04f07ca0f744138307025a1afc18182170e7200060008722904f013c413865788da13f40c982d508b6195a413c08f123214ac27a881391f6128c49047d78a2215d42b2404f8cc2013a3d4c45b09d91cb647d84a50f25013e2ac804e8cd315dc736852b89be245a1abc907124a16fc49a404f809e048c1ab85c70cd110e6062828486af013c096812306ae023c21c872d0a56129c3c9452b92462414494846b1255013e1ab82a30b86171c02782c3092a023c29583030e5b17c421cc937124e24242098b1e809f0b240de804f014e02e4396825686af0a5c3138357087219a42b585c705ca06cc224443989760b0a1abc56b02460a8c0db85c30cc6099c1ab869104ca05da1abc35708711e3605381bc8edb0b9413180890d811d5e25384a30f8d1ce636080310e4f064417246f38fd612a452a443188622c1a05ac6bf037a06dc4f18191016a00c2371ce5109e6369a360c313062a00c20f1c1e30bd505e60de80df02f1078e2ec898a822b045477381e28cd312ec15b408f811e19862368b4909fa064c16a845b086a13b232bc3df07760baa2dfc41305d1154e2e68607062614542e44431953e104c2184433882618c2047c433011e16fc2a984c715c9154e26f82e90826154c1ef8a988ca7129432945bf8866023c57183cd09be16fc21b808d037206f40bf81070cae13222dfc3df152d166e32a84a314a515a62888583105910ce219856395ca131c57144338866023a2a9c5770c32167c2a7c5a10aca1324297c27117c510ce26f8433099205fc27a849517b60ada219c4670b4e10ca284c4131789135e2ba8596811f023c56e434b861a0d2c26b83570299023e576808f1d3e2bbc54984cd8aee104c2df856304e2168c131817f1cf5131e2bb859688d7104c415856688731c3c39682cb074d050e2be8596811f022c047845b028613ac21ac0c91d4d0a5e2e6856b16c906c673c8aca811f06c427e808f0822) (ReplayFast.packedGroup 6 0x1a60c6806884c723143878b1683c717744ca41bb8376078c55a872314b5078e0dd826303c61c8c52e426383c62d7c2bb86591121078e55b85770cb222920ddc84f15c606ec4538b5f112506ee3878ae482ff0f54521408f88d22ae2033c5750cb1008e033802315d2023c03380230caa128c52b4105825a13da047c2e900cf041417c830700ce023c4948bcf1191023e03381050b8e023c0bf81bb092a0b7c15b8123079a078c14d878b095222520f1c10500ce0c1c48c41bb82fe019c082830d03c5023e047836904c6019c082830d03760c4c4548871118217642348bf2862711ec189408f84c614340338105061a0c1c17c88df121a17640dd8f671245019e08285c7011e019c2648439092a0b7c0918c2d101612945414439820a019c21c84cd061a0be45fc831a899b10e4033808f11aa132408285c70a9d10e60338105060e023c21c89368993019c082830d060e098c1b48499094f244c4c18bc7115910e61868b388537081c4da428185f22f3a033c06702fe1434082830d05f2171c1408c05099216fa140c17f020a0c1c04788130ca9019e033817f020a0c345e486450b7d019e0bf8105060e023c0338654837706ec082417f811e22fc0bf82630a1a041417c85c7180905fe0828307050104160bf8aed02fe22d421c829b020a129c32a41e18a2e078223bcc07058510e6047817f15e11096393825705ca07340c6881886d317c41314105811e0414131429b82fe246414d8369025a175418185eb092a0b7c237843886d305fc48c84cd053605fc2128369155d109632a829a86930f64151429b82fe023c496817f011e098c0968303053e1d3c32b842482ff11dc2cd83490536137c0bf84c9894622420bfc20705ca0c6c0bf85a70991129e24a8207064226d408384a68b7f39d443743498b360d2404788128b37195423b429b853619842cd8476853711dc2ea85bf053617ac24c8aac853711dc0c9838b04e20a6c32a86458932229214dc207032620ac14d45ef910a309439c45bf8692213c48b454f840e0c8418d81070b4a1684151447788ee098c04783491242137c172817f117e132410384670b46305a253c3cd058511de131808f0cc22b9a1a4c22f04c61ad41a444398422087c21c422f825a08ba212c365043e08442bd84bb05bd0d66108821f00610d261318359069211dc21287e30bde260a212c35918063a5a1acc84f04c610941a883590ca9109632a84a70b7e19141c985d50fe2153a131c26305d3023c0118af884c7023c13188cd084a24b41038b4316410a06047892084c7023c45f8281011e1cb421287dd05f20c3436086690e8a05fc234850d0b520ba413185dd0abe0a6c47347dd811e2c0c047872d084a0a04172817f0e8a2f2449341bb8b8e06ea212c08f084a2c8c0478b21119a1c3e2bb865888ef0c1c1a4872708ed10963968425060e023c5738b130e8911de387834d039a11da396c08f15711b0661989368cd3266c49346599686166414788268c8b13343d045bf899a1ed22a7c97b1cea129c26687dc88f7081c4da847b06410da625087ea86b3129c3ed410187ae0f54520408f811e008c5748101011e2bb2080c08f050204041ac854f15ba14344c5891915de177417d8577074a16a42608ede8203023c2a78101142616fc1b485771736262a2dfc87108ca232a2a7c08f0b1e09c4413857715dd0da64cf8bc712550c4e5e3897c823f064c210811f0d81023e011836915ea008c047835906d20a041898c290c3215dc57b4369811e0da414083590a9e22ec5e389908a9f0d642df854f117a2f1c4c945bf86b222cc5e3898886d3023c1b482810a560d644618619123a15dc48f441389ba18721b4c08f06af188c1b183aa811f0a04011808f06ae2b7c54a85bf15e90d5e04782810cb20da42098669113e2a5c5e48356882719641408645143d0da632c808f0e5a0da21fec41307f91cb654c86698b7e2c021b4c3690cb20a04322c7e910e9132e127834686d319645188669011e0da432c8a0108261914502812d036e05fc26546458c8a2fd2334c281143e196614086590cd239cc2a788ba8cd30a0432c88b3065615dc57146599422153c50c426389be207c131454f89be14342bb854f0c3114be24d8399821e1962131c7450a5e1592047c08f00460a0450a802315ea0404334408f84c605fc140808f0e5a0e643f48ae50e8a132455b8467113116861e6852287330e6442984df0e8a132423385a1113218642bb8ab490a70da442988758e2a04044c4485385c214ac57182070aee0a744da8edf011a0f3420884428e5b1cb450884c90e8a119c44c8a04811f0a0404788830733237438a810110dd023e131817f05020e6404787e90e2a04044c947e989be2b92047c8530e2a023c26485a10c3215dc0808990811f0b8404787e890a70b84047885a8733286c3968a11099228642d0839884c7008c1408263185228545b983130cd218741c989a28cd330a4189861d072618642bb89a4862717744c6426396e60a0427286690626214c172826305f209c44448393053621d443b8577104d2226396829b10da222c1d2888890a70a04272866910a60a0446e861d0bba21ba46ec4df1165214e18982070a6a06da189cb7306d214ac46e82e504c60c4c14282cb05a623c442988e291e323c446d83a511e523761b488c30a56))))) (q (q (q (ReplayFast.packedGroup 6 0x15415b420d8aee1592007c89310e221d2002c295001e00143398f47066e001c106850f079e147a44cc34f0a8d224e0d38874911b0b1411c488993720e5c4ac42d385a60a2a441c883196d221665d8d170346348a441cd1f0346344a43accd503423312438c1a51ae521ae5c3816902ba3562434c86902d205746a7486998e6057c646485b80520faa42bc52d0ebd214e2ec8960908320245ae880a906f0654415c017105520c60e9819482a307540a8482b805a0faa40fc8570eea077c41b48198c42141a0a6c6e31c9d03fe07f814c9027011c74a47e3808e04da3eec151029e02dc00b807a8f6f1edc0ef81dd0ee11ede3db81db10610bae1dd82ea8f372db413744e189c213fa3b6c12704f91d7e02b822a8eb314d40188117053d1d5e2bd82b68e9315f43a443a98c460ea21a6c34d1d6d1d3e1a685468383015c322418781d207040c347459bb20cd470d47259ab61c9464a439188aa079c1c847278b9e1724243830286df188c1b74093807a024a267c0a1099d1bde31285048cc715bc37b40d78ad6198a003c0d7000d1b9631086e48477181c11d413d8bc618841ae872680bf017c09e43918a720e4400f404980923ac2396c04700f51c9e25882768e1f0c2c14f43a385c20e8a37ec0850116111a0a4c149068d029e06f80a6868b17142db83448de73c1431c46e989de140a21cc5d5087113261c7879a87cb0f9426446c180aa04da344c1bd0372046434446b5970231fc5c28c6a8d470f7423782a28d13021c01846699bd21bf46db464581161912147c28f1bd6339c1498dba851f19a4147829519c919a666f82911b7119961c9838f10d50df61c7837c85af13b416b466185960a0a0e8cdbf19d60a54700414d83a2053232fc1f305111966183829e8caf074407f814a81e303c40dc81bd010e08ec07c8055001219161dd80308bdf17bc6918c6f02ba341a2f7c5bf18f2058c6a245bf82ae0564641423b805e00ac3028ebf019608ea2d4cc1d15cd169e2ee866489830bac16a4321864213022d2c38f127916861dc85348b371d5c379458f9c0e371c1478df88aeb38046df828f1bdd153e08c80308a77225424c888e8a6b0c24185803089930f7426444cd861e133227bc89b119a125c45844cd862200c2264c12d08f513064df839712b9129e4a48aae88f72d541818309006111de096827c88d715ec018811b05bd11a60508444884b048413e43fd8b8e0d0a125c38f04950da670d8e01073a36721a8c85b0fd50d2e32f834a86430e4c1c7894c862b178c18a40fb81f603f42e441e38baa078a18ac31106850a0607c81b884c70e3c36e424591b60e5c474410587a2125c72e4069811e12541318e79011e1254034810508f62c0a082ce79011e1254034810508f622fa082c10500d20a041a8808e820b0914034830d0209091604783150642091458143159cf2023c0348315117e0d4624a847a862b01a40478321062a0a065e48280862b0d4418a836909421c3c3f943698e1e2ada190c08f092a11ec0344315892a008c18a835106372ae43fa849f14bd0c56310887c80d339e4034429b893a12a43ed424596de2ad2034c0690536091418a888d11ae119443c4315848a0a045e3870f13590a6e04784950046181c2608012852f171c15b4069811e125418380230a0e1404306806905ca064c27780cd08b60a6c14b8444853718fc2c74263804608be312850682ff1a440db408f8be2023a091c19305a9023e2348b03011e0ff41868123109e11a40bf836908d60a6c23b817f08d2048c1fe830d109e11ac14d8534824711a40bf8369011e048c46a8937040e0c8418d81070b4a16841614123811e0ff4186884f0cae11a41b48023062a048c16f82c3036e098c23783e1031a1ce428084ef1d7a08ba18ac08f07fa0c341b4831505be16e421243158046023c0bf846907fa0c3414083690b9e04ac25381b30982132413183150ab5132624484488983183428344a7871606e4138808d07de209c2bb88d688d724e4493846b12110ff60bf8469048a0ff4140447b804618845b14469804618841b485068873176c57f43fd917e2f3c17d899486d3023c01184ab02fe2c0c01184ab05020a6c5a143158cae181c2f7429b840e22fa140c9390e1e21a2131c75f0eb21c3c37442458d822352117c463048a156a0ddc3b904a105fe0478307045d047e3128840811f17c404740f386b209ea062c3d702fd023e0dd8281061a0c1c17c808f023e0314131899b08d22e441eb8aab12ee14340794263921224dc43483fd124d047e2e3829a818b2b644c38adb1582143407985771dbe13041d2408f861a16cc17c85c70046181c06286250c2210e4581850d03c6098c04785a8818b0c3418382f906d2031408f850d1605047e4cd808f03c616a2062c307062a171c0c982d501163a9c062811f0d110da647a893712721194473429b83260b540458ea701722d62140c29b05020c3418384a708f613241b489988993008c303801305f2171c0c982d5087a2d4223dc30712390da623483688503008c1868307099211ec26684f7050214ea266c4cd1166081c3518207080e258a29dcb9107aa224227bc72311f513365af88fc89930c1c452850d0a76242a23dc6070026171c21cc193108a0b521b4c47d07aa1db2189c4dd09fd0ba62bb8ada8537008c30385710025) (q (ReplayFast.packedGroup 6 0x33e00080ce80630004018457b800215ea3e1c3d70f8524f618383650d39249e4938e5c9277100c03449399792224249bc425096924d62b78698925b174473f492b8ade0284159492986ca08da493ca51018a29e2492c11701e70004079492387ae27d2490c3d9056d050606d81408a9f0004094854e922b102c6f042a9855206f21c8c3b3072123661b0880e9183089415a4897912e0a7a1d7c625075d211e423830290df04b4437464b825a225c32548bd912e0c0a447c12d054521be32588478b8e0a8a419c12d0585209605088468e8b1d146ac469b825a19be15185c7053d176628583d50a3d0dae2f0827680930dac2e7869b0cde23042e385c10b760c2c2ec835900922e0a2ecc36b06f61a6c2e38349111e22f425785d9104a2a9c468885d182620ca412c69b0b8e0d241b5837b111e22f42578851117e297c4428a9a8bb30dac1bd869b0b8e0d244478eb711b217644c6896112de21bc442882491b33b1c45e48c1824e0d8475b8702917b049c34d88978b8e0b7a44ac24f1761223e09383611d6e06dc0de8691112d068e44781a503463482447ccb90342336a295c52b1231114622b84511ccd21ee6cf8ced0346360a379c57b054511d623a847300611a162bb8e568c7b18f4342818280cb0194379885882b305646474799947a2a2c1ea8aa08933127424c889482230e1c3bc81110f31216e023826709b51bf61338c9081871bf408180c30b0a14d242cc03701b2058c0394821911e22a2409c5c708de11c41ac864a8fff166c3fa8a5f094a2bc222dc1d308b63b040168eca8ffb24242a847f18bb61fc23dec01510b51b560c08f6c89f7057c632441996821b5210dc057083101b627d806c841f083c10d803089f70e3c1cb8820886f0e4c1c788d8834f0f4424b848309f6069c21b47af84aa07e4156457f8afe288c42c81d90ff916fe3ff87bf03ba1de22d7c5bb0b6617042e385428207040c0cd4585884222f2078c60701e101a628e8068811f147404741878b5e1ef20b5c365118103560b5881280cb06840c3404980ca012200bc01701a912860ad85be8637128418d4507805a053a19fc02d029e0cf419f855c88771ebc283400b9e363d740058584858f01441dd843b07d50a76163829c907320e443d840d0812328241cce611cb6103c65247bd8b6e17142de88f48b33188c48a457f8afe076c0ef88388aff2eb43de42dd85ba15fc2cc48c58806008a0f9c1f305a51af63008d9a888f090c5d544038ade2d92199c5cd0d790a466f98cef0522380a14ac2951662160c59942958aee15f4597420b918a323a084cda11aba057464b40b18ad610841ed8446800b079c0308295007e01f433980051e8e0cdc19980b10212082a14ec4550a72100a048c0910539154e3128b3c89430a6c3e384a114890d2e1a58553155d245e24586688a8f0c5c2ae435386a6151a48ac363122709ec2dd8276912f01140bb45a1911e12642d088bf0aae050c44b488f911e168624b88a48203040452783d3151d05d60ae81748033207428d8ea3003204c2035c06b0b4106560ca819b03a60b32334c055173e0fb2046c08d052219a2484c55d07fd23e600c802b026523de47b83d711f1206e094811903c11f8602a84d48f2f206c3f0810d02221e5a3f0c7e102162442483c24b140924164e181df135d1b3e04186ce91ff09d43eb48fd809a029247ac55d04a123c62ab84ba91d3092c4a948e7805e0a22471c3650849237e5848b0a91bb14d418148db87c20a8a435c1d90741211e2b782b4903b00b400d8130870f0e1c086810f10390e1e423810b12290e161c28386901f18941d547a990d6203a091c30d024519762b682c882ff05fc0bb41238cba048c08a87a88447088c097830291af00c42bd83488f5f183422044698ade11a2264c4c907260e5c3d748cd859e0bda39cc085013a1ce20a0c1411dd6075a465c545137907ee0fd833d048d222600d807a8a8707f414542bb838a0aec1c0400b801608ca29fc5430a7d21ee72e840b1951219613d8eb700a604ca1bcc30103fd003e00783789087210c4ab8397136d210e1c9838f128920464448393071e251a332c66510da0e5c43d480f9b3a31fc0b08d3e8efb05840b3816919fd1d963b2877d1022043c407477d8216043443247658f0a1d94088877c882f014420b481b8eea210c087881a899313243ce488587a620ca37ec103032916961c985a48d1312c427243df803200bc1f643b7825a1afa013c56b004d04de1db8884804f0f7c37e401d969200740428029004a005401381330d1204da16bc0c1017a022c04382d6904f09d441348c9810a022430682b28e0719ec38148c59b2a05746a8415982b234b2367c44d0d9d220e5d188828cf70224043867a918711642224317805e00b418b48c184321092001c3df0006035a39ac2b3056a1cd477948bd805a11cc418c2d510620b3245ac2b301c3038405242ff84320aba084c2ff02120c72069cf8501a522ce06d8c20915b09ac1d748a7881e310244fc1e711270ae40c54875848e09ba20bc5cd0b9e105a3b8c921021e1fd211cc7930ee204443ed4075858a0cd403a823890e317741cb861a8acb0db4319413985aa04e4166448d80321232287c0db03ad05e602680a8822b074c1724021805e009c010801902f1029e07381c30229011602280a6879f) (ReplayFast.packedGroup 6 0x2362238c625010a11c4151812f1d72028a294c48b0a52196475b857104ba23fa492ce29174a324247fc48b116f0f6445b47e980921fa457884a50fe9236671c8e310abe37b2449c471056e0b7c1ec811d01e720d4079487d9922103471447e986be012425d8e348f07079c00288928a331fa457744cb8b8a0f2a1fcc5c50a2e14640edc9af053d067646c81db0c4a067424a831b10fa16641b1870f04ee1784077826707f227b46ae8c9702c21f1a1fcc3f912f6325a1fcc5770b062bf20cec19d14be0d7c0ce84b9127e15544db434d924a388a0cec557069a0fe40ce83630ab2132c4cf8a571382209c44840678f961e0c03387c8869b0fe42ab8559069a267c47f8b5f131a277c579839713c123fe4cf89cf06c6155c2658ab311fe2292455c9d304ea22aa1fcca5d156e15645af8af683b70d7c4e283f9069612d40ed8d9c87f30d2c25a862304ee244c2dd85e1053e03bc1fc819d1c792716582834b096a188c13b89130b76178414f80ef07f227b471e41db8fea2bc40ed8850936f2ae45af8af891b323641b0836f0966265e3338e3492f7103c2068e27037638ba4b7c9c512d2264c53349519046247249fc2950a251be655a86f915d92496649840b1c550eb62cc862304c20eb2411ca1906ae2c0a14bc29704f51c1e26283ca89ef299413e44cb85e225bc4cb821905fe136a260c3d508fb11f42d1851e87f3014c099802d04a238ac2ac826707da0fe21bec62307550d361b1874f069a0c142f184f701ee132a112c46d09820eec16a418192a2208c49f897b03020df205ac0b50e0e08945bc827b024a249246ec51f0b46120205ac2250ade0c0c46e85c5016923761128707060623742e2866292470f4c4914929844224a24c4c0bb11f924961ed8534916f20d414f44c188da130419748a98e9a223e0d686d290cb053c35a47fb972e191423447f192fa26043f8897a8fcb2ca40068b248f372b5c0068ad2870f2b4c54686351499044608883870fc9144e0778e3c856b22dc0a289de842f262444740d78442085a013c2af056a07c43cd400381ae009c28980028d17131428244a389461fec3458a2090ab09441e182b6906b171c4eb43e5860e249210bc3e5076e085a325c3b70c9503f624480fc8acb188c2b2434988de0d22367c0630d9d14ee2308f6489ef0c14432408d85b2023215dc0dd057501d60e580748933126427b44a3906a1dcc0ef885487f30fe464944998a76126425188a880930d7c4db8048875f09841d74a6580aa136a387c1cf0e1e053a0fcc99703f10f961db83e494c308d42204a5584d220922d7c3d507a62a1a1f1c3d315190bfe02680470f5e09ba0fcc2f112de0d7c09785af03f20f8c17f4a47856a291651e82b2948324ac4128a3d85da0a2a518c5c7064628c22d7c69d043209bc5b6807b0dbe02e42d74097812e062a3e9c3d507a61f4a41bc0cb106d204e40983490a9d271e1ea83d3138d027604e8058845308a44c2495d8422087c193895c9473087c02a827c946f171c518c34913ad1f864d7835904f9135618385d109aa1f8410f867493af0c244d788db0a69266e4cd823680570d9429a802a88e30d7c2e38471129b11bc07948af847e2532015c759005603ca114cad7115e1c044eb4217825a21bc1518229042d28960a781cf08e20b7a492c365124a19624a6c27f04011eee4a6857a81230b8404847a58f4a0e4c3dd494d84fe2532506cd5102c2323a505cc2915d101966be8e17191e38746ca8d2d098601924d8c9d312fe2b3c45581451415251e57084df15d5153e440821f0422153a440c27b04fa04a429a454f8a9e14d414f46f3910226c43808a0c8c7f0c1c11b863f04ad1a8e18486f2842f085c2bd464b825a1a8c32582df08e2251a511c1390d05238e11088e287bb0f7418489ae936f08843b641d383a613b2443c887144a1c044db4a1f87a22a9250ac3590ce927a638089e8942302ec17b4a0781f604ca4ffc0bb01452266110889891830c342b440fd81fa1b0228ac56d1181144e2898515135d138e27185049387324c69881631b39201675180fa8fef3e045924509900a1fdc28487d4906f19e441b832e827311b409c40e5816e03924dfc047054526e6085884a935f04bc4d749b59aae057464843cf879e0b7a4d7c11d00610526188814893470d545e1434781ee0d1a4cfc3071d2e0d7c4cdc21f05ca19644ccc0f90265265e183835f0d3926560ec8b44814f055c0534993872e1d424c8ca5309be29524c4c3b7102525ce09683b712e5104e2098502930702840dc497390260b7a4b7c35f06f5259e4298a5e929f39e452f45a58b4a259c4a74071807201c24b3c5a5072e26ba4b1cd5f193e05746d441fd83fa0a22024c1270091214e42985ec92bb15ec16f42f385da0bcc067442f99d238c42178e2087d70fac02881bc92b304b432c486990d2364a4abc4cd068d254e606864c929b08fc5ba494981c601ea0dbc0ff036d05fe133817e8ffb170c2e387fc91f32db40de46f391f20c0a000c0010de511d6000847490270004409420f8002083a46ec00111b9078600081e09037000440d473980021ce20e0c0010381235e00088d68c9f0004327475780021d5a3acc0010eb11916000864488d700042354535800214d21f2c00107c911ee000847a899b0004266435980020d624a3c0011d09))) (q (ReplayFast.packedGroup 6 0x141e1908e1a86f3012473c81cf0f5213241bc855701de0d2c6d48e570afe15dc2df43798f1e1ecc3d6837910150fe607184b48747132436a8a2b0eee1da4380876683b70a4c27140e59cf2249453f89fb12d62a0c2c18b9a81c701242e880e30c0e0c1c11b86590c7e0844110821f023a26bc06480cd0af6065c072892109da254a072c0e5121e10842b88ba70be6189a072c4ed0c99038e071826701c6084410f81db005a012407283a306921a0c05488650ed50e8e0168211043e15ec02485070f520e8a072c0e30422087c0ed802d0af6012407283f906921ad4054876b0cf2191441843f98092038c1108211043e03943f885d109160fe42da85e10ab617cc3088571124a1f3c4ff82488bc3178425d43f98916038c19280490442084410f80e50fe2076c2bd82030ba20fe437781e90aba2492377c843094b1c2440843f98ba20fe437740e58a0e076a071c0490ba209f413d8b55025e171c2e085bb061207f407283a30f82192c5b680e31c321694332828f094a092c50947c1839e1ea23bdc5c707ba0ada1d1c4c9056e191409c84e5101d0a462648e790f1e1dec40688010f8207741d140e584f61f443258b6d0b8217442e385bb03fa02dc2d6804901c6180c0728e1900da199443d86170521203e1a88e508fa309f402481cf0fa21fc62d2820b0f8d1f4613e827b09160c243e8826f0fe2091c066824912491fc61af89248fa30124245892511e209240668a108f9f110c22c89248f9b17443258b6d01c602e4156479f8b4a082c3cf47b184ce20e2291c9f913e6248c2914017802e053a3cec61702111e2e1b487450f390976016814f0ffe12ec3d4825c85ef032405b82f6832f065c17247798cae0b923b5c4c903361b54515876b1ce61de2205cc9f0816392a3c4c2f710e91e0640587f90f6620243ec8b4b0f1d0b5e2c282d700610dd65a1852506ea1c241eb8ad28eff2d0c1b14751860e0b94348817a885f10bc54d474f870a1eb2387c4e50e1d194e32982da8e1f16a471d47038fe22b143a88abc8ddf06142e446d58efe1e043c589930f11192e4dd807b008e09f2156c5430559166653d86dd1501154e3958291112114ee4e5897115461c04450415982b235421d6c3ad119d14a64ce89e716361bbc46343ad875a269228aca1f15a1138e1e983d51139123e56783d115450fa61e983d515110eb64f48b2886c7217458689eb0daa269a1b0c9cf13550d7e2a6826e86af14544d542f58b3a25a2154c7b11bcd097e5c984bd14620c0a117ce4302eb32742058e48819f0fa424f84a910910126067835f009209f412f83a6819f0d7c02480cf024204a417a807a8093033c0ba8049045e188c1b0836306ae0aa425a4357876e23fc34d422f809208bc154c363101d08be06780490c460d840ba84b50c460d8c096829f0b822cf434d8a390552274a024c17506be203c2598049097505d61d6817483570edc09688b682eb0d5c067835f02ea06ac29683db091e22020d5c175019e06ac1af855b07561c3c38188930356259c3d48e79101620245af87e682eb033c0d5822f0ffe0d5c143864b0a5a3a743a7814f033e0e6c6e98ca91ace00e40ba8db288e3053c3d4428792e60f9a100c5d1023204a4191890912de03341438200835704840d5435786ae0d7c06788330c4a265a1fbc853124d0d5e067883306c20c6c1af8e34819f0d7c067419d96e2062c15c8e10819f067402480cf0a520bd617a83a685df099c11b42978a4a202212ec4e506a239a20fcc87d1c69033e0ce81f9052e0d5c3a7827b04fa09742e08309025e154c0ed80cf07b20f742b840cf86ae0fdc13782ef0a76250414b81f906ae1d3c12e819d04fa04bc13d830903b611c41fb826f05de14ec06782350c4a171c15b84ab0b8a16ec2a8855b0006013c28240cf8c4a138c21180ce8a770fdc1ab826f05de067413d81f904fa04bc2e382b7092a1d3c12e830903b608dc14485c507360f2c29d88d90be2208a28ac86113e21b5458a43f7852e189477243af9ac222b463b43ab8486145212ec67b04b90d5e1d78297833a0d5c13d830904fa04bc0fc874f046e09740ed828900921c3c14b848b07b2166405487ff1cf222fc14782550e8a1ea41d5429786ae1f4414b819c86af0fdc1ab87ce80cf019c3e643f79cf21f441b58a5f033a01243e8836b0ffe39e41fb49df846a00244bd41f9833a01240fc47d1833a01241ab84ba8e5727b439541db8a6a076a1b5c62306d50fde1cd83f710451f3e110855a8f97214c3e8479f8f9e1f2c2be879e93af2494448899119da21c66e082931be11ec6643840f1bc11e7e3d888710f3d274e1b183a880ab01541f643ab8caa1eb21b0c36107551a2634489911c3a356c19a8dda92a32b641e88aaa922b245464340a58ada02920cec39b063206744a849cf90c227c459d8b14938b120c56c49519cf225424dbc02d003604ca4cfc4db04f91a1e2b583db0d0d067673c819c8a2b0c142f28342814b09f409282370ba202d428a82af014a02e42a1497b8a9225be2ae8e8f121124fe4b78a6e922b24546f2406780ce1f3a456c40b1ac50fde0ce835706be0fda3f4c571183e110a294c9bb00f604bc13e44718c4a3ae21fbc7e90c4a22b471a87e90c4a061459e804903f217442948925046a11c4221857107ee08847618555090e08dc2dd89bd03fa) (q (ReplayFast.packedGroup 6 0x14a450584f483b7000c13a8049034e155c0ed82030422087c070c02501c108a64c8872b1cb10386384881101c1076e13a80490006040c0d38557092a09f413d8107022e049417c830905ae06042608a2d14a5060611481810de611943cd41a784ea1564081804907ce076c101865f064a155c077814b034e0eb429489b10a7604141bc41a7834e0d665a18598834f1484384850d10be2c741c381a715510c9613a849503b6080c2ac810300920d841928359075a1b74579435981de0d841ac83798e56394a1b0c5a510860d66290850d0a4a13041f141db84ea156408183e70092000c2e8827d04f604942e385c105f216ec05481fd06b2155c077814b06f2076c1d685291b8a393c67a8df7052616820edc1db06c220841c3822903fe135c4ea437981de1cac4488dc91bf60a4c67d436183b6125c1f48e4283b7371c67b8df903b639121acc27504f617042ac85d10bf61a820a5c14b0b490c962ab827481c314842cf80e080f301e428f81010dba1c0c3768798860339e414a8a2f173626a20d2c9eb134e2cac18081a4804b0b5c2c280250eb109d602482750442259c081821f0422080c0018e7906420a241928359053e045c16b877f06c10d6619082f906160d64072432587ce390c6fb895105de0c94455435f85de2be2192c3d107aa2a9a177c3d307aa2a4213ac2ef04f60c2417c800304fa049408b8103009239e4190835f05120c9416b85550d0e0d8414a80ef0eb237ec37582750e250d7e024832112ce0a24072832506b30b5c1b08b5f06c50c960548dc51c9e33d46fb829309310bfe3808b2a85df040c25941a593d607fc46840e581ca22c2081c0490006049c3b6829f0422171c18582ef10c60c8420c87e106920bfc5e581030b5213946c38d3919f2069442842ff869220c4211858c85df000c093866d112d078e0f1861a8567283470d41c990161ecc406871b0f1d038630e85210a16251a03cc5a30a1611fc381401d8bf2386a001c0030c9601e415980e10006192c00e8501017601e405b80b304ce09f413d82370b8e1dec29a8921039213ba00ec0030c9601e400e82b384ce267a099c72b1c3d007600182ef0039013e133827a803b012407084ab092a013c70c400381c2007440c8003060e196411b821f01c20074255813301f20b9212ec7ab0dba1e9a00ec0e1003a097428084dd1cf2202c40683a50f590976001801d060e1de43d44139907a038c43589fa803b12e400e896681c7214c4fd839312d5007600186590916249432c867b046e08444d783070c0e174412e855c800703840248003002a009405e80c101c60074099813909561884374413980060124071801d1622021c09c87a909921abc3548b470d7104e6001802901820054012804901c604cc1ff848b124a259a033c1390991000e03380e100060a7c2dd82b305db188413b400380ce000c02482ed0ab2155473c80ef06420a5418d8e5685db000c4db804900ce038402a82b30c42155c13b82510ba6104c26485a5069a127c48342b38092000c0338297863639e428341599c9a37e42af8e5681cb2b640ff89d880cf000c033837b0432136c00d84f7009212e42ab81cf04a224943cf40c39cf20c82033c049092a000c07085d100ce09f414f82030442087c2e0830b01ca18840a785570d6a13243cf8159052e030c1e680130a4a10fc5158772852f18841594159979605642b8868e82b3040c3f68a2b09821dba033c0e50aae073c2ac804902b21694105806682b303940e78559092a000c0ac85590092125442184c1120d056610587ed09821f6a0a5c8431022142c28f863507aa271c4b6838d13f9039600184b8809f17c4190400381c2000c10c804f01e6039209cc3210baa12a42f540f38c42244a072c003009e0dec34e85c7056e28943d4877b079a39e4420404f8006038402484ab06f6073c73c832104161fd2001c003112e0384001811d01ca0adc02780f3039228943d488191cf21e02079c3dd0c8d03962e3894c809f0f64079400381c2012424a84ab000609f414f866f0406088418583cd029e17c41908159052d000e070848b090e04bc08e84ab0092052c11080030aaa193c164827b0c1a14d4027813907820392027c505009e1c1a159c68b1249052e070848b090e0474255896702960c941ac85d1124a0f041e280090b9209762a485e6829703842558967091604bc13d85350ab639e449283c106be308c3f48445085d038602480e1016619ec32580e3003a2c4406080bd09d6052c10587250dfe1c2c386414b8d5a1aec35789930d71038e5888085010e1ad42648a2b0d5103860248e7901c61a7410c837b0b760c2418380e109b601340a5857f04ee0bfc3068a44829712d4070c0e30d3a170410c85c7060e16ec3e6830906f604bc4d7814b0ef624840e4825d0aae09dc306802705da038414582b28393303409c414b81c60dec34e8309135e170410c85c7060e16ec3e680490616122c0a787f1124a0f0409c84e502960d442648e5082970dec24584bb0d3a0c1c024830b029e1fc449285c10432052c2ab85fb049224b44c4414b924a0f0409c84e50e4a14643d7826f05b21672071c0e302960c1c4cd414b81c60fe41bc827d053e099c10f830b0b8e0124130824f08e2052c1a5878a8297195c0e4814b05b602dc05183a286f3216c1bc457f8bf2) (ReplayFast.packedGroup 6 0x155c12440e1800600741dc869b0786022c0248e7906420454093408b81160f042a740b593d6269c17f88d0803b038400e404f894e187a00ec049009e002405a8627167a39e41538321003a10fc001804f166a153c0dc802d077a045475f401d8006007434f81210b8e171435f83cb0a9d0076001869b096e0072027c0b50006022c2a78e79084200b407782a702a6155c02483210c4e013c59e41539d7e2112027c5c1009e07a208ac2cd05aa118c0e940b5816a03862ab80ee81470a1c05140b58006038421282670242238c05a83e71d5e1a440bb40e58e8a0acc12e40e1800612ec4b985f9009203160618e4e816b259c133892481471ec44b3402b809220e45b6826b04b6099c1b48745051e21b2012c8e9072e092c4d94003804a19ec00183e5005a03140a9802b046e099c0bd4091995a1034732402b812200ac05a80250cf6000c1f2802d060e03140cb8473059a137432c810712523aa449e8607043e12542588e790c7e02e40518443079a13544e285d30c32120c17440c58006009449e80c90c7d00ae05a80250cf6000c1f28237127a0384062802a81c300b4183819708e60b3427680cd0c7d031601280031d5203142fa84b2818b009433d800307ca24f404880b5060e196476786070ba2105422140b58122009433d800307ca00b449e8307084218fc0648196812302d40488025060e181c2e8867b00060f942ae802d0a9203842f3862104920314270819681c312c42f340c5822a1402048c003004a24a475483e7016a08dc101804904ce02442588557107203cc0ba80a594e629dc4b2800d13f10246012823704ce000c4948ea907ce24f410f82030cf60f94016802f0cb20c1c02485d10ab603140528853113620f452189fb01222a12062c107092a0f9c07089250caa29e4062848281c30f9c4928a511cea257a05ac003004a02d407280e082eb060429240e5809208dc494867b07ca0c1c30385d104ce03942ae85f50492032c20d40e59d520f9c32c8107046e080c072883901e605d42d1848114ae060638483d70f3105d6291852114e629dc006896481e7292c52789f5001a257a072cea90cb2041c11b8203092a0f9c072892508fe168c2908a5681cb0f9c49289f510760b0452440e18092000c0128929127a189c30385d10d4102d62ab80250cf6000c1f28929043e00b401782371d520c1c2e883e70966199c01a80a584ce277c41c403587ce0fda015c2670ea1009600180e1004a087c10c80b50ada060434e83090b7617042e38a3d0149009600180e104321db434e83090092087c01580f3006a00940f180ef0526039409980490d3a039407783090432393c0ba826b03120a2c06480cd09ce1be437189db1c3d05d607286f909ca106c065824902ea39445ae8a0a855f0f540ed429381c21a7401580350b8217ec49641e38aae00aa0edc84316ae204201ac00301c20864015869d06120dec10f8035122618340c0828b0172032406688fd0e6900d6024800301c208643b6837b0d3a00ac079855701ca0f9c18583090b8e05cc0ed817302da041c14682350492033405d824711fa09bc16c849501ca0f9c0aa8831032a00d40f1868905e9078e07280ef03c6394a01acc9919e2277401a41e383c6123c2bb851483c7039403c41db81de08bc1bc40f3896203ca08bc5fb1679039642189070b4a1764408402b8006038410c876d0d3a1704072892d043e23240158585009239e41b1832106f6041c4b381db06ae387c17483d5022d076e73c8321034f15cc0f14181916a0aba093c4b30cce13942d48e548207210c48381a71711039600180e104321db40248e7906420f9c4b3835f1c8503860018049043e049c73c80e10ab20884343832104f600ac17c875d0e2607fc37540e180060384081804901ca060425880f30406076c13ac98d110e0ad43f241db894a06965a185250a4216641ea850b15a5060602481da81cb155c02480031cf2038419081a5020639e4190896701ca080c5a18b0281cb09f413d810705f20c9407241278006012410f80a9024e1564110827b061239e414483210aaa03bc14a8cfb1bf6372414988d2824f000c07081270302188425882770ba60124421861d09ba1b92108c6210a0506060248127108639e40d24127800603840818049024e06040ed80f304060dd20edce79052a0c847628300834f0c8424e89068303000c07081030092155c73c832112ce0bbc5db827d04f6041c17c88dd01c9049e00180e1020612c44b38e7905de04965ae8b02820712b4081411797ee1202081c127112d038602482750ab2155c070884303b6040c13a855901c20eb402488430006087c0d381250aae03bc08b82110cbe009429489b1092e395c27a84df11bd045e2e8827d04f6041c08b85c70b8216ec18482d703fa14a42cb89b117ca237a070c2750006087c02481a70aae03bc07085a50e5606041018358830330fc2e8827d04f622446e481170b8e16ec18482d703fa24fc18f8dfa81c3000c10f8103009209d40d385570302080c10880e0830309f413d8107022e0be418482d703020c961ea88dc843f087c4e441db94e6278453a412584ea15640ed83ad0006069c2ab80ef092a0494108821f0cbe0094192412584ea15640ed83ad0006069c2ab80ef092a174413e827b022e04942e385c10b760c2416b81fd064b)))) (q (q (ReplayFast.packedGroup 6 0x19e30388390a8215240338a0701f6183402684ff05ca02b4221407990a60a6c2f8406794c220e200bc00306ce156c001826d002d00d633d89af142900a6001867b12ba19d41838b550ba201e411f8066802f000c1b380490c4e0d942e8826904ca096400b8029006a100c31385d10a6200a401a88c50cea1a8c1838627118a022c4db85f9097a07bc172899901f2013405a825719ee377c7038dc7050a00140f38bd3033902d61728627118a038c12b8285019203340cb88390886134c20040358bf212f406240298c4e174401a88c510de25cc4128028806b14c431385d1063200d430383070cea19045aa84bb0ffe019c244843f0a7e00fa033c607056e1a4c2dc819701960a9c3fe40358c4e00d449680c303d100d625d8e79052200ac1908a3106061ffc0e78962805300ac12f401780060d9c1b280170bf212f41f380350be20d7c72e4027804e393a00bc0170006099412c82690a620d9c024862706ca174418c80290c0e19ec18382230f7614fc25d87ff007e184415282568053259c03384bb0ffe393a00bc00300920d9c1b28017097625ca00bc6270ba215c45d38b651cf2259c1ab802916ba0f4c00b403f9ba6383c6f381e7033a19cc19b8cfd007e03d2052c64d06a1028e3e287c30f91022e4db805480f304bc3ab404f80f2013c20540799c8232642068e44805739e405f80c1005501b625c831b1c9d013e20784091935009e0368907004e040a014cb2d11a239cc5144027821a132200ec1f505d620dc2c64017804e2732001c01700520c1c11b865900061a7c3bc801d020e088434e89590c0e1744172863f109e063405c80cd0c96156c310801309de15c4281893b092a1fb40778109005a28b446f40458f3a1c92014c049004a386200bc0030aae005c1838959046e196434f8555039e39e44278267063612e43d488090fce1fe439187ca802f000c014829f025a1a7413d85550d3e005c024855704ce093c18d84b90e8a39e419082b30f5900a600185550aae259c02280290a9e005405980c1076e192c1ff84b907da20e2015c59100550116090817f084900a62ab830b0092000c0a78029077215342a2869b063612e43a28e79064226ac34289ac80530c2c0a7801b0052155c2aa85c50b76000c022837b04fa099c12788951cf2180c3c68813063612e43a2874e808b000c2ab8049025a12e414b401d803a000c183869d00450076001801d01c100ae044875d0dd61c4c3b183210e35009e501897711460514555401d804e000c0178079008a012401583db04ea00740138003005601140d583cd0146387c395802d0a4a130410181528057000c013802f003a01e4022804901ae156413a80a31c2a00ac1e1800301160074022869b01461314166804f07aa08a2027c04f005b252c53e402b80061a6c0518045005a00ac08a827b0d3e099c127814f096a0d2c072402b8006011401380a3005e01e44738421003a000c27282290d3608bc133827d084a073c25a834b0055028e02280491cf20c842ac80a3079a076a051c049000639e419085a50ab2210c022869b055e241a03cc2191481011601385550006012400e8e790aae259c190804501160ee4267869b0cce12cc47380b502b239141ea8ad8808b012400180271cf2155c19080450356199c2598e4e808b155c28b801b005200bc34d8045079611d409340458aae108409340278006007402283b90d36028c02483c3005e035c2ac80a50296009c045816b04320dec2ac869b096a244c3068a4703660b5408b8e531c9e237c03c80f3093e142208bca6b14ea28ec53b843314c503ce3fb8b25164e18c458c4079959a15f456840278092000c02283c307721a6c00e808b0146035c2ac80a502d60dec083814b0012086434e85bb0f9a0a340178079122618340138a4704aa0a840d982d502660ee472982a901e60f545af8df516ae0afa079c3870b061c0a03cc14b092a13141668078814b000c02283b90d36028c0178289022e0124001801d01ae156434d814b01e6080c1ba8175014903ce34d827b05f20de40798175875a14a47278497136103ce0798e42822f000c00e804501160ee434d80a301ae15642b88009022d03ce1ea89c707a6138c0ff8a8c814701242ab866709660312022c0450012007400185d10146035c2ac80f307ce0a1c09685fb06f61a82079c003003a028c06b8559008a012434d811504f603cc1018267107216940bd41158b8e132a079c003003a028c06b869b0ab201240a58379022a08ba06bc0491cf20c842ad829501ae238c25e85f91cad028e2ab8517014615541f38175049e11da022c01d02ee155c00183bb0d360f1c02480450d3a08640b585c10b761f341a584b5107216943958e56808b00740bb85570ab2000c1dd869b082200bc024828903020114079822f04ce09f42128153039e00aa079c72b01e6029476f8e4707ae28fa022c0030d36012433285a5107209ac133804502a60a3a0c0c1770ab215c4017855700060eec34d80490ba217ec34784270296045406680bb045e1e24101817b834a02920bbc3bb0792000c00e80491cf20c8405182951ca505d60518551050e16ec34f84ba82a710941a541158006099c49b40a38d3615544b380a3112a1544212825b097a20e2051c5bb04f612cc051401d80060074070cb350a9d007600e80e108c2) (q (ReplayFast.packedGroup 6 0x236c02689250aa5048618e80f3923a14ac1ca40d39cf203cc069855906aa12ec02cc7ff1c69000602c8000823f0014118411d9bb6370471f8e2d07223892080cef5020104666ac8c9306620e14698813f01ce2792079c11f01e61ffc25d855b06aa090c6ec85e50146268c298839b0662386c22383a7111a03fc17886610cee36041968dee822f04442be8796822b050c3cb410589ca03bc39589911c7d040e03d806f137d040627286b506a232546cf8d83083a34ca07ac92511221cac4c8887119dd03ce1aa837c81cb068c6bc81a3161e3452071c3e715d22ac452b810515290386262845904a20f0c16640d788b206ec22040c98bc60322069c5590aaa0a5421c861909ba1bda067c1d9109503263108452818b13043da40c3903a0d22059c315042502762f183fc80d703fc03580b2809f19e42368651023600c4210804f05aa027422140c187aa240a03cc07908d60f8409582c2816b0ff41e7408f800602d4080808f0a1616bc2908431112202fe10382e111d502d600180b48173165446640b586ea2d7405a408f8a3a1e641eb808e816b247410388ba816711b4329405380a608aa04fc09f0001008613f8020815b17042d98e7e81470c3c11e8342813b10fc60c409b81b6324204bc94108d102462da85aa811f0f4c525408b8faa1f7c1e887c881131f4c051400b866a002a03cc46f124101d6001842880170b14005406d85be0f3c5d4406b83aa0cba034c0d30a65019e0f38005003d009e20a81f70ac1000e01380670756000a033c00300ce178c18283670686093c1a94067800622642ad404f88ea108416a81b3088900fe1268342806b02cc03d402b8b860d143098f9b05b500a62cd85f0804f0d3c0014017981a288a001c01700060d9c0248e79004e28d44d682951735009e024802700060d9c73c83210055009e0248e7900060d9c00b8295004e0c1c01a80290726095c4d48271037d00d6001804906ce00ae00b86dd0601009e0248e7900060d9c5198017145e1444183825704e2083200bc55500060d9c00b855a803b03341234017800609b400b8027003a086401583030b7619d4001804906ce39e419085c50d7e09640de809b00d6069c2a8402b804e086400b801d000604b452a83e6804f005c00e800306ca0d9c024826904ca096401386bf0cea0c0c2dd85c5005628dc0de805113c601ac3018550805739e4190806c804f1744191812d00aa0f9c1de83bb001214fc25c831b039e39e401388e7064205642c788d4804f39e4034802b1011005e024800306ce005c10c80270cea259c00e828d042e14c418c826904b2209473c8034804f00740248003002e39e410c828d042e14c41b3831904d20964412802712ce00d6190835f1932370c6ee8e050c2a079c15c8096804f000c00e8017043209a44128e7906ce04640948323042e0d942e886070cf6206c45784b912f620e453c8a8314a22eec5214017803a005c0138049042e000c1b2836704ca174433a83030b8e17042dd81fd1cf20c844b386bf045e15140e48035013a14d41e084b9087500d6190896706be00fa013c01d000601241b38217002e0d9412c80268057023c4348b2d14520b84468402786460c9c73c85d1004e259c015832103d2206c11785490401009e73c8607009e009c41c8501150a25ac54184dd0749009e73c8495011e234401a8026809f15242ae84b9011500d65148393134d00a651983931355009e596895514510076001836700921744134826504b2009c0148675006a013c19081e9108e121400e85730a7e0a9c30183090b5a0b4c0338629044a1b7c5158357105e2174413881480cf19d41a48089106900764238067090a19d441587bd003a065433a8321060616ec2e2855100d60144515885080cf19d41a4808907c211ea027c66d004d00fe69a8c9902c6368a01ac00306ce0d9425c80268053009c001826500920d9c1b283230972122c01489671cf20c840f4822f0a821524393402980060d94013804906ce099412c84b9039e121c245811d025e0c8c303867b03c21c9c2a48e79005202b401f88af006a0f2c208822f04ae09c448a83af066a26ac2b389ac807f39e40e7848b122a0ebc1178335105221e44d3888512ed00a6298800304d2099412c802706ce0d9425c848b0646181c097811d0cf607843938549005206242b782710882104473c8b050ace2c0a014ce790916297c73c8373039e24541d7822f066a01d441489ad10f21eb40ec8146804f000c132804906ce0d9401488bd0cea009a014c00304ca09a400b836506ce012419180670052259c03c8e79064200fc017848d009e022e1ff845f0a0100fe024802900060d9c1b2801704ca0964191826900ce01e473c832103d22d544b3812f0a62174418c897b009e122429f803e80f3259c0978b550ba239e4190808903c207a404584890a7e17242a480791c9d022e349804f1d3210ea044c089031200aa01fc079007e379c6e98e0f13de079c0ce828d0ce63d7472783370d0218540c18c82807f01e401f40298092000c1b38365002e019c73c8029079a049457c407981222c142bb8b0280cf019c013c9670636009a033c3230ba2181c03c80ad00ce0d7c0458107107215042a485c908ce397406780b510121f9c5f387d880cf01e4056808b00cd02d624f8987132a283a056c1390f95) (ReplayFast.packedGroup 6 0x29c0468a08814f0e6c05881b1015a2b1400180a7121902c62ab81b0811b2b24311808d06da1d22056c5591585029e5648a09014e25f413189d1061a02b2053c82d041208141038b570a161cc439982fb0bbe016c36383b501d6004433e80b113a20e34227839f07420cec17181a1014d02c616e83731efe1f5c56340ad8ad22b1a054c3fb057619fa04cc4090069025e07b806a8123037c0dc408f82da1012046c5571589021e04382cf012d021e41281f30561014e2b685cd0142014c73f85b1015a02442de80f1043a0232029c08f01661824338898301f2021c05085cd0132014c1ed80b1099e243c1c18b7712850266338898301f2021c05a80990c9e02a205ac8250596260c0598609014215b42e681930a86134c22240b39306021c10e88250166063c234841f05e502ce0478983010e19c407c85b70cc60874054c65d07b600c413f8ebf16ee11a204fc60716ee3b0204ec61709f1023e10e892a811b1734164860b0b9101e629683e680d7122c3604065890a0fb202cc4bf09c900d602c803514b201942eb8a5e80cb01942ac8a5680cb00d452c843500d627040328a5d071e03b2032c035086a27dc032803514b2188c384820706da18cc448406b94b624e403589f71cf2159452f406b94b600d452c8583086a01ac5cc896080d700d44608a5880cb17b452f4059800623ea01ac557129d005600a803480a7089c10a8030809f14e422a8278809b018c041844d1e7100ae01581bc809717bc3be804b09420594638404b8efa13ec63440458f460e4c3dc40298f6e1faa00dc24904a202ec44440198bc60bb200bc0290001003e15c811e80030064000855700b1000600c8001001e156c00c8001013a006c09a801716da00ae14087e2802f005c00d834b1c5619a471183b31bb20cc41a6829d0a25006e2f180b5056e006c1a1830d005601145b68103037202dc4a140458202041200dc81d026213341a3400f80361ffc007870e8037027416f8045069634c408b8512803312ec2ab80010976006402588f9008e006a025c0190976178c000804b01aa011c40e8956809712ec25a809d0546012c00dc07b016e02ca00cc0010976005c25a801b008a245c0158018808b06dc1a0401b81a6000425d80170bc612d4015801b122e2074022804d041e0ca41a3404d89ca09bc0798925132204743928e8901961012022c5e30146014c13782f7016500ae03583408037034c00d40178492032c059400f8d0634c43b88ab88003003c02780d30482090c2ad800104b60954127802b002e067c2f185cb047a04ac2bd804500d6038409182ad036603bc11289250e56325c7018e1f1b420424713803b0b0d011611e80d30486156c000825b04aa093c0158017023604ac01885cb09ca03cc02680ef020a249419f8045041501362f185cb122e105419e87a8802f06dc00b402b849e095412d82430ab6178c2e5823d009a04d440e8251181224943e3801908da0194015851b17f500ae40e8c09026a1a4c035846d124a041c2f185cb0056172410582f90d7a24141c7831d11d501962368126809b0134027c4b5069638d2026c01b00d6005a000c23d0486095412788250002019409a856f0ab6178c2e58449009a15ec0274065826a156c2f185cb07c203f4027c1270261000612a824f104a096c1468243000212d41a58d9d1a62270c6df8c931c021e5c088804301b601cc31e86dc8003093c12d823d009e027c000404f8486095412788250186156c2f185cb047a0f842bd81270061006e2728d9b1a5e38dc29583510f6e26e2007c01b01a6090c00784b5011e038a00dc2430ab6178c11e80d304b60954127800f096a0d2c13b8dbf1c02183400d80d7009e2e7c334834d112215d40e8873905cd013e0db8d590232070c6ce401b826a270c6988d9d0b7e1e543b280bf05c2031200bcd2f0662366c35a8c911bfe36f46ab80e703860502007c25b047a005c236857b001e04ac07981b70d69003e23685cf0486156c2f185c711ea11bc127825b048208f4069801b00f20a0c007401b847a15ec121855b04b60f8423685cf0bc6171c47a8019924a041200bc0170046013c121855b17f6093c12a825b047a073428d801900ca006c35a80a9011901e6272807901e60c3460486b501fe0b92079c4e506a238da032c30d01fe0e2a027c0230486156c5fd823d0186146a00bc2430ab6093c12a825b048208f4141804f002e15c403280f3024203d4349412180d6089448b81b30f520232079c0f50d05019612185cf0ab6178c00b812701de090411e828304b613940828065020e04ac0188101124a11642ae865b01e504060dd891703f101962e7855b0ae22ebc16f4017848208f414182430ab6178c127825504b6173c0698571024e019400b80f58bf62e9a032c4e5001e066c22c824904a20cfc065881d1bfe366c080839d00c902363c38dff011a33a2007c4e5001e20740bc8c0913ad003e272800f00f324944c88e36801f0f3441589ef0336003c6cd84a316ae207a027c241047a0a0c121855b0bc6093c12d85cf024a194403c85fb024e00c446b83d9009e041c1ec80ef0bc6173c27281050252172417c80f50c8210f409040f587b21394077844308b203d2094c1871249049e1888ea4824b090411e82830486156c2f1825504b6173c06182510a3603bc2e484cd07c2))) (q (ReplayFast.packedGroup 6 0x3f624f803481f70b542b140f58326158a02ac3bd00a9021e2f180868113147404440c18182044a079c4fd0ac5014e73c8b04807f00fc02940ed88da158a075c607061a0282071c2cd0ac50386197856280ab122402a40d7907200d2007c6c7001d03563b98b570ee901d650d80750aae050c00b40759cf2287202dc05b00e9032602d8804818f016c06b402780b6009a060c05b0a8d02fe02d88f4816b016c49d40b380b62312055c05b1cfd02a602d80fa8147016c15540a180b6172204fc36d06f90276492803480bf0f5401a40218042017a048c09d0741020e201805b985e09b401a8b4f013e024402d85cd0b9622cc5ff80a1114e31542ad8531185e09940418be9173a227c783863703ae05745e840a18142311c2068c550146099461740a38b9a172c2ad853101222ffc02d88b3013e173c5f4889f1e0e18dc0eb8155097102862e685cf07ce02445ff809f0c1e0ee420b890111862da45f485310f05027e02d8c208123096461740838b96173c0b884b880b709a4617403f8b0600fa029cb250aee2c9a01fc57d165100862ed850b00b62e6c36383930b4e0e845fe80eb0b1616240ab805280130034004401981aa35aa00bc091014202440418017156600643f7813d15d6008401a401981060d6c00b8ab30006246c2978aeb003202cc01a40178106005c57e813d15d6027c50b803f109a0774756809d813a165a01fc017018e2dfc57d40178106178c001851d01521d041ad80c90146005c303860b0b8200fc0c28b6d148d017e5cd871508ae0e4c17d839f0742101c19c80dd038e017a041c09f142e263c1c9800312360e7c1d080dd010502a607088b9015220fc57940a98ab2024204fc091013e02862ac8af2813f000c48d809f107e22e204fc565012339e457f408786ba0522004c009017d020e00480b481030024054404f8012013a03fc0090d1901f60048ef880bf00245ca4053801202aa024c00900bd00be00483808057002479c401180120042011c8f707a60302010c4970981004e1fa8034801339e4015800900261b6c3a3807d0102000c37883ef0091002600980210012000c36b40098042004c0048023035a1b82011c02100261b9c0108009002601fc03e802f0d560764011402f8042004c3a3813d0db2155c006873e8047042c0d4402180421d1c03e808105320fbc017402180060a6437d40098056002436480130d860a6436940138e8e002408080130042008c02984d101221d2a029c63b035a1b2a011c0210eaa008c3a380530012040404180810c5e0ccc3a940538c421d32011c009111d0086015871d09a21c7a009c02b01060204009871d0ace1c7a009c747001204042b780130042134436881ad0e95008645480098e8e00ac004802100461c14076807f01020dfa010c0210142014c03e808301e5014e01080a100a601f404080ed19c5014e010805308ba027c04380a100fe01f45d9408780a61392010c0e3130600840c880a101c62e5c73e87fa80a70284397800301c6021c0508052810f01fc040871105fa2472029c08700a6020c03e808101da33ec2bb862f0ea503ce67980ed8e2e0e3c38240a18142038e31d808301021362004c0e30012024204fcb7717423afa004c08300fa020430386050a7a00245b0809f16cd002629e823b0c0a181c050887f05160024066842681c718840418081012214f41398c1108b61412048c00301e901262ac8718805f15643a9402b81221d1c01784b109560124071802b0106020407a86070c0a14f40f581ed013f2e8404f40e381221d1c02480ed0202038c215869881c70404071802f009212c424a8625020624d407e80f2820701fc03e86490d8504062ff853c81fb172c249868f015a18b435b40f380fe01f432486ca81db02443a3802f096212ac024807f00fa1bd407986b281c700bc02484ab096201fc03e80e30dea1acc07680f3981e1b32076c02f009212ac258828d01f9038e146802f009212ac25885cb01c603b421586c509d200ac07940ed805e12c402480e3051a12ac07680fd0d4d03b603e808107de03b207ec02b01e603d6249801281db00bc24a862d0b96189405680ec81e7020429e827303d503b639b873d0e5215ac34740e380fe01f432481af021a1e4a048c73b01221a5439b409181221d6c26887608123000c24986050d3101ee048807a807f00fc0c2406d84a601b2017c36d005d035e296895a805f038c01740778c6a00d2017c02f0006247a017c02f01c6156457b402f81c6035c759802f01da01dc43b40e38752038c2be874281e3398473585391bcd00be06b86c6803b0944124802f0039038e1b580e31d66035c363898e81db188c31940e386d60386001891a81af035c3118277020e16e41b580e105be2aca070c62304ee16ec083829f06d6035c48d810f06de1fba06bc62301ae09dc2dd8107053e16e416f862312161564558863305a2229206bc62304ee16ec083829f01ae037e0a1891e81af043c1b781430fe503566a485391ac501d602b807481a7043c5da40c580062442000c5e30bd20d6c2ac80010c1209da061c35b0006005a05fc39317fa0e8417180b4813f181404f4065877a019205ac2fb17361c54203833908ae071c5ca40b3892a1302058c791080e1e82056c6b107a200d204bc16d012d029e00188e480572db4015408d8362) (q (ReplayFast.packedGroup 6 0xde01b800080a70994000401b80360002028c259000100460088000809f0244000404d810621ca024c0010036035a01ec5831e8500a601a8029007a033a023c50b16ae0f3409d83f101ad011664e8e490206393a021c0a10ae600040088597003200d43f981df15dd006664080571b65005e00b80f102be0062014c09f005100fe04f87a4804b027c012403d813e1eda01dc5fd00a500e63108052806f17dc0294035813e01d2019c09f140900c604f8a00805f027c513402b813e1efa013c09f11dd007e04f88f2803b027c476401b8c02014a00ac09f1115002e000826d00a600043008053002634ac63680db00020d6c1b88d3b001634140b082591a4e079469b401384d20002005c09f1a760544690800b1a7a140469b84f3008900461b88052801f393c7078de71a7632a40198d66801705a40b38d208013059c63b4007813e10dc12240058012205a000c0531862000c0078005095e001c0058001002202742fd855900f20f7c3af80a3004d004613380068003001c37e8053002637fc01a80111bae0ae4003800f000a12bc0008557043609242628e21089638dc01d807f038e366a005c00704ce014c009800b000e003c00284af1862000c2fd85f50aae1564124809d00f2031c1ef89010ebe020c18b401384c2001a005c44b1bfe386401a80111bae0ae40308005001e000400a802f005618dc0058d5702de05b46488d2f10b2366a008c24f000f014c0078005095e155c2ac8007119606ec00d8e38800f014c00380110aae36f4648803903ce004c6cd401184d6004200dc01b1c4100460298005001e05bc6ab81731a5e039c6de80431b36070c0088e31000e079c0308dff057203742ab86cf1c5226f426282511c7211441d8807c80273244714800101b201cc31b8f07002500460078005046a38a46de800703ce08b4087801d1bfe09bc0b78d571b36070c06e804f00210076029809f001e001411a8e29095e00042ac826b1922027416383e719d210b40348533051a18dc05c8f07003e38e2003cdd704b6014c6de800f000a12bc0008c9100ba17d412a85570ab237fc04d850f0c6e18e41bb8f47003a38a404e819907ce0f7c216800719d2021402882c70062019471883b1077e11341c4803701de07c446c4037848203ac14580ef11b1007661889bd046a007405f8e391c6209040fd82bd0c56355c0e58e18800b014c2ab8053000a042c01b803d1c7206ec7108559003500f62308592806f0334124401b807e017c016400580a638d471481030132324471080050ab2096c13382c71b7a38c471a8103192209ac6ff8dd71b36037422681e70572018c70c801b0102007c2cb403581ba366a00dcf5d009a00560e28d9a800b38d40818c9104d633a46ff82671b7a096c6eb81e7000a004e00f801181de38e2007c00f1c6a043c0088e29020602646488e2116da01bc1358ce904b6099c2ca8dff1bae36f40338e388023043c008801b19210046087800f1c6a04040dd8e20801f014c0088013002a18842828035033e13c46cd800f1a5e0004001855903320f7c1f38f9b085a19c46ab8857038636f4057807119d22db4648403580a6004c0878621002a1414262800f11f2027200ac011001e34bc00080030471004e25a801180a6027c25580011b3600440cf8028802300446488d9b01b2003c697803708f200040098d7f01d22dea009c0011b36003c23c801119220364697803701fe016c6ab401180a6043c0098e2900c612ac0078d2f186200545b6826704d633a42ac825b1b7a37fc6cd803d0186375c04987dd03ce1e0c3218d57006a039c008404181560222009c053046a12ac00084c5014a38da007c053000630c40098e210bea003c00085590aae131422c8e37008212ac05240418112110c064854a801f041c00180010f2630c4009809d16da099c1358ce904b636f46ff800f1bad004e035891700a617d429380a88003366c0018001192205540b48163136a38d4697809701ee02747cd823501fe023c04580cb01c22e7c1ff400180a6000c05e810d1a5e011c0008155002612ac3f1813501f201ea009c05302aa02f40868d2f008e25246ff8b6d19d21cb40688d57000212d42458e210082155c12d82670036375c6de8e2903ce1e0c15c80050766004c0248232817b014c08c800302aa02f469780ff16da06d40888557022904660298155000230c425580150fba156406140bd880a02dc396400180a6000c6cd81551c6a057c0b28d571a5e10140e78819017a0002043c491010d042e0dd8854811b084402940098006002203bc09f140a00844c0807712d90026046800901230d6c029408d813e014c5028091011a242c004813d026a1f6c08581d91a35024604f8a0503ba024455b4009813e281455b89790012242a08bc05f16ad03ee2ac8052813f027c02940f581ea03ea089c4df0fd5043e2ab80528213398c73481031955038e02984ab014320640294087846a038a02dc0e716f5015e0818dac804f155c296835d030a178c02b85c30b8a009a02bc0570a5a093c043830f0382178c1ae81850b8e042402d40578a5a015c1ae81850bc6028402a806502f9014e02984c70e4104262b784448117042471840898112022a086cd5702ae366a084ce37098635fa082c0ed05bd038e07680e2806b0fcc01a4103881a00d2080c40f0069) (ReplayFast.packedGroup 5 0x603ec087800b0002001c01a8005009e0084004400b809e004400280010016200c35289a080170044002800100be002c06987a6801700d40108004801300244c0400780122b32000c00901f6013c002801b0076000400581ef000e00344d289850a16017c376853712ea02ac43b400d800e006c000800b03de00ec07d8005001a003c0178bc701560052006c009000a0034003800b01f6004c56880ad1549004e00480070a16003c01986ed0061003e01e8b9a801b0034003c013000e003a009c009000e006c000800b03de00ec07d804f0022001405887df040e2d5c0208784800f00140098017001200cc07d804f0a6201dc003401780160e64002401380360004023803d01f600ec01a832b009e098c5cd804d1289002e00580fd001a002c07e800f81f6013c0088117007e1b72006c0fb009e004400280190f55002e004804f0a6200cc0058985005a2e6a005c0090066000400d80fb009e011c003c00d12fd001608780df00120014062801101fa1e4a002c01b003a0014027810f0026001c703800b001e219c1708932801f00140278007001d002e002804f000e014400d8ddf00a6371c0f380131c0e0ae40008c9f03de043c01b828d0c2a19ac783818b007a395c0608044800b043c07d804f003a00144708057001a24ba002c10f009e001400f800b002d0016004803b00be008c05a8004803f002402980510026000407d801d0076006c00f83e7016a11f4002401f9c16328c6f18dcd05c20ae40f386150cd63c1c5ab818a803b007448c8039003e006c087802706262e2a00ec00901f60074019805f001200cc0088793093603ec23e801c8033201c010802a802f24cc007c03d1d89002e0538393003d002600880e30012006c087810b000200a400c400981c6002400d810f021603ec0008025007602cc0248c0b00aa002c02c80f480170094000801b021e042c07180190022013c512805101e6042402180170225002600d8105001602dc05d80090af20232004c01b020a02ec05b8011009e289402880130002160400480010036043c08581090022044a005c01b05be11bc16180fb004a00ec025805b01660faa004c00b001e056c004404b8096016e00d80a08097006c082810f021600440278a250002000c025805b00da044c084405b8022006c0278a250002012c16183cd021e042c07d80250076016c041809501aa2e3c4418103026d016e1e6862901ca0352012c04f0036017402d84f1004a018402c814c80c3021c000804480bb016c27882b701da0164012814c80b70094071898b0bba2bbc34b8aec80af03ec498400184da000201dc03b0001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24454 : (runProg 6 (evenMask 217) (s24454,get4 s24454 0) p24454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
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
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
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
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h43 h46 h54 h58 h61 h63 h64 h80 h84 h94 h95 h100 h104 h107 h110 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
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
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s24454 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4887,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z859,(R Z5605 u120 120),Z859,Z859⟩,⟨(R Z1814 u100 100),(R (R Z6432 u40 40) u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z3117 116),(R Z7693 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z5237,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1060,(R (R (R Z5702 u100 100) u117 117) u120 120),Z1060,Z1060⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z6788 u40 40) u80 80) u104 104),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3547⟩,⟨⟨(R u65 Z427 65),(R Z5361 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),(R (R (R (R Z5811 u43 43) u107 107) u117 117) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2502 u80 80) u104 104) u110 110),(R Z7043 u28 28),(R (R (R Z2502 u80 80) u104 104) u110 110),(R (R (R Z2502 u80 80) u104 104) u110 110)⟩,(R (R Z4336 u43 43) u107 107)⟩,⟨⟨Z609,Z5468,Z609,Z609⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6148,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u63 Z2833 63),(R Z7358 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z4770⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4953,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z905 84),Z5632,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1902,(R (R Z6514 u40 40) u104 104),Z1902,Z1902⟩,⟨(R u126 Z3302 126),(R (R (R Z7743 u28 28) u40 40) u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z293,Z5262,Z293,Z293⟩,⟨Z1105,Z5738,Z1105,Z1105⟩,⟨Z2258,(R (R Z6858 u40 40) u104 104),Z2258,Z2258⟩,Z3895⟩,⟨⟨Z478,(R (R Z5388 u43 43) u107 107),Z478,Z478⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5848 u117 117),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R Z7077 u40 40) u80 80) u104 104),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,Z4462⟩,⟨⟨Z653,Z5494,Z653,Z653⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6224,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2940 57),(R (R Z7452 u28 28) u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4803⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5015,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z948 84),(R (R Z5660 u100 100) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R Z6610 u40 40) u104 104),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3373,(R Z7769 u95 95),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z326 71),Z5285,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),Z5766,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2306,(R Z6917 u80 80),Z2306,Z2306⟩,Z4042⟩,⟨⟨Z514,(R (R Z5422 u43 43) u107 107),Z514,Z514⟩,⟨(R Z1388 u95 95),Z5976,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u116 Z2642 116),(R Z7195 u80 80),(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R (R Z4604 u43 43) u107 107)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5523 u43 43) u100 100) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),(R Z6300 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2960 121),(R Z7528 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4836⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5052 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5680 u100 100),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u71 Z2022 71),(R Z6716 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3443,(R (R Z7823 u40 40) u104 104),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z363 71),Z5321,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1197,(R (R Z5791 u43 43) u107 107),Z1197,Z1197⟩,⟨Z2429,(R Z6972 u28 28),Z2429,Z2429⟩,Z4227⟩,⟨⟨Z555,(R (R (R Z5445 u43 43) u100 100) u107 107),Z555,Z555⟩,⟨Z1432,Z6056,Z1432,Z1432⟩,⟨Z2738,(R (R Z7267 u40 40) u104 104),Z2738,Z2738⟩,(R Z4723 u120 120)⟩,⟨⟨Z779,Z5559,Z779,Z779⟩,⟨Z1756,(R Z6368 u95 95),Z1756,Z1756⟩,⟨(R u121 Z3046 121),(R (R Z7607 u40 40) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4892,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z884,Z5610,Z884,Z884⟩,⟨Z1820,Z6452,Z1820,Z1820⟩,⟨(R u126 Z3195 126),(R (R Z7707 u40 40) u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5243 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1074 u117 117),Z5710,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2171,(R (R Z6824 u40 40) u104 104),Z2171,Z2171⟩,Z3610⟩,⟨⟨Z446,Z5371,Z446,Z446⟩,⟨(R u121 Z1270 121),Z5823,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2507,Z7054,Z2507,Z2507⟩,Z4390⟩,⟨⟨Z623,(R (R Z5473 u43 43) u107 107),Z623,Z623⟩,⟨(R (R Z1497 u94 94) u95 95),Z6172,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u63 Z2842 63),(R (R (R Z7406 u40 40) u80 80) u104 104),(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z4776⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4964,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z910,Z5641,Z910,Z910⟩,⟨(R Z1922 u117 117),(R (R Z6536 u28 28) u95 95),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3317,(R (R (R Z7749 u28 28) u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z298,Z5270,Z298,Z298⟩,⟨Z1118,(R Z5743 u117 117),Z1118,Z1118⟩,⟨Z2262,(R (R Z6874 u40 40) u104 104),Z2262,Z2262⟩,Z3976⟩,⟨⟨Z483,(R Z5399 u117 117),Z483,Z483⟩,⟨(R Z1336 u94 94),(R (R Z5857 u117 117) u120 120),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u116 Z2598 116),Z7120,(R u116 Z2598 116),(R u116 Z2598 116)⟩,(R (R Z4519 u43 43) u107 107)⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z5501,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨(R (R Z1654 u94 94) u95 95),Z6244,(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7457 u80 80) u95 95),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,(R Z4809 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5019,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z997 84),(R Z5665 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R Z6636 u40 40) u104 104),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3382,(R (R (R Z7777 u40 40) u95 95) u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z330 71),(R Z5294 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),(R Z5771 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6925,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z4071⟩,⟨⟨Z522,(R Z5427 u117 117),Z522,Z522⟩,⟨(R Z1392 u95 95),(R Z5992 u28 28),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u116 Z2647 116),(R (R Z7222 u40 40) u104 104),(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R (R Z4616 u43 43) u107 107)⟩,⟨⟨(R u7 Z719 7),Z5534,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),(R (R Z6316 u80 80) u95 95),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2964 121),(R Z7538 u95 95),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4843 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5206,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5685 u100 100),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u57 Z2089 57),(R Z6733 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3472,(R (R Z7843 u40 40) u104 104),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z392 1),Z5327,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1206,(R (R Z5796 u43 43) u107 107),Z1206,Z1206⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R (R Z6996 u28 28) u40 40) u104 104),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z4246⟩,⟨⟨Z564,(R (R Z5451 u100 100) u120 120),Z564,Z564⟩,⟨Z1436,(R (R Z6082 u40 40) u104 104),Z1436,Z1436⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z7284 u40 40) u104 104),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4737⟩,⟨⟨(R u1 Z817 1),(R Z5574 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1760 u100 100),(R (R Z6382 u40 40) u104 104),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z3071,(R Z7633 u28 28),Z3071,Z3071⟩,(R (R Z4868 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4927,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z892 84),(R (R Z5617 u43 43) u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1871,Z6472,Z1871,Z1871⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7729,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z267,(R (R (R Z5249 u43 43) u100 100) u107 107),Z267,Z267⟩,⟨Z1079,Z5715,Z1079,Z1079⟩,⟨(R Z2187 u110 110),(R (R (R Z6843 u28 28) u40 40) u104 104),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3649⟩,⟨⟨Z459,Z5377,Z459,Z459⟩,⟨(R u121 Z1277 121),(R Z5829 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2518 57),(R Z7059 u95 95),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4407 u117 117)⟩,⟨⟨Z631,(R (R (R Z5477 u43 43) u107 107) u117 117),Z631,Z631⟩,⟨Z1558,Z6188,Z1558,Z1558⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z7439 u40 40) u80 80) u104 104),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,Z4789⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4982 u43 43) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z935,(R (R Z5647 u117 117) u120 120),Z935,Z935⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R Z6552 u28 28) u40 40) u104 104),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3322,(R (R (R Z7754 u28 28) u40 40) u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z317 7),Z5275,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1126 u94 94),(R (R Z5755 u43 43) u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2287,Z6889,Z2287,Z2287⟩,(R Z4002 u100 100)⟩,⟨⟨Z487,(R Z5405 u120 120),Z487,Z487⟩,⟨Z1341,(R Z5866 u120 120),Z1341,Z1341⟩,⟨Z2613,(R Z7133 u28 28),Z2613,Z2613⟩,Z4561⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5511,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1659,(R Z6260 u95 95),Z1659,Z1659⟩,⟨(R u121 Z2952 121),(R (R (R Z7474 u40 40) u80 80) u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4814 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5027 u43 43) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1001 84),(R Z5670 u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1993 7),Z6664,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3388,(R (R (R Z7788 u40 40) u95 95) u104 104),Z3388,Z3388⟩⟩,⟨⟨Z334,Z5301,Z334,Z334⟩,⟨(R u71 Z1167 71),(R Z5776 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2336,Z6931,Z2336,Z2336⟩,(R Z4107 u117 117)⟩,⟨⟨(R Z544 u107 107),Z5433,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1423,(R (R Z6012 u40 40) u104 104),Z1423,Z1423⟩,⟨Z2665,(R (R Z7248 u28 28) u95 95),Z2665,Z2665⟩,(R Z4679 u117 117)⟩,⟨⟨(R u71 Z742 71),Z5544,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1723,(R (R (R Z6330 u40 40) u80 80) u104 104),Z1723,Z1723⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7548,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4847 u100 100)⟩⟩,⟨⟨⟨Z159,Z5215,Z159,Z159⟩,⟨Z1023,(R Z5691 u100 100),Z1023,Z1023⟩,⟨(R u121 Z2119 121),(R Z6749 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3498⟩,⟨⟨(R u1 Z402 1),(R Z5348 u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1219 84),(R (R Z5800 u43 43) u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2454,(R Z7001 u95 95),Z2454,Z2454⟩,Z4263⟩,⟨⟨Z582,Z5458,Z582,Z582⟩,⟨(R u84 Z1440 84),Z6108,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7296 u80 80),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R (R Z4742 u43 43) u107 107)⟩,⟨⟨(R u65 Z840 65),(R Z5582 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,Z6404,Z1765,Z1765⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7649 u28 28),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,(R (R (R Z4872 u43 43) u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4946,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z901 84),(R (R (R Z5621 u43 43) u107 107) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1893,(R Z6496 u28 28),Z1893,Z1893⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R (R Z7736 u28 28) u40 40) u95 95) u104 104),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z288,(R (R Z5254 u100 100) u117 117),Z288,Z288⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z5722 u43 43) u107 107) u120 120),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2254,(R Z6848 u95 95),Z2254,Z2254⟩,Z3823⟩,⟨⟨Z472,(R (R Z5383 u43 43) u107 107),Z472,Z472⟩,⟨Z1288,Z5838,Z1288,Z1288⟩,⟨(R u121 Z2548 121),(R Z7070 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4447⟩,⟨⟨Z649,(R Z5484 u117 117),Z649,Z649⟩,⟨Z1574,Z6208,Z1574,Z1574⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R Z7446 u28 28) u80 80),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,(R Z4796 u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4987 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z942 u20 20),(R Z5656 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1956,(R Z6580 u95 95),Z1956,Z1956⟩,⟨Z3352,(R (R (R Z7762 u28 28) u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z5280 u43 43) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),(R (R Z5759 u43 43) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2292 u100 100) u107 107),(R (R Z6896 u40 40) u104 104),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,Z4020⟩,⟨⟨Z492,(R Z5415 u120 120),Z492,Z492⟩,⟨(R (R Z1363 u28 28) u155 155),Z5960,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2632,(R Z7142 u95 95),Z2632,Z2632⟩,(R (R Z4594 u43 43) u107 107)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5516,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1689 65),(R (R Z6276 u40 40) u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2956 121),Z7508,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4831⟩⟩,⟨⟨⟨Z87,(R Z5038 u117 117),Z87,Z87⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R (R Z5675 u43 43) u100 100) u107 107),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u71 Z2016 71),(R (R Z6688 u40 40) u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3422,(R Z7795 u95 95),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z339 7),Z5313,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,(R Z5784 u117 117),Z1182,Z1182⟩,⟨(R Z2345 u110 110),(R Z6939 u80 80),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z4195⟩,⟨⟨Z548,Z5438,Z548,Z548⟩,⟨Z1427,Z6036,Z1427,Z1427⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7253 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,(R Z4714 u117 117)⟩,⟨⟨Z770,Z5549,Z770,Z770⟩,⟨Z1743,Z6352,Z1743,Z1743⟩,⟨(R u57 Z3022 57),(R Z7593 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4857⟩⟩,⟨⟨⟨(R u84 Z179 84),Z5220,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1046,(R Z5696 u100 100),Z1046,Z1046⟩,⟨Z2136,Z6760,Z2136,Z2136⟩,Z3505⟩,⟨⟨(R u65 Z418 65),(R Z5353 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,(R (R Z5805 u43 43) u107 107),Z1235,Z1235⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z7006 u95 95),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,(R Z4299 u117 117)⟩,⟨⟨(R Z594 u80 80),(R (R Z5464 u43 43) u107 107),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1461,Z6124,Z1461,Z1461⟩,⟨Z2828,(R (R (R Z7302 u40 40) u80 80) u104 104),Z2828,Z2828⟩,(R Z4748 u120 120)⟩,⟨⟨(R u65 Z849 65),(R Z5592 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,Z6420,Z1788,Z1788⟩,⟨Z3107,(R Z7656 u95 95),Z3107,Z3107⟩,Z4881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4889,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,Z5606,Z864,Z864⟩,⟨(R (R Z1815 u100 100) u107 107),Z6436,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z3120,(R Z7696 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5238 u43 43) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1070,(R (R Z5703 u100 100) u117 117),Z1070,Z1070⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6789 u80 80),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3548⟩,⟨⟨(R u65 Z430 65),Z5363,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1254 57),(R (R (R Z5812 u43 43) u107 107) u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2503 u80 80) u110 110),Z7045,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z4364⟩,⟨⟨Z618,(R Z5469 u117 117),Z618,Z618⟩,⟨Z1490,(R (R Z6152 u40 40) u104 104),Z1490,Z1490⟩,⟨(R u63 Z2836 63),(R Z7359 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4772 u100 100)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4956,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z907,(R Z5634 u117 117),Z907,Z907⟩,⟨Z1908,(R (R Z6516 u40 40) u104 104),Z1908,Z1908⟩,⟨(R u126 Z3303 126),(R Z7744 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z294,Z5266,Z294,Z294⟩,⟨Z1108,(R Z5739 u117 117),Z1108,Z1108⟩,⟨Z2259,Z6859,Z2259,Z2259⟩,(R (R Z3939 u43 43) u107 107)⟩,⟨⟨Z479,Z5390,Z479,Z479⟩,⟨Z1317,(R Z5850 u120 120),Z1317,Z1317⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7078 u80 80),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R (R (R Z4478 u43 43) u100 100) u107 107)⟩,⟨⟨Z654,(R Z5495 u117 117),Z654,Z654⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6232,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2945 57),(R (R Z7453 u80 80) u95 95),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4806⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5016,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z952 84),(R Z5661 u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6620,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3375,(R (R (R Z7771 u40 40) u95 95) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z327 71),(R Z5288 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),Z5768,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2310,Z6920,Z2310,Z2310⟩,Z4055⟩,⟨⟨(R Z515 u43 43),Z5423,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1389 u95 95),Z5980,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u116 Z2644 116),(R (R (R Z7197 u40 40) u80 80) u104 104),(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R (R (R Z4608 u43 43) u107 107) u117 117)⟩,⟨⟨(R u7 Z710 7),(R Z5525 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),(R Z6304 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2961 121),(R Z7531 u95 95),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4838 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5193,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1010 84),(R Z5681 u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2023 71),(R (R Z6726 u40 40) u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3469,(R (R Z7824 u40 40) u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z366 71),(R Z5323 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1202,(R (R (R Z5792 u43 43) u107 107) u117 117),Z1202,Z1202⟩,⟨Z2431,(R Z6973 u95 95),Z2431,Z2431⟩,(R Z4239 u117 117)⟩,⟨⟨Z557,(R Z5446 u100 100),Z557,Z557⟩,⟨Z1433,Z6060,Z1433,Z1433⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z7273 u40 40) u104 104),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4724 u120 120)⟩,⟨⟨Z780,(R Z5562 u117 117),Z780,Z780⟩,⟨Z1757,Z6372,Z1757,Z1757⟩,⟨(R u121 Z3048 121),Z7608,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4864 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4899 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z885 u20 20),Z5611,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1822,(R Z6456 u28 28),Z1822,Z1822⟩,⟨(R u126 Z3197 126),Z7708,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5244 u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1075 u117 117),Z5712,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2177,(R (R Z6834 u40 40) u104 104),Z2177,Z2177⟩,Z3611⟩,⟨⟨Z452,(R (R Z5373 u43 43) u107 107),Z452,Z452⟩,⟨(R u121 Z1271 121),(R Z5824 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2509 57),Z7056,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4392⟩,⟨⟨Z625,(R (R Z5474 u43 43) u107 107),Z625,Z625⟩,⟨(R Z1498 u94 94),(R Z6176 u80 80),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u63 Z2843 63),(R Z7416 u80 80),(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z4777⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4966,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z915,(R Z5643 u117 117),Z915,Z915⟩,⟨(R Z1923 u117 117),(R Z6544 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3318,(R Z7750 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z309 7),Z5271,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1121,(R Z5748 u117 117),Z1121,Z1121⟩,⟨Z2280,(R (R Z6875 u40 40) u104 104),Z2280,Z2280⟩,Z3983⟩,⟨⟨Z484,(R Z5400 u120 120),Z484,Z484⟩,⟨(R Z1337 u94 94),(R Z5858 u117 117),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u116 Z2599 116),(R (R Z7123 u40 40) u104 104),(R u116 Z2599 116),(R u116 Z2599 116)⟩,(R Z4539 u117 117)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5504 u117 117),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u95 95),Z6248,(R (R (R Z1655 u80 80) u94 94) u95 95),(R (R (R Z1655 u80 80) u94 94) u95 95)⟩,⟨(R u121 Z2949 121),(R (R (R Z7463 u40 40) u80 80) u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4810 u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5022 u43 43) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z998 84),(R Z5667 u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1977,Z6644,Z1977,Z1977⟩,⟨Z3384,(R Z7778 u95 95),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z331 71),(R Z5295 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),Z5772,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z6927 u40 40) u104 104),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z4079⟩,⟨⟨Z540,(R Z5428 u120 120),Z540,Z540⟩,⟨(R Z1393 u95 95),(R Z5996 u95 95),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u116 Z2648 116),(R (R Z7233 u40 40) u104 104),(R u116 Z2648 116),(R u116 Z2648 116)⟩,(R Z4659 u117 117)⟩,⟨⟨(R u7 Z722 7),Z5536,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,(R Z6320 u80 80),Z1706,Z1706⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7541 u40 40) u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4844 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5208,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5687 u100 100),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u57 Z2102 57),(R Z6738 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3488,(R (R Z7845 u40 40) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z396 1),(R Z5340 u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1207 u20 20),(R (R Z5797 u43 43) u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2451 u127 127),(R Z6997 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z4248⟩,⟨⟨Z574,(R Z5452 u100 100),Z574,Z574⟩,⟨(R u84 Z1437 84),(R (R Z6084 u40 40) u104 104),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 Z2815 126),(R (R Z7286 u40 40) u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4738⟩,⟨⟨(R u1 Z823 1),Z5575,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1761 u100 100),(R (R Z6384 u40 40) u104 104),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z7639,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩,(R (R Z4869 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4933 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z894 84),(R (R Z5618 u43 43) u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1879,(R (R Z6476 u40 40) u104 104),Z1879,Z1879⟩,⟨(R u63 Z3229 63),Z7731,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z268,(R Z5250 u100 100),Z268,Z268⟩,⟨Z1082,(R (R Z5718 u43 43) u107 107),Z1082,Z1082⟩,⟨(R Z2188 u110 110),(R Z6844 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3661⟩,⟨⟨Z461,(R Z5378 u117 117),Z461,Z461⟩,⟨(R u121 Z1279 121),(R (R Z5832 u117 117) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2541 121),Z7061,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4416⟩,⟨⟨Z635,(R (R (R Z5478 u43 43) u107 107) u120 120),Z635,Z635⟩,⟨(R u63 Z1560 63),Z6192,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7440 u80 80),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R (R Z4790 u43 43) u107 107)⟩⟩,⟨⟨⟨Z35,Z4983,Z35,Z35⟩,⟨(R Z938 u20 20),(R Z5648 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z6560 u28 28),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3325,(R Z7756 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5277 u43 43) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1127 u94 94),(R (R Z5756 u43 43) u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z6891 u28 28),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z4011⟩,⟨⟨Z488,(R Z5409 u120 120),Z488,Z488⟩,⟨Z1353,(R (R Z5869 u117 117) u120 120),Z1353,Z1353⟩,⟨Z2626,(R Z7134 u28 28),Z2626,Z2626⟩,Z4563⟩,⟨⟨Z683,(R (R Z5512 u43 43) u107 107),Z683,Z683⟩,⟨(R u1 Z1663 1),Z6264,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2953 121),(R (R (R Z7479 u40 40) u80 80) u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4824⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5032 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1002 84),(R (R (R Z5672 u43 43) u100 100) u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1995 7),Z6672,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3412,(R (R (R Z7790 u40 40) u95 95) u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z335 7),Z5305,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),(R Z5779 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2339,(R Z6934 u80 80),Z2339,Z2339⟩,(R Z4111 u120 120)⟩,⟨⟨(R Z545 u107 107),(R (R Z5434 u43 43) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1424,Z6016,Z1424,Z1424⟩,⟨(R u116 Z2694 116),(R Z7249 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z4683 u120 120)⟩,⟨⟨(R u71 Z746 71),Z5545,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1724,(R (R (R Z6332 u40 40) u80 80) u104 104),Z1724,Z1724⟩,⟨Z3018,(R (R Z7557 u40 40) u104 104),Z3018,Z3018⟩,Z4849⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5216,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1025,(R Z5693 u100 100),Z1025,Z1025⟩,⟨(R u121 Z2126 121),Z6753,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3500⟩,⟨⟨(R u1 Z404 1),(R Z5349 u120 120),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u84 Z1220 84),(R (R Z5802 u43 43) u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2461,(R Z7003 u95 95),Z2461,Z2461⟩,Z4271⟩,⟨⟨Z587,(R Z5460 u117 117),Z587,Z587⟩,⟨Z1447,(R Z6112 u80 80),Z1447,Z1447⟩,⟨Z2825,(R (R Z7297 u28 28) u80 80),Z2825,Z2825⟩,Z4745⟩,⟨⟨(R u65 Z843 65),(R Z5587 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1768,Z6408,Z1768,Z1768⟩,⟨Z3103,(R Z7651 u28 28),Z3103,Z3103⟩,(R (R (R Z4873 u43 43) u107 107) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4947,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z902 84),(R (R (R Z5622 u43 43) u107 107) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1894,(R Z6500 u95 95),Z1894,Z1894⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R Z7737 u28 28) u95 95),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z290,(R Z5256 u100 100),Z290,Z290⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5723 u43 43) u107 107),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2255,(R Z6849 u95 95),Z2255,Z2255⟩,Z3854⟩,⟨⟨Z473,(R (R Z5385 u43 43) u107 107),Z473,Z473⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5839 u117 117),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2556 u117 117),(R (R Z7072 u28 28) u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z4453 u117 117)⟩,⟨⟨Z650,Z5486,Z650,Z650⟩,⟨Z1606,Z6212,Z1606,Z1606⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z7448 u28 28) u40 40) u80 80) u104 104),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,Z4799⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4992 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z943,(R Z5657 u100 100),Z943,Z943⟩,⟨Z1957,(R (R (R Z6584 u40 40) u95 95) u104 104),Z1957,Z1957⟩,⟨Z3353,(R Z7763 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5281 u43 43) u107 107) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),Z5761,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2293 u100 100) u107 107),Z6897,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,Z4024⟩,⟨⟨Z493,Z5418,Z493,Z493⟩,⟨(R (R Z1364 u28 28) u155 155),Z5964,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2633,(R (R Z7163 u40 40) u104 104),Z2633,Z2633⟩,(R (R Z4595 u43 43) u107 107)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5517 u117 117),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1692 65),Z6284,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2957 121),Z7518,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4832⟩⟩,⟨⟨⟨Z88,(R Z5043 u117 117),Z88,Z88⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R (R (R Z5676 u43 43) u100 100) u107 107) u117 117),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u71 Z2018 71),Z6708,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3425,(R (R Z7798 u40 40) u104 104),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z340 7),Z5314,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1184,(R Z5786 u120 120),Z1184,Z1184⟩,⟨(R Z2346 u110 110),(R (R (R Z6941 u40 40) u80 80) u104 104),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z4203⟩,⟨⟨Z550,(R Z5439 u117 117),Z550,Z550⟩,⟨(R u84 Z1429 84),(R Z6044 u80 80),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u120 120),(R Z7254 u28 28),(R (R u116 (R Z2713 u100 100) 116) u120 120),(R (R u116 (R Z2713 u100 100) 116) u120 120)⟩,(R Z4715 u117 117)⟩,⟨⟨Z771,(R (R Z5551 u43 43) u107 107),Z771,Z771⟩,⟨Z1744,Z6356,Z1744,Z1744⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7594 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R (R Z4859 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z5222,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1047,(R (R Z5698 u100 100) u117 117),Z1047,Z1047⟩,⟨Z2151,(R Z6764 u80 80),Z2151,Z2151⟩,Z3519⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5354 u43 43) u100 100) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z5807 u43 43) u107 107) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R Z7008 u95 95),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,(R Z4303 u120 120)⟩,⟨⟨(R Z597 u80 80),Z5465,(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6128,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2829,(R Z7303 u80 80),Z2829,Z2829⟩,Z4749⟩,⟨⟨(R u65 Z851 65),(R Z5596 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1789 u43 43),Z6424,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u116 Z3114 116),(R Z7659 u95 95),(R u116 Z3114 116),(R u116 Z3114 116)⟩,Z4883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4890 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z873,(R (R Z5608 u43 43) u107 107),Z873,Z873⟩,⟨(R (R Z1816 u100 100) u107 107),Z6440,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7697 u95 95),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5239,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1072 u117 117),(R (R Z5705 u100 100) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2164,(R (R Z6801 u40 40) u104 104),Z2164,Z2164⟩,Z3550⟩,⟨⟨(R u65 Z431 65),Z5366,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1265 121),(R (R (R Z5814 u43 43) u107 107) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R Z7048 u40 40) u104 104),(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R (R Z2504 u80 80) u104 104) u110 110)⟩,(R (R Z4387 u43 43) u107 107)⟩,⟨⟨Z620,(R Z5470 u120 120),Z620,Z620⟩,⟨(R (R Z1495 u94 94) u95 95),Z6160,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2837,(R Z7362 u95 95),Z2837,Z2837⟩,Z4774⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4957 u43 43) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z908,(R Z5639 u117 117),Z908,Z908⟩,⟨(R Z1920 u117 117),Z6524,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z3306 126),(R Z7745 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z295,(R (R Z5268 u43 43) u107 107),Z295,Z295⟩,⟨Z1112,(R Z5740 u120 120),Z1112,Z1112⟩,⟨Z2260,(R (R Z6864 u40 40) u104 104),Z2260,Z2260⟩,Z3967⟩,⟨⟨Z480,(R Z5394 u120 120),Z480,Z480⟩,⟨Z1322,(R Z5853 u117 117),Z1322,Z1322⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z7099,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4486 u100 100)⟩,⟨⟨Z657,(R Z5496 u120 120),Z657,Z657⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6236 u80 80),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2946 57),(R (R Z7454 u80 80) u95 95),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4807⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5017 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z958,(R (R (R Z5663 u43 43) u100 100) u107 107),Z958,Z958⟩,⟨(R (R Z1974 u104 104) u110 110),Z6632,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3376,(R Z7772 u95 95),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z328 71),Z5290,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),Z5769,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2313,(R Z6922 u28 28),Z2313,Z2313⟩,Z4059⟩,⟨⟨(R Z518 u43 43),Z5425,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1390 u95 95),Z5984,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u116 Z2645 116),(R Z7198 u80 80),(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R (R Z4614 u43 43) u107 107)⟩,⟨⟨(R u7 Z713 7),(R (R Z5529 u100 100) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),(R Z6308 u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2962 121),(R (R (R Z7534 u40 40) u95 95) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4839 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5198,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5683 u100 100) u117 117),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R Z2024 u104 104),Z6731,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3470,(R (R Z7826 u40 40) u104 104),Z3470,Z3470⟩⟩,⟨⟨Z387,(R Z5324 u120 120),Z387,Z387⟩,⟨(R Z1203 u20 20),(R (R (R Z5793 u43 43) u107 107) u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6978,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,(R Z4240 u117 117)⟩,⟨⟨Z559,(R Z5448 u100 100),Z559,Z559⟩,⟨(R u84 Z1434 84),(R Z6068 u95 95),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z7278 u40 40) u104 104),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4734⟩,⟨⟨Z811,(R Z5563 u120 120),Z811,Z811⟩,⟨Z1758,Z6376,Z1758,Z1758⟩,⟨(R u121 Z3059 121),(R (R Z7613 u40 40) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4865 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4901 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z887 u20 20),(R Z5613 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1827,(R Z6460 u95 95),Z1827,Z1827⟩,⟨(R u126 Z3201 126),(R (R Z7713 u40 40) u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z247,Z5245,Z247,Z247⟩,⟨Z1076,(R Z5713 u117 117),Z1076,Z1076⟩,⟨(R Z2183 u110 110),Z6835,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3642⟩,⟨⟨Z453,Z5375,Z453,Z453⟩,⟨(R u121 Z1274 121),Z5826,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2512 57),Z7057,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4396⟩,⟨⟨Z628,(R (R Z5475 u43 43) u107 107),Z628,Z628⟩,⟨Z1554,Z6180,Z1554,Z1554⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z7418 u40 40) u80 80) u104 104),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R Z4780 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4971,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,(R Z5644 u120 120),Z917,Z917⟩,⟨Z1924,(R Z6548 u28 28),Z1924,Z1924⟩,⟨Z3319,(R Z7751 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z314 7),(R Z5273 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1123 u94 94),(R (R Z5753 u43 43) u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2281,(R (R Z6877 u40 40) u104 104),Z2281,Z2281⟩,Z3992⟩,⟨⟨Z485,Z5401,Z485,Z485⟩,⟨(R Z1339 u94 94),(R Z5860 u120 120),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u116 Z2602 116),(R (R Z7128 u28 28) u95 95),(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R Z4543 u120 120)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5506 u120 120),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u95 95),Z6252,(R (R (R Z1656 u80 80) u94 94) u95 95),(R (R (R Z1656 u80 80) u94 94) u95 95)⟩,⟨(R u121 Z2950 121),(R (R (R Z7469 u40 40) u80 80) u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4811⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5024 u43 43) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z999 84),(R (R Z5668 u100 100) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1990 7),Z6652,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3385,(R Z7783 u95 95),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z332 71),Z5296,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),Z5774,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6928,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z4083⟩,⟨⟨(R Z541 u107 107),Z5429,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1421,Z6008,Z1421,Z1421⟩,⟨(R u116 Z2649 116),(R (R Z7243 u40 40) u104 104),(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R Z4663 u120 120)⟩,⟨⟨(R u7 Z723 7),Z5540,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,(R Z6324 u80 80),Z1712,Z1712⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7542,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4845 u100 100) u117 117)⟩⟩,⟨⟨⟨Z141,Z5209,Z141,Z141⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5689 u100 100) u117 117),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u121 Z2115 121),(R (R Z6743 u40 40) u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3489,(R (R Z7847 u40 40) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z398 1),Z5346,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1209 84),(R (R (R Z5798 u43 43) u107 107) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6998 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z4256⟩,⟨⟨Z576,Z5454,Z576,Z576⟩,⟨(R u84 Z1438 84),Z6092,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2816 126),(R Z7293 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4739 u100 100)⟩,⟨⟨(R u1 Z828 1),(R Z5577 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1762 u100 100),Z6392,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R Z7647 u28 28) u40 40) u104 104),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,(R (R Z4870 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4935,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z897,(R (R Z5619 u43 43) u107 107),Z897,Z897⟩,⟨Z1885,Z6484,Z1885,Z1885⟩,⟨(R u63 Z3230 63),(R (R Z7733 u28 28) u95 95),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z269,(R Z5251 u100 100),Z269,Z269⟩,⟨Z1088,(R (R Z5719 u43 43) u107 107),Z1088,Z1088⟩,⟨Z2242,(R Z6845 u28 28),Z2242,Z2242⟩,Z3663⟩,⟨⟨Z462,(R Z5379 u120 120),Z462,Z462⟩,⟨(R u121 Z1280 121),(R Z5833 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2542 121),(R (R Z7063 u40 40) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4422 u100 100)⟩,⟨⟨Z646,(R (R Z5479 u43 43) u107 107),Z646,Z646⟩,⟨Z1564,(R Z6196 u28 28),Z1564,Z1564⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R (R Z7444 u28 28) u80 80) u95 95),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4793⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4985,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z940 u20 20),(R Z5650 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6568 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z3326,(R (R (R Z7759 u28 28) u40 40) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5278 u43 43) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1128 u94 94),(R (R (R Z5757 u43 43) u107 107) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2290 u100 100) u107 107),(R Z6892 u95 95),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,(R (R Z4014 u43 43) u107 107)⟩,⟨⟨Z489,(R (R Z5412 u117 117) u120 120),Z489,Z489⟩,⟨Z1358,Z5956,Z1358,Z1358⟩,⟨Z2629,(R Z7137 u95 95),Z2629,Z2629⟩,(R (R Z4590 u43 43) u107 107)⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5513,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u1 Z1668 1),Z6268,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2954 121),(R (R (R Z7480 u40 40) u80 80) u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4828⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5036,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R (R Z5673 u43 43) u100 100) u107 107),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u7 Z1996 7),(R (R Z6674 u40 40) u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3413,(R Z7791 u95 95),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z336 7),(R Z5308 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R Z5780 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2342 u110 110),(R (R Z6936 u28 28) u80 80),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z4116⟩,⟨⟨Z546,Z5435,Z546,Z546⟩,⟨(R u84 Z1425 84),Z6020,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7250 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,(R (R Z4711 u117 117) u120 120)⟩,⟨⟨(R u71 Z749 71),Z5546,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1726,(R Z6340 u80 80),Z1726,Z1726⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7558 u40 40) u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4853⟩⟩,⟨⟨⟨Z163,(R Z5218 u117 117),Z163,Z163⟩,⟨Z1032,(R (R Z5694 u100 100) u117 117),Z1032,Z1032⟩,⟨(R u121 Z2128 121),(R Z6754 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3501⟩,⟨⟨(R u1 Z405 1),Z5350,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u84 Z1225 84),(R (R (R Z5803 u43 43) u107 107) u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R Z7004 u40 40) u95 95) u104 104),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,Z4275⟩,⟨⟨Z588,(R Z5461 u120 120),Z588,Z588⟩,⟨Z1458,Z6116,Z1458,Z1458⟩,⟨Z2826,(R (R Z7298 u80 80) u95 95),Z2826,Z2826⟩,Z4746⟩,⟨⟨(R u65 Z845 65),(R Z5588 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1771,(R Z6412 u28 28),Z1771,Z1771⟩,⟨(R u116 Z3105 116),(R Z7652 u95 95),(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R (R Z4874 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4949 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z903 84),(R (R Z5623 u43 43) u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1897,Z6508,Z1897,Z1897⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R Z7738 u28 28) u95 95),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z291,Z5258,Z291,Z291⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5734 u117 117),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2256,(R (R (R Z6851 u40 40) u95 95) u104 104),Z2256,Z2256⟩,Z3866⟩,⟨⟨Z476,(R (R (R Z5386 u43 43) u107 107) u117 117),Z476,Z476⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5843 u117 117),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2560,(R (R Z7073 u80 80) u95 95),Z2560,Z2560⟩,(R Z4455 u117 117)⟩,⟨⟨Z651,Z5488,Z651,Z651⟩,⟨Z1614,(R (R Z6214 u40 40) u104 104),Z1614,Z1614⟩,⟨(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R Z7449 u28 28) u80 80),(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184)⟩,Z4800⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5000 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z945 84),(R Z5658 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1960,(R Z6592 u95 95),Z1960,Z1960⟩,⟨Z3357,(R Z7765 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5282 u43 43) u107 107) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),Z5763,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2294 u100 100),Z6901,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z4030⟩,⟨⟨Z496,(R Z5419 u100 100),Z496,Z496⟩,⟨Z1381,Z5968,Z1381,Z1381⟩,⟨(R (R Z2634 u52 52) u179 179),(R (R Z7164 u40 40) u104 104),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,(R (R Z4599 u43 43) u107 107)⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5518 u120 120),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1694 65),Z6292,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2958 121),(R (R (R Z7526 u28 28) u40 40) u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4834 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5045,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1007 84),(R (R (R (R Z5677 u43 43) u100 100) u107 107) u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2019 71),Z6713,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3427,(R (R Z7808 u40 40) u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5318 u43 43) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1191,(R (R Z5789 u43 43) u107 107),Z1191,Z1191⟩,⟨Z2401,(R Z6942 u80 80),Z2401,Z2401⟩,(R (R Z4218 u43 43) u107 107)⟩,⟨⟨Z551,Z5441,Z551,Z551⟩,⟨Z1430,Z6048,Z1430,Z1430⟩,⟨Z2731,(R Z7256 u28 28),Z2731,Z2731⟩,(R Z4716 u117 117)⟩,⟨⟨Z774,(R (R Z5552 u43 43) u107 107),Z774,Z774⟩,⟨Z1746,Z6360,Z1746,Z1746⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7597 u95 95),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,Z4860⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5227,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1049,(R (R Z5699 u100 100) u120 120),Z1049,Z1049⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z6774 u40 40) u104 104),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3521⟩,⟨⟨(R u65 Z422 65),(R Z5355 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z5808 u43 43) u107 107) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2486,(R (R Z7027 u40 40) u104 104),Z2486,Z2486⟩,Z4316⟩,⟨⟨(R Z598 u80 80),Z5466,(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6136 u95 95),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u63 Z2830 63),(R (R Z7353 u28 28) u95 95),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4768⟩,⟨⟨(R u65 Z854 65),Z5598,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1791 u43 43),Z6428,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 Z3115 116),(R (R Z7679 u40 40) u104 104),(R u116 Z3115 116),(R u116 Z3115 116)⟩,(R Z4885 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4891 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z882,Z5609,Z882,Z882⟩,⟨(R Z1817 u107 107),Z6448,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7701 u95 95),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z5241,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1073 u117 117),(R (R Z5708 u43 43) u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2166,(R (R Z6813 u40 40) u104 104),Z2166,Z2166⟩,Z3609⟩,⟨⟨Z440,(R Z5370 u120 120),Z440,Z440⟩,⟨(R u121 Z1268 121),Z5821,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u110 110),Z7049,(R (R (R Z2506 u80 80) u104 104) u110 110),(R (R (R Z2506 u80 80) u104 104) u110 110)⟩,(R (R Z4388 u43 43) u107 107)⟩,⟨⟨Z621,Z5471,Z621,Z621⟩,⟨(R (R Z1496 u94 94) u95 95),Z6168,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u63 Z2839 63),(R Z7367 u95 95),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R (R Z4775 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4962 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z909,(R Z5640 u120 120),Z909,Z909⟩,⟨(R Z1921 u117 117),Z6532,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7747 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z296,Z5269,Z296,Z296⟩,⟨Z1114,Z5741,Z1114,Z1114⟩,⟨Z2261,(R (R Z6869 u40 40) u104 104),Z2261,Z2261⟩,Z3975⟩,⟨⟨Z482,Z5395,Z482,Z482⟩,⟨Z1328,(R Z5854 u120 120),Z1328,Z1328⟩,⟨(R u116 Z2589 116),(R (R Z7102 u40 40) u104 104),(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R (R Z4518 u43 43) u107 107)⟩,⟨⟨Z663,Z5497,Z663,Z663⟩,⟨(R (R (R Z1653 u80 80) u94 94) u95 95),Z6240,(R (R (R Z1653 u80 80) u94 94) u95 95),(R (R (R Z1653 u80 80) u94 94) u95 95)⟩,⟨(R u57 Z2947 57),(R (R (R (R Z7456 u40 40) u80 80) u95 95) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4808⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5018 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z969,(R Z5664 u100 100),Z969,Z969⟩,⟨(R Z1975 u110 110),(R (R Z6634 u40 40) u104 104),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3378,(R Z7775 u95 95),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z329 71),Z5292,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),(R Z5770 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6923 u95 95),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z4068⟩,⟨⟨(R Z519 u43 43),Z5426,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1391,Z5988,Z1391,Z1391⟩,⟨(R u116 Z2646 116),(R (R Z7210 u40 40) u104 104),(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R (R Z4615 u43 43) u107 107)⟩,⟨⟨(R u7 Z714 7),Z5532,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),(R (R Z6312 u28 28) u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2963 121),(R Z7535 u95 95),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R (R Z4840 u43 43) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5203,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5684 u100 100) u120 120),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2083,Z6732,Z2083,Z2083⟩,⟨Z3471,(R (R Z7834 u40 40) u104 104),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z389 1),Z5325,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1205 u20 20),(R (R Z5794 u43 43) u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2449 u107 107),Z6988,(R Z2449 u107 107),(R Z2449 u107 107)⟩,(R Z4243 u120 120)⟩,⟨⟨Z561,(R (R Z5450 u100 100) u117 117),Z561,Z561⟩,⟨(R u84 Z1435 84),Z6080,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z7283 u40 40) u104 104),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4736⟩,⟨⟨(R u1 Z814 1),Z5566,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1759 u100 100),Z6380,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z7623 u40 40) u104 104),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,Z4866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4921,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z891 84),Z5615,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1833,Z6468,Z1833,Z1833⟩,⟨(R u126 Z3204 126),(R (R Z7723 u40 40) u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z263,(R Z5248 u100 100),Z263,Z263⟩,⟨Z1077,(R Z5714 u120 120),Z1077,Z1077⟩,⟨(R Z2185 u110 110),(R (R Z6839 u28 28) u95 95),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3645⟩,⟨⟨Z456,Z5376,Z456,Z456⟩,⟨(R u121 Z1276 121),(R Z5828 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2515 57),(R Z7058 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R Z4405 u117 117)⟩,⟨⟨Z629,(R (R Z5476 u43 43) u107 107),Z629,Z629⟩,⟨(R u63 Z1557 63),Z6184,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7437 u80 80),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,Z4782⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4977,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z932,Z5645,Z932,Z932⟩,⟨Z1931,(R (R (R Z6550 u28 28) u40 40) u104 104),Z1931,Z1931⟩,⟨Z3321,(R Z7753 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z315 7),(R Z5274 u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1124 u94 94),(R (R Z5754 u43 43) u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2284,Z6885,Z2284,Z2284⟩,Z3996⟩,⟨⟨Z486,Z5403,Z486,Z486⟩,⟨(R Z1340 u94 94),(R Z5864 u117 117),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2611,(R (R (R Z7132 u28 28) u40 40) u104 104),Z2611,Z2611⟩,Z4546⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5509 u100 100),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z6256 u28 28),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u121 Z2951 121),(R Z7470 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4813⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5025 u43 43) u107 107) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5669 u100 100) u120 120),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u7 Z1992 7),(R (R Z6656 u40 40) u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3386,(R (R (R Z7787 u40 40) u95 95) u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z333 71),(R Z5300 u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1165 71),(R Z5775 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2334,Z6929,Z2334,Z2334⟩,(R (R Z4088 u43 43) u107 107)⟩,⟨⟨(R Z543 u107 107),(R Z5431 u100 100),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u84 Z1422 84),(R (R Z6010 u40 40) u104 104),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2658,Z7244,Z2658,Z2658⟩,Z4666⟩,⟨⟨(R u7 Z725 7),(R (R Z5542 u43 43) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1718,(R Z6328 u80 80),Z1718,Z1718⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7547 u40 40) u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4846 u100 100) u120 120)⟩⟩,⟨⟨⟨Z156,(R (R Z5213 u43 43) u107 107),Z156,Z156⟩,⟨(R u84 Z1017 84),(R (R Z5690 u100 100) u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u121 Z2117 121),Z6744,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3495⟩,⟨⟨(R u1 Z401 1),Z5347,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u84 Z1213 84),(R (R (R Z5799 u43 43) u107 107) u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7000 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z4260⟩,⟨⟨Z581,(R (R Z5455 u43 43) u107 107),Z581,Z581⟩,⟨Z1439,Z6104,Z1439,Z1439⟩,⟨(R u126 Z2818 126),(R Z7295 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4741⟩,⟨⟨(R u1 Z830 1),(R (R Z5581 u117 117) u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1764 u100 100),Z6400,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7648 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,(R (R Z4871 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4942,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z899,(R (R Z5620 u43 43) u107 107),Z899,Z899⟩,⟨Z1888,Z6492,Z1888,Z1888⟩,⟨(R u63 Z3231 63),(R (R Z7735 u28 28) u95 95),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z270,(R Z5253 u100 100),Z270,Z270⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z5721 u43 43) u107 107) u117 117),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2253,(R Z6847 u28 28),Z2253,Z2253⟩,Z3756⟩,⟨⟨Z469,(R (R Z5382 u43 43) u107 107),Z469,Z469⟩,⟨Z1282,(R Z5835 u120 120),Z1282,Z1282⟩,⟨(R u121 Z2547 121),Z7064,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z4435 u43 43) u107 107)⟩,⟨⟨Z647,Z5481,Z647,Z647⟩,⟨(R u63 Z1566 63),(R Z6200 u95 95),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R Z7445 u28 28) u80 80),(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184)⟩,Z4794⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4986,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z941 u20 20),(R Z5653 u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z6576 u95 95),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3351,(R (R (R Z7760 u28 28) u40 40) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5279 u43 43) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5758 u43 43) u107 107) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2291 u107 107),Z6894,(R Z2291 u107 107),(R Z2291 u107 107)⟩,Z4019⟩,⟨⟨Z490,(R Z5413 u117 117),Z490,Z490⟩,⟨Z1360,Z5958,Z1360,Z1360⟩,⟨Z2631,(R (R (R Z7140 u40 40) u95 95) u104 104),Z2631,Z2631⟩,(R (R Z4591 u43 43) u107 107)⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z5515,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u1 Z1672 1),Z6272,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2955 121),(R Z7502 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4829 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5037,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1004 84),(R (R (R Z5674 u43 43) u100 100) u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1997 7),(R (R Z6680 u40 40) u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3418,(R Z7793 u95 95),Z3418,Z3418⟩⟩,⟨⟨(R u7 Z337 7),(R Z5310 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1177 u95 95),(R (R Z5783 u117 117) u120 120),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z2344 u110 110),(R (R Z6937 u80 80) u95 95),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z4191⟩,⟨⟨Z547,Z5437,Z547,Z547⟩,⟨Z1426,Z6028,Z1426,Z1426⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R (R Z7252 u28 28) u40 40) u104 104),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,(R Z4713 u117 117)⟩,⟨⟨(R (R Z754 u80 80) u95 95),(R Z5548 u120 120),(R (R Z754 u80 80) u95 95),(R (R Z754 u80 80) u95 95)⟩,⟨Z1729,(R Z6348 u80 80),Z1729,Z1729⟩,⟨(R u57 Z3020 57),(R (R (R Z7592 u28 28) u40 40) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4855 u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5219 u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1044,(R (R Z5695 u100 100) u120 120),Z1044,Z1044⟩,⟨(R Z2131 u107 107),(R (R Z6759 u40 40) u104 104),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3503⟩,⟨⟨(R u65 Z415 65),(R Z5352 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1232 u120 120),(R (R (R Z5804 u43 43) u107 107) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7005 u95 95),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z4291⟩,⟨⟨(R Z593 u80 80),Z5462,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1459,Z6120,Z1459,Z1459⟩,⟨(R u63 Z2827 63),(R Z7300 u80 80),(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R Z4747 u117 117)⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5589 u43 43) u100 100) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1787 u43 43),(R Z6416 u95 95),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 Z3106 116),(R (R (R Z7655 u40 40) u95 95) u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩,Z4877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4952,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z904 84),(R Z5629 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1899,Z6512,Z1899,Z1899⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R Z7740 u28 28) u95 95),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z292,(R (R Z5259 u43 43) u107 107),Z292,Z292⟩,⟨Z1103,Z5736,Z1103,Z1103⟩,⟨Z2257,(R Z6852 u95 95),Z2257,Z2257⟩,Z3868⟩,⟨⟨Z477,(R (R (R Z5387 u43 43) u107 107) u120 120),Z477,Z477⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5844 u120 120),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z7075 u80 80),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4459 u120 120)⟩,⟨⟨Z652,(R Z5491 u120 120),Z652,Z652⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z6216 u40 40) u104 104),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2939 57),(R (R Z7450 u28 28) u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4801 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5008 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z947 84),(R (R Z5659 u100 100) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1969,(R Z6600 u95 95),Z1969,Z1969⟩,⟨Z3372,(R Z7767 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z5283 u43 43) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),(R Z5764 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2295,(R (R Z6912 u40 40) u104 104),Z2295,Z2295⟩,(R Z4036 u117 117)⟩,⟨⟨Z499,Z5421,Z499,Z499⟩,⟨Z1387,(R Z5972 u80 80),Z1387,Z1387⟩,⟨(R u116 Z2640 116),(R (R Z7192 u28 28) u80 80),(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R (R Z4603 u43 43) u107 107)⟩,⟨⟨Z705,Z5519,Z705,Z705⟩,⟨(R u65 Z1695 65),(R Z6296 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2959 121),(R Z7527 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4835 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5047 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1008 84),(R (R (R Z5678 u43 43) u100 100) u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2021 71),Z6715,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3428,(R (R Z7809 u40 40) u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z361 71),Z5320,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1196,(R (R Z5790 u43 43) u107 107),Z1196,Z1196⟩,⟨(R u63 Z2404 63),Z6955,(R u63 Z2404 63),(R u63 Z2404 63)⟩,(R (R Z4220 u43 43) u107 107)⟩,⟨⟨Z553,(R Z5444 u100 100),Z553,Z553⟩,⟨(R u84 Z1431 84),Z6052,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2735,(R Z7261 u95 95),Z2735,Z2735⟩,(R Z4722 u120 120)⟩,⟨⟨Z777,(R (R Z5553 u43 43) u107 107),Z777,Z777⟩,⟨Z1755,(R Z6364 u28 28),Z1755,Z1755⟩,⟨(R u57 Z3033 57),(R Z7601 u95 95),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4862⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5231 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1054,(R Z5700 u100 100),Z1054,Z1054⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z6783 u28 28) u80 80),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3545⟩,⟨⟨(R u65 Z424 65),(R (R Z5359 u100 100) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1245 57),(R (R Z5809 u43 43) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z7038 u80 80),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z4320⟩,⟨⟨Z599,Z5467,Z599,Z599⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6144,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2832,(R (R (R Z7357 u28 28) u40 40) u104 104),Z2832,Z2832⟩,Z4769⟩,⟨⟨(R u65 Z856 65),(R Z5604 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z6430 u40 40) u104 104),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z3116,(R (R (R Z7692 u28 28) u40 40) u104 104),Z3116,Z3116⟩,(R Z4886 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24454 ok24454)
