import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s36094 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85770966892555) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 981886979388424232) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921925) (lf 981896874993303628) (lf 44535388921925) (lf 44535388921925)) (node (lf 958547) (lf 999900283084193824) (lf 958547) (lf 958547))) (node (node (lf 9731940485) (lf 981884780365135883) (lf 9731940485) (lf 9731940485)) (node (lf 3154468903) (lf 981886979388424244) (lf 3154468903) (lf 3154468903)) (node (lf 14564237461) (lf 5903624713299868942348) (lf 14564237461) (lf 14564237461)) (node (lf 2097340) (lf 1044957170481479718) (lf 2097340) (lf 2097340))) (node (node (lf 3556941843) (lf 9329164374) (lf 3556941843) (lf 3556941843)) (node (lf 7010591510958326464662) (lf 100064014368822) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825364418591) (lf 828744804740546580) (lf 69825364418591) (lf 69825364418591)) (node (lf 3309863) (lf 1044957172494745668) (lf 3309863) (lf 3309863))) (node (node (lf 88521223397517) (lf 981870486714056732) (lf 88521223397517) (lf 88521223397517)) (node (lf 97322144410151951708749891) (lf 9150620990736868098106) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 127558718357668) (lf 6493992586751244533782) (lf 127558718357668) (lf 127558718357668)) (lf 3408215))) (node (node (node (lf 1204359) (lf 981870486713761803) (lf 1204359) (lf 1204359)) (node (lf 10847144912192706764834) (lf 123151745351720) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 114362968260748) (lf 9150621000632472748108) (lf 114362968260748) (lf 114362968260748)) (node (lf 1859763) (lf 7674755349754201849888) (lf 1859763) (lf 1859763))) (node (node (lf 9961593105864873607178) (lf 9060286528) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 1450033) (lf 5771952180) (lf 1450033) (lf 1450033)) (node (lf 53332287348809) (lf 7010438364923710062604) (lf 53332287348809) (lf 53332287348809)) (node (lf 3449251) (lf 936853188446388286) (lf 3449251) (lf 3449251))) (node (node (lf 86871553228934) (lf 1117019160754192486) (lf 86871553228934) (lf 86871553228934)) (node (lf 11585104751532957843482) (lf 981884780365398070) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332555735073) (lf 7674566191972782178324) (lf 53332555735073) (lf 53332555735073)) (node (lf 3522869) (lf 1071984269159415896) (lf 3522869) (lf 3522869))) (node (node (lf 6375612447) (lf 8412634117704157593628) (lf 6375612447) (lf 6375612447)) (node (lf 13758931139) (lf 119852807929920) (lf 13758931139) (lf 13758931139)) (node (lf 128108608413863) (lf 127555698081814) (lf 128108608413863) (lf 128108608413863)) (lf 3490145))) (node (node (node (lf 2483134469) (lf 123154362794024) (lf 2483134469) (lf 2483134469)) (node (lf 1333091880732508196) (lf 136347495612456) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14966989007) (lf 8486511200076538052698) (lf 14966989007) (lf 14966989007)) (node (lf 7986667575) (lf 1044931881579446308) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 9328836680) (lf 1187857) (lf 1187857)) (node (lf 3959840803) (lf 125351037157428) (lf 3959840803) (lf 3959840803)) (node (lf 52232909905995) (lf 7674566187574735667212) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244303) (lf 972891881070067792) (lf 3244303) (lf 3244303))) (node (node (lf 85231410240267290920763402) (lf 819740897712701468) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244511) (lf 102259413745722) (lf 35738356244511) (lf 35738356244511)) (node (lf 141302345375905) (lf 972878684514615316) (lf 141302345375905) (lf 141302345375905)) (lf 3375425)) (node (node (lf 14966841503) (lf 1008892086894460956) (lf 14966841503) (lf 14966841503)) (node (lf 12027736546106405347394) (lf 125352782102592) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 16644907238) (lf 1044957169407737878) (lf 16644907238) (lf 16644907238)) (lf 3457393))) (node (node (node (lf 598057) (lf 112159514787892) (lf 598057) (lf 598057)) (node (lf 11476967565) (lf 136347898544168) (lf 11476967565) (lf 11476967565)) (node (lf 123159329751244) (lf 909808496441638932) (lf 123159329751244) (lf 123159329751244)) (node (lf 141303956185273) (lf 882806693175001126) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14027202705) (lf 1008918473160097803) (lf 14027202705) (lf 14027202705)) (node (lf 11437512784544503578646) (lf 837769590544482358) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241869901) (lf 7453340366678639755276) (lf 6241869901) (lf 6241869901)) (node (lf 3293467) (lf 1044949475510583358) (lf 3293467) (lf 3293467))) (node (node (lf 8043618171440365453450) (lf 8043600157037493141532) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015844126878) (lf 918836584336949306) (lf 105015844126878) (lf 105015844126878)) (node (lf 1859747) (lf 1044953870738587668) (lf 1859747) (lf 1859747)) (lf 3408201)) (node (node (lf 123156108132496) (lf 8456142888) (lf 123156108132496) (lf 123156108132496)) (node (lf 12101460473106039095364) (lf 8456421448) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 8523735119) (lf 1044943975536443418) (lf 8523735119) (lf 8523735119)) (lf 3187075)))) (node (node (node (node (lf 286731) (lf 9060401163) (lf 286731) (lf 286731)) (node (lf 55528894275589) (lf 102263037575208) (lf 55528894275589) (lf 55528894275589)) (node (lf 59928820162629) (lf 1117004865827684428) (lf 59928820162629) (lf 59928820162629)) (node (lf 974931) (lf 7969849211738563002400) (lf 974931) (lf 974931))) (node (node (lf 10537246853) (lf 102258876825611) (lf 10537246853) (lf 10537246853)) (node (lf 7449468967) (lf 1116994970222805044) (lf 7449468967) (lf 7449468967)) (node (lf 14094467220) (lf 6493920523659648335884) (lf 14094467220) (lf 14094467220)) (node (lf 14093884496544902398014) (lf 891813893100847152) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10537312389) (lf 1026940571136852058) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 1008906378532159542) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025195679) (lf 7969669061156398088212) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162411) (lf 1044949476047454278) (lf 3162411) (lf 3162411))) (node (node (lf 88521223348365) (lf 1116978477548437532) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235326147) (lf 5771952192) (lf 15235326147) (lf 15235326147)) (node (lf 65427854647335) (lf 6494001593950499291158) (lf 65427854647335) (lf 65427854647335)) (lf 3391835))) (node (node (node (lf 1335435) (lf 1116978478555529244) (lf 1335435) (lf 1335435)) (node (lf 127005338427555) (lf 8456306728) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436465227) (lf 1035947767908483158) (lf 5436465227) (lf 5436465227)) (node (lf 958565) (lf 8191327234213792120864) (lf 958565) (lf 958565))) (node (node (lf 1433745) (lf 5771886603) (lf 1433745) (lf 1433745)) (node (lf 35737416572945) (lf 126450682888244) (lf 35737416572945) (lf 35737416572945)) (node (lf 5973401673) (lf 8191029985643268849676) (lf 5973401673) (lf 5973401673)) (node (lf 3383707) (lf 891820490707484740) (lf 3383707) (lf 3383707))) (node (node (lf 2214780949) (lf 85765396955164) (lf 2214780949) (lf 2214780949)) (node (lf 105015911211163) (lf 8265123229802647207990) (lf 105015911211163) (lf 105015911211163)) (node (lf 12986944728738600452128) (lf 7305649324896429572116) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3522871)) (node (node (lf 4228112407) (lf 1008892084881113116) (lf 4228112407) (lf 4228112407)) (node (lf 13758931077) (lf 8456421440) (lf 13758931077) (lf 13758931077)) (node (lf 135805189808295) (lf 7969876227838769135638) (lf 135805189808295) (lf 135805189808295)) (lf 3424613))) (node (node (node (lf 11074117765) (lf 136348502523944) (lf 11074117765) (lf 11074117765)) (node (lf 12550791339) (lf 1035947767908483112) (lf 12550791339) (lf 12550791339)) (node (lf 16040714443) (lf 9150612001129799385178) (lf 16040714443) (lf 16040714443)) (node (lf 136356019617974) (lf 7674737337554715590692) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 5435957261) (lf 125353654517832) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 1026940568519524404) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825608357357895706) (lf 828755799320117260) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211543) (lf 127557845844056) (lf 3211543) (lf 3211543))) (node (node (lf 87421711769747) (lf 918820090991247388) (lf 87421711769747) (lf 87421711769747)) (node (lf 69823350956079) (lf 1026922976333267002) (lf 69823350956079) (lf 69823350956079)) (node (lf 1153045214162190496) (lf 7305793440084505690132) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3506497)) (node (node (lf 6509830173) (lf 1116978477951549468) (lf 6509830173) (lf 6509830173)) (node (lf 1035941177349128326) (lf 112155958018120) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040681643) (lf 7674566195271317061658) (lf 16040681643) (lf 16040681643)) (lf 3359091))) (node (node (node (lf 221195) (lf 119856096297012) (lf 221195) (lf 221195)) (node (lf 12685025421) (lf 918834384642424884) (lf 12685025421) (lf 12685025421)) (node (lf 123159329751184) (lf 936831194120192022) (lf 123159329751184) (lf 123159329751184)) (node (lf 1153058410315186360) (lf 972878685722574886) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1812127763) (lf 1117004865827602443) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091751) (lf 8043618185729653817398) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241755165) (lf 7969885229540465754124) (lf 6241755165) (lf 6241755165)) (node (lf 3440925) (lf 1071984267414585406) (lf 3440925) (lf 3440925))) (node (node (lf 18143888236557) (lf 819740902544556060) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926223028272) (lf 9150503897146556252218) (lf 175926223028272) (lf 175926223028272)) (node (lf 13134604257418382426180) (lf 7010456384819777716246) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3195211)) (node (node (lf 2885984291) (lf 918834384642424872) (lf 2885984291) (lf 2885984291)) (node (lf 12175202411205714526218) (lf 1117012562409111624) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040911023) (lf 7969732118148251156512) (lf 16040911023) (lf 16040911023)) (lf 3416479)))) (node (node (node (node (lf 548899) (lf 819740897712504843) (lf 548899) (lf 548899)) (node (lf 125355399856260) (lf 119852807749672) (lf 125355399856260) (lf 125355399856260)) (node (lf 100344827939107644646129676) (lf 8486484170782192386124) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811091) (lf 7674728328156437577760) (lf 811091) (lf 811091))) (node (node (lf 7526974222789667537028) (lf 102263641784378) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819243183) (lf 5771886644) (lf 12819243183) (lf 12819243183)) (node (lf 48934106488855) (lf 7305577262904345001996) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162371) (lf 7969876242132420296752) (lf 3162371) (lf 3162371))) (node (node (lf 5838659603) (lf 119855223881739) (lf 5838659603) (lf 5838659603)) (node (lf 16644513974) (lf 100064014434358) (lf 16644513974) (lf 16644513974)) (node (lf 1008928926708908190) (lf 7674539170375017906196) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309867) (lf 1044957172628963398) (lf 3309867) (lf 3309867))) (node (node (lf 846764701413228692) (lf 981870486714122268) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 14161633475) (lf 126450682888256) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777123) (lf 7305703369191469744150) (lf 131407277777123) (lf 131407277777123)) (lf 3539291))) (node (node (node (lf 1597603) (lf 9328558120) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 1026932871938015272) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302214727) (lf 1117015860944044118) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 1071984265401319456) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695883) (lf 125351036977163) (lf 1695883) (lf 1695883)) (node (lf 11215908654132681310224) (lf 981896874993221684) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8120967257) (lf 7010456379322219577356) (lf 8120967257) (lf 8120967257)) (node (lf 3178765) (lf 999906881764573252) (lf 3178765) (lf 3178765))) (node (node (lf 729111) (lf 918820090991149084) (lf 729111) (lf 729111)) (node (lf 855787295844155546) (lf 981884782781349942) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 141302345490649) (lf 7674593213570546450452) (lf 141302345490649) (lf 141302345490649)) (lf 3473723)) (node (node (lf 10805829783) (lf 8265123215508996046876) (lf 10805829783) (lf 10805829783)) (node (lf 1630279) (lf 1117012562409111616) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 7969885235038023893014) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424615))) (node (node (node (lf 13221798021) (lf 9329164328) (lf 13221798021) (lf 13221798021)) (node (lf 1532075) (lf 1035951066443415592) (lf 1532075) (lf 1532075)) (node (lf 1712209) (lf 1026943868799320160) (lf 1712209) (lf 1712209)) (node (lf 1693419988264583256) (lf 8191327236412815376420) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3288604689) (lf 136348502523976) (lf 3288604689) (lf 3288604689)) (node (lf 1387172460461703188) (lf 1026943867054456884) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610245001371) (lf 7969759128750899150860) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326231) (lf 7305793463174249873470) (lf 3326231) (lf 3326231))) (node (node (lf 120407060603027) (lf 1026906483658752028) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823216672815) (lf 918836583665827898) (lf 69823216672815) (lf 69823216672815)) (node (lf 15504023779) (lf 7969885233938512265236) (lf 15504023779) (lf 15504023779)) (lf 3227973)) (node (node (lf 4362346513) (lf 4832264232) (lf 4362346513) (lf 4362346513)) (node (lf 44535120453701) (lf 1035940071326974024) (lf 44535120453701) (lf 44535120453701)) (node (lf 15973564586) (lf 7674611231267590848538) (lf 15973564586) (lf 15973564586)) (lf 3252619))) (node (node (node (lf 1269899) (lf 136348770959412) (lf 1269899) (lf 1269899)) (node (lf 103365905563788) (lf 1026920777309929524) (lf 103365905563788) (lf 103365905563788)) (node (lf 1794259) (lf 118759604789336) (lf 1794259) (lf 1794259)) (node (lf 1040507) (lf 1044939578295173158) (lf 1040507) (lf 1040507))) (node (node (lf 14161191059) (lf 119852807929867) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 9150422830154240180278) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825498701915) (lf 1044946173620207628) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178785) (lf 1044943978355015748) (lf 3178785) (lf 3178785))) (node (node (lf 18143888187405) (lf 8043618171436002656284) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926222913568) (lf 1116994970223034426) (lf 175926222913568) (lf 175926222913568)) (node (lf 13134604257418382180388) (lf 828750302432985110) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3391821)) (node (node (lf 11476967587) (lf 1026920777309929512) (lf 11476967587) (lf 11476967587)) (node (lf 13893214411) (lf 1117015860944044104) (lf 13893214411) (lf 13893214411)) (node (lf 7449747505) (lf 1044926383752790048) (lf 7449747505) (lf 7449747505)) (lf 3539325)))) (node (node (node (node (lf 1204357) (lf 85766739034123) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 8456241192) (lf 56628540153895) (lf 56628540153895)) (node (lf 112713566560397) (lf 1008918475173527628) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023651) (lf 7674737335355692335136) (lf 2023651) (lf 2023651))) (node (node (lf 253963) (lf 1116994970222805003) (lf 253963) (lf 253963)) (node (lf 16040452267) (lf 126450682822708) (lf 16040452267) (lf 16040452267)) (node (lf 52232641372183) (lf 8191020978444014092300) (lf 52232641372183) (lf 52232641372183)) (node (lf 3252619) (lf 7969930285327948841008) (lf 3252619) (lf 3252619))) (node (node (lf 47832447049751) (lf 123153758814219) (lf 47832447049751) (lf 47832447049751)) (node (lf 1531963) (lf 8412634131997808754742) (lf 1531963) (lf 1531963)) (node (lf 53332690051153) (lf 6493974571253223391252) (lf 53332690051153) (lf 53332690051153)) (node (lf 3391797) (lf 8191327260602071187536) (lf 3391797) (lf 3391797))) (node (node (lf 1302559) (lf 1116978477548503068) (lf 1302559) (lf 1302559)) (node (lf 55530236715075) (lf 1026932871938015296) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407277777095) (lf 891813891356016662) (lf 131407277777095) (lf 131407277777095)) (lf 3375457))) (node (node (node (lf 172037) (lf 9328721960) (lf 172037) (lf 172037)) (node (lf 26940786663461) (lf 119852807929896) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731143) (lf 1117019159478976598) (lf 7449731143) (lf 7449731143)) (node (lf 8523800663) (lf 1044926384021225508) (lf 8523800663) (lf 8523800663))) (node (node (lf 1433759) (lf 9060728896) (lf 1433759) (lf 1433759)) (node (lf 3959857203) (lf 1117004865827602484) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 8191048000041778364428) (lf 1794139) (lf 1794139)) (node (lf 3293453) (lf 999907981276201030) (lf 3293453) (lf 3293453))) (node (node (lf 1261056276323024916) (lf 1026906483658653724) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 1548445) (lf 1026920779055136822) (lf 1548445) (lf 1548445)) (node (lf 141302345490593) (lf 7969786154746709934100) (lf 141302345490593) (lf 141302345490593)) (lf 3244351)) (node (node (lf 12819095707) (lf 981870489130188828) (lf 12819095707) (lf 12819095707)) (node (lf 56630151028807) (lf 1117015860944044096) (lf 56630151028807) (lf 56630151028807)) (node (lf 136355080093924) (lf 8191291199919214952470) (lf 136355080093924) (lf 136355080093924)) (lf 3309935))) (node (node (node (lf 335877) (lf 9060286516) (lf 335877) (lf 335877)) (node (lf 11879669925) (lf 1117018059967332392) (lf 11879669925) (lf 11879669925)) (node (lf 6510223433) (lf 1117019159881777254) (lf 6510223433) (lf 6510223433)) (node (lf 141303956299961) (lf 7305703377987562766374) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 11879456909) (lf 9329164360) (lf 11879456909) (lf 11879456909)) (node (lf 30239992635415) (lf 1117018059967332404) (lf 30239992635415) (lf 30239992635415)) (node (lf 122060489179290) (lf 936849886958714892) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162395) (lf 7969885257028256448574) (lf 3162395) (lf 3162395))) (node (node (lf 120409073868947) (lf 6863008536317934354460) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911309471) (lf 1026922976333332538) (lf 105015911309471) (lf 105015911309471)) (node (lf 1892579) (lf 7969930269934786052116) (lf 1892579) (lf 1892579)) (lf 3227975)) (node (node (lf 123705863938193) (lf 123151745187880) (lf 123705863938193) (lf 123705863938193)) (node (lf 5973286983) (lf 123151745466440) (lf 5973286983) (lf 5973286983)) (node (lf 893005) (lf 972878684917268506) (lf 893005) (lf 893005)) (lf 3449251))) (node (node (node (lf 9887580933094851559428) (lf 100059853537291) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3288719403) (lf 102258876825652) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 999913474338046032) (lf 14698569875) (lf 14698569875)) (node (lf 1007709) (lf 7969930279830390702118) (lf 1007709) (lf 1007709))) (node (node (lf 12013756563) (lf 136348502523990) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 981884780365217846) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909938767) (lf 8781650055176219508748) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162407) (lf 1044949475913236548) (lf 3162407) (lf 3162407))) (node (node (lf 10478164982626875817996) (lf 837755301054070812) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 5570601027) (lf 981886981804605498) (lf 5570601027) (lf 5570601027)) (node (lf 128108474179749) (lf 7969714098252183502870) (lf 128108474179749) (lf 128108474179749)) (lf 3211601)) (node (node (lf 12013854883) (lf 102258876825640) (lf 12013854883) (lf 12013854883)) (node (lf 14698537163) (lf 125352782102600) (lf 14698537163) (lf 14698537163)) (node (lf 202317522141232) (lf 882806692772347936) (lf 202317522141232) (lf 202317522141232)) (lf 3441023))))) (node (node (node (node (node (lf 286725) (lf 9060024331) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 1008908577555300392) (lf 1351717) (lf 1351717)) (node (lf 44535388921869) (lf 1008918473160179788) (lf 44535388921869) (lf 44535388921869)) (node (lf 958515) (lf 127555698163744) (lf 958515) (lf 958515))) (node (node (lf 10537279629) (lf 1008906378532012043) (lf 10537279629) (lf 10537279629)) (node (lf 4228243499) (lf 1008908577555300404) (lf 4228243499) (lf 4228243499)) (node (lf 14497235140) (lf 6051198665889813790732) (lf 14497235140) (lf 14497235140)) (node (lf 69826438225983) (lf 972878685991010346) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 29139004465171) (lf 1008926169741606923) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651925158) (lf 918834384642572342) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 105784551419033653416149022) (lf 7231799298206673846292) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326247) (lf 1044946177512521798) (lf 3326247) (lf 3326247))) (node (node (lf 103914654638235) (lf 1008892084880932892) (lf 103914654638235) (lf 103914654638235)) (node (lf 13356277955) (lf 1035930177333149754) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 828752501456273430) (lf 1892455) (lf 1892455)) (lf 3424599))) (node (node (node (lf 1335431) (lf 981870490002604060) (lf 1335431) (lf 1335431)) (node (lf 10847144912193109426215) (lf 125351037042728) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 112713499443340) (lf 1035940072937799756) (lf 112713499443340) (lf 112713499443340)) (node (lf 1728691) (lf 7969930276531855818784) (lf 1728691) (lf 1728691))) (node (node (lf 1187979) (lf 9328721984) (lf 1187979) (lf 1187979)) (node (lf 35737416622121) (lf 119852807815220) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526963769431) (lf 7305586270103599759372) (lf 66526963769431) (lf 66526963769431)) (node (lf 3482023) (lf 972881985465417790) (lf 3482023) (lf 3482023))) (node (node (lf 100065692762246) (lf 126452897923174) (lf 100065692762246) (lf 100065692762246)) (node (lf 11585104749883086422042) (lf 1026920777310191670) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332287299617) (lf 7969714097152671875092) (lf 53332287299617) (lf 53332287299617)) (lf 3359031)) (node (node (lf 2080595991) (lf 8486421093999130017820) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311491) (lf 123151745466432) (lf 125907840311491) (lf 125907840311491)) (node (lf 127008828350631) (lf 7969849206241004863510) (lf 127008828350631) (lf 127008828350631)) (lf 3514795))) (node (node (node (lf 4630618117) (lf 123154631229480) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 8456421416) (lf 1400875) (lf 1400875)) (node (lf 16040730831) (lf 9150593986731289870426) (lf 16040730831) (lf 16040730831)) (node (lf 16712130791) (lf 855785095276511268) (lf 16712130791) (lf 16712130791))) (node (node (lf 139277) (lf 123154362794056) (lf 139277) (lf 139277)) (node (lf 12550856883) (lf 136347495612468) (lf 12550856883) (lf 12550856883)) (node (lf 52232909840411) (lf 7969714092754625363980) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 999913478834339920) (lf 3260687) (lf 3260687))) (node (node (lf 85232590831888008332066826) (lf 837755296490618908) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956091) (lf 918836583665762362) (lf 69823350956091) (lf 69823350956091)) (node (lf 1153045214564909264) (lf 999900282278887444) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3408193)) (node (node (lf 1318945) (lf 9150611967044938924060) (lf 1318945) (lf 1318945)) (node (lf 12027736550504854519879) (lf 1117019159478976576) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 16644907236) (lf 6272613645666841002010) (lf 16644907236) (lf 16644907236)) (lf 3482023))) (node (node (node (lf 1188989886728896516) (lf 9060401204) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 12684976269) (lf 837769590141796404) (lf 12684976269) (lf 12684976269)) (node (lf 1008921229322190992) (lf 936830094205911060) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 141303956054201) (lf 891813892429758502) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 936845490254913676) (lf 1026932871938015243) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 11437512780695877238806) (lf 837769591081353270) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241869853) (lf 8191210129628363997196) (lf 6241869853) (lf 6241869853)) (node (lf 3326235) (lf 8191327250706466537534) (lf 3326235) (lf 3326235))) (node (node (lf 8043618172539877081226) (lf 8264961085922410414108) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015575691422) (lf 8043699252721969889338) (lf 105015575691422) (lf 105015575691422)) (node (lf 1876069) (lf 1044957169273520148) (lf 1876069) (lf 1876069)) (lf 3424585)) (node (node (lf 123156108116112) (lf 837769590141796392) (lf 123156108116112) (lf 123156108116112)) (node (lf 1663051) (lf 1008926169741606984) (lf 1663051) (lf 1663051)) (node (lf 8523735087) (lf 1044949473094664218) (lf 8523735087) (lf 8523735087)) (lf 3219847)))) (node (node (node (node (lf 548875) (lf 9060728843) (lf 548875) (lf 548875)) (node (lf 10773348921001831055364) (lf 4832362536) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535388872717) (lf 112158642454604) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 8191210140623480274976) (lf 974899) (lf 974899))) (node (node (lf 112710479093893) (lf 102263641669690) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449600047) (lf 102263037575220) (lf 7449600047) (lf 7449600047)) (node (lf 14497120404) (lf 828743704692031500) (lf 14497120404) (lf 14497120404)) (node (lf 14093884496544365527102) (lf 972878686393663536) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 85771907383428) (lf 1117012562409111563) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653868811560468630) (lf 1026920777310076982) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160269373646) (lf 8191029990041315360788) (lf 123160269373646) (lf 123160269373646)) (node (lf 3195179) (lf 8191327255104513048646) (lf 3195179) (lf 3195179))) (node (node (lf 103914654638229) (lf 85770363207708) (lf 103914654638229) (lf 103914654638229)) (node (lf 13624729795) (lf 119852807815232) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219142) (lf 828753600967917590) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3440987))) (node (node (node (lf 1597579) (lf 1116978477548142603) (lf 1597579) (lf 1597579)) (node (lf 127005875298467) (lf 112155958018088) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465223) (lf 1117012562409111638) (lf 5436465223) (lf 5436465223)) (node (lf 958517) (lf 1044953871543894048) (lf 958517) (lf 958517))) (node (node (lf 1695889) (lf 119852807749643) (lf 1695889) (lf 1695889)) (node (lf 4362477609) (lf 136347495497780) (lf 4362477609) (lf 4362477609)) (node (lf 8120901719) (lf 8781325796003048243212) (lf 8120901719) (lf 8120901719)) (node (lf 3178761) (lf 909834889216999492) (lf 3178761) (lf 3178761))) (node (node (lf 188437) (lf 837755296490520604) (lf 188437) (lf 188437)) (node (lf 102816351084699) (lf 8412697182392592056374) (lf 102816351084699) (lf 102816351084699)) (node (lf 12986944728738332016672) (lf 7674584206371291693076) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3359035)) (node (node (lf 6375596055) (lf 1026906483659030556) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311429) (lf 1008926169741606976) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870068535266394310) (lf 8191237156723686408214) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457381))) (node (node (node (lf 13221601413) (lf 136347495235595) (lf 13221601413) (lf 13221601413)) (node (lf 1433771) (lf 1117012562409111592) (lf 1433771) (lf 1433771)) (node (lf 14966972615) (lf 1026940570264436826) (lf 14966972615) (lf 14966972615)) (node (lf 2039929) (lf 7969885242734605287460) (lf 2039929) (lf 2039929))) (node (node (lf 270353) (lf 126452897726536) (lf 270353) (lf 270353)) (node (lf 12550824083) (lf 1035947767908483124) (lf 12550824083) (lf 12550824083)) (node (lf 104576584816600607743361050) (lf 7010528436916257636364) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227927) (lf 1071975470918910040) (lf 3227927) (lf 3227927))) (node (node (lf 102815008792731) (lf 85767678754844) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823350956063) (lf 1035930175722225722) (lf 69823350956063) (lf 69823350956063)) (node (lf 1859683) (lf 7674728321559367811092) (lf 1859683) (lf 1859683)) (lf 3522881)) (node (node (lf 35736342732817) (lf 100059182432296) (lf 35736342732817) (lf 35736342732817)) (node (lf 126457193447558) (lf 981896874993221704) (lf 126457193447558) (lf 126457193447558)) (node (lf 15235375275) (lf 7969714100451206758426) (lf 15235375275) (lf 15235375275)) (lf 3391859))) (node (node (node (lf 352267) (lf 123154631229492) (lf 352267) (lf 352267)) (node (lf 12684927117) (lf 100061329932340) (lf 12684927117) (lf 12684927117)) (node (lf 123159329734800) (lf 909815093511405600) (lf 123159329734800) (lf 123159329734800)) (node (lf 1153058410315055288) (lf 999900283486847014) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10134659219) (lf 1117004867103031372) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 8264979114614571089974) (lf 105015777091735) (lf 105015777091735)) (node (lf 12839366271999406604316) (lf 8191246158425383026700) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3473693) (lf 7674737355146901635140) (lf 3473693) (lf 3473693))) (node (node (lf 51129505521691) (lf 837755296893321244) (lf 51129505521691) (lf 51129505521691)) (node (lf 175926223028256) (lf 918836587021303866) (lf 175926223028256) (lf 175926223028256)) (node (lf 13134604257418382426148) (lf 7969687076654419230742) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3244363)) (node (node (lf 2886000675) (lf 100061329932328) (lf 2886000675) (lf 2886000675)) (node (lf 12175256455500821782538) (lf 119855223881800) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 131407076245678) (lf 1044925284241145888) (lf 131407076245678) (lf 131407076245678)) (lf 3441021)))) (node (node (node (node (lf 9518817198302440800260) (lf 819740903416971292) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 1368103) (lf 123151745286184) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114897932) (lf 9150566957436944203852) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 811059) (lf 7969876233336327274528) (lf 811059) (lf 811059))) (node (node (lf 139275) (lf 102260353220619) (lf 139275) (lf 139275)) (node (lf 16040468655) (lf 119852807749684) (lf 16040468655) (lf 16040468655)) (node (lf 52232641470535) (lf 7453151215494289850380) (lf 52232641470535) (lf 52232641470535)) (node (lf 3187075) (lf 7674737344151785357360) (lf 3187075) (lf 3187075))) (node (node (lf 3691241495) (lf 1026943867054456843) (lf 3691241495) (lf 3691241495)) (node (lf 16644513974) (lf 918834385313693750) (lf 16644513974) (lf 16644513974)) (node (lf 123160269275294) (lf 7969687075554907602964) (lf 123160269275294) (lf 123160269275294)) (node (lf 3178801) (lf 1044949476315889738) (lf 3178801) (lf 3178801))) (node (node (lf 846764701413228684) (lf 1008892084880998428) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15235375299) (lf 136347495497792) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643271) (lf 7969786155846221561878) (lf 128108608643271) (lf 128108608643271)) (lf 3178845))) (node (node (node (lf 7158066364012550996100) (lf 100059182333963) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 1035940071326973992) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989323) (lf 123153758814294) (lf 6375989323) (lf 6375989323)) (node (lf 8121147479) (lf 828753601907441700) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302663) (lf 136348502523968) (lf 1302663) (lf 1302663)) (node (lf 11879694480) (lf 1008918473160097844) (lf 11879694480) (lf 11879694480)) (node (lf 8120901705) (lf 7453178237092054122508) (lf 8120901705) (lf 8120901705)) (node (lf 3195149) (lf 127556503666756) (lf 3195149) (lf 3195149))) (node (node (lf 270357) (lf 85767678656540) (lf 270357) (lf 270357)) (node (lf 846779546229620890) (lf 1008906380545622070) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123710025179297) (lf 7969741118750436147220) (lf 123710025179297) (lf 123710025179297)) (lf 3506491)) (node (node (lf 12819112095) (lf 8412697168098940895260) (lf 12819112095) (lf 12819112095)) (node (lf 47833655337027) (lf 119855223881792) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076870068535266164902) (lf 8191246163922941165590) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457383))) (node (node (node (lf 1237127) (lf 100059182432267) (lf 1237127) (lf 1237127)) (node (lf 11745452195) (lf 1117015860944044072) (lf 11745452195) (lf 11745452195)) (node (lf 5436465225) (lf 1117015861346893920) (lf 5436465225) (lf 5436465225)) (node (lf 206716307144792) (lf 1044957170347261988) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 5436088337) (lf 136347495497739) (lf 5436088337) (lf 5436088337)) (node (lf 11363716796102272647188) (lf 1035951066443415604) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 120410684874907) (lf 8191120057635816423436) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408153) (lf 7674728344649111994430) (lf 3408153) (lf 3408153))) (node (node (lf 120409073885339) (lf 1035913683047710748) (lf 120409073885339) (lf 120409073885339)) (node (lf 96111964126363120197550110) (lf 102260353335354) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1876195) (lf 8191246162823429537812) (lf 1876195) (lf 1876195)) (lf 3342661)) (node (node (lf 6510092321) (lf 112155286732840) (lf 6510092321) (lf 6510092321)) (node (lf 4899528773) (lf 1117004865827602504) (lf 4899528773) (lf 4899528773)) (node (lf 15168258218) (lf 8191120065332397817882) (lf 15168258218) (lf 15168258218)) (lf 3375481))) (node (node (node (lf 1400971) (lf 9060728884) (lf 1400971) (lf 1400971)) (node (lf 103365502861452) (lf 1035927976698888244) (lf 103365502861452) (lf 103365502861452)) (node (lf 1728707) (lf 118759604838488) (lf 1728707) (lf 1728707)) (node (lf 1007707) (lf 7969876236634862157862) (lf 1007707) (lf 1007707))) (node (node (lf 10403111059) (lf 123154362794070) (lf 10403111059) (lf 10403111059)) (node (lf 135802102669463) (lf 837769594705231926) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332690001999) (lf 8781559983183671934988) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277089) (lf 1044946177378304068) (lf 3277089) (lf 3277089))) (node (node (lf 51129505521685) (lf 8412553052910864777244) (lf 51129505521685) (lf 51129505521685)) (node (lf 1597507) (lf 102263037804602) (lf 1597507) (lf 1597507)) (node (lf 128108474425541) (lf 7010483406417541988374) (lf 128108474425541) (lf 128108474425541)) (lf 3457357)) (node (node (lf 12013838499) (lf 1035927976698888232) (lf 12013838499) (lf 12013838499)) (node (lf 120410282221763) (lf 123153758814280) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315529777) (lf 7969786161343779700768) (lf 7315529777) (lf 7315529777)) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 918820090991050763) (lf 1335429) (lf 1335429)) (node (lf 56628540137507) (lf 112155286896680) (lf 56628540137507) (lf 56628540137507)) (node (lf 114912724033677) (lf 8486529206778466173004) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023635) (lf 7969885240535582031904) (lf 2023635) (lf 2023635))) (node (node (lf 385035) (lf 1116994971498381370) (lf 385035) (lf 385035)) (node (lf 12819226791) (lf 136347495432244) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151174) (lf 1044916486805815308) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293443) (lf 8191327243009885143088) (lf 3293443) (lf 3293443))) (node (node (lf 10256777044239291965458) (lf 1117018059967332363) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 34638576050203) (lf 8486421108292781178934) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018385) (lf 828750302298767380) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424565) (lf 1044953874765119568) (lf 3424565) (lf 3424565))) (node (node (lf 2214846491) (lf 85770363273244) (lf 2214846491) (lf 2214846491)) (node (lf 55530505183301) (lf 1035940071326974016) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777063) (lf 936849887629803542) (lf 131407277777063) (lf 131407277777063)) (lf 3408225))) (node (node (node (lf 303109) (lf 112159246352424) (lf 303109) (lf 303109)) (node (lf 2751782949) (lf 123151745466408) (lf 2751782949) (lf 2751782949)) (node (lf 7449862223) (lf 126452293746774) (lf 7449862223) (lf 7449862223)) (node (lf 8523800631) (lf 828759099465662500) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695903) (lf 8456241163) (lf 1695903) (lf 1695903)) (node (lf 3557187619) (lf 112158642372660) (lf 3557187619) (lf 3557187619)) (node (lf 52233044189259) (lf 8781343810401557757964) (lf 52233044189259) (lf 52233044189259)) (node (lf 3326221) (lf 127556637884486) (lf 3326221) (lf 3326221))) (node (node (lf 1269787) (lf 1035913683047612444) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 9150620988537844842550) (lf 1564735) (lf 1564735)) (node (lf 141302345441489) (lf 855785094202769428) (lf 141302345441489) (lf 141302345441489)) (lf 3277119)) (node (node (lf 14966579355) (lf 8412724189696705167388) (lf 14966579355) (lf 14966579355)) (node (lf 56630687899719) (lf 123153758814272) (lf 56630687899719) (lf 56630687899719)) (node (lf 136355080093924) (lf 8191327228716233981974) (lf 136355080093924) (lf 136355080093924)) (lf 3375473))) (node (node (node (lf 598021) (lf 4832264203) (lf 598021) (lf 598021)) (node (lf 12685025451) (lf 125352782102568) (lf 12685025451) (lf 12685025451)) (node (lf 101553310987325458780586000) (lf 720652914045222924) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 136905775456473) (lf 7969786164642314584102) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14026940557) (lf 112159246434380) (lf 14026940557) (lf 14026940557)) (node (lf 34638307581975) (lf 125352782102580) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410617757850) (lf 972878683977744396) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195163) (lf 1044943977952362558) (lf 3195163) (lf 3195163))) (node (node (lf 6862900449933387776138) (lf 819740898383806492) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 860289795624386718) (lf 1035930175722291258) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15504007363) (lf 8191291198819703324692) (lf 15504007363) (lf 15504007363)) (lf 3260743)) (node (node (lf 88521290514576) (lf 125351036878888) (lf 88521290514576) (lf 88521290514576)) (node (lf 5436416069) (lf 125351037157448) (lf 5436416069) (lf 5436416069)) (node (lf 7315693645) (lf 7674701303260138422298) (lf 7315693645) (lf 7315693645)) (lf 3473785))) (node (node (node (lf 81000833945388945089052676) (lf 100064618414134) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719399) (lf 102259413696564) (lf 3288719399) (lf 3288719399)) (node (lf 14564352197) (lf 999913474740699216) (lf 14564352197) (lf 14564352197)) (node (lf 893021) (lf 1044949473899970598) (lf 893021) (lf 893021))) (node (node (lf 14161240211) (lf 136347495612427) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 1026920777310011446) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825364451415) (lf 5903633724897170210836) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211559) (lf 8191327254005001420868) (lf 3211559) (lf 3211559))) (node (node (lf 10478164980977407000588) (lf 85766739329052) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5033746499) (lf 9150593969139103825978) (lf 5033746499) (lf 5033746499)) (node (lf 127558718603460) (lf 8191075027137100775446) (lf 127558718603460) (lf 127558718603460)) (lf 3244369)) (node (node (lf 15235080355) (lf 102259413696552) (lf 15235080355) (lf 15235080355)) (node (lf 14698504387) (lf 1117019159478976584) (lf 14698504387) (lf 14698504387)) (node (lf 202317387923504) (lf 891813892027105312) (lf 202317387923504) (lf 202317387923504)) (lf 3473791))))) (node (node (node (node (node (lf 548869) (lf 102263641554955) (lf 548869) (lf 548869)) (node (lf 55528894275619) (lf 1026922976333217832) (lf 55528894275619) (lf 55528894275619)) (node (lf 42336231399437) (lf 1026932871938097228) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007735) (lf 1071957877122252832) (lf 1007735) (lf 1007735))) (node (node (lf 112710479126669) (lf 1116992771199516683) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468971) (lf 1026922976333217844) (lf 7449468971) (lf 7449468971)) (node (lf 14497235092) (lf 6124985642184786214924) (lf 14497235092) (lf 14497235092)) (node (lf 14093884496544902529118) (lf 127555698245674) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3557007381) (lf 1008926172627337306) (lf 3557007381) (lf 3557007381)) (node (lf 9076653869361651925142) (lf 100061330079798) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 105785658228184424664121374) (lf 7305586274501646270484) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3408169) (lf 7969930297422576746566) (lf 3408169) (lf 3408169))) (node (node (lf 86322065875085) (lf 1026906483658850332) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 1116994970625966138) (lf 13624713411) (lf 13624713411)) (node (lf 56631493189671) (lf 7305649325995941199894) (lf 56631493189671) (lf 56631493189671)) (lf 3490135))) (node (node (node (lf 1597575) (lf 1008892084880637963) (lf 1597575) (lf 1597575)) (node (lf 10847144912193109418018) (lf 126450682888232) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 114362968211596) (lf 1117004866230616140) (lf 114362968211596) (lf 114362968211596)) (node (lf 135255098540210) (lf 8191291205416773091360) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1187975) (lf 112155286831115) (lf 1187975) (lf 1187975)) (node (lf 3288719401) (lf 123151745351732) (lf 3288719401) (lf 3288719401)) (node (lf 6510288983) (lf 7453160222693544607756) (lf 6510288983) (lf 6510288983)) (node (lf 3514795) (lf 127556101013566) (lf 3514795) (lf 3514795))) (node (node (lf 100066162565254) (lf 136347898544139) (lf 100066162565254) (lf 100066162565254)) (node (lf 105016045559979) (lf 1116992771199778870) (lf 105016045559979) (lf 105016045559979)) (node (lf 12986944728738600517712) (lf 8191075026037589147668) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408183)) (node (node (lf 4228112411) (lf 9150503880653881835548) (lf 4228112411) (lf 4228112411)) (node (lf 15369543875) (lf 125351037157440) (lf 15369543875) (lf 15369543875)) (node (lf 135805726941383) (lf 7305793441184017317910) (lf 135805726941383) (lf 135805726941383)) (lf 3375461))) (node (node (node (lf 2483200005) (lf 126450682626059) (lf 2483200005) (lf 2483200005)) (node (lf 10994520702000933650442) (lf 1008926169741606952) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893198023) (lf 1008926171754922074) (lf 13893198023) (lf 13893198023)) (node (lf 16712130743) (lf 972878685588357156) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214731789) (lf 123154631229512) (lf 2214731789) (lf 2214731789)) (node (lf 12282388643) (lf 8456421428) (lf 12282388643) (lf 12282388643)) (node (lf 104576584825608357357961290) (lf 828753600296828940) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293455) (lf 127557308973136) (lf 3293455) (lf 3293455))) (node (node (lf 85232590957989897477251082) (lf 85766202359836) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356211743) (lf 102260353269818) (lf 35738356211743) (lf 35738356211743)) (node (lf 1013431976446263456) (lf 127555698065428) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3440961)) (node (node (lf 4362346527) (lf 1026906485403975708) (lf 4362346527) (lf 4362346527)) (node (lf 12027736550504854511682) (lf 126452293746752) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040878283) (lf 828750302701420570) (lf 16040878283) (lf 16040878283)) (lf 3506545))) (node (node (node (lf 1138699) (lf 5771788299) (lf 1138699) (lf 1138699)) (node (lf 12685025445) (lf 100059853537332) (lf 12685025445) (lf 12685025445)) (node (lf 114912791199888) (lf 936830094608564244) (lf 114912791199888) (lf 114912791199888)) (node (lf 136904835801273) (lf 909828290939273254) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1204243) (lf 1026932874555457612) (lf 1204243) (lf 1204243)) (node (lf 105015777091763) (lf 7527109351664846848054) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510321741) (lf 8191237151226128269324) (lf 6510321741) (lf 6510321741)) (node (lf 3375389) (lf 1044953873557159998) (lf 3375389) (lf 3375389))) (node (node (lf 1286173) (lf 8412535038512355262492) (lf 1286173) (lf 1286173)) (node (lf 860289795624386718) (lf 8412634134196832010298) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 59930162520133) (lf 5903651740395191353366) (lf 59930162520133) (lf 59930162520133)) (lf 3457353)) (node (node (lf 1335331) (lf 100059853537320) (lf 1335331) (lf 1335331)) (node (lf 50033081294923) (lf 1026940568519524424) (lf 50033081294923) (lf 50033081294923)) (node (lf 13503584176538181550126) (lf 1044953871141240858) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3375485)))) (node (node (node (node (lf 286739) (lf 85764591550475) (lf 286739) (lf 286739)) (node (lf 15369281699) (lf 112155286831144) (lf 15369281699) (lf 15369281699)) (node (lf 100344827939109294114947140) (lf 8265123241897275113548) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1007715) (lf 1044939577892519968) (lf 1007715) (lf 1007715))) (node (node (lf 13758472325) (lf 102259413696523) (lf 13758472325) (lf 13758472325)) (node (lf 11879702699) (lf 4832362548) (lf 11879702699) (lf 11879702699)) (node (lf 52232775721031) (lf 7010429357724455305228) (lf 52232775721031) (lf 52232775721031)) (node (lf 17249018081) (lf 127555698294832) (lf 17249018081) (lf 17249018081))) (node (node (lf 1237015) (lf 1117012563684425818) (lf 1237015) (lf 1237015)) (node (lf 1515702) (lf 1035927976699035702) (lf 1515702) (lf 1515702)) (node (lf 1008928926708908190) (lf 1044917586854330388) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244331) (lf 1044953874094030918) (lf 3244331) (lf 3244331))) (node (node (lf 103914654638221) (lf 918820090991411228) (lf 103914654638221) (lf 103914654638221)) (node (lf 14161600707) (lf 123151745351744) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012121219110) (lf 7305658333195195957270) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3473755))) (node (node (node (lf 1335443) (lf 85770967695388) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 981896874993221672) (lf 127005875364007) (lf 127005875364007)) (node (lf 6376005711) (lf 119855223881814) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 8781623044573571514400) (lf 2023543) (lf 2023543))) (node (node (lf 1302667) (lf 119856096297024) (lf 1302667) (lf 1302667)) (node (lf 3288670225) (lf 8456306740) (lf 3288670225) (lf 3288670225)) (node (lf 66526963769417) (lf 6272586616372495335436) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211529) (lf 936856486981271620) (lf 3211529) (lf 3211529))) (node (node (lf 270359) (lf 85766202261532) (lf 270359) (lf 270359)) (node (lf 855787295844221098) (lf 8486484158687564480566) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12986944727638820388896) (lf 828753600833699860) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3391803)) (node (node (lf 6375858207) (lf 1116978477548617756) (lf 6375858207) (lf 6375858207)) (node (lf 15369543813) (lf 1026940568519524416) (lf 15369543813) (lf 15369543813)) (node (lf 9076870068535266394278) (lf 1044942875756363798) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359079))) (node (node (node (lf 11074183301) (lf 136348770959400) (lf 11074183301) (lf 11074183301)) (node (lf 12550758563) (lf 119855223881768) (lf 12550758563) (lf 12550758563)) (node (lf 16040714439) (lf 9150621008329054142554) (lf 16040714439) (lf 16040714439)) (node (lf 1693419988264583256) (lf 7969930278730879074340) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 401425) (lf 126450682888203) (lf 401425) (lf 401425)) (node (lf 837769598262853778) (lf 1117012562409111604) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584825607806998102042) (lf 7305676342096147333132) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3277079) (lf 127558248497246) (lf 3277079) (lf 3277079))) (node (node (lf 120407194837147) (lf 981870486713958428) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576148527) (lf 1116994970222854202) (lf 34638576148527) (lf 34638576148527)) (node (lf 6913040483) (lf 7453376399873705295892) (lf 6913040483) (lf 6913040483)) (lf 3547567)) (node (node (lf 53328528777233) (lf 102258474123304) (lf 53328528777233) (lf 53328528777233)) (node (lf 126457663250566) (lf 1008918473160097864) (lf 126457663250566) (lf 126457663250566)) (node (lf 15973761226) (lf 828753601236353050) (lf 15973761226) (lf 15973761226)) (lf 3424627))) (node (node (node (lf 614411) (lf 125351036878859) (lf 614411) (lf 614411)) (node (lf 103365905563812) (lf 981884780365135924) (lf 103365905563812) (lf 103365905563812)) (node (lf 1728595) (lf 936836691275677728) (lf 1728595) (lf 1728595)) (node (lf 1121531562716496056) (lf 127555698212902) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10403094675) (lf 112158642372619) (lf 10403094675) (lf 10403094675)) (node (lf 135802505339063) (lf 8412553067204515938358) (lf 135802505339063) (lf 135802505339063)) (node (lf 1826911) (lf 8781541968785162420236) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 7969885260326791331908) (lf 3490077) (lf 3490077))) (node (node (lf 15944730714125) (lf 837755297430192156) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441187619047604256) (lf 981886979388653626) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13134604253569890156580) (lf 6051252714582900473878) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3342667)) (node (node (lf 3422904355) (lf 981884780365135912) (lf 3422904355) (lf 3422904355)) (node (lf 12175256455500754599946) (lf 1026943867054456904) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449976913) (lf 828753601639006240) (lf 7449976913) (lf 7449976913)) (lf 3473789)))) (node (node (node (node (lf 1106053) (lf 837755296490422283) (lf 1106053) (lf 1106053)) (node (lf 30239321546787) (lf 125351036977192) (lf 30239321546787) (lf 30239321546787)) (node (lf 114912724082885) (lf 8412724216084984234060) (lf 114912724082885) (lf 114912724082885)) (node (lf 679987) (lf 8191237162221244547104) (lf 679987) (lf 679987))) (node (node (lf 253969) (lf 981886979388424203) (lf 253969) (lf 253969)) (node (lf 11745452199) (lf 123151745286196) (lf 11745452199) (lf 11745452199)) (node (lf 47834326425623) (lf 7674512144379207122956) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195139) (lf 7969885249331675054128) (lf 3195139) (lf 3195139))) (node (node (lf 5838725143) (lf 1117015860944044043) (lf 5838725143) (lf 5838725143)) (node (lf 16644513974) (lf 8043699250522946633782) (lf 16644513974) (lf 16644513974)) (node (lf 122610177917086) (lf 6051252713483388846100) (lf 122610177917086) (lf 122610177917086)) (node (lf 3260721) (lf 1044953874362466378) (lf 3260721) (lf 3260721))) (node (node (lf 846763051944411276) (lf 1026906483658915868) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8338874188302428700867) (lf 8456306752) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608643239) (lf 855785094336987158) (lf 128108608643239) (lf 128108608643239)) (lf 3277151))) (node (node (node (lf 1089541) (lf 102258474024971) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652230) (lf 1117004865827602472) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731147) (lf 1117018059967332438) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 7305658340891777351716) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433735) (lf 136347495432203) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 1026932871938015284) (lf 1466419) (lf 1466419)) (node (lf 16711950553) (lf 7674539165976971395084) (lf 16711950553) (lf 16711950553)) (node (lf 3244301) (lf 936857586492899398) (lf 3244301) (lf 3244301))) (node (node (lf 729109) (lf 981870486713860124) (lf 729109) (lf 729109)) (node (lf 1548475) (lf 8486529194683838267446) (lf 1548475) (lf 1548475)) (node (lf 141302345490641) (lf 7305703368091958116372) (lf 141302345490641) (lf 141302345490641)) (lf 3522875)) (node (node (lf 14966595743) (lf 8486484144393913319452) (lf 14966595743) (lf 14966595743)) (node (lf 56629748359235) (lf 1026943867054456896) (lf 56629748359235) (lf 56629748359235)) (node (lf 9076870067985174806694) (lf 1044943975268007958) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3260783))) (node (node (node (lf 1368199) (lf 102258474123275) (lf 1368199) (lf 1368199)) (node (lf 12550791339) (lf 123153758814248) (lf 12550791339) (lf 12550791339)) (node (lf 5436448841) (lf 9150621013826612281444) (lf 5436448841) (lf 5436448841)) (node (lf 141303956300009) (lf 828755801064947750) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 5436219409) (lf 136348770959432) (lf 5436219409) (lf 5436219409)) (node (lf 1387172460461588500) (lf 1117015860944044084) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122060489244874) (lf 8781415867995595816972) (lf 122060489244874) (lf 122060489244874)) (node (lf 3424537) (lf 7969876249829001691198) (lf 3424537) (lf 3424537))) (node (node (lf 120407194820755) (lf 1116978477548339228) (lf 120407194820755) (lf 120407194820755)) (node (lf 96114251522628260181950494) (lf 981886979388538938) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15369789635) (lf 1044943975133790228) (lf 15369789635) (lf 15369789635)) (lf 3162439)) (node (node (lf 87046201075363972919820304) (lf 5771788328) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 48933703852103) (lf 112158642372680) (lf 48933703852103) (lf 48933703852103)) (node (lf 130857051963562) (lf 882806692369694746) (lf 130857051963562) (lf 130857051963562)) (lf 3408249))) (node (node (node (lf 1663115) (lf 8456142859) (lf 1663115) (lf 1663115)) (node (lf 103365905514636) (lf 1116992771199516724) (lf 103365905514636) (lf 103365905514636)) (node (lf 1728659) (lf 15570763899) (lf 1728659) (lf 1728659)) (node (lf 1007675) (lf 7674737338654227218470) (lf 1007675) (lf 1007675))) (node (node (lf 12013723795) (lf 123151745466379) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841255) (lf 100060390490166) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825498701911) (lf 8191327223218675843084) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195173) (lf 7969930296323065118788) (lf 3195173) (lf 3195173))) (node (node (lf 10477894764999764770828) (lf 8486340029205837201436) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 4765294659) (lf 8412697184591615311930) (lf 4765294659) (lf 4765294659)) (node (lf 128108474425509) (lf 7305631311597431685142) (lf 128108474425509) (lf 128108474425509)) (lf 3490125)) (node (node (lf 15235063971) (lf 1116992771199516712) (lf 15235063971) (lf 15235063971)) (node (lf 13758980291) (lf 1035953265466703944) (lf 13758980291) (lf 13758980291)) (node (lf 202317522370640) (lf 1044931881311010848) (lf 202317522370640) (lf 202317522370640)) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 85770967367708) (lf 1597573) (lf 1597573)) (node (lf 10846928735012546469922) (lf 5771952168) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 114362968260804) (lf 9150611993433217990732) (lf 114362968260804) (lf 114362968260804)) (node (lf 2023603) (lf 8191246169420499304480) (lf 2023603) (lf 2023603))) (node (node (lf 647199) (lf 102263642112058) (lf 647199) (lf 647199)) (node (lf 16040452263) (lf 8456241204) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151126) (lf 8781316788803793485836) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3318163) (lf 882809992917844030) (lf 3318163) (lf 3318163))) (node (node (lf 100615985488019) (lf 1117018061242564708) (lf 100615985488019) (lf 100615985488019)) (node (lf 11585104751532957909034) (lf 9150503894947532996662) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690018337) (lf 7231844334202947633172) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473717) (lf 1044957173300052048) (lf 3473717) (lf 3473717))) (node (node (lf 2214846487) (lf 8043699236229295472668) (lf 2214846487) (lf 2214846487)) (node (lf 11953832472922519257092) (lf 1117004865827602496) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 135805324288199) (lf 972878684648833046) (lf 135805324288199) (lf 135805324288199)) (lf 3440993))) (node (node (node (lf 565253) (lf 9060401192) (lf 565253) (lf 565253)) (node (lf 3288670247) (lf 125351037157416) (lf 3288670247) (lf 3288670247)) (node (lf 14027448523) (lf 136347898544214) (lf 14027448523) (lf 14027448523)) (node (lf 7986798679) (lf 7305703376888051138596) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695919) (lf 9060401224) (lf 1695919) (lf 1695919)) (node (lf 3557187603) (lf 119852807929908) (lf 3557187603) (lf 3557187603)) (node (lf 52233044189211) (lf 6272613637970259607564) (lf 52233044189211) (lf 52233044189211)) (node (lf 3162383) (lf 936859785516154954) (lf 3162383) (lf 3162383))) (node (node (lf 50031738724379) (lf 1116978477548240924) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244535) (lf 1035927978309894198) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709622460577) (lf 891813891221798932) (lf 123709622460577) (lf 123709622460577)) (lf 3309887)) (node (node (lf 12819095703) (lf 8486511165991677591580) (lf 12819095703) (lf 12819095703)) (node (lf 56630687883331) (lf 1035953265466703936) (lf 56630687883331) (lf 56630687883331)) (node (lf 15638249700) (lf 1044953870872805398) (lf 15638249700) (lf 15638249700)) (lf 3408241))) (node (node (node (lf 335889) (lf 9328721972) (lf 335889) (lf 335889)) (node (lf 11879669901) (lf 1117019159478976552) (lf 11879669901) (lf 11879669901)) (node (lf 123709085573325) (lf 720652914447876108) (lf 123709085573325) (lf 123709085573325)) (node (lf 136905775456441) (lf 1044931881713664038) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11879587985) (lf 112155958018059) (lf 11879587985) (lf 11879587985)) (node (lf 65424633159703) (lf 1117019159478976564) (lf 65424633159703) (lf 65424633159703)) (node (lf 999919527894007962) (lf 127555697999884) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244315) (lf 7969930293024530235454) (lf 3244315) (lf 3244315))) (node (node (lf 8043492070650799079562) (lf 819740898920677404) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015844192430) (lf 1116994970222919738) (lf 105015844192430) (lf 105015844192430)) (node (lf 15504007331) (lf 1044949472692011028) (lf 15504007331) (lf 15504007331)) (lf 3293511)) (node (node (lf 1008894837821505680) (lf 126450682724392) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5973286981) (lf 126450683002952) (lf 5973286981) (lf 5973286981)) (node (lf 1957999) (lf 8781505947684724785178) (lf 1957999) (lf 1957999)) (lf 3506553))) (node (node (node (lf 9887797105876965343236) (lf 100064886849590) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4228259887) (lf 918836583665713204) (lf 4228259887) (lf 4228259887)) (node (lf 14564352149) (lf 5534689831825006821388) (lf 14564352149) (lf 14564352149)) (node (lf 1711434936395595868) (lf 8191327237512327004198) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 7748434236364146507923) (lf 9060728918) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322663) (lf 1035927976698970166) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825364451407) (lf 6124994653782087483412) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227943) (lf 1044953873959813188) (lf 3227943) (lf 3227943))) (node (node (lf 10478164982626875768844) (lf 918820090991345692) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 5570617411) (lf 9150611983537613340730) (lf 5570617411) (lf 5570617411)) (node (lf 127558718603428) (lf 1044923084546768918) (lf 127558718603428) (lf 127558718603428)) (lf 3342673)) (node (node (lf 12013887651) (lf 918836583665713192) (lf 12013887651) (lf 12013887651)) (node (lf 8043708269824413548682) (lf 126452293746760) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974965) (lf 936849888300892192) (lf 974965) (lf 974965)) (lf 3506559))))) (node (node (node (node (node (lf 155659) (lf 9060286475) (lf 155659) (lf 155659)) (node (lf 55528894308389) (lf 1116994970222805032) (lf 55528894308389) (lf 55528894308389)) (node (lf 51132727140421) (lf 1035940071327055948) (lf 51132727140421) (lf 51132727140421)) (node (lf 974947) (lf 7674701306558673305632) (lf 974947) (lf 974947))) (node (node (lf 13758505101) (lf 100064618856502) (lf 13758505101) (lf 13758505101)) (node (lf 4228243495) (lf 1035930175722176564) (lf 4228243495) (lf 4228243495)) (node (lf 118761350267028) (lf 6272559594774731063308) (lf 118761350267028) (lf 118761350267028)) (node (lf 14093884496544902529086) (lf 855785096081817648) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10537312403) (lf 1026940568519524363) (lf 10537312403) (lf 10537312403)) (node (lf 9076626847213796245654) (lf 981884780365283382) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025195727) (lf 7674521155976508391444) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457321) (lf 8191291226307494019142) (lf 3457321) (lf 3457321))) (node (node (lf 103914386186389) (lf 1035913683047809052) (lf 103914386186389) (lf 103914386186389)) (node (lf 14161584323) (lf 112155286896704) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 7969732112650693017622) (lf 61029808136231) (lf 61029808136231)) (lf 3359067))) (node (node (node (lf 1204363) (lf 1026906483658555403) (lf 1204363) (lf 1204363)) (node (lf 100617059360931) (lf 136347495497768) (lf 100617059360931) (lf 100617059360931)) (node (lf 1695823) (lf 1026940568519524438) (lf 1695823) (lf 1695823)) (node (lf 991349) (lf 1044949473497317408) (lf 991349) (lf 991349))) (node (node (lf 1302673) (lf 9060401216) (lf 1302673) (lf 1302673)) (node (lf 4362477615) (lf 125351037042740) (lf 4362477615) (lf 4362477615)) (node (lf 66526426882121) (lf 7969669056758351577100) (lf 66526426882121) (lf 66526426882121)) (node (lf 3547567) (lf 1071961177267748926) (lf 3547567) (lf 3547567))) (node (node (lf 819742003734659206) (lf 136348771008632) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911276699) (lf 100064014549046) (lf 105015911276699) (lf 105015911276699)) (node (lf 12986944728738600517664) (lf 1044923084412551188) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3424567)) (node (node (lf 6375596059) (lf 981870486714236956) (lf 6375596059) (lf 6375596059)) (node (lf 15369609413) (lf 136347495612480) (lf 15369609413) (lf 15369609413)) (node (lf 131407143297191) (lf 7674728322658879438870) (lf 131407143297191) (lf 131407143297191)) (lf 3391845))) (node (node (node (lf 10000375941) (lf 126453166161960) (lf 10000375941) (lf 10000375941)) (node (lf 1342097980609806346) (lf 1026940568519524392) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14966972619) (lf 8486529214475047567450) (lf 14966972619) (lf 14966972619)) (node (lf 16577781943) (lf 127555698196516) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473613) (lf 125353386082376) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 1008926169741606964) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357961242) (lf 8191102043237306908684) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326223) (lf 999917876880851032) (lf 3326223) (lf 3326223))) (node (node (lf 85232590957989897410068490) (lf 85766739230748) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956087) (lf 981886979388473402) (lf 69823350956087) (lf 69823350956087)) (node (lf 1153045214564909216) (lf 1044939577087213588) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3473729)) (node (node (lf 4362346525) (lf 9150620974244193681436) (lf 4362346525) (lf 4362346525)) (node (lf 113263053914246) (lf 136347898544192) (lf 113263053914246) (lf 113263053914246)) (node (lf 16040878251) (lf 7010483408616565243930) (lf 16040878251) (lf 16040878251)) (lf 3539313))) (node (node (node (lf 106507) (lf 119852807651339) (lf 106507) (lf 106507)) (node (lf 11879620749) (lf 100060390408244) (lf 11879620749) (lf 11879620749)) (node (lf 1008921229322190992) (lf 909809595953266710) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1153058410315186392) (lf 936849888703545382) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1812111379) (lf 1035940073810214988) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957927) (lf 837769592020877366) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321693) (lf 7453376395475658784780) (lf 6510321693) (lf 6510321693)) (node (lf 3391773) (lf 1044957172092092478) (lf 3391773) (lf 3391773))) (node (node (lf 18143888236565) (lf 9150404801462079504412) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 8486421110491804434490) (lf 35738356162593) (lf 35738356162593)) (node (lf 59930162520101) (lf 6272586621870053474326) (lf 59930162520101) (lf 59930162520101)) (lf 3162443)) (node (node (lf 2617548835) (lf 100060390408232) (lf 2617548835) (lf 2617548835)) (node (lf 99739700883462732043010058) (lf 1035947767908483144) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911055) (lf 828752502127362080) (lf 16040911055) (lf 16040911055)) (lf 3391869)))) (node (node (node (node (lf 548883) (lf 85765396856843) (lf 548883) (lf 548883)) (node (lf 15369281669) (lf 5771886632) (lf 15369281669) (lf 15369281669)) (node (lf 100344827939109294114947084) (lf 8412697194487219961932) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1007667) (lf 7305793446681575456800) (lf 1007667) (lf 1007667))) (node (node (lf 13758603405) (lf 918836583665713163) (lf 13758603405) (lf 13758603405)) (node (lf 11879702695) (lf 112155286831156) (lf 11879702695) (lf 11879702695)) (node (lf 52232775720983) (lf 7231790286609372577804) (lf 52232775720983) (lf 52232775720983)) (node (lf 17249009888) (lf 1071957878195994672) (lf 17249009888) (lf 17249009888))) (node (node (lf 3691175955) (lf 119855828156506) (lf 3691175955) (lf 3691175955)) (node (lf 16644513974) (lf 1116992771199664182) (lf 16644513974) (lf 16644513974)) (node (lf 123160269373598) (lf 828747003763834900) (lf 123160269373598) (lf 123160269373598)) (node (lf 3260715) (lf 8781623065464292442182) (lf 3260715) (lf 3260715))) (node (node (lf 720662262378037388) (lf 85767678918684) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235342531) (lf 125351037042752) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012120989734) (lf 7969741119849947774998) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3490139))) (node (node (node (lf 1597587) (lf 85770362912779) (lf 1597587) (lf 1597587)) (node (lf 819750800901554310) (lf 1008918473160097832) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449747535) (lf 1026943867054456918) (lf 7449747535) (lf 7449747535)) (node (lf 8523817079) (lf 1044957170078826528) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433739) (lf 123151745286155) (lf 1433739) (lf 1433739)) (node (lf 4362477585) (lf 112155958018100) (lf 4362477585) (lf 4362477585)) (node (lf 6510288969) (lf 828747003226963980) (lf 6510288969) (lf 6510288969)) (node (lf 3227913) (lf 972885284000301124) (lf 3227913) (lf 3227913))) (node (node (lf 5972959255) (lf 85766739132444) (lf 5972959255) (lf 5972959255)) (node (lf 855787295844221082) (lf 9150566945342316298294) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123710025179345) (lf 7305658332095684329492) (lf 123710025179345) (lf 123710025179345)) (lf 3440955)) (node (node (lf 10805829787) (lf 85770363387932) (lf 10805829787) (lf 10805829787)) (node (lf 1026932878448541828) (lf 1035947767908483136) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8781695141208057757862) (lf 7674737329858134196246) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3408231))) (node (node (node (lf 13221666949) (lf 8456044555) (lf 13221666949) (lf 13221666949)) (node (lf 1400995) (lf 1026943867054456872) (lf 1400995) (lf 1400995)) (node (lf 16040845519) (lf 1117012562812010586) (lf 16040845519) (lf 16040845519)) (node (lf 206716307161204) (lf 1044949473765752868) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 663569) (lf 126453166161992) (lf 663569) (lf 663569)) (node (lf 1387172460461703204) (lf 119855223881780) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610245066907) (lf 7453250294686092181516) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293463) (lf 130857454469230) (lf 3293463) (lf 3293463))) (node (node (lf 102814874558611) (lf 1008892084880834588) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823216705591) (lf 102263037624378) (lf 69823216705591) (lf 69823216705591)) (node (lf 6778806339) (lf 7674737328758622568468) (lf 6778806339) (lf 6778806339)) (lf 3359043)) (node (node (lf 53330676293661) (lf 4295393320) (lf 53330676293661) (lf 53330676293661)) (node (lf 1035941177349128326) (lf 1026932871938015304) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15973761194) (lf 7010528444612839030810) (lf 15973761194) (lf 15973761194)) (lf 3539315))) (node (node (node (lf 1155211) (lf 136347495333899) (lf 1155211) (lf 1155211)) (node (lf 96768433094796) (lf 1008906378532012084) (lf 96768433094796) (lf 96768433094796)) (node (lf 6107619411) (lf 936836691678330912) (lf 6107619411) (lf 6107619411)) (node (lf 1153058409375531192) (lf 1071957877524906022) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 12013707411) (lf 119855827861590) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 8486340043499488362550) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690034775) (lf 8191264172823892541452) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522845) (lf 8191246189211708604484) (lf 3522845) (lf 3522845))) (node (node (lf 51129237069845) (lf 7527109337371195686940) (lf 51129237069845) (lf 51129237069845)) (node (lf 1441187619047604256) (lf 1026922976333447226) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 107598678076771388835266596) (lf 6493974572352735019030) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375437)) (node (node (lf 11208532131) (lf 1008906378532012072) (lf 11208532131) (lf 11208532131)) (node (lf 120410416455883) (lf 1035951066443415624) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449976881) (lf 8191102054232423186464) (lf 7449976881) (lf 7449976881)) (lf 3506557)))) (node (node (node (node (lf 1138821) (lf 85766202163211) (lf 1138821) (lf 1138821)) (node (lf 56627600613411) (lf 136347495432232) (lf 56627600613411) (lf 56627600613411)) (node (lf 114912724082829) (lf 9150593979034708475980) (lf 114912724082829) (lf 114912724082829)) (node (lf 111830139851395718072385586) (lf 1044942876427452448) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 647185) (lf 1026922976333217803) (lf 647185) (lf 647185)) (node (lf 12819226795) (lf 125351036977204) (lf 12819226795) (lf 12819226795)) (node (lf 65427317907527) (lf 7969660049559096819724) (lf 65427317907527) (lf 65427317907527)) (node (lf 3227907) (lf 8191246178216592326704) (lf 3227907) (lf 3227907))) (node (node (lf 5838921751) (lf 123154363039840) (lf 5838921751) (lf 5838921751)) (node (lf 2031801) (lf 8265060179407863906358) (lf 2031801) (lf 2031801)) (node (lf 1843297) (lf 6125039689778361270292) (lf 1843297) (lf 1843297)) (node (lf 3375413) (lf 1044957172897398858) (lf 3375413) (lf 3375413))) (node (node (lf 846764701413179532) (lf 1035913683047874588) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1613893) (lf 112155958018112) (lf 1613893) (lf 1613893)) (node (lf 135805726957799) (lf 882806692101259286) (lf 135805726957799) (lf 135805726957799)) (lf 3318163))) (node (node (node (lf 106501) (lf 9060286504) (lf 106501) (lf 106501)) (node (lf 8486322024707295297670) (lf 112158642372648) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989319) (lf 125352782102614) (lf 6375989319) (lf 6375989319)) (node (lf 8523800679) (lf 7969741127546529169444) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695879) (lf 136348770959424) (lf 1695879) (lf 1695879)) (node (lf 3691421747) (lf 1035940071326974004) (lf 3691421747) (lf 3691421747)) (node (lf 16644833497) (lf 7969687071156861091852) (lf 16644833497) (lf 16644833497)) (node (lf 3260685) (lf 972886383511928902) (lf 3260685) (lf 3260685))) (node (node (lf 729121) (lf 1008892084880736284) (lf 729121) (lf 729121)) (node (lf 12685107357) (lf 9150611981338590085174) (lf 12685107357) (lf 12685107357)) (node (lf 123710025113761) (lf 7674638249566820237332) (lf 123710025113761) (lf 123710025113761)) (lf 3211583)) (node (node (lf 10671579287) (lf 9150566931048665137180) (lf 10671579287) (lf 10671579287)) (node (lf 47834058006599) (lf 1035951066443415616) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835916005) (lf 7969930271034297679894) (lf 136904835916005) (lf 136904835916005)) (lf 3285391))) (node (node (node (lf 1630343) (lf 4295393291) (lf 1630343) (lf 1630343)) (node (lf 12550758563) (lf 1035953265466703912) (lf 12550758563) (lf 12550758563)) (node (lf 6510223437) (lf 1117018060370149476) (lf 6510223437) (lf 6510223437)) (node (lf 141303956299993) (lf 828759099599880230) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10805715085) (lf 9060728904) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 123153758814260) (lf 1499191) (lf 1499191)) (node (lf 122060489244826) (lf 855785093665898508) (lf 122060489244826) (lf 122060489244826)) (node (lf 3490073) (lf 7674737351848366751806) (lf 3490073) (lf 3490073))) (node (node (lf 120409073901723) (lf 85770363109404) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911309487) (lf 1008908577555415098) (lf 105015911309487) (lf 105015911309487)) (node (lf 15369789603) (lf 7674755343157132083220) (lf 15369789603) (lf 15369789603)) (lf 3211591)) (node (node (lf 123705863954589) (lf 119852807651368) (lf 123705863954589) (lf 123705863954589)) (node (lf 5436416071) (lf 119852807929928) (lf 5436416071) (lf 5436416071)) (node (lf 893029) (lf 936849887898239002) (lf 893029) (lf 893029)) (lf 3424633))) (node (node (node (lf 1155085) (lf 837769590141796363) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 100064014286900) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 936857582399258694) (lf 14698569923) (lf 14698569923)) (node (lf 1007725) (lf 7969885243834116915238) (lf 1007725) (lf 1007725))) (node (node (lf 14161207443) (lf 125351037157387) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841239) (lf 100061330014262) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690001951) (lf 1044957168736649228) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227941) (lf 8191291225207982391364) (lf 3227941) (lf 3227941))) (node (node (lf 10478164982626875818004) (lf 9150422815860589019164) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 5033730115) (lf 9150566947541339553850) (lf 5033730115) (lf 5033730115)) (node (lf 125909316706469) (lf 7674566193072293806102) (lf 125909316706469) (lf 125909316706469)) (lf 3178833)) (node (node (lf 11476983971) (lf 100064014286888) (lf 11476983971) (lf 11476983971)) (node (lf 14698520779) (lf 1117018059967332424) (lf 14698520779) (lf 14698520779)) (node (lf 202317522370608) (lf 855785095008075808) (lf 202317522370608) (lf 202317522370608)) (lf 3408255)))) (node (node (node (node (lf 1138823) (lf 85767678558219) (lf 1138823) (lf 1138823)) (node (lf 10847144907794660253730) (lf 119852807815208) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 936861435992506508) (lf 1026932873683042380) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1859795) (lf 1044943975939096608) (lf 1859795) (lf 1859795))) (node (node (lf 647215) (lf 102263037575179) (lf 647215) (lf 647215)) (node (lf 16040583343) (lf 112155286896692) (lf 16040583343) (lf 16040583343)) (node (lf 1777753) (lf 6272568601973985820684) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 891817192172601406) (lf 3350935) (lf 3350935))) (node (node (lf 819742003734659206) (lf 125352782102539) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11585104751532957909018) (lf 918834387998048310) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332689952801) (lf 7305631310497920057364) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506485) (lf 1044957173836922968) (lf 3506485) (lf 3506485))) (node (node (lf 4228128799) (lf 8265060165114212745244) (lf 4228128799) (lf 4228128799)) (node (lf 97926681079912863791333380) (lf 112158642372672) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805324288167) (lf 999900282413105174) (lf 135805324288167) (lf 135805324288167)) (lf 3473761))) (node (node (node (lf 1409392645) (lf 119852807553035) (lf 1409392645) (lf 1409392645)) (node (lf 3288670245) (lf 126450683002920) (lf 3288670245) (lf 3288670245)) (node (lf 14027448519) (lf 8412724223781565628506) (lf 14027448519) (lf 14027448519)) (node (lf 7986798647) (lf 7969786163542802956324) (lf 7986798647) (lf 7986798647))) (node (node (lf 7600842271574581133446) (lf 5771952139) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959873587) (lf 123151745466420) (lf 3959873587) (lf 3959873587)) (node (lf 51133398278171) (lf 828750301761896460) (lf 51133398278171) (lf 51133398278171)) (node (lf 3211535) (lf 972888582535184458) (lf 3211535) (lf 3211535))) (node (node (lf 50031738740763) (lf 85770363011100) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244527) (lf 1116992771602710582) (lf 35738356244527) (lf 35738356244527)) (node (lf 141302345441441) (lf 936849887495585812) (lf 141302345441441) (lf 141302345441441)) (lf 3350935)) (node (node (lf 14966579351) (lf 9150593952646429409308) (lf 14966579351) (lf 14966579351)) (node (lf 12027664488512367419458) (lf 1117018059967332416) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 136355080093924) (lf 8781623039076013375510) (lf 136355080093924) (lf 136355080093924)) (lf 3441009))) (node (node (node (lf 598033) (lf 112155286732811) (lf 598033) (lf 598033)) (node (lf 12684976293) (lf 126452293746728) (lf 12684976293) (lf 12684976293)) (node (lf 123709085556881) (lf 999876090942701580) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303956185305) (lf 855785095410728998) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14027071633) (lf 981896874993221643) (lf 14027071633) (lf 14027071633)) (node (lf 11437512784544503578662) (lf 136347898544180) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510321755) (lf 7305766414088694906892) (lf 6510321755) (lf 6510321755)) (node (lf 3277083) (lf 8191291221909447508030) (lf 3277083) (lf 3277083))) (node (node (lf 8043618172539944263818) (lf 7527091322972686172188) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015844192414) (lf 102263037689914) (lf 105015844192414) (lf 105015844192414)) (node (lf 1859779) (lf 8191327227616722354196) (lf 1859779) (lf 1859779)) (lf 3342663)) (node (node (lf 123156108132508) (lf 136347495333928) (lf 123156108132508) (lf 123156108132508)) (node (lf 5973352521) (lf 136347495612488) (lf 5973352521) (lf 5973352521)) (node (lf 8523735143) (lf 1044942876024799258) (lf 8523735143) (lf 8523735143)) (lf 3539321))) (node (node (node (lf 9887797112474236461066) (lf 100064618528822) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 7449485359) (lf 102260353220660) (lf 7449485359) (lf 7449485359)) (node (lf 14161584277) (lf 5682263784414951669772) (lf 14161584277) (lf 14161584277)) (node (lf 2105533) (lf 1044953871946547238) (lf 2105533) (lf 2105533))) (node (node (lf 1220629) (lf 8456421387) (lf 1220629) (lf 1220629)) (node (lf 135802505322647) (lf 1116992771199598646) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825364418639) (lf 6493929535256949604372) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260711) (lf 8781623064364780814404) (lf 3260711) (lf 3260711))) (node (node (lf 88521223397525) (lf 85767678853148) (lf 88521223397525) (lf 88521223397525)) (node (lf 6644359235) (lf 1026922978078392378) (lf 6644359235) (lf 6644359235)) (node (lf 125909249589412) (lf 8781370837496880168982) (lf 125909249589412) (lf 125909249589412)) (lf 3359063)) (node (node (lf 15235113123) (lf 102260353220648) (lf 15235113123) (lf 15235113123)) (node (lf 1679437) (lf 136347898544200) (lf 1679437) (lf 1679437)) (node (lf 958563) (lf 972878685319921696) (lf 958563) (lf 958563)) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p36094 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f1c3a6874b06e1428636d8756a13f01542d083cc8d7f02843b486bea13b0dec1f646f98df202827f9c2811fe5426e3ab87698fc61da284cc073051a02fa84bc005077d425602a828f017d424e1ed845aa123069403480e9211f0b6c804508d806e01f2845c0ab05654226214837b210f0f5c1e046c18d820282842c69f00f11b0636090838d5e018a363c6c701411af635e80a0a1033fd410f5077a0ee028283fc66506211f2e3f487cb0c2d41f61a189e2a0f714f42345079809a042a37cc6f9044541de361873b8f6e1cea37fc01301421bfc34a47118f2e1c4283ac0eb20e1048e0298122a0e702f4234507180a606fc090506980a603ac83447518fa21d42837c21120db07c4138506b80a641a60d881208ebf1cfc3af506783123e2234fc69f0141419635f80a0a0c741041b8500383de400a830c6af0d69091618d8244a0bf137c23784ef098d41762778c509fdf01547f7505b837241661488360a09702e4825505780d6091281ac627206941561a18368a0a709b4139905181b24112827c7f70e5b1fa4396504d8f6e1c3a825c0a7056541263328316a08f1df439f86ba878f015c21f8383078d1ae638887970d71411614782b2a08718bc2788728a0831f5c3a2503f851e08ba81ec64f207719f43ea87e90fcd40e61d3857e8e0f1f0c383503780a603ac0914fef851e3fba81ac62f0c9d40ce3fb87898fd21e22818c5b70af940be15583688faf1f643eb46c58d8a02823c2c7850f461ff27e5c62b02520b427c1c62b05720b42384c7091f060ac2395cfcb0e551a2631c84f50d1140b615c82cea05706e41b25029857e0d3c18f47f38fea1fcc7eb50278c4e0ae418f872b0fea1f4c3275025888602fa80fc62b203d3fde02981bd1fed407e15c901e8e17091c05086ff0e15408e3f08708a04307ac2c382248dfb1f4437e46af8fa21aba092c0530249402605090090235407e1678fb7063d40763fa872aa037037c29e81e0a03318ac1678fd50c9d1ace3f186b29e8f185c33e8f470f911aa63548688a02f3cdc3d2500780d607ac8088247200b1bec380c7e30e151be680386fc8d3f1af43f086b08d3b1d7c050869f0d8d1a4e37c87010d261a74355875d20091d6636080a08d33028435e86c10d261a643558759200b401403150158fa21d62809c7010f2e1d72808c1eb043d403e1bd84990789403603a900b887a02fa365c7d10d95402636590078fa21b02802c0050781400e14d805505d208ba800c7b70dbd3ffe1038c2e9ff73fec37c4ffd8fc21be236dc7e30db51d563f087548dff1f8c35f415f80e2057a08fc0eb023d1b3636687b70dfd3fee3f086aa9ff31a743804ff785d6047a7fac70101421a74362416380e2058a7f9c1eb0439058e07981629fe30ac405087130fc21af27f7c1ef045d3fb63fd87c18bee1a8e35187c09fd718bc3438fe99e7219327f3c05707060f2a7f2c6870d531fcc35487e58fca19f27f1c07102c53cee3178f3a86bf112c2a1435d86be02e41ae4fe181760d82394c4ad08b23e42353c6a70e513ede7db872a83f307e40fd86249fbf139c0e485269fbb02142124fdb8c6219327ecc13d02ed3f5e3178fba9f533ea43954fd58faa1c663f487188d431f5c350874506d13f4e15083689fa318f41dd849a9f9f11c42424fbf83823f041b045298cfa14a47df87e68d4b1e84352874906d53f367b780329f971aa43a04fc98c761a227e3c1d306d53f161b582e11f871d04391c7f50e453f0605e85129f7f1fa43cd4fbd839e0daa7ddc6710d111c6e38d836b0d421d127dcc7f31f6f1fd438b4fb585a23dc633e8f710e353ece08b82e09f630adc10c82de8f9b1f3430b47878f0e1fd437246d78d4a1b5a7d7c78f0f461cca7d6c7f50f0d3eae3c38fa98fea1f4a7d3c6a10e4e0b823bfc7f50efd3e963748fa38fb21c6a7d0c08503b2064a7cfc641094a3e7608b849c83a30abc0e883709f370e9c20e4f998c323e5e25a868d0ccd3e561fb841c9f2719c434285f50fe61fd43dd4f918c9a11ae29287d70fb21e72230c461015611aa7c7c63b068e0b7a7c6c1f303e20cca7c5c0ef02153d6e1c58f5a9f1303ac085466f8d1a19ba7c3c10b005a08427c2c68d0b853e0e3f087129f030cd41994f7f815602ec0ee4f7d80ae0f1a7bdc75b1ef31edc36643c987923dde2c9859d0c493dd605880b700653dce33e87a91ee31f643f54f6f83e607d43124f6d80ae11141e34f6b889e02fa7b4cd5f1a1612446a94f67836a14327b2c6430cd9078e278852883bf078c05381de9ec714dc7b0c44108d13d7e06e82b29ebb0a4c2f54f5b80ea11141fe4f598a821a027abc5350d013d4603a83851ea13d5621f850f80ae0e0c1e4450b8a1e02ec2854f53836a14dc22085109ea3105421e83fc9e9f10fc1e34f4d8cfa0da43f387e90e853d2e19c86809e93131433e87871e8f1fd43f24f458c4e193c2b58f438faa1e9e3f487a69e83137c2634f3f81e203ec0c84f3d8c4e18bc33885b50bba3cee32786871e731f4c79bc7f50fe5194631386330956194279ac0fb02b93cce31384ad0ca53cc631386350ca13cbe239847500653cb633a82bf067a0c72795c1f7052a08da794c4df0ce613bc23784c49e4f1764272840c97472e8c25184a717192e8e5c484ad17453c965d38bb909422e4a326c6270c993c8e22a8459182d) (ReplayFast.packedGroup 6 0x1d3a8ccc1530329465e15b834705c146563978fa31f05464e1288f80a32313b426b518f8c5e189c338903ca31b1f5c327518b8aa617328c4c0830325461e1fb84d4a30b1bb43e751838f3614928c0c15309ad132627884c8a2ff1854191517d8c5e19328bdc29706c145e622b840f8bb2103a8b9d17305a145de0848488a2eb155c2aa8032a2a7139c8a951738c1619328b8c47109a945be0a9916d88e2135a8b5d04106d545a60ec81d7017d459e19a8680a2cb09442e751638f1e132a8b0c67d0c0a19328afc7e505724074191515d84a20cb28adc7730f19456615c8322a2ab01b40339154a2af40ec326515588ae103a8a9c06900ce45460e78178a29f417c3c587d70c9940ae14b832920551d763ae90151ff21d64004821ea29b01bc06b80bea297012c048514986360d528a3c04d042145163598756a14f0f048538062a15f06d406f90ae9ef712643f58f7b0235450e2ac85cca28309f41b386c50e7a0d4a748c3d307b23a4289fc1b701e6056a89ec4cf1e6944ee07681af02fe056a89cc0c90086102c03e513782b6057c07d84d4a26b1aac031513383620782898c53f0d0144be0de8120a1a31584868512d89721432895c52f22531104289512789721452892c47109b5448e1c7838d0c4909a60c482689ff73fec10f426984d23d640ef51218522446a88fc43f079d44767fd821ca23703841595119885a1af288bc053037a02fa88ac02d0215444e16b8124a223154c2bd510786c20d8c19b9106a21f137c3a750b580a642d2886c0b903b5442e070846482830c6c0d28140a2130d8c883c2c30665441614882b2a1630a440e090b09ed707047b5470d83d2091c386820aa20717ac880c5590ba543fe1ba83bea1fb048487dc02f1ef943e622790aca1ef112c1e74f6b853e3daa87ac44b079943ce2a985d2a1e315642d850ef870643b62258f7c8d7300dc06186b8a1d70ae418e50e9881601ea873c2cf0e321d0c1b450e58af219942e150e389b61452870c0a9014e0d82135c26b0d01437e1c18f7ca1bb0b5c18750db80620eba86cc6bd0d8e1aac3af909700c5435e24c811aa1ab14bc23450d382ca042a856c29f0bd542960e0850c86f30de42b4509d86ea0f02849cf5903c142460d981daa11b175c3b85087853e0d82814c1bd0249409e18c835aa03f0e0c1d750138e22091a35cc0790d72091a384c06b03d21c22807c67d07131d2c1b5438787120e1c3125007834e1af27f5c29f06c51c3637b870c9f931f3c3d085249f0f037c2314f418eea1f3a79dc0eb02410c2633285c086030c0430e83089e4f404c1e0470984f21c22792c06721591aa633886a8974718d481343c980ae0f223fac4312149091603582448fe3033c84947ef80da42723f6c28721211fae219900e8fd319c479d47e7809a3e1a3f1cba31e491f8621590868fb3019c84647d18502401a3e6c675203d1f2633a90288f8719c47f547b98ce23f22266c6730999132633984c8898b19cc262456d8c5215b22b7c6290add0506034814080fb019c03e424780d6091a0a1c0690285051e034814680f3019c03c43e980da0fa20a2c06902890f9e03683e687d701b41f5407b80ce01ea03fc06700fd1ede22b8f2685a718ac16942d18c560b4216ac62b05a90b3e31582ce87db01b41f6464f8c4e193a342c6710d090c7633a831c899719cc26544c78ce6131a3d9c6731e810c8e33a8322864319d4190431f8cea0c7a329c6270ca51a1e33886868d1719c434545718c5215c22b4c6290ad115ae314856a8f631f643e647a98fb21ec23c1c7d90f051d8e3ec87628e4f1f6439346d58fb21b523d1c7d90f511dc63f487c88ecf1fa43b846e78fd21b9a34bc7d10d2d1bde3e886f68d7b1f8435e46918fc21a423a6c7e10ecd1d2e3a6874a8e6b1d3439a47218e9a1c82377c74d0ddd1e863d187a08f1f1e8c3c747758f461dd2376c7a30dd91eb63e187b28ee71f0c3b947658f861d923d5c7c30f551a6e3fa869a87031fd41c0477d8fea1eb239fc73f0ef91d4e39f87528f2f1e5c3dc47958f6e1e52379c7b70de51a563f186948deb1f8c37a467d8fe219f23e7c7ef0cf91f263f3867c8f271fb433e474f8fd619f230bc7cf0c2d1a6e3e4861689d71e4c27543818e9e0e02009c69b00251a5e34b80128d2b1a5400946918d22004a84fc43f213d40fe02a903ea05b18ac816505f8ce6417a344c6710d113e2e0268f8a9e9f015c7a74f6381be3d8a1fec07507f908be02a822e846f015411b423380aa08ca118c055046108d602a8234824f014c093409180de0242090c05302413cd60388f3482bb01c40ae415b80e2056a0b0c07102c10f2e02b83ca879b015c1e64f6d87163db2795c0551e551c263848246823f014c08f50d18abe00ca867c1b102490ac613e80d106ce0ac2866c579075d41de27d84f920ee0d52865c53303bd0f3e02b83cea19306d428a50c78cca12da862c533218706d4289504d9efe144a36fd04d0dbd430606f84648e7b1e5c39e476d8e7e1db236cc7e10db142fe03380c7008201e285ec2732177036415950b980e206ec85850b781da00ca85ac1b1017d42ce05380ab0a291b0e22585b481431b0c05050b181c242be22080bea15b1a7c03e50ab92b20d1c4b544c185260aca25dc4c109763d1a854c06b2011429e3aa86aaa14b01b434e9088a147)) (q (ReplayFast.packedGroup 6 0x29424084691e3520ee22c80b7014a20ec2348d5c8b671c6416a45af8b6618642d7483b88b202dc0528057107611a46a7483b88b20f4c1ec92b71a9620ec34e85c290770154698869d074e15e4695823b109220ec32984e508d54c0676492ff87b23aea97ed2b725f9365e6cb812d1bf14bf675a92fb87a63ab295dc57925754be630a860b09354bde0968e0ea5eb015c0298d750256347a979c62f0d094bc61fb85cca5db12b425088f8a5b3023c21252c786863f5a951c33706c147fe3ea8e058e320b3a6dcc207205923ce05980a503c24baa34ec0b3014a36e447992a30d3a07841eb866525811a7647992a30cb6199405980a500aa014c0f092eb01fe1a74180830706760b0c44588a1258e2164403c71b1f051a7605980a503c223cc95186651b72015c02a8053100e4b1c43d8dfb1bda35c421582db019e044c08b8df71fd63814144869d23fd4a8e05980a503c223cc02a92d925e204b409588a110b2349c240883725da0b5438c874325460dc2978d2d9016602940f092c7016e02cc02985131af54bbe0088003214d4b660598db9016e144c96c52ed8406081c2c088c6a5930cdc96452eb80a64b4a974c4df0d51043e089810f0dfd4b9e1eb83db1d514b962eb924ca5b3015c1eb8f1091e702cc05281e125ca23cc96392d91c514b964798db925b2015c1eb8f0aa1cf0adc87352e38e321d0c72cc2ab06e138d602b80551c6a08fc72c52e1a4760b3a96fc37507394b7619d830a91e74b6c47984af11794b6e25284a9118536e696c8db89b83446c74d4db99b8236e274bd11b1d2d36e60298057016e02942348f191b723c1c1ec849111794b6605b80b30a25370605b80b30a263702969d2d3025a04cc68052d39a3604ac6b852b9844a1b3408d4dc1816602940f092b90cca4b4c6e052d7825a380296ac0b3014a0782969c12d1c5d3496095812d1a4937060298dc09a87367c0958d42a5a3177c34252cf868e1ee4966c36925971d2c3ff51c986724722964c15303214b1e46181d311414b1609681331a0d4b0e05a80a505654b0602b80531b3204b46fd4e3b847a08ec71d52bf80ae015495ec5510b613a2611e8e88a57700540118210a5733b0c95bc0b7014a11a295ac27b21011a4e349821e9f8b068c0d28fc4a5673f0c1b552b181f203bc0c852af866a0cba956c1b702414aae0f390838512087a3bdc45b21061dea3b5c7510ed54aa622683cea54f168490252a59bea4a8e11e8df0a54302ec05581e0a53f179c2ac85aaa53b106494dc38507f9133e2678fe2a5330cdc34052978986051a94ac1a301d2046a949c1ab0d894a461c98624a51f03bc00d810aa51b02940518385009e00ca945c28104494a260d4811aa50f0eb4026857ea50b0ce40c9819701da3f8a941c12106154a0602a8231005202fa93fc7d50f4e15a23c3c78702f149ee2ed927aa4fb19142de8666a4f70e6c2b4527988e214dc29e84d722763f3a93bc1b323b549d63de85faa4e7097c879527187ee108a937c5530496173a209c7930ee6104a936c4250a76120a935c107032d49a626f84f10989499e2728f410f6d499619c808f04e1498e1a3836aa20301d40399100a4c3158c2de525f854217da7b8c62b1ee1497673083d31cc5496e3d187bea4b303fc16952578e9e3e8c1674ffb9ff6018a92ac77f0939494e25a866aa4a311542fa524f80ea01c426c524da3ba149a925c7d50c9d492679b8686a48f17ac2ea52458bba1a1a687cd1b1a1e05a4645524385a2490639087df0c9948fe037807304e148f62b5923b8f561c7291cc2b7020a0b4291bc2b705a148d6313834f0fd13dc67b8902ca467440c2e852318faa1c64816503d8c4e40f2917c6411f6548b603a8071224948ae0378071032548a62c88624a44f1e4c912c6a30be9488e3c987ab0ad1488613880af01460aca90fc01700520842472c07500e617642eb90f311c9487633a8770a43318d490c4fa79f4e1fe290bd21705c1486e390920ea4330b8432692178d4e1f7a90ac4690841484e15c8fb4996b05c40b38cb4a4231ec43fc520f8fbe193a661c16d1985483634e83bea4170a540fb82308c230a3c90241ff8c0e184424d41fd83fa07fc31252098f121e6c293520780d609e4362520583de08c2233c513014e119a84dc43106f60f1484d83eca407079c3485201886a0dec2c383c4a3ff161c1e151fd850e06b43ac4e139c26146c2918e149c273bec28f8e12a3f718dc34351f981ba47de0d980bea3eb03740da80bea3e711341e651f1887e11928f7c5d7238d1fce3f987d2a3db15c47a1864ea3d717dc8f4c6a30fb5479e64b813118f9479681984c6a3c7037c06b8c94a3c300dc201807aa3bf130c1f351dd8f421f3a8edc073052e02fa8ecc0f91fc5475e0288579042147560288032a3a7156c8e8c6470c49473e13c81e9048d47360db80f3024d46b622291aca3973e8c3a251c9811e065a8e3c54d0ad51e963be87a4a38b149c8e1c7a10ff94706076815aa37f1b9c3cd51bd8bae1f928ddc61f0af546e61288caca36f0a5c1b151b588e2120a8d9c4b51f9d46c622785eaa35f036c23351ad87160f3a8d5c08f04e946a63468f4aa34f18ac3c948cd882a1182422c845119946963c986a30bf5468e0e18546908b018442251a189be149a266c4fb0999467e2388488a33b0d0c190519b8bb2) (q (ReplayFast.packedGroup 6 0x43c1da80571d6a4124784437f8a7a4ada007c10f001e0ed402b8ea91a920dfc1dc8e0f1cee44c21dcc05700a604b46d2437f80ae431c77842d98aa215ea087c06107ae0f4c16c800f00a6043c7288da6821f043c1e9800f076a014c29e837f1a0604b468e437f876a043c29d8e48821f0f5c1e9800f076a014c087837f025a431c6d6437f8166029495b81e11c21043e02b92fc801f0ed405b80a500a60dfc0878481001e0f5c6868d5d0772118a007c3b5194e1994087848105b20dfc21b849f016e029402a805307ae11946838d3118ca318c0d5849911b6202447c865300be17643ed800f2449043e1da8481021d086e3a58368821f0b641bf83b51a0a086c67e810f1aba0ee629e812d1a4d043e1da8ca705b20dfc682821b19fa12640d5843700aa4b0c1dc8d15083610646988d371aae01b41bd810e9a2b325429e8cff825a32021dcc43707fe33f40d58665258633fc29e80c3006e06ac02a85c30af23464030812d1a2e0ee468a4d19825a346267fcd2f1a6d33f61ff8437016a014c683841b0a7a31f467d81a119fa446c67f4cfd80a6030c01b80551a5233f210dcd0506fe0b64029821b09324adc683421b9a0a0b641bf843700aa014c95b8d071a6206ac69a8c950832355c1bd92c31a6e01b4087c27b047a03343ac805b202a043c1e2800d0436402269ad2b707fe34bc9618d369a5f030c01b80551a6234a613d8f249a0b0f5c1bfcca7076a0b6402b8d511b52353c02b8d551a6a19940298d05035610b406780551a5e0dfc6a687590dfa170c2bc8d290476079c86e821c86ff015c0298d051c9a0dfa739c0371e49393602b8d550cca13b405980a5096e11ec29f84d70d02060c0ed4daf83ce087269ac05500ae34bc13d92c31a69353605b805700ce01b4648929d1a9936a624083b49aeb177c2c54d618bbe0d1c8fd4d51994e0ed495b8d33896a0c5a674c72105a9329e65383b5016e02942408ce920f6346a674c053025a3402653c3b500ae120469e83d71a7d21061ec83dd1d5120ee319864c876b0b649618ca71d2e015c02983b5108220ec1ef8daf1d26123c920483b80ae0df442084ed00a6008c7828e951b620f6c067842d04f606ac7769305107600ec67492d5025a386a674c0b3014a015c2a281db02ca0624674806721090ed602a8053004610dc67a83d307b20f5c77a8e791b6e3a6498281ab0932033411e8e4d1012016c0f392b5076a043a653d2c305b213b405b80a500a6008c95b8d5107a60f646998d611a12364c6d48dbd1e1a033411e93051eb2361c2328d7900760ffc20d81a10772329a6b0c2d9256e35441ec84ed1aea35847868f59025a38aa6bac2d91aa2126496192b707a60f646998d75248234e26bac49909da02dc0528f0d08ca40449208e909a6713b405b80a500aa34cc7398e7f1e1a4c0a6a8c2d9256e13b402b80531aa236c46828f0d1eb204dc6ba5303a02211926a8c2d9256e13b402b8131025a354470d8f0d1eb14bde3278fd505a1490611e883ca023008c9828e4a9e1b19fc73b85469d2f015c74b8d5107be353a74bc3d907ae3562728c499107937061ef8eb49b673bc41ee8f0c9a4b0f4c1ec8efc99eb0f641eb8f1a909307ac8404535a47615c216ec28120210b6616e82d91a4a14d4340833905b2008400a810a8a830a8411e8e348a6b02d402b8541109233d429a8e9699eb015c9618e9307be3a52424c0b507ae0f64424853525863a62424cdc11e31150605b80a500aa014c01180cd1b660f5c1e983d9248208f44248efb1e3236ec78f93050a8211947288e2907fe106c01d819d077233d2424c0530a7214d44248e22a48339f429a8e789b6736cc02b8131025a49026d9c05700a636c46d983df0a6a36ba920cf0b0a72386a86ac7f3206939de01080150316042a1dcc27b03ce3c9403e83b90d6a1bf410f4e7584724ad2725c41b04e939263408021002a0ce40854dab82a60b0c1974d2585ba015c0298d2507b60f4c6d58f071b5e14cc0968e189b57015c029852f0a7a358e6d9812d1c39349616c8d2505b9354e9208f829a57383c1eb8e109a4b120402b80531a4a0f5c7778da50a664bda692cd251dee369c299812d1c213496297853d1b5604b470a4d1f8c160b42685c719246d210602b80551cee0f7c73a483b9c960f7c724437d9e120f7c78642d985b20b7641d837c85b30b6402b82dd1a9e0f7c6a88d5300a63414299837f825a347a16ec05705b2354c0298d05256e14bc0988d5085b302dc05283d707b20b646b08d5d21aa358a16cc83b05b24adc1e983d705ba352a1bec06110810b7616e92bb1a550b7602a8d310476210216cc3d907ae014c16c82dd1ab214cc9628d2085bb02dc059852f1f9e145216cc0531abe356c685853d1a49003e2c382890eb240541e2800f06fe0df480482dd05b2193434d87d29077145c41d52ed8b8617042a8857e821f09ec3628ff9021e087241dc83b0d3a12da41dc45925da0f6441d86530fba1e84981852aa6131da437d53078a9a15a2981c0b7014a014c2348849825a36da41dd2ed07b20f4c981883b08b21a7405b80a500aa008c2348e791dea4c14726823b10914c162bc9146a5db1a749768459016e029402b9306a6074c0c982530788d23c12982c69d25da015c34e84b71e194c0e34e83d307b24c0c25b8efca6070f6441d8459016e) (ReplayFast.packedGroup 6 0x18c47a253bf856e18fc34d4fd386763f4a9ded23b05a94eee0e98d2ea7730b0c9dbc647060d4ed62698624a71b4e3479853b383860dc29d8c6310c9d4ebe15b82cea4830cdc920529187224a42674cce90cf94eb6007887aa757012404853a1856e4e829d4c1cf201d4e9e150826ca74b10f42a1534b868e4d2a1b6c6ef0e96073c19a8f81065a04ec19d915106da01dc1508270a74718cc5d453a184060b3a9cfc47902b2135a9cec5db11e54e6e3159156a73313d492651ffa3fe40d29cbc0bd06c50e261c487fea2130574884539585860d6419653938c721aa29c8cf81271f0cb40dc815c9ee73dcc2b5538d856e47fa9c5c43d08d14e2632185b4a70f04f44ca5385a67a19329c1c0751e5e120c2428385020e00ca7eacfd50ca54e0627d84c4a6ff18e427d86a8a6fb470c292537b8ce234ba9bcc1c913094dde05d8362a16f01d42418485070a42da9bac4f5184d45de1d49176a6e712249b8c0ed02154dbe313862915b14db600788d691a3003c468536b801e2282992c347264916069768580a5df18cc9775369852e4d9e0dc83609a0f341c1b851838f12460a9b2c13b22b14d8e07f82d0a6c31a343405063a0c619329afc39708a24b629aec63b068e1a1a9adc0ff027606527dbcfb721d5484e33a862b24254d661a190351f5243aa9abcf831faa40d21c9c393070a15ea9aad2d1263f4c7c3fc53539f721a1a9a8c0df08d14d3e3d0852ca69b47fc329534b8e3648da98bc671262d347e3b8874f0faa3e8c68f864ea69316dc2a8933ea68f073c0be5185a30a05f29a2c54d0bae488a16cc5b705b14b4631b92d0a68747bc2fb93418472163299fc6430b554cf62d987d4a677472c1b8533986e2410432753379f5a1e6299ac01d04214cce05c81e0a66345647db902c8fe71fcc326532f86862df2996c78309354cae3198ac4a6533df42da532780a21092992d16b1e614c8e1d59321841e15fa98fc7d720694c767d182d0a637177c8fd531984060b5298bc7710faa40d298ac3430f994c4e2eb867c90b3003c42c5311851a0aca8dfc1cf0a5a46fc0bb530f83e20842986cf7d0b554c2e8278686a60b348c6ac851f1abd457e33a915ea60719c43179156a07740ec32952fd8c66455a97ac62f0c6a29da977c4a322ad4b560e78d2e8ef7033c3bd50cd80a243325d1c675174535d631b8d7488cf11042334f7b83563dea8a4c28322911fd606787f4a023175c8084cfd88a233f2899c0dd226536ce020807c9a4b34946d95297834e4a5a874c0c921d147c607091f0a3f30a448fc44cd88de1332264c4df099145562ec9154848b0a0c12247ef88621fba810c28520411fa631387e883c7137c0f14e35885238d26dbc1bb1b6d34760dd8d1c818b00fc06252ad81e64ab295dc3470f714ade0e08fea8fb3030c3ec44cf8376133a89ec1bb22794aa626f84e511bd4a2e2c38692a4ff054c26c524182a6489626b862306654776034806b22b147062278299017d437622b8524a18f03fc24450a58ce219cc48850858c5619d43c9508383de08ba808c2070ad53fde31c86849fd30a3c11a4fd9805a00641084f0d83de08ca776c5d70ad13bae31085b09d33154c2be4e978bf647a43294e95819a1a4a749c623060d1a4e97786929b97113c8524cc383d64a2a65bccb71986372a748c63d0c6618e462c4e7f81c203742a24cfd87ae33f267ac6470aa216aa1beccf506f939e62eb857124b617da267c0fb099d39de0f38287043939d60308a609ca306ec8e04e4d89c63f62724c625070e38f62ae80329a9b18bc6a64e3586ee10041f34e118b324aa2707c0fb09a63f8a6dbc44709a214426d6c0f31fed36a62af83f50b99369e0de83629b4b09441364d998bbe1a1c3fc87270f520b7c309858c9b230a3c1184d7980d203a40d186fe9a2f176c2b448f38c62153493f864e91b7176c7a2437f8b0e420a007c05306fe345c46d83d907ae36dc95b88db1a2e0dfc007805307b223cc682c1331af123ce1ec805307ae36dc05980a51a0a3d6246dcd1706fe23cc46d80b7014a11a41eb805325aa35da37ac6ad0dea082a6c2c6b10e9a0fa26aac6b300f1354635a86f7041535367f486849a93079c73a4d358df60872479c4b5062e23ca699cff9043d34be8ee852c9a5314bc8964d1d89a2057268cc2d72055345e095800e996f05c40b38cb69a2b0dc42968d078f421d22681c0ff0915328e30d8623061523ce007812b11e60dfc02983d91b3923ce00780ff25d602cc0528d0711e5319616b836298c71054232437f801e014c02b837f0a8304ac6cc437f86fe003c095805700a604d46d8437f86fe003c63192c30072015c0298d0325761504095805f1b22014c02b80551b1a4aec6c281e704f6199405980a50622076c16b8165043a1bec359807918ca328a681c12b00ae014c6da437f98c6015c6818db306fe33f2681cc63001e015c6818ca70cca12dc02b800f18c6340c65380b3014a341e29f86811a0b0ce40ed4d0381fe0dfc2454cfd9de20f6c7844ca7994e0f7c1ee8eea994f3bb41ed8f0498cb02cc05292d503b6063629f818d0d01318e00788db01fe4bd246dc133001d15062a080571c6a08ec71e40c582e2031403d4809872e467a1dcc57b076b187c244410f8a761a02007c10f076a015c00783b90a7634cc7248d3c87734adc007c00f07b6)))) (q (q (ReplayFast.packedGroup 6 0x127c3c282d30e2e3cdc7d68e75099a2c949ae8ba6a5c33ecc535855304a2174c2e7844907fa0e142bf839129a60ce49b094d5056a080c2ee82710906127c24480ff030a1e1416983310e2e0cec79b8e7525c21a1a73ace7517fd439e6278bb1159a292c59782ab21cd52ce5d382ab14814d3654d82ab13bd3ece2a982510ba601d42e78339011e4c8c93283f504e60a4c10682b3014a0374019814f032529ae2a982510b9e174c224807507c6177419c83fd004a0e141c8857f0406534ca6794d5056a3ecc1508267052645a40cb819301fe04ec241849f0ca61f5438c878905a64d34a5984cd0f862a441a38a6aa9672b14a62846f09954d36a68934d0bb252ca98fd31f25e53ece12885530b9e174c22483fd07220e14a69833929aa0ad42bf82030bba09c4241849f0ca61f543e987190e46122407f818505a60cc497a833b0fd22b147d98a76a9ab0ce47c0832d02963faa9a6d34d159d534e12883390586474c856832ca9a34d3455854cf8c961a3c8b354cd972a129c5d454cb868e1fa2a64c535059d5246311917702a65242a63c5c31d91531655d84e1159d530e0a984daa9833a2c76085f11d9552fe23983a1090552f631b8c388f0b2a6c5618a75159a2b7c27d846f0f0952ee05480a706c55246311922d2922136a086c63902193e7627d8f9ca9730a441b154b78c8e16b2a5ac34706d152ce8f5917c9f3b11bc7ce54b188a217ea977d4770fc94b8631c863b16494b769658686a3cb1da43bc445f8c7213ec23791e50d09117622f845d017d38f631392ee8ab74b842b5449d8ab638f2086c77f1e6e11bc27d849d1f76043496e54af82a60cbaa56c3a109111e1631c811725761e1424e47f38c5e1fca92ad2550fa515be3d18fa305aa0b3c07f86130ade12228a7c4a3229d1ec615b863b0f6152ae823845a8e9b1d3435854a986d6410432854a7a8ee1c5a924d2490f75140e05087950a05529631c846f09f647947dd4c4596520d1c62254a3945e138452254a18116065aa4fc7a323dd527609d8190a38b47147dd549b88ae34baa4cc2ab0bed15be1cb856ea92f129426f905f09de074c9045495a5763ee67dc93aea9270adca45549187e650eaa47d47f0bf5428e85185faa91b51fc1b4525ba4b617ea9a7c1d3269d522e7e39489a3960b42369c7190da5521e10c858ca90b054c8925483a2460f3aa40c455081951fe3518746a29f18cc8a7547d8176118a74bc2ab1d2d51ee07b8122a8f3502479453038c4e4c0a8c1c4df23061312a3bcfad098d51d60e9924ca8e713d49685471809606527cfc46f09de3e7aa37c2e9065951b6a2684daa36f0ccc8db832ea8d718dc5ee477d8efa1eea601c4fb180551a60d093dca8cf1dc43fb8684a3d3115c7c84fdba83a47a47ed54658fb61eb42c65463853a08baa30c2b71f69517e0e98370a3a315448e85157a2c21c84167860f0c16455aa2ec63b0d0d366631d8d98a8b70adc31a82dea42b01bc03a80a30162485200fc071003e50faa2ccf1b1c56147c78f5457a8760cb22d7cf7d0b5d515627d8f0a9fbb037c7ee545382420c02a28c45708b22a7aa27c4b7090551362238512a89712bc2528aa0a65b4cb43ce5449a8922b3c2778ac4a89313d42788abca88f12c42558abea88b0cdca1a832f288706cc0c8503b8c4e40eaa20c4e509be2ac2a1fc32f066201cca1d522b80e201cc1984edf814602b40f0922a9c1712ac2598bd89c0f381c76f85231c15381e28e851b1c0d50f67048edd0a3e3b8aa1dc2c9059600caa1cc5570401437627290dca86f18d43198af69f6b18ac7da54358322065406b81e0a2c31f7c8b0543389ca137c58a543181b611a2a17c45709ca3f22a16c62f248550ae27791831e514eee25793baa85316dc33654278bbe3e4a9b1c46d0c2a4d8aa12c61b08f6199aa11d2cd0d0d3fde27d8ff6a84313ec979541fa3d640d298cc0ff263150762ef85f4a83708aca0cc5b10b5a505e2268f7ca82b13d42518d4ca6c74d8c24454139652138458b538188de4e02a08c7710e860dc2a07c10505a93f7e27a8fdea81b0eec6ba540b89e24b42a04c7830f154c7698e86050c1e490aa03cf450faa184c70252e18c164b8277bcef707a63c1a99ed33d0ca550160e48176a38f48ec8e351bf89ce46faa01c46f09894dd62789374a803139426f8c0ea69704140e3934a989f2cbc5d88347189d4ffe323855d0c494ff62378c38a7f713ec2788c30a7f34fe462184e3137d4fe626f84e7136d4fde55984e1158d4fbe30f861b27dd4fd69fa894f09c62b1a9fac4df09ce253298ec62726394fce60a84e1187d4e8e31793a2985b18bc3198c2ca7e3260426f8982a7df08ac2da5339839e4ce29f6c62106594fae23884831f9e4fa61c2939b809e0eba98ed39b0e9e182c98e53e78c5e18c461153e59eda16ba9f1cad509ce25529f0c2c306ae0cb29efd3df134a13944df53df89d2139c60b53dd81a235229edd3db09ca139c4d053db982a13a44dd53d9a7b22acc274894ea7b313942738948a7af11c49eac051009a12229e9c2c30c8a1892350c6a10c9d11ae235917ca7a30d1c87353b385424eca9e7c20721cd4f2e39093caa79b13ec61753cb8c160b3a9e4c1cf269544260ae91090661495e3159256a78f13d434253c38776129c9e1864ca78b1df43e953c38fb61eb42c553c18a9a) (ReplayFast.packedGroup 6 0x4fdaa9ac555074a15eaa99c34314f554c6310861906093a463178e90aa5f07041b045b18c8e16c2a22d43b288951fe3238f2f28fd54b62728e3caa5711c423a8fe2aa5345ec0d981b903255116a228032aa4f155c106857caa4b02a49995523835e3f8aa7dd4fb178d54860d9818eaa3f08ec72f551d8066053ca1f4fc989ea3f229a9c34326a640b2179c2f30c49468e8d1836aaa370ae4a835519877630f2a8bc3a7084950ae26f942aaa2b19d45454b798ce619d45bc5513874a11cc24455118c163eeaa87c24321d554360d990e103c1542e33f81969df73bec76a4d0980ea3422288c5111b6e54260e0832eaa0f0d0c18f4effa252136277dcefb0d063bfaa82c33d14ed53460a894d0aa070a3414985cea8fb029ca3e550180a215ea874c04321d153fe0dc8fe29a130e140194d059a0a348c0968d089a0b04ac682439187220ff2897c307225e0c0a133c55304cd1c6e38d82cea97b3a2c11e8e689d233a44a5e54fd829206440d880fca32f18ec8cb54fb970a0cf459f54f986860daaa7bc3f3083953d61fd918a9dc738a477183671d3553ce0a684d6a88b041c0a79444906f003c71d8836a42f18bc90b917ca9e3186ca0c54ef8c8e51fea598624a09f51fc82754ed86862b8a83ec9f714120cf450c4f21a9ca41f44f24e3b9e4238ec7194e0b8962382aa75c30729d303dc31254e79e220f5c78e54b3858a539a450c055016a2282790c23f2965099e13385ce9dcb3c8477286831e3d539e163803288c7110423154e5868e0d3c4fc54e3801e20da96bc29d0461367e96b8d9ea09f2d341a78afe922f0d0c7dd904f0641243e48b890f09de23f2a70ce8d29bf08f47364fd188de13ec7e854dd9c0604b46d054db9e5e00cc0838484a9b313b498f54d7811e1082a6ac62306054c2e1a1930b0641457e315915e95cf0d0c1a38ae6a9a70d0c18e54cf85562762a66c4f509e228e2a59ce3b1cad51fe1a3834315e1514e0a684daa57f1c9c3fc52b18c8a47fa942c0ef01e21892918c5b70c8616c28ffc2c70605439e0d983609f7340b41a18fb68d7307840c745f9a46240d2169cfb926b9099e2a982d30afa08342bd80510ba60e14133844900ea0ce435c90e70d021a3c2fc85530c8617a495f8625006603bc95880f9032a135c0da914c8bf3099c2a985d305a615ec2be8051041a1ae41c290e7089201d42f580b5017200cc0a885f8a3130aac96746b9870a112403a833907fa4a7493282930566029406e8033239203b40c942d38d72099c19c857905a60b64347868085a7154c2e984490bd6083c10682670aa6174c2248075016a02e414982d307f600cc0a884790bf3144c26b42d3a4ca154c2e983fd07220ce4138857905a617e28c1c4f123052c961a1931a85a70b4c34045f98d1e09aa133c5530ba6112403a802506721a0435c820d041e2c9413385f90af60e141fe91ff0c8e17a495f9188a3ff15ec1c2844907fa439c03a85eb016a00cc0a884d70a624e0a2fcc5530ba6112435c8025164a099c107820d04061774a2985f90bd52ece270937e9143014c0598361060117e619c936100ea17e445088d117660fec8c44bb387fa0e448e982b523fe2ecc167871d0e321a8c3a185f706d217645b4834318492ece5d98ba6a3ff18aca598bb305560b3c5258a350e4219cc2ec84e10cf92ece5ce8b93178e115431c9284914301d45d9947f07f6462400788d7114239d44455189867245a401991ff02a24622a3fc3fd0722474c15a82cf0e3a1c8435187df0bee193c81a85d90c66302a5d9c33900ea0a84138808317660fec8ff92fd801e2284970c2ab106d47fea6980be97670ff41c891d3056a2ecc15582cf0e421f7c32790351f6718cc5214bb3a3fe2eca207c455081d2ece3158b9f169e2ecca668ba90bb219d427092fc8bf30ce49b08fb315124d3454d8ab915be2aac1a1845506d251fc2fc4fb390b201d419c94cf25c20a841388083017e3ecc1fd94d3829a142401994d188f2135a970d2e1153a2a3c2ec941ea99f193c81a932aa5c31f6c3ef86a30e9617dc2ec836915760d0c53e4fb3a5c20aac4ea89d71f662782970ca9d25c24c7aa29c33926c217a42e052e1952613ec5485285973a2ec427d85d91f25489618b94529f6713ec98f4e7586861fa2592c08f24ca0fdc14982b3014e076494246b9867209cc13680830981099e012835d06721a049b085530ba611240b2820d041e0c3c592857b070a0ff48738e751f6617a41178e6d1d0a3a9474681eb050e099c35c8cdca1cf112403a861b08f200cc05a92bf0bd53ece19c85530ba6112401293610d0208341078b250af60e141fe830f1cea160c2f4822f1cda3a1411e87d0964b112403a8553164a0fec7d9861b08f200cc02a8057016a003c2f588d111ae21ec445834f1e793ece1fd844900ea154c73a85e90b2e189416692b1004245a273ac44900ea17ac05a803302a2135c29c864925621892592c4490aa60ff40178391059a18942cb864894d7176481e40258672154c12885cf004a054c9128331053e0704883478588b2115c5e54025804a154c12885cf0ba611247d983fd07220e142bd83390d021a3c169c65f090500962a982510b9e174c2248fb307fa0e441c294d30afe080c0128a6b00ea0f8c2ee833926c2535415a90e725c2099c1499169032e064c07f813b0906)) (q (ReplayFast.packedGroup 6 0x515aabec1ef228d4bce27892f28ed70ddc1f4876b073d55ee0278482aaf30d3c15f831ca76b4ed41994d518c6a193a65fc25106620cb431080f91a3a174a5e2cbc51aa232faabbc0ed01e2135aa6ac5df0c6e3e4a5e2c171197d2d2e30d94d495fb2f145a5834f15f94a2e21c928aaaeb030c03155738c7e0864aa85263887e0f326e2ce471d1a08e47364d8fa596498a691c54301be151a689cc971a2605a46914cbf997e059c6574d5182da3712020c0411aa236ca38ac23d1b1d1bce0ea86f30e2955c609b812d1b3955be09b812d1b2520f609b883caadb08d411882f103f155ae01583aeaac34a14085555f81d2050a129c5e904a6173aaadd0b3017d55660dc8329226d555e1bd84c307d9524e29781bf090a11d4090543d89720572a16c04f0215501e32585c29ad704dc0968d6aa74b0b9c17893178b2a18926b4c19f1ad14b6e1d7802f02154b3605380bb08c946be00c91aea4cf0afc18f52258376056a908c1bf024932b6035806919591c266448c830e12321a8d7c02f075d1d4e3a986baa34326f40e98986a26b1a342a44e079c0e50f2818c5512061435e0fb8295045d434ea1a81b10321402e005801121013f6e98d82ab259925fe0e981c912fd2eee7ed8bbb0392262a7edc1d3038e27027ebc29321163d727d3c43b0bc93da61fb84da9d2b0a7411a4e7d8a0e4e9426a455b9cfa181c2ad4e7da80e193a73bc4ef234138769088fba9bdf111c1fe4d9f89fe02826c6c7ad0ff5361e1fd84d49af7138c3b84d5f8c4e13a498b4d0b81aa10b47f848fd80a2342247cc417235d23be029943f01e600ca461c5871d7522e613d8e94916718ec7d387b8914f06bc03880df201522762d0850e912301cc14a80be910f06ac86b487f81b610f420b8091003a0ff2439c5530b9d218eaaf87428b1f08642c7483d825a361a416ce6905b63a8a414c0cd00c520763198d528d3b15648b24015802a12dc46195570d39200631c8fa70d11005640e8015016e02cc289880100a636ec0958d5e903b55844618829094a005440e4829a6da005405b80b30a2620a440ec81d11f120a6461805700a613d46dd812b1ed1207634e88019f9e23ba00ac01526d900e62ec9266802b02dc05985130072230c00a88ef0d3a200443188f9103a21fc41480ff1fae342c3fb4829903a21fc2588e7c903b18bc07f805500a6207419d830b058622442588d52903b12c43f94801802a23bc05b80b30a26230c0528053094a36ec09681e11c51005605b80b30a26556c40e869d08e2135c4618053002a200441492db02fe20b46dd4015894611c426b80531b76008400a810b02fe20b60968e28903b1a7423880ff10c623e4400881d2ac20ae4a164801804200548694039918600e424f882d0c961a74322880111de221c7e780ff094a23f44318873292520b601c956111a1202e96594f8807300e4aad80b70166144c34e8801118602940f081d3062e3802400c8c31166200434e40398072202c4618801914e13d445c4039901623bc4058d7b0c3613b426b813b0072230c0e788c309da18b432687d50e5a1c6440084f5113a20b2400c61b107a557440e40398c36202c27688c31af618b432687d50dce1cb440080391b3d20f630d88fd0686207640e9181112100e6461862d0c9a1f7c3a58371055600e4279883c8073230c32687df0e960dc415782ab0a3219ec1b5827d035a1f5438c800f00ae015402980a10d8e1b147bc873b0ebe3fe401c8f8324864e1415b82bd06aa39dc27a8fdb25120f0c6c64039835a1af4355803900c5367e31688c30c9a1f7c3a5836b06e209f40d6861b09da1f54373872d10021f743d0800f0c4e14b421680d50d7a1aac2f982ab22ae4c7402280629003454c4004d7b9016230caac8862924713943b8489d8c36460444e84d7205a04ec10191590672090c961826c90e7229c1a3887e9017029405981e10c9602dc029851310160c446cf480b901602cc325805500421fcc19d9224901723f405280b303c2230c31680b700ae0154029956b0c8e248c45c851310e6202c0e9800f1af637bc70e906302220ef4095823d019a44d499e556b814a02cc0f0864b118602dc18888b90a26074c700556982a6559e19b832eaacb10e40f38f26aac70f8c2e655618962230a73ec05500a639f416d8dbaaabf1cb4aae4805827a417a400c80123ba4604402555d85720c7aaadd5571185495692a883aaab313d4439490f87a63be2477c8c3121e13d427888eeaaaf003c45e84f511ad221e43f84f5110d5556396831caaa7015402986210c320c1a34dc67505721a6a901c7190cea0ae49b1869aa26b00ec9019134aaa30afc19e82dea2bb0cd48ae52318aa2015c02a9230a68715342eb87f70ff21fec3d387a90d464d0aaa7c3b50afd55368b2825127d9230e00788c2a29306948a4554b811e108a6d2c3351b4936ce0638db2a2ab13948aa4b798ce22de29b7c62b26dd4b9631492e49f8b066c7e25141833e4502793c5871e4e0dfa99dd33b1f05552629291c31f75551e270874eaa8b0eec75b55439c9a3e967d28f82a2d745ac3275541857254fe0829242aa7b0a4c8fa5489a91253e2a9dc1cf09ce149a6a0cd4102563672a9cc4f10f7154de037807508455106038807509b51ae6038806f014602b435c401f866e01c403980ad015e441c00f53f7a882) (q (ReplayFast.packedGroup 6 0xca463f84c3252e1b8c3b683ecacc706b4aff82eb191958760d581a72c3959860908c7cac9f00c41e553ef858a4fbc9ff5295851212642c39294ac9710bc1458758ac8f3234b0dc1a918fa0694b0d52b985620482414c23d10510bce16380f705e540961499024a127099484950e58bba3d7c1469594850b0a1412343099ff2330a158cc9b0562324495c8c9d0b32322c184964687ab02ec1e642b1ac963214b278c7d037a32341438199036e31fc03482b1192a06c464080d307ae10ac3ac901507aa43942c396611939439634983c104760dd46418c8b193643946475661817602e4b16565d87a243fa1eac2b1192a593c63e81b1190206fc64c851f192e15141ea848d17b1593e67f82b1192a10acb258c85035e06d40d98c7f1932323406784990fd90ac6158965d19191c4e1c58e108563598463e81b11902032c0db8c7f00d206fc64c964b190a0a1c0cc80bb2c9e324421b86bd0e26598c644823d0561598e05c911aacc302ec0539647025a41ec640565f84b23222b2ec1b3037a3204b2dc12d18f959662e48c92acaf1054a3e5655ac123232b29c5a10461592eb2592b91939592eb2581ef03ee029c260826eaca30acc644564b817258c411852b9a572591e64b91e7026e06c464052b9a572591c64052b9817204b463e8c8b2c964ae4642564b817659240968c7d019606640de8c8d051606dc63f80690d8a1e5c0df8c990d06592c7d3564fa1be3df4b26c38d0911592e2c18587079a324295cc2ef2571592621c843519223db464956478176029c05c8f5f191217c483d8c94ac8b435c0358c86ac870b5c1175641819e1b02b1fd63d1911049e0de8126a57308bc0168122a16b037485a520788520ddc1f445e58b064ae464a8295190e0a3c644829d193a09dc90387970bca02f405c86831932144c29b852f190204bc64b52b9851e322414e9610801b06a416d80070eb2402437e800d0449001e0038009257153a613b828f0522321464681eb05b64a5611286cd25290bee63e82fb1919087e07a94e883d307a4140823b043d58f606e8cfeac7743e464e5639992646b46485637825a584ab1ac4992c2558ceb048f2b2c63166c64d562f83821724871562d8b0617aab15c259190d58a61eb83d9192a14bc64b562780d60a0c3ac5625885610a42178c9119263274b0191acac47448c7a751d5870e4752b10c1a919160bbc63e561f81e60482b0ecc7d2c374ab463f5619815202ac2f556018356069cb008c7cac2f17c46445615a3c60f5c11f803b2c19584e0938c7cac2317c464e560f8be23252b06c0cf00c5582e1778c8aac130ba4645484980d62122895c199034244ac64c560781aa0a2411e83d7251558167b68c909ff700040048ffaac07166464d5601a39a31faaffc19902494cbe2c3837508720f12914d1952ab91bce1588367033e1bca77ac5972451343e19c8083032d2f161e983d71de92e0e5e28d0e967b4cbc5df4afd95fa2e0c19e8b3ca9f72ce45e0833d16fd2d26a7d8afb069e2d22a7dc34706862bb2577cafd068e0d0c5774d719bfe04c46b8504fa09e53eaafecf31167133ee0988135026e33eaafdc3352bed355eafd8d57080a3252afdc40b0802324a68ac4e71a2957e6723823b1cd957de7c081b9065957d61018da4abe715649c455f1abe2074c0e4892cabe3284c0e38936abdf03e40ad54ed868e53b2af6cb73164e0cf45d455eb88de126aaf4c6710cea2d7aa35c63928d5341e0e98d070a4d579e2e48420ab1f0d0cac7549b839e39327d4c4e52935344e7988fa91e5932de65b8d12abcb041498e55e3874e54daaf0c62f1fc9363e6c792baabbf19fc76f55dd9f5e132a9d4c4e72751576e6fb812d1b2934ee0958d3aa9130ae4a44523f856648fa96ac07300e20b0c7c0524789ce4b52775c61d1dd5428605880af00ea01cc92347eb8fd6428494b55d9856609ba1dac3a7076a40e2aebc02f08ee575626d922509a9261e4c5931b130d4e5e34785130c8a4e5aae9c33504ba0a4419981b9017d574633d9588a7e34fc427384e31755573e19a95cf049a515aa7bc4710742120c29d94f6ab9f00cc0ac943eab9b0fbc28384d4ab97154c0178251059645948798f81089205641fe55c980e601d48795321875a4c82ae3c251066a3694ae2c2732b87036404855c18aae083481c52dd86864b74a7c4103857a040c16855bf89ce1dc2adec34310c653e2addc5d70bed56e622490acab6f13b48c355b588b22a827a1cf4323dd56ce3d38e059c0a184c2b655b189a23d9aad7c5db0ab508860f3823b044156b64e28207127d486e31a921b275d47b62eb91ec9fff3ffc51d55ab8c260b3aad4c5d70ab5569e215845aab4b106c8a555a38a9a488aad0c0dd04e9567e0f888fcab3b175c2ec8c04ab3707042a355998c6a45aaacbc63b0ce20d3c7f255958ab2173aac9c2070bf1521e31f9486ab230cf4796836904864e9aac7c6751e993f5607f8fd4a9d70c0c18381bd29d604827eacf83093e3f52ac6c4db1ca21352ac5c5dd0be9436e00d90daab13081c2ad558784063d12ac2c5512b070e9c2bd55818ce61d3aabfc4550bf554f61d38482aa13113ca9e525ba4b615c293fc3f724fd39762278447228539060dd95089c7338e411e823b1c8138e671c823f1cb9075615d82d08053147c0ea4023806200a4011801b066e) (ReplayFast.packedGroup 6 0x1ed4648809f01ca402424c83eda1f232620a0c097019a1fac64e8245190a017463e81a300d21ed4648809f0042009c158902720ca1fb40a087690932321c64c8505017e1724649837b07da40fe25c90b2a04f1ed4648805d18fa008401382b11ef7109c21580bf1a53478c67f4097819a1fac64e8245190a017463e81a30f6a324407282b1017a0a7c14c8c8d190e0b6c18d80970282051c21b84b9252d1fae1228c8500ba31f40d187b51922027c2c384390fd634a464480cd207e0b6c87b8c8c9a531fac05e87b519220914642858700ba31f40d180e505620a341488c87191a07aca74831b05b64a542489021207e326464b86fb019e1b6c64a8d29028d1fae3da8c91048a32142c3805d18fa0394010802705623dec86580c1019e227405f8c9505b6110421e8c8d1932324c81387eaa197017463e8245190a40fc16d8c8d1ef642c61588362a07f1ed4648843900ba31f40d1809f00d21b1c3af86c51ff2091464285871b23364437c4f7b8f6a324421c8245190a161c02e8c7d034601a404f82d7113a1b1436386f91ff21d7c6c8c225002201841e0489d8f6a324402e8c7d01ca008401382b10182033c05f8c95088210f464c8f7b19250916016889d048a03346c88c88848b04ec44e903f005a42c414a829b051e321c6468c89048a0502858c89d2cc940fe3da8c9100ba0084013802d0562109c21c8437193a326414e8237017e0b1c07e84792165227644e80cf019a3254644828f2235227664d8595005e00640108027005a2274644947f207d227602e8c7d1936166c64e8595113a1ed464884390346027c03480e52012124464b84991932397415885f10a2614bc64a41418f6a324402e8c7d00d2068c072809f2012124464b84991932419436d8141063605948a090cb1901227616b90d70b9d1ed602e8c7d005e1ed40d590ed19311ed602e8c7d0f6a439464282db191a42c444e858305ae027c158836321ef0a4414b8c89190e033411e8848a1cb22742d08c9aa16300bc2138f7c9f4f32348ed8c869853017463e8021004e0ac485880e1191a425416d8c84913b00bc1e547b5805e0f2c87d844b1932017463e8427035610fc64a80cf013e1114649806d0d8a3fe42c18c9b0b4232146618223044259a46434797913a326a366c6cd00c51e5611e88290d9b000c10e43c98d9a330a1bfc28f005a590a122c2d70465025e370871103d6091202ec09700ba327414e8c8506fe0a646438293191208f47f982d72c110dfe04b805d193a0a7464280f318fe0a7c6468299190e0c6c0f5809f0f2d01761e480f318fe01a407b80f5013e1ed4644879500ba326c1bf8f7719210dfe21c906501964394640405d8f2a1bec04b87b519120a3c64280f318fe0a3464381eb079201a404f963920ca30a4648805d06fd30a604b80bd005e0f3a3cac0f318fe025c3da8c89052232341468c8706360a3c64281eb013e1e523dac7b5190a322c17796088b3f167c98b47b5847a00bc3da842f087232547a78c908f6b03341e480f318fe01a404f8097017a00bc1588f7d1922161c88986f88793025c05e80a901e631fc07b80f5013e00bc0108027012a069c0cd81a5193232046468f6b23f20a6c64e8c89190a08f41e48c912516581cb14846919290f261e48c9a891b324c2c191ac812f009c01082b1091a02fc04b8c8d19160baca5d448d8f6a582c64280f318fe03dc15880cf039a325464e843f088210f46488c9909ba324c2c384c3019a032c6448c812036325c24690e518511ed604b8c8d0f6a322c17595fe8f6b109c055960b190a03cc63f8069013e1b143ac86c71ff240543b68505193a1ed4222843d192232542c387e100220dfc11e96508f6b03cc63f8069013e109cb058c850d8e1db42828c93193a109c034809f0d8e1db43ac901523161ed42618c99089611046488c950b0e0dec1e0845507d11ed6213802f00320fb41f5837707fe0ebc6474505884e1134227844919223264aab8c92812f03cc63f8069013e069404b81cd0a0a109c226844f08921b1c6488c9919261db4aab4505812e03dc07a85051dea326a3cbc6fb0f2b1c0482b45058bd6025a0e6c021004e0ac406080cf017e110c64a409781e631fc0d2960b190a027c0728021004e0ac464e87970182033c05f8c95087e11046488c990b0e1a0c04b87b51f4d025e0678c950882326421e8c930986025c8008795028614140b28517039a3dfc6404797993a58c40798c7f00d2027c0d2960b190a58e43628797005e43dc64c966b0b0e0f2c648566b8d06027c7d350f7ac7200bc87b8c912422582c642858701e631fc034809f034a1b147fc82d71986089437c8c8703ce59a611e9667acbe320ab1cc439086a58e2b18c2b12c62191c092563181ee03d4b17c5590c49582eb05962e8b53168c2d48624ac130ac4092409fac12327404f9631013e09dcb32c02d0461582604f8277005a08bc1458c8d2c12027ab17c02d045d4a5e28a8c98813f32141408c87050e3234b3383292cca0a2464e82b1013e3264b1784790a29027e6428281190e0a2464e85c919260a1c6469667065231fc18c809f01ca00bc26192970dc61db41f6837b282e3242b33cc8505620a1c646828122f6321ab32cc85050e323413b82b106c20a2464e844919261134648837b089e32641408c87050e323404f80e50632))))) (q (q (q (ReplayFast.packedGroup 6 0x9fc06683d90446321411e928a84473c3417791e6842f154c2bf41cd807609fc066928b00c6321435580552046073210acc87033e589a0e6c2b104fe473c9458c871122321204fc09f0283320400382b1025a598204fc141013e325a0a0c0df088641ea04fc0070562127c09091e6812f0e0c70840958526446a02ec007257100467f18c7e801b0384812400780ba31f43da8c91012e31fc0038437086210ac64c8c93192a13447a98cfe800f017463e8021004e0ac40038c99001a025464e844f017e34a4008875d190100463da8c91048a32141eb80270042025464e80071932542464481411172160c02e8c7d013e004400681cd06ca43640d490f91919050604a8c9d048a32140038c990042009c3ae8c812a1208f4644409580ba31f467f800d012a3d7c64440958f6a32441228c850b0e001c64c800d039a004402e8c7d013e0084013823d0282067464090af2c0e3252006c011048a32143da8c9100ba31f404f8215012a085c64e8587001a323414882971912321c11e85f105ba3254381875f24024cbc6498f51191d025605e8011048a32140038c990f6a324402e8c7d01ca025406780cd192a32246148293051a046c64e8c870d9e161c184421780220914642805d18fa027c072829f0532323464381a905b642a210ac011048a32140038c99012e31fc02e8c7d013e03942688c9300da085410b8c9d053e32340d4908e842f025c63f80071932134464984b90022091464287b51922161c84d4215817a00440038c9900ba31f40728095019e033464a8c891852046c364876905f900461228c85000e32643da8c9100ba31f41588491192e004406780cd039a325464480bd0a5e30a4149828d0a1a3274643858719864c2417e40118f6a324402e8c7d0922325c1228c85000e32640108027002206746408533078a327410a90af192a581c64492a123e9085605e90c48023091464287b51922085c646801105220a5c14f8c89190e327403581eb0b0e08f495a401186fe0914642801105ae085c64687b51922001c64c809718fe027c15890650e02088c112821520560d6c643831920ad08961228c85012e31fc04f88492056321a111c5830b0e58ea008c0071932088c0088c9d06ca113cb168224842f1ed4648805d18fa0914642809f05b6004464e83650eb2419435786fd044a0eec1de86cd048a3214072821700b21a52112c09f0eb21bf480a8245190a1ed46c88c908023088c1228c85000e326404b8c7f0f6a324404f80210b0e0dfc3ac86f9202a1bf411e82251912004485c83c107ae32521bfc0071932025c63f8021004e0ac40368c93088e1344aad4223800e326404b8c7f056202f4111806d1926134428a422386fe32241228c85013e1d6437e8223193a0a64643823d1fe5088e3da8c91013e161c11e822286ff091464287b51922027c149828d193a321c2c3806b1fea330a122c0071932091414a8c8700d6027c1478c89019a017463e829b191a06a4363876d05fa02f4158851485fb025c63f87b5192212e426887ef1925091617e82450f6a324402e8c7d01ca00b41eb96650b060f0c3ad8f79045e0b5c944965485fb09140038c99012e31fc3da8c9100ba31f404f802d0922325c08a812d190214cc17e8c9306fe1fd21e2c44f21890bf622395b0848b001c64c805d18fa00840138c95215e33fa0e6c021004e0ac406080cf017e110464a4007805a001c64281cd0536590c0038c85039a0a6c02e8c7d03561ed46488499012e31fc07d80f9013e039401688870da21d7c122900900d601b40058c8719260f142c182370b960bf43124245805a0f220e6c007190a00b464681cd048a0334644828f079322741bfc5830461091664687b51922039402e8c7d039a06ac24c809f20120d9464e868311fd07360038c8506fe322406682d700ba31f40d5802d04661794117400780ba31f400382db0fd63232003c24519121ed464881cd193a161c1e4805d18fa06ac24c809f01ca227400390088fd7091464487b51922073464e858707920ac463243c98f6a324402e8c7d01ca0a341488c87191a0b6c1e48886839b0914644805d18fa06ac3da8c910932025c63f809f01ca0ac414981cd06ca40243ae82d705b6320464680dd06b6053c0ed475d80ba596a282c587047a0502122c0cd00ba31f40d587b51922126404f823d0282161c64e8c9b048a0d96035806d2cb2321a122c05d18fa027c0d58c8b0f6a324424c80e52012479c16b907e82831d7480583c4812f1ed4648805d18fa027c03481a3048a32143f58c890a0a03342c180971932126421b86c70ebe0f14008823d2101025e01387eb1912025c01082b1019a1fb405f805d0f6a324463e8141085634a20a0c141191a009c3f58c89012e008415880cd0fda02fc02e8c7d034601a404f80e520ca1b6c7bd82d706ca0c6481f81469ef701a41228c8500ba31f40d187eb191203342828583013e08f437c41418fd632241228c8500ba31f416d81408fd71fac64e805d18fa008401382b1052607343f6963d017d1fb63f58c9d00ba31f40d180690f6a324404f84270892113c22186c71926326464a875f06f612641eb83be8a0b017463e8245190a141416d8c8d05ae322404b90b08a0b322404b87b51922017463e8021004e0ac47bd8c890282323406687eb193a017463e81a300d2) (ReplayFast.packedGroup 6 0x33c02e8c7d0352068c0d58c8d18fe32640388f6b2c21027e0088c95013e027464880cf039a321413d823d019a067c647803d07b61b047fd806d0919067e04e8c91070602746488f7d0022325404e8c91019e1134b08413f807a0f6cb064011813a3244142822319260274648843f0562015c13b819f23b6321c0e68c8503d6027c067827b047a001c16e86fb0e021da482b831908ca0ffc1f584b9027e004213bc223192601b404e8c91087e027c02b80cf039a321413d823d019a0ac414a884904ee3e9a14ac09d19220a162c1926284ef027c06781cd190a09ec11e80cd000e0ac436886f8833f32340d6819f19323d8c6404223813a581204fd649193a0274648960323e5027600382b1013e0274111411385ae001c15881132c2508a621e8c6283d3001c15881152cc1027e0e68c8503d2325404f80cf047a09ec11480cd0d260f6464b8007056244ac640812118fa06ac7b18c988453001c15882238242088a04fc587013d088e0f48c950446027e04f8c9c8447033c0e68c8518fa07a464a827b047a033494584390a0a0f6424c8c97193214bc7b041e98762033c0e68c8504f608f406682b12c0e0d941eb842b193a1a4c2c181e9190e01cc14c80bf00a631f41118803044b1d6436090d90dfa000c08b821c844706a41128c8c83d3073464280cf047a09ec21580cd07ae1a4c2c19607193a0ec41b2800703d2323414f8223044a31f488b807118fe069c8388c98844b06ac1f64223839a32140f5806b08560f5c067827b047a033400382b10eb2436437e821d022e59820f4c1cd190a07ac035842b019e09ec11e80cd000e0ac4b0d87590dfa1b4410e41cd819e07a414e8c9d2c1e326c0e6909f192107360f48295053a3274111829b191a02f406780cd054208a41128c830e1207341b3875b190108a611f8c83044b07bc8eb4223845207a414a80cf0542088c786826e8447323c1e9803d045207a414e8c9d08720a54643806b0536323413b80cf044a3204142823f1906322c11186650a7a12da142c0cd2c421b02114c1e9053a327421c8295190e01ac14d8c8d04ee02f406780cd0b06165411482fb1926318c647803d06ea0f4c14290a685f70f8c2ea42858b0610e40668007056208fc64191d7191e0f4c1e0901502421d640d48c7c83d3015406780cd056207a464a900d192601b417d8c91050a10c41bd823f1936027c6418c8b193a4814801908305de0b9c178827f0b0616546468c7d0c4a06a43ac901507820f641e98c9708f6323a17dc1e9192a0154158843f017e00ac64d85a1223d0a160f48c9500aa0ac41428c99088202fc22084692c5220e2142c1e9192a033c00382b105f60f6404f8c97193a0a141bd843104fe033403686c70eda001c15882fd19020894b1b42fd8a7a11841ff83e885f710c403681e9192a033c066809f193a09fc18486990d82160c01d920519050a1617d81ab2c2507a664d80cf03d208562cd961083d3033c15082b12c2e08c41ad9280819f322464d8215019e321414785a105f9033e0f48c951912085402b82b10bca033c2178429193a324c1498075017d033e64480cf09823272067c3c9190e0a040f48c95019e1b3c0f582848d9f322488296468bcb0f2464381eb0502322c0f48c95019e322410a84270896113464c8c9d050a598c0d58c7c850b01ac362871105090f261e4823b2ccd0f260f48c95019e322410a805707920ac464585e52132597c213844b088a11346418c99192632740f3806d25560a247fc86f52101179664581e9192a033c644821500ae0f2464d82b1190e01ac14082dd0dfa3fe436785e5017e109c22586c519321bd6b31929318f9179603a85e5108d1b3e643806b019e0a4c1488c9d191a591cb2545e58b2616642ea41e999120ac464d8215087e179464280572132321c0f58469013e32741e481e90df61c0414241e983d2330c64182d704ca322c9b0830e8bcb0a3c2d09280842b1d7436785e519221bd46498c63191e0f4c64885e50d9e1bd46498c63191e0dd404f8c9d08720f241e0876b202a44843da82b3191a320414680cb04291ed636782b10476424c64146f599221b3c04f8c9d087217941e4837b0dea032c640875b07821d5c38082b3051a321c0f582848ed710e4793956503d658ac641475b87b211a429e8c968deb01b4367809f193a0a24648843922420acc1469647190e1b140f590128d9f179437a86cf190d1bd637a8c93192232543ad875da08a32123adc3c921121d5c38081eb09820a1464e46f59922325421580cf0bca001c1588075212a32143678c87056613041488c9d191a591cb1386fd20421b4616b82db2c251b3e15886cda5864262364d0d71fde09ca2f2c0bd056514361eb960c879341146428583098232742c38c91235a0f2464a91f11eaa108a21ad63719010f2664d84c1193a411464285871922160c8d68c9307923f9c64743c988a210d401e83db1aae49843b543bf8476079c01d86f52c1907e60fc823086ff10ac1e8909c86cb3244642827b019e109c00382b10be23274224844f19263264036837b07ae587436286bd0eb23fe43559015077e58d416b86cc86b732742248c93089e326403680cf084e07bc0fb8c83190e09e418486c50e22473a184d60105f706ac0d682fa85fb326cb279652848b0374640822599160bbcb2d4223992e)) (q (ReplayFast.packedGroup 6 0x13c8da502580960e1420c83ae9d2706e48ed4ca78c363a4a5e2cca707b22f12811d2e71d69408625a868d0a85404e0848107093934560e78d14a0170a84a58500989ea5522801c33d1ca53ff61558d069ff7470ca9d4ff5855650427f7d267027645b27eec5df244d3e9e31395be9ef7177c64b4f799ec211047aac0a70a253c9e0da904c9d03073c6c746cf8bb21b3a320c22b0401163e32083bb0b1d39ee2ef934325a11b8e2ec86e29ca70afc9174e4f8c720d0c82a8e11a5963eea6f8c4b50909364625a812101d603dc2424d8d89c604f49774d71a3d6193a6abc0ff293935362a890389a3318bc3278d190fbd35060e394f89a530aac8514d198e9652d208ac5ef06d1044608a81110dfd34062a694868ca3071c328904129f133fe69184650a85321e5548a8d14ce321c4e848f391e60e5c9d887d524061f4a64ec44308d1326e2a692d11b1a35d264cc5d30b9a0a6614c85ea992f49242fa470b80d61c2a64ac0dd03c1324e155874320a91b4e08b86d29923095c1004c8f840e4ef4808429b860a0c1c14d81f8991b37b40968d8a991713b48b64c89896a19ba643c3471fb5321631a903c9907073c8514c81840e31f21cec043073a1d4c03d4c7d8c561e4c33e87ab0e4231f263fc7a70e3231f6ad5856a98cb152c30392450b9d318e0a08c5d8c3e3da262dc4a3107530a61a18688831f065c0c783372a551a2e7f6868a95ef12ac45e48b9853e070445c844f06c2054c28a48b9a546064a30bc54d0c7a185a44ec2b92991224623883f72b1a1222443c5530282085c13092709093166c74a484782b605840dd84d49067448c7be482981524432401c33d069e2e523f7c43d07f91fb621991de8fd7064c02381908f6b013402481948f2f1d3c30685688f2b0cd412895cb004a4e423b6c0ed02b91dae07681af02b91d7e06b804701211b4e08281390da648da3aed5e515591d6e2da85dd1a991c265738af68a4f149c99b84c48df7137c2789209098d1be6ada8abe8deb174c139844925391b8e22a90a28dbf15840a046d184a20cd413946cf88ae17d2363c62b1e991a6634c8deb1ca6147c72746998d3208ec6f8851f1d011a6611d8e7a8d270cf40e395988bcb0ea424445058c1a3d12260c1c7020a4cea247c4e90cf9123619c8190887313a48cd4435a91a17da1f6c1051f690fae017801d02150fa66cd812b1a7d0f9e2ec85d7181d0f266a08131026a34021e0c61b0c460c121bfd2d70b9d0d962ac85530b710d6e95683048613316c62e9184819f015406742fd8896085217dd5711ae10bc615b953e85bb17744394223866e088a10dc2ab04350b6e170848f0f710ac6abc87c9048e0a5636f8142850b045c255921684ef565413685dd24bd091625b953c844b080c74c4223a302530c720944c843b17741f1918a842b070428941e984a2174a0e6d2710742067e019856104ae05061fb85d2827f02947ee80df11fa1082089c08b0752108a071c6210c320c0a04fc42d035a1af204ec29f23ed001621680c90806130c0a186e320021db435b83e7000a01ea02ec1b92a41004606991188013012c68440078bd611242e9400387e2450a000c05d18fa33fc000801101ba322413e8c8d04f2321c13f8c9d04f658cc6424001802200040a0962523c500060018c850002322c174830c8007000c64181e7013e001c3558ffd043a000400880c10226002435e40078006320c01d809f00ba31f400880ab025a32048f1813f0a1a02746474003813e017463e8011014a001c0968c8123c6038c355813f191e000c38186fd1ff21d7c0cf806b00da321cacf8c92833f004402e8c7d025a32048f1813f191e03043ac929303d232648778c9107ae425c2864003813e004402e8c7d025a32048f180e30d5604fc64780510006322c8f3821d05ae41fc64d4003827e323c00880a50146001c0f28003006614341c18c9081c7000402e8c7d013e00440608ffd00121af408981a31fe631fc643832921c1002603580690012321c63f8d190439027e02e8c7d002208f4b1f409da1be3242000c05d18fa0044b1f8001013a08fc11e8215190607bc642409d8022030402e8c7d191a06a404f87590dfa1af435580010156067c64780e3190a0b6c37c8795039a160c02d850d0139038e000805d18fa32340d480110182027c35e86ab033e323c0548007056258dc640908301c6320a04fc001191a017463e801101520294003806b00da00246438c93013e320c0f888fd191e08540cf86ab1ffa088c8418c8484470b6c10e4215802202a411e822f1909067e0088007056204fc8f18434813f000402e8c7d191a08fc04f8c8505b620ca04fd64500033234000809f1909038e00880ab033d027e02e8c7d002258fc04f806b190e017463e80111a52326c10a920a813f017463e81a90022030405486bd0eb21aac80a81cd013e038c6448c8f027e08fc64d8c83254e4814648858306fd073602e8c7d1a520042071c05d18fa06a400880c10d7a1aac05580a50146001c228809f1912038c64582e705e2033c641819fac2a1e5c64840cf83de475204fc245002102762878c9080030b5c02e8c7d191a06a400880c1015604b464091e301ba322411e809d191e437c64883d7044a0004004911d1051027601e813f07b61b0435580091ffa0872008c09f0022325404e8c9100ae) (q (ReplayFast.packedGroup 6 0xaac21a4daba93a523216ec24305b91a96352852c9b33003c9209181049a55d26c9d523032d36263398f489b0306bc0bf81da9adf12648a24d39801e544412881e90ba21884afd800c994f03749884af7845652da46bc0e12129087e10f812085130a24a7d48d181fe4bda38ac719247102d675b8e690b0e3b2a059c5db10b1029620084c480ab08646cc40538ce640f2010c3d31c31005615595ba801f003c0529049002a4b0ca71800f004202cc029812b25fa02d469c907923520c5a029c05500a61c546c940b3a9c64dac1558131026e003c0298d6f01660c5a465cd6f026237ca05ad4e300aa02d40988e3f0476396a05ac05500a6360411d8d88814b0154a7180b5014a0acc007936b00a60aac18b80b3254a4a2cab740b3816602940f091a903b5231e19b8daa917b0cecab448a189720ff2445c33904d921ee3d387192b56404242cc6732a8d20de15b92b8905b0ce48d540b78a664b2202bc82d1b39003e42c80b700ae234497580ff001e015402982fb191a4b0424f88bd0c662074921888b056e21ec18093b90676232c46b85870f8502de02b88d1001e4dac0e180b710f6216457b8f310fbe1d2c9c6837104060a8441b40b780a60154180833b001e52a445e405780aa014c02b8ca72aa64f4c4504057816e4eb49b5936d001e231c2eb805726ba1fec35192e10bed015e02b80550bba177caf988ca816f4eb405a80b306c64dac05b80a524620acc2f5936d068e003c74356158a9a0eec77687a51ae920de02a8836a51712d400a4e8780ae01547438ea71d3e397c15582a7055e4a2aa32c54d28c9584e978861f230d584631195752c1f095c1995471809e51c2b05c25123260cc431082c303823fac8b253458c524d12b04c4711e69243e67e890f1e11581e15f82b914dd0ee61d383b8ac0b3db48c552518bb24942b01d28508fe3f32b00c55703de15f2660c4030fb10006000816d02d23482000c00102ce3302affc13d22bd53a6a2494e9158d57d666e81711c05148e71785231e3932ce033806d196557be4e489b709f626b2aebc13d294956d619a832cab632e9c5e384fb17612c9e3198b26a08f10a4201845b208e01f2ad2cf2f091103f60af80fca29306948a4831b0e6e1b6c0a24d1d805e3472acfc6252aeb11e423b80329d9f3b2c2f88e8a9d1b3a342f88eceaae3446c05e94a6aad715240da8542aacb154caadd1f71931555e0f4844922c954860248210aa3b0a84afa4f558ce219d45c24e2d83d60a041234dc781563d526b4c561049e173a6b2c1311c5906766b281a3033a06a46e34d659aca066c0d28d729acb35a46b25511866a09441385145a13e451489c51c180e64702803c069200d54160dc83272bdd53ee061928aa2af029c05d8468a15742ac8ab8978a9e31534103856ca9d32b5c27d8abea79b4f346284f3989e213bc5f0451d9e623ce49ae451b8a3a389c28d94588a3b1474a2c48c39d9e230c73645d58abe0fec2ea54c987f25322a6ac35d287646daa64c50709b11d6603582790eb1529e0708468a93b382c2528bf0999b01ac0338ccca9370944439438987124c6aa46ce0b17be12bc6184e51899e394424254878c3a18842d651c7840e471c6dc547f8bb21f92a08c54d24f54ffe1278200a79f0fdc8a153c7906616d29e1c339127a01844cc53bdaa7a187c81c53918276218a9a1c24f0ac208027d2c1051f494cbe31485d724394ca61218320a62f2a4c4a2813d14f11ece3968789063e18543d94faf9f5e13227d2cfa529354c26a81911aa5df0aac9e752b98c6a4bda95ac4570bf54aae4c984e317c5347e3138d1ea54753b45af529d802e55aa94bc34320814a562a587caa3cf03248f3486390c60daa854c07721514a06082896ca4c343cc439925f88920ff21afc67f087e0d7a924c2ab127941061b5904120694916013810aa413090caca52078bae3202900c5470362348a8fbc5e9228547c609e94a71f0547ae103889ca15742ac8abd15713160d3c4ad51e7880610a479251e389c604f40828fa502ed348e69181db0a8d477e0308a4aa2e70dac3a187450e321f5c8b951dbaa0a2a2a8ebca790f9229928a0c1052281466e1a186710fca1aa480e860b2a0d46161a195112a0d2dee5bd84e712ed45e653082ab178d458619e9266a2af0d0c19e89689a4f349c0958d7ca2a3188414d5141838e5222895c5d71461448e96b830aa2430d0c7ed511d862e54c27fdcffb257544662e5862485070a1c1418e54a2270ce4990956085cb0b941ae510d84064c5273ece7d19fd44160b394f896932d24a7d412781ea049a0b0c0f902c143ee23784fb093543de1a787b8964f18d43178b26a1cb137c394504389be410a86cc45908aa3032865c639278d42c61f995d6997f0cd465f50af8bae535283fc61f20fd1ec633887b0a153139c8a850a78802481a64ec0e11939427e215965ca03706c480d42538aba094a84ec0372ae923e614890e6805710f447c401f8056007a3afc1890ebd1dae0bf876a995b019c6564163836e058a84dc0db2b4914462238510a1330cdca8e50978c56455a849c62722c1423e31993c2a103190c994507f88ee53c27cec6391f391ec631587b0803f005c00f507b89ca45e282bc2c527fd41161c1964c97af2f5c5f584f517c540fe7b683c7084140ae06b914a9f9b01347e650278216) (ReplayFast.packedGroup 6 0x20b4868959f8bba177c34e8b0ca8d3564c55052e987f617325eccbd709e213ec5ec509586723fbe04781928f93045c15f834f1fde48ba0b7c16f17ee2c3c5ff8aab16ba1f245f48ba30e2e567a5d1c34f1e6e40745d187b89003045c4004fef8e4a22cc3968ba389da3fba3e4cb5d057e0d3c1588bde863b13c497442b1822e13ec459416f863a1f245d19095057e4e1c1a790d509da573c3ea872d24ce04ec8b68719057e189c19285d70562463c6bd816f05a22a8a9c3c63513362ab408292f6a12b1f245888a6712ba424e082935697472fe45858aa7069e2e8c86a813b19164e1a3e4cae314f618d415b928125ed0ac61a782bf0c6a573c91a90d50faa1f4c2f1872d0e4655e43e482e105be069c07481eb056141365ab84e516a10c760b28803212a573c3ea87d30e5a1c8ca3490930c6a0afc933831d05c20b7c09d8281034603a40f5904d0563435493385d7231e12f4158504d8c6a2ab45ca92f72b3203fc8265093ab9e1f543968b1114ce56ec9ab90932ab957ce09d848ca8d3573c3e987231e6e200c4468ae314f62d7c5a085d70fd218d42ad945b21aa4c6cacc86a10bc251a2ae9c13d09c6574aaf4c2ab2969510ea21808f1ad957961218c64aba71f9480e87c8a70f4e1c5f255cf8c9e40d431a8b10ab772c44587904115e94a8e2f385e9017d200e7048af51c12200c5a0529f8bce4a7c22291429c134a8c19e94ed1621368e6d1812d1c1145168a29142ab5718a491155a5a35e4daaacfcdb9144d55d6273903c91e71534318862711e51e1e3c384ca8da7072425286d2aab30a846d2555389be2642aa3c1c71fe9548e7978484aa1355dc81354fb89c613a45e554f189c22632a77c54b1dd9538e10f8300a9b70aac26054d592f6139c5c654b792ba139c58454b392da139c5ab54a992ba138c583549d92da138c5aa4d6f9ade13a42738bcc9adf264c272898c99bb3aec66e8ecd1d8a36846b78eb2a92302ac05d81da9bd317642eb8bce9adb3f3c24284751b2520f641e8de9026235b26c9cd930329510e7e78485091611d423983af2886012c6c9548da7d65212294c4ef0a51515e26f8bcaa017402c96c544589562f22959c33d03a64acc7295443a8e20ebaa1fc4df18f94ece8e493b3105950ee55284e5153d4fb65f784df17cd4f1e150882c9f7b0ce47de509596b22fdc5c78b0b212a2a9a85ed0bd04d9434e95690d2a75b187c31193c6a73f06e4a2153839de60da291dd23b29e1003e0079610a6db003cb01536b801e56928e0c00f23814c76007959ea623003caba4fcd801e3f3297ec00f29a9404e00790129d27003c749449d801e1272806c00f201900260078008a3ab003c8ea48fd801e23f2006c00f00190276007809ca5d7003cae952e1801e573a961c00f29dd45d60079174a583003ca2b52b9801e542284cc00f21314ade00794449a13003c68452a5801e536a22ec00f08b94a2e00794b2a50f003ca485277801e50ea85bc00f216d490600793829c93003c7245231801e49da8fac00f23e947e600791f8a29b003c8a65169801e45a27b5c00f1ed542e600790b8817f003c05f4033801e00ca797c00f1e5d47a60e78e58a3573b2c8b251459eda16d2403c1c7020a201a89bd13709b1229e007808f23924b64aa588a7032943e61b4824305424992868c2a12b75425619e863505724bdc5d19599212703fc09d904d838612327dec08f04e53bce1558a229bbf175c8af4cbf9e023bcc2618dde98f70cd4b054c6987420ea40cf467984a24fb40f443258ce257a43398beb064a11c433c855318ee31ec65f8c6898f7003c19b8153290a0feca1f4c698ce219cc5f584710cf2154c19288d92bd213541fd8c6898ef0eb4943848898d3003c99095ce8cf319c43398beb08e20c94af4867907ee461ca428cbe839b003c0e683a924e119e600786710ce62fac19288d92bd219e4634833702a65214a5783f907f64faca1d90c50fd531a61928cbf2bd11d7602384888cf319e4230867117aa2fcc22b867317d611c4af4939f09aa45b46348c7a8cf319c43398beb064a57a433c8cbf08e231da33cc6710ce62fac23895e90cf219dc26a916f27d6266c24f84b50eba2ffa63bc00f066e054ca61929907f614e43f5943e864b19c43398beb2bd231dc238832518df39f41948f68864b19c463b81c1064a2fcc5ea846108ae19c45f9867317d657a428983f9290a266c82681c918dd39f61fb81410ba2156487c4c778ce20c945f9867317d657a42ea8bd508c2115c63d916d22e24e7c634c1570ce22f847b6812118ee126463445d5a30e49fc30f9094864b3ef4338867317d62364af48e7d08e212d48d98483009e0c940cf8385290a136ca828329070e175432190f8864b154c9b093d3256e0c944394e7d8ce219cc5f58fbd0d1a11c425a8e7c9f7b3ef43388bff09562f827dec67117fe0cec8688bf3228a46ac4cd8b950cf219dc7de874b212546ae338867317d62fcc27684712bd219e430281531ed247a45ea5199889e144a868c67117fe19e433b9145155a4344338867317d657a433c8677263a03fc05bc0b71f9d45163388bff0ce62facaf486790cee2ab48b790d1abca266a84ac3f70282556426c4d87801e55d46c380329cfb461c73e5011866e46627a4c5730c49067e00783af1ed205640cf4f318c4a3b2e00790d09d0f)))) (q (q (ReplayFast.packedGroup 6 0x5ade1fd95d49ef718dc7bd4f758abe38ac7ba85eaad6b0fd42e9546da8da135a295c4590a5534ee69d8d94a49b18a492656b387ea43cab58d2151d95349e22084649a1b349c099812d1a195abe1e7890ead575aac1ee83df1df128be22c8455145d5ab60078a26ad435a8451056ab9dfa0f6c78d56a997a6115c5f856a79eda47cc8c556a59b563b22b50c4f514515a6e86b884910e5382e6048c2509f6304a6d5ce0b1b55436625996a49c17382cb504c03a1b211646014cd99cd204c46c5484190825a6a360d6410d82030c66c4f399cc60f5c7334e5b800e173a71fcf6d0b32462a71bce2b1eba001c2af8f749c57173c2e880751d9536f6715812d1b792f665ec823b047a38fa5ecce5b047e38da5ebcbd917ae3ce45f956a589522902b51c4410a8d4bee76283db1d654b9e61a8c4909f6315a811d02325ce4beab50c4af095230c26e0c3d91b815a7e76283d71d755a763108394ad373abc1e98eb6ad330eb4084919ea78b4f14327569789ca138427489b0ad0745a43f55673ad0613a4b39569592ae138c567499f89c613844cf5693896e3f3a882d51b220a3e0ab45d68b2a9d504ea199412ad232c9c327568f8c9e1f543eb813f8f4e04fa910c07300de4882404c0ff10115a361da83a72b825a2e107936aad1301cc0378272a5fb080c90d5099a1324bf40195687867a40bab42c64b0b815a0e4a484e112990d163478f4a82330d1408c82e0932326444a35681848655e2b3fc207275d59f6082823f05a959ee10180ff076959de4168ca71f7959d62e18da0accb148472c51758212041c8ba52fd829e4e7c97e5569a5b23424a6b500ba01620b2943d2872ad12a0e5418ad6a9fb071cb3a54ad8246049407a94fc933b59944ce5379acee071c9bc8bb4a1f70e34241469b8c561a6a6ccd24f1b3139ee31c90fa8a0b18dc73d40d38c0a1412014c0d300512bde2ae8af6a77f175c9834679866a19e2659c0691965049e17b8126a40711cca564d8d8c56480a16dc63905b51e5e33a8d8c8deb1bd42e7413f8c521e5a042c085027d38763388e1c86db139c1b6452789be149a975c06f25d519de2eb8f448c2f18a430b45058cee1412178c63505e100460d080108de703443794005834e00129cbc1c1272d48ae31593be8053068401448efa45623ba7b8c6751ee14b0691592c0acf30e642a78568acef26140e989baaceb074c4a7567389c62ac2a00ceb31d760f4476253ad8c364eb228ac5151a454fcea0093f2ace311fc312566f89c640f2729c34f1ca559b6593903cacd7307c27489c4acd319fc1365667824640dc23a8484acc711bc27d8d8cacc35984b318930accb137c4cf566389c224d2b30c4e909c628b29e6c93909d228c29bac1311b294c5e0dc8fea95fb4dd49e6415782ae2bf426c86231c812bf60ab84da95df2bbc57e5231a62e475a4afc95f271a4f624b1cc0b20062daa4afc95f09ce13a458b495f92be13944b14a33927613a451941918672053c84c81951f020644041853f254248c2b1cd63904d9003e325800eac5b58b47e7565f953e1384551565d933613a45ea5555aaaa1fdab2dc62f0d0d59661a38a28acab3c843435653a622055426d565182524c92b27c3a5254958f62bb963cac9b52442a25647a416591ab25c0f706095926024804d032d4af62a892bd07065062b22c3a52c89591e118828f04d959162a883ad2c412a0e541834315290dfe905837eac8708c496b926eac7f071c8d0563d88f61892b1dc1b9210d58e69d58270ac6f0eb48ba51bb874e46eca9e5635851e55b2b19c34326fd248e2ed8922ac630f040fc53cda79a30fab16c4712b1958ae30f84d4ac5313d451e56278b6208acb10562588e21892b10cf2f2585587615095baac37011c13a561786ae0d6405f50b7aaf642dab08c5130376136ab05c96d039e2d5ab01c61f20261212ae7c12d1b3556ee136952104e155eeabd84849f2318bc26f84f11f21567e2598be0aa9b13ec9634e119c220daa8f8c46f09c647c2a7dc4e30e9d53de27195d6a39740b48e59054a9e3176442c54afa55a0c2aa54c22b0b614e1e2ac92c29f5317647d452e1894628f28c0c27d013d43463388fe4990b03ac1834bf5866a55324c8c4e715492066a7d94f1132107361898ec8801f05bc0e6800f23022fd481a87d50e32175c40c897b24722a3240cd0350fbe1d2c3e987231e6e1f5438c8325068e4d7495d8d61190a41041b485dd087643440d0921b246e516c0b9881927b92fd65fa8b8ea3032ab415b938697eb0d1c3f485dd0bbe02de34e8bf4801f02dc0e6816f206a003c3ea878925c22e2c8c0833b066e094433c833107c604ec2668b88a5c340d43e98f3726ba17746b092e121a1003e0a98337206a003c8c0833b236f09441985181a06a1f4c79b87e92636177434e8b90801f1f4c79b8153003e0cdc95d84ed2302188ca5791b703661fac00752e1a06a1f4c1a387230faa1c6491b919702524102868c69d155102de0e6816f064a2fe45ca85d72b9e1f543ef87190e962ab4642921b246e080c07f93b317aa13942708bf317d602dc8b741cd82de2c44585887d0bae43444ae918f296e52a42748b0325c2006404681cca5c321f4acf91670fd253dc19d92e0a1a32c2c588816f21a245bc276959f263d43462eb8b0714ce40d48c7855b0fb6138410186a31606) (ReplayFast.packedGroup 6 0x2f47f04d1384560c2a648c61f22ea1222599c61f22a12c5e242957b26e12bae00c81091b251906162864093cb47fc83883009397189caf0403b842e0e94ae4803b075a154c4e5968501fa58824e5c217074a572401d83ad251611c48e89684844f089c72d47b7896612ac4c74767896651121dfd18f13c100ee01d83bf042e1edc01283970c4e272c64889e50faa1d9c33a935701fe2bac58b94130ee12c5e325969295d718bc33d85d9162e2c0c39484f5162527965758ae313ca3cca3b3cb330ece2c7a648d0350ca62ccc2568b1093974bd44e5864e93cb2b943b38aea939729a43b38a6e8f6f00ec32587b7077e3244133824313ca278c4e5935913ed064693b92a5006612040c843bf8c6a00ec3278217072e00941df8ea10faa1cb4689921114aa1d9c51b4d1394061d9c4fe43bf80760ce46898ea10c6a192c012864f1bee0efa721d3212c9d0efe3e98f3706ba154c10b8e990ac60c3cb4d959129ca59542ee85cd1eb63d441df4df78076099c1258e43004a154c10b95c91d4218d432787d31e6e0ce4ac894e52caa43542ee84ed0b9a53446c383f90012013cb664d1380760ce431a864d1d421a0413380250486344c15b835d0c960c3cac894e51d46485c29f812d1bed344e4e78d131399324610b83ad074a572419b8c91213212049524c918aa63242908d23505bb0b74abc4a8795162a1c6b08a78a28b15fc8ba954ea1e7192c1a24f9188b23e42750c03b0c960d143dbce99042e0eb41d285532d365724750950305660ce472181d9010649ac01947678fb61a8c3ea87670f6d3a861898e3a9c8b176495a4dd988aa5144552423f9c8a08fc7454d79955a115455d4c198cea28225c1c5d915c91bd622c8bf308aa306201dc217074e00ea349c3f725e207a464c844f017644da12dc33504a21bd201dc03b042e5bec325830f2dde127c1ae966726e903f61278d6921e6179c1fe40578e12200c1dd8aee8077192c74c830f042e5bec1ae85c11c7e00ec23084b71d463adc76083d7100500ee3258e990b8238fcb4d830f01fa11c410b96fb06ba015c016825b2c5a3a8c7228e691d6e42dcb33870910060a1c0f383b7076637646ce803b00be35e212dc2170c96154c02b8e990b822c9c32687d31e6e5a6c18780fd08e25bec24092110d26096c340875b8a7e4b4a349c4710c3a03e48a284db0bba17a45c1425b9d325a6c325830f042e5bec1ae8ef52b2a096c71d86931e4234ea02bc64b1d32170471f8b270c9a1f4c79b969b061e03f42388217074a154c99096fb06ba572401995d5049e35a412993ff07f257142ee8597056a19fc5c18fcf19fe03fcb6384ed2486015c3ad8a7697072c9c24096b92dee38ec188c2b301ba4b4a0b0ce9f07ae3a8207ec217074a498410b83a50aa64c8474c824f01fa57240198f2f0aa6192c2429037250a03bc18886491dea462c1fe949105f503f6593864d0fa63cdc325824f0aa64c8410b83a52b920c4424080331e5e2c9cb7d835d1d325a6c2e080fd0c3a05848a285dd2dee38eca8f95c3194e2e0a07ec481074a3bd48c583fd2d7202ec07e56fbab8e012c36856f9837602fab7bd6550d2532461648c90adeb18148c65685ad0a3a623dbc7b7043a1b3a9ffd69b27fd5bce90582272179390e12782669b83020c04492a325d10efe72f8ea11c8637041df55918fbe1d2c3ea872d13ee2824ac88a1899233a64b4d8c90a8df482ca3756f189d224b27efc4a51fbd547ea8f8e428d2724fc50c89f70d262822b77c709094e200a92ac63324a948fe76580a3247d5766039806f014602bcaec4ff39fe640168028e2caddb15648a256ebabf60572b72c5d91829528eb7294a2add317642eb8b98a257176489549b7add226dc27089a4add313a42718c12adcf38fc2e14c838556320ab52c3152d495b9626f84e514595b8e1559062adc3117421056df84a25b42a8cd51917fd527ea4f874ead4b12dcb524eb39d760f4c75956dd938e13a461056d7adae150ab6dcb3d18ad3b562e785d10abe0ff2693d5c7008e1b42691cd232166349c76a450d80761432691ccff0176348ab6cd3672a5e135a974ce2b00e63b2c9748032adaf42cc76a4f738c0e3dcab6ac54d0b195b4e2278c988db31b640a34c63a2c2318c796524788ae491a90cc2bf067a4862b62c1d30d4931166228baa98c7090c09d8c62a7d74facb164d2bad8a34ac0e989beab4718a4ad156d1866657dc3b64d2bad8a2622010cd2b07b6008280fc4832af6407ab67c4ed0bba584a6b9c137026235cab66d169032d0d8e19695f706c516962d285ccad9702340194e0d987a045c59f4d479c1a04cc6a356b9a422049405d929a9dab55ac0ed854895cf15845734ed19da20f74b5c4ed19da20f6476a5211a39a48448b656c9a6ea14f4aed50a1a14212229c5d38b08455b1e89f811f037e135a573cecb15ce01cc715569da49e4c4426b55ed82a611dc1fd84daa6ef02f49bb4f75a54243125a2c6232d392b9e76585c7015e3dd2384d5ed0e120d3c5738b44a8cf19c4a3356a98ce219cc5984ee19dc20f5c76d55c5ab8a09b2791cf232d514dd69ba8ea2ad8b07240e38bb897072e0c85556c38bb2175c60e50a18c3e428479756c198162c4c1a38b96ad7f1a3433556bd89ce3032b5dc643096d3dce3148f72ad6f00bcb5b56b987a63b6282ed05d1895)) (q (ReplayFast.packedGroup 6 0x3cdc2718a6b0ab225ca029c16b12b218d432787d50e3248e431a864f0fbe1d2c3e987231e6e1f54396921b040e20dc15b82db2156516c08c82950cea318c79691610fa2153498d922b01ce12fc029429592f2205414a41198c6a193c3e98f37131625ac08c898692b305ac4ac87d52d2125664ba8a8712b225f45328b3109c64cba532cd8d206925f65bc8af315d2175c317966e92b32a1c39690ab12b225a44b08a6521aa55742eb84bd12f92a1eb4887190fbe1d2c5328a87020a3e0a543c7a705b62bcc238889113420e5ca774a658e5a1c644ba90ab12b225a41b5836921aa1fa4875902d01a20a9c0d085e1040a1c2a4bacb0115c2424c4ad416b85b64bd432787d50fa61f7c3eb872d1e6e1c8c3a58a6512ea2a1c5bc8a8b1e5a458419e9551057e3f141b5836903d60a04068870b18ba05ac9974c5d92ae17849ae4a8b8c522a044a185d729f52a1e1fb8c631516532c6af8a8692eb2a7453c91d71f6625d409d8c5c94cb4bd432787d31e6e1f5416d8a6514ee298c1a192c70fd24cbc27685dd2c2631a214acd6127b904662ac897481cf25c44d38f2d22c2554408c8e2d01ce0a52854c6d1077e023493b4fcfa6ba5b3c95d4fb3a4622a72799c25106c531a64a084e314d926e62388c691f29014e4b489b90c6a175c0294249849202fa6afc5dd2285307e2ee869c981f4bcc79992688bab0fdc0f486790c3e17525e0c559135529ae53689ab88e2268697891870bba53624bad0350faa1cb491a95790bba090c2e7497394da29cc96884712b6d0b6e2b182da92df094434e85e906c525462e18eb2929319c43398a4c85b70b6c15182032b510b6e16d8a8f14d218d44a482a30406193c3ea87a72ac6034c2b89673072e46d424f8abb038e4c9216dc2a30406176c2ad85db0546080c06984e912ae0a8c10185db206a1f543d385710736156c4a342a380760a141518ab5183e254401d82a3050a2e644d082db182a073c94b8b65058625ba4a8c03b05460a145cc89a105b6305458c8c1f039e4f24740932501fe13c424f8fcf181d0b6e142803b05462ad460f803b05460a145cc89a126962c6481a8d8d12ea2d92142c2a300760b6cb358bc100760a8c16d828509d226ac319864f0fbe1d2c548897285b700ec15185d9231e0b6c56d81051a3d0b6e8c789c4850b0a144a882db14d64bdc151803b167129ae01d82a3186d254616d803b05462b6a16dc28509d229aa142c03b05462f044a8896513560b6cb3582b7068e0a1216dc2a30076259415b89ab0bb22714313867126060d1c16d87e4978300ec15189850bb2357c5e049738fa63cdc3ea872d12a226ac4b9951b2a9a4b1c09d8c8b13650b6e79b872305b536363ea87df0e321cb43a591049a07090c6814d278ffe4d72548c2c3077d25f631387430e8a5bd43b8496f839e0cd4317903520824ce43ea833b05421b9c9578275027642a2154c1c723c50a8e15182a90bae349c55d42a9803a0a8c2eb896f231e25f481a87df0e961f5439687190552574488289fc92fb2a3c8498b4292df40d43e98f370faa1e9c317897d129200744b7881d1b1a3bb24bac2c30da2571c8c9915d1b4a4bac00c81b902ba555c28383f92c550efe8ae8fd31b490b0619d82a10d410aa653e81c7252d0a8e00e82a30bb62a442ad9589055213a427082c111e60efc4ba89b9136a4d641a182430fd2340e2ee959492eb176cac482c109d200ec9f5849f0ca61f543e987a71e6e15a4ad6881da6b20d0caf243bf89d20e5c1cd8819236a467c24f80ff103a263a160c4e912550aa62ed9589231e488c68f839701fe467c5bc8fb285472a441df85db1a0625d42749673101e255c238903506864a5c3ea87df21aa1fa4396874b09da10ec0d0905509ae0aa4151813b20ca541c8ce87010582091a4bac675231e4caa1dfca910bb6340c1df84e92ce6255c238903506861f543ed87df21aa1fa439686a30e9613b42ee905509ae17c409d941d12ea48248ce43bf8bb60efa681c9431abe2a2a548cd030bb656244a28a7909d219d481e86331521340e4fc86752de2176c911903b072e127c4e78d031a3d567e2ef8d00ab33090ca69559186762fd29eed21b056e532c8cb94b5068e4aec7c785e103564f74acc52238c4e5a3c303860524453f862a58fe0aac7175cab155658bba5bb2a06c54d2819423e2ef908ea5ef12ac1784d1f9a3e181430792f6aac7176455a52db890a55ec96d8482aa9f11c4b5b499dad2e2672927c019249d229e19c88a68c831574320499f89be267aa8fc55f2d6950be2ec942ea88719d4ae953458672510a3c3c4e30f0d493e05696529b0f19d49a24c6fa49e361a2eacc6f0ba9542605e9564a9cb175c8f550098c72402228dc4ed0a354bae06c92eaa95f54247e75481ac6a0c2a8f8c10523e136361cb8d8c9f673ecc81e4d27ab1228da00ec2512b8e5bec6938019003a467ca2286212dd6464aa22c1e92aae0ff2a09c25104ed29ae317867114d54cae995903c9c83390428953759eda450a7b9c33b0bba2fd2069c0d31ee640f295ac5df24a142ce15990b31cfd03f62a89321074a485c07e9644a4c348b423891b520ae591290bd22d08e24b0a908c2c3295e0cba8bad6f32c8d411e0649046a2a3141c1fc9170a1335a8c2a44fe1a4a25204799c5dd2ac525d64a9951b12e93a86255959e9bef) (q (ReplayFast.packedGroup 6 0x186c14081df1052524434684b50cd6122c21290c11ea611741d4920103663cbc689c30d194f188c30d8d12884b12d434684712dad0a0614095d508ea11c4212848b096a41ac33292a11aee3d9c8118bd71a851096ae395c50c4611ec212908b194e47e4ada9344884b571cae28473084a3cbc1d795e1210210546bb81d723ee1172840c28108e6188c30f91a925424202af0c1f124c94206840859b03ee173a840d0812bce0802aeac4730c46186cb118f7d089640849504425ab8e11ec1d4847308e2187ca2293448503186c7cb81df0502199c33f8d6d032a052c64a95108503186c7cb847508e211ec950906b03be4d4419c84250d02198c14055c7ab8a16dc067847b2221033e239861b0c3e16dca0c84750c46122c0679030ab8b01d4039861f0ba5570e3a587210e6a4412adbcaad205a2d7aac3cbff17260d0c5ae5581866a09448845533aa662a32aaac20f041a00caa40c30d0c8a0c5a8d0c4f51c9d447e30c8621290254c2753c977135a272472789889b5f18947b780f911f9368e50b8a070686298266bc27b047236ba5dbd1a12c7e07245db4afd9b462bf461b49cb8ce2272a144ce5f1d3e335c1448ea69a4b5aac88f8d24a93f175ca4f4fb39f664b42a8cd1930c4207a2a7dc2ab23953196309959918c953663ff8c28a9972994108540b9e6e502a91dd23b1b710996afc826529c1526e19a855329360944991951f258249dc14f8f32a3cb080c7b84ce98c5633a271ad33323ca38d2607c7d50fa61e2479b8c0ea98f16648f9437f818e1d62113d20b044e0dfaa61c203294340e401d54719a9a00ea2d7d0d70b5d4cce21484010fe1417619391d89b472bf482e4d05a542586499985ea99f733ec6824d739ae6368aa36c24b04e541f6790907ca11702f4845545b89521c22a20d0f5079a498cb265339832e4ce40ca5415992a02e47af4fe9a1ae3fa41375291a5220ff29eec9ef022e28ea6bbd2a126a13486690812b1aed4f2632296bea73341141e54c85a1be3ada37ac3eb02164a2c642428188c2142c1f48d4317ae0a0437a50b3888617aa77bc61b21651b0e22786c29c63398c21b8e6a9beb389c71885f11be9344662b96db2bae2df2601c24d0c810a0622a8c0283d707ac140870a996b09cc6538274800300046e48001196a3442777ceef1ded4e2e10783ad0b013bbe1eb83db1ddd38f62ab820d0afd128e30f93211e5d11ae3388e3d282a128c2f6846aa67306bc64a51c589424712294c6730a514cdeb258624a66b46b49318fe7083948c63229230a65f5554343532b8ce613bca1753278aa6396a992c3f72ba94c261f19402a6070e9c2c052f58aa64bc28e1c4f50a4a470c9684c4b8ce219cc62552f3ac6e3242975c1c7135131de23885532c4a553c63b928a86b70b0c1ad832ea4ff0e8c1d5928a9c6f540c71b4c5d8c8e3172491c629124549a6128915d06da0cec3ff86889cef4cdc73b525394a6139c49e52318d1a494a146cfbd105a0e5c146911b25b130663388c18a4574e2c23052098bba4f3a8f1c6452c620c028ebc671273141161f59044a1a73cec8695199827a557289bc3eb240544c67488fbaa25f0424a3884888a0f141c1f79136a167187c31194eaa1570fd4aa550938c52175c738503fa97e4a941d4810909153f263388fc8a02f0b0c8ae4fdd8ce23f72738c63d0bbe39c27e2cf6d207e108a7d9d017277d39c627a94669aaf0cd4b6f4d27a30e4bc40a08f691b8e06ec8e04c69aa3231624ced6971339318e238946c933b26744cf96bc98bb4edc075912e96634a8c2e7409d9c56174c224809c95e7093c4b44aeb849a008a570c08915d52b3e115912e951756542e985e707212a1e0588f7c94ef5104ae680be94d70e841fa841c930f1c6439684be9283014c2b18973130e127c19c808f244225d45358f592392064cb2480ed1d964c244a04a6b92ea0ce491094d714ca0fdc7ec82111d96093c9329503216529960459326930f192c4c3831514c9261e029833912e644c40478339021e261a532c64b0ac6531a4d0c24f1f79262e0948da0930f1094240819692fb5b4c2e6497987ea00ca4bac08f067259dc7de882d2392064c125824f223603b41598421251a10924b9c64b0ac6170cb52496b829e38aa409c33702af204c30f815692d35344637495b887a4d424acc10929412506932882d03e2451a409c3f72985055e1fb92f124fe055c8cc47c380624cd225fcf831aae5572004d0db235e002216dc3f72c590a563e196cf0fe505ce76d85871ce1046663192f10e6a177469340e7a40611c48cf85e5033d014e16d805301ce046416d921b040605ae19a82511b4a1b44a8f806f011a49dc960937725d5046631a864f0fa63cdc3eb8629023205ac2eb85d5159e5a54ac0416b8c6a193c3ef874b0fa63cdc12885d7231e138c0b594b5068e0a8463295871b4905ae54983f708e245c44d084ed0ab24b4454c4119928a255c9ae8d610bba1a744a940e780a60b6c073811902d6175c2ea96a91662138cb36416b85b6014c073811902d618a433890350faa1f7c3eb87190e960a542eb874f0ab605cc101955906e10a5616882d5056a080c1df416b96021754338862f0bae59bc57c411985b6256c4b488130bae094481a855b2a3e1f7c101874b2151039e16d862925ea29dc4a0864f0ce2175c3e987d70e9e) (ReplayFast.packedGroup 6 0x313262acc8d189b3cec6964c39890234b208fcded191a04cc08f8d2c98435804a314bfb8c5246f25e1c5dd08b90eae2db83aa8f9b023c93889c707ee4bc46b485d10c3e188430c824b1ed21f348ea827497030654121936496770d0c64b4af3867240d494b83430faa1f7c0e1872d0e963fbc1b482a102764ca493243239f061c5c80e82b906723ef4416824305420c8c99d813b03863fba56ec33d1f7129763fb81c3130d271e0a884791ed10a362b5856904060a324d0c33904ea09b40448af28757191416c8551075649fc312931d2c0241fa490c6430ccd1f36a6b90b909a90e8e3a281070746154c99195c92aaa268401943a3874642aa3a2d5c92d1907c60128bde80431d143e68b81066a1a043478a5d12425704251953d074e1f345c083350d0207c44e38bc3021e14fc5fd9399038e00823a2ca5d03e2271c3e68b810baa3134271874494bb07c4b6e87cd17020cd41288745251a154c05487ebaa0658e23a2cc590ce231548d18adc8a23176492341f183e20d12197cdcb0a2217420f8cadd0f9a2e0419b8bc312421d1419d87eb189a31641a38b3b05860cbc196814f14ba138461081f104ae40fc61c84fb0f9a2e0494c8337021e14c45fd93350b72539a0f8c7cd17020cdc490929925e60e9c81c8c3903e213ec81f810f0a622fec99a8eee94bb1f345c092c10f9a2e043a2833b066e2f0c62c834716760b0c197813b0fd63134339862b0fca3eb49fe92bf098d1fae19d87cd17022f0c4638b3b068e31623a2cbc30c561f345c083370e8a29746268153243a472c61085d9201e070c96487eb01fe36647da860b0c5613b43548c5894bb19cc5e18745239630849658c550bb61b1c1558a5ca5971f340128b80a3971d143e68b811786472c960c5d7004a31528e5c62b201e1b1c33e81c305421c848e4931910591d168e58c21011e19ec5e187cd170231640128c552a221b44150861104064f441b48b3b0e8a15bc18b8ef6a3971f345c084e1189a44c60a98c7b22dd1f363e68c58a1f30ce404195a11a1d3ee67dc80ff1f061c5c38c901d0e8643e48754fb9811e0ce48e4819503864e42645cf832cf640b23e6cadd17860d0c64582a1239640b47dc87cd0e2e3e8c121813b1e6e44c461092652581472e5e18343239643ac396874329f21cbc7d181331f05472e101824325823ef48e54c8b97860d0c1b4874b1915472e5e1834325820ce496591cb0e961cd4a7c931f838612fa8e5d2c106724e9c645c7ff0c562f0c1a1867506d2472c3a182030e5a43acaae82430276322c33e931f1842176c62a826725814c7e7de92c09917090c1018bc306864b047de8c2109c2322a965cc2117860d0c56e87171f463cdc80e955d027644c656e862b0bb22164645cc4d191644c2960cbc306862b7440389c6a21b0d0c047910d0e861c643968f8326b65572886d4f920aa070c1508fef105a04ec88652bf89f630e2946c251264d0c7631d834f063948763388c58a347481c52e51159e52502473d50838c564872114c4151ea208a423090db235e4a348d95081a09e25045a44defa2024a8a6dad65913cd147628e85ef29691d3627a937d219513462688dee880b0ddc20287ed0e9a01ea6d8cdb50cca36c281ec63128ca4ec27e5c1c909ce14b27dbc01b22293d9e25c850a9ea704247974d438c4e350a79ec64328513a1e86b88729a8719f49e5903c97c33edc7c14bdf8aa64c8c19a85d504a245940f496b3258249dcadc91932bf625bc79a938697bb13ec1694bdb864a403a459c117245e22cc39384ed0e8a468a5c4c4f505a52c162a9802504a2085c12d81412df50b7e31d82df257e1ee2550c2b7068e522a50ecfc725961a224c7c5510b6e190ca0c9083017a0a747be93489017202c61442f38bbe2fea169caa117122f841798bdd0bbe0bcc5ee82d306763f6c50e42d3931e0b4c5ed8b0496a70b0ca379210931f263c5a982f328d6080c5ef955928452f7e1a38b0506762f6e4c7901716a5263e179946b05720d0c5ed93530d0e080c3fb87ff0e5a1d2cae194d320aa263c12182a111152f6e17985df17b92f2619d901686a71f0ca2242f397120bcc5f08bdb06a62d4c5508a1d1183081ca7d435391822c145f083530bba2a849ae87ff0e961fe439387f70e320d1c15b91971f960daa460d017067628741798bdb0bae0d4c2ee8e86843717dc10d87c685e7350c323855106a623045508f530b3616dca638bdf1ece17645e4932317c240d479e87d506761c6480b8b53205a080c2bf927f07460c2c181934305e600ca7b3cf530b6e2f7c84087bf0fae3d9a840c3530bba28742fb82ab17113d9e81a8be09ea71544a93857b1a862304b224d43960a350c2db8bdf1aa21f5438c8f5304064ebc5504f539a8616dca388bde9a872c142a883530afa15eca9382031542486c5ef864328c64af21a9cd4317be565434e824316a60d4c5828d510faa2f84396957886a7350c5ef83530d3a2d4c6b48aa11ea6080c2fc8be09ea72304b22821686a70d4c6a1caa108ba2f845ed8a1d040e1a745a994fb171122feaca90d72dd91b1615593d088bb58149a4435397c22f7c50e8bdb001e170c16b90350fb61a8c1a985dd0bbe2f742ac864726ea16aa1a9c5d7117e1fa498f85f50bee06b421680d504fa0aac362873d28d20d4a212c6290c562a9a140d5c508e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf52008c1c3026e39a40088e6b026634b464680eb0196398c0518dcd018200a4240916d1cc2497401e837502160fac0238cc502d210141ce840b1cca0ffc3f78e66805306f4075848124ba048c16b8b4b29e6373473581c300520ce40c9402982ca06f472f81a101960b4c014807e8183070c62640a383864ab46464063838604dc73480111cd604cc6968c8d0196028c662803701820b5c17b84811cc2031406b8e631c62472c01b8e6b0342032c0b484051cca397c01b8e6b00c601e603c807f9caa0a0c03f407980ce1724737807905161a7a06bd2ad1b9a05a420290aa818b1204730803724ba0f6c7b68e671e9e4ab473283eb1b9a059420240c1838604cc69690371919018e031803721fe35543ab40a3838604dc7348011026634b464680cb01b240dc0db8dcd00d206f472f804700de39ac0d080eb05ae0b0c162928b02160dcc0b2969d090200a472a8283063601fc5b684c31cca0e2c7318e3124ba483203fc31b00d241dc18d8069028a45248008d9e8053397c12e82611cae38ec1b386f3142213bc507400b8146029c005861d01ae37b403f8cc500520594099811f1a5a011c37a402980fe00a4662407f854a39ac06b8ded1b32399c28f842d20fe03040b8845b0ef21acc03f81271a5a035c6f680c5014e05940b481e482e33664733840b03563982093cd991cce0a9473580d71bda147c216907f018200fc0b881271cc206aca55807a835703146cc8e6701560ffc201929b1cc9035e06b8d2d001604ac1e18d8a81af029c05480ab229a331401b80dd018a0a94735800b0c3a188c83f8d991cce028c077876b1b9a069c06b832b03e63f341b981ab29c208442b185791cc2102c89c8753073d06ae05380a9015645346628067006e037472b8d991cce0a94735842d20fe06aa195c0a7015202ac8a68cc500ce00dc06e8e571b32399c1528e6b085a41fc71d81aba13a1b04356827f04f21acc7378e5519821aaa06bc0dd014e02a4055914d198a41fc6cc8e67009a013c71d8e61213a418489c40c5854a12e48b680c502ca002c05380f902b60b0c0d58cc501ae047a0d5c401001603140b280f9014e056c1958e5500d6541472f8283054a39ac0d682a11b32399c1528e6b085a002c310861d0c4641fc06080372c82479c7928e3b1cca102c6d78e60818b366473382a51cd6002c0608029198a019c0628ded01ba395c01b81ab0786362c286955f1b9a0f1403c8e5f23021ac2286c03720021adc03c43c5801654140bf812b1a590f0e07a906a83570a94735800b034e06ac0d68dcd1b16397c17b91cc824f102ca5590e881b3323407a81208053366473382a51cd610b400580c101b2035c72b8ded0786049c72f836704fa00a48ea86f08787035c64642a5854a31621bfc24719b10a9605380a90156366473380a323ea395c00586210c3a087c66c85f1078a39ba123c12b1871002e0058e6919b204d469680a71e7507963b68dcc8017002c05581e5218a37b20f2c1c30023372c6f6400b8156002c0088e631cda531c1e693ad1eed00466cc8e671cd6115c05380a901563664733851f1bda4534662803701ba395c216907f01821f6435a90150d5e401c84e850d054a3c9427b909f078639842c185790b79002e735800b198a03146f6801123463992008c0111b32399c216907f0182079422d87790d661f620f2c0dd1cae019c6cc8e67085a41fc06080a707fe102c2e48e611caa09e40f287010e22419494981a71b16587c6e641e584f20e1412391cf03ca38cc47e86bd06fe069c0d58dcd01e6362a35ec6af219a401a355c5c91cc903160e18eee80c7120473040119cde10046cc85f11ccd002e0088e631cd6366473380d91cae002c03185f11cdd018e7358e6501ae37b40d080d91cae366473380631caa09e406287f480c7399406c8d991cce018c130850d9c76143471940639b32399c3558755018a4222005c0d71bda068406c8e571b32399c216907f0182018c22d85f107fe39b473785c91caa09e43ac800b202a1af2005c0d91cae0304005837520ca3984380804b1fdd1af66cc8e6701b2395c2f88e6f0fc203162c1961880c7035c6cc8e67085a03043bb86bd01b20312008ce6b00c60042062ce5704fe09e47da8e6e80c7031473280630803395c06e8c58818b3664733842d014e10043bc87690d661c4c72b80d901ba33146f68403018a3152389c27f0e25401ea6f909c8e2739b47378d991cce025c8538e60880341fc6cc8e670182116c2018401198a398406c8e5704fe46f2008cd991cce39ac0088cc501b2035c72b87130be2018c7378e6d1cca025c9998e608e273664733842d01821ddc35ed00723963232031cd991cce17c473787131cd900466cc8e671cd610b483f80c10156019c0088d8b03561af43bb845b081642e2008cd991cce39ac21680c1015602a405180111bda42d472b806323ab401c8e5d2ad1b9946f673780971cd9018e01b907f1b32399c06086ab0eee018c22d85f129be102c73780971cc1468e01b8d991cce41fc823401180ce36647338e6b085a004483f8d991cce03043bb845b080642ae7b68e64a0ff41fc05590ab2173437c73050ab9b320f6c733507f9b323ce27f7c3850b920ebc72a8579239e38ca7dac5c91ca93bbe0538c4c9b97323409990751a59366606f8c59814e37b4626cc8d0266) (ReplayFast.packedGroup 6 0x177439681f10b9e5a04219421b8bae18a454a8ad7012e29bc1a3863b0ce2163c569821b129e0b84219869d0baa17749fa8fe485c3163c56985590bae18a43388a952ba60464563421b8b1e2b4c2ac85d7012e29bc56b8a950436090c12884332af2046439a87ff29d243da10dd59524ca17741508fed26b9069ea678a94812f2b5c2c78ad3152a21ac34f809715aa069c2ee821b158e0eac56885d7299e10d210dcad70d3e025c56a81a70bba163c5698559152a21ac170843304a20b0c9e981f1232607a4afd8ad102e2175c93289d90542086a170c1a70bba07ac54a89d9055640bca1187470c161a8ca8385f7027a175c4a783a315a107ae0f58a94834f163c5698559152a1a746b485cf25e210cc1218ac7034e07ae3968743205e27620d3c58f15a6191c54a886b0642534c09d813d056a253c3128339011e050e7a98194812f163c5698559152a025c86a87e9206a13b42ee87d52c261a742e7872d158e10cc1218321097a463a074d35d0fee1cb48b081a71e5a1fe4393834700fe554496e82e101a238b407481eb0e1e13f480081c70285163e56b8a950d5629bc6b08aa50ff21ea42ef8abf0b1e2762355cad7152a276434f8fda87a315342eb85df0fee1fe43fd87a70f521a8c9df8d7507a217d234fc33b202e2a0a2bfc3351e6515f610995648aef11c48cf9271112206147b4455598424af229bc5d72dc907b6339867d0e6a466ca83919d09fa07b4385453584062c12291c16916090bae68682eb1a8d146e29e8d768a1b34940ef94910a7a5aba26ed08b2096038488d86cd27c11346845910a890f323c306920688c734fc3328d58887b00ec25b93bc88672d5c0308a02885f0e6c2ed82070a6a59fa214d2fd2941109e2ef941e882f3c5c67b90471e39102e5b8811715e1101670f83d31c2d100ea3c8f9e850b0ffc14244018aa60f5634091132d190f1623884d7233e4f5c9b843c3a38619eca13439f8bae177ca06877d0be90e76155958e86ff128ca9e437b97861d321bbc5b712410dd633e91a50e9611441b881c322690cae2eb86290e9d0c6e9388471233e049c7b442f7830e3da2152d50321750a2e68087a5260d0a0e5f48bdd17fd09a6a80857c848f3a8c1ec8e9e83e718dc31e8c3c83cb15542bf41ddabde3a9a0d5cbc718a6073c4e44199a06e51eca56418da5461a720c4d583074e578c648417189a63cd20b6cd1d09a105a62a981e9041a083cae583fb006505162768968825711c44e389ab22ee3b2a093c04701da0614085411f80a20eba07bc61f0aee1222072c339011e2e047de40d98c624f142c640d7811209c2065ced11df60f4c78586831e1d032611e8e8e818b1f0484240c38ce2481a060c5dd2845028e1019030812f1fa481a87df0e96045203fc347284501ee79d812101ee121a03ccd83025a379a031c51b0a465162021c53708c500feb08850a807b14c434040278596464a008c4b91ea1002e3118832800b00446f68063002237b400580051cce14f4013915703b9009e0088ded000a399c29e8027198a00dc061800b02ca11a42308427087e10f41ff8e631cca01ec1bd8d848053042c0788482804f001473380111bda009c0c48d2d025604d46c5901b1cd1009e0028e67002237b4005802703ba14f47348cd9026a00fc6964027800a399c84d8e61002237b40cc81af036a06cc0d88dcd1cd6397c6c58069025634b4134875f1cae0ffc20b80cd04fa39941bb84330d7e1fb2002c00b000a00446f681db004e398c0088ded0362362c0da8e6b0932114479c82d2800b00140088ded00160624696812b1b1606c40f08005002237b40c48d2d026a06347344027800a11440088ded004e00a46968f6d007900fe0239066807b10743af4029804e39840088ded0256362c0d892ad1b9a049477b83db1eda43f41698e65089639ac26e84c317d613d471a4027800a00446f6800b004e34b40958d8b036201fa013c18903b606c42408cd8800b00146c5803d06fe3982002c043198a032422880111bda002c0d89069024a04849568d2d05ae009c0728dcd007e00a40b680971e7204d41698e69014612dc2998e6b000a069c73280c105fe01e472f40c1a3fe23e40ed83370329028e0d88d912265025e0088ded20d234b466292ad1b9a05b40d8812101ca00f473090ef1eda39ac0028e64808700446f68063007a398422880111bda028c6c581b100863ce403fce6d07060f0c1e581251dee3dda021c07f02ca331401b8e57008638cc71d90bf20c25832021c07f02ca331401e8e61006e395c06480431cca0e1404b90071aaa1ab204bc0510af20ebc9879264808700446f680a31b1606c403f8165198a002c01e8e611cae0324201842923c2010c35a85f129c240547378579012e16f473185832111028e01e82471cc101fe01e8e611cda01fc05182471b15028e0088ded001606c40ee8d91024a41ac2e185c1005a009cb22407f9cd2336409a8d2d01d650b2031ce6919b204d48348d2c808700dcb0686ad0d66032403d877b02ca145c0ee403d87b633140088ded007a010c0578f5e808700446f68029081644e435d873f0fe2145ca0a403d998a010c3a88cc5007a010e20586b50fb100f672b840b00861abc80392df1cc617c4a638e6e805310bc2168e6f257239aa008c1c30266323469680eb00c60044091812118ba)) (q (ReplayFast.packedGroup 6 0x1bce65a950a8de3074c4054523ab92148a06bc33901ad1b3e4248c208d9b3c347f446c186722b8235fc6191665010e06f80428abb1574a5441f38c6207ca35ec02d249d06e60dc905c8007179c00145578aae4ffa07ec3a701f91aeeb7385c08d6f19ccb3146af8ab22b9a356ce3d2d151aae08284e728091a7ea7c8fc3200508ae50585fd144208ac4fd82d303a6202c51445fd8bfa46a40d3422b9452069c34f868d13a208ac4f382b705a612d45058db511651a7e4e8822b13ce0adc1698a21145220046da8a0a84570b4c505822b067628a434f8a1d14411a7e0d3815f0bf908ae0d38a0b058619142fe833706b62d4c46392112ace287c115813b14520b4c34f949714411a7e16984fb08de27442fe862b034e20e419284b5207e286c270947728fd19460cc8d948bfb19444f385fd1442282c49781cf14520b4c40589fb058649a2328c2d3125e17f45108a2914165a8474045fd9452282c49781a70d1a274408281c72912459c4fd452f8bae02da0d3c1a71436289c2978203007602dc2ed8a290546282c31390350fa61f7c3eb8f370e9617f44fd92c720aa216427682a11342287a2feca270a5e080c51485fd206a1f7c3a58a91141517f651381a70a5e080c01d800e8b1f0d0c632452f93a2289c0d38a1b064a14bc2ec8d4282d30b0c0b487948a5f069c5138a1b2b5e02dc01d883909c2287c51485f902d227ea0d3c52f0b1e069a297c52f0b1f289c4e8883907465a3407f8a2917be4d5c4fd41a7834e02da297c52f016d069e5058563144e28a42eb918f0b865ab42c7892f09c6287c16981a70ca227ea0d3c5631072069a2c7ca29206a1f4c79b883905a604ac50f94210bba177c6d48a250c8e156494f930c8a5f175c5108a29144e18bc192868f1e9655d449744fd8b6e54d44c744bd8e5a56621c9c5d907462f4a170cbf117fe2d744cc8b93057f073c4054225962202dc11282bf16060e4c4ae84bd161e00ec81a87d50fae1c6417044bd8bb218ac2db8b0d097a2c2422b84e51fb912f61c991a912b90e4e2ec862b064a13a48c78771161e1ef43fb85b7161a177c7ee92d10d9e1144276902116110afe4f3887d016e0afc2db8b0d15ea3f6ca4d94ec857f2c3c2e090350aa21f5438c94c310fa0b5407f968c844b2c441128b0f0c5e193c3ea87d70e320afc01d8b0304060b84a07895c85c3080c8168ae30c560cdca7882d5059e2c1c07f82b502a640441308332857f06244ae810505aa080cac29684844b279c1128af5162221f474c81f1040653ec571422593ce18ac1928b030bb208943468af51612074c2728ff4844b2c0c2ec862b064a3d2c4ae810509d21d3c7d1822505a905767ec815c83d71f2416940b7971e288c0f58bed016e2c2c5fc8b89231107ae05b800f03d62fda0afc33726c102de05b815f03d71a348b381ea816f07ac05b8bf683d70afc5ac82e103d62652170cbf916b20d0c4038aa6857f2d6415f8bed05a62fe477991a0857f2d640b78b0b057e2fe41a1868d05a612d445941eb97f20d0c0f58bf70c5e193c3ef874b270507ae8d4815f954e2fe40af867b1bd207ac1708b5883d72fe416185d5202e464c5f2833b02765294169415f97da1094192815f05860e4c3e781eb0f1e12f40e78995118e559c5f2813b20be0b4a25ec425064a1dc43a18e5914450e4e1618bed1192137c27384e517ca26545e788c702a645bc2389485066e4a649cb917707e60ccc0fe92b682bf2fb4553842517f20c945ac8343275226540af84e51f722f3a190d1a105a5057e5fc842502bd0b861a18fb9100e26520f5c33b064a2a9c77986c6816f0b0c8ae8bf90c5e193c3e98f3706761fa498d85dd016d069e23880e713723da48c380ed0a5e409a0afc39d144503a62a995c903d223f4a4d95ca812f176435187730f5649ec1cd8fe080132b5c0048a6f0c76069c219960715062a542c78ad303d63cb412195950bba03a48c487d105bd00260d38a8303d62b5c2198675012e00249ec8a95156617642c78ad305c2534c30182b50c16057c6af8fe485c3069c5418ad70866025c00493d9152a2acc2ec858f15a6090c4ec959505560e742ee85fd2845057e1f1858f15a6191c0d38ad70866025c00493d9129e156454a862508da057c2ee85cf0486086c2388ac6843704f4aee919c82bf069c54184330012253c2c78ad3043602f405d83f90bce0d840af8ac7027a377210dc09708e20e420d3c09700124f642c78ad30ab22acc2ec833522ca07a4128955715ae17740d389cb15aa190c10d82c327a64ed41c8421b8b1e2b4c2ac91650bba2a5404b8ab30bb200249ec8ad7034e272c56a867103d20cd44358a6f12de086c1658f3717f62b4400e85b7072655520d3cad7152a0d1c34f8a6e8013025c55985d9152a00245688025154a2764155957f0f8e1d2c541902e8013025c55985d9152a2a946ec839b00122b5c0d385fb24b61ef43dd82030f4e1cb479b86d11a2e10cc5418c6480133d2c3478077012e2acc552839b1bb218a42b1858f15a61764435864315ae19c400482e127ee104a170c0890ab211c4b12921720ae0b1c1fd94531b81002656b809708c22acc6ec85d90b1e2b4c54a8a6f0c760d1c64b85dd0d3a450c1ae80091da5086e60f935c812f163c5698a9510d62b5c04b8a6f0c76086c568855113b20aacaf4807f0e86) (q (ReplayFast.packedGroup 6 0x9968228f7c82df30d46888c4882c3099433f8f4b105252440ef833503860a2418284170a6645c45bc923304be098c21082a3278600844db8559228617740b0932126de5b0c3c986a302de0e549289586872b2ae46048e0b182647c45b4416fa01e2f1cad89393174d0586144867f1e96524441482652466097c182826308420a8c0108559049e01cc19a8f2f02de0e5410b962102c105be33f8f4b292220a41329233049e01cc797833503be0c1420b828904be098c21082a30042450c2ee853322e226dc9e18b7921ce12040b780fd062e413c8678d3a82df108415181c326de5b0c1d7816123a60ad4913816f08aa561c5ed8b9282df0fb455c41619052439ca48831502c205ba20bd62d2dad0c1633f8f4b10520cd487382652922077c29e92792182145489b80ad03620c141e083a90b86105c18a8800882f105c88e8c98882f1564b1343c18f4a02342114305a4e64ef2144c2650cfe3d2c41494910b0617ac2e8826304be01cc64c855306ca152c0f9833521ce077c14493c30c9e0a8c3db87d508465b8421087a7072e06d429e8eed1dca2712144c2650cfe3d2c41494910b0617ac2e8826300e632642a9855f0c320cd487381df0512108cb708421075206c429e831706090a26132867f1e9620a4a4885830bd61744131825f1932154c9b7855f06ca187c0ef8517066a070c86092db054614ccb618f5522e226dc3c987cf0f561bb4144848901fe05f428680370506105a144c82921ce0e5c983846b016d099633f8f4b078201d44149491066a0c5c7af82650b82125c10b8d4d007640ac94d80fd2d3609bc23896d9209e058471d85c90511125e33f8f4b04be08342bc887309461ab47c58ef484cb19fc7a5949103be20a42a980751d324444ac1825f218221ccb4f80070bfa03f43678264878319fc7a5882903be0cd42e183c1062e125c05b85fd04ca084c90282311c8e35a410385dd155640f455444979d765a7c1e983d90a7a49e47a88efc8783170c41c85c90cfe3d2c414833521ce52440ef81c3062e3aec75283c10b62430496d969f093e14cc16980b72b0e17f476684972dc65ba4ac48a8c8b6319fc7a58829066a439c752855900ea52440ef83f7226e4204864855d0c8e58842d886252af60ea404682f90a7a33721e0c67f1e9620a419a90e70ab211c423a8a8b210241ac1e048398ab2173c9f285ab0c8e435a0b0c2a321820582123c24710061c2457788392a89091e12382889073516c401430590024a2c182480182de420412347f5a9023e5a3abc4b52dad058682781608e2311d423995550ed11b4e25582d28d1312cc05b44a19f0610ca235d6db1dc10b86155898485bf35946bf4239856e52541a392cf04720b7a15fd02d086506ee27a867103760afc252942e857f072428b82bf03760ffc233845702ca3c9c63642bf83760ffc22b851709ea118463c41bb89ce13d431c867103760afc31485d70fde1adc354879b06860b84292845915460dee903822a85c312845c542bf83760b8427384f5016e116425090090a4a0d0c3cd8789100a2eb20ddc46b057e0dec17084e702ca0c6427a86390ce2145c1fb86890d26187c8c38f690eae371c7b0813b227e06ec22784210ba2098c16d824322f61a043318917153254c4369920717791a262ac871088d70afc1bd82e108d6145c01085590e22200423584e70ce21e243f7880518910dee17084e721260f0c05b42e1857e0dec1a1846b09ce13d41708459078612843a685250f361e2440285dd0d124bd45d846898bba4bd422e8bae85c30dec1a1846b02ca0c6427a86390a2e1a243fb94730d0a1774170845d17211a2615f871919161e2440282bf09ea18e47ef87991e6e1a142ee92f515450dee3fa868882cf55740b38f82857f20e415f837a9073139c15f8b99170e5ba431484590e5312847e4437b9072139c0b28729170e1164250837a907320e423588eb09ce059418c84f50a2e1ca45e98f2309424024292834f0f362c743c48647100a31dc609483988d6139c3388c1d0fde20063cd8fde88d7139c27a846a8e5320e43948bd128e61fd63fe87a11fbd1ca641c84e70fea0c6427a86390ce21ca422c83c30942402447380210a4a0d3c3cd8b1b0fde191463b8c1a8feb20e428b899d10021fd241cc9a307862632400c4f5027a201422f87890bbe1e6c5e88459094214923facc1117960f0e25083c28fd7154c2e793272c321faa3f8c4e528fd1fbe314908c85ef12d43468681236611c417b82da8fdb18d48c647e1855639123e0c62707fe53c401d8fa327411eee2a6967f040e48f23d2c02909151df634684b527d6348a3bdc3d126351de62a994a08edb54d4952476b8c561b1c7b8867d0542080c39a950f04d913f627e90308ed34ef401d475f872e3e8c9b147598bb61394640475787ee00fc8c34755869e51723a9c7a7040e38123a8c04f07d6042c9cd857325091c9e22884ed20411c560448f2e8e271c4c8d496608e2712d423887130ac646a496d47138e2646cc238867b096a46a4a579027279a13b407785530c4a08ac31686430c8a28cca1392d108aa1fdc4f489d30e2a24c2389c68d146e13a47a5893e8e2311c4693470f8c8a3e5a380c5b71f2d0f0e22c863909ea0f0a37ac5532b050296270846f09f642bc96887f70f4e1e2405293be8da724ec4f986d313b9) (ReplayFast.packedGroup 6 0x54404c802b03c201741288cad0372061494895110c8a52e20c2c02b067206120f0c02b01320604368802517ea17141a94185a542065a0c0c02b00ce01b40358251199d054604c802b0da21d5c01291468253227c05fc97910e9029648c83430865026e45488ff0686224a04cc02b067201942388093029a054404c84d507f60fe404d84710132135419c809302a202a40528489267243e43be88fc814b11c426a83fb0672042463786af049e09cc72d86431f99026e19c81e1017e065c084850d0d5e540a04cc339012605440a684711b8e36dc01f844f03c235a40cb810925d1024e0c9916d036a318a031c88923ba215a015c08f0126026404d806900da01ac0c080630056027445788e1120610cc2ec84e1233a07b4399860122c50276034806d00ce01ac95486cf0ede41ec48788a480c7246405288ec80570ce40318181214a020c044808f005623842ec808f11c2240c270808301120ce4032806900d6464c128862105860b2c71583312aae220c04e8009053e445c6e194610252359a015c06500d201ac8c9951904a21884165802b1c563744198809d1ed6370c28f8dd28303018c047818104a6023c034806b226206141c586991ba2376c130825d052e54bc4d0469980d201ac22b88ed111e467439a87ff185223721c5c08f0716115c4768343111d0e2e19c80690d02375c3308de284a700aca3e8efe830b01a403588a5111213942ec915f10ad060603180892262246489288af00ca01a40358433233a0d0c39a87ff164a21141fd855903025a7498884ed258643dc441418180d201ac12782531b9e54bc8b6406380c606040a681510106022435785cd0ba6093c8e089688303018c0c08185011e01a4036806700d60e2c0b1869925521b3c3b7907b114a23b4487c88f11be3ebc8ce46cf80d201ac80e86cf115624448ce88948d9f40747d6806900da01ac26484cb22fe227a34cc0930132026c034806d115e238448c89030866176427081ed18d6319c0948c608717018c044814f023f1abc0f440a580d201b4033891111fe41ec8ad905e80c70e2c7a58db70056060404480a5023e134c4b48f6f0caa195c031411f8716098413381850112023c3ab826100ca047c42286430ab22a2c6d7936a823f160c8508385023d02961c5826104ce36dc0418089011e024c04c809b00ca01a445788e1123214dc48986290d32240c27081ed0866052c0c68845014a23d234cc8af00d201aca68815309a625a471584331ede1774316930a87173d2c6db81850112023c032806900d626ac2af838b115e238448c8537122610cc3388629233a1cd433e84e11242240c24490db12d1157e0418089011e44c40a5814f04a236940c687570d5e38da1c5c0651e9626ac6db802b03020ce481286cf006200bc2af83fb07163f8c0b189b90b92272cb2385bd121e1a624e5d33f0cc2197c17d49b9a09659a2367c0651e9636dc0158089011e26e4b3486cf12d2422c1fe46cf8106023c3678d69029a0fe46f78f5c937306040448339049e097412585cb00664d9c79f80f90c4a195432286430cb2195c7958dc520fa381a4d5c08904ce085c74c824f070a197c95246998d3208aa4d1ccc719f2161c675499da33a21d24cac1c3296215224c6c98d0995263e8ee886e931b11bc47d4979a32a47724b7c4e709ca206a4a7c5d511d2176c291891a9263166c96b492f8cf2409447e86d08cf3094433c9519262e1742490c61f08ea11c42398757288a1b0401948f994fa44c455848e7a29e239c79448eb8956045c90c47d19e5a5544b4387d091cf04ec1f19518919335a4448c339134259244b4487f89ea18bc872487d872e15da435c33708e257b40a98223225e49da00bc0172489016602d8059045512862508008833f013c9cd819f07ee5632057c07300ea02bc058923290931d5c108483987064e6a414c08f24564b62400c0e124550bce1798bfe8f6f4b14690450d8212041c093850d0efb41b413a475780621b3e2b086ce8b6301cc2d846cf849e16c22fed3d50421171e03a89788b63173c92f85d28a2b538497d822a8a1b00cc76f810a83930024a7e81c912890c166de81310609125e0f79520892332a42488cea88d74a1483c4425a27a2c5a20bcf6d1e9e107a1e0c0a920e50e5625484a516110c1609b8d7c85130d3c02a42478ab216647ad85cc83670df47f396aa82c3129480440cb8cfe3d2c0ef949104ca058425a8335019658b41448829219206cc12383a719fd091e33f8f4b0366013c08584b5066a58b4b6b9233048e17348a185bd1f31091e85985c70c864a120d9c4b50cfe3d2c19a84830f4a0f0430f93210ef9032e144867f1e960fac07f81df292209940b084b510520cd40e18247036606d4ab594af08a221fc1fe8f5109061e9430f9323009a446c13785c9019601841698425016e175c69480b70bae2e544bd8b410d6e2e2a065c22b060a12a4065893f13c22824aa18a4c860b290c4ea8a0f291227fa123c2890cfe3d2c0ef949104ca058425a8829066a076c8a680df01ba0c143ab92310cd619bc17b84712db246d49f590270c8615e401696192c8638ec123430580ea12d419a867f1e965b5c17b847127d6409cabd8553005a03bca40931c851319fc7a5949104ca058433f8f4b03be37c430f84b5091646cc41496d71ea2426c2e682812165)))) (q (q (ReplayFast.packedGroup 6 0x71c3c34149813601a4036814926c20cd403188a90e661e3c266414989c601a403381490f221bbc04e414980d201b403584cd02a204a44328ddf11ed04a619a8892817f00ac02e8825014a00ac41081290f1e02fa094c06900da133440f40bf81361a34399916702910176052802b00d201b405f8817105e2084264805d0f2220443a5873502920b0c8ae833b1f8d02fe052806900da019c05f89111176073c3c3846f11fd02fe052806900da02fc8a986e51f5a132443384e70d9e1ba47d186ef014a4294315867d005601940948bdf02c6241a094c06511be00742ed8203120e4ebc0b48880817f0294034806d10ae22ac26487910dde1aaa052c129014a026c45d80bf0d1a24648a981cf0dda1d2472c884e817f029405f9167113d05469b0809a82530294015882e817f00ac052882f014a026c0948919236603fc05f4129814a22ec8a986e5203a477443a80a5805604a40a88817014a175444481bb115102960a881290056205c2738671114a45542ec877301490546034806b025205448a986e5203a467479b86eb0ee61bbc2738671013600ac032806d00ce41ec0b181790baa3f3c44b88770aa60eac3494179911e148c47141638c524c4a0a8c1290ce200ac036806702a21754291896f1036209c31485db1e8241ea0a8c02b025220540a4881f0e6a5362094c09b005601a40338129102e22bc34691671112215c8ee87330dda46cc17b80ff114a13a40bd41298ce2026c0158129066a1754291936111c2244c2ed882509d218a4034806d00ce1e4c33e87730dde1044404817a8253026c0158129102a10cc42a862b0ce201a403382f7111e176427487cf0dda05ec07f91b2825304a4034806b233a1cd43ff8b25108a026c0159141103e18e498585dd08ba209c460880c825301a4035919d0e6a1ffc59288450e621dcc015886510b6203c31c81292616482442f4149805601a40358815233a205a094c06d00ce13a420740a5a34e215a04dc09b005620ac052892509d223a447d863908e222d4034806b0baa461c44c84ed122d029604d88b5014a04a44a78899131e1cb44928c93109504a609486ef0cfa19c44924129916a00ac415806900ce0272052c62b10dd026e015882b116a01a4033890b09c6026c04ec1c702f1026e015882b09c601a403686e51f5a2632015c0a5226200ac04d88e9014a01b4033890b013a13843c68773004a246c2ed84110736234a04dc0a5005605949e1809b116a023c1d1891b0252242c04e878b0f1a1e8c35186d10406212c2eb91ef293204be60f88448253023c03281531f4242546598cad03ae0fbc12440a58056226401588fb0056263c399878f013a242c492806900d622d431c891709da1cb43a187350ffe11c4a7c90550f922c940e182a1110a211482b8890813b00ac034806d11f61334492409b80562454437809d121602943c887350136477444c409b805621bc48a809d1216137c339862b014a1e3c3e781652786026c442806700d60b0c49284f1004a094480b891b065e176c669808f11d10296034905f11f50276015809d2262226204ec02b116a21bc315891500d201ac33a91dd12f24cc4396901d01fe080c3a193b30fe223a204dc02b10de00ac48a802b0136226445a913112160174492409b805622d431580690cea2b7419e926711d240743f8402ba35200aa02ec34700b9026615b82b080bb01a403684c9206654e2015c0a500560274659806700da01ac667805d013233848708e92813301b404e80670056026c679809900ba04bc0a88cee813700ac033806d013a0174659963b19c2029404c8163194a04bc677809b0932339c094806700da01ac14c8cce8253019c036859919e1029604c805d00560274097806700da02f46598163194a33bc9b38ce1014a11340f08ce6814b01b40338cef02a233ca04ec12f00ba02640158067013a02f405d8449088a0d84052812902c6476470785cb0c4a19143218185108a3cac0dc89a2813b04bc02e8099005602740528339195a0524033806b2c76332c0f69265209606020f6c06b00ce32b40b18c9f19a63d6c66681e18932026a0c0cfe3005e03b47af91c907f905261498270814b00ac656805d0672029482d8270814b019c015806b19aa04bc669805d01320544665409d825e017404c802b00ce172404e86450c860d7442291ad1e5604a44d181630149027602e80990b9202748bd812923b2383c88c4129825e017404c802b00d2019c65c8cbb02a232c204ec12f00ba1724015833900d2019c04e9529029232e465d819519621a0c07f812882930ce46d48d69005601940d78149032e00cc0268974814b06e40c2409d825e017404c802b00ce3d6c94d83fd252200bc0c0816329fe061404d81b918be32a46758ce50922125404e80a5115d027603692a90d9e1e64292809d11da24442048d888373026c033815119da1264655418580ce338c66f8ca1093223d447f84f111e10606097805d013200ac0348067197232ec0a88cb105ca32ba0a8c683013624642778910825f0264285405d80560174034806700d6052c8dc405d805601a4033806b2372017494c802b00ce01ac0a8832924ca332464a8dad0cc632f464f812f19a10546575814f0056017419c929902a24b64ab48a65009e1bca0a8c151082a2004a88415180ca34e4210405d8302) (ReplayFast.packedGroup 6 0x2f4c2708be90a4603745e9860b13322ffc2708be905a611c4b4c8b9311aa2d74ac387c9161e08aca7d8fdb040600840f2938681bb182c4cc860f16ba44c45ff8b9317d20b4c06e8b0f056e0d1c15840dd8c1626643078b5d17d20a0c169867708de044404782c30d3a54448c985c3062e17a415980dd255a537233bc60b07462662307c60f17fd18c62e081888c1f182c4cc86051725123e2ec848e8c17182c5c983192b0e201a01cc62b0071182e5ae860b09c613a45f485d517a5182e5ae860f0c1602da307cb050c1e0cd458782c302ca235410684a323a20272307cb9326962ffa305c325077900e62ec91e50071181619c910c8727175c1c980b6877b481c0d342f38e3259fc115411197fe18e405b85d70c520c9401082f325a215342828c9b0fee1fe43fd83bd0f4e1f2c3d487b10d4647bc15d82bd2daa17dc104827b022101ce03980750ba5172e164960e8b8b023c6c9457b856a05260f881488adb0344197453b9e2a3c7c2618de48a1b19cc6bd450387d6544a265d21f2d1113262ec8260839b192c0e6417382e63ba224acda711dd0afe15f8008844b089453344918fea3222235d20b20a5117e51f806105a50dae8028cc2852f4d7495d843b068e0adc3a587210d4e0da41b593af1f1e03440d08296889f1224a89819088570adc31a921b040600ec46883b4852719cc88740d98c6e177c2a687ab0f5a47bc66b858c81ab177c2a685d705ae0fe406c9355084e4f043f487db19ae1eb435186fd1aea507421580d5052511262a88e870b5907961d281e4888b08346014411a046043c420440fab921544a50820d0406103c1fc87d50e32128c2a886472c8a189431182b524b21222207c5512942103caf18551264208341d1874507d65882207c40f158a2ab455d8a9d1af2278425385d91d2d103eae4840f0aa2528432383f90faa1cb43259321041a05a407e84a30d5a58842bd86250906444c1f583171c7e0ad408782672046090c54694d314f5103e004840f288e1544a5083f90fba1e84325820d0822437443084a32c8a513a208c0090c96512425b9260881f1544a508647074611ac3a2440994fa27343f08a7887fb0fe43ef874b13ae0aac82a901715010fe681a864f0c662b141fc8c370bae562452143f98c9e18c481a863318762404329849f01fa1c4424143ef841e4c8c01d43ab945e08aa1c5c5530b82560a130cd430c0a183c80c411184c234d2015c02b0221027e015809e867b00ac281432f80561bfa172c02b1a150a5e0158d48852700ac8fe426180561a5212ec02b0d21028601580a0802700ac009425b80561a5a129c02b1fe109265ca899b020a0b447c182b5077e2d7a10ec207045507b62eb86292a8d07861d48f2e8373437c05d8120830b55bc4654181ab2a00820bdd409100905e62ec952c825f539452540e581ca1cac9d9412997d6018452640bf88b2074ca2f90a30e9219ec9a740a588825be201cc4570bb2085c1cb8039043a489a04dc3f7138e11c408996b11a4d01b607f80e480d7297496e4069826e0b7a032d3870b81018e29d84b508fa0e9c08791110b823d2c7c58ef504be5652015c02b00c61f54094406380c604a4015406380d201943e98f3704a2018c015886510ea18cc052833b068e405c429406980ca1cb4031806900d6267442a406580ca04bc396806d0406026c05f83a7042d026e097806500da1cb48ee817880db0ffc39691dd00561e2438c87a700d201b416a82cf01fe184c30a860b013602fc2b68f45072e19ec2bb84cb11290196097872d23ba00ac38c8065111e05ec16793af0c260ad443b95af112602fc2a9803b2642083479791d1108a227c847888c82f71cb48ee812f0056080c01d80bf02f3081c41a415d84061de2097c0630fbe1d2c38c806504a204bca8f90a9066a1754031815104a2080c16a82cf01fe0ad48c9915d2bee0cec1b581c323920572097c719005605443e98f3700ca04bc89882a304064f5c1678613056a182c8c9915d02b20cec8d585dd2cb6247c46d88ec825f018c3ef874b0e3204bc10183bf0c460ad431082d104b6431a097c719005605443c482cf0c261854305867700d201b4471812f120d0546582820305aa0b3c07f82b50e8a05262918794825f138426541298c9e00ac317863311fd02fe43691dd112d0296343931b0bba5654422409d84a207c43f5409b8e8a223a031c09b005602743e98f371176018c80b833b0fd24c6c0974063813a1f543968062813b00ac32786331151026e42b88790056019404d88b10fda1cbc031949b114a148c3e088aa813700ac43c863500d201b402989410c9e22943ea872d0f12018c89888ab09c2132c23788a880cf54f4a5f819e80bb1cac82a402b80ba00ac41788bb014a2444034806d00ce23fc237817880bb0174052806900da026c481809d0dca3eb426688f4813b017404d80bf115e01a403380a51206138c04e409b817e02940a481291156138c05288ab01361a3403488a9096a117c1bb85df108904a604d8149017e01a4036806700d6054427181810252467410d873308da1bb40bd80ff1be104a604d868d02510546052883f014a026c34684b522ce0ddc44a912110890526052806900d60524455890702a20cd44338895233a1cbc7d18db9107d05260a480be825304a4340418180d201b4237806702f3)) (q (ReplayFast.packedGroup 6 0xc9481885b70aa2080c92b84e52b062f52062c5d70bb202dc1d18bd481472c4415b88d9001e073c05185d70bb202dc5ea903103e2080c401871a814718ac19295bf0e8647a411540938126003c0628009056e015416982390e3208949d780a3016d08e61a38725245d089604980c505e60022062c093018a0154115863b068e003c321832523120aac817807f0e861d1c2ee86a3044a02dc2db8448844b1fbc28c85fa82db396411540939612074c04980c516120c94169822509ea0e549264093961252dc27284df06722c0c58382d3011e024c405815315c5031606285d70449031602a852f0c760d1c00786430b6e08ac15594230bba112204fc7710cfa1fdc14b405580722ff45f782d309ea2c345c88aa9047208aa01cc09f064a015401c80b7172a03140b682c304920efc3f78742849300e405b8629013e0c94101949e82db08ac02a8aad16be0ae401c80b7064a48ec8e38db9072e176c3908bd505a6185c23785770251031602a8aad04560154588863f172a00e405b967f0e3a1c5c3d687231a0255cc7d885dd2b222d7a01cc0550b06003c04e8b5f013e0c945ca8aad0c5603145ea85d900723dc4841867d17e6080c3a1872123520922062c09d16be08ac1d194db133501562c180c50bae176405b822b013a01541d18b8722422d4202ac0c50bae02dc1158583013a01542a985d9015e05b4144867f055a0a2c7ed42ad801e19141ea8b868517003c322834307aa2d420b6c55302da0a2c7ed416d968205b44bd428b8a2e160c1a1960b16a23964349874128162d52144c00f05123f6c1a1936108650a260079361171902760578335004a02720b6c1bb05a503160b6862b018a027c73882d282db08ac2c1816c818b160c062822b02db05b464340c5818a08ac04f8325240d03160578583001e02dc2a980c50d1a46a411d80550c8a0f5425a8c771a450156115880300aa089211dc0af02af0cd404e40c58456177c04f8b8d05563f6c00480c506760d1c21990170449027e04f800f02ae04a427184df133646a45f94157955a003c0ab868d26c2459c19c8b5f2cba11c425a91b52a7a0e5c05b923b0455055e5f984e509ce2f5404d899a813f055c04f8a67045605b65468fdb0676405ca99409f845605b405b867b0bbe0154acf850505160d443d487bf0bee17d41568519085a101c22d809f0eed05b60b68157001e29ec15883a3235250ea0b6c2890455055e0ab82b705ae003c11d833526c20ac400f82d302da0b743fb8719275e0b4410180ff004a1b4433c8921204a122216ecd6128e62e320b6c157056219ec1d1816c8563003c19a936129aa0d1c02a822a84770b5c115880300a905b605b87bb0455055e0ab823b1e960ac40b68ae312ba069c57a416d8b06003c32282dd06fe05b493e922d18ed0dfe17b800e85bb003c40c84b524fa5704af1837e8477055c007868d04760ac6a5b82d3056252cca6a8d6f242a003c32285df0c6e069c96e89930a4213d463b90af016d0ac69f8949d2556069caa9423b801e1a340ab823b0746026c05b8bd7215e4d7c7d9423b801e1a3433f904d00d62e342728b8680d7177c31b806a82af003c11d9167066a1a345c684e509ce137c5c3897b02ae2e2a11dc23b045503662a685df0cf647ec1c484351ef61fdc3fc87fb01a2036429087a70f521c0c9838d750e7e101cad3423b8bbe18dc33d82ab0bee1ef43df87c70e321ea43a58e5903ca04cc1688613047616320f2c13305a9069e59295c30ffd01ae1a1806b164905b600784b51add020e0418089202e0b0cb0b91932aae053c765412ba8a20022088d5e301bb57042518244801f03741928111016e003c1fc87d50fde05b40d3885d155a00244c8943b09be04ac551416d81ba044400783f90fbe1d2c05b83250faa1fbc0b681e505622ab4546953314f61fa486a904106d2177427681c3054235a457988912cbd0ac606e8111001e0fe405b83250faa069c3f74295a52e070c0a241e582da0374088800f016e07944cd894712f625b406a93591cea340c4cb41e5816e0c941fc87d50fde1f5c313843909c607945568a9f2a662a8c16d849f0529079605b832507f21f543f784e30fbe0794a4e81292b862e2a0f2c0b72b52080c15183f90faa1f7c3a58719049203540f28bc1172107961fc80d51b1a2f045ad416d822202dc19280dd001e0fe43ea87ef03ca0374057800f05860fe43ea87a7016e09448c9833527c257ecb04816d1032355c89b85e5050712249c3839729de396a0b6c25122a2175491982a302da0fec9eb83af0789079608880dd001e0b0c7a591930da64ab42e1831729ba14fc76441a7aba2069a0a2c343097d044608880dd03ca0fe43ea87190aa60514a6195c9059e15ecadb414583ca044406e855307de0fe43e98f370faa1c643eb8627081e5a142e08203205a560c10695c9064a05a45a88b5b29e210e49688b55028a25b2088caad03ca037431383f90fae044454680dd07f21f7c3a59533205e069a0f2c0dd0ac608946a887d31e6e1f5439687d701ba154c3138429155a044453d82dd0ea90446ae48325004a07c44a38439153d0376555832501ba2f4c08880b703ca2fa427083bc83cb182c4cc913102222ffc05b8b9316ba23040d341118c1626641c98b93064a0ce408881e516ba561c3b541e58c1600944cc411181ba) (q (ReplayFast.packedGroup 6 0x464c0a495811e6a2eb400c802f0fde4e1c3fb931b175d036680b8189043630fc2eb890502da18ac09482c305ae0cec1ab83592326560479a8019005e4e1c62086370bbe1dec06c90d08437062448282c302910626161818925aa05220c4d2d5066a073c27381290ce20b0c80b919304a20cec1ab835906da44241c48f3502c600640179387188d05b60948671058621a40048a9327ea05241288ac906da058a0afc20710f5050655e81bb0251046607f83b881cb2be4acf8bae819f533452240b785ae02dc0298985174a4bdc54b40c58ac200b412b82c90b9605049c740b7816e0b5c02980c50546080c90d8ada818b18d492580b705ae014c56d89c50c6a1c6439693af040605ac5a48b7f02ce45aa05bc34705ae014c31a86270c9e1fa486a87d50fbe1f5c3a58369016e0b8449c40b789da17741a386710bde10e4817850d1462584c523409f866a09448c983310c420cec8b285dd0fd1026e1288335066205ac368855f054501fe3f493570bf2178c022870c80cf019c4fa8a6100fe28d42708a4b0a46281c3e48a4080ff1544007884d00fe114422c8a53074624f42718a4b074e40e47cd95170e8a0fcc8da955504d614c4abb407f94c219ec50b89f5068e18ec64b85dd279e292c27183a31279019e50b8a6113ea0d1c2c1884d00fe027c2a880670bb228d40f883a3140e24f408c8a4b2bae2902033ca6113ea019c04d407f942e29844fa83470c76003c22a8a3500fe29642e186290bae43442ee8559000636a42d785ce80ff29844fa863b142e02dc2f685f300fd02de0078455146a27d45308a17016e1774439918b279e090c1f18a4b0d3a0e8c503893d04361804a2140b7942e0d1c31d806721a1027e31d867114b2175c5fd8c97203a177434e95952d02281a04dc9df0ce2027c50b40678c56277a02ac24b2a0609c201cc343201d003e02a800f0136033c01c897b02be2d0201cc039018a003c02a868d096a08ac1bb8067055602dc2eb816c819f00e4072822b019e031403394fa81cb026c4bd800f2352015204dc22b007203940628067205a1c643a187210136003c32180cf0c5601541928d41091e2e1c0c485b7016e481c27182f71715062602a8f97001d039604d80c502ca00e45a0822b00ce4a040e392e305a9019e0078203040e40c405b403980722e4406780c5001e01543468039096a019c32282d3161a0adc1a388b280cf015400791a9001e015425a8039119e265c07284e309d22f9c5e891b308e2019c8da40e5801e015434680cf018a00e419280e5016e459c5ad95c302c5039600780550d1a12d40628039119e18ac192822b05560dd42ec840117a1033e01c8bfd019e003c27e800f018a033c11580550d1a02dc5888b9525de459c70440cf819e0154918800e819f00e45fe800f0456031402a868d019e02dc5ca820701ca19942eb82ab02db21ec3a187bd132a3962072c00f0e1e0152067c00f00aa191438040c5955a0b4c01c8aa9001e015434684b506ee02dc2eb8a8d04560aac06281c3038e151c4a384ed2532393c53d40c5951a003c02a82ab013629ec72787272145026e00780550d1a459a02ac0c501362a3416981d3019e202c02a8a7a819f026c55640558136015494c8991018a512c11582d3151a13d47fe405585a6031404d8055151a003c322867f155a18e427a81d3101629ec067866306b60cec70840cf80aa026c0628aad05a62a340e9880b14f60b0ca2584f50cfe08ac155809d1be63a6c95090c2813b422ca0a8e411c51026e01c809b013a2e4204dc09d019e02dc0c480c5064a175c072822b013a031406780b7064a481c3ac84e7170e026c4bd40e5a87e2e2a067c00f00aa191481885b70aa20b6445180512a6a4a2c961936d019d027604e80b70bae027405b80550072039410e8b5b05860314315832502da1fbcadf93ed132e11c4111416d8e8603140e9816c813b00e4072821d013a2d6a10ec0c50c56015400783250456087481885b70aa20b6402895852a6a0aac90b822528be1d0c3b884e528ad089600785b72b0a0b6402a88e501f908760c4822b018a0c9405b81eb8bae0aac43d92070e861ef4b3285fa8313003c10190310439039611580e50406031401c800f040e0aac05b903106422ff2072c22b205a1c643a180c50556517a062c00f00aa0024462803917de191419280c5016e0b648188551074e0eb41d28203179a485c94585d917c613847b88ce9086603fc9e980cfac7a033a062c22b001e01540048b8d0bae00e45f78645040e0aac43d87050f7a09042be949881470ce41289017010609c419d82a10d15024e07f80e480ab01540498b8d0146031405b897b09ce2e5416984f50c522bd431d800f0c86175ca3385dd117d031600784fd00a9028e04988a3171a01540078643151a031405b82d9206216dc2a8826901460e940c48203170e13947b88b41256e580495e40c581262a343158af5171a2e540628b4103d62e2c2eb831c818b01540498af511462e342ac886b171607a416983e30805028e2ec83a3170d024e0498aad16220adc5f98055064a028c4cd80c5049208949d792570e32137c3a181291f8e0cec9438e08844b024c02a8bf3155a028c4cd80c5044a087610e80b68493024c556805517e6028c4cd80c5044a02dc1928bd509ca0dea112c09316220adc5f98055001e) (ReplayFast.packedGroup 6 0x528a097c1d3025219c406c811b840e07aa072c4af001d036651c880b14010276020801506723b7c04981d3025219c431582c30146036451c85d7094a51d404e94a3011e1df481f40d98252024c33881ea814719c40f594cc802b028c00a409b802a01048d4809a81831ca400740bf86861daa049c0150126028e8d480408127024c04dc00f00820e8c04d8c0d0bb20ce40948a4505561b8cabf81c30f7a1c643968145004a10ca04dc041074604a400787850136176427286710c564eea04dca2d055602fa049c0410672242400a86450252312c523809301360f9c047910d16ea25d4a888251202e3f6426e908b20960a44159910724664b6453291f9247e343c23f8dae81370aac3158f4d073a0cec80b8b748127291c155812900820ce433d93f3221a2dd46138afd0c72024c62390170d3a0cec0604093808224242ef80a280ff3694160809a80370d0c03f9358802b006c00a809313da284431a89d70fda1fe40948d61052e483a049c01b012600540728af91aa21f5438c801b00820e8c012803b04060362072c1290556006c0498015008240d43ef874b20aa03940128ae881cb0aac68c801a81270054049804102360ce4910801b002a2504616864f02521f543ed87d30fbe1cb43d68f370e461d2c0ae8af91422567c072812f0ab217743f4923506762d1c1a9809a82bb0aac4f6935d1ac217743e8816c8237006c00a811b185a175c6b8864f0bba1f7c3a58129084e04bc82a815d02db280434e8a4882bb006c2eb8129084e30b46b885dd2b12057434e8aca82bb006c616864f0fb61f7c3a590550bae1a8c4a08b632afe003a097c01b025228445d7869d168e564c549411b802a024e595801b1aa21f7c3e98f3716562eb40948d61052e2b2200ac01500360fe43ef874b01262eb452382ab06d20cec80b8b75068604a2049c04100360fe43ea87190746009401d820301260366549902d168d024e00d83f90faa1c6402083a30076080c06c82ab012503664eb902d1401024e00d83f90fbe1d2c1b4833b06e201041d1809307fa04a2049c01b0076080c1fc87d50e32079200ac5630b860054101804112ea0ce49108f4b12421a3c020800f0672158c00d83f90faa0c5c049810f1d8a11541ed8ab10ea628b2049c00f1d92407c97f401580360fe43ed86a30e0e1f543d38041012603645498acb13ae191c2ac82ab002a175c2fd82410bba15c422882130b9a16d41cb92d91eb50366ad4801a8127006c7a183f8803704a406c801b1826024c62485db02362cbc31d8c2b001e0e6c22a961500421a742ee8c4f192d046e06c801b0126243402081158106248436893d5109103665bb8acd0036304c0498c490bb6003c1cd91eb1495024e020802514962b345bb82b900822ec413381290556090c02e94d28037006c62483a30081006e04987bd0bae04a4020801b2a96402c96c84510bea17740428d690496229c02681070b8d006e1cb801b16ee04bc566408b8c8e4e1c94280fb0329006e020801b011e1b42042c5dd0bbe060200dc041066e1ef42eb812901b2006c00c8a652c92022c3da805108a202140a584230bea40342ee85df04aa060206cc7bd0bae2434020808f04a25444a8f82a124ee17dc8c985dd12d5024e566815f149501f6049832280bf1154007405b8ce2189c3ea87d30fbe1dc479b874b022a596a020c00f01b2477c0b6821b020a30b4259807d02ba071c9c2917320c6193417895412a7e080c13e87d50fa61f7415d82bd050a1b9c38c877f0dae59f409c804100b6017c0d48175028e1b7437090010d96096c39e80a102360ecc1aa84ff25f105766168bad02ba4e1203ec4b3185a05b410d810500a60fe46a987d50fb61f743d386e70e3216cc35186d7020607541018209050a01f40e38b47066a04a42eb80d528262eba03ec13900be087412d96790cf605f40bb807d03461b64358421d8d6a1b743ec81750346051a10dc0d9159a12cc0b68a93038e30b454996e313ad062632687d52106354c275810104b9036606c816d80c224d20a4d071240103660948061028205240e38105291203643469167140105260308a10828301844eb40e98ed23f541da40d9825203a40a080d9168e26040dd8ba0828303a406c8149129a0504540414981b203a40b689710252269c0a491a0817f12bc05f416d82524504500800f055611642578d1481d3002406c8433175626c48a0812881b3036410d80e9148a00245d5816d187e3114977416d801205b429a93ae82db2eac38c8743188a40ba074c1290ce205b4273821b0312036410e934b1422481c5d6823b0b6e40c416c952701d1087654989d729d2462210dc16d01b229b457c8b2913da47a43a1871902be0544595418982da03640c4821b14da2be45948b2f23d2014c3a18b2b0e32054210dc18902da087405b821b0856002210dcd510fbe1d2c10d91e9152508760c4816d17622b3462191e90e861c640af8151189106260b680d903122a4c5d88af9043710ac05b4189825227b45258a45068e073c820416d930203644b0894d126a04a41a386c525de080c58289b281b3036480b4149855624d206cc0d913620d641ab833b129a18ac4c0882302520b0c8c981492b023cd44d98019005e175c9c389b50c6e177c1c48c970a42434206cc1290ce20b0c06c88ad27e2405c19d835706b2))))) (q (q (q (ReplayFast.packedGroup 6 0x4b9c7dd87f70ffe1c643a5836905420ac448e8da52a22080c04193af166d0ac61358c5716fa5b6c15c8c3525ce18e47278fbb05421fdc3ff87190e5a570c81694d31386080c121888a855b39dc402426b84d6315a14bc0ff17c10a4601695a485130a2cb6d42698c561f920b7c4b902ca05bc5be833504a20314042828b2c3a09a4a11426b94b209ac9b7828905170cec1a39017166d0a2689889c30ce240bc3a5848f0baa3072142c54b2c4909ae5be8b3d04d62cf4817426b8e861d043968f37164a00842ac847117462cdc3239625056a30d418f8639027646447dd42698c7230d20b7c0150632270c271816e84bb4dfc61a405d80ba546a12cc77d299609d20c8c3a90321095e00793012d3e043c25b4255866a4f8485e4249866a0b0c106824d22ea50e2123c4a3089e4a62120c003202e544404396168477080c73c422b9d623aac2618dd4844b0aaca47902e84472f14007421d870e4e6a10dc5f1268107ae0c3868083cb003c0308a0e839b103c318406da05a3e0c101806c8353316c7d588e682ef0b9c77541518c461d7494541179e76048423a848880ff175400a40638c960c540c08151007a154cae48063022e01fc007820f041a128c0cc802f02ee3e2cab081a90af217042cb85cf04be3ddc20841a9a22212040e64177ab92003c24495230af235140bb8f6d2d3e4b3429e81251316380a0bbc00f231649cca0b81768333083caaa810b2a250606259800e82a3003c259803d00fe018c08b820312be194c3ea87dd0e321e840c0938d212e40b40a88b828303003c09580091f960184494417d801e4bec7598175887e0992031c11700fe00f43258029874e44441898553001e17049c5874500525584b5d859d00c6408a097cfc5087e50c208bc03d0aa6572408b807f0c96003c19c8f4b041a0094490831302ea099c12c90d7025e444435d8410825f0d7419c8199041a15e472194e10a7e04ba0bac4b71c86513a08bc3a30079024e71f96a680ff1de401ec09f0bae00f404f8093206a1f4c3bf87230faa1cb438c862f1282045c0298339015e1d9c0ba8a690ab60a54101807f15c905d60ba91972ca248da0bacaaf11d63e7447c403d801e027c04990350faa1e9c3e987231e6e1cb43ef8941022e014c4b9839b273a49ec3098175002a00f42c7817d052e0d1c9178a7e82fb298cac4881d13c505d61cd84e12445024e04f8941022e014c3138175002a3a8432987d30fae1c8c0498757015e175c490885909122c7c8d7892f12c5024e07f8ea1013e2c9c0ba80150ce62504325831512e6014c19c817d0bae024c81d82b5248653120bac09f00a625cc4a0803d06ba192c18a811702ea3a947c28f4a82eb476c2eb958920f9045e04f8973001e014c0ba9437128200f425981810c9a2c045cf8b4f153a1f543e98ba9056e176c1cd8d53085e22743d38723245e045cb3c9307008a0404102834d05c634cc00941818c96003c04f805302ea25cc4a0803d06ba0c547a58f851d4a0184790403d866e45bc01e948c82eb027c02981751282192c18a810712e6003c3ab84b302fa19e44978f6d12a105f605789210212041c35787570672003c16686250c9205f4241810f030250047b685a48303003c123902282fb12046848ec91dea17320bbc10f2d3d05d604f897300a6192c18a89411e960ce4057819912421d6c242409f813e2bec05b864b06722e940cc8315022e59d204fc00f02ee02dc4b28a711672027c5768d8d02ea45f204fc0b7164602dc59c867112ca189c253883b0faa1f5c3c486790872027c1f18b1902761754266801482ef003c19c868902ee1f543e987190e5a3cdc3bf817d14e22ce4591829515da44c400a8fd12842307c59a417d964e0ce432787d50fa61f7c79b874b030245ac0e1817d06d20a840d481e515b6261c5bf41e58f721fa427684fb0bba232400a41a99582261c5b7417d8c9e1f4c79b9131002a068c56d817d1581068e90d951d0d41060619d8b49068e457456d862305920b2c41b892f218d05f627d87b882ef45f4afe4175894e2c8a0b6c25f1cb505ae322866882bb14240aa969c828b17542914141ad3e003a097d07d2bb504a6811800e81b30f4496840cf87963f9c87d4015802a284404ec061001d026e1d283ad2515005600a8141001d024e12895b506c64ddc14f8ed48083057c1559274802b005402083391dbe04a406781d30136024c04e8203040e0364051c0830da102760078129019e074c04d8093013a028c24f85d70a5631fc3cd409b819e074c04d8129001e04bc101814516562c8431c84f510162ba42eb845907863e4c60f8b2c828b0adc1a3871a825f010400a80cf0672026c0948671028a2c84613834715423f1c07f812f0e85051604e80cf03a6127c09486710c5613d44058d8f15d23ea40b58b14819f003c00a80611489027600a809b013a30fc5228207019e057c16a874302663962067c7190e861c74351809b002a30fc10381290bae53ec81794991ee610ca04ec129002a142c02083391dbe026c33881d3013a033c5908c27056e0d1c5508fc70e3603fc3a18203025f248c600808f267220b2067c04103a60ce433884a509ea202c6c78e2915d22caca9292e5286640fc164824d06c5027600a80410126074c094850b0ce218ac097809d0406081c0678a390bae1294a3a8e292cee) (ReplayFast.packedGroup 6 0x27f2044c33901124884031840f074600ec106820f1e96192c2e089690a621db2051c0630c960732044c8430056293c031800907f21f5438c83a30076080c106820f057e0b5407f824680a740b410180e9007500f64a48145183100ae313802b00a60fe43eb803d08e2028a02ac47108e6187c0444053807a11c4239861f00aa014c044c5b1124100f62b180890079034e13682a504e5028e05980148113192c18b805501a60a8c05180d507f200ac24483971e964e7424287d70bb6192c313811510b2005419c82d70de645d4044800506d63a1412789690a621a3a08ac05505460354244848506723d2c3258647253e437c347810f028103562b194068147034c02a82a306725a240518f4b07f21f5438c87a70056158c32580ff062e04541cb84811a2e18340c08ec91f0a035208ac64b00aa034c15183170672120c08a810f001e4bb497d411581a6015415183392d12028c1fc87d50e3203fc01585db0942139468f82b081ab248c25040d38056176c1fc87d50f4e080c14585708057175c02a802b0546080c2ad80d301aa11c4b3940d58bae015401582a30406014c1fc87d50f4e15c41cb856b0a960454069855b27824f5424483f90faa1c64151820302fa59cc1f592168057158c01e8f4b00aa04540a6862307f21f543d387d302ca192c3478517005612e406a818914fa057c4fe418987f21f6c35187d50e5a1c642eb805503222aec13b825e81ab015408a85d7172e2a3c9d18189168500ae02a83f90faa00ac547815f141900ae057814d022a1b049458373002a188c7a5864b0d1e015415a83f90fbe1d2c3e98f370fb61a8c3ea872d0e320ce406a827705062d8453e942109f611bcad48209040a12ac0e885e10bc600ac92a4283aa9a0a5455742779e960ce42eb805515762dacad48f83040603fc13b8485048614fcaf9915881ab2de400a83f90fa63cdc3ea862727ce0a0c2a680d50f9611bc605428398462d9caa68c06829b0fe43e98f37022a015414180d5015e24840a684b90d820a145b38c072a9a2e6a142d1d3270d05361fc828321e6015408a85170c5e1f543d387d302ca175c00a814d03222e5c5478189ab52082410282bd09560622141c64b068a0fe43ea87a70bae045402a83390ac62aecad482032d12003cb3c8767040a082428b871902ca24846058b6b0c663e0c479818901fe308c25c848923a61b041d741a3a33e005208ac05505062e5c605862f022a2c4cb6081a3155d0a0e2b18633007a045619a80af04a201542b182c3272a464c141913102290a0e02a82a32c12080c9ea91ed072e4dca12fc8f31845053602a80d516ce1564323862506722d0c2eb80af07f21f6c351864b0d021a3c0a694c904be17746b485cf2622092cb41425f80aa097a0a6c5590c8e18945a1814d1c1e450c2ee825fa93227f20c8c3f90fbe1d2c3e98f370faa1cb43d38055258e53e482a8e750b1e13b40e182a10bba15ac6b4820311220a8a0becb67205a2ada070c82d22ce0cd47de824d207e05f496c810f01c220a20bec3a10321015602a894107f21f542b1817d040616ccad980ff072e3f64141825f066a0b0c12893e12bee229cac0425f8ac601540be894107f21f5410195b3072e0a0c7ec85b301fe097c19c85c485070b4c938808d0421097e00a894107f21f5402a817d04061c64816825e842754dc9b5417d92ea2504007805507f21f543d385630c96170c1099137062e05f472383970752081c86c8eed277e3b24303861308f654fc9c3893a84bf01544a083f90faa189c2eb815f0a1a24aa100c31b07ee0b6c8b884db090212dc299913f1a19067e7c1892a80ab25041fc87d70ac601540cf85d704260a0c149801505a60804170855908f2349a109d21f2bb1080617182d307ee175c1fc87d50f4e0a0c17084792b1a0a120cfc0551282158c2eb8289066a080490f825f051a1b7c0cf420185120cd402a85d712820fe43ea86272bb20a346b4824f058a158410082d30bba19041098015207a14344a9428d8bae44dc1708019058e0b7423c815d07ee3da48c39387049644fc73e82e322461742144c5d700aa25041fc87db0d46158c2658283033e0a3404682d304220a22169c24f0dbd0a261fc87db0d46158c2658283051a02341fb954f0bae0b8498886bd02ba3da4ae693870512092caad913f223e56ea146c5630996175c169802d1fb251b40ae405592820fe43ea87a70ac60ce404789750bae080c14685710a960e5c02a92d9114e446c026906e833f00541fc87d31e6e1f5431382b10a1a5a540cf89448527189c149800885c7186434942dd8c4e0fe43ea85d705061f4c79b82dc85c3189c1fc87d5226e1f4c79b87db0d4600cc04682d305bb005428689451296250caa6895685a70fdc99284210c3e1144ac592f082bb00641fb931102ba5b840438a7685070fe43ea87a704a20cd416193e1272a0ccc2ea96d12a3e560479a801905050b3626a8014858345b400a42bd8a9e0de434d428588e248b48cf92030bca0e5c94582850ad10ac63138771231e54520cfc9432a9a252a073d13708e20c6c0cf80e685170e6c0074289a0b245ec136426bab5a255a12ec09b2c7905be5df8ad904ba315c14489c304d600540b796c284bb0ac462b828b04d6005414489c309c618ac12e42bba38a003a144cc570512315c61a863904d6)) (q (ReplayFast.packedGroup 6 0x405c149407f81b2039c27482e106f211c403f80f702ae041416191d10036191c044854b191e06020abc0d901ce13a41708365064a450416d40f781b2039c27482e105c60d949a582da81cf05e40ab80e701ed055e06c8379245a01fc3238157064a057463b801a82bb0af40bc80d905620a2ca7240e781ce06a20abc0d906f211c403f86470ab20222073c2b701b204541bc836504721c6416782d1040603fc8cf87c92df6067a06cc0e700fe03640ab801509c606a41b181dc82af44dc880831b07ee0ea4074d1f702b9036603f800304ca03a418b85c3066a095a03fc1a702ae036403f818881b3055c0d3800f004203a400d80d90baa0054271839082af069c010837906ca055c00792b50f7a1e9ca08820082af0de41b281570036008400785b901b213b48b891ad0645055e0d38379245a055a100c1450035069e10081a706cb06242748260834f003c10081a7064b07a4274819e834f008433d832509d20b840d382da864b008431b82b10352177c22a8b3a8647003c01082dd2c2a0e7c1cb8cfc8403080400a84e30312003c01080e900360e4406c420181ce0c8c23883f719320d9410042d3a28600820aec2d302ba00ca191c0bb0a0d03a61c580e90c8e140c6a685512bc65554942874481d300a46a640e781ce0c94074832281cf0c8c1928375245a039a1bac01b06460c9433d837506fa0dec103887d11390d1e0f28a43068e27aa1dacdfb0cca386a1d6c405001d06ce0d9800e87373dbc2fe4213801248a4219401da7560072013c335018a01d404684190066084c076802680db1c64396806c82df1fdc7dd401b803605ba033c01b00cd021600d8084872b006c2054393803634aa0eec01b03b90e4600d95ee8357006c0d54021803600821c3c01b1b450dfe00d8c6886fb006c929437b80364f8a1bcc01b136d0dd600d8b7a86e7006c791436d80365b0a1b5c01b1c190da600d8f5486c7006c9244353803645e21a8c01b27850d3600d904e8667006c9a6432980364fea192c01b27f10c8e00d93de8643006c438431f803622da18ec01b124d0c6600d8b708627006c61842f780362b0a179c01b16990bc600d8bb885c7006c58e42e180362ae216ec01b18110b6e00d8b9c857f006c60b42bd803624f2158c01b13490a9600d89be8547006c54d429580362a22149c01b14e90a3600d8afe8513006c52942838036298213bc01b178d098600d8c2484bf006c5c24247803630f2122c01b18a5083e00d8b3e83d3006c5b441d18036226a0e6c01b15bd06a600d8988833f006c4bb41918036281a0c4c01b1391060600d8a3482fb006c5204179803625520a6c01b13bd046600d8a16822b006c4d640f78036259a074c471048903561949368816f534400a40a3801e3d6429f837c813f3d2c057903f090214fc8e4408b88e20052044c2c30c4901ce1558b0080c744042ac8339011e022a030c6252aae07a41c8833503d209449da405b8ab201cc05480b904962cc200dc00f00c2006a029c1c71c0500ee692800e805722f400a401b8076006c0158145002a06a4521802b0076051400a800f2086006a015c02b14b618bc0298939003600ec50a80b7039e27c45e4916a80a700ac52d801b005658a450a8053002a016c8be87d31e6e00ec01587f325760cec46389f080a7016c8be87dd0f4200ac0298a31003613c486e405b803600ac9704053803600ac0298a5b00b600547c8800e80b700ac02d89390076006c28b881280b700ac52d805322fa1f54338805b1f4e006a02dc02b14b6014c8be805300561f7c3a58a150cf600ec015851d00b627c2029c4b1003500ee01d802b14b6006c0078089005600ec50280530faa1c647c180ff0a2e192c51e969310fe0052029c02b07f2027a01dc08900c60fe43ea871900a62824044803b00c60fe43ea87190146080c16a80ff059e185400d805312561f5c313867101aa10e44fe40d5874e03dc8cf8c0f0029028e00d85170c9610f201dc0a30076080c044801b00c60fe43ea8719205a27f427284c88113278406a801b01120e9c00784ad1f22221c00a40d593a6273433a801b02f22752044c02b13b5006e06a80890036018c1fc87d50e32192c08c80ff022a053416a80e904064c0a0a6c08901aa018c1fc87d50e32046407f801b022a103c3eb864b0c4e273433a84390716274a08cc08900c6103c06a801b07f21f5c32586270b820ee408c8929139a274c33a84388233022403183f90faa1c6406a840f2d0a080c32585c10772006c81680e9125504560cf892881ab018c04480d50c960e9c007840f266a170418b8eb281ab0354044801b00c60a8c074883102d103a600d82a30406018c1fc87d50e32503a06ac0890036018c1fc87d50e3224a406a82a304060b3c309893f081e24cc007908f1275035600d89290112018c32583a7001e16042078933094e080c2e081192679022600d802b1272276c03183f90fbe28540448a052b86296a044c02b142a022400d893900c6296c02d807f89c601fa02dc3f91792016a044c01b0056276c15193cd040644ac130401b80c60fe43ea872d0e321f5c01586270036276c50a8339011228c4a78801514b60a548988a0481130fe43ef874b0faa1cb438c802b00da023c50295111fa6405a00dc0250746018c1fc87d70056189c044801529e2274c51b8a0d0036) (q (ReplayFast.packedGroup 6 0x944057801f05da01240768211008e3cc40ee811e8093009c161919304a20cd49f080af003e012400c802f02b2028c04880ab01a9028e0578027009200bc161919301f6006480b8251066a02cc043961707e2174422680af270e0cec340868f0b72028c175404984a2007c19a8049018a547cb6540498586094480b82ed00c23b2c0248254804f007c0598251015e0cd406986210596174c0a683310332009c0538081287a071c93b41998592188c2fe86d0829b094406986210b9e555c2e994bb215a0534013904b2a21009e013801c81a7094419a857f22ba57ec05494b9053e58e4a8885d1004f0fd401340b3803e0cd405782510166572c0cc80d2865701fc195432d83e21072148d39b090509366f18f1d09863c4a098cd9b02623b02100c2c7050e3ad2000ccb7050e00020cace251c42130c6e4416f9d5a0b9475a414f89be13c410087b30c1205ba069c55301a5052e2ec82da828717640f440e19b720a0a03ac0750419035e2a39099224d03564509232813317742ef83e305a5020e0b481c70419008e19b8edf02a6022c10685cb225e071c95b401f866e0d1400f80990296053c01180d5064e038406b8357010654447af82b3032e592476591ab1cb622e4142847d1cfd035e00f94b91fd6035a011c099004a0cdc128832d0046188c2fe80e1803e157c3684099866e46dc63d8345003e009419b8143013244bc0708195003e09448d5829f220d0656083829081c30cdc047909501c23d640ca8f8d020e55a204cc33b068a0cdc05380bb03ae0d640de939f068a42541c480250036119418a8545013212041458d968287188c00f83371f02093438a8142871331ec16040d781ae46aa171d2f302af128c0ab42e187123af2108c3352bee3e040fac0ed2879044e90a80e106720e8c0fa8211299625644ad811283eb4854070808f06720b24126877d03ea008cafb908b294e52e48fc92d927a611fc8e4409985c20b8c130809905b90e66903801a8723389c1678e1e871715242a3949319f50e2676184c31bad03e6166820d01f248921bec34d062a5b221bdc5d700350de600d8207012d0dd6252874c86cb03fc16fc08b090901a603482df025a36fa1b1c1b522590ca6194824509de091a1a7c4df09c20afa199c4f5094a54ea192c08b0599086e0f8821a801f0f8400743238766003a190c3b7001d0c6e229800e85cb0f4c00742cf87ae003a163c3d9001d0af61ed800e856f0f7400742938732003a144c459001d0a1e1ef800e849312a400742398776003a112c4b91fc5005626b80148437136400a420d89b600520f8c3f7002907762698014838f0fec00a418d87e600520aac155002905660ac801482a7054c00a416988ee00520a8c479002901be037815081ef083407b4161888a0922041c06f01050536880818c828b139c9a340a580e2029207ec4df0a5103de2ab8e9881d30b1c99b40e7817a556a06cd5c901f902ceae481f0812f05940e6867101d24dbc07387930166006c07b80d90ab2003c04b82e1028a17541fb90b1244e0a5422895971f2a1084149804b242d03660b281cd0ce203a49b780e70ee21fdc3de87af01b2006a07bc165039a19c4074936f01ce02cc07b814507ee535c228922681ef05940e6867101d24dbc073879300360b8404b800e81cf02cc0e6807f01ce1774898829505460bdc1a186390666508a073c07f067202cc0e68165064244c414a87cd05c20a8c1a1800f08aa08940a640b3864200540738009016603dc03f84e106720b846b4809f207e057608792d881ef02cc00a81cd01d24dbc33881650fca3eb407b85df004205748a140f7854605940e6867101d24dbc3b887bd01ed02ce2ee8015039a03a49b7801b02ca058401080b305c2071c31b9467215e3ecc9af807e82c317740738009002a0734074936f02ca0c842f385e905ee18e427d94670d0a01fc27087f70ff645a417087890d46425409d85f5099a11441f194d681cf00540e680e926de19c40b284df09e21dc43f287f71f5a4b4401080e722860f8c79482f6828b07342ee85df279e0082059c165039a19c4074936f09c21dc43fb87bd003602cc3d480d9804218dc2a685df1fba527c2c6931b25a217dc10d8287035a036417240e9839a03a40b082e102ca0c841288b05028a02140b480150526003c31d84551f26071e27d82f682c3077414a80e905c2073411c800909ca115c0e3969905ee05841a78293094a470c3a680210bba1544a7a92168473077419081c72d323d2c238855304ce093c4b4853102ad071e0e681dd05ee0a5423881790aa6553c99082a306860c840e3869f07120a4c9c3802083bb0a5400a81cd01d20b84270816505460d0c17b863909f6575c5d98fbb02f2180c3fb84bd04cd05761f1938105ed03a61d18179039a0c840f8829501d2057400440e987460c840f882950aa64c8c0bc807f039a03a415182390029059619082b702ca17642eb82e10036154c0f89323039a077414480e900110ade0bc85d90bae0b841d1801a8513005414a867b0bb2175c170801b074605e415182398686575c17b4201898e1e443c787350ffa4612074c3f70d2642c407441dd8642175c00d81f1052a0e8c0ee40e78bba039a0eec15d02f1069e272828882bb06ec17b41579c86120a07bd4990299039e86582f681b30cec1a1935d052a) (ReplayFast.packedGroup 6 0x7c00d803904be014c1cb808f0672027c127877d1f7a0214150823a80a7007c18c824904be023c7e2833900064b64aa581f11eae043ca2a40398072006c03686050f7a014c96c84510bae0d4c2fd4053872e00e400d807d0bae080c44e4039803e000c00d81e504ee0bcc1a2808f00da1e041248e7b01163d2c936839701a1000e001834500a5000e029801f00060ce404b803904ee01741bf815100c6016c03e4063807201740318489072e006c13085db029905461a6835d06d60c54328414d8006025c00d8283023f0de444e40638072000c04b801b00c60984079c28b29ca0a0a031c0530072000c13b8247012e03fc7c187170e46400c107805d00fa0dfc02dc05b0bf90176029801f0072091c18e8277012e000c15c8369003611b402e80ff1ea63e0c38b87210e46185c801802100b6083a02ec053003e0ce49a2847b00c647247ac92d8807300e40018097003603cc001809700360174460817c80c7015402940398072000c0298339012e01b430287250fee0c7c0f28e530c7208e414686850042177402d903f00c607840ae406380a6016c8bb80631b5200ca031c05322ee00bc03140398006014c04b83b1003613b408f803900da18148bb8725063e079472984fb04720a3405b8021093a053201cc053086e000c04b801b00720174079c2db05160346a72811880bb0d0c079403989da145c19c862903ca0b742ed803909c20b0409d95bd00ba03440e282a70679047e19c8629011613ec0f286050bae0b7427080388007014c00f8319023e000c11c8020823f014c00f8339069a0d7418a83950ca1000e029801f012e006c08f800280b7191c01682c5062e2b3a001c01b00a6007c1b4809702a207a41bd8c7d011e074419c8f4b0006016c0c69169212a47249358959255a4d9c07f82d50e3a1eac2b88397084649b465385c6831b10cc26f81a682a3006c2ed8053003e0bcc04b836918fa138410d87bf00be05442fd414d8c8e4b0c31283a1031a2d12079c0e10c720c8419180451f761a1c27684fb0a0209fc160813b262a218c9148205041203440a640e19c9e017427684fb02760b02022c7f70ffe1c64396874b205a3e0c875955d29f20814022810104f2066c2b64053803a0da4029807f00360db40f98097017e03cc00d862906d219f43a78fa32b8603820b3c67d0e6a1d3c7d18167201d02fe00e836900fe06241a880bf033d07ce00e836d00fe0da40d482f3012e053e15c83ec827f07341518343052903e63b08763027d014e03f825703e6095c029801d06d201fc00d82af012e0ae42dc82c9057e022c2ac814f03e218b407c8624859301fc0d483510bae1daa15fd199203a2fea157c257012e062413b801d06d201fc00d86290656175c5fd900f1f4640740b34257803a0da403f8097055e0afc13b824703120c84191833f0682095c00d42bf855e025c03f801b068606a42eb810524250abe00e809706d201fc00d82f30632097c0cf834906420c8c1a582578bae058c63e874b0e420814104816902060cba0f9c01d04be0c6400d862903e6175c9bf41f383de097c18c8639003618a427685d70d51014e03f805304ee025c00d80c30231014e03f801d012e0da40298399070d014e1d8801d03e6008412b8351057e438418b909100a5095e00e82af0c8e0afc87882e904ad0afe18b8ea4855f0d741878ea483e7007403f823906320bdc0f9801b057219d42a686290bae361c3a7875f1e8d094e31487e305e60bc433a9083051232043cd87bd0a4a17ec9138d2f09ee13cc0688252853f01fc21980e701f70a2407d425384fe094a0ccc48703310a1621984e503d109560458254834f000c1084181834e060212ac3251cba00fa115ceaf05ca3ada060c26105ba030415f421b811615ba108c08b03e200fc0f7c1f10649077614595a283b308e4af541d788e6120a0e5c0b91f81071e2ee85df05a50666909819082e3566c06b4169855e072c1b8415986721cb44c390eb03b2075c1218def2b2900e61a186710cfa00e43908735263d05560f8821b041a187c4be4151855606420a7c1f10ab2450c2e985dd04864cba08fc2070321039e08f8432810f04f40a740838aa64c8c0f880e72316174c1278083010e211c0b48032810f05440aa82cd2dc2021c8e04083810608340a88032829b0404197412f8472003a08fc1cf033d03ee2528d2e81e7481c0c840d588fa05fc17082cc81a70b3c2a08d3c818b0af411540b38c863bd42cf96ec81470e841d486430d024d8491086610cbe028c24280b300664a9407581df05f502ce01681fd1ede39247de928e81471a0432f86612442078423f84750c46190c567812307910236add81ef2cd102067b6841d00c304bc2304049857a0b3c75440278c4218742d6844d1dd5007600f80270586464c00e86d1009203b402680a280930074a888251066a009c9f086d1202e0b0c8c993950166007c02482ed211648cc0b8839a80930074a888251066a009c9f080970622007436882032a22009c1619193066a09449ca90170166006c00f807f01e60bfca1e80a300a21374196836d00c215642dd8c7518f9007600f8049011a020400e4049803e009c02482c32326094419a93e1015e028c07d80f3050a1afc72d40a38586464c128833527c24e540578ecb023e396c0b882848093009c1619193202e)))) (q (q (ReplayFast.packedGroup 6 0x255c1a1894280af19cc27184c50f221bbc02b805b827a35ac7264057939a2a140f68a78808b18ac02284e30bde3622022c26b008a0d0c155892a808b24b410389848073000c34684b50042032c2a39135084a009401480d7037e05c420a80390c36187c0f0866b1a2625f201cc0031be20ea408580ef074e12d40659135082a1a342a384250052035c0df8171066a00e47cb866b016649f46b9870900ae09246d8812d076900e600186190c8625f2014c00301160834a9e8229090500960018021096a032c89a801d259a022c16f8f3b25b655ec0858553250a124432e82fa80434d84001401fa922430467f956b224d0076001868d226a4b3406b4003804a000c01c8553008a0ce4133824f02ae043c00e83a52a6a0c5c0498128803b00940228f4b0072000c2a9801f04ce093c0ab85310a7e00a402a83392642007404b805b00c600cc24080211fce02dc24692ad00ca0794035831880cb08e427d8d62808b000c2818039008a018c18b861b0c4611d42518acf01ed011600f807f0052025c31580211d22177c0328045263643443ff814b0bb2570c1584065803e177c01480970c560074338814303d2017c913404580fe00a400f80970ce20d0c0a5804480c7000c2a9932100724e1c04e806680b7000c2a99321004a00e400e8e3d0912444401985c1062e024c075938702520d741be40298006154c99080390746570437a90390a06128c0328028808b053c0d44039ab92000a012c0032b92009425b8dab0d1e11841b98f4b0726077c711402581ba000a00fc097003a097c00f818904ee0d4c260401f803e000c19c80250746098418e8247012e097c122805f008a13840458151049200e42418365072e026c7c191d10e3a00843b2812e80733d2c19c810f0a6214fc19282c11eda4ab401c84810f6d0116001805f0bb2025c315802506d20ce48f29213228a03fc1cb8f4b082601dc6b6853f032d007e28b83450a2e000c00f811104c1007e03f851708ae007413b8247031206ac1b484a50d4a04fc3158510803701c403a400380b6007c00d801d000601142ed8261068607a2022c01d0006006c022801f00c60d3c04b867319020e1a001c06d012e01140318329003e0d3c339800300360dec13495ab1e6e1dfc3038fbb048e091425281fe80db025c00e804500c60ca400f834f00b6006c314828b05ba09840f4863908de58cc1a182b90aca3872031c01d01160114a27839706d2025c031801f003619ec142811f0301018e022801f003618a41b683730f9e03043ba828b00c6103401083e304a9018e2ed81dc80bb3db41924045803a007c001801b012e01740318045063207a4124828b00be003c3b0815f0321011619c8097003e0db402d801b068601b416e82490c720384035802100fa0e5c1498045192e1774aca805504860a5c244404586860c6c2f880450d0d01f602d8343000605643b087f7001e17c4343406d812e006c145805b06860ce4001805f00d600840ac87430ec253e409b800e80c7007c00d826101e6097a02ec369003e0db402d801b0c5201fc33e87710f9e1d2c39087bd0eea02fc02e814f04bd017602d801f06da0da4134901d003644140f4828b00be17d404c840c80b70464151801f05b6006c145801d05e6176c08f401f803e0074031806d00ba016c0c48343033d017612383430631016e00e806d00c6016c02e8329003e000c237807d048a097c0d584a5055901f61a1863908661294996833280db016c02e8329003e000c0f281a904ee0bc43f182f308de18e40bd849a80c7007402e801f00c607940d4827729ee0bca031c01d003e01b402d805d0652018c042807d0632021c189408584be06ac09e886280fb01fca7b86390866039c15d406380c6007400f806d00b60174194801b0c5204540c4819f054a11bc31c82b9185238743fb85650ace56ca031c01d003e01b402e867300b601fc00d8629013e403c03181ab01ce58cc08a405d803a0172036c05b003e01fc00d8629001205e40b281cd05460bdc25281cf23ad017602e813f00b6000c0f781a71f7e4cd42df8eda80bb016c347868106a2006c2eb801f06d2016c03f801b0c5219f402e806d00c60a7c1a18245035603ea031c07f201e059c073405d84a6079202dc09700b6007c00e8369003601fc5fd8fad0fde1fdc3a185d7013e058c314805d017e05a4036846f00c613143cb83e304be071c7fb406d848e570c18c4063835a006c1b48c7d040a13e427d825f2bfe0cfc385405d803a0da403f801b0c52027c05f816704be4dfc18c405b83de007400f80631ca2016c02e806c80b7007c00e80631ca2016c036c08b03e2083202dc01f003a006c04b85d7013e0da403f920700c6016c63e820300da11442a4807d0cfe090c13682a10109027e00d862903ca06a413b86b705e5021600e836900fe0e1c363407d803a0da400f801b00fe025c3f787810bae000c03e80bf2bfe097c18c82491cf501f603f81a92bfe0bca036c01d06d2007c03f801b0bae018c89b90ed00b6000c31491a500da3d5c70c8ed71e0a0d9c12481e480db0d4404b801f003a01fc00d81050bae0662031c4ed003e00741b4807f0006006c24f85310d02025c3f7816306a21e0439081051f060b4497c831880bb37dc0e0912680b714e4029c0cb0d01007e04b801f068900e618b8128803f) (q (ReplayFast.packedGroup 6 0xa087cf3d000504369e480028217478c0014109a042000a083cf970005040e89a800281fb4ac400140fba84a000a07cd3d3000503de9c4800281e70b6400140eb8cde000a073cf6500050376333800281b3198400140d78d1a000a06ac65d0005034632d80028197196400140c78cae000a060c655000502fe3228002816f190c00140af8b6e000a053c669000502863368002813f19ac00140998cbe000a04bc6630005024e0018d5d08c6024c1638d4e8127024c7f380031aba024c04286610cca168469882df21be43bc8458d5b0a8634dc11e800f09f613c451d40938006357423182b71a950246045829105bd007600e8928802b005410684470429021e0c18680810b021c1f48131010a3db4240816e810b000c0438131096a02146fe808707d204c40ef92a108fa03540bf83630419021e00180851bfa06c495690691a7e04d476084b503be0ce4a1a4085826e04ccae78ec11a7e1204075812920e23db495682e10581020e001849f075a19941da82e51bf101f604e800e80bb43bc02e405f80060c34a408fb709020e9c3a89645092211840d9403781160e6c01b403d8006022c241801f0672041c00d8f4b0caa00f41718579006f07f401b403d8116007c19c8109073600dc0fe924104aa16f201bd0bd04e6072c0938014803f46a4001400f801e286400f8003148628644f0862b001e29540e984a5006e008c0458a0918324acc7d489f7146e19141d1839b12e900de0078a551486129450c81d313c218ac33984df09de4cac9728a370746296a007c03d14b600dc00789e0807b000c01b8a370bb21a34025837714be017c521863d0472020c9b083e3010a021c2ee8091007a01f2048c62b13c101f62ec87930ee61034937839700f9021e2fa87bf0f52162c2ff860d244d021600180370e25020e00185530d1a0ddc8c5950912fa42cc810404b896a000a01bc003006e1a344f08851143246a48b3893f01060aa4504403793c2296c01b804b000612d4a5f868d10a20094340835f1ef9012e00191a9006f000c5218a1900ee012c01b89f72566044c504404b9432007e00f893e806f01dc2eb82891432074c521862b01fa022c025400f943218ac51b85db14860924007807703a6139422b80fd006e34bc49f80231831003e0018a370516176c428868d0e26017c07c800f1e960ec4012404b80061914428856300961a3425a84912af652fc94580b324f9012e03b80e5006e24fc2b1839b0bae4f1c851401f803e2eec0258077813a2952025c04b051200de27381050a5a5b1468a91bf0f361e743cc827d034a1b9c38c86d5028a48e408182d505a207547c1967d0272031c01b83550c26185439c87370e761b2c37b825b0db61acc050928904160a4c1918381028e0f946d9404b84920394619401f803a02744f0401d803e007400180af0d1a1a0425a94bf009643b4012404b800612d434680cb0a8d007e004801f03ca275437c82ab2896345200fc00909ce007427a84a5003e073c1998ffb0f361e743cc87890f063cdc86585dd009601dc8c585d10b9a16f490586210c32021410881ef21163dfc2208df4810b18e40ec810d14e501de1f1940303e1012e2ee800909ea139c8a19309034d007e00484a509ea18e4273828903760dd4aa48f7314f1007600f800927b2007403b812b009613d425283752a9214942ee833b0f3e1a8c5fa81bb0811012e55785d90095007e00e801e80ff5244042401f800612d4346807f05be007c1c54085836a449a03fc003096a510400b8024803b007400185b70c860b6422e80d90aa9012e0f2807f13a900760019563010a12d400e92db253a436c0258f2e810b558c042401d800612d4241808b003a524413290c10445012e0018019009e012c042868d096a05246f8828119f502169ec800908c204ac0ef81c9289631b49bd407f8512320a03ec55302da085a03bc6370c72117a03ac06b064901a603480719df201b61728f0880d732fc15e824c80d30af41678ef080cf054cab34065a02e0c32031c0030c8616dc95e82d8808b3a8c16382b71d3e3f9c74e403582fe077a014cf07058e3c62006c0030cce190c0d94001804a077c30d861f011611d4239800d2642128caaa95c11c7a118423f8cfb28f64ab4838821f02c2029c82581bd012209bc000806303ee0112006c00308ea022c311861f0c3600940ef8065001a00d4a3d92ad20e2087c05c80a70176455c82581bd04464abc23f8029204a452c0f080a327de098c88140298002018c1248029086600244e08983126e23044dd4045849200a45ec8936806b000c23a808b08da077c17d8cfb0cc203fc23f810b009a011c1118035107a11848ab957107fe459c211960904de06141f185c904960334034836104fe06746b980450d0610ec5dd826b0bde3c942718308801b000c23984750c3e186c01281df1eca199c99f94190cfe019c67d847f02160134023822304ea455c006406785de51ea032c61f0c3600940ef85bd0366455c10f830480c73d9c0f2805701ca32dc77184f1135d015e2198009135245046194039926e26ec91d89bc805313bc98281331c51009600184b50d1a008419a80cb226a151c2768425004a00a406b8171017206fc01c848b0f4a120c07f8fb7009a011c23684a308460f8c88d826f0b9220f46b9818500d201160228057128a) (ReplayFast.packedGroup 6 0x146c23083c1216601d4240841b08f616f4ab8839b03f2047c6a295f51b8a230ca85893a80eb00341e09157017e045c08586bf06c20b0c1138306809b013400680bf2b92154cb5382271dee53ac044809b0252455c1e0811706c2042a026c07d009a027450a404d801a02fc0268f670396022c0fc89e51f7e005419392ad053501360268075011a027451e408d89ea023203ac0751c02074c046c09d149d01d695083cd013a3ae411c8a3c809b027452b4049859e00be7818f1109863782016cf6d21be01d2006c00d024a001c016804b22ad00b60068123005a03d4003947b01a218940428559001a048c0178125017600b47be800701ea51ec06886250b7a15cc024402d801a048c07a800728f6023406386250ab20034091802f003200b409280b9000e023433f8495018e40a405d80f5046e17aca41804c811b003409180f5005e00b409280bb017240a48e680a7016e08dc2f583cf255e01364618aef1d490036046804d013a003400393dd00a23682047c339011e0962026c00d000e0a24042804d00a302647a5404d800e146ca6e400d80a2001c04681df001a02a40558235079a024c24080a10252020cab895f11c765384026857501a25582006c051011a077c969800703be0fac2408095079604a4041957108d2110c00695f080a3001c04681df013e018c96983eb09021f9c0508d97211638ecaf880510105028e96980a1800e077c1f584810fce3df409480832ae238ecaf8409f811a024c04ac0071f6e120411780a9017a09942348128812702340ef92d2811b012c00340519e9e0af4042400780a2001a03dc30100c303f40904051821a0234028400d80f62eda003c093012a03c404280610b7a035c04f861b000e54f42684007812603c40429263014a018406b80950b7a3d2c84d8579000e38ec13a833506ba003204ac0eb00c1024e05b809f01ae028c046d08b2ae202141438092800f001c04690d720a2025405b810f013e125cb344095811a08cc74a8d68811b001c8288094800f023405f810d013e0284003867f244202d490585a100a2412c84588d7040102d6910827304e2412c845828f11ae4a9c100408da1ae1b3405b810f013e19fc364808c814b030c11540a3816e027c06b8050812b0434028407b800a03242c38e8880a30144030c06101e20212030c00724c6118406183a70b7a0b1c75d4051800e0144030807a80a302dc04f867f01ce043c00380c300a20a1c0428e4b08c101ce1d58461010901463e1805101460eba003c007016e039c04f867f00e60254767808508c20184051822a812b422cab8808501270b3c64280ee80e7001c07385991d6e01cc04a82cf010901ce00380e70b323adc2cd8005021e3a2c13d822b059e0334042844322ae11849a8811322520ffc20d8dff1d7e3b1c66d81a1086239ca003c0071d8e371c0e580f7056653046e381cb1ece119c0528154800f001c845957101260212003c00708be01cca5e823f240a03c405480bd08d20212039c00f09ea2942003c0b5000e47cc75b40079d9202d40038fd7297a01cc76480b5000e001407c85850182040c1a386792b723a8a060c49309ea00244f78a130f621fe46b040739d9202d4003800500e603042c2858902560b5c0028fd71d1613b46398c711fe63a0c14c85c904a202ec2218ebf22f602145a583030be60b3415a84ba8257001c7eb94bc81f3001c7eb94bd001d01ce76480b5000e00147eb8e8b013e02fc07c800f043201ca07cc09f017e03e48b3810386ba1c2475140f9817e13b424c84fb1b3a47341604007a41624c414e81fb000d02d607c80b5241621cc9058103013e18642e741038cfe482c2358611011903e61e6908b087e530207bc1cb236103c607782cf1fce0a1c75b40ef850e0af475740c3858e0adc7544093850e0af41678eaf0a1e3ada03dc287010901ae03d828700d501ee76b82c71db901ae1678ed8808f0a1c1678126805300a4022c287059e3c2a010c4ef09f601da006d07d0089002e042948101260034095802100d6002c02780dd008e16447a59560808f02140498021061a5204006812b00d60374005847f274a415c0278115008e52fc03d80b18b26437c058962080f700842ac80f6808f087441c862105ce03da005c0852902037408a82230906002c2cc85a11eda03c404593ad01764a8403d87a5287a011c0ca841f2be24de45dd81c9133e030a03dc0852902037411185a10b32120c9d680bd01760c3403d8ca300e34a641b0406b810a0c34049948100424124240847d00e201ac006812b00da009c7a5826480d73db48e988330c4a43b405880bb064a404c0fa806a80db0b9c2d44021804204bc049808529020034095802101ba16f406e847f061a013c2b983a50c4a57249454021810a024c824802121ea0f2c8d6802f071e0e0c1c6830d079a03e419280bb044a01aa010c085209201b42408ef8801b012c0428093001a0c3406b94810212040cab5800b08fe415c077962e801b021406b80cf001a040c11194810b7a013c2b9802103165582077c04f016e188407782c305ce1b0c684913b21c5002e11184830896002a097c0cf044504ae04e808501b2025c78d80e5049228ea059c3cf0a1e075a001c0b30005028e0518002824f0ed4001411f82d6000a08cc491000504561bb8002822708a40014111a462))) (q (ReplayFast.packedGroup 6 0x1628b80051ece027400784f100523c6486f82bd1c25001600a80bf01ba145c045801b05be120cabd80ff00ba002c023851f008a08540e5803f20ea0e14945830b000a014a009c51700264a8486183cd004e0074019802909e201f2019c5171aed009e28b800d004e003c6bb804303be004c95083cd2a4a02fc003848108f61ae402994151c7209741cd40278086127c009851725420f3486181c3006613d401b846f0df6149c09d83e31aee009a01bc1df002a021c16040338a2e543401981e5068602744ff40338086145c00992a1079a430ca92803309ea13c422f808b00a634140b9403380863b9a018c0ed030e211a016c013019e00b4003402f835e54aa015c4412252595c01f4023802a012c2a44015801a014406b8031002a004c6bb81b2802b00ac01880150046120a00ac02b01ae005490a8031297e0ea423f9387009e01440188015237600ac23f839b0cfe035c0d995711c9500ae06b8015242a00c4a5f805123760b7c24584851ece078430f847500563f9c0d991570226106c0c7943d005d00ae028804f2835008e06b8015242a00c4a5f8051237619fc027861f08ea11fc01d8081283216ac2ae82232afa3274b0d8032802b014406b8031002a00ac0118f6705be41d41824023802a01f401180370492010201bc67f01ae013c01884fb01160b7c1608325006e42da020c05100623c7a015c0d72542019200ac015005607942eb80d7001e30cc6058ac508ae0102015c1e5002a175c31480d70ce2018400489d5155e074c15584e508ae1f840f6839d0f8e1f144a58a7f0e961e84161836f03c600aa030c0d700c2027451d406183ca19c400a862903a6046c51580e51f51005601180d7002a07946028c37158230bcace8a3d09ca19c431581d31fe9008e02880d7006254d42308069282e06cc2ae82232202591200ac0d7002a12940048bb5149e14dc62882ab0ce2038421980230d8e0cec030401580fa035c3388015176a2a5c5cc84f50c5650ba00ac0d7002a276c0048ab5055613d42728d06802b19c406b8015149e14dc15580e10866008c5e486c6804730549ed84e100450056315867101ae074c37884f51f522d9451882c30556341c26f93db0116054c00a806680d3014406b80312a6a11840d98af719ea03cc543964480cb035c018801321863e1c0598049003900169d2800480c701b4002406180ca001202fc05f000901660bb800480ab0bac0024053aada0012028c0d90009013e0658004808741240024031812e0012016c04f006200b41d380510316004c02980550366010c008802e80ab001406c868080a7001400982c11ec61a0406c81b280a300140099491218206cc06a8750806305fc9b8402d802600c4016404982120084014403583be01fc0844031806211fc00980df082a3d8c6c08035041900c623f801327d24b6c0bf820d0062010c01ac5bd005f14ec163802e8063004c016c5bd0365004e002801301b2014a009c005002604640ef80971e95009e0248f1c8027001418680b701ba035c95081df282a35dc03880b701ba19fc910960300aa12140098482803b0b7c01a82c08027001405f967121be05da006c30d0009001e0028223209201a2002c00d022200b40068031017e0014003861f043e02ec8ab808c800f00b4006800505f200c42cf8060800b0274003807500c200340189057000a014401381df0b0602fc16b849f001e57c400e8073226e01641cd8de703ce08847fc80630912179468d80b1020204140938013064624ca031d137001a001c2408c5d010601bc20b4061804e077c04e95f11c05014601880af0aa200b4042807a805b009c0ef8031001a01440318301277237dc030802c80c7009c0188063015e16840ef800725a61f9c240807901064de40e482072be1018e01381df29b90146013803100a2018c042c0bb004e455c132814080c7077c00385a122ae04a424092d280a300c405d802703be00349db805100c302bc0514051817609947754027804e0034018806300a202148ab806100f6165408f867f21a5021600680bf010a022405d811d036e06fc160808d01c616d47b681b901890236003800d017e0be44198141025211ec2cf408980c201ec2ca85a3028101ee00680bf043d0186030800c80e30e8c04740518062001c013806300a2146c042800d060201c42d081290902034a038c0070a3601c2028c05129b9018e0318339006200340138089088602fc003846908c2455c28d855901b61a04074950b0326120411281f10845018e19c800d004e02fc0468303058a03f45a580e3060201ec76f80850062087c8258063073644bc71d803314d60eaa046c08d006101ee018800d004e01ec0db8301011b166c046407b8062003401380bf00f616442cd94e280f7009c049807b0019024e018808d8b4e0502044c00d017e0d6a038d4151d1a0212016c00d06c2421c1169487276d009e0138031001a55c403895df0782455c1b0824108c1009e006803100a2047c0a0867f05fa02240468093276e4ee4a4380272c7600b2049c1bd21a5023617a85a8811301440a0803100ea169c9ba40759dee0032028c051000d01c61e0915700e101360f2897f25d500c6026856300ea02242de8141079a0f2c05e908b006208c428a40899fce01d402685630b7a050203ac007009a158c00680bf24c6) (q (ReplayFast.packedGroup 5 0xe2000c00d000e02fc31196230002037c00980190022076a00cc001003e004e6bb8006800300ac00680bf000e188cb11800b00023d9c2209127002302b401240018056003405f80070c46588c02180150a8e118490a8000801f010c0058007002a003c01784cf2a56151c8ab400f8086005424184850022003a005c00d000e022c005804300320b7c009820d007a3942009c08b008655ec241801b017e0e1420a928b1e920242005c00d000e001405f810700ee002c00e82c1027602fc08384330686084c07f80268017003405f81071ef2001e00680bf002a002c0458013004600b406e8029000e12040198d0d255a06fca26820c8067005405f80dd000e120401982c08053022c7b68029064900b60028013004601dc219800b0116010c241805d00323efc0358343003b027450940198116010cabd82df002a0072009c00b0026010c01682de8027003405f8015020e03747ba80368017002c015803480170014011802b0016008402b81e48017008c015800b1ece389400982bd1c29004e011802b00163d9c712801300860a1c7144013801a00140118077086602fc00a80dd01f61204009802103ca0d0c02a4013801218ac21982b91ece01dc00990df003237dc0f283431dcd004e78e82cf1e21002e0068005001218ac21982b91ece01dc05f8015009a57c4010800b0026037407d801900622edc11c8f10806302fc02c962e8033127c23786390ce602fc1d890df1fce018c73d844d0b5a4a543c04013872e01347b38015008601249cc811529ca4de2005c00d017e002c02187a50092120c9cc82650032188c2d080bb1bee4a0a005cf1d057a3c02002c51700260014021800b1ece00ac018803f1c5e0a2401d403f8a2e008427881e516e62b147d289ae8077137c28b804d17760dd42ee85df22862eda018c5170086127c1f18f6d006200441c8804d177611bc88a82cf230500c67b680071eda0f8c24f851708a2020ca15804c801700140218031064a3db416092ad0016004c00384811a1900c6005808b000a010c00985170052001c2408031041a00ce9568d0c8063145c00580050086004c0458029000e12042238513037e3432015c0151e9500a62258f6d007d002e28b8f790582145c01380ed0016455c0ad4027864a23340d1400b858200540f540058026145c00a800508a20394005808b05be120cabd802b003b0b04340818726e1002e28b8f6700fa137c27885251c521e6c099809d03a61c644fc8f83139d0016072800d017e004c00280bb013a002a007c0310d01002e007801d05be03fc144800a803b005406e85171ece13c40148e29019e164c096821f1b75) (ReplayFast.packedGroup 3 0x801522cd0006005800d017e00040838f67000a002400380150006003c0088013077205d400b80fb073600646f58e2f00423ffa00cc09d2be1005e7b383ad009a008478882e51e01004e0068007017e0004083846080234724230400f801a02fc0008107002a0042001c005001a02fc000810700ee005406e800b01fe120423e84a10e2e1dfc007800300233d2c0ef400f800e00ac0ba4003875a005405f80dd093e041c7a5804d0062008431c81d9176d0006005800d000e0014021800f0002120c242957b072e0f1c07f802b07d6005c7c4928b004a10cc00484a100be1c7c00186ed00b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36094 : (runProg 6 (evenMask 217) (s36094,get4 s36094 0) p36094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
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
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h28 h30 h52 h56 h64 h76 h84 h86 h90 h96 h100 h106 h107 h110 h117 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u22 := (R u86 Z1076 86)
  have u42 := (R u106 Z2136 106)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u118 := (R u126 (R u117 (R u86 Z2807 86) 117) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36094 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3899,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,(R Z5107 u84 84),Z859,Z859⟩,⟨Z1925,(R Z5717 u107 107),Z1925,Z1925⟩,⟨(R u57 Z2936 57),(R Z7450 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u86 Z285 86),Z4339,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u7 Z1141 7),(R Z5332 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u106 Z2177 106),Z6886,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R Z7630 u52 52),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u12 Z443 12),(R (R Z4620 u107 107) u127 127),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1388,(R (R Z5442 u96 96) u127 127),Z1388,Z1388⟩,⟨Z2420,(R Z7043 u28 28),Z2420,Z2420⟩,⟨Z3505,(R Z7815 u52 52),Z3505,Z3505⟩⟩,⟨⟨Z680,(R Z4983 u96 96),Z680,Z680⟩,⟨Z1680,Z5579,Z1680,Z1680⟩,⟨(R (R Z2612 u118 118) u122 122),Z7204,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4091,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z941 u3 3),(R (R Z5131 u84 84) u100 100),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5745,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z2962 121),Z7474,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z4422 u96 96) u100 100),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1182,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1182,Z1182⟩,⟨Z2247,Z6908,Z2247,Z2247⟩,⟨Z3333,(R Z7736 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4704,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1471 u30 30),(R Z5473 u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2469,Z7077,Z2469,Z2469⟩,⟨Z3570,(R Z7851 u52 52),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z714 7),Z5006,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u106 Z1743 106),(R (R Z5617 u96 96) u107 107),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2649,(R (R Z7255 u28 28) u52 52),Z2649,Z2649⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4162 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5163 u84 84) u107 107),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2012 71),Z5818,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3034 57),(R Z7520 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z334,(R (R Z4480 u100 100) u107 107),Z334,Z334⟩,⟨(R u57 Z1253 57),(R (R Z5384 u90 90) u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2306,Z6941,Z2306,Z2306⟩,⟨Z3385,(R Z7759 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z620,(R Z4937 u90 90),Z620,Z620⟩,⟨Z1556,(R (R Z5509 u96 96) u100 100),Z1556,Z1556⟩,⟨Z2500,(R Z7133 u28 28),Z2500,Z2500⟩,Z3614⟩,⟨⟨(R u71 Z751 71),(R Z5041 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1788 u3 3),(R (R Z5642 u96 96) u127 127),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z7290 u52 52),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,Z3829⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),(R Z4272 u90 90),(R u12 (R u4 Z161 4) 12),(R u12 (R u4 Z161 4) 12)⟩,⟨(R u86 Z1108 86),(R (R Z5192 u84 84) u127 127),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R (R Z2077 u100 100) u120 120),Z6145,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3115,(R Z7589 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z370 71),Z4527,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1364 u28 28),(R Z5418 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2356 62),Z7003,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3447,(R Z7789 u52 52),Z3447,Z3447⟩⟩,⟨⟨Z650,Z4958,Z650,Z650⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5533 u107 107),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7168 u52 52),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3653⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R (R Z5087 u84 84) u90 90) u127 127),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R Z1839 u52 52),(R (R (R Z5679 u100 100) u107 107) u127 127),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u56 Z2833 56),(R Z7381 u52 52),(R u56 Z2833 56),(R u56 Z2833 56)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3939 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z884,(R (R Z5114 u84 84) u127 127),Z884,Z884⟩,⟨Z1936,(R Z5723 u107 107),Z1936,Z1936⟩,⟨(R u57 Z2940 57),Z7457,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4371 u96 96),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u7 Z1148 7),(R Z5338 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6890,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R Z3234 u64 64),(R Z7690 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u106 Z484 106),Z4628,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1392,(R Z5447 u100 100),Z1392,Z1392⟩,⟨Z2431,Z7049,Z2431,Z2431⟩,⟨Z3517,(R Z7825 u52 52),Z3517,Z3517⟩⟩,⟨⟨Z689,(R Z4989 u96 96),Z689,Z689⟩,⟨(R u65 Z1695 65),(R (R (R Z5589 u96 96) u100 100) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2633,Z7216,Z2633,Z2633⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4114,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z956,(R (R (R Z5137 u84 84) u100 100) u127 127),Z956,Z956⟩,⟨(R u7 Z1981 7),(R Z5791 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7483,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4435 u96 96) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1199,(R (R Z5358 u90 90) u100 100),Z1199,Z1199⟩,⟨(R u12 Z2251 12),Z6914,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3341,(R Z7741 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z4905 u84 84) u90 90),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1487,Z5481,Z1487,Z1487⟩,⟨(R Z2478 u64 64),Z7088,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3579⟩,⟨⟨(R u7 Z722 7),(R Z5022 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u106 Z1756 106),(R (R (R Z5624 u96 96) u107 107) u127 127),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2659,Z7268,Z2659,Z2659⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4182 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u86 Z1051 86),(R Z5167 u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u71 Z2019 71),Z5826,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7547,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4492 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1279 121),(R Z5391 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2319,(R Z6972 u28 28),Z2319,Z2319⟩,⟨Z3424,(R (R Z7764 u28 28) u52 52),Z3424,Z3424⟩⟩,⟨⟨Z626,(R Z4941 u90 90),Z626,Z626⟩,⟨Z1562,(R Z5515 u96 96),Z1562,Z1562⟩,⟨(R Z2506 u110 110),Z7145,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3618⟩,⟨⟨(R u12 Z771 12),(R Z5056 u127 127),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1814 u100 100),(R (R Z5654 u100 100) u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u117 Z2761 117),Z7302,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4284 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u86 Z1116 86),(R Z5316 u90 90),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R (R Z2081 u100 100) u120 120),Z6215,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R Z3119 u122 122),(R Z7593 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u1 Z398 1),Z4547,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1372,Z5423,Z1372,Z1372⟩,⟨(R u62 Z2368 62),Z7018,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3454,(R Z7796 u52 52),Z3454,Z3454⟩⟩,⟨⟨Z654,(R Z4965 u127 127),Z654,Z654⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5540,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2581 u52 52),Z7179,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3663⟩,⟨⟨(R u1 Z817 1),(R Z5091 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1894 u53 53),(R Z5685 u100 100),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2864 117),Z7407,(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4063,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5119 u84 84) u96 96),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1949,Z5727,Z1949,Z1949⟩,⟨(R u57 Z2945 57),Z7463,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z295,(R Z4386 u107 107),Z295,Z295⟩,⟨(R u71 Z1163 71),(R (R (R Z5343 u90 90) u96 96) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2198,Z6894,Z2198,Z2198⟩,⟨Z3317,Z7708,Z3317,Z3317⟩⟩,⟨⟨(R u12 Z497 12),(R Z4647 u127 127),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5453 u100 100) u127 127),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R Z2451 u127 127),Z7063,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3524,(R Z7830 u52 52),Z3524,Z3524⟩⟩,⟨⟨(R Z701 u110 110),(R Z4994 u100 100),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1703 65),(R (R Z5593 u96 96) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2640,Z7241,Z2640,Z2640⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4128 u84 84) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z966 u84 84),(R Z5142 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1990 7),(R Z5800 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),(R Z7488 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4447 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1203 u22 22),(R Z5365 u90 90),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u12 Z2261 12),Z6923,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3372,(R Z7745 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u12 (R u4 Z555 4) 12),(R Z4910 u84 84),(R u12 (R u4 Z555 4) 12),(R u12 (R u4 Z555 4) 12)⟩,⟨(R Z1497 u125 125),(R Z5487 u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2486,Z7102,Z2486,Z2486⟩,Z3594⟩,⟨⟨(R u71 Z736 71),Z5029,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1765,(R Z5630 u96 96),Z1765,Z1765⟩,⟨Z2663,Z7274,Z2663,Z2663⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4188 u84 84) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5173 u84 84),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2030,(R Z5842 u127 127),Z2030,Z2030⟩,⟨(R (R Z3094 u28 28) u64 64),Z7561,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4506 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5397 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2336,Z6978,Z2336,Z2336⟩,⟨Z3430,Z7769,Z3430,Z3430⟩⟩,⟨⟨Z632,(R Z4946 u90 90),Z632,Z632⟩,⟨Z1571,(R Z5521 u100 100),Z1571,Z1571⟩,⟨(R u121 Z2535 121),Z7154,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3635⟩,⟨⟨(R u12 Z775 12),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1819,(R Z5658 u100 100),Z1819,Z1819⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7338,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4308 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u86 Z1126 86) u118 118),(R Z5321 u90 90),(R (R u86 Z1126 86) u118 118),(R (R u86 Z1126 86) u118 118)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6553 u28 28),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7603 u52 52),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4591 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1376,Z5429,Z1376,Z1376⟩,⟨Z2404,(R Z7025 u52 52),Z2404,Z2404⟩,⟨Z3469,(R Z7801 u52 52),Z3469,Z3469⟩⟩,⟨⟨Z663,Z4971,Z663,Z663⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5557 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2586 u52 52),(R Z7192 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3672⟩,⟨⟨(R u65 Z843 65),(R Z5096 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1900 117),(R Z5691 u100 100),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u56 Z2888 56),(R Z7421 u52 52),(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4075 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,(R (R (R Z5126 u84 84) u96 96) u127 127),Z926,Z926⟩,⟨Z1957,(R Z5737 u127 127),Z1957,Z1957⟩,⟨(R u121 Z2955 121),Z7469,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4415,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1171 71),(R (R Z5347 u90 90) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2207,Z6898,Z2207,Z2207⟩,⟨Z3322,Z7723,Z3322,Z3322⟩⟩,⟨⟨Z512,(R Z4671 u127 127),Z512,Z512⟩,⟨Z1447,Z5458,Z1447,Z1447⟩,⟨Z2456,Z7071,Z2456,Z2456⟩,⟨Z3564,Z7843,Z3564,Z3564⟩⟩,⟨⟨Z705,(R Z5000 u100 100),Z705,Z705⟩,⟨Z1715,(R Z5602 u96 96),Z1715,Z1715⟩,⟨Z2645,(R Z7250 u28 28),Z2645,Z2645⟩,Z3758⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4144 u84 84) u100 100),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z971,(R (R Z5157 u84 84) u107 107),Z971,Z971⟩,⟨(R u7 Z1996 7),(R Z5809 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3030 57),(R Z7499 u52 52),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4466 u96 96) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1242 57),(R Z5371 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,Z6929,Z2295,Z2295⟩,⟨Z3378,(R Z7751 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4915 u84 84),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u126 (R u86 Z1546 86) 126),(R Z5498 u127 127),(R u126 (R u86 Z1546 86) 126),(R u126 (R u86 Z1546 86) 126)⟩,⟨Z2490,Z7124,Z2490,Z2490⟩,Z3609⟩,⟨⟨(R u71 Z745 71),(R Z5035 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1771,(R Z5636 u96 96),Z1771,Z1771⟩,⟨(R (R Z2713 u100 100) u120 120),Z7284,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z3824⟩⟩,⟨⟨⟨(R u12 (R u4 Z155 4) 12),(R (R Z4266 u90 90) u100 100),(R u12 (R u4 Z155 4) 12),(R u12 (R u4 Z155 4) 12)⟩,⟨(R u86 Z1103 86),(R Z5181 u84 84),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u56 Z2047 56),(R Z5868 u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3104,Z7581,Z3104,Z3104⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4512 u100 100) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1355,(R Z5406 u90 90),Z1355,Z1355⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6996 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3441,Z7778,Z3441,Z3441⟩⟩,⟨⟨Z644,Z4952,Z644,Z644⟩,⟨Z1591,(R Z5526 u100 100),Z1591,Z1591⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7163,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3645⟩,⟨⟨Z799,(R (R Z5081 u84 84) u90 90),Z799,Z799⟩,⟨(R u4 Z1827 4),(R (R Z5673 u100 100) u107 107),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7358 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3861⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z4319 u96 96),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u7 Z1132 7),(R (R Z5327 u90 90) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),Z6677,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z3182 62),Z7623,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4614 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1381,(R Z5435 u96 96),Z1381,Z1381⟩,⟨Z2412,Z7035,Z2412,Z2412⟩,⟨Z3498,(R Z7810 u52 52),Z3498,Z3498⟩⟩,⟨⟨(R Z676 u30 30),(R Z4978 u127 127),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u1 Z1668 1),(R Z5565 u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2602,Z7198,Z2602,Z2602⟩,Z3690⟩,⟨⟨(R u65 Z851 65),(R (R Z5102 u84 84) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1911 117),(R (R Z5697 u100 100) u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R Z7445 u28 28),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3903 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,(R Z5108 u84 84),Z864,Z864⟩,⟨Z1928,(R Z5718 u107 107),Z1928,Z1928⟩,⟨(R u57 Z2937 57),(R (R Z7451 u28 28) u52 52),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u86 Z287 86),Z4343,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u7 Z1143 7),(R Z5333 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6887,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3231,(R Z7648 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z446,Z4623,Z446,Z446⟩,⟨Z1389,(R Z5443 u100 100),Z1389,Z1389⟩,⟨Z2423,Z7045,Z2423,Z2423⟩,⟨Z3506,(R Z7821 u52 52),Z3506,Z3506⟩⟩,⟨⟨Z681,(R Z4984 u96 96),Z681,Z681⟩,⟨(R u65 Z1689 65),(R Z5580 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,(R Z7205 u28 28),Z2613,Z2613⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4092,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z942 u3 3),(R (R Z5132 u84 84) u100 100),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5746 u127 127),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u121 Z2963 121),Z7479,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4424 u96 96) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1187,(R (R Z5355 u90 90) u100 100),Z1187,Z1187⟩,⟨Z2248,Z6910,Z2248,Z2248⟩,⟨Z3335,(R Z7737 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4706 u127 127),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1472 u30 30),(R Z5475 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2472,Z7078,Z2472,Z2472⟩,Z3572⟩,⟨⟨(R u7 Z716 7),Z5007,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1744,(R (R Z5618 u96 96) u107 107),Z1744,Z1744⟩,⟨Z2655,Z7261,Z2655,Z2655⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4164 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,(R (R (R Z5164 u84 84) u107 107) u127 127),Z1023,Z1023⟩,⟨(R u71 Z2013 71),Z5821,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3046 121),(R Z7522 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4486 u100 100),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u121 Z1274 121),(R (R Z5388 u90 90) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2310,Z6942,Z2310,Z2310⟩,⟨Z3386,(R Z7760 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z621,(R Z4938 u90 90),Z621,Z621⟩,⟨Z1557,(R Z5510 u96 96),Z1557,Z1557⟩,⟨(R Z2501 u110 110),(R Z7134 u28 28),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3615⟩,⟨⟨Z758,Z5045,Z758,Z758⟩,⟨(R Z1790 u3 3),(R Z5645 u96 96),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z7295,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R (R Z4278 u90 90) u107 107),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u86 Z1110 86),(R Z5313 u90 90),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2078 u100 100),Z6149,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3116,(R Z7590 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R Z386 u68 68),Z4531,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R Z1365 u28 28),(R Z5419 u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2358 62),Z7006,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3449,Z7791,Z3449,Z3449⟩⟩,⟨⟨Z651,Z4959,Z651,Z651⟩,⟨(R (R Z1604 u96 96) u127 127),Z5534,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2560,(R Z7170 u52 52),Z2560,Z2560⟩,Z3654⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5088 u84 84),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1871,(R Z5680 u100 100),Z1871,Z1871⟩,⟨(R u56 Z2834 56),(R Z7390 u52 52),(R u56 Z2834 56),(R u56 Z2834 56)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3971 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z887 u22 22),(R (R (R Z5115 u84 84) u96 96) u100 100),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1937,(R (R Z5724 u107 107) u127 127),Z1937,Z1937⟩,⟨(R u57 Z2941 57),Z7458,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z291,(R Z4374 u100 100),Z291,Z291⟩,⟨(R u7 Z1149 7),(R (R Z5339 u90 90) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z6891 u28 28),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨(R Z3235 u64 64),(R Z7693 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4643,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1393,(R Z5448 u100 100),Z1393,Z1393⟩,⟨(R (R Z2448 u107 107) u127 127),Z7050,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3519,Z7827,Z3519,Z3519⟩⟩,⟨⟨Z690,(R (R Z4990 u96 96) u127 127),Z690,Z690⟩,⟨(R u65 Z1698 65),(R (R Z5590 u96 96) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2634 u52 52),(R Z7217 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4115,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z958,(R (R Z5139 u84 84) u107 107),Z958,Z958⟩,⟨(R u7 Z1984 7),(R Z5794 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7484 u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4439 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u56 Z1200 56),(R (R Z5361 u90 90) u100 100),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u12 Z2252 12),Z6916,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3351,(R Z7742 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u12 (R u4 Z548 4) 12),(R Z4907 u84 84),(R u12 (R u4 Z548 4) 12),(R u12 (R u4 Z548 4) 12)⟩,⟨Z1490,Z5482,Z1490,Z1490⟩,⟨(R Z2479 u64 64),Z7090,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3589⟩,⟨⟨(R u7 Z723 7),(R Z5023 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1757,(R Z5625 u96 96),Z1757,Z1757⟩,⟨Z2660,Z7269,Z2660,Z2660⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4183 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z5170 u84 84),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u71 Z2021 71),(R Z5827 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3071,Z7548,Z3071,Z3071⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4494 u100 100),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u121 Z1280 121),(R Z5392 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2320,Z6973,Z2320,Z2320⟩,⟨Z3425,(R Z7765 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z628,(R (R Z4943 u90 90) u107 107),Z628,Z628⟩,⟨Z1563,(R Z5516 u96 96),Z1563,Z1563⟩,⟨Z2507,Z7147,Z2507,Z2507⟩,Z3619⟩,⟨⟨Z772,(R (R Z5073 u84 84) u90 90),Z772,Z772⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5655 u100 100),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u117 Z2764 117),Z7303,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4288 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u86 Z1119 86),(R (R Z5318 u90 90) u107 107),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R (R Z2082 u100 100) u120 120),Z6325,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R Z3120 u122 122),(R Z7594 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u65 Z415 65),Z4548,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1373,Z5424,Z1373,Z1373⟩,⟨(R Z2370 u42 42),Z7019,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3455,Z7798,Z3455,Z3455⟩⟩,⟨⟨Z656,(R Z4966 u96 96),Z656,Z656⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5541 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2582 u52 52),Z7184,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3665⟩,⟨⟨(R u1 Z823 1),(R (R Z5093 u84 84) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1895 u53 53),(R (R Z5686 u100 100) u127 127),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7409 u52 52),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4064,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z917,(R (R Z5120 u84 84) u96 96),Z917,Z917⟩,⟨Z1950,Z5730,Z1950,Z1950⟩,⟨(R u57 Z2946 57),Z7464,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4387 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1165 71),(R (R Z5344 u90 90) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2200,Z6895,Z2200,Z2200⟩,⟨Z3318,Z7713,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z499 12),Z4651,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5455 u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7064,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3545,(R Z7835 u52 52),Z3545,Z3545⟩⟩,⟨⟨(R Z702 u110 110),(R Z4995 u100 100),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1704 65),(R (R Z5596 u96 96) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2642,Z7244,Z2642,Z2642⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4131 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z967 u84 84),(R Z5143 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1992 7),(R (R Z5801 u107 107) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3021 57),(R Z7491 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4462 u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5366 u90 90),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R u12 Z2262 12),Z6926,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3373,(R (R Z7746 u28 28) u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u12 (R u4 Z557 4) 12),(R (R Z4912 u84 84) u107 107),(R u12 (R u4 Z557 4) 12),(R u12 (R u4 Z557 4) 12)⟩,⟨(R Z1498 u125 125),(R Z5493 u127 127),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2487,Z7103,Z2487,Z2487⟩,Z3595⟩,⟨⟨(R u71 Z739 71),Z5030,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1767,(R (R Z5631 u96 96) u127 127),Z1767,Z1767⟩,⟨Z2664,Z7275,Z2664,Z2664⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4255 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1062 117),(R Z5176 u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u56 Z2036 56),(R Z5852 u127 127),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7564 u52 52),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4507 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1312 u28 28),(R Z5398 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2339,Z6979,Z2339,Z2339⟩,⟨Z3433,Z7771,Z3433,Z3433⟩⟩,⟨⟨Z635,(R Z4947 u90 90),Z635,Z635⟩,⟨Z1574,(R (R Z5523 u100 100) u107 107),Z1574,Z1574⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7155,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3641⟩,⟨⟨(R u12 Z777 12),(R (R Z5077 u84 84) u90 90),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u4 Z1822 4),(R Z5661 u100 100),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7340,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4310 u90 90) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u86 Z1127 86) u118 118),(R Z5322 u90 90),(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6555 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7608,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4594 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1377,(R Z5430 u127 127),Z1377,Z1377⟩,⟨Z2406,Z7026,Z2406,Z2406⟩,⟨Z3472,(R Z7806 u52 52),Z3472,Z3472⟩⟩,⟨⟨Z665,Z4973,Z665,Z665⟩,⟨Z1659,(R (R Z5558 u107 107) u127 127),Z1659,Z1659⟩,⟨Z2589,Z7193,Z2589,Z2589⟩,Z3675⟩,⟨⟨(R u65 Z845 65),(R Z5097 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1902,(R (R Z5692 u100 100) u127 127),Z1902,Z1902⟩,⟨(R u56 Z2894 56),Z7440,(R u56 Z2894 56),(R u56 Z2894 56)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4079,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z932,(R (R Z5127 u84 84) u100 100),Z932,Z932⟩,⟨Z1963,Z5738,Z1963,Z1963⟩,⟨(R u121 Z2956 121),Z7470,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4416,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1172 71),(R (R Z5350 u90 90) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2210,(R Z6899 u52 52),Z2210,Z2210⟩,⟨Z3325,Z7727,Z3325,Z3325⟩⟩,⟨⟨(R Z519 u3 3),Z4687,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1461,Z5459,Z1461,Z1461⟩,⟨Z2459,(R Z7072 u28 28),Z2459,Z2459⟩,⟨Z3566,(R Z7844 u52 52),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5001 u100 100) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1724,(R Z5603 u96 96),Z1724,Z1724⟩,⟨Z2646,(R Z7252 u28 28),Z2646,Z2646⟩,Z3759⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4146 u84 84),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z5158 u84 84) u107 107),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u7 Z1997 7),(R (R Z5810 u107 107) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3031 57),(R Z7512 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4467 u96 96) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1244 57),(R (R Z5372 u90 90) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2297,Z6931,Z2297,Z2297⟩,⟨Z3380,(R (R Z7752 u28 28) u52 52),Z3380,Z3380⟩⟩,⟨⟨Z599,(R Z4916 u84 84),Z599,Z599⟩,⟨Z1553,Z5501,Z1553,Z1553⟩,⟨Z2497,(R Z7128 u28 28),Z2497,Z2497⟩,Z3610⟩,⟨⟨(R u71 Z746 71),Z5036,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1773,(R (R Z5637 u96 96) u127 127),Z1773,Z1773⟩,⟨(R (R Z2714 u84 84) u120 120),Z7287,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3826⟩⟩,⟨⟨⟨(R u12 (R u4 Z156 4) 12),(R (R Z4267 u90 90) u100 100),(R u12 (R u4 Z156 4) 12),(R u12 (R u4 Z156 4) 12)⟩,⟨(R u86 Z1104 86),(R (R Z5182 u84 84) u127 127),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2052,Z6041,Z2052,Z2052⟩,⟨Z3105,Z7584,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z364 71),(R Z4518 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1358,(R (R Z5407 u90 90) u127 127),Z1358,Z1358⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6997 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3443,(R Z7780 u52 52),Z3443,Z3443⟩⟩,⟨⟨Z646,(R Z4953 u96 96),Z646,Z646⟩,⟨(R Z1600 u96 96),(R Z5527 u100 100),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u121 Z2547 121),Z7164,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3647⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z5082 u84 84) u90 90),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u4 Z1831 4),(R (R Z5674 u100 100) u107 107),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u62 Z2789 62),Z7365,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3862⟩⟩,⟨⟨⟨Z269,(R Z4322 u100 100),Z269,Z269⟩,⟨(R u7 Z1135 7),(R (R Z5328 u90 90) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u106 Z2164 106),Z6679,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u62 Z3191 62),(R Z7625 u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4615 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1384,(R Z5437 u96 96),Z1384,Z1384⟩,⟨Z2413,Z7038,Z2413,Z2413⟩,⟨Z3500,Z7812,Z3500,Z3500⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4979 u96 96) u100 100),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u1 Z1672 1),Z5570,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7199,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3691⟩,⟨⟨(R u65 Z853 65),(R (R Z5103 u84 84) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u117 Z1914 117),(R Z5700 u100 100),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z7446 u28 28),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3919,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z873,(R Z5109 u84 84),Z873,Z873⟩,⟨Z1931,(R Z5719 u107 107),Z1931,Z1931⟩,⟨(R u57 Z2938 57),(R Z7452 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z288,Z4363,Z288,Z288⟩,⟨(R u7 Z1145 7),(R Z5334 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6888,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R Z3232 u64 64),(R (R Z7650 u28 28) u52 52),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u12 Z452 12),Z4624,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1390,(R (R Z5445 u100 100) u107 107),Z1390,Z1390⟩,⟨Z2425,Z7046,Z2425,Z2425⟩,⟨Z3509,Z7823,Z3509,Z3509⟩⟩,⟨⟨Z683,(R Z4985 u96 96),Z683,Z683⟩,⟨(R u65 Z1692 65),(R Z5586 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2629,Z7208,Z2629,Z2629⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4095,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z943 u3 3),(R (R Z5133 u84 84) u100 100),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5752 u127 127),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7480,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4427 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u56 Z1189 56),(R (R Z5356 u90 90) u100 100),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u12 Z2249 12),Z6911,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3337,(R (R Z7739 u28 28) u52 52),Z3337,Z3337⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4731 u127 127),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1475,(R Z5479 u107 107),Z1475,Z1475⟩,⟨(R Z2475 u64 64),Z7079,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3574⟩,⟨⟨(R u7 Z719 7),Z5010,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u106 Z1746 106),(R (R Z5619 u96 96) u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2656,Z7265,Z2656,Z2656⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4171 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1044 u22 22),(R Z5165 u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u71 Z2016 71),(R Z5822 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3048 121),(R Z7527 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4488 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2316,(R Z6961 u28 28),Z2316,Z2316⟩,⟨Z3388,(R (R Z7761 u28 28) u52 52),Z3388,Z3388⟩⟩,⟨⟨Z623,(R (R Z4939 u90 90) u96 96),Z623,Z623⟩,⟨Z1559,(R (R Z5512 u96 96) u107 107),Z1559,Z1559⟩,⟨(R Z2502 u110 110),(R (R Z7135 u28 28) u52 52),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3616⟩,⟨⟨(R u12 Z764 12),(R Z5046 u127 127),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R Z1791 u3 3),(R (R Z5646 u96 96) u127 127),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u117 Z2757 117),(R Z7297 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3831⟩⟩,⟨⟨⟨Z194,(R (R Z4279 u90 90) u107 107),Z194,Z194⟩,⟨(R u86 Z1113 86),(R (R Z5314 u90 90) u96 96),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R (R Z2079 u100 100) u120 120),Z6151,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3117,(R Z7591 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z387,Z4532,Z387,Z387⟩,⟨Z1368,Z5420,Z1368,Z1368⟩,⟨(R u62 Z2362 62),Z7013,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3451,(R Z7792 u52 52),Z3451,Z3451⟩⟩,⟨⟨Z652,Z4960,Z652,Z652⟩,⟨(R Z1605 u127 127),Z5536,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2566,Z7173,Z2566,Z2566⟩,Z3656⟩,⟨⟨Z811,(R (R Z5089 u84 84) u96 96),Z811,Z811⟩,⟨Z1873,(R Z5681 u100 100),Z1873,Z1873⟩,⟨(R Z2851 u53 53),(R Z7393 u52 52),(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4051 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u86 Z897 86),(R (R Z5116 u84 84) u96 96),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1945,Z5725,Z1945,Z1945⟩,⟨(R u57 Z2942 57),(R Z7459 u52 52),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4375 u100 100),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u71 Z1158 71),(R (R (R Z5340 u90 90) u96 96) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2194,Z6892,Z2194,Z2194⟩,⟨(R u126 Z3302 126),(R (R Z7695 u28 28) u52 52),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z493,Z4644,Z493,Z493⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R Z5449 u100 100),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R Z2449 u107 107),(R Z7051 u52 52),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3521,(R Z7828 u52 52),Z3521,Z3521⟩⟩,⟨⟨Z692,(R Z4991 u100 100),Z692,Z692⟩,⟨(R u65 Z1700 65),(R (R Z5591 u96 96) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2635 u52 52),Z7220,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4118 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z961,(R Z5140 u84 84),Z961,Z961⟩,⟨(R u7 Z1986 7),(R (R Z5795 u107 107) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,Z7485,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z324 71),(R Z4440 u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u56 Z1201 56),(R (R (R Z5362 u90 90) u100 100) u127 127),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2259,Z6920,Z2259,Z2259⟩,⟨Z3352,(R Z7743 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u12 (R u4 Z551 4) 12),(R (R Z4908 u84 84) u96 96),(R u12 (R u4 Z551 4) 12),(R u12 (R u4 Z551 4) 12)⟩,⟨(R Z1495 u125 125),Z5483,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2480 u64 64),(R Z7097 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3591⟩,⟨⟨(R u7 Z725 7),(R Z5027 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u106 Z1758 106),(R Z5626 u96 96),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2661,(R Z7270 u52 52),Z2661,Z2661⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4184 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1054 86),(R (R Z5171 u84 84) u127 127),(R u86 Z1054 86),(R u86 Z1054 86)⟩,⟨(R u71 Z2022 71),Z5830,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7557,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4495 u100 100),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R Z1282 u90 90),(R Z5395 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2321,Z6975,Z2321,Z2321⟩,⟨Z3427,(R (R Z7766 u28 28) u52 52),Z3427,Z3427⟩⟩,⟨⟨Z629,(R Z4944 u90 90),Z629,Z629⟩,⟨Z1564,(R Z5519 u96 96),Z1564,Z1564⟩,⟨(R u57 Z2509 57),Z7152,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3620⟩,⟨⟨Z773,(R (R Z5074 u84 84) u90 90),Z773,Z773⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5656 u100 100),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7322 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4291 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u86 Z1124 86) u118 118),(R Z5319 u90 90),(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩,⟨Z2083,Z6329,Z2083,Z2083⟩,⟨(R Z3121 u122 122),(R (R Z7595 u28 28) u52 52),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4551 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1374,Z5425,Z1374,Z1374⟩,⟨Z2401,Z7021,Z2401,Z2401⟩,⟨Z3456,Z7799,Z3456,Z3456⟩⟩,⟨⟨Z657,(R Z4967 u100 100),Z657,Z657⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5551 u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2584 u52 52),Z7188,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3670⟩,⟨⟨(R u1 Z828 1),(R Z5094 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1897 u53 53),(R Z5687 u100 100),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u56 Z2881 56),(R Z7413 u28 28),(R u56 Z2881 56),(R u56 Z2881 56)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4067,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z919,(R (R Z5121 u84 84) u96 96),Z919,Z919⟩,⟨Z1951,Z5732,Z1951,Z1951⟩,⟨(R u57 Z2947 57),Z7465,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4391,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),(R (R Z5345 u90 90) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2204,Z6896,Z2204,Z2204⟩,⟨Z3319,Z7714,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z500 12),Z4667,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5456,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7068,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3548,(R Z7838 u52 52),Z3548,Z3548⟩⟩,⟨⟨(R Z703 u110 110),(R Z4996 u100 100),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1706,(R (R (R Z5597 u96 96) u100 100) u127 127),Z1706,Z1706⟩,⟨Z2643,(R Z7248 u28 28),Z2643,Z2643⟩,Z3754⟩⟩,⟨⟨⟨Z35,(R Z4135 u84 84),Z35,Z35⟩,⟨(R Z968 u84 84),(R Z5146 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1993 7),(R Z5805 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),Z7494,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4463 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,(R Z5367 u90 90),Z1235,Z1235⟩,⟨(R u106 Z2280 106),Z6927,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3375,(R Z7749 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u12 (R u4 Z561 4) 12),(R Z4913 u84 84),(R u12 (R u4 Z561 4) 12),(R u12 (R u4 Z561 4) 12)⟩,⟨(R u126 (R u86 Z1535 86) 126),Z5494,(R u126 (R u86 Z1535 86) 126),(R u126 (R u86 Z1535 86) 126)⟩,⟨Z2488,Z7121,Z2488,Z2488⟩,Z3596⟩,⟨⟨(R u71 Z740 71),Z5031,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1768,(R Z5632 u96 96),Z1768,Z1768⟩,⟨Z2665,(R Z7276 u52 52),Z2665,Z2665⟩,Z3822⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4259 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1064 117),(R (R Z5177 u84 84) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u56 Z2042 56),Z5855,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3102,(R Z7568 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u7 Z344 7),(R Z4508 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5401 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6981,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3434,Z7772,Z3434,Z3434⟩⟩,⟨⟨Z638,(R Z4950 u90 90),Z638,Z638⟩,⟨Z1579,(R Z5524 u100 100),Z1579,Z1579⟩,⟨(R u121 Z2541 121),(R Z7156 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3642⟩,⟨⟨Z782,(R (R (R Z5079 u84 84) u90 90) u107 107),Z782,Z782⟩,⟨Z1823,(R (R Z5662 u100 100) u127 127),Z1823,Z1823⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7354 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4311 u90 90) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u86 Z1128 86) u118 118),(R Z5325 u90 90),(R (R u86 Z1128 86) u118 118),(R (R u86 Z1128 86) u118 118)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z6563 u28 28) u52 52),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7613,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4595 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1378,(R (R Z5431 u96 96) u100 100),Z1378,Z1378⟩,⟨Z2407,Z7031,Z2407,Z2407⟩,⟨Z3489,Z7808,Z3489,Z3489⟩⟩,⟨⟨(R Z673 u30 30),Z4974,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u1 Z1663 1),Z5560,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2590,Z7195,Z2590,Z2590⟩,Z3677⟩,⟨⟨(R u65 Z847 65),(R Z5100 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u117 Z1903 117),(R Z5693 u100 100),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z7442 u52 52),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4086 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z938 u3 3),(R (R (R Z5129 u84 84) u100 100) u107 107),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5741,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u121 Z2957 121),Z7471,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4418 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5351 u90 90) u96 96) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2212,Z6900,Z2212,Z2212⟩,⟨Z3326,(R Z7733 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z531,Z4688,Z531,Z531⟩,⟨(R Z1469 u30 30),Z5462,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2461,Z7074,Z2461,Z2461⟩,⟨Z3568,(R Z7846 u52 52),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z710 7),Z5004,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1734 u42 42),(R Z5606 u96 96),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2647,(R Z7253 u28 28),Z2647,Z2647⟩,Z3760⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4154 u84 84) u107 107),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z5159 u84 84) u107 107),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u71 Z2007 71),(R (R Z5816 u107 107) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3032 57),Z7515,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4478 u100 100) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1245 57),(R (R Z5382 u90 90) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2299,Z6934,Z2299,Z2299⟩,⟨Z3382,(R Z7754 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z609,(R Z4919 u84 84),Z609,Z609⟩,⟨Z1554,(R Z5502 u127 127),Z1554,Z1554⟩,⟨Z2498,(R Z7130 u28 28),Z2498,Z2498⟩,Z3611⟩,⟨⟨(R u71 Z748 71),Z5037,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1779,(R Z5638 u96 96),Z1779,Z1779⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z7288 u52 52),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,Z3827⟩⟩,⟨⟨⟨(R u12 (R u4 Z158 4) 12),(R (R Z4268 u90 90) u100 100),(R u12 (R u4 Z158 4) 12),(R u12 (R u4 Z158 4) 12)⟩,⟨(R u86 Z1105 86),(R Z5185 u84 84),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2058,Z6043,Z2058,Z2058⟩,⟨Z3106,(R Z7586 u52 52),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z368 71),(R Z4519 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1361,(R Z5410 u90 90),Z1361,Z1361⟩,⟨(R Z2347 u125 125),(R (R Z6999 u28 28) u52 52),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3445,Z7787,Z3445,Z3445⟩⟩,⟨⟨Z647,(R Z4954 u100 100),Z647,Z647⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5530 u100 100),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u121 Z2548 121),(R Z7165 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3649⟩,⟨⟨(R Z806 u76 76),(R (R Z5083 u84 84) u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u4 Z1833 4),(R (R Z5675 u100 100) u107 107),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2825,Z7369,Z2825,Z2825⟩,Z3863⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z4324 u100 100),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u7 Z1137 7),(R Z5329 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u106 Z2166 106),Z6884,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7627,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z436,(R (R Z4618 u107 107) u127 127),Z436,Z436⟩,⟨Z1385,(R Z5438 u96 96),Z1385,Z1385⟩,⟨Z2415,Z7040,Z2415,Z2415⟩,⟨Z3501,(R Z7813 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R Z678 u30 30),(R Z4980 u96 96),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u1 Z1674 1),Z5575,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7200 u52 52),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3696⟩,⟨⟨(R u65 Z854 65),(R Z5104 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1919,(R (R Z5701 u100 100) u127 127),Z1919,Z1919⟩,⟨(R u57 Z2933 57),(R Z7448 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3927 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z879,(R Z5113 u84 84),Z879,Z879⟩,⟨Z1935,(R Z5720 u107 107),Z1935,Z1935⟩,⟨(R u57 Z2939 57),Z7456,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u86 Z289 86),(R Z4366 u127 127),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u7 Z1146 7),(R Z5335 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6889,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R Z3233 u64 64),(R Z7688 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u106 Z473 106),Z4627,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1391,(R Z5446 u100 100),Z1391,Z1391⟩,⟨Z2429,Z7048,Z2429,Z2429⟩,⟨Z3512,Z7824,Z3512,Z3512⟩⟩,⟨⟨Z684,(R Z4986 u96 96),Z684,Z684⟩,⟨(R u65 Z1694 65),(R (R Z5587 u96 96) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,Z7211,Z2632,Z2632⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4099,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z954,(R (R Z5136 u84 84) u100 100),Z954,Z954⟩,⟨Z1977,(R Z5790 u107 107),Z1977,Z1977⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7481 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4434 u96 96) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u56 Z1191 56),(R (R Z5357 u90 90) u100 100),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2250,Z6913,Z2250,Z2250⟩,⟨Z3339,(R Z7740 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z545 u107 107),(R Z4732 u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1485,(R (R Z5480 u107 107) u127 127),Z1485,Z1485⟩,⟨(R Z2477 u64 64),(R Z7080 u52 52),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3575⟩,⟨⟨(R u7 Z720 7),(R Z5021 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u106 Z1755 106),(R (R Z5623 u96 96) u107 107),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2658,Z7267,Z2658,Z2658⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4172 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z5166 u84 84),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u71 Z2018 71),Z5823,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3059 121),(R (R Z7529 u28 28) u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4490 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),(R Z5390 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2318,Z6968,Z2318,Z2318⟩,⟨Z3390,(R Z7763 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z625,(R (R Z4940 u90 90) u100 100),Z625,Z625⟩,⟨Z1560,(R Z5513 u96 96),Z1560,Z1560⟩,⟨(R Z2503 u110 110),(R Z7143 u52 52),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3617⟩,⟨⟨(R u12 Z770 12),Z5049,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5652 u96 96) u127 127),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u117 Z2758 117),Z7298,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3832⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4283 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u86 Z1114 86),(R (R Z5315 u90 90) u100 100),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R Z2080 u120 120),Z6209,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3118 u122 122),(R Z7592 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u1 Z392 1),Z4536,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1369,(R Z5422 u107 107),Z1369,Z1369⟩,⟨(R u62 Z2364 62),Z7016,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3452,(R Z7794 u52 52),Z3452,Z3452⟩⟩,⟨⟨Z653,Z4964,Z653,Z653⟩,⟨Z1614,Z5537,Z1614,Z1614⟩,⟨Z2567,Z7176,Z2567,Z2567⟩,Z3661⟩,⟨⟨(R u1 Z814 1),(R (R Z5090 u84 84) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1893,(R Z5682 u100 100),Z1893,Z1893⟩,⟨(R u117 Z2863 117),(R Z7401 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4059 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u86 Z909 86),(R (R (R Z5118 u84 84) u96 96) u107 107),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨Z1948,Z5726,Z1948,Z1948⟩,⟨(R u57 Z2944 57),Z7461,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u86 Z293 86),Z4379,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u71 Z1161 71),(R (R Z5341 u90 90) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2196,Z6893,Z2196,Z2196⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z7696 u28 28),(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4646 u127 127),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5452 u100 100),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7058 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3522,Z7829,Z3522,Z3522⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4993 u100 100) u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1701 65),(R (R Z5592 u96 96) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2638 u52 52),Z7223,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4119 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z964 u84 84),(R Z5141 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1987 7),(R Z5796 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3019 57),(R Z7486 u52 52),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4443 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u56 Z1202 56),(R (R Z5364 u90 90) u107 107),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u12 Z2260 12),(R Z6922 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3353,(R Z7744 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z4909 u84 84) u100 100),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1496 u125 125),Z5486,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2485,Z7100,Z2485,Z2485⟩,Z3593⟩,⟨⟨(R u71 Z733 71),(R (R Z5028 u107 107) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1761 u100 100),(R Z5627 u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2662,Z7273,Z2662,Z2662⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4187 u84 84) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5172 u84 84),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u71 Z2023 71),(R Z5837 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7559 u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4496 u100 100),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5396 u90 90) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2334,Z6976,Z2334,Z2334⟩,⟨Z3428,(R (R Z7768 u28 28) u52 52),Z3428,Z3428⟩⟩,⟨⟨Z631,(R Z4945 u90 90),Z631,Z631⟩,⟨Z1566,(R (R Z5520 u96 96) u127 127),Z1566,Z1566⟩,⟨(R u57 Z2515 57),Z7153,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3621⟩,⟨⟨Z774,(R (R (R Z5075 u84 84) u90 90) u96 96),Z774,Z774⟩,⟨(R Z1817 u107 107),(R Z5657 u100 100),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7334,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3841⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4307 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u86 Z1125 86) u118 118),(R Z5320 u90 90),(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩,⟨(R u57 Z2095 57),Z6331,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3123 u122 122),(R Z7596 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4590 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1375,Z5426,Z1375,Z1375⟩,⟨Z2402,Z7024,Z2402,Z2402⟩,⟨Z3458,Z7800,Z3458,Z3458⟩⟩,⟨⟨Z659,Z4968,Z659,Z659⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5553 u107 107),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2585,Z7191,Z2585,Z2585⟩,Z3671⟩,⟨⟨(R u65 Z840 65),(R Z5095 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1899,(R Z5688 u100 100),Z1899,Z1899⟩,⟨(R u56 Z2882 56),Z7420,(R u56 Z2882 56),(R u56 Z2882 56)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4071 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z921,(R (R Z5125 u84 84) u96 96),Z921,Z921⟩,⟨Z1954,Z5736,Z1954,Z1954⟩,⟨(R u57 Z2948 57),(R Z7466 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4399,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),(R (R Z5346 u90 90) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2206,Z6897,Z2206,Z2206⟩,⟨Z3321,Z7715,Z3321,Z3321⟩⟩,⟨⟨(R u12 Z503 12),(R Z4670 u127 127),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),Z5457,(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,⟨Z2454,Z7069,Z2454,Z2454⟩,⟨Z3563,(R Z7840 u52 52),Z3563,Z3563⟩⟩,⟨⟨(R Z704 u110 110),(R Z4997 u100 100),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1712,(R (R Z5599 u96 96) u107 107),Z1712,Z1712⟩,⟨Z2644,(R Z7249 u28 28),Z2644,Z2644⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4142 u84 84) u100 100),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z969,(R (R Z5147 u84 84) u127 127),Z969,Z969⟩,⟨(R u7 Z1995 7),(R (R Z5806 u107 107) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3029 57),Z7497,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4464 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1239 57),(R Z5368 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6928,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3376,(R Z7750 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u12 (R u4 Z564 4) 12),(R Z4914 u84 84),(R u12 (R u4 Z564 4) 12),(R u12 (R u4 Z564 4) 12)⟩,⟨(R u126 Z1536 126),Z5497,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2489,Z7123,Z2489,Z2489⟩,Z3608⟩,⟨⟨(R u71 Z742 71),Z5034,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1770,(R Z5633 u96 96),Z1770,Z1770⟩,⟨Z2694,Z7283,Z2694,Z2694⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4263 u90 90) u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1067 117),(R Z5178 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u56 Z2044 56),(R Z5862 u127 127),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3103,(R Z7578 u28 28),Z3103,Z3103⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4510 u100 100) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1341,(R (R Z5402 u90 90) u127 127),Z1341,Z1341⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6992 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3437,Z7777,Z3437,Z3437⟩⟩,⟨⟨Z641,(R (R Z4951 u90 90) u127 127),Z641,Z641⟩,⟨Z1590,(R Z5525 u100 100),Z1590,Z1590⟩,⟨(R u121 Z2542 121),Z7158,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3644⟩,⟨⟨Z788,(R (R Z5080 u84 84) u90 90),Z788,Z788⟩,⟨(R u4 Z1825 4),(R (R Z5672 u100 100) u107 107),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7357 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3860⟩⟩,⟨⟨⟨Z247,Z4315,Z247,Z247⟩,⟨Z1129,(R (R Z5326 u90 90) u127 127),Z1129,Z1129⟩,⟨(R u121 Z2126 121),Z6635,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3181 62),Z7614,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4599 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1379,(R (R Z5434 u96 96) u107 107),Z1379,Z1379⟩,⟨Z2408,(R Z7034 u52 52),Z2408,Z2408⟩,⟨Z3491,Z7809,Z3491,Z3491⟩⟩,⟨⟨(R Z675 u30 30),Z4977,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u1 Z1666 1),Z5564,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2596,Z7197,Z2596,Z2596⟩,Z3689⟩,⟨⟨(R u65 Z849 65),(R (R Z5101 u84 84) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1905 117),(R Z5696 u100 100),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z7444 u28 28),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4087 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z940 u3 3),(R (R Z5130 u84 84) u100 100),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R Z1972 u110 110),(R Z5742 u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2961 121),(R Z7472 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4419 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1175 71),(R (R Z5352 u90 90) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2242,Z6905,Z2242,Z2242⟩,⟨Z3328,(R Z7734 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z540 u76 76),(R Z4691 u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1470 u30 30),(R Z5463 u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2463,Z7075,Z2463,Z2463⟩,⟨Z3569,(R Z7849 u52 52),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z713 7),Z5005,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1735,(R (R Z5607 u96 96) u127 127),Z1735,Z1735⟩,⟨Z2648,(R Z7254 u28 28),Z2648,Z2648⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4159 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u4 Z982 4),(R (R Z5160 u84 84) u107 107),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u71 Z2010 71),Z5817,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3033 57),Z7518,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4479 u100 100) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1248 57),(R (R Z5383 u90 90) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2302,(R Z6936 u28 28),Z2302,Z2302⟩,⟨Z3384,(R Z7755 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z615,(R (R Z4920 u84 84) u127 127),Z615,Z615⟩,⟨Z1555,(R Z5508 u127 127),Z1555,Z1555⟩,⟨Z2499,(R Z7132 u28 28),Z2499,Z2499⟩,Z3613⟩,⟨⟨(R u71 Z749 71),Z5040,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1787 u3 3),(R Z5641 u96 96),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R (R Z2716 u84 84) u100 100),Z7289,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3828⟩⟩,⟨⟨⟨(R u12 (R u4 Z159 4) 12),(R Z4271 u90 90),(R u12 (R u4 Z159 4) 12),(R u12 (R u4 Z159 4) 12)⟩,⟨(R u86 Z1107 86),(R (R Z5186 u84 84) u127 127),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2071,Z6089,Z2071,Z2071⟩,⟨Z3114,(R Z7588 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R u71 Z369 71),Z4523,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1363 u28 28),(R (R Z5417 u90 90) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2351 62),Z7002,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3446,Z7788,Z3446,Z3446⟩⟩,⟨⟨Z649,Z4955,Z649,Z649⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5531 u100 100) u127 127),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7167,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3651⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R (R Z5086 u84 84) u90 90),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u4 Z1836 4),(R (R Z5678 u100 100) u107 107),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u56 Z2830 56),(R Z7375 u52 52),(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3864⟩⟩,⟨⟨⟨(R Z271 u22 22),(R Z4334 u107 107),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u7 Z1139 7),(R (R Z5331 u90 90) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u106 Z2171 106),Z6885,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u126 Z3203 126),(R Z7628 u52 52),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z440,(R (R Z4619 u107 107) u127 127),Z440,Z440⟩,⟨Z1386,(R Z5441 u96 96),Z1386,Z1386⟩,⟨Z2418,Z7042,Z2418,Z2418⟩,⟨Z3503,Z7814,Z3503,Z3503⟩⟩,⟨⟨Z679,(R (R Z4982 u96 96) u107 107),Z679,Z679⟩,⟨(R u1 Z1675 1),(R Z5576 u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7201,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3716⟩,⟨⟨(R u65 Z856 65),(R (R Z5106 u84 84) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1924,(R (R Z5707 u100 100) u127 127),Z1924,Z1924⟩,⟨(R u57 Z2935 57),(R Z7449 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36094 ok36094)
