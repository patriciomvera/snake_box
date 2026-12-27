import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s21658 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008922871206674484) (lf 90117) (lf 90117)) (node (lf 19864616998) (lf 84668301131798) (lf 19864616998) (lf 19864616998)) (lf 1794259) (lf 3522881)) (node (node (lf 81000834017446539126980612) (lf 9150539929242110165056) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638307581975) (lf 101166881636400) (lf 34638307581975) (lf 34638307581975)) (lf 123710025195679) (lf 3375485)) (node (node (lf 46731190509573) (lf 666607513118081032) (lf 46731190509573) (lf 46731190509573)) (lf 141300197695665) (lf 974931) (lf 14227767303)) (node (node (lf 8117414157133615890572) (lf 8191020978444014092300) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 44535388921925) (lf 3211535) (lf 123155772080156))) (node (node (node (lf 1204359) (lf 7527136373262611120182) (lf 1204359) (lf 1204359)) (node (lf 1351139265060642858) (lf 828753601236353050) (lf 1351139265060642858) (lf 1351139265060642858)) (lf 14765695124) (lf 3490125)) (node (node (lf 385055) (lf 136352864600136) (lf 385055) (lf 385055)) (node (lf 1531963) (lf 936853188446388286) (lf 1531963) (lf 1531963)) (lf 141302345490641) (lf 1116978478555529244)) (node (node (lf 12416458901) (lf 720650711733633032) (lf 12416458901) (lf 12416458901)) (lf 46734412161093) (lf 8121147447) (lf 16643981323)) (node (node (lf 14966579355) (lf 828753600296828940) (lf 14966579355) (lf 14966579355)) (lf 120960038027404) (lf 3244315) (lf 9150449846254446313516))) (node (node (node (lf 4630683653) (lf 123157516910646) (lf 4630683653) (lf 4630683653)) (node (lf 4228243499) (lf 855785095008075808) (lf 4228243499) (lf 4228243499)) (lf 52232909840411) (lf 3440987)) (node (node (lf 3288473613) (lf 8486511200076538052698) (lf 3288473613) (lf 3288473613)) (node (lf 12953559213) (lf 999903577189843006) (lf 12953559213) (lf 12953559213)) (lf 13208400242012120989734) (lf 425991)) (node (node (lf 102814874558611) (lf 101164197117960) (lf 102814874558611) (lf 102814874558611)) (lf 8486430125394151096454) (lf 1007707) (lf 8043600157037493141532)) (node (node (lf 12953329821) (lf 693635708220522516) (lf 12953329821) (lf 12953329821)) (lf 16040730831) (lf 3457321) (lf 136350985551916))) (node (node (node (lf 4899086345) (lf 8265096210403906191418) (lf 4899086345) (lf 4899086345)) (node (lf 11879678096) (lf 101166210547750) (lf 11879678096) (lf 11879678096)) (lf 14832853205) (lf 3285391)) (node (node (lf 14027071633) (lf 792724802137096230) (lf 14027071633) (lf 14027071633)) (lf 105565935583390) (lf 1654954) (lf 12482723847)) (node (node (lf 1279038238836817932) (lf 8191291192222633558024) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 14027399305) (lf 3350935) (lf 7822320292945868685340)) (node (node (lf 12013854883) (lf 6494001592850987663380) (lf 12013854883) (lf 12013854883)) (lf 123709085556937) (lf 3408183) (lf 954868679756480564)))) (node (node (node (node (lf 155659) (lf 14630469684) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 101166881308694) (lf 1400875) (lf 1400875)) (lf 14698569875) (lf 3342661)) (node (node (lf 112711552868493) (lf 119859653066816) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015777091751) (lf 855780692129726512) (lf 105015777091751) (lf 105015777091751)) (lf 14967070879) (lf 3473789)) (node (node (lf 10537312403) (lf 7305577260705321746440) (lf 10537312403) (lf 10537312403)) (lf 9445602264933595545760) (lf 811091) (lf 14630838362)) (node (node (lf 4228128799) (lf 693631312992616460) (lf 4228128799) (lf 4228128799)) (lf 44535388872717) (lf 3326223) (lf 864785690750517292))) (node (node (node (lf 1335435) (lf 7822320307239519846454) (lf 1335435) (lf 1335435)) (node (lf 12684992683) (lf 936849887898239002) (lf 12684992683) (lf 12684992683)) (lf 14899888326) (lf 3260753)) (node (node (lf 1187975) (lf 9150593979034708475980) (lf 1187975) (lf 1187975)) (node (lf 11585104749883086422042) (lf 114361557975108) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 141302345375905) (lf 10470121500)) (node (node (lf 12349341844) (lf 828753600028393480) (lf 12349341844) (lf 12349341844)) (lf 12027628456416746422278) (lf 16712130743) (lf 9150359765465805717532)) (node (node (lf 35736342749213) (lf 828759097855049740) (lf 35736342749213) (lf 35736342749213)) (lf 5436465223) (lf 3440925) (lf 9150485875051465343020))) (node (node (node (lf 10000375941) (lf 7822284280641524072506) (lf 10000375941) (lf 10000375941)) (node (lf 7449600047) (lf 87966836359200) (lf 7449600047) (lf 7449600047)) (lf 12765696388194831515674) (lf 3162463)) (node (node (lf 5435957257) (lf 136354072559706) (lf 5435957257) (lf 5435957257)) (node (lf 35738356244535) (lf 114355115524164) (lf 35738356244535) (lf 35738356244535)) (lf 16577781959) (lf 837769590141796363)) (node (node (lf 120409073868947) (lf 1071957875511640072) (lf 120409073868947) (lf 120409073868947)) (lf 40136939708425) (lf 2105565) (lf 7084387479601361141788)) (node (node (lf 123708011454621) (lf 6125012668180596998164) (lf 123708011454621) (lf 123708011454621)) (lf 14966972615) (lf 3309867) (lf 1008906378532012084))) (node (node (node (lf 106507) (lf 8265123232001670463546) (lf 106507) (lf 106507)) (node (lf 3959857203) (lf 936839987327434790) (lf 3959857203) (lf 3959857203)) (lf 15101305037) (lf 3539313)) (node (node (lf 1543675923) (lf 96764875702320) (lf 1543675923) (lf 1543675923)) (lf 35738356162593) (lf 7315497005) (lf 12886007872)) (node (node (lf 86322065875085) (lf 5682263784414951669772) (lf 86322065875085) (lf 86322065875085)) (lf 12175202411205714526218) (lf 3383707) (lf 9150503880653881835548)) (node (node (lf 11544051844) (lf 792714904183635988) (lf 11544051844) (lf 11544051844)) (lf 1008921229322191048) (lf 3440955) (lf 1116998268757737524)))) (node (node (node (node (lf 548883) (lf 15435874356) (lf 548883) (lf 548883)) (node (lf 11611234467) (lf 114354578554902) (lf 11611234467) (lf 11611234467)) (lf 12544308436063486623812) (lf 3260743)) (node (node (lf 6346382602072256233604) (lf 136352327729216) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1107989974287311026) (lf 7674737344151785357360) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 53332690018337) (lf 774704900767711243)) (node (node (lf 14295408773) (lf 720650709317632008) (lf 14295408773) (lf 14295408773)) (lf 4765294659) (lf 2023603) (lf 15033491552)) (node (node (lf 6375596059) (lf 693631314334793740) (lf 6375596059) (lf 6375596059)) (lf 12249124497688531337228) (lf 3162391) (lf 7084369473998944649260))) (node (node (node (lf 1597603) (lf 112162400469046) (lf 1597603) (lf 1597603)) (node (lf 103915728511117) (lf 936833390257668122) (lf 103915728511117) (lf 103915728511117)) (lf 135254830104774) (lf 3424597)) (node (node (lf 1695883) (lf 8265123246295321624660) (lf 1695883) (lf 1695883)) (node (lf 102816351084699) (lf 936859785516154954) (lf 102816351084699) (lf 102816351084699)) (lf 9445746397716005126304) (lf 954857684640038923)) (node (node (lf 1269787) (lf 747672310840082440) (lf 1269787) (lf 1269787)) (lf 113812943986883) (lf 2039929) (lf 864776894657495068)) (node (node (lf 10625756950164884652048) (lf 101164465553420) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 6375989323) (lf 3211553) (lf 112161729380396))) (node (node (node (lf 188423) (lf 7822320309438543102010) (lf 188423) (lf 188423)) (node (lf 401453) (lf 828755801064947750) (lf 401453) (lf 401453)) (lf 122610245001371) (lf 3318163)) (node (node (lf 9731940489) (lf 136354877866086) (lf 9731940489) (lf 9731940489)) (node (lf 96111964126363120197550110) (lf 8191291226307494019142) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1108016365720617126) (lf 12214255627)) (node (node (lf 8043618172539877081226) (lf 936823494653018120) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 48933703852101) (lf 17249018081) (lf 8264979100320919928860)) (node (node (lf 8265006124671624773776) (lf 7674539170375017906196) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 53331750395977) (lf 3522861) (lf 864793387331960884))) (node (node (node (lf 1155211) (lf 123157785346106) (lf 1155211) (lf 1155211)) (node (lf 12282388627) (lf 8191246172719034187814) (lf 12282388627) (lf 12282388627)) (lf 14832738461) (lf 3408249)) (node (node (lf 12013707411) (lf 999913474740699216) (lf 12013707411) (lf 12013707411)) (lf 106115691421881) (lf 16040902862) (lf 13422878792)) (node (node (lf 121506840682637) (lf 6493920523659648335884) (lf 121506840682637) (lf 121506840682637)) (lf 120410282221763) (lf 3260681) (lf 9150539909450900865052)) (node (node (lf 88859811120685952352403462) (lf 81369766592532) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1008921229322158224) (lf 3244351) (lf 1008916274136809524)))) (node (node (node (node (lf 1204357) (lf 8043618185729653817398) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 720660607338283034) (lf 1417261) (lf 1417261)) (lf 14765695186) (lf 3195211)) (node (node (lf 7527046286980775231620) (lf 8265123239698251857992) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953526455) (lf 936845485422542896) (lf 12953526455) (lf 12953526455)) (lf 1585320401457315872) (lf 837755301658050588)) (node (node (lf 1252030384766599174) (lf 5903651732698609958920) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 13624729795) (lf 958549) (lf 15436144742)) (node (node (lf 10805829787) (lf 7305631306099873546252) (lf 10805829787) (lf 10805829787)) (lf 121510062301325) (lf 3293463) (lf 9150422824656682041388))) (node (node (node (lf 1409359877) (lf 116560447045686) (lf 1409359877) (lf 1409359877)) (node (lf 3288719399) (lf 1071941381092212762) (lf 3288719399) (lf 3288719399)) (lf 66526963769417) (lf 3277145)) (node (node (lf 927828394321723526) (lf 9150593983432754987092) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 846779546229620890) (lf 130854232637528) (lf 846779546229620890) (lf 846779546229620890)) (lf 6913024035) (lf 112155286732811)) (node (node (lf 85232590957989897410068490) (lf 7305703361494888349704) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 15503794375) (lf 206716307144792) (lf 1116978477548339228)) (node (node (lf 123705863954589) (lf 855760900920426508) (lf 123705863954589) (lf 123705863954589)) (lf 7449862223) (lf 3227943) (lf 119858310889516))) (node (node (node (lf 1368199) (lf 8486421110491804434490) (lf 1368199) (lf 1368199)) (node (lf 401425) (lf 101166210383910) (lf 401425) (lf 401425)) (lf 999920078253801626) (lf 3490145)) (node (node (lf 10805715081) (lf 792714906532446228) (lf 10805715081) (lf 10805715081)) (lf 106115691405471) (lf 16644882632) (lf 954865384644313146)) (node (node (lf 15944730714125) (lf 891787498916200456) (lf 15944730714125) (lf 15944730714125)) (lf 12101460473106039095304) (lf 3162371) (lf 7822284264148849655836)) (node (node (lf 1368227) (lf 720657308803399700) (lf 1368227) (lf 1368227)) (lf 101553310987325458780586000) (lf 3473717) (lf 1008908577555300404))) (node (node (node (lf 1155085) (lf 109964048269376) (lf 1155085) (lf 1155085)) (node (lf 169332575739954) (lf 855785096081817648) (lf 169332575739954) (lf 169332575739954)) (lf 12913153249393756454942) (lf 3506553)) (node (node (lf 945853788618653843) (lf 630578719186059272) (lf 945853788618653843) (lf 945853788618653843)) (lf 141300197744801) (lf 202317522370608) (lf 13690830859)) (node (node (lf 8117288054694580748428) (lf 7305577262904345001996) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 14698537163) (lf 3244301) (lf 9150566931048665137180)) (node (node (lf 1035927981061849222) (lf 909808494495481876) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1745107) (lf 3408193) (lf 1008918473160097844))))) (node (node (node (node (node (lf 155653) (lf 1117009263874179124) (lf 155653) (lf 155653)) (node (lf 19864535048) (lf 87966836064278) (lf 19864535048) (lf 19864535048)) (lf 1728707) (lf 3547567)) (node (node (lf 81000834017453136196747268) (lf 116561118134336) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11437512784544503578662) (lf 1071957878195994672) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15101321423) (lf 3391869)) (node (node (lf 46732801187861) (lf 5682263782215928414216) (lf 46732801187861) (lf 46732801187861)) (lf 141300197695649) (lf 974899) (lf 14228185172)) (node (node (lf 1302559) (lf 8781316788803793485836) (lf 1302559) (lf 1302559)) (lf 44535388921869) (lf 3244303) (lf 9150620974244193681436))) (node (node (node (lf 1335431) (lf 8265006136212335362102) (lf 1335431) (lf 1335431)) (node (lf 1351139264859291660) (lf 747682206444732442) (lf 1351139264859291660) (lf 1351139264859291660)) (lf 14967005383) (lf 3178833)) (node (node (lf 647199) (lf 9150539935839179931724) (lf 647199) (lf 647199)) (node (lf 34638576050203) (lf 104465953390654) (lf 34638576050203) (lf 34638576050203)) (lf 123710025113761) (lf 1116978478823964700)) (node (node (lf 12416360585) (lf 7305631303900850290696) (lf 12416360585) (lf 12416360585)) (lf 97926090784102505085681668) (lf 7986798647) (lf 16644137080)) (node (node (lf 14966841503) (lf 7674593209172499939340) (lf 14966841503) (lf 14966841503)) (lf 120960239378572) (lf 3326235) (lf 105564659515436))) (node (node (node (lf 9463472261) (lf 126456051843126) (lf 9463472261) (lf 9463472261)) (node (lf 7449468971) (lf 101165807894560) (lf 7449468971) (lf 7449468971)) (lf 12765696389844703002698) (lf 3473755)) (node (node (lf 5435957261) (lf 9150593986731289870426) (lf 5435957261) (lf 5435957261)) (node (lf 12953559197) (lf 936857579513495620) (lf 12953559197) (lf 12953559197)) (lf 16577847527) (lf 1105972)) (node (node (lf 120407060603027) (lf 891813890416492552) (lf 120407060603027) (lf 120407060603027)) (lf 1646665) (lf 1007675) (lf 8264961085922410414108)) (node (node (lf 15100813469) (lf 720657306387398676) (lf 15100813469) (lf 15100813469)) (lf 13893198023) (lf 3522857) (lf 837769590141796404))) (node (node (node (lf 9740205138888510980100) (lf 8486457139288823463994) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12886352016) (lf 999900283486847014) (lf 12886352016) (lf 12886352016)) (lf 14832853197) (lf 3408241)) (node (node (lf 14027202705) (lf 101166210834470) (lf 14027202705) (lf 14027202705)) (lf 105565935550622) (lf 15973564586) (lf 12483354682)) (node (node (lf 1279039888305586188) (lf 8781587002582412951560) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 114362699792520) (lf 3449251) (lf 8265042150715703230492)) (node (node (lf 12013887651) (lf 828753600833699860) (lf 12013887651) (lf 12013887651)) (lf 114912724066449) (lf 3424567) (lf 981890277923356724)))) (node (node (node (node (lf 286731) (lf 1035951066443415604) (lf 286731) (lf 286731)) (node (lf 90067113590792198824411146) (lf 96762929217558) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1744981) (lf 3162439)) (node (node (lf 95118293049477) (lf 9150593972437638709312) (lf 95118293049477) (lf 95118293049477)) (node (lf 135802102669479) (lf 891809487940780080) (lf 135802102669479) (lf 135802102669479)) (lf 1008928926708908190) (lf 3506557)) (node (node (lf 14295408787) (lf 7674512142180183867400) (lf 14295408787) (lf 14295408787)) (lf 9445602264933595480224) (lf 679987) (lf 14630469643)) (node (node (lf 6375612447) (lf 7305604284502109274124) (lf 6375612447) (lf 6375612447)) (lf 59928551661581) (lf 3178773) (lf 918828887084269612))) (node (node (node (lf 1597579) (lf 8265042165009354391606) (lf 1597579) (lf 1597579)) (node (lf 11611234445) (lf 101165405241370) (lf 11611234445) (lf 11611234445)) (lf 16510599378) (lf 3342673)) (node (node (lf 1302673) (lf 123158993305676) (lf 1302673) (lf 1302673)) (node (lf 105015911276715) (lf 12348751940) (lf 105015911276715) (lf 105015911276715)) (lf 1153045214564942032) (lf 94561490010123)) (node (node (lf 12349243528) (lf 747672309497905160) (lf 12349243528) (lf 12349243528)) (lf 98531217785703672605851654) (lf 2023655) (lf 94568469331996)) (node (node (lf 53328528777233) (lf 7674638245168773726220) (lf 53328528777233) (lf 53328528777233)) (lf 6376005711) (lf 3490077) (lf 109962706092076))) (node (node (node (lf 1155205) (lf 8265006138411358617658) (lf 1155205) (lf 1155205)) (node (lf 1450033) (lf 7674737335355692335136) (lf 1450033) (lf 1450033)) (lf 122610379350171) (lf 3211615)) (node (node (lf 3288604689) (lf 9150621011627589025888) (lf 3288604689) (lf 3288604689)) (node (lf 35738356244527) (lf 999913472794427460) (lf 35738356244527) (lf 35738356244527)) (lf 15503777959) (lf 900819990092513334)) (node (node (lf 6862900449933387776138) (lf 7305766411889671651336) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 48933703852103) (lf 2105533) (lf 7527109337371195686940)) (node (node (lf 12953329809) (lf 6493947549655459119124) (lf 12953329809) (lf 12953329809)) (lf 16040714439) (lf 3391789) (lf 1035927976698888244))) (node (node (node (lf 221195) (lf 119859250413626) (lf 221195) (lf 221195)) (node (lf 3959873587) (lf 91265371242534) (lf 3959873587) (lf 3959873587)) (lf 15101304989) (lf 3391859)) (node (node (lf 1812111379) (lf 96765278355504) (lf 1812111379) (lf 1812111379)) (lf 175926223028272) (lf 1957999) (lf 12885426187)) (node (node (lf 121506572230805) (lf 5903624713299868942348) (lf 121506572230805) (lf 121506572230805)) (lf 113813212455107) (lf 3178761) (lf 112160655638556)) (node (node (lf 1368103) (lf 855765298966937620) (lf 1368103) (lf 1368103)) (lf 8265082710607389065360) (lf 3506491) (lf 12885426228)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16643981364) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550774955) (lf 114355115524118) (lf 12550774955) (lf 12550774955)) (lf 12544308436063486623764) (lf 3342663)) (node (node (lf 7526974222789667537028) (lf 8043699260418551283784) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1107986675685277862) (lf 891809489148756016) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 53332689952801) (lf 85765396856843)) (node (node (lf 954848892909928580) (lf 891787497707847688) (lf 954848892909928580) (lf 954848892909928580)) (lf 5033730115) (lf 1728691) (lf 15033171979)) (node (node (lf 4228112407) (lf 6125039685380314759180) (lf 4228112407) (lf 4228112407)) (lf 121510062301387) (lf 3211543) (lf 7527091331768779194412))) (node (node (node (lf 7158066364012550996100) (lf 8043735279319965663286) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12684992653) (lf 909811793030365210) (lf 12684992653) (lf 12684992653)) (lf 53332287332425) (lf 3490133)) (node (node (lf 1302663) (lf 8486484175180238897236) (lf 1302663) (lf 1302663)) (node (lf 855787295844221098) (lf 111063023157322) (lf 855787295844221098) (lf 855787295844221098)) (lf 1153045214564843680) (lf 981879282806915083)) (node (node (lf 50031738724379) (lf 7305676339897124077576) (lf 50031738724379) (lf 50031738724379)) (lf 13490512067) (lf 1693419988264583256) (lf 900805692213329948)) (node (node (lf 10625756967207516225552) (lf 909828289194442764) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 7449731147) (lf 3244321) (lf 8265096202707324796972))) (node (node (node (lf 319495) (lf 8265042167208377647162) (lf 319495) (lf 319495)) (node (lf 4362477613) (lf 828759099599880230) (lf 4362477613) (lf 4362477613)) (lf 120410684874907) (lf 3342687)) (node (node (lf 10805715085) (lf 666609718919331852) (lf 10805715085) (lf 10805715085)) (node (lf 11732417495893667069982) (lf 999907975236354118) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 2040039) (lf 864793392096739386)) (node (node (lf 1286173) (lf 74772696825864) (lf 1286173) (lf 1286173)) (lf 44535120437257) (lf 17249018049) (lf 9150422815860589019164)) (node (node (lf 2886000675) (lf 693635712381304852) (lf 2886000675) (lf 2886000675)) (lf 5436448841) (lf 3375413) (lf 900822184887795764))) (node (node (node (lf 1269899) (lf 126456320278586) (lf 1269899) (lf 1269899)) (node (lf 12550824099) (lf 909818390100131878) (lf 12550824099) (lf 12550824099)) (lf 1826911) (lf 3424633)) (node (node (lf 14161191059) (lf 5460866824533992112136) (lf 14161191059) (lf 14161191059)) (lf 106115691389105) (lf 7449747505) (lf 13422362635)) (node (node (lf 103914386137229) (lf 828743704692031500) (lf 103914386137229) (lf 103914386137229)) (lf 13758980291) (lf 3326217) (lf 116558702215196)) (node (node (lf 127005875298467) (lf 7674737328758622568468) (lf 127005875298467) (lf 127005875298467)) (lf 1008921229187940496) (lf 3309887) (lf 1117002666804314164)))) (node (node (node (node (lf 1335429) (lf 8264979114614571089974) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 7305631313796454940698) (lf 26941055131661) (lf 26941055131661)) (lf 120960574963860) (lf 3342667)) (node (node (lf 253969) (lf 119860189937736) (lf 253969) (lf 253969)) (node (lf 16711622839) (lf 999895880608448560) (lf 16711622839) (lf 16711622839)) (lf 1585320401457250336) (lf 837755301926486044)) (node (node (lf 1252030385236402182) (lf 7305604282303086018568) (lf 1252030385236402182) (lf 1252030385236402182)) (lf 14161600707) (lf 958517) (lf 15435874315)) (node (node (lf 12819112095) (lf 7453205258689818394636) (lf 12819112095) (lf 12819112095)) (lf 120960239378634) (lf 3326231) (lf 102266124582956))) (node (node (node (lf 4630585349) (lf 8265123229802647207990) (lf 4630585349) (lf 4630585349)) (node (lf 4228259887) (lf 828753601639006240) (lf 4228259887) (lf 4228259887)) (lf 1549291054346960968) (lf 3342681)) (node (node (lf 1187857) (lf 123159530176596) (lf 1187857) (lf 1187857)) (node (lf 12953559227) (lf 104459510775870) (lf 12953559227) (lf 12953559227)) (lf 1892455) (lf 116557292929076)) (node (node (lf 87421711769747) (lf 7674638242969750470664) (lf 87421711769747) (lf 87421711769747)) (lf 13893165251) (lf 16712130745) (lf 10469408796)) (node (node (lf 12953329823) (lf 909804096448970764) (lf 12953329823) (lf 12953329823)) (lf 14027448523) (lf 3260711) (lf 9150593961442522431532))) (node (node (node (lf 1630343) (lf 9150503897146556252218) (lf 1630343) (lf 1630343)) (node (lf 106114751766673) (lf 891813892429758502) (lf 106114751766673) (lf 106114751766673)) (lf 990912328639266970) (lf 3514795)) (node (node (lf 11879456905) (lf 101165002874900) (lf 11879456905) (lf 11879456905)) (lf 105015911309471) (lf 16040681643) (lf 954865381221548043)) (node (node (lf 18143888187405) (lf 8191246156226359771144) (lf 18143888187405) (lf 18143888187405)) (lf 14027399367) (lf 3195139) (lf 8265006121918684200988)) (node (node (lf 1400995) (lf 7305631310497920057364) (lf 1400995) (lf 1400995)) (lf 114912858317001) (lf 3506485) (lf 12482723892))) (node (node (node (lf 42334217805837) (lf 8265060184905422045248) (lf 42334217805837) (lf 42334217805837)) (node (lf 1387172460461703188) (lf 101166881472560) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 1576312652513787934) (lf 3539321)) (node (node (lf 1220629) (lf 7305541231908302716936) (lf 1220629) (lf 1220629)) (lf 106115557171377) (lf 202317522141232) (lf 981901276059746388)) (node (node (lf 8117414157133615939732) (lf 7453151215494289850380) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 14698504387) (lf 3260685) (lf 119857237147676)) (node (node (lf 126456052375686) (lf 936830092259754004) (lf 126456052375686) (lf 126456052375686)) (lf 14698586323) (lf 3440961) (lf 1035940071326974004))))) (node (node (node (node (node (lf 286725) (lf 14227767348) (lf 286725) (lf 286725)) (node (lf 162730942447624) (lf 101166210138134) (lf 162730942447624) (lf 162730942447624)) (lf 1728659) (lf 3178821)) (node (node (lf 95118293082253) (lf 8265123235300205346880) (lf 95118293082253) (lf 95118293082253)) (node (lf 11437512784544503578646) (lf 855780690787549232) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15101321375) (lf 3416479)) (node (node (lf 46732801122309) (lf 5903624711100845686792) (lf 46732801122309) (lf 46732801122309)) (lf 141300197630113) (lf 1007699) (lf 14227767307)) (node (node (lf 2214846491) (lf 76971719704588) (lf 2214846491) (lf 2214846491)) (lf 42336231399437) (lf 3260687) (lf 126454307012636))) (node (node (node (lf 1597575) (lf 8486367065097252634678) (lf 1597575) (lf 1597575)) (node (lf 1351139265060642828) (lf 765696604954247194) (lf 1351139265060642828) (lf 1351139265060642828)) (lf 16577716423) (lf 3211601)) (node (node (lf 81605370723245044590002182) (lf 116561923440716) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11585104751532957909034) (lf 108863999754308) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 141302345490593) (lf 10470088732)) (node (node (lf 12416458889) (lf 7674566185375712411656) (lf 12416458889) (lf 12416458889)) (lf 11953832472922519257092) (lf 16712130791) (lf 7084324429206577840156)) (node (node (lf 999903581619609754) (lf 747674509863337996) (lf 999903581619609754) (lf 999903581619609754)) (lf 1695823) (lf 3375389) (lf 7822320301741961707564))) (node (node (node (lf 10000343173) (lf 136351656640566) (lf 10000343173) (lf 10000343173)) (node (lf 4228243495) (lf 891800691847757856) (lf 4228243495) (lf 4228243495)) (lf 12765696389844703002650) (lf 3490139)) (node (node (lf 2214731785) (lf 123159932829786) (lf 2214731785) (lf 2214731785)) (node (lf 12684992669) (lf 108857557303364) (lf 12684992669) (lf 12684992669)) (lf 16040911047) (lf 425995)) (node (node (lf 120409073885339) (lf 936849886690279432) (lf 120409073885339) (lf 120409073885339)) (lf 44535120453701) (lf 1007725) (lf 9150404801462079504412)) (node (node (lf 106113677893777) (lf 936830091722407956) (lf 106113677893777) (lf 106113677893777)) (lf 14966972619) (lf 3162411) (lf 864791188308672564))) (node (node (node (lf 900799099506311300) (lf 9150539925943575281722) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1466419) (lf 1071957877524906022) (lf 1466419) (lf 1466419)) (lf 14832853149) (lf 3457393)) (node (node (lf 7674638256168252833928) (lf 936839990213214246) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 105015844192414) (lf 893005) (lf 12482723851)) (node (node (lf 88521223397525) (lf 999873890375893000) (lf 88521223397525) (lf 88521223397525)) (lf 1663051) (lf 3482023) (lf 9150485866255372320796)) (node (node (lf 1417379) (lf 7674593213570546450452) (lf 1417379) (lf 1417379)) (lf 123709085556881) (lf 3359035) (lf 1008911876090232884)))) (node (node (node (node (lf 548875) (lf 1117015860944044084) (lf 548875) (lf 548875)) (node (lf 10994466657705893576714) (lf 12348751894) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 48933972369429) (lf 3211591)) (node (node (lf 112710479093893) (lf 123158187999296) (lf 112710479093893) (lf 112710479093893)) (node (lf 135802505322663) (lf 936845484885573680) (lf 135802505322663) (lf 135802505322663)) (lf 1843297) (lf 3539325)) (node (node (lf 10537312389) (lf 666607517547266056) (lf 10537312389) (lf 10537312389)) (lf 9445602263833815416992) (lf 111830139851395718072385586) (lf 14630871130)) (node (node (lf 2080595991) (lf 7453178237092054122508) (lf 2080595991) (lf 2080595991)) (lf 12249124497688531386436) (lf 3195157) (lf 1116987273641361452))) (node (node (node (lf 1335443) (lf 9150485880549023481910) (lf 1335443) (lf 1335443)) (node (lf 12685025453) (lf 855768596159643674) (lf 12685025453) (lf 12685025453)) (lf 16510501062) (lf 3375445)) (node (node (lf 1695889) (lf 126457528238156) (lf 1695889) (lf 1695889)) (node (lf 105015911276699) (lf 936857586492899398) (lf 105015911276699) (lf 105015911276699)) (lf 1013431976714698912) (lf 837764092583575563)) (node (node (lf 12349341832) (lf 7305658325498614562824) (lf 12349341832) (lf 12349341832)) (lf 12027736546106405347334) (lf 16577781943) (lf 819740897712701468)) (node (node (lf 53330676293661) (lf 792710506137124876) (lf 53330676293661) (lf 53330676293661)) (lf 7449747535) (lf 3522845) (lf 8486421102795223040044))) (node (node (node (lf 1220741) (lf 9150449853951027707962) (lf 1220741) (lf 1220741)) (node (lf 3288719405) (lf 891800693055733792) (lf 3288719405) (lf 3288719405)) (lf 121510733373595) (lf 3244383)) (node (node (lf 5436088337) (lf 126458870415456) (lf 5436088337) (lf 5436088337)) (node (lf 35738356244511) (lf 122052099637316) (lf 35738356244511) (lf 35738356244511)) (lf 131407143297191) (lf 954863185621057590)) (node (node (lf 8043492070650799079562) (lf 855758701897170952) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 44535120453641) (lf 1810621) (lf 7822257242551085383708)) (node (node (lf 15100813457) (lf 693635711039127572) (lf 15100813457) (lf 15100813457)) (lf 16040845519) (lf 3457325) (lf 1116992771199516724))) (node (node (node (lf 352267) (lf 8486511182484352008250) (lf 352267) (lf 352267)) (node (lf 12550856883) (lf 7674737338654227218470) (lf 12550856883) (lf 12550856883)) (lf 14832804045) (lf 3252619)) (node (node (lf 1812127763) (lf 114357464334404) (lf 1812127763) (lf 1812127763)) (lf 175926223028256) (lf 7449927727) (lf 12886040640)) (node (node (lf 103914386186381) (lf 6124985642184786214924) (lf 103914386186381) (lf 103914386186381)) (lf 120410416455883) (lf 3211529) (lf 8265096193911231774748)) (node (node (lf 6912598055) (lf 891794094777991188) (lf 6912598055) (lf 6912598055)) (lf 941365585509941392) (lf 3522875) (lf 954873077803057204)))) (node (node (node (node (lf 1106053) (lf 7084387493895012302902) (lf 1106053) (lf 1106053)) (node (lf 12550758563) (lf 6125039693076896153626) (lf 12550758563) (lf 12550758563)) (lf 12544308434414017740820) (lf 3457353)) (node (node (lf 7527046280383705464964) (lf 112163608428616) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1107989974287311014) (lf 8191246178216592326704) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 53332287299617) (lf 819740903148535836)) (node (node (lf 10256632915856606773254) (lf 936823494652641288) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 6644342851) (lf 16510501042) (lf 15033524320)) (node (node (lf 6375596055) (lf 6493974566855176880140) (lf 6375596055) (lf 6375596055)) (lf 114912724082829) (lf 3227927) (lf 100067101294636))) (node (node (node (lf 1089541) (lf 8265096208204882935862) (lf 1089541) (lf 1089541)) (node (lf 846773498580123788) (lf 936833390794637338) (lf 846773498580123788) (lf 846773498580123788)) (lf 66526963769429) (lf 3539285)) (node (node (lf 1695879) (lf 119860995244116) (lf 1695879) (lf 1695879)) (node (lf 855787295844221082) (lf 114361558040656) (lf 855787295844221082) (lf 855787295844221082)) (lf 1153045214430625952) (lf 11543085067)) (node (node (lf 85231410240267290920763402) (lf 828759097586614280) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 127007083520195) (lf 206716307161204) (lf 1008892084880834588)) (node (node (lf 10805829789) (lf 936849886958714892) (lf 10805829789) (lf 10805829789)) (lf 6375989319) (lf 3277089) (lf 9150539918246993887276))) (node (node (node (lf 581639) (lf 109963645616186) (lf 581639) (lf 581639)) (node (lf 4362477585) (lf 792724799788285990) (lf 4362477585) (lf 4362477585)) (lf 999920078253867210) (lf 3408225)) (node (node (lf 11879456909) (lf 747674511809495052) (lf 11879456909) (lf 11879456909)) (node (lf 11732412989545260630046) (lf 999913472794493008) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1892553) (lf 864793392365174842)) (node (node (lf 18143888236565) (lf 999873890375729160) (lf 18143888236565) (lf 18143888236565)) (lf 48933166948361) (lf 17248821441) (lf 102265050841116)) (node (node (lf 3422871587) (lf 6125039689778361270292) (lf 3422871587) (lf 3422871587)) (lf 6510223437) (lf 3391797) (lf 954865381221548084))) (node (node (node (lf 1400971) (lf 136351925076026) (lf 1400971) (lf 1400971)) (node (lf 12550824083) (lf 936839987864404006) (lf 12550824083) (lf 12550824083)) (lf 53332690034767) (lf 3449251)) (node (node (lf 12013756563) (lf 5682227753418909384712) (lf 12013756563) (lf 12013756563)) (lf 141300197744825) (lf 7315529777) (lf 954875276826345483)) (node (node (lf 121506572181645) (lf 7010429357724455305228) (lf 121506572181645) (lf 121506572181645)) (lf 14698520779) (lf 3178765) (lf 8265123215508996046876)) (node (node (lf 100066766635142) (lf 8191246162823429537812) (lf 100066766635142) (lf 100066766635142)) (lf 1728595) (lf 3350935) (lf 13422362676)))) (node (node (node (node (lf 1597573) (lf 102266795671606) (lf 1597573) (lf 1597573)) (node (lf 59926672416781) (lf 7674566195271317061658) (lf 59926672416781) (lf 59926672416781)) (lf 14295908500) (lf 3391821)) (node (node (lf 385041) (lf 123158724870216) (lf 385041) (lf 385041)) (node (lf 16711688377) (lf 104465953226814) (lf 16711688377) (lf 16711688377)) (lf 1585320401054597152) (lf 900805696441352220)) (node (node (lf 10256632915856606773254) (lf 7674539163777948139528) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 14161633475) (lf 2023543) (lf 15436177510)) (node (node (lf 14966595743) (lf 7674566187574735667212) (lf 14966595743) (lf 14966595743)) (lf 114362968260748) (lf 3162395) (lf 7822284272944942678060))) (node (node (node (lf 1409392645) (lf 119858981978166) (lf 1409392645) (lf 1409392645)) (node (lf 7449485359) (lf 747685504979615776) (lf 7449485359) (lf 7449485359)) (lf 1549304248956297288) (lf 3359067)) (node (node (lf 1140957193) (lf 126458065109076) (lf 1140957193) (lf 1140957193)) (node (lf 12685107373) (lf 909831584239665214) (lf 12685107373) (lf 12685107373)) (lf 61029808136231) (lf 116553870114827)) (node (node (lf 102815008792731) (lf 792708307113869320) (lf 102815008792731) (lf 102815008792731)) (lf 15503777987) (lf 17249018041) (lf 6863008536317934354460)) (node (node (lf 15100813471) (lf 999876089399148556) (lf 15100813471) (lf 15100813471)) (lf 14027448519) (lf 3309863) (lf 123156845821996))) (node (node (node (lf 1122313) (lf 112162668904506) (lf 1122313) (lf 1122313)) (node (lf 105564995944592) (lf 909828290939273254) (lf 105564995944592) (lf 105564995944592)) (lf 999919527894007962) (lf 3539297)) (node (node (lf 14026940553) (lf 936836691678330912) (lf 14026940553) (lf 14026940553)) (lf 864796144299327646) (lf 1949898) (lf 954865384912748602)) (node (node (lf 1279039888305635348) (lf 909801897425715208) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 114912455614601) (lf 3252619) (lf 9150449837458353291292)) (node (node (lf 1466531) (lf 7674566191972782178324) (lf 1466531) (lf 1466531)) (lf 123709085573325) (lf 3522869) (lf 900825483422728244))) (node (node (node (lf 80999653353768227677749252) (lf 112163071557696) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 169332575739924) (lf 891813893100847152) (lf 169332575739924) (lf 169332575739924)) (lf 15101321435) (lf 3187075)) (node (node (lf 46731190509587) (lf 7674476113383164837896) (lf 46731190509587) (lf 46731190509587)) (lf 106115557105825) (lf 202317387923504) (lf 1008922873824018516)) (node (node (lf 8117414157133615939724) (lf 7674512144379207122956) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 8043708269824413548682) (lf 3326221) (lf 8486511165991677591580)) (node (node (lf 1035927981061849222) (lf 8781587009179482718228) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14295916739) (lf 3473729) (lf 1117004865827602484))))) (node (node (node (node (node (lf 548869) (lf 1008926169741606964) (lf 548869) (lf 548869)) (node (lf 19864616968) (lf 91265370996758) (lf 19864616968) (lf 19864616968)) (lf 14698569923) (lf 3195205)) (node (node (lf 112710479126669) (lf 9150566950839874437184) (lf 112710479126669) (lf 112710479126669)) (node (lf 11437512780695877238806) (lf 7305766433879904206896) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 14967070927) (lf 3441021)) (node (node (lf 10182981046450943836164) (lf 666607516205088776) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 9445602264933595545776) (lf 1007667) (lf 14228217940)) (node (node (lf 2214846487) (lf 6125012663782550487052) (lf 2214846487) (lf 2214846487)) (lf 59928551710733) (lf 3293455) (lf 136349911810076))) (node (node (node (lf 1204363) (lf 105565330604086) (lf 1204363) (lf 1204363)) (node (lf 11879686315) (lf 792718202718519322) (lf 11879686315) (lf 11879686315)) (lf 135254830104774) (lf 3244369)) (node (node (lf 1187979) (lf 119860458373196) (lf 1187979) (lf 1187979)) (node (lf 11585104751532957909018) (lf 111063023042628) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 123709890896033) (lf 10469212171)) (node (node (lf 10738630792) (lf 720650713075810312) (lf 10738630792) (lf 10738630792)) (lf 1630279) (lf 2040055) (lf 7822194192156302082076)) (node (node (lf 1318945) (lf 7453250294686092181516) (lf 1318945) (lf 1318945)) (lf 5436465227) (lf 3391773) (lf 8265042159511796252716))) (node (node (node (lf 1122437) (lf 7379562422871689527354) (lf 1122437) (lf 1122437)) (node (lf 7449468967) (lf 936836688792551456) (lf 7449468967) (lf 7449468967)) (lf 12765696389844702937114) (lf 3539291)) (node (node (lf 3288473609) (lf 126458467762266) (lf 3288473609) (lf 3288473609)) (node (lf 1564735) (lf 999907975236206660) (lf 1564735) (lf 1564735)) (lf 16040911015) (lf 1138740)) (node (node (lf 120409073901723) (lf 101164197281800) (lf 120409073901723) (lf 120409073901723)) (lf 48933166964805) (lf 208915397509228) (lf 100066027552796)) (node (node (lf 123705863938193) (lf 81369766215700) (lf 123705863938193) (lf 123705863938193)) (lf 16040714443) (lf 3195179) (lf 900819985864507444))) (node (node (node (lf 1138699) (lf 116560715481146) (lf 1138699) (lf 1138699)) (node (lf 3691421747) (lf 891803990382641190) (lf 3691421747) (lf 3691421747)) (lf 15101305045) (lf 3482023)) (node (node (lf 1204243) (lf 936845487771353136) (lf 1204243) (lf 1204243)) (lf 1581121) (lf 892973) (lf 12483387450)) (node (node (lf 88521223397517) (lf 666609712141336588) (lf 88521223397517) (lf 88521223397517)) (lf 99739700883462732043010058) (lf 3514795) (lf 109961632350236)) (node (node (lf 1417349) (lf 7674638249566820237332) (lf 1417349) (lf 1417349)) (lf 123709085524113) (lf 3391803) (lf 1035933474257109044)))) (node (node (node (node (lf 286739) (lf 15033172020) (lf 286739) (lf 286739)) (node (lf 10994520702000933650442) (lf 104459510726678) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 48933972254741) (lf 3227975)) (node (node (lf 112711552966797) (lf 126456722931776) (lf 112711552966797) (lf 112711552966797)) (node (lf 855785096552530086) (lf 96762929381424) (lf 855785096552530086) (lf 855785096552530086)) (lf 53332690018385) (lf 3383707)) (node (node (lf 14295474325) (lf 8191020976244990836744) (lf 14295474325) (lf 14295474325)) (lf 1597507) (lf 2023635) (lf 1117015861950873696)) (node (node (lf 4228112411) (lf 7674539165976971395084) (lf 4228112411) (lf 4228112411)) (lf 12249124497688531386380) (lf 3227925) (lf 11543150636))) (node (node (node (lf 1597587) (lf 109963377180726) (lf 1597587) (lf 1597587)) (node (lf 11879686285) (lf 855768597501820954) (lf 11879686285) (lf 11879686285)) (lf 16510599366) (lf 3391829)) (node (node (lf 1302667) (lf 136353133035596) (lf 1302667) (lf 1302667)) (node (lf 105015911211163) (lf 108863999901766) (lf 105015911211163) (lf 105015911211163)) (lf 1153045214564941984) (lf 918828887084204043)) (node (node (lf 101165808386184) (lf 7674593206973476683784) (lf 101165808386184) (lf 101165808386184)) (lf 12027736546106338197510) (lf 2023607) (lf 837755296490618908)) (node (node (lf 10625612834976808796176) (lf 855785093665898508) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 5302214727) (lf 3178785) (lf 9150503889449974857772))) (node (node (node (lf 73735) (lf 105565599039546) (lf 73735) (lf 73735)) (node (lf 4362477613) (lf 909815091565248544) (lf 4362477613) (lf 4362477613)) (lf 122610245066955) (lf 3277151)) (node (node (lf 5436219409) (lf 136354475212896) (lf 5436219409) (lf 5436219409)) (node (lf 34638576148527) (lf 936857580050448454) (lf 34638576148527) (lf 34638576148527)) (lf 135805189808295) (lf 12214919222)) (node (node (lf 8043618172539944263818) (lf 891787497708224520) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 48933166964745) (lf 17181671612) (lf 8043618171436002656284)) (node (node (lf 15101075617) (lf 7305604288900155785236) (lf 15101075617) (lf 15101075617)) (lf 1712209) (lf 3506477) (lf 12214255668))) (node (node (node (lf 614411) (lf 9150593969139103825978) (lf 614411) (lf 614411)) (node (lf 12282388643) (lf 891803991590617126) (lf 12282388643) (lf 12282388643)) (lf 14832803997) (lf 3375481)) (node (node (lf 10403094675) (lf 114357464399952) (lf 10403094675) (lf 10403094675)) (lf 175926222913568) (lf 16040911055) (lf 918844280247222279)) (node (node (lf 88521223348365) (lf 6272559594774731063308) (lf 88521223348365) (lf 88521223348365)) (lf 13893214411) (lf 3227913) (lf 8486457122796149047324)) (node (node (lf 6912663591) (lf 936830091722784788) (lf 6912663591) (lf 6912663591)) (lf 1008921229322190992) (lf 3162431) (lf 981894675969933364)))) (node (node (node (node (lf 1138821) (lf 7822257256844736544822) (lf 1138821) (lf 1138821)) (node (lf 837764100167843978) (lf 6493974574551758274586) (lf 837764100167843978) (lf 837764100167843978)) (lf 12544308436063486509076) (lf 3162443)) (node (node (lf 7527046286980976582794) (lf 116561655005256) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1107989974220161190) (lf 909823887658270768) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1585320401457315920) (lf 837755296490422279)) (node (node (lf 1252017190627065862) (lf 74772696449032) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 5033746499) (lf 991349) (lf 1117019160485757030)) (node (node (lf 6375858207) (lf 720652910756888588) (lf 6375858207) (lf 6375858207)) (lf 121509793849485) (lf 3277079) (lf 7527109346167288709164))) (node (node (node (lf 872488965) (lf 9150539923744552026166) (lf 872488965) (lf 872488965)) (node (lf 3288719403) (lf 999883785980543002) (lf 3288719403) (lf 3288719403)) (lf 66526426865737) (lf 3178841)) (node (node (lf 1695903) (lf 8486511196778003169364) (lf 1695903) (lf 1695903)) (node (lf 855787295844155546) (lf 122058139484248) (lf 855787295844155546) (lf 855787295844155546)) (lf 6913024067) (lf 105557411659787)) (node (node (lf 85232590831888008332066826) (lf 792708305771692040) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 13893181639) (lf 1693419988264583256) (lf 1035913683047710748)) (node (node (lf 106113677910173) (lf 101164465717260) (lf 106113677910173) (lf 106113677910173)) (lf 7449731143) (lf 3326241) (lf 116559775957036))) (node (node (node (lf 1122439) (lf 7822338323837052616762) (lf 1122439) (lf 1122439)) (node (lf 532529) (lf 855785095410728998) (lf 532529) (lf 532529)) (lf 999920078253867162) (lf 3440993)) (node (node (lf 14026940557) (lf 936825696562053132) (lf 14026940557) (lf 14026940557)) (lf 106115691405495) (lf 2040009) (lf 918836583665713163)) (node (node (lf 18143888236557) (lf 7674737322161552801800) (lf 18143888236557) (lf 18143888236557)) (lf 48933703852041) (lf 141303889002688) (lf 7379562406379015110684)) (node (node (lf 6644129827) (lf 6493974571253223391252) (lf 6644129827) (lf 6644129827)) (lf 6510223433) (lf 3424565) (lf 981886979388424244))) (node (node (node (lf 1663115) (lf 8265042170506912530496) (lf 1663115) (lf 1663115)) (node (lf 837769598262853778) (lf 999890383050309670) (lf 837769598262853778) (lf 837769598262853778)) (lf 53332690034719) (lf 3473785)) (node (node (lf 14161240211) (lf 5903588682303826657288) (lf 14161240211) (lf 14161240211)) (lf 106115691323553) (lf 202317522370640) (lf 981896874993221643)) (node (node (lf 6936696433977169445004) (lf 666609715228344332) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 13893198019) (lf 3195149) (lf 8486484144393913319452)) (node (node (lf 126455045701766) (lf 7674755343157132083220) (lf 126455045701766) (lf 126455045701766)) (lf 6107603027) (lf 3375425) (lf 981896874993221684)))) (node (node (node (node (lf 1138823) (lf 7379562420672666271798) (lf 1138823) (lf 1138823)) (node (lf 1351106279510458380) (lf 720660608680460314) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 120960574963860) (lf 3457357)) (node (node (lf 647185) (lf 126457259802696) (lf 647185) (lf 647185)) (node (lf 136352328261814) (lf 891817192172601406) (lf 136352328261814) (lf 136352328261814)) (lf 123710025212113) (lf 954848891969896476)) (node (node (lf 10805747849) (lf 693629115311538184) (lf 10805747849) (lf 10805747849)) (lf 115462278529219) (lf 8121147495) (lf 16644104312)) (node (node (lf 12819095707) (lf 720652912099065868) (lf 12819095707) (lf 12819095707)) (lf 990906280989769868) (lf 3195163) (lf 8265006130714777223212))) (node (node (node (lf 4630618117) (lf 9150593966940080570422) (lf 4630618117) (lf 4630618117)) (node (lf 3154468903) (lf 792721501253402656) (lf 3154468903) (lf 3154468903)) (lf 1794139) (lf 3391835)) (node (node (lf 2214731789) (lf 136353669906516) (lf 2214731789) (lf 2214731789)) (node (lf 12685107357) (lf 936853182003937342) (lf 12685107357) (lf 12685107357)) (lf 13208400242012121219110) (lf 119852807651339)) (node (node (lf 120407194837147) (lf 855785093397463048) (lf 120407194837147) (lf 120407194837147)) (lf 15503843527) (lf 140754200477880) (lf 7084369465202851627036)) (node (node (lf 10805813393) (lf 1071933684510818316) (lf 10805813393) (lf 10805813393)) (lf 14966989007) (lf 3408169) (lf 126455380754476))) (node (node (node (lf 4899020805) (lf 8043735281518988918842) (lf 4899020805) (lf 4899020805)) (node (lf 12886352044) (lf 936849888703545382) (lf 12886352044) (lf 12886352044)) (lf 15101305051) (lf 3457383)) (node (node (lf 11879587985) (lf 87968782680096) (lf 11879587985) (lf 11879587985)) (lf 105565935583414) (lf 1949866) (lf 981886979388424203)) (node (node (lf 1279039888305635340) (lf 936823495189987336) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 13490512009) (lf 3318163) (lf 105563585773596)) (node (node (lf 11476983971) (lf 720657310145576980) (lf 11476983971) (lf 11476983971)) (lf 123709085573321) (lf 3359031) (lf 918839882200645684))) (node (node (node (lf 81000833945388945089052676) (lf 8265096213702441074752) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1499191) (lf 936849889374634032) (lf 1499191) (lf 1499191)) (lf 123710025195727) (lf 3219847)) (node (node (lf 29139004465157) (lf 630578720528236552) (lf 29139004465157) (lf 29139004465157)) (lf 106115288670369) (lf 1007735) (lf 1117009264881107028)) (node (node (lf 8117414155484147122316) (lf 666609716570521612) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1679437) (lf 3162383) (lf 9150593952646429409308)) (node (node (lf 3288653833) (lf 999880487445659668) (lf 3288653833) (lf 3288653833)) (lf 14295916691) (lf 3506497) (lf 13690830900))))))
set_option maxRecDepth 524288 in
private def p21658 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b410745358a2e14d2224c541089111162a084448553150c15442a78a860a9a29cc5170a71104628c84108bc719d42f1461d8d0a1a0a30bc6850c39172e34285ca8b4f1a142d3458f8cda163a2bfc67d0afd156633e85588c0719f430b46018c0618022f6c6030bd9177630185dc8ba3180c2e845c38c06170a2d6c6030b59196632d86588c67196c31946218cb618822d5c65b0b55194e333865e8c3f199c30f46158cce18522fac5f50ca518ee2fa863a8c5717d431546098bea1822327c6610c9d18e633086388b6b19842da40138cfe004a303c67f0c0d151e34685468d131a2c2a346838d06151a343c6890a8d156e34385468027156c00945598ab2004a5afc0ed00a22d7a5c0c51b17012fb6293853e963f01d458f4afd81c22bf21bec07706f902660388098812b01c404a41f580b207d20fcc05903f107de02c81f683f701640fd421780ea085a572c07515c90d0602d8340812701c4049409180e2024204bc071012d019602b806495bb01cc56e414d80e605320a5c07302952fae0238af896cf03745b341fd80b207f22e6c5d902f3199c2e6417782f215340bb4be98aaa0b0456f4be789ae0a7a5f2c48b0ca3100422d45f381c20fb22f8c6510be516e62dc866d0be1186e2fa861a8b3b19f42ce4be3804200b40fa4be181d204525efc07303422f3a5eec2e705a52f6e06d82628b0b0ce421640a5814a1614330864f08f12f6602b804700c92f5e2c280a497ab0d7c0324bd381c62f461de80b8979f038c5e6c3bf01712db65b680809797182c2b54bb1809e01bc2b08bb0979319a4301860105dd2f1e2cf860c97272e4c0d94bc581c62f025e1c60d0c3319fc30c4bc180ea02e25d7c04f175d2efe0278063000e0ca25dec05901712eee1a983d89773063c03580ed050204725dbc03701012ed6056826297630e9c027831717612ece0278bb1869a0caa5d7c00700c516262c480a4822f013c08b466b8ade189a2bfc57f01491436342866b0a192eb6027811a975716542d04581802602942c0855a8b9319442e446138bea184a5b6cb6d01492ea6025822b174f076c0f44ba597120bba5d1c0d504b92d860ec8b609743013c05e807d00c62e7e2b7857884170a8c1054b9d80da082a5cdc5c10ced2e6612782ee972f03ec09345e78d0a179a5cac04f018a061c0d78115172716542d94b918156098a5c7c62b0bea15f25c6c0df04c52dc603880d5045e2dc25c5c1cf09692e2633985fa970f14d4347c5470ce21a14341463f8bb2170633385c08acf159c31943f387e612622fbc6850c7d17962f2868f0bee2e1612b82ea967b2cf42f246738cea19ca2c3c587014918be342862e9707146c134827a8ad30bac2b485e4970309a413c458d8b1a19fc2b64b7f879a122a5b5c0d116d5171e10680a50b02171a2e2c67d0b892df633685b896f716cc2b7c66d0add2de60288116823b014408e4b778d1e17925bac0b705c92dce28d8279168214d22bbc67f0aed2dc6025809096df19fc2e34b6d8afe19f42ba4b6b80e2010c04845618c2602942b085888b07160c052460f8cda183a5b4c317065d2d9e0238afe96cb01dc5b1c3bb017115762ae80a48b2b19b42ca455d8b2a19b42c1411d814a160c2ae85950239164633e859096af01445ab4b6180b20a240fa4b5f831a04522cfc67f0b3d182e33e860a96bb02942c1855d0c1e0ca22c0c67f0b012d6e17b82e096b316bc0d84b53819606bc0528b530b5d053e039814e96af03b42ddc0a50b0615742ca81168b2f165c33085ba96ab164433e856a8b7b19fc2c6455f8abe16f25a9c67d0afd2d4605582e4969f01640ec81f48ccb13e42b2c5650cc92d3600e803103d11a06340854682a301cc0a84b4b88720f5c5914b4988da1062599cb330bc907860f08514964f0b0c2388b268acf159c33c4b47810e0e8a5a2c13302b92d0e23983d7092d2d0633885d58d0a17522b1c6730ac617ec1754b3f961600ca2b4c5690bed2cf62b485f705d90a161768285167717dc2efc68f0bbd2ce60f78a74966f06b41764b3587f2106e237810f08352cce34785d2961b09ec2ebc547161a175a598c26703de0a0a318c6750c6118f631e868f0b491916322865b0bd52cbe347863c965b072425a4b2b8b522ca633a85d6964f0714043817c964b118c1ba839a964714cc24b83f38ce619d432b43e987d202b41f94b2183ba076c15c4b1f83b608a410b44a9863212a258ec2bd057117be33e85ee96370b042a74b1980b614ac1a04b178c222c56330859696270d042648514962306742454b0f816202d40194b0d8cea1a1a585c1dd0a2910a6295842900b60f0c1a04b09879a02e2583c469073d192633e8648960b11a41d14b03815202cc0e84b018f420af44264aff80ae0d840324afd89462bee1df83f095f3015c06d806495ef037c17f826295eb0f64305867d0c4512a603b83c306f910be217850f0851129e25484a70a9d2bce250849f0a9d2bc61df83f10156122a577c057077a0d741a04aed8a8e0bac34186850bf12bae238854e95d3110c573c5470c7a1a3c3404ae583be085a571c22115c3151c2e686670d112b7e234854e87cf0f7c1f380b895bb03dc0a64adb8a2e10e429c45378a2e148429b43ff87fa0ffc01942a58a8609ac16482a483fb077c0fe4ad984a6139c1104ad783de0802299c5170a65) (ReplayFast.packedGroup 6 0x2efe2b88611069a2efa168c18905a10a160c6818f0509350659d82ec9a7f03d4078817a9a7b11940c04d3b86220d1c1944b0f961e0d0269cc3cb068134de2658cca95d70afc5754139888204e269ac4030a2934ce22884a89a6308fc0f8436d88c60db42434d2f81a20192696cc5f0a7134ae162817d187634a607781509a4f015c0e781269a4b01640fb8029017118f631e815e9a470aec2a74d2187f2347e29785149a3b155458d4ceb8a02140c6754d1b82fa05ec0248094963f2c7c2704d1986ea0e821c8c6870c3e0e421cfc54906de0e7a68bc2c5011e08d2678c51b19e134564948a590692296a504ca0914a60a0453c4d1388e6126a652cca5093134460e781289a1f073c1864d0d87c212d2685c4e70c3934260d3815c9a0f09ec2ee867b0a65341603880750469340e233854e9a03099c13d4cff84ce33f613d85dd0cf633e267dc07100e611bc087817e99db0b0c038807319d933e6290853499ef0fe42c2c52b0b0933d61338b7299e7119c2104cf18bae2e02677c5d517012e1e28b8b8699db11ac0e4817c98d3145c21a86890ab618cc63449c387ee104a4e0c9c112ce055c4e14ceb882609ec31ac5dd0c6933a600b802903d1339e343856509ed1996332868699cb01d403b84e099c708d4053826299c3150c30e4cd38bba334a66fc26916192e7e01b8063173e197a66ec52104d60b2414245678ace104a66dc15b02aa263a66cc5650d0d31ae635855a99af32142084cd58a4e154c29f4cd38cf614d2668c159133d333e0ef81f6999b2d5408a41e383c61452665c1d903ed332607183ee998f12f41964cc58182032c47b4cc3891e11ea660c0df033602e265fc2ff04bd32f606f8cbb833a02e265ccaab06a62ad265bc227196b076c10b4cb387ee1112658c383070225da657c25315d932b62b2867697972f2c1944cab887a18ec2b94ca980b610ba653c0e101a625f2652c6590d112fde0208bf69947103c21d458d86aa103c2c68062976703a407689688b1b163408345bb81ea05422d0c0510b7504d60c68bb30b4204d2650c52d0a29022612d82c1011208d264fc0ad03ee006c0324c8b8786322a2aec1870aba046a64ec19f055e0b7264dc2c704120aca64cc0d50129325e59485fa992b11c4047818098230c3460884b49927119c20c4c9181de052a647c3fb0831323606b83ee99170c641a04c898d0e159427e4c8784ce177413c4c858c661a22641c46107f6107a627c4e5189d3206297843098ff0fe420e4c7d8aaa12aa63dc375185d31e62f48b29170531de297829098eb084c58e430983920c22639c46306ea1152636c46518d931c62d5868898df14bc2154c6d828a115a635c6310825195e32a86570c5e31a633984130a0214ca1c7c3d509ca0e3a633c373006531960a28c638802115a630c2bd0a9d317e5c482ec8373071c0dc80b898bb040c0b04c5b8426137a62cc54709fe14ca62bc68104d22ddc1544c5584260aca321c61f0c85314e13482a8989f01bc0348c4e98a31a3c2994c4f87aa0e3a626c06b00d2312e0d6815e98930fdc2244c47803207a2593c471164e0b0c05c807102f93116231845a981306bc604807c854703841514c4380a219fc58b81148ceb00f402880bf188219d42c885749883056c03e42d184760ba41684c3f84760ba42c385f105a130f60608385007e2c4a61dc46b030130e601d834906562f2e5e58062986f30d45498355151530d61a4834f151d12ce0218092890f121c2008454895b12cc2a484ac986701f460481b09863064c1408114985f100422f847d08a930b6077819902ca052a615c0c3007e0e240404c298296053c07b8454984f038c1304c2586361452182c2f318390bf618282fd0a9d308e1de834098430fe420c4c1f87ee110a60ec0e304c5306e1d5857e85f70bec2a74c1980c6305e5cf807e982b2cec175459d85c20b8c15f8c148547128c0e8420f854609042ce85c5182e003c1074c178546063c09a4c1584da0ae2609c2d9017130460d18bce981f068c5844b4987f22d22606c49507b1302e1888328981315dc2d84c07879a13c2602c59d026d300e1c4807e95ff037457f4c018ad62ffe2c88bd297fb09e42ea85f905d52fee24a81b08b2f2de42cb81f082eb035c0ba839901250bd617a854e97f313142784b598afe2d625fbc40f020d2fd6238839a97e72c840f44bab96f22eac09b4b6d96da162a5f8c02303d12fbe15082dc97c30c441954bd5894e07425e9c18d01da2de25ddc3cb01712ee631183d8976f174c5978442976716545bc4bb18a8e18041764ba1832215fa5b6c59116f12da61af8bd8852b14bc14b428f851e144414a4b1380d22db2346c05b16251a2e1d78bb0885310a4215420b80da082a342c0c917751a0e1228bb88cff0ec45b4467d80d22e8233ac18717c119b602d8bd48ccf016c5e94117830e045a330c3a91765197e0348bb68cb701340f44063809e018a223c541088d110e2a08442826b01ac09a408180d20202041c06901050836036820c826f01ac09b413980d604e2195c055065501f6034807c86d301bc1b4432980aa0ca2197c055065d0cb602a832c83e3014c0f8411980a2046208dc05102350456028811486cf01bc1b3407f80d201fa13dc51b04f509f628d827c882f146420b44158a321052209c519082509e628d8278841f)) (q (ReplayFast.packedGroup 6 0x1f3a6cdc433086a1fca695c46b1a5530ce05f8c32977f03245df4d99880231ba6cbc0c50361330e1d58cc298870654621468b81921a2a648c0711921249607589248027014c0094139832204e268cc4631a31331e1db8cc69807030c601413581da04d2620c03d1881082e120820a8cff015433f467d806e19f26c8c4651b210d9e1d38366985706846154d958342248a083c03d020d2d5e2388b56998b031c6624d9383460b8a632c46518c90a8e0ce82a28cdb036c336465f817a197a697c55117d933560218d2e853b0a7466a4175809205d26c8c14508b1363e0a28d8d88ae144c15c4d8b80d601b46294d8987aa125a6c3c5410e15361628882b29b07073c2574d8181f609f26bfcc25184535f61be84e0995b13f465685389af7144c1494d6b96aa018a6aec0d7012d35560d1848a9a63074c6984cd1809a044a37ec6fd19a2287a6a1c467083d32fe07180df0959324602b80d1161112ce06884b2986f0684648436786260e041b34c35898a34e2618c0f708a60542615c3c51af9302603580ed031a16025f8c311075230ac2bc860f06512e5e238818096db0d144b04ac982ce024a54ac3f70821254607d8cf2924711440a6491b8c320da2489c18716d91c3e0ad83eb817e302203ecb17065d008e03e83eb069e0d241a68ac9004603ec02b8923024d1bf60ad815513210fae03e8057152a0d2c1a3895100462a5407d891312360d0c05a80a907d635d46a986fd086610dc3874a95804603ec02b8a95024d2db606585a0952b01f402b89231ab929be177849d0cb217fa4ccc50f0a260a5a4a0c3451281252e0748b78926706545bc46fb971214e234fc195022901f634f807d00b61bec491c9991237128c65446ff845a0e6237dca9514dd1a7e4898022873300545f8407d80b6015c011894300fa2562083c15b020d0c0e1158090802701b40e98012820f02fc03f407d80ae016c03e840f129d01f602b805b01f602cc01086ff00fa23ec083891b029a059c093410780ae016c07d86ff00fa23ec0548015020e024c04889130d3e0e6402d842f1aea1bec09986d9057a153c18184a516050e6602d8057073235aa34fcd750d3d244e02b8b96820f015c02d891301d206345bc85930b7a054c0838041129d01f602b805b122603a403e891b031a2db4492407d807a015c02d891301d2016449680b3004205340a88153020e162c2c785910af230c45bc894b0136061c157807d124624cc10c821b197e24e237fc05b190610bc23e8d530dfb1bf421c86fe924b00f40ac810692432484492834512452d06295843095ab11e42fa859a8603353417dc30105f52b4e2ee827c959b2de42cd85f508f52a4e2898a6b8a2210c24fac9f512860d5455249f5869e0d1c4a0402380461c5e2398ca8894314d45a0827a893f155417140238e2e008c25089f5069a0d241a7849f14d62a4c55a8af709692a4e1a68349069e127c2508a931555127e566849f159129ae01189f5069e0d2402c8a6b03fe30d2538c34d159127d6011805b13ea29c454ac35506ae2b0a538c05b14df2b3c1a98ac493eb008c02d8a710e2e27d402c8a6f155e127c25081ff152929c638b802313ea128c02b812d00460d5438b89f5093e128402d8a71152b30dc549c2fb183929c602d805903fe299a4fac05b15a60d5456344a180b615544fa8a711526128460e8a949527016c6a68a9106ae2a4a538c555069a0d3c53884a11a9a2a62538cd5515a927d602c89f5069a0d3c0ff8a77094229d24fac05b00b207fc53884a113e9008e02d80570046350c4ac8d6b92ae0d444a74d4380ae350c6aec95f068a254a6a1c057121f0d2c1a3895080471c5c4878ca900420054011865b15e60b14523c113148b0fe464949ff948a0d3452347178e2e1c424fac05b00b229bc6ae8a6c921f243c02d89f51ad627ca4fac05b121e27d46bd8998921f243c1a189ff1a860d241a689ee93ff243c1a4834f069a27fc4f78d7b80ae35e62518126921f015c4878d790686350c6b5890a9af3015c09384a3121a0d2c48549638c22183c58a858300122de238bc48d1af20f5c1a180b50152016c02b871707e2255a38bcd79068602d405483f107ae354c05a805900ae24bc4af84391af61c5c25e84f112c535f6228848a9af335e41a7834907ae0d0c05a80a907e22b226bccd531af210e438f4d7987ae0d0c6bc4d7b887210cc37f852b1ab135e605a80a900b60fc45674d778baa09f250dc349155126661a18d429317262c50d81591331262e0ad8155131535d61fc846d083d35ce1ba84dc9ae30a04122855c96af023c1d145618ac20cba48cc31706cd24160c68b56920719c447bc5d504f123d647a890511e6055c48148f591ea23dc0ac891891eb056c0aa88f49adf359c4a14d51857e35426b6c03b00c60c94303856c8d9707bc3654d6b80b635ac4f6c34d06a627b26b5c05b00ae35a64848345120d359e1a68353154935962b5860b06512ff61338bfc9ac717546b0c5f91abf095c1774c39862230e26aec05b00b2015c1a583571259355e05a80b300b6355a6adc5271ab3016c1fc842c9aaf10b4200848a9aab307454d4d53995202d4059805b0916149c200842c992b0b1464a4d5188ca05140bd4d4f8baa09ea6a6c0a904c5352e15d830a9a9311942a74d478c6a2e0a6a2c1ff14f9350e05a80a907e1) (q (ReplayFast.packedGroup 6 0x1ea63d487bb08661ed2012c02509bd394e138803294832a8424a8a40827704ec08481b502ed3946381871f086a1c42727c52f080a09c428a4e4b830205fc0da8150901b20347254e4d98de10bc2018340852714bc1494d9b90ce2e044024c578a36315a41bcd9b106d392e45088bf0866233a724c46b1bb1215e27288569c8703c407985149bab03dc28a41bf837e37526e9c471074136de23284549a57100c18f481b84d2099c40d4d179b6e126a012c02509c20f1c16288cb09a6130c26285570a9e11942388cbf86fa0c7421648cb9b1a1382378c1ef1195009627083c70fee32fc37881e703ca13c426a84c50049120605982e1051d009603b802506f6378423582c5037200cc2408143010a05f2012c52d00ee0df4012831d1a2e06e405c80851a55120623580b9027e12040198d9d8812115a69fc4371009345e24284308fe31fc429a4cbf811e345c1ba82630156071c69546f18fee0b1427081e503ce0f1c03b8cbf06f634fc2048033004613c426a86f09a7f11ac1e380771b1a130c28a82771a7e00840dc4d8d878e13c265fc3c706fa00bc18e82770a2a130c2784ca189ca1ffa535c4e5170d1fde16282131c861fdc0a284651b1a0adc0d1859c8fef084c26f84e1078e29ac3fb8e4309d632fc23784f109a623242a08ca0997f32fc721821309be13841e382c50a9e155c26984f0997f084c26f84e1078e29ac1be831d0fee390c27582c508d6376446485410832328645f88af1122146427282570cc929ae721821309c201dc162808f08e2079c68b837303ca098c05480df006605040be47f79c86084c26f84e1078e01dc1b282c506fa009418e8ca114d611ac72582651c9208bc27882630372135461d817d01f604c420c8cbf08e61fdc2238641165219cc13d8d9d0a691fde3fb8dd31169392610984df09c20f1c1be82c514d6009403b8235010a3922725c2c5163a0acc09e82e29c9313c426a80b903720fb424284ac994309b465084f094d7084c27084df078e0df4721831d004a12a472482c50156122c53547f79c9613946e587f69c97145c62c88089c93084c26f84e1078e01dc7258b1d0a220b1472582b7181e10c2721c21309be138403b8e491c86084c27084df078e3904162807706fa009460982b71c9704f405c4e439c86084c27084df078e3904047847109e213541f883a29c933904162814508ca363415b8e47981e301c722c4d51bc1390e2358d1c9c830b14042825b046938fe0a2845a9c7b02ac17143dd87ca0f7405c4e3b99360baa71cc435100938de31684129c6b051415a4e2b857e051463284891c5532ce5978cb29c6703ec2104b97811a2e5a5e4cbc909f938c6198831e9bbb0f6c6ee4e2f816e0fba716c40306660c7a27cc25109f132b61288cac9c570b8c15a4e2984a613e23cfc25104ae1e7a652c4351949389e1338b0c8ab31564302832495cf2b9c65949138a02244a62ccc590bba09e4283850318a1389645583211139388e238808d0745203640688bb0872225a110c2510441366e41f84331059203621a84371139200e133852105051fce2ab8aea8fe3147c40847ed8fda1fcc406843310051fb63f88d9b08721fb23f8c7f1086e2002710c835086e20aa00fc073003e386a70fc27305653876290851f108513de1ea84f68d1f145c3474e1b856a0adc03a82729c3301cc03a82b684e709cc13a80329c2f01cc038817e961b146c5864c598cf6316270ac3a101ae0fc2709c5010891384607d8ad09b3f367c2224e0f84ca09e2585cb0b03d132162908c849bfb15046fe4db38c3a17e41774ad19b6613fc2838d0695970124048496195962b441a489609c1b370429c4563858e158a24cc1ad0931382e28d85a90b5a2ca42a3850704f536ce28b8db29c13297c0ff89449c0f145c6284b89835a2e221f9c3f30a6538162308c8e9b6732142ad85031b65380e07d841e990f146c6434e0184da14a428a45638ac614d26ffc31d084d2d1e2388b4698d3040c6344dfb8bba37ea6fec3f7122537ee28182788f97147c3e54cd788a61452489c51919ad240e07489128a6f240c29b4df9857e153a684c5ab1a1137de21a8c849beb099c13c4d8f88ca0afc6c74ad395a6151a643cc870a8d37ce1e380b89be310d46f7c10319d5368602580929b0b10d4675cceb1b4129ae6408a6b084e0b8c6c24ded8812052422b4deb8bb6177431985470a0a10526f4cd9f0829321628d8c50882f321420b4a6b9bd2067c53582b89bd329ac1594de7963a0acc0cf814c9207099c4814de58a5614526f1c3bb07e1378601186f09bbf03740324ddd87c602e26edc1a705d937662a8854e9baf100c0194ba5974a14ca6eac1b50171134629584d09ba710dc44d4dd18a86337e28d8cde9b9f2b9c6244da18a6619c42ea862f1b41373607083f09b97240c29c4dc987c212aa6d3cda70825371e081827c9b8b321420a4dc3965209f26e0cd770ce136ee0818dba9b7f101428a4dbd880a03e26ddc1ad1b73340464bcc9705dd2e261778b890a6932e665c89469667314c5998b809b6f13d41774db598be14da6d9cb2904f536c628b8519100536be0cc80b89b5b2ca4680455d80a215726d5c257191136a629385148d3b008c34e4da78c6a09f26d2c1ad02b9368e0cc81d09b43104c6cfc50b04f5315e2a18c568d1f1a3c29c4d9d8a42) (ReplayFast.packedGroup 6 0xa8478dc15302953b8603682410b052f1611c823f12e22f144b74c0d9e1a03341d38cb112fe303477086269d6308dc11c823d12de25b475889829e3313cc4b84f1785e625ca78ac3ad13052f361da8bcd13013c4e5c68f1185fe25ca787c12512e53c361a5897e9e17064c4b34ea39d463c261448972993b09fc4b78c9d12d13c1e0ff88f31e0b13cc5b3897c979b0ebc1d4897b12fa01dc5e64f03830e259a780c96b01ca062460789749dff0ba44ba4efd89e6260a538cc3912ed257e261851492a7257c538895292bf0d141a4895e884b223c43982c910850786211842503c13bee441888d086a224277cc0c5035d2c7615e8b1c9def10d43f2843502061d6a77ac8810eba040c3f4482d88ca20b2779cef313ee0e144be4ef387120e044bd4ef1830e046a5cfc0bd173d3bbe02481129ddb16844b18eeb80220ca258ecb1d033e0aca774c1bd095d285e2458a1701713b9e07a814a89d320e443382c91105088e27482229dcb150c42a4ee3835a2d1275bc3f91bc939f61ea849c995f040c58646fd8dfa3ada623c46d1cf9285e05880af00ee01cc62349d789ce32ba4cac9d7132a056450b4db38a8606b46d94ee18c1e354a4e7c07500e609b458e499382b2264a4c5c98b139d2f1e0ab81b08cff19fc5e381389dbf00c40178276988b00bc2038c451d5211520a4c02f042609d462d84e1163a0f1c0a4837c8ccb145c33241d583aa09e267ac52119e93b7675780629db703140314ed98c1618da76bc1c9095d109e23984269dab182c3024ed381922f2a768c1bd090a12ba62fc52118bd28f60208a3c85a717c41694ecf8a5a0a5a31fc63f04013b3602480989d970f4c27e4a8f86a62a3a73cce7900653b261e68cbc9b230dd46c84ec7879a0f1426e4e69834239a2762c40106393b0e1fc8e729d8311842a74ebf8a9a08d273ac0431ce93af61fc8c6e99af335c15c4ebb84260adc15980f51b2a13824c3c15b02aa261a744c52303de3a222b4c2a5059215a250cc4ab01c212ba4cbc5190c3926264c4815902aa265a4c4c98902b628624e7c9cf12f127264e4896c9397055c4e54eb9803a019275bc97f13a6055c4ef49d5939a055c4ec49cf93b6055c4e749c99392055c4ea4b0b808e2c2a145c1fb03ee0a2c0f04eb581da04da759c2c302f93ac60ef84c703ed078e0f182169d5f15c431c843a9d5b00dc0314eab84d60a9a754c1a102952e4e0c38b9302293a9e304857c9d4b0b147244bfb819a2fea751c1df03e93a861ae80649d3f2ed42784c0d8696303274ec3b9075a125a143c05100a60a1a74dc37518893a661e2837c9d2f144c288842a8c9711e409b859f0c953a561bd84549d2710142164c8d872a3232322c64508892d8e0cc807301c22d8a748c19902952d6e0cd8b5a9d1f05a40a64e8d83c207e2738c03901d6055406281371ce2018a728c195129538ae1da8d3a9b2f0ea469d4bcd81ba015c0d18bcc9aa70ebc18b832898330d541c28c18960712440c58d968b1b00e42c64a3d86220d1c20783229263035c1dd8395012600741be4803926217e238bc57100c502d60a285130569008e2938023016a2c0c2978057053e04b205ac0b5166a394205ac0b51aa61c7a05ac71701691c461648656816b008c374852f00461c44295851d0a6619e432c85110932200c36780b50166016c16486a50dc610bc715848a900714cc33785df0d9e1c6436181ef1005281e15f82b49263179c32b46cb8206340232bc269054d008e01180b5016632a4702848a87e7069c1f940238a561c445038719004628f465484730a5e0b9c02d80570042005409380fb0226054c38184350cae24c424b83cf06c61b2a51ecca9034e11cc28e870307e710d41f94a078a4e1c7a498c05900ae281c4988a3d018a061c0d785b30ade1654031800316f13a2e49484bd1285159e2b385329d1309ac164828298ab0af462a4e87899a07da6e9c08f1ba538fe2328e3e9923068c6484c41817e3102631c45f18c536762328d9c9d0b14a42a8829b0a7d2f5606b8bd49ae3014c6b84285830a0a1261fc189187d258e028896297970d4c01d8062977f2efc1a68b15022e00440018bca9d0701ac4824e81808e2cfa64bcc971705105e28c84169cff040c5c14b2b96562e0a62fcc5f0a6939f60388077074139ee2168e61085539e63dd8e528b3b143c28880f8803f0afc0398075015e167400f4e7784e600cc08481411b7939d60688094906f119441b4e738a5e10b2738c59f0ad930ee16181c9187520de6db845b090e068405c4829905220da548ca911121386e01981411c3539be13682929cdb14bc69a45638ac60a52631c47d18c539ae2a0854310d536fe2958dbe9cd3068c15a4e2185921f3a706c7bb1a3d36760a18d9c9a3f100468f4c4797ca1162601c0fb1c1929ce01f8c0292bb00b4623485394e625740ff8a9690a32144429843710c1214621a8850863b0c741be48299c4210e44144e67928e2a040ff8a609b63146c6d84e6583ee0a4a731ca2705d2287a730c3c906812a4643a82c91089240e49d8a8d06922a42416c13f08ad20ae03783b3120520a6414882b086a20b272fc52d0f76145272ec4e90449396e0c385a09cb3093c10f48518872214272bc1a3085d395605582e09ca714bc6df47a58f4e10d43d24c518a2e387462847bb84de394a240c0590901)))) (q (q (ReplayFast.packedGroup 6 0x186e33088f302322c542b881ff0c3625c404f85c48cc304642cd862b06863c3c1ae896b12fa25dc4bf84951de2303c4b885c51d463c5230dc35b08ba25f208cc96701ce04622e2c967013a039c0178021004e018405c8f1f0176037c479896b030e045408e8b1500d600042b8896900c603d407b83430d19168e03e8e871305133e0168f26899b09c46de43058042009c03080bb03da02e41e0897c84b7133c28a409d9c9e2f8c4b6823f12de09144ba809d055e00bc0138021003204e61398dbc813b25b411c897100c2009c04e824512ea008405c823f12de00b410b825b1c9e0b7204ec02112da0c144be823912e209144ba8247130602740738061079a260409c82e516b60b8413f896b05ce124c5c989668273091c4c183c712f60f344c08021060a25f411f896f048a25d407382a1055e25a422081390b46186c1b38976860b091c4c1806107822f12124c05b0686123c0f681910316065c4b4896b12ea01cc5e585730c563bc41e18cc112e20ce41e184f309e2260a121c04f091e0eac0f6857f0c461a14778837f095210fc05241e183c226044c181df12de090c03683ad03da00c4124834106be25dc479804f12ce06545eb42498786138a03ec3ad076e0ecc4be897912f601dc33340038326000c5aa81ed00fa018a001c19300a207b40008007000604542cd85951996184c25d866112f213344c183ad0492160a105c05312de01b42b5857f035f3c2c4ba40138ada0c141ad897512f225dc12283111e6a25bc0e9801301ce3cd44b7830512ea15c42da856b0b8a018460e8c2715ee0b9c10c896b173a082c0c482a112d23c6c0d74c398926062c4bc83a91e5a25fa603c07700c20f1478f8077180e260c4bc897711e630e425d84bd198530e61d481ed1871301e4bc8c0712ed3bce789896a980f01841e28f1f11e60ea40f68c07097630e2607c5f50c2625dc6078d9712f1303e1a1849503da303c4c083ab031635c61ec837f1ae212a2607cefd068612540d381ed079e016c125835f11e603944bb8bcb0ae215cc2da862b1de201dc7808c0f1dfe06ca778c1ed079e25ec77983a707b13a8e1e580611e3e005c3364d71887e11e26b5cf171719331e121820c996312ec6588cc3999625b2658c4bb097a2f766038982976703741df8f0f12d6015c0308f210171258e4b18328822f045c00e8aff0ddf007433689711d623c3c4b580cb063225ec037897712fa0e7477983a712fe12541a883d90dde188c781857e822f398408b82ad899625b208bc3c912ce108c73084bb00ae01845b3897d022e07b4262868d1306091c741800f12d225d40238073055a397c172411796ce25f41d68c3513050186030811712fa25fc1a8897680fb0d4c4bb406192fe01844b6811712fa01f41d58981034625d44b38281033a25ac0d08bb303da12546588b9280fb045c4be818300fa25d40cf81a312ce2ecc4c0897f16f2166c2fa8cc280fb045c4be81ed00fa2f744b34cb181560b9c174826312e12f76030896d022e25f40f68245001d2f5e2c1856f1795224e2c1856f08bb2f2c4bb41ed81920334751407d897601f44bc81ed11e60d7c787896b00fa25e408b897d00c225b405b834119160c6c4bd839d00de32c44b38d7112ea067c0d1896908ba2604220889283db2f5c03081ed12d92f5e4bb811712fa01844b6805303062f2c2b581ef0b2215fc004811512cd234e036806f12de136c4bd4665868a302a03ec96712fe045c4be83a900c225b403e896b1e1e06640cd88f312d225d4064868280fb045c4be834b075201844b680530306234c066849500fa166c2ca86130c5618ec1948cc707b210f400684e50b0608e4332407d80c225b4778807d1e61045e08b8b6711e5045e5ee89750336067c4b5896717662f5c58a811697af2f744ba81a31302259c0cf8bb3033625ac0628d6b1e7625e479c896900d601844b6805303063cdc5eb4f3987720ec44c18f3912f53cde030896d047e08e479b4f3b97ba25d40cf896900d6066c4b580c5034626044b3806112da0ed40ff890512e208fc79a896e9ad70d0c4bb803b1ad624ca5eecbdd12cd3ce618c8c3497bb01844b682810306046c030896d050209140c185990be207fc4b88bdd18393cde4b789711e6b089c6134f3389b625ba798c28112e93cbe06580c71d4725ac78788f280fb060c0cf807d12cd157626581f680fb2ecc5bc406192ce2d3c0308ccb0976131c265898312f20edc4bb827f1e1e25ac2ae897d06c201f22aec3b7062203341a2855d065625d4308819f03462c545d9869f130129c61db898280c3332c0308966865b03145384061898e260c2658979076e23cc5a78979130612ec0c1827f0236166c309832d065e01840068011023a09241218ea312e93cb6715847b0c9e18422aec18304920edc4b1855d00da3cae006896f065e12ec6674f29844e0982793c27f03e93a8e751896e9d7308ec12489711306038c1e08bbc86d30e9c1898368975b0ea4313860f1a7501f606e8f0f12d6061c032897700360c440fb84bb00fa046a2cbc35d1d722bba007c19300a20a040058583023a2df400781f080170024005859696ab2d545d64f25832a259a729c02d01ea1454729852b03f13c8e06e8bd8993f0d7c2658c9f06813c8600b8077014e25ec032836112fa0d7c60689789e3f015c06d80b89e3b) (q (ReplayFast.packedGroup 6 0xcbc4be81ed060a0e4c4bc805b12ee00ec19b896f00da08fc0e9824313020f2405c807300ee25a44bd83a7062630244b3424392ee25fc1a1800d11e60924121433780b6018419b8bc087270c044b6832f12fa08641d48cb10726089c4b74393930207b400688f3009e01b411f81d31e2e25d40cb85c6860b0c044b684bb060a25e425e8983044e232a182c4bb00c2322c18283930796260a1c9c4eb09b90c1602d830501710cbe25d80610026260c25e8979077a199c1ad830580560d02180c4bb19950bde17b896a85a303742cb42919e5225c2146c2610432331a0fcc1f9029500365b382d1130600344bc835f0dde30d2006c29112e23ac44b38b6712fa3c3c4b581ed12fe0ea40c3834b051a003477642d185223c144b8428d86960a32148c0db17b225dc5b3897d1e1e25ac1af8979187230344c08c0712f50a360c3896285170ea41a28be083bf260c1e3897b079a2604786831700de01540f683a503be25bc11b8f2516b904e609c83cb03c307842ae41398272018469241f985420b4209cc1fb01c625f4001c97304fe0a244b3800312e9004e009897103f204e409341f995fe0d8400e8c35176610ba09cc3c100c23c3c07088f303fe25b408cc4c71a49004e1e080e3013a004c08bc02912e60bec60e4013898e25b45b388f3068625dc01d897315ee25ac06280131db502761e084f080530fb423483f0801f3c444b5400b91e6002c007897100b625e41d7897b12e602a41d286ff06022bcc1c983ee801700a40308bcf001500a60028029002e00ac03b897b075e25e4262835b161d003e02c81ff12d9002e4798971074a07fc4b684c709e100160308027004200bc0028979023225a400583a5076a0ebc1d4898112f625f4228837d07ba30aa005c00f130607e44b6800b13020084013809d12d63c3c764811711e50276007898311a6002c4c0813912ce02740738e5a801f002c4c08139023225a4002897912ce02740738021004e0184145897117be25f4007896b030e2efc4798f1f078a25ec03785a0801f002c4c0828b12e2259c0fc896d027202740028979097a003a145c1f91e0e25b20fcc11912d203dc72941398042009c03080bb03da02e41df897c801700b4005896d1e4e002c4b6813912ce06540028979023225a407b80f5013a039c016869f0b36184c145811d001a0cbc25d81f9051a1452145c02d052104e6005896d005a04e41458291899a12ec0fb428b92ea0a2c002897901ce259c09c869f0b36184c005896d032a04644b480f5013a00b408e800d065e12ec63b81f8851700144bc80e712ce04e434f859b0c261654005896d032a014404e828b023a3b84795428b823225a407b828b0976133209cc00b12da09fc0028473023225a407b802d168207e2005c96700160a041488974801700144bc8139130612f44b38195013a039c266800b02390a46148897100c209fc2d18972801f003c6b589748273259c0ca809d01ce0c1409c429192ce065404e80e71e5e3c1c4c1813991a6168208cc58912ea133c4b8829112da00144bc8119179a0ab208cc58912ea009c0108061026200bc00c811904fe04e4172411980d6259c0c684cf12e23cbc08c4589899e16744b844cf899e260c4b3806b000a25e404e8021004e018418285890172038c4be83a912091626267898312ce0634035800512f2014404e83a5078e0f042c4897b12fa184c18b8f0d06511676797829112da259c341800512f200840138061074a0ea405c897d01ba0ab2267c00512f20a444b684bd12ce039c010802700c2133c2ce80bb03da3cbc26680b912fa25c414083bf077625d44b9898112f60bcc5f7867e8b3b0a444b6859d1e0e25c22cec967052225b42ce8973050225d426780610b45167600285c512f1133e0028979076e0a444b684bd12ce0634035809d01ce09fc08e84cd800a25e44b380e70042009c03080bb03da02e44be83bf07762604621897a852304c4148802d099a07e2148c02d05223c240fa42918262167401684cf03da3cbc4be897103ea2d9c60e8271052223cc17f80c512d5133e26384cf000a25e44c185c5876e259c035818d0233039c04e811c822f07fc4b8400592ce001408c896d12e60a044ba827f00c2045c4b885a385e60b8a08bc117055b07fc4794119899e001208bc119067200bc00c811700ca02b458c84050855096e0fa896c823300bc08c834104b60d6c4be425b8232259c010802704b626041568187032625ac4ba8cc112e213cc5ee42ad855a23cc0f6896701ce2de42afcb150ae21172156c02f02320d7c1a0425b83da00bc08c834112ce06541d5825b06be23ca12dc02f02320d041a18967013a039c5bc85a1162a000438b411992ce027407383a507920f0c1de898112f625f40ca806f03da1682002c967013a039c00283a507920f0c1de898112f625f40ca806f03da0472002c0190c3600144be81191bbe23ca08cc11912e200bc30d834103fe0ab208cc00512fa009c0308666800b00bc30d8341097602740f6825b130225fc08b88f30b8a04641ab89710b322c542d1855f0ae225b4031800503e1171608c8b150ae2171212dc1ed005e186c1a084bb080a259c04e80e7032a0eac08e806b001625a44b680f504b5186e08c8b150ae21984479861b12da168c4b8835b12fa1716797845c8b4700b403085a30b89) (ReplayFast.packedGroup 6 0x186a4bec75510ce37c443a497b857a0b04272897b12f910a6214845492fb25f443e497b857a0b142728e0512fa25ea4c1c35b085d2606219855987ae15624bfc257192d25f61ba8b1e823b0e9c08e497b914a1dac3ff885d1062040c13382c904f6174c2ea8b770bf21c441768131035a318c45549798a9a323a214c401085112c6631847d1d2212c24bbc0231aad25d6346842c8217042c0888032906f061441b497389ce38a24b8c4691b9125be0c28e70866f00ec19b437186e231124b6c2bd1d7524661d7891886d30e041b4467f8aaa19fa332c3a90cc90976071825c92d702f4756496987763232015c0591781007e015801e85f7059417d496780ae3a024b1c34517e1256615f8e1a92af146c62c4953863237fa4a7c5191bd5243e2738cac803f005c00f490588d23432479c4651bf1234e5dd84dc9127034c5644881809a2cfa41bc0bf178d1c5e234839a80530684077816b00511bfe2878d7a83db07b44a9834f121d07b60f686ff06aa0d444ab46ff95860d5c4a741ed83da2b12377cd6f15591a7e5b38ab48d17380c568455984ae29ba25cc4b90ab113de27284f683f3155423582c3182207e2341c46b165919fe2358ed68ccf139c2ad41ed83da2b3a110c4e70441198650c83ed0955186e081815c8be3232409987868b93118c1b883a08b8f14ac21645c59106040c3af45a3906e0de405c8489105916862938ec50a29167627884dc8b2f2904551458d92ba33422c4cedf1849161e28c8c6a85af0b5c1368c768ac306b45e4450d8a8609ac286455f807e0c8c753807e8abb2204271c29b17d9133e0c381b080fb024468c804b045601f2266c5551a45124e1da849106523b6421d445d89520e4c1b1444b859221e21c9c3bb06f90cde1aa8b0316f63b6a197c0eb0b1901260be804902f50cb6026804b02fd0cae05380af03a10c260798dd6860b0af410981490fee379a180cc7116890bfe077814c85f703bc0cc814c85ef012404942f3926a29fc1a98a7a840714d45cd8202855b0b140bd429188060cf4216428d8a96153476842818492231212dc485085d0926404824904b6291445a425b8a3e231c21b84d5113509262818dca848701dc02c8df2843f01dc1e28cba84170f8458241f98aaa0b0c18441ed92a60d4c4ac41e1843e077e2e68278832f13ac26f411781da2eaa08ac21309c102461ba84e080fb024406b8b2480c3035c04840138a82003e28c8ae6801b0eac0cb857e801703bc747400985860c2a002c0cd1835000e1b784dc80030004001896d0472091411f897112ea25bc4b982f30271000e000800f014e00344798061001225d475c897d00062d3a000c00b12e2003447981ff12da0014000400b8002002c4bc800f015a018403e8bf91305002e00683a9076e0ed44be898300162602002c1d903ee34dc2638a7112f10006000800512da00267848b4e800b00044b3800f01760034479804f03fe25c44b980e301be0bcc4be896b030e00242bf856b000900264b3800f01be25ac0c3806d00d632740ef40058026003a000c967001e02ec00688f3009e25d40c9800512e2038c4be800112da0a040f0400180022d3a002c001001a23cc0ff800503b225b2002c00d11e607fc12d400192ea07b44b6897704160024000827f12ce064c00780bb001a23cc002897101c625f41a98ccd00c50016105806b12d201b44b7800904fe259c0c9800f001a23cc0028061022e329c4b582e9022a2e542cc81530be207e208bc117199d082e13f89670326003c05d800d11e6013c2bf85830b5e165410589670326003c05d800d11e6013c002806112fa329c071896b12e22d7c1748c3f12d23c7477c420b801a000c47941ed84fe259c4ba8193001e02ec00688f3009e07fc4b880e312fa078644981df801e038c4be89670176003447980090abe045209cc22704bd0466249847a802702ec006845d11e5003e007801312da0034156402988960532009c059001e3cbc00688f3009e0184014897d16ca25ec037811912f20ebc18b801312e6260c6658b61047a12ec4ba89670326158208cc02912fa016403083bd017200ac265835b184500a60078029022f131c77e4029805225e4007824b00c23c640fb81df1a4900a626581e1099601841e58d24801f00344798971001e00a44be811712da132c09c4117822e25c4007805b00c2339405c4117852225bc0e9823f001a23cc014897d03da25c4007804f074a0f241e5898113063c9403685870b920a32014c97104c6003c1de835b00520bda007c24312f20bec08c80131306098c08b897706220034479897700760d0c1db832b0c2615cc00741af805234741f8411985f625e4121806112fa082c4bd811912de01d45de896d05fe259c00688f3035e1a2c1228300835f061c0c98248823325e4121897d04c604644b681af12cd0466104820b05f6018408c84e2841725f4105826285ff01846a68bc084170bec0308077177a25b44bc82430416260c4b38f33035f0ea400688f303da013c4b982f312ea06bc1408ee116fa34c2105c3a9001a23cc1a681ed0486013c123897305fe0bcc4b5897503123ca44b7820b1dc2183c5d7832a85f70bec4bc43019e2e25d217dc243074a3bcc006832d11e50bde17d897284930bdc4ba424384c6090c130400f9db6003a121c30112da0034479804f00c2))) (q (ReplayFast.packedGroup 6 0x494679811b031e06cc4e9890d138e27ec5e98b150ae23b4c4f8422d8f861cf4081881683671f6c3aa810310cd063e0c78193059228bc55f8a0f129a2f4c58a85711da62aea0c9c7cf0e8e040c41c418f93a627ac09b82c9026620f208dc0cb0da61b5405c40838a960a3416f854d096a069c2558473029e020c427881d0fb621d43aa82671b6a148468380fb0235020e0d38083031e0b246da85f1145d063e0d3883d0f9e1d1c0998a2f14560574090811b820633cc27440838106048467980cb91121fac44185c50295020e5158aa3026e04cc444402b845a00aa01ac113025500ae15e80e7058a0a340a78083006a280413f8a27091a28ac0d9802b0196247c0c7819302360b4c2cc418f831e28aa065c1250246287c4e980cb01d22e4a0d9c23b047228bc1448a2280570af407382c5051a053c0418035140209fc2a6854b043200ac48f8125024612bc50f8e6313a619d45178991126232442d2402b857a039c162828d029e020c01a8a27018e00ac0c7ca2f051207fc511402b857a039c162828d029e020c01a8a0100a214bc13f82c1058e064c731811b039a0a8c2ca8ca9146e10bc74b83bd052e2d940158a33144a0ec47704035857a039c162828d029e020c513848d05820b7c5178a2b0432063c48f812515fe048c5008a1f006a010c0c989910dfa30ca0c7c1ff169e288a041c18f0a9615340418ee91952286424682c116ca307454d8a970366282a0c7c54b0a9a020c77482bd05820b840c741b3832206ca0c7c233031d06ce22083b115aa2f4a0c7c54b0a9a020c7748ca9143212340c78ac10322283c5e98b650b362af42fa8441076211e20c7c54b0a9a020c77484af143206cc060818f0486283411d8e8307622ada121c18f0a9615340418ee9195228645b28ab2831f030411d818f0496152c2a680831dd232a42578a19091a049421783bd05d20ee41218b6510a50ee64b281ff14ed0ba601581d91d0e137a121c06b08820ec40528e83009e245a0d9c23b137a26dc092898511fe031c74183b1077207fc4dd89bf04862692041c083036626dc25181b3058a152c32a812c8367020c25181b30466267a0d9c48d010616f40c280c50d1226145e985950b6606cc34082e913722d840ff89a48d13128c2de805d090a120c0938a45058a01c477780d7004202e232bc59517a516f62de84a3010616cc2ca8bd3058a152c48b8655130916f624684a3010616f432b8a03030a05540d880cb130a08c450546578106128c0c680fb0262123432b899f0dfa06c40658681845a26b232bc0fb024e0b142a586558966241466a45bd8b7a2f4c2ca85b30caa16f40c686810246277c32b80cb03611a0611988fe8caf04c411986fc8cab19540918001046227a232ac8ff046224f2041c4a3091a039c15e82190caa020c0ab8185106e30cc2d9803d006e16545e985bd938e048c48b40839cd6128c2398082826f265c3af408394062f4c2c98b150b3e15dc2de85710106048c493865f12d60dfc52483850692293c2548a4c8107280c0c680ed11be01e409886fd13be04dc492803d14920fdc041838b070a2ba232aca0d17a616542d9883714850db61c1836c8b4b287c5008a33144e20ac51c436d874e2c4a0aec15d0b5216945948b2f1b3d052e6a389c281cf152c2a680e718c611f461784ab095e32a45b140e78a9a100420c80e6823b38843ed40e785820af4162897b06da039c28e852b0a5e0474407878110e222ec40d8543195d04765678db1023a150c4be87da823b04743af87eb18d2220a08ec11d0e7637dc3b9411d835a31445d8843509d1039e1b682c1057a0b144bd84010a9a039c22b847312f22b3c6d8811d101e1cec3f587db100a06b42a18ca4823b04743c08871158622ea08ec97d0a8604746348cf110cd04761b8875481cf0b1415e8ae7186e0db407387db10e2320c4be40e79606145c15e82c515ce12240a580e708a230dc239813106da0b044bd85430d022ddc58787eb18ae195c12086eb111a1d7c28b86890b56187432a8c8311063bec2e2861b190a271c24b89f9031206ac08e4b0f92f62c0c28b82bd058a150c30e865515ce30dc2398b0f101e1cec24c843519062012587c54312f633c2581c2c5057a2b9c61b813106da0b044bd8787119e204c4488875035a146c2a186890b56320c30d88be95cf10042154acf8f0e204c43a88bf1587150c5614ac98a2e33843ed4ac5817e0202537c2c91d55265e164874686db0db44bac52707a3100423e842a86db0af4162836d12f60b041e887db05820af4162897b06da0f442a68c2110ce0f44427854d07a21d5420088770206382c283885d10e209ec0d68da50bb6253c0b181310cb20e24689845690ef040c3efc51b15a50f462a683d0882f21ec190887687a330841b8873b0a860f444028519101e095c6d943d18fbe1f943f083d109ae1f721e8c9970caa146419083d10866105c24e815b072110a63ab84330eb50dc62a18cf086db0af41628a6f06da15341b88527080210a42448e9b1dce25d2214c40108512b0e0818cde94df149c564497b8a9625ec2718a6f08fa0b1470284e5158a2b0c4574ac988020dd4564842c958b0af4162897b14de12245624ac98a9a0d6c1cd4ac588023a6c7738d1e958729c43ff4a7f901e37bc45d4a7191561dac6f888a494df36644bd4a419656) (q (ReplayFast.packedGroup 6 0x1dca0e9c1d303af03e41348dca83a714c4007854d01f6108440641ab90060bb20c9c4f5093903e607d854d08420af43ed82bd058a004c11680f901ce064c081874f0d321a6c2a0868f09ca1d2c72781e703ca319c58f4193857a0b142a682c1002e03e415e82c50e9a003c43081ad0df6357a07cc2bd058a004c07d854d084208b400780f90dba1b6429780e71c9e08a40f381e5163e137c01983c706e608ea07cc4350ea2040c3ec40138a9a03ec2108013057a0b140d9402b88e613d424d401781f61d243e8810308422122009c5210a2e003c07382c50582150c1358013002e3bdc07c83431c0e14cc27286710cde18bc2ef802b050e03f408181010fc61adc1fb8a9509aa143418a84b90fcd03e616082c5001e004c00b8ef701ce09ac29085170a6619c433786790bce18bc2ef8659050e00ac07e810302021f943f186b70fba04cc1fb8a9516960f5c75582a90a1a0c5423a8477093a0b3c0eb81ab0b0100ae16282c10a6e1cc200bc01304d603ec2a682c108421f8447b83b880270b241358521058208641dc85e7054a3aac00982ed19ba17ec5e985e30b260a0c5b7823f03a60832009c531034e09fc07d829f0251003e07382c5057a0b0410c802b0026003c07c819304ce0a9c2a5854d1cd603ec6798db105a6090c29082c904d60b7c00b86750ee6103c082828d029e28b41428391096a069c62f4391891a0f3c1f0876b09ca2ec46198390802f03ec67982430592005c1dcc67119f1090e164854d0a961cec40488050266090c75584730bce12bc2fc8dda85c30f1c1be42d381f633cc40988bf02061e1a153c1930026099c164826b01f2039c16282a7102609ec2e98b770be23aaa153c1930026099c07382c5054e148416485350ce2179c755873b02662022153c26b19f9099e0c982bd01f20a9c43a85210fb6099c25042a7857a0b1407d8cf30365064e00782bd05820b14073881d0a9615340c940f9801e039c16282bd058215342a580f9103a064e41e87470f9e04cc0c98b83054e176c68484ae832703ec6798192854f11cc3e782690e8e20f40998b830ba62cbc5bb8445054e0fdc52284e881f3004c07382c501f20b24169873b101204cc2f28eaa85a70b2412b8bfc802f09ac2ea85e704f63aac07d813319e6005a07cc0130056039c16282bd01f211cc2418e6b10d61f6c28d826709ae134c42a887303de095c16984e510ba2d2443381b30b3a0fdc13d8365176d0b4e2a38c890b860d5c10240f98a4e03e42a6854b09562864217828d05a503e6007801301ce0b1415e8ca908e603e46ad86e30d9e1c0c35287090592090a07cc2bd001e008400a82c501f203ec0898d590dc61b3c38f86c30a3a09ac25040f981f2046e02b812a81f30b0414f800f948a152c271802b058a003c3c38675058a1cec08d854301f21dac0c7c4e519e103e6119820a801f046c073800f002e04cc2a584e3005603e44098805086e10343fa818f08e61114320867309aa1fc20c7c54d0a96260c25540f9801e0b0415e828d031e152c2a681030e0e03e42558a19077103e6007854b09c6046c0738017026611cc32b8b80802f22d40818808801f0af407382c5051a053c2a584e3023600ac24682c10b4a11cc00b840504e203e417081210caa003c45a88c9050220246698e7e801f150c09986571706204c4028437001e13943fa89050ffd195e2e985dd165e19ec222850107ee14d445f46558a861e1c39d867504d22c3448284e50ed5005e2a5854d0caa195c16082bd051a16940c784b5024e037424180b9002e2bfa32bc2c1057a0a342d2818f0906039c162811b034e073432b80b88ceb1dcc21b87668caf1aa4383870d05121b1a32ac2c519a1169607382c5051a152c271811b002615342558a19095e32a421781a716ca12342d286550d8e234a32ac26904f6176c2d58b451192191614084a08b4b25fc39d455d863230d426f411b857a1b9c16082bd051a15740c7854d0a96169425a84830236049c06e80b882370b14522811a8b7b00bc00e81128b4b0a3415e82c1031e07342ae8483051a02e22ccc1b304f91576146854d0a9612ac50c8ca907732f442174035802a008402b803485d304a4096804502250b861708c7680272914009408385821faa009c2c11106004c2a6854b095632a450c828d0106149c21782d39d2e0d6c6128b65186a1372041c2c1057a0b14073802b002622242a6854b095e069c10c808305a60ba458087e91dea2d142d48b291cfd0ba621b88470fba0a2609981031481020e07380130a9625c42a5854d09560f7c217833909521672009c4730056039c16282bd0582152c041828909c61d7c427888911062244099843710f20f8443e84e500250b4e3ae84370ead0a2607382bd08e60b141608288848704cc1fb82428547195c2d94289904e1d7c42787eb1112220c2e283f7026611146d68640810711cc07382c5057a0b042a6854b096a069c04142438c8a3aaa0aec8150d961f42041c75f109e1fac44485c502660572015c2c1057a0a34041818f005508ee2548cbe829715743f488871dea052a0c7c52f00b2016c21682e1133100ae146854b0a9a00ac25584b50906073404182c5148a138c05c87230e0e1b1c6f786a88237393c66840838a9a152c01584b5039a12ac24182bd01ce0b14146814f05820b7c0418d2f0242) (ReplayFast.packedGroup 6 0x39c060801701fe0af4041886f0a9a032c61088b88197230c09981031cfe176c2d582288107005c0d68d6301fe371c0418013117e030600b80ff057a15342a582191842032c0a581a90182219c2a582c1057a03fc00b854d1842032c0a581a90432030427181ad026613a40d540c182060fdc0d685410a36371c2ed85dd0baa16ac31985470bf2058c30d89c3082a0bbc03c80c1026210cc01f838b17da02045cf85790b2a2f4c1198121024a2402119c9c1024624420d4c54b09c6005c16282bd035217e43a3825705d60b243aa41a98a96138c16282bd01fe17546778df50e79052e00b80e7058a152c15e802b02961d3c3bb84e30e8205761648e890bc617ec5c2414b8196153415e802b1842005c073814b10be22cc0d6854b09c608ec419414b8196005c0d680e70a960af407f810309c625fc40c82571b75032e073800f058a152c2a682bd0056308400b80ff0432032c46088690eea22c473f85d30bbe3a24271883a8197153461088710a96032c3be84e30e863a242f085d51be9032e2a58133019622dc27188350e2217a42f18e88819704cc1fb8103051239fc0d485d30bb62cbc2d586331892111462e841507620e1401f8ac508f619242ba401781fe004c00780e7058a0af4160854d002e212c442875b111604cc610887f09ae39fc08183f70ba6176c59785ab0c66312462e841506ca01e41d08416802f005c07382c11111005e00b82c10a9a30844414017801e0b0416280ff057a005c21980cb02ba052c26b842882bb135c423414b82660a2473f84911966174a065c0130582224200bc2c1058a039c10c82bd0026102c2a6854b002e138c0a58b00802f005c20580ca802f1d2400b815d0c6a270a07fc2c10fd6153415e82c501fe308400780e7058208cc143415f835a04cc0af42338a96138c11942a58a82150c3eb423384ae0a9411985f905de0bac0d682c90f9108ce2f38233100e1f240998a6e846706b426b82330ab210cc40242338fde04cc11942a58fb21f540d684d713021f4a143c2bd058a1cbc015873701fe152c12b84e30e5a099e1648c151d1108ee1648d411d1108ce39981ad0fa61f740af87c681ff004c409402b8026134c40982c10026134c44880ff001e004c07384d300560af4119886f035a35dc6b042339706176c2d5822902662322114cda5119d03fe00984d30056040c07f88be82bf0b2459e8a6e8057039c162802b0026134c3bc402b8026003c162854b02be00ac271877e805713542a582c1058a004c2a6802b02be08a428d85410d3a08ec351876507ae095c7278c8909ca1da40f3823307420794633423b8a96138c0af422989c61ce20afc2c5001e004c0af84d30efd057e162801309a61d14162801305820af401587530592095c2b482eb041217f426a84df0aca1d9427583d709f500ae269875c802708a4015815f04d2004c0738b830ba62cbc5bb823b04ce12842808281050b04cc6298449050708241b284e084cf2e0c2ee867b15b508ee00782c50f0200ac009815f1706177433d8adb04531534610802b0026057c11d8b830bb616ac11480e705063b8c1334283802600ac11482c51b0a057c5c185dd0cf61d8426a823f0edd099e6c288b484ab0f5427e424382520ba4016840501e21614732423b858208a401580130a9a30846c288828453003c015815f0026039c5c185dd0cf608a411d81331132135411f88c0847700ac009815f1706177433d800f058a1d8c26a823f0ef908a600782c5047608a43c0423b8056004c0af826901ce1912114c02b0026057c5c185d304d2176c2d58b2f0a86003c2a68b0d02c201e46108229070e312445d42298056004c0af8b830ba609a4597800f058a15346108a710a9a0e841b28e130941057e041802b057a003c0af801310c233ac42882bd09aa21b40c9cdc1047d057e0c982c5057a020c009802b02be10d43a6822910c6147c12b8b8884530af404180130056003c0c9815f09aa21420afc2c5057a33ac3a681ad02bd064e04182bd0056004c1608d851091057e0af82ef174a17e42818d4e82bf06b456885390cf219640c9402b857a1f6c00780e70a62004c0158807010620040af862d0cde270c3f684d50451057e2a680e7001e004c0af802b0106201c40083f70266145c5978c49088a0d94239823b0ce2169c670816100f20e1c1d087f88477090c11d842e848714c43f6853884770ce4114c23f1015020e2a68c208057039c40482c10026057c01581ad010500ae2a18517168a0c042d485ad0b5618c432e85ff03ae1fac17682ef059200ac4028ebd0f9d075e21a89c282bf0b1439d40f981b22f62009c0ff001e004c07c8e39101d03e607f800f00260b1407c8a7f0e6903e600980e710120b0400987eb01f2004c07f8805058a086439d86c1020204cc0d685391a5a19c433c867b05960b342d385f70cb218040af8c49093a0bbc060836c83a71eec69040ff8a9a38ca009c0fb0a9a108400982c505821712009c0f90a8633c40eb80ff0206039c007854d01f6074c21080f9002608645c085d30bb617742ea8b2f0b56196433d85f90452090c0d68b3705de0b2c166823b08e622d4380813308ea31bc12a8c4b16260fd41c384488487003c26a88b7047f147c29a423b835a345a114c103106a08360d68d5e83af03ec00782c50a9a075c2108781086a))))) (q (q (q (ReplayFast.packedGroup 6 0x16e02d892f12560d14496405b80b60d4c1a68a6680b7016c536466f807200dc000466191f223f41a288fa8cbb24dc1a289388caf1bbc32b8a1b128914be2978aaa8caf359c4a0465581c20fba297c94706922aba1e8c52f07a1192e0dc80488c8b01d40388ce28c7b107c680463587aa139427b8e7d1b1213f474e823d03162d4a316cc4702170794085461b83de1f9a2fec1ff14f1179605e85e482330eac08c45fb8aaa1a0a01ac19f00690a9e03582a68be3146c67045e5807e30620c8c1910c950fce20083f2800b062c002411983160462065c0cb0f51178e2938952873338641cc40cb8f4a032c21c87b28bc30cf469545df845e32622d2c10311b632ba2d1c5551715160e0cf82e2828f051c2c184590a2639a22c1c14708b516064e48987132628522b4c5210f95159e45e84351199156643e82c910b9058609881608a03035c6d044f58a0a1042271c2c50a9d12e6025804d030112de0df8180895f101425744b589ce13943d642f59af231ba178c2f105e912be2978e7a81f304ac07c8128893f02b405b81d0884304a409680451bbd10661618d3c85b70b6c05c410b88da106423683fd02161082201c4031bc9126e23484b489030dec26e447b858a113e047847102f9112e2aa8d0e83f3072467681f90cfd111627780b8885310a440f84290896211a214c855059220ba20fc0fb18fd107631e8448882f105c20e8383070226c220ecaa7071226ca20bc9b515620e14554415d858a023c7254015802a05720fac01503e90a1e00a828684c30054130423b802a08ea0e9c01503a5103600a88808217005408543ff802a234a1f9c0150b4507e600a81f8843f005410f4309802a0c221f3c01516c90f7600a8e5e8773005450b4399802a387a1c8c01516c50e2e00a8958870f005473b41bf802a06fa1b6c0151c190ce600a8c12864b00541ee4315802a1eea17cc0151bb909ce00a8272856f005465e41b9802a06e2131c015164d02e600a80b8846700541f34033802a00ca0a7c01507fd046e614845882270af415b40b5809a107a04cc54111363814089854111363b9404c8375016a01f204cc263113a044c772889507d20f540a78233023625b43b387ab00f6235c02580988237150444d8ee5057e02d471a844f0a22134c08d423388e6227427f88a1101a2c8a0a7c26307d2227444a83d511e208cc0a7849111ba0a745c6887904ae239a119c8970a82226c772850509fe22844068c650ece08cc2b340b5857e02d471f42638a82226c23e854111363b941318d9100f9098e2a0889b08be3b9426688791bda225c44a82630aa223cc630876719a21eac3fa810304a601ec46c8ba30001098e2a0889b0802228477285411136225c28384ff18da1d9c11984a10fe908ce08187f4832f0f345f24113832e044c2a0889b1dca100414e8e011b25065e2a0889b02261004293842a829f053c44a411b913e3b947008e8d105e07bc47241138a82226c08981970236150423e889a8237044c2a0889b0236065e702880c8237150444d845f1dca100463d8c63185e31bc0a38379093e1982089c8a1022622743fa811b08e6065c44b8541113611841fd88a10a8a1a2a0cbc54111363b9427f8ceb01f6040c3b383f31aa1046e089889d0a82226c08d889707f631cc44a83e9029f0f54477411b8fea044c450854111363b9467580fb02061d9c4798d5105f2155a089c8a10a82226c2a287f50226225c1fd8e111a85044e2a0889b1dca33ac07d81030ece070c6a8410f802a08cc74a8032816708240cb4035855e053a00ac035053a005202dc34914d1008e1888322802b008c01a801505320c5200ac05b002a1a5401a802188d60b0c2aa854e802b0e6401a82c102a6155401080150166340c08940b39a4e00d202dc0351a4e03ec38f8cf90ce2175468086c280b30d245254057887e0df201ac05b0a5e00d402d829b0e3e391438c86e904ae08fc33d860100b6016417582c7052e144c02b405b9bc22f9c01a40238046016c6ab842e8153026c031405780b639ca01ac31500ae098c01a805b00b2046c07d86bb004610b437f8cff0d99015e05980a900ae046c096810f03a10c56522831484c7098c38f431580ae0c5201ac40b00ae32a40968035038625da18ac12d038600d2131c05904c61bfc700848084c702a413186e90166016417186cf04ae2822180c4b709710ade1098c75056e09b46c942e983c61382169c94f04f6141c2858dc4859f011403241f783ee05640ab89dc83ef00040aa899c83eb01cc6d741d982c607620c7c543031d07660ec804703ee07d403280a700ae0a1a166c389007e0d14188828b1daa0c92153c06900de2632143c52f085a144c1304081874e0e0c1ec8b8f010109867368e788477042c20e41f783b213540fb42338812101c0194229957213cc54041cd822a0f1c62d41af839a03920d5c54310e906a610884de82ef0af4109823482c7327c265803103ed057603a8b08829701ac5d0413781c609841e081af04c503fe05580b707e1039e09b8754819710dc21a87a6818304240bb4083962e2f4a015c06d046e160a00bc0e307e1004e48c8bc31aa5003e00b80c1057a0b14009800f0ea6150c67880fe802f03040078013058a13943b481e700561e0c35086a3057a1d4c00b81e5163e0dcc019815d1c9e1d12007c00f0026) (q (ReplayFast.packedGroup 6 0x297c1d58777014224a406d8a53046e294406986270c1e136c6a98a5c81a71ddc06e8a5f01760f641c184db14b9028606e8a5f07561ddc05d80a10c4e0aba050c7770ade25aa015ca65073e294c06d80df00aa00ac06e8a5f07561ddc05d84ed05162962015c929147601a406e8a5f0eee00142b5896a800f014452d8a63000e2974068892901ba297c52c87630c4a18641b4400781a628ec0c580d514a6015406e8a5f075602ec003856f005613cc070400781a628ec0c580d514a6015406e8a5f075602ec2798a6509b6294401580070c1e0282003c0d3147603444948777000e3b6a050c77701ba297c1d5832880a31d0c53180510ef22974050892901b6294c11e823701c3038453240a18ef2297405080dd14be0eac3bb80bb0efa15ac2b986490c5635c23bec77712d51de606e8a5f07561de4312861901ba297c1b48a588ef31ddc06e8a5f01760f641c08a5880a301443a1c9a101aa294c052c0dd14be13cc53284c50d99014606e8a5f14c60eac3bb80bb00d2281402881950149188e31182af87b2052e1c48a58801b24a401b804f14a601a406e8a5f07561ddc05d838301020f6410c821b0c4629440a5800d196a28841578a56814b15fc0528623087e0f641bf83830e851dde06e8a5f14c21dd61a88a588ee7278c0e28a5c8e8712a452e444f8c060da21cfc0dd09e6297a0e2c15302ae288407789228373086c070c4db14a1037606e80e1025905fe6158a2082270514109811282bb02341d040f7858a113c07b87431c8607140bf8471058a153c293855681ef1fdc0ae82c508e205fc2a781c501ee155a0bfcce508e20b142a7808f094e0e7c0dc40f7858a11c4047817f19ca1ccc07b80f51b51071616281c5089f325422780ef0e8733943a18732838b07140db8dd307ce2d5a044c7f701110a0e73f85d3165e2ddc624828318a5044e0898d8e85a71464169476f84261a0a27cc4511d3112e60e280b8889712e40f442738a2e09ca159c4e709f109ce2a38dfb170d02260f382bd0896084c62d81150d4209cc6c68c7501122c741598add07b918fe12881ef0c7e37d2287c9d719362b8a0f9c5130a1e07ca3b5c7f517022152399c1e703ca00ca374c1bb0349065e211868c828f051c0cb43db88c61ba20a3c2bf08ca0dd46c8814715e61cca181c4d50b3a138426e80ad07b60f041ce804b06051d962aa8ade85170e2457a828a8ec70e9c1c08684876b164430583b51dd624ca3b0c25704a21e723aecd3506f90d3647a81f7069a262a35dc5290d751d560f2875519251d6e66880f88b9313bc26f415d805e023c2e4815c83ef07dc50e81f719b6274237ec6d90dfa0d1c4c546818d0225823abc0c71ad91a06340834d06a62b1a3aac1e7029d1d464e58000848707e4121474f89ce1e323a6c4010e810b8e0d582e304da347a3a4c4e719b213e23a2c3c307fd131e57284c68da70dec36a810e8487291412146998da60fa2345c6990d150dce1bb8e30863f0cf41b9831e8e870dcc6e946a3858607043514061809601823a0c37505d1008e76a80228e7b33545ec80dd0745042608484b68e6f08ac1d047358a260982399cb0709ba138404380148dab1b5426e473186e600ca0cbc2bf032d043e2328d9d021d1cbe1b98e2c87c70f8c5a3471f828204240bd43c186de0f045fa433586e61782198c33506610be617c8b568d4704345cb419788e20dd46b98d91028a051c0cb46358cf2196433b85650ce2185c627863487170e2c10a83988b47180c5dc444b86ea0452044c21318aa073404483388567084c1594421887e12a2121c1cf0486108435185a30a9a112a257c02f095d12de70b84b682bb11c40ae44b188be12c2087c71f021d1cb629088388e473b7c69a471f80e601dc22c47198aaa360a27ac437064213d22e2c4e50f61020606180808a670fe411d44f58a2e13d4338853309fe244a27ac62f09e90a5e2e287ea83e707cc14b42438532073c12147119c863342351c1cf1a221a8c09642d785320b5a386c4030066144c19e84308e130f4c45647078532112a381c1cf09591c0627384e50f25095627282548dff1394273878a8df722741e988aa82370dd46b98463022a16741e680b702351bbe0d080b88dd30dd46b9859d07820e6a27ac4f50c3913a626284a909b910a627484288387153c0c081c30aad1b9e27384e50f2d1b8e0558e2e8dbb095c36e45df8096177a36ec2510f410aa615482831891158612b85608d2b139c27287ae8cbb240c34a865c833f084c0cf46d993122754000448189be01d424080328dab0f342ce42e38a8223220cfc2b9033e0bfa02cc92113fe0d4c02c42b385660b8c0cfc2b3033e0ae224fc49f1b991b4e6f183a08d9f0cec2ce42c990e2223416488408d9b02b427846c789ce1eda198c31906621672274ca91086e13a2361c21709c11aee2a8853e898f131c26f46b7842e1a0a354cd55085d121e1bc84868d4b387429a46a3808a2be2350c37309c11a7667284028ceb19d434e835506ae2a3234ec93b06a224da33ac67512791a2603d8e5c8693262c47a83491312000434481571399100e6df840300651a6e6458d3909b91a664f689ef069227ca34ac353069a2a2a345cd6912151a264ec834913b5066e0cd82e48a5f27d429746839196137a340c95516da256a33aca8f15310d3e1aa834f1549) (ReplayFast.packedGroup 6 0x12345e9859b162a18ec2b8843b08160144009896b1dde2682011ca59006e298c01d811f125200fc52f83ab004500fe0058a5b000a0ef40fa403b806e002c52d800d000a12b409680451d4100de039800b14b600141e486ee801728140028013006e2684565832714b20034217847d090a003c0058af31442020c52f4037864e004c006848d006e297c502842f08fa121425182ff147628841518836806f298452c83470026003424683a9014a030c5d683d88047004c006848d014a3b4c3358684802729840068013134200fc52c802314be05bc51d8169144206142468153019a06c42d9856f1da624a42db862b0c1e16bc1a884ad00aa00dc01d84a907b20e0452e40558046297c00989a102de28ec0b48a21030a00342468153019a06c42d8859f087e3ad4502403b875a0e9c532803b14b900fe52c802314be004c4d0816f147605a45108185001a12340a980cd036216cc2b78ed3125216dc31585af06fe2984256871706a20f641d68a650077324426d8a57041e2942011ca59002626840b78a3b02d228840c2800d02a612340118929007603140d885b30ade018c1aa8a608047004c4d08169144205cc0a9800d000a008c1de835d140a0fb4076848d072a29745798a6308820ec40c84023802626840b9800d15e610ba009ca59002602f405f80551251004e5308a05001a07e401f8153004618442bd801314e601fc52d8a5f06fe0e1452e84a9087e01c4510818d022d01c61de8153000a34cc0b28a6314760cdc06a83ec8047054c006848d162a16d45e984cf1442059451d401386220d1c01f848d1b2e38ac1948d5314be298c05183b714ba128c5328a3b1866086412e81b914a500360388343001a2964009802302a602041bf8395134200fc05d892906ba296c502809f00fe15e42ba8595076a2f4c0bf8a62813f01c400683430046054c040837f00260e544d08a59007e02ec494835d14b62984502809f017e34ec51d861102ca2c5405040bb92d602f460b4081801a02ec0094023802600340028023072a0bda011c00d00e2008c1b089288047268401180ef144201c41a1896b0ad6164406c402380463342009ca5d14b200340388343000a28141ad836114c2296c494803b01ba02046a989a10c22184c17b8b150ae60dfc5e98edb0026288451d843f0332002a06eca59007601c41a181530bca26840b78169147628846008eda8197182c2c8832900222de2006ca5914c2297c0388343001a298c06e8a3b140a0eac2478119019a193c2fa86290b6e0f6406584ce81bb297c0068a63075629842478a0501ba065451082fb087e11e408f864d125215bc76940dd94be28145e98b150ae23b4c028c11f125100360288a3b023e014451d8a0514be24a4769856b0b22180c00680a080a3281452f8a61092a0334038834301be029406e8a2101de06846ca80510299037652f807101ba24a4041835f14b5037e0c38a5f14c2054c5fd85b10aee29cc4d081690546288206ec1a701a7017409640cb82a60292041c0830cc90296002837f07120bdc4d040718046029453087ed01f6008c0528a6111c6037c03884e7019501c610c80dd14b22984494835509ca2e7c4d080d300e208bc3998a53061e1d5a069c0a501a6136206fcb0d1c4e09941498828814b02942988a6114b200145f6855315f6297c1a880dd12523b4c2b585710b2218e421e8495147628140ce8bd303a2059451040a58a6200145f685270a92152c2a980a501b70b3c49440a594c6298452c800500760d5406d8a3b014a123c52f869901fe05bc5ea40a594c2298c52c803b06aa036c51d843d0c6e281457385910149036e2488cab1db5034e0788dbe8047008c49480d314be29845028775081629647028ed30ad6164406f849501b5037e7578ed28047008c06ec005059d036e51d80a597a60bec510402387f2106c06980a514b62d241a18a5f0816001417b89a10046296206ccbd31409008e332803f0712008a052cb490686297c205800506be24a452c8e05166a00ec76984a905ee15b452e84170c0e0292069cb4907d2034c52e834314b20c4c2058c2102ea268401f838506461814304860b0ae6354c4b58a5b01ab0d7449440d3969202ee00283bb07dd0296189832281432f4c5104081862e0ebc6b2896a80ab047c51d40378cca296a003c0070c0900ae1c4855e801b0bec21f845106ce2972002ca59000a268406a8a53014a0032002ca5900aa029c0568005006e28ec15b8a53005624a43bb80dd14be25ac5cf856b0436180c52884f314ca136c1b48a5c806f2964015892914c200dc3bb8edb0ae618ac2b6857701ba297c24a800501560e245398763020e1dca015ca61000a1ddc06e8a5f017602ac06880d9134228ec24a8a59071200ac0a9815b02ae278c51081c505fe014652e843f074e168c1b3402b81a2268406e8a5f14b20e2453080d9147612543bb80bb14e615ec2be85b50c560f640518bfa801b03444948a5b0eee02ec01d80630ad6037452f80078c161992002c0dd14be298c002848f14c1001606e8a5f14c61ddc0288a5b000e26840028a3b01b2037c4948a53006e00ac52e800d049a0202015c0d91252037c529802b01ba297c1d58777017601541ec86250aee06e432f405581ba052c52f400580d2015406e8a5f07561ddc05d80a1000a188a050c02b01ba))) (q (ReplayFast.packedGroup 6 0x1ac03680dd96661b9206dc06900da036672c84e715c1035614e8720819f31e46c5408d88e22fd41d1808d01a503166268692813f038c34c40079c0a2d24003807180620352003cc7f001e30840038ce50a92381452280750a660ccc04f84d50d06089c06281210d520c2a003ca45001e03640038d05019e2f6c09640079c0a2d241fc800701aa08ea003cc7f01b230842a48bed01f60fe45228e05166a2d2403a800f0666001c08f836103b2161421680050a2214740cf82df01b62a442cb8070800f29145a4833318fe38b404f80d9184215245f680fb07f2381403a800f06c605d43718cc9046a05dc16e8edf1d6e14540fe851d01b62a4400340db9cd62e1c29a86710baa09f465040d980ea2f9a06ac2110199033e67d832a80eb34841378271019e01d403b803306323b0a03ac0cf1a4209bc13884e100ea00cc695833b067a1672069c0770e61033e0888c7e819b137c17084e0819709e440740c9808e0d8a063c33905690316160876f0d0632dc186819b060d030e3c28103117902f65c0887081771a842c183988153095c12a40a58a82339a051cce5004d0286238815c813f0ff41b9409b87f20c7a04bc2bf0e3d000e2778002812714ac386409189ca09ca041c26d004e0c12040c4e70f5501e628d8dc30ccd01c6378883e80c72b64059897280ab02445d48d188083095c765403d8cde00f400089071216258c484403d807a010447c4051885e3a5c2628d7e808b08b413e404382060b4a01fcb4d174e35f201dc133050500e616c8d4a800f001c01bc5fd127d00be0998499035a312c624847508ee0bb417782cb043a30f2015c6410bd20aa2013c11503ca079c0a4837b0065008e14c824280330f945a3401388d23762008c94903fe2a0a006ce8b1291002e273851b0e9202cc5714005802229840028a5f000e297400589e314b2010418983510702103c191844f0c090016006835d000900360038a5d14b6003400c8d530686004c002c00517b100660038a5d062e0ebc48d860c8027281452d800714ba002c4f18929007234540098d52801b002c4f18a05000e297452d83af06fe29641c289a1001a24a468a80411816004e3088613162a15cc054894a801b002c4f180e9000e29741d780271476010c259889302a62884530818d068e2fdc065858a800f29640068153002628840038a630016278c0758a6117ee008c2c5400d801a268400c8043000e298c530800b13c60014049839514be29641a8848f081e10ec00589e30c6e008e2c8802e8033001c531800d13420d94494802b0032031c52f8a53072a177a003c00b0256008c00689a114b20e5452f837f14c2002c4f18037000e296a01bc00516d1008e1e2800b13c6004c51080eb001a2684530800514b2008c04b80951cea054c00e892917ee0cbc1be858b013610fc60240238016278c52c83c50026288400689a114c20014011801d00860df4494843f06aa25bc10f8a3a8047004c00689a1000a024c0138a3b02e2002c002821f0559001e0038a3c802701dc002801314c60f1437740138026297c00689a114c2002c4f1848f004600ec0b38a3b031603340d880370b6500ee011800d13420d940098a5f0032010c530848f08e6002c4f184b3072e29646ba840f0eda31f43ac8a0504ae00fc529866d14b5008e00689a106ca004c52f801914c2123c1d5800b13c6054c259837f14b20d4401183d90c4e00de2ca802f9ca22812011c01314be00344d08153019e2dc45294019925203240154013801a26841b28005072a004c5318019089a008c0a984b31aba24a401580c7018a294c51d82fd0462129c6d140238032114c002800d1342004c531839514c200dc4168199096628ec494833714b10066002800d1342004c53183950776298400589e3126212a41be816714b2296c1878a3b081e0d1c2494013872a11440d084f9126200bc00e816d02a2025462d8af316fd0036011800d0023002c095400d94c2002c4f18a59081e003450283911442004c492400d801a29641e180790016278c52f80110712054c0ac8a210332281400c803b14c634cc228820b0915006618c83c3163200646ca8ae7029900666458077005a006407a8402801b296452d8a61008a281400589e3007e003457e8a62808b0d84006403f9ca22c5c715400d94b6298400589e314be00440ac8a21140a00fc0228a63091e0032022c451078a2c4201fc00b13c60014246800d043e298a006c3a9032a0032015ca6114ba002c4f18929007200ac52f8357091e018c2b8863919462962015ca61125200141dd802b07de0eec00589e3007200141bf8395134229641aa80bb02b6056451d81f5144100ae494848d14c2002c4f1803914b20d542078edc8023297c52c801106a22982008ca5f14b2002c4f18a6114e615e42c780c3081e2fdc008802a8077002c4f18005032a252c2c981f50aee041c51d4037800a0f9a013c1a70047002c094401397fe162a006c0e91599002e502800b14b6004c01780f101e6003452f83bd06b61a32006c00d1252004c0778a2114b23004769400d8016296c009802306be002c52d800d023e12b4078802f0032009c01684031cc1008e00980f1005e0064013802d0016296c2018aee80272964530800500260d0c1aa80da8027004c006802301a624a40228a468047008c5108a61001a) (q (ReplayFast.packedGroup 6 0x18742a0806e804701d40114027887222ea011c0270a6a147c29c8023117a10dc44f81e70a6a147c38e81e5050e0ccc72787328047009c00780230a6a147414880d50c8a03640f383dc81b3101421181e703ca024a06ac5350a3a0a4401180271d26003c32287328103135440640278a6a147c013808101aa1efa040c0270a72033c363843709aa0202013c5390fe213540134023804614e429a851f0a62203426a856681ab139c067c27309fe141c5b94015802a2d62065c0150601031600a857e8147094412b87a2813f027c26581d90a5d027e04f84d31141027e3fa80990f56139c139408396ee2cbc142407188be11f438c406f80e2232403784d7113501c640480710ef6028c45a841f00de226c13e85dd0cf614d428f84d5118d01c603887b90106092429a86710baa19cc273851704f2141c2ad408380e21ee427388c501062cd445a4083886a255a038c06f113601c445a809f09aa03dc463877b0a3e040c25082690105027e03888b5013e1dec051c1031be209f41408cd2813f229c3fb818f10d501c60378007113501be03888c900de14e433885d5013e37d4404409f80e2232403785390ce217544048b8110d6027c463883d05ae222412b8071119201bc29c86770b8208040f5883d0ce217545c0886b04da147c2b1409f907a12ec04f88891012095c03888c900de14e433d86010cee170433885d51abe2e140c482011702075412282d50b7207c204fc071119201bc29c86710baa20245c082d710d501c626980708117322c367869a80e3231c0378071118a1544742829d107a22240f78257169e2954002825f176a307474f853b15ee167462d849b0e460df2038c06f07ae01c43dc84e704a213f4331829d04be23ac474861c80e30f5c24688c700de0d0c14e888904ae01c454c8b91176a122c726883d03f62ce2038c889091a01bc1a183e9183a03dc3bd849f035a28fa037c06f119210dc21c8071116901be14e888900de20f426988c704ae202431f82670f72020e3b7886a80e32914462406f9d0a14a414d88c50a7e10cc2a48c21116901b61b184d880d7203c40d80ca80d30efc37740678ffa1ce403d878c804f34fc3fa401580ce005401386710a6a147c38d85030a72027c37c80d903be1b12033c015004e19c403485350a3e1c6c29c806700d601b435a86c5013e020c06e4069802a009c3388cf90da1009e013808b0b4e01c4522880f166a0312013c0270bce362c04585d51bea01d4364402781161754038827d01f609e428580270b9601a40368c8300de3964359406f8bee01ac037844881230dbc1e084dc811f028c182408b8bce019c048808b011e1bd406a80890db5023e048806f00d617dc624808b0bce033c35c86f71b16023a067c0f700ce022403e80ce8117037c04580da81bf172c038806900da396435840db8d5e1aac037806b0bee312435985e70b4e01a46c58c5d0d5a051c348408b80d2022c03840918d8a00542ea82790a0e024206cc06900da088a04fc01509aa2d2437984370e0901c600a809f0a6a1b1400a85210da2036403886ea81b301ac0368b3281ab362c35e40cf8bee179c035806f019e03646c580d481b317dc2f386db1b16033a06acc490dbd033e035806f019d027e04f80d4804f17540338089004e383c18240d58ce217543628df50da1033e35e8c490d7d027e37586c50ce2179c6c5807185ae1b9200ac0d50dd601c400a86b480e31b1428d825300d201b403840859d0a203a038c1e10a0e036a00ac071002a01ac03780690e161a9c04287051892191c2d6809e810b02145228712810b005435380d500e201ac03780690e161bac3628c4d035a16a420e8b2907ee1c1403a863d0da101c636280cf0e42035437580710aa21c4c62681ad0b5617fc6af4071810a1b9415e80d50dd6033c39080710e26313476085a90e0a318459486310206118c6f486f90642135c3794071810a1b9415e80710e41033e00a86a6810b00543538085190603ec067408580d601a438280850bd616ac04fcc5d0d89023e05186d680e3117c6ec40158e42035406f80150dd601c46c3806900da1ad4362851b01b101c60388015028e1bac38986b500de01a40368e590b9e1884074408b80da172c72c40718dca01ac0368b330d89005600a808f00d601bc59a808a802b01c400a813d036a11ea00ac01500e22d5c03382f908e2027c0bb407180e2023e089808e819f033c362408f811e005468c408f88ca00541628713011e05f437c82a700d601a41ea83790caa263a047c06f011e005403480eb133630b407040eb834e050c00a80eb011f30ac04740eb88ca0b140c0806f00d2019c03689a70422038c086803281c700742f086d281c300542328487058a12da047c465090e100400a814300ce36dc1bd8465058a12dc086810f035213c4292840c81171b9438587051892191c2f680859b161b1200ac08f002a01c6035806f01c21c4a00ac01508ca1c4c038808f010a0f5437c4085858a01ac6a4853d145101c64b48650802b01c4071813f010a022c26e84e10422005408740e9871e1be2071c713011e01ac03780e180d21be459a870b0e0a0e3c3218c4880e330ac045808f00e2043c1bc81dd0b4101c6615808f00e230ac2548527152610c43ae80b7186101c604780710116019c0a085e30065037e3628e49057e) (ReplayFast.packedGroup 6 0x47200bc6571c121314179813909bd002600a84d5013200c401385390cf21964338862f0baa19cc6728017001200e403e808900de01ac1eb8d9b093a03b40eb873b0fb61f3c0aa826b005500e6004801703ce079410c82e7002a135404c8031004e14e433c86590cee185433885d5169e0fa401c832709921314045869d0e22137c62d84811752089c03580f507ae0d6424b849d00be069c0c581f707d6268c0ff89aa8073005426a83e9002e079c0f2852b0d3a05c466a8beb02ee3a4c13b403589de13741e184d08013005c16081e703ca1fdc0e080351752089c01c80b71d8e2dd408780090a9203fa01cc017002a00d45d481c1058200e42958017006a2ea40e087f703ce079434e82770276030201cc1e703ca3394232810f021205f43998c2b01c500d607b87f719ca137c27085c91c82130c39183f306f9005e00a84d5013200c401385390ce217dc01a800300aa01bc00b81c10d4611c45d381e90e7a137c27081dd098a0d944af83f50886112423981311d66098c4b481a505e2195a00bc0350006339400b81bb039602e200bc4d5013200c400a803500aa01bc02c858d0006257401385390ce217dc2ea8b4f007a2ea45d380470072131426e836500b604c42c086d911ea07fc1a981f7002e26540aa875080b731240ae403981320d240a680ab0071016601385390ce217540b38746807b1354018858d006a015403785410006257400a809909be131401c80ab029a00f437e80990062009c34784e70e5500f60308b6b02e100e61f88bd902e100d65a6895d002a135401a803909be131426184e107d200c404c80270a7219c4672803d0576335c289896702e100f60ca803c807300d467280390376072c22284dd06f202e201ec113159100e65d3804703b6196c5d48035002a13541f4895d013200c40138ce5083200f419f84011bca09dc15882ab0072092c07280b909121ba201cc5390cee170410380390db20d4c0fb403d813200c401384011bca085c15883490073044c39d403589aa00c400a8099004e0654037854102b5005626a810b004200545f58b71006a01c46138cb5160a133422f84e902e100d65f5855517d22c6c113845f09be13a409b8170802b2d3c26a80310216073c2aa802105ce00545f48b1b0582117c18584e9007213bc2618711006a08d4086850102e100d610c80991752084c5a882e517b20fb40c180348073086404c84dd09be316c5d48b7516a20b941be8bd907da060c2de80358d16016402d865d007a1c3c0ff8660802b2d3c26a8031021600844ae8b4d0b1a01c40ed8ba9174e011c00a846900060e8426684db04ee13440cb8718802b076c0e7809919ca00e426e8015099a32d200ac555004212342a6845f061613a41be83931d3200d41d2805900b619741a6868100a6331411c80148073073c2aa851709d6085c01c84cd088a117c0d7806f079e03640524071969a042c27085c9025e01c41be412f839e15546728765051a05ba085c4d500620264097843702d219ec30086770b8214c414f81990216137c262834f0a5e081c66a819b0ec1042e0188099086e05a433d86010a620a7c0ed8ba903362e9c32d8761008e042c33a419b8062026421b88830a6205dc2148b848333026412f822703321574270412f8a620a7c26a8099169e04bc65c8c1d1ccd06665ed852e832b044c37f419399d22d341b6419189aa1dba0a2c465028a063e15f832d17e5063642c8b810ff5061622a806e8303003c2a7417f864202620bac23d048e08020b9c97500dd05c60f68363013105be192849a82db0b6c10b414f84da023a07ccc0301f104be5f5853101322d9c55584d9156a0d1455784c50451042e04c852f077a04bc0de85f319ca0c92045c4e9011500c60b68047006207a4672814f0a6213640858e0509d2171a018c1db006205b426f816f019a11b439e416f83ba14c41fd895f09b105b65a48a450a6202641f481ed1c0a13a426c41698e5a14d20b3cdf50e750596231806e82bb20146fa883882b7381c290883909ea20c200ac18b0029056667281a316a202e20abc24f0a36143a01fc4e1019a0ddc00e803e82a309b416d8a07027a02e20a5c3d3013105260078ade828f33941fc846d016a074a0a1c1a901a5047e1a8809881d311ac0744099823e134c04c876f10aa1fd40a1818f1129050e3b7885501ee0f6c3b3806f007618b444b409982861eac129809900161fd20a1c879053a047a09fc14500dd047e450813f023e008c0a1867081670acc05982208287145c04c8d0a823f1eac3fa88a1027e008c33885d519ca09e408f876a827f20bc4508cf50fe904b6384889e822f148c5c28b3b1661036e298829f000a045c06d412b8a621362013c437004d048601186710baa0482094c2a50c39048607980ce823f099408cc089011d045e4418cf50e7e20940818192822714dc38089568223040c71b410d99aa2fac75f40c1818216ec6ea4107974e033207fc17d1a520602079c6ff17021b9a078c0230d4902f605e880e81df07bc3e6402f804619ec30086790cb219c42fb862f0baa169c06a806f1b3603b440787eb0fb61cec3608435005e2a52076cb810b3103ae0f2826d139e079c13040e9857e3762070c2bf0715037e273837081bb2c34285858681b7186c3e2409f813e39ba06cc4e70b89035601186710a2e)))) (q (q (ReplayFast.packedGroup 6 0x3561bc806e81a70dec03740cf88fe01ba066c47d00dd032e203806e8193102403740c788ca01ba062c46100dd030622f806e817b100403740bb8576031a052cce5023101ce295829080d301cc034408999ca0222035c0a509ca03dc03540b987aa01aa059c589068102ae2c48e608013002407740678012019a054c00911a10296004874e813f0024171409b80121a52048c0090355022e00486dc80fb002477a407180122132036c009114501ae00487fc80bf0024454405b80121da202cc0090efd0156004872880a300243f4404f80121ed2026c0091121012e00488ae808b002443a40418012233a01fc009117d00f6004885a807300243cc40378012219201ac0090ea500ae0048786804b00243c6402380121dc200ec0091089006e00487c080330024409401786760dac6954009802e007400c800901e219c42ea8b351b35005e00e801b01ee00640a98017004619c433b85d50aca009405e843500562e0442e86e1007900ae00d8017004619c42ea8019003a03dc01280bd086a19e432c86770aca1704317861703ca079c10c86c10ffe13dc12a8d891cfa13ac74e817504b211cc0c584dd021e03141b2806f0aea0e3c62081d6804b005c01186710036007407b8019004a1ffc2728ac8804b005c01186710baa007400d8021004a08ac23582c50a6236040e14017803600ac00e802105ce002470e80f702a614d400b8203009e00d440784350c6a1ffa01ac02b0012387429a801d003603dc00b8203009e19c42ea802105ce00640a98b8110e210d431a885c802f002470e85350ce2175400d802b003a008417380f70032054c0298035031a139401b85f1002e21c201bc009102100d60f7881d17021f3a015c0090a6213641a1802b0012006c00e8531053e03c433b85c1004a08ac113821902a6095c103867d135100ae0048ccb0a620a7c002802b03de209a018c257104d00ae00d8009003a332c298829f000a0094115822700320b7c2128037135e13641b0835f153a2a841668a9e8037002400c802b00361ada015c009174e1a0a00cc01d006200ac15f846b0fee33940a28b4d031e04f400c803f042a2e9c2258233008e071c064845d07fd006623587f7031e008467282bf012200641f0820b02a2388c5d480ba805700c4298801d19ca00ac575872f01220f8c2ab83390d460382015c02b006214c400e87f7001200fc5a68ba7008e117426e859d013a0f2c036402b803a1fdc0a2401d8062007467280350eaa00243b7802b01da177433d80f0806b0074003803500560074004876f007203c433886770baa15945c088711be210d434b874b007b02a431a4039803a00243b78035005603c4067867119de215a01ac031003a33945a4872f0e660224015800901e219c42ea8e4f004d00c6004812a80570074004876f0a62339401580230ce2393c3998ac909ca1ffc017c72f09b100ae004802b0ad200bc3ed854314d61ffa017c01d00121dba015c02b003a002408d402b969200740048ce5169e00ac5f4808901e219ec06d8601023a2e12015c73b101e002400e806f19ca2d241bf85690a62145c3e788110d82201411f83f7086a19c431781d70822136404480fd020206cc1a180cb0a19009e6fa8b810089007600480f10cee159433885cb003a2d2406c80b3019e1e3a00ec00901e219dc2b286710baa172c059872b0f1e371c3db4017886a18d200ac515039a045418e82bd022a084c66b400999ca002472784d5002e00547368d1f0e66033427481db174e196c023842f1d8e05c42f98126802b005c004801519ca13542968513003a0c5419e8e72803b09b413285130132008c33b85650ce217542e58e4f0a2e00740f380f305d2009c01580210aaa12c413c8128805703cc13c80b30ffe01043c4402787a20e4a00bc009002a005c00d81e70096011c0268b05004e144c17a402787ca000c67284d50a5a009c76784cb04b60c92013cce502da137c7238050802f002400a8e4f19ca005c137831501a6178200bcce509aa11a439e852d0a2a100c0ed84df098a05c41928e5703e500560048015002e079c0138d1f04da008c33885d501e604845644027802a005c02381e70012135427483e90132195c14c825f0146197200bc0150012005c5a68193020d005e67284d50132008c33c86590ce2175472780eb00ea079439980bd004e1cd419e8b43190100560048e4f002a079c00b84c503ca393c672803301a634aa00bc14309b90056004800309aa14b400a809f0e9a131c149828f0a2635540f18a93098a137a00ac015001200ac727852d0532005c289826d04de1d04046802e802f002414c8017001200ac14c8d1f00de135404c80230cee170429887f301aa00c401a82948063009c011867b0c0219c431782c701461b1c17582971385005e004825f002a135404c84c7196a0a5426f8e55098a028c5ec865c802b002472784d5000600546e68f23002e131426f81db0cb6049a00bc0091c9e005400b83cf004619dc2e08299006200d60f580a3040100c600484d109d6008c33b85650532028c27d402b8136051a00bc0091c9e135400a852d013e131c3a68af1196a137c14984c50a26320200acce5066a1cca004cce50a622d3c26a8099006200540138009053e001407c880f07ae243c01a869f002e30741f483f11c7a00dc3f5878f0112) (q (ReplayFast.packedGroup 6 0x139400a4013805a201441c8009003a135c4418013005222ec0158541190d004e00e888309ca1b1c452800f0112004c43388bb02be00ea016c00909ae0a6c26984af0eb500ae0b980088027004c004402981e21582012c63f0e8d008e6978008803b0a74004401b9c2a0fa200cc00901d22bac1f44017926a03cc53d4015829636aa004c007003200e40048033006a0092004c0330052146c00a8ad3002e006c01f85070a0a00240198041005209ec2ed8633082606440754017807200cc28d8015002e00d40488ad2802f086400e4009802e00ac00485550a82030458d40098046005c03480150011008e00b8069002a0b5c011402b807200740224025802a008e04887de802f008c0158019002e01f400a8dd1004900ae00c8017004601f400a8dd10079008e00b80190a36005401180370122151c2ee802c804700fc00c8017002a00ac00d887704a615040268023009500be28d85470bba2e04643802e807b00dc0384017802a00f400d8017008a037c00c403d806e01141b88018806700cc01cc01506e100ce00b8044805f062434381790fbe2b8c1128105048202fc03f82d50bde15d2013c0d90daa03d2012c01d00e1008e06c84e102ca00941d08cb5002e018200acce5002a03fc02f81e50076006407b81e7011200e401e802f0066393c024830306ca009c2e98b2f008a008c248803f051200aa024c48d101900f624680808073139402580ff007200ee0b280d90e6e138201cc0ff0112011401f80ff003203dc1fb802b01060442016cb81006a09f200ac01501fe139407b804a802b006401c802d0582339400a80890eca016445d4015807200b4272806d0092016c085803b020200f42958015011e316c08a85d30a2613141b28b2f084e307a016c4e7005900e62738057005b026c027801900aa007401c803b017a00b202bc01919ca00dc02f803f00ae016602c806790e20146028803b02c9017e272804a80af00fc234802b006e3394022805183ce39fc01d85d301b22ddc27082090422314c09880cb01b60324019404d8a0e03f413c404989ca017a01bc089029e00dc003803e806f1fdc20580370056029413285110e22006414f85a4806f1394044804a803b005c00e402582ca03641cd401d8036007400c8007013e00a403c401d80360064012800709ce00ac01b8041005200747058e270a8202f406080cd030a0364037807b02c100de015801d009a00fc1298dba804b009401b801900f2006a012c019004a02a400d863f003900962a080250a8a00dc00c8007007e020406e4037800e00a607c803e804b030406b4007800e31fa004ce270039001e6108037000e11b4062846707f2136429585c700e610ac721840d08420cfc01480af00a1001e5228cf7006e02a463f80fb000e2d2403a8b3518423b3406285410012146c02b827c8013026c02480250012019c1288c89169e235202bc541006e001c5a4809b0bad014607280c517c900de26984d70a4e0fe403a842b085a02ac7308c8b022a2d3201ac035020600da00ace0f0029008e60f84470266008a024c0b9101d00860bf8108803f052c27e4017802e00743fb80ff003e15046438018802f005c01f8519003e09b415f8021010e0ae4104854109ce1a1c0bc8220804309b473687f705ae022c00f8541010e0084005805080431fdc672802105ae022c098801f002e00fc0438057009201aa02bc5190a82373c5768365058e028407040218262007c00b803f0a32150403b8dcf06ca1384104801f0a82005c01f851900ee1a1c0bc8221010d005e04384e716921fdc046802108de005c00f814119ca11bc1fc80b5169a015a046c01f0a82021c15f8019009a146c6438547003a09b412986010ba238ec56c40578066085426f84e1078e015a043c7f7003501de3fb809a80930afc00f826d0a82139c0ab401f827e007a00bc7f7057e2c846728077015a07040248d1b002e0e1a03bc7f7057e007c67280d302fa012403b8969011a021c0688057063205c2046c2bf1642025405d8275011901de15f8ce501a6012400f807701ca0b6407080730b3901de15f8ce501a605ec0248b2100ee0c2427082ab0a2a14ac2ce4077857e3394069804916420ad413a80930b39007e063809700ee029c05780b1003e038c01083b8812f0afc063854f01aa033c59080cb012e03243258032812f0afc06380cb164201bc2528096819f031c067810681ab0afc063854f021a035407183cd09b9043606380cb057e2c8408680978092025c019410d8aae034e0db84b88197032c06980da821303ac6fe4107817a01ba071c13f018e038a06ec0dd0a0a369a080c2c109b2041c085810915e60402085c0c11a39042608382c10aaa073c381876f02121a0c00e8cb70e0d0426160827f0d06056465b830a820f120c26c83df0e0502de05b80ad01621d12080cbe909e2137402b8331085d01ee03d804a81ff139c00d40f981f2006207ec5cd0d1103e6081802a80d301a414e802b053a03e4081801881f3254401f40d7819a1c62034c67f01f6072423582c302f630ec2fd80d700d101ee03d801a805b03640b286c301b606140168ea881eb059406c80e281330d2c04c40f386aa0262078c3d7013103be1a3809881db0d5c04c40eb88660262072c43f091501be22b806e81c7116403740db88b601ba06cc37500dd) (ReplayFast.packedGroup 5 0x443e74027897601bc01784de8047009c02580490046204400887cf04ce1dbc3ed40278f1e009c4078007100a00d4075402780921234025824f102202043e78ad70b7e170c2e5866900c5008e12b804a803b03c40a58052800b01a4002401b80ca001200bc0130e4d00460358004801b15040154005806a0014011800300da021a002c049000a00dc01a82571502003453e8c8b002e3354168839d025a009a006c0ef14f500166658005006a2d9c013802300cd00167338005013a00b4013803501090016733800503de0044006801b006a005a00dc01d00c201f4020854909e6009c1ad801a801b0014008800d097a351200dc3bd1916006a043c0f1004d021607680991285020e041883080cf03c4001403180ce308c73084aa8003009c0358007006a009c000812302e200c402480650e22021405b80b2810b054c013812305420afc2a7816b010a021c09a8a3501e62472043c91501e6284a042ca110542054c15f81350a9e05ac518403180d2009a00ec01d0061020e00e8558801303a40044081810a002203fc01d014501f635d800880f7007414b4077803a0b2203acea5001101ce00e80e680e30074212406f803a3a7a036c01d183901ae14d800880d314f400440678aa20022032c53b00110186294800880bf007443e405b803a213a02cc01d0ebd015e00e882080ab00744414053803a21ea027c01d0e49013600e82de809700743f5404989a60022023c01d0f21011600e825e808314fc004403f803a1e8a01ec01d104500ee00e8826807300743764037803a223a000c00909ae002401389fb13de03bc4f980f31216058c4f2803713ce08e466a800100a614ec01c812513ba27140c3803b06360c644fb803d13fa1314016403d876630f410c8b0a807700244fd89ef01e6242c03280ad01de27cc2698340807327ec4f780f3008e242a01bc01d13de27ec0798bdb121500d626b80088067031c0c0402f803a04e2013c00909ae00242698ab5004e25140798aa8804f009c6458b690d9a1372016c3cb09e1009e5568ab501de2aa2001c007001200b40a9880f117600cc0018e2502fe03dc3de84d3005e15042a18871027e009a017c01d111a094c0174003803a00b401988bb111a203c28d82d301f6000c1f486fb115623b400a40038e2a11c401a85410a8621c415f813f02f6009c00181be806b007444680f70f7a094c1bf803302a600be28d854713ae18040178b988067139c27287bd01ee22aa016c80f0f02001c009802d0e2a139c27287bd11560224033402d803a00b42b2810305a6374406e8e2510e2047c27e80890f3d00b608185d904f900a6272801e802b))) (q (ReplayFast.packedGroup 4 0x15c02a84e508d6031c010803c8003001c07b803500aa12ec13f81ef03f601d400e83e9000229d42078a68802f001c0058035003607bc291801300aa12ec0118059007201ec36585d90bb6187c32986330ede005c02d84eb00a2137402f836509ca05fc0a5838c8037004c008803a803305fc02140138026004400c87470032008c0058013002212ec08b876f00e5006600280230016004425d82c501ee07ec00c80750a9e031c2a0803503de146c00a800707d2000c03388a501d629d200cc0230016146c00280f7006a004441880150a8200ca009c023006a095c00985f90cc62e141068029000a002c00884bb0ede01dc0a480828027001c0a98013020635da00bc4bf0982142420980ef0829002e00b80190016004401280228033001c011800b002e004c081827d0bb215940bc80630046005c008863f0075005e00880070016005c0118019009e040c00d8045008e07bc5a7871100fe278200cc00b0e56004403f8795000e002c00b80230206006c0f786cb1b7217640d385c1040a017438881268017004400280450976008c28d807f006a002c3ca803f03de099c3cd8aeb03f61ec4470801480170014011803500fe011431f84e706e22074575800b106200640a588e68047008c0248810804712ec665804b04ae008c0138a5503de) (q (ReplayFast.packedGroup 3 0x2c01188ad00321e12003c009000a012400084b5000d002600880490002210a003c023000a095c02480011bea22b42ec8565003d001612b8011000601240008469000a01145a68031000e0024038804d001d001e00280030092008c00087bf000e003403c400f95122a1c0778a84800b000c234800f0009002e02480010015000e00880490046146c00080370016210c001825701d603c46dd8785002e004c45683e911de005200bc0490002000c078800b01d600dc12b8071009a2a240368abe800f001c0614005800a153a009c00515d5002e00388bc80030044002800b002e138c00380350026002c00b80f70002) (ReplayFast.packedGroup 1 0x6a0124000803700920004002800309ca22b2001c001000a0124001800700ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21658 : (runProg 6 (evenMask 217) (s21658,get4 s21658 0) p21658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h63 h64 h75 h76 h84 h87 h90 h98 h107 h108 h114 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u116 := (R (R (R u114 (R (R Z2607 u98 98) u113 113) 114) u118 118) u122 122)
  have u82 := (R (R (R u114 (R (R Z2611 u98 98) u113 113) 114) u118 118) u122 122)
  have u52 := (R u116 Z2666 116)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s21658 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5375 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52),(R (R Z7184 u75 75) u108 108),(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52),(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52)⟩,(R u121 (R u107 Z2121 107) 121),Z3619⟩,⟨⟨Z270,Z5615,Z270,Z270⟩,⟨Z1358,(R (R Z7693 u28 28) u108 108),Z1358,Z1358⟩,Z2431,Z3873⟩,⟨⟨Z458,(R Z6731 u75 75),Z458,Z458⟩,Z1650,(R u57 Z2940 57),(R (R Z4585 u63 63) u127 127)⟩,⟨⟨Z704,Z6898,Z704,Z704⟩,Z1925,Z3384,(R (R Z5041 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z5432,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1098 u18 18) u30 30),(R Z7322 u28 28),(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,(R (R (R Z2188 u98 98) u108 108) u122 122),Z3677⟩,⟨⟨(R u7 Z314 7),(R (R Z5707 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1447,(R Z7736 u28 28),Z1447,Z1447⟩,Z2488,Z4114⟩,⟨⟨(R u76 Z584 76),(R Z6785 u98 98),(R u76 Z584 76),(R u76 Z584 76)⟩,Z1723,(R u57 Z3022 57),(R (R Z4731 u63 63) u127 127)⟩,⟨⟨(R u71 Z746 71),(R Z6961 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z1975 u98 98) u118 118),Z3445,Z5245⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5493 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1143 7),(R Z7444 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2310,Z3737⟩,⟨⟨(R u7 Z337 7),Z5818,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 Z1541 126),(R Z7791 u108 108),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2638 u52 52),(R (R (R Z4309 u63 63) u90 90) u127 127)⟩,⟨⟨Z631,(R (R Z6840 u28 28) u98 98),Z631,Z631⟩,Z1814,(R u62 (R u57 Z3130 57) 62),Z4958⟩,⟨⟨(R u76 Z796 76),(R Z7037 u75 75),(R u76 Z796 76),(R u76 Z796 76)⟩,(R u71 Z2013 71),Z3512,(R (R Z5312 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z5544,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z7593 u28 28) u108 108),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,(R u126 Z2380 126),Z3823⟩,⟨⟨(R u71 Z369 71),Z6407,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1603 u87 87) u127 127),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R Z4417 u63 63) u127 127)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6875,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R u116 Z1863 116),Z3328,Z4992⟩,⟨⟨(R u65 Z851 65),Z7096,(R u65 Z851 65),(R u65 Z851 65)⟩,Z2067,Z3574,(R Z5342 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,(R (R Z7238 u28 28) u75 75),Z1023,Z1023⟩,(R u121 Z2128 121),Z3641⟩,⟨⟨Z289,(R (R Z5631 u63 63) u127 127),Z289,Z289⟩,⟨Z1372,(R Z7701 u108 108),Z1372,Z1372⟩,(R u107 Z2440 107),Z3877⟩,⟨⟨(R u76 Z467 76),Z6741,(R u76 Z467 76),(R u76 Z467 76)⟩,Z1655,(R u57 Z2945 57),(R (R Z4646 u63 63) u127 127)⟩,⟨⟨(R u7 Z713 7),(R Z6924 u98 98),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1937,Z3390,(R Z5195 u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5444,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u82 Z1107 82),(R Z7357 u28 28),(R u82 Z1107 82),(R u82 Z1107 82)⟩,(R (R u107 (R Z2237 u75 75) 107) u108 108),Z3692⟩,⟨⟨(R u71 Z319 71),Z5736,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1472 u30 30),(R (R Z7743 u28 28) u98 98),(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2500,(R (R Z4120 u63 63) u127 127)⟩,⟨⟨(R (R u76 (R Z595 u75 75) 76) u108 108),(R Z6808 u28 28),(R (R u76 (R Z595 u75 75) 76) u108 108),(R (R u76 (R Z595 u75 75) 76) u108 108)⟩,(R Z1787 u43 43),(R u121 Z3048 121),Z4935⟩,⟨⟨Z761,(R Z6982 u28 28),Z761,Z761⟩,(R u7 Z1984 7),Z3454,Z5256⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5511,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1149 7),(R (R Z7464 u98 98) u108 108),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2320 u46 46),Z3750⟩,⟨⟨(R u7 Z341 7),(R (R Z5837 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1554,(R (R Z7808 u98 98) u108 108),Z1554,Z1554⟩,(R u116 Z2647 116),Z4315⟩,⟨⟨Z644,(R Z6847 u28 28),Z644,Z644⟩,Z1822,(R u126 Z3202 126),Z4966⟩,⟨⟨Z800,Z7055,Z800,Z800⟩,(R u71 Z2021 71),Z3524,(R Z5320 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5559,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1242 57),(R Z7607 u98 98),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u126 Z2388 126),Z3832⟩,⟨⟨(R u1 Z389 1),(R Z6517 u108 108),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1614,(R u62 Z2792 62),(R (R Z4466 u63 63) u127 127)⟩,⟨⟨Z683,Z6885,Z683,Z683⟩,(R Z1894 u53 53),Z3341,Z5010⟩,⟨⟨(R (R (R u82 Z911 82) u84 84) u90 90),(R Z7124 u108 108),(R (R (R u82 Z911 82) u84 84) u90 90),(R (R (R u82 Z911 82) u84 84) u90 90)⟩,(R Z2077 u120 120),Z3593,(R Z5350 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1056 117),(R (R Z7267 u75 75) u98 98),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R Z2157 u46 46),Z3647⟩,⟨⟨Z294,(R (R Z5652 u63 63) u127 127),Z294,Z294⟩,⟨(R Z1390 u75 75),Z7713,(R Z1390 u75 75),(R Z1390 u75 75)⟩,Z2461,Z4055⟩,⟨⟨(R u76 Z481 76),(R Z6749 u75 75),(R u76 Z481 76),(R u76 Z481 76)⟩,(R u1 Z1663 1),(R u121 Z2957 121),(R (R Z4670 u63 63) u127 127)⟩,⟨⟨(R u7 Z720 7),(R Z6928 u108 108),(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1950 u46 46),Z3422,Z5209⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5463 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1116,(R Z7372 u98 98),Z1116,Z1116⟩,(R u107 (R Z2241 u75 75) 107),Z3710⟩,⟨⟨(R u71 Z326 71),Z5761,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1490,(R Z7754 u28 28),Z1490,Z1490⟩,Z2504,Z4215⟩,⟨⟨Z599,(R Z6814 u108 108),Z599,Z599⟩,Z1792,Z3071,(R Z4939 u90 90)⟩,⟨⟨(R Z780 u12 12),(R (R Z6993 u28 28) u98 98),(R Z780 u12 12),(R Z780 u12 12)⟩,(R u7 Z1992 7),Z3470,(R (R Z5267 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5522,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z7568 u28 28),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,Z2336,Z3756⟩,⟨⟨(R u71 Z361 71),(R (R Z5868 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1574,Z7824,Z1574,Z1574⟩,(R Z2665 u113 113),(R (R Z4367 u63 63) u127 127)⟩,⟨⟨Z651,(R Z6858 u98 98),Z651,Z651⟩,Z1829,(R u126 Z3302 126),Z4972⟩,⟨⟨Z808,Z7063,Z808,Z808⟩,Z2041,Z3534,(R Z5327 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5571 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1277 121),Z7615,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 Z2394 126),Z3859⟩,⟨⟨(R u65 Z421 65),Z6679,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1633,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R Z4510 u63 63) u127 127)⟩,⟨⟨Z693,Z6890,Z693,Z693⟩,Z1902,Z3355,Z5019⟩,⟨⟨Z943,(R (R Z7148 u98 98) u108 108),Z943,Z943⟩,(R Z2081 u120 120),Z3609,(R Z5356 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5423,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,(R Z7299 u98 98),Z1076,Z1076⟩,(R (R (R Z2183 u98 98) u108 108) u122 122),Z3663⟩,⟨⟨Z298,Z5680,Z298,Z298⟩,⟨(R u76 Z1426 76),(R Z7723 u108 108),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R (R Z2477 u46 46) u64 64),Z4066⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z6764,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,(R u65 Z1698 65),(R u62 (R u57 Z2971 57) 62),(R (R Z4706 u63 63) u127 127)⟩,⟨⟨(R u71 Z733 71),Z6939,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1965,Z3428,Z5233⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5472 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1135 7),(R Z7394 u108 108),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2259,Z3729⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z5772,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R Z1498 u125 125),(R (R Z7765 u28 28) u108 108),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u57 Z2522 57),(R Z4271 u90 90)⟩,⟨⟨Z625,Z6832,Z625,Z625⟩,(R u107 Z1799 107),(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z4950 u90 90)⟩,⟨⟨Z788,(R Z7005 u108 108),Z788,Z788⟩,(R u7 Z1997 7),Z3501,(R (R Z5291 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5537,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R (R Z7589 u28 28) u98 98),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,(R Z2345 u125 125),Z3762⟩,⟨⟨(R u71 Z365 71),Z6127,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1582,(R (R u116 (R Z2717 u84 84) 116) u120 120),Z4382⟩,⟨⟨Z657,(R Z6865 u108 108),Z657,Z657⟩,(R Z1843 u52 52),Z3317,Z4981⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z7074 u98 98),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,Z2052,Z3568,(R Z5333 u90 90)⟩⟩,⟨⟨⟨Z247,(R (R Z5597 u63 63) u127 127),Z247,Z247⟩,⟨(R (R (R Z1310 u18 18) u28 28) u30 30),(R Z7688 u28 28),(R (R (R Z1310 u18 18) u28 28) u30 30),(R (R (R Z1310 u18 18) u28 28) u30 30)⟩,(R Z2423 u43 43),Z3863⟩,⟨⟨(R Z436 u75 75),(R Z6723 u98 98),(R Z436 u75 75),(R Z436 u75 75)⟩,Z1642,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R Z4551 u63 63) u127 127)⟩,⟨⟨Z700,Z6894,Z700,Z700⟩,(R u117 Z1911 117),Z3375,Z5034⟩,⟨⟨(R Z967 u84 84),(R Z7159 u108 108),(R Z967 u84 84),(R Z967 u84 84)⟩,(R u121 (R u107 Z2112 107) 121),Z3615,(R Z5366 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5380 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R u20 (R Z994 u18 18) 20) u28 28) u52 52),(R (R Z7198 u75 75) u108 108),(R (R (R u20 (R Z994 u18 18) 20) u28 28) u52 52),(R (R (R u20 (R Z994 u18 18) 20) u28 28) u52 52)⟩,(R u121 (R u107 Z2123 107) 121),Z3620⟩,⟨⟨Z272,(R (R Z5616 u63 63) u127 127),Z272,Z272⟩,⟨(R Z1363 u28 28),(R Z7696 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u107 Z2432 107),Z3874⟩,⟨⟨Z459,Z6732,Z459,Z459⟩,Z1651,(R u57 Z2941 57),(R (R Z4586 u63 63) u127 127)⟩,⟨⟨Z705,Z6900,Z705,Z705⟩,Z1928,Z3385,Z5049⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5436,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1101 u18 18) u30 30),(R Z7328 u108 108),(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,(R u107 Z2226 107),Z3689⟩,⟨⟨(R u7 Z315 7),Z5715,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1461,(R (R Z7737 u28 28) u108 108),Z1461,Z1461⟩,Z2489,Z4116⟩,⟨⟨(R u76 Z586 76),Z6786,(R u76 Z586 76),(R u76 Z586 76)⟩,Z1734,(R u57 Z3033 57),(R (R Z4732 u63 63) u127 127)⟩,⟨⟨(R u71 Z751 71),Z6966,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1976 u98 98) u118 118),Z3449,(R (R Z5246 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5502 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1145 7),(R (R Z7449 u28 28) u108 108),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2316 u46 46),Z3738⟩,⟨⟨(R u7 Z338 7),Z5821,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u126 Z1542 126),(R Z7798 u98 98),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u116 Z2644 116),(R (R (R Z4310 u63 63) u90 90) u127 127)⟩,⟨⟨Z632,(R Z6841 u28 28),Z632,Z632⟩,Z1818,(R u62 (R u57 Z3131 57) 62),Z4959⟩,⟨⟨(R u76 Z797 76),(R Z7038 u75 75),(R u76 Z797 76),(R u76 Z797 76)⟩,(R u71 Z2016 71),Z3515,(R Z5313 u90 90)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5546,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z7594 u28 28),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,(R u126 Z2382 126),Z3827⟩,⟨⟨(R u71 Z370 71),(R Z6411 u28 28),(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1604 u87 87) u127 127),(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R Z4418 u63 63) u127 127)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z6877,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R (R Z1866 u98 98) u108 108),Z3333,Z4995⟩,⟨⟨(R u65 Z854 65),(R Z7097 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2069,Z3575,(R Z5344 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5398 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1044,(R (R Z7244 u75 75) u108 108),Z1044,Z1044⟩,Z2136,Z3642⟩,⟨⟨Z290,Z5636,Z290,Z290⟩,⟨Z1376,(R Z7705 u98 98),Z1376,Z1376⟩,(R Z2451 u127 127),Z3878⟩,⟨⟨(R u76 Z470 76),Z6743,(R u76 Z470 76),(R u76 Z470 76)⟩,Z1656,(R u57 Z2947 57),(R (R Z4647 u63 63) u127 127)⟩,⟨⟨(R u7 Z714 7),Z6925,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1943,Z3412,(R Z5197 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5447,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 Z1108 82),(R (R Z7358 u28 28) u108 108),(R u82 Z1108 82),(R u82 Z1108 82)⟩,(R (R u107 (R Z2238 u75 75) 107) u108 108),Z3696⟩,⟨⟨(R u71 Z320 71),(R (R Z5737 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1484,(R (R (R Z7744 u28 28) u98 98) u108 108),Z1484,Z1484⟩,(R Z2501 u108 108),(R Z4191 u90 90)⟩,⟨⟨(R (R u76 (R Z596 u75 75) 76) u108 108),(R Z6810 u98 98),(R (R u76 (R Z596 u75 75) 76) u108 108),(R (R u76 (R Z596 u75 75) 76) u108 108)⟩,Z1788,(R u121 (R u107 Z3058 107) 121),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨Z773,Z6987,Z773,Z773⟩,(R u7 Z1986 7),Z3456,(R (R Z5257 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z5514,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1182,Z7469,Z1182,Z1182⟩,Z2325,Z3752⟩,⟨⟨(R u7 Z342 7),Z5845,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1555,(R Z7809 u98 98),Z1555,Z1555⟩,(R u116 Z2649 116),Z4322⟩,⟨⟨Z646,Z6849,Z646,Z646⟩,Z1823,(R u126 Z3203 126),Z4968⟩,⟨⟨(R u76 Z801 76),Z7057,(R u76 Z801 76),(R u76 Z801 76)⟩,(R u71 Z2022 71),Z3528,(R Z5322 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5565 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1248 57),(R (R Z7608 u98 98) u108 108),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u126 Z2390 126),Z3835⟩,⟨⟨(R u1 Z392 1),(R Z6519 u108 108),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2825,(R (R Z4467 u63 63) u127 127)⟩,⟨⟨Z685,Z6886,Z685,Z685⟩,Z1898,Z3351,(R (R Z5011 u63 63) u127 127)⟩,⟨⟨Z917,(R Z7141 u108 108),Z917,Z917⟩,Z2078,Z3595,(R (R (R Z5351 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1058 117),(R (R Z7283 u75 75) u108 108),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R Z2159 u46 46),Z3651⟩,⟨⟨Z295,Z5655,Z295,Z295⟩,⟨(R Z1391 u75 75),(R Z7714 u108 108),(R Z1391 u75 75),(R Z1391 u75 75)⟩,Z2463,(R Z4059 u90 90)⟩,⟨⟨(R Z491 u90 90),(R Z6757 u75 75),(R Z491 u90 90),(R Z491 u90 90)⟩,(R u1 Z1666 1),(R u121 Z2963 121),(R (R Z4671 u63 63) u127 127)⟩,⟨⟨(R u7 Z722 7),Z6933,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1952,Z3424,Z5211⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5465,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u82 Z1119 82),(R Z7384 u108 108),(R u82 Z1119 82),(R u82 Z1119 82)⟩,Z2253,Z3713⟩,⟨⟨(R u71 Z327 71),Z5763,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1495 u125 125),(R (R Z7755 u28 28) u108 108),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R Z2505 u108 108),Z4223⟩,⟨⟨Z609,Z6822,Z609,Z609⟩,(R u107 Z1793 107),(R (R Z3092 u52 52) u64 64),(R Z4940 u90 90)⟩,⟨⟨(R Z783 u12 12),(R Z6995 u28 28),(R Z783 u12 12),(R Z783 u12 12)⟩,(R u7 Z1993 7),Z3471,Z5270⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5525,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u56 Z1197 56),(R Z7578 u28 28),(R u56 Z1197 56),(R u56 Z1197 56)⟩,Z2339,Z3757⟩,⟨⟨(R u71 Z362 71),Z6031,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1578 u63 63),(R Z7827 u108 108),(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u116 (R u114 Z2694 114) 116),Z4370⟩,⟨⟨Z652,(R (R Z6859 u98 98) u108 108),Z652,Z652⟩,Z1831,(R u126 Z3303 126),Z4977⟩,⟨⟨(R u1 Z823 1),(R Z7064 u108 108),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u56 Z2042 56),Z3563,(R Z5328 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5580 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1279 121),(R Z7619 u108 108),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2401,Z3860⟩,⟨⟨(R u65 Z422 65),Z6713,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1637,(R u56 Z2888 56),(R (R Z4511 u63 63) u127 127)⟩,⟨⟨Z695,(R Z6891 u28 28),Z695,Z695⟩,(R u117 Z1903 117),Z3359,(R (R Z5020 u63 63) u127 127)⟩,⟨⟨Z958,Z7153,Z958,Z958⟩,(R Z2082 u120 120),Z3611,(R Z5361 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5424,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,Z7300,Z1079,Z1079⟩,(R (R Z2185 u108 108) u122 122),Z3670⟩,⟨⟨(R u7 Z304 7),(R (R Z5686 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u76 Z1430 76),(R Z7727 u108 108),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R (R Z2478 u46 46) u64 64),Z4068⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z6772,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,(R u65 Z1700 65),(R u62 (R u57 Z2972 57) 62),(R (R Z4707 u63 63) u127 127)⟩,⟨⟨(R u71 Z739 71),Z6940,(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1971 u98 98) u118 118),Z3430,(R (R Z5234 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5481,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1137 7),(R Z7413 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2264 u12 12) u43 43),Z3732⟩,⟨⟨Z334,(R (R Z5773 u63 63) u127 127),Z334,Z334⟩,⟨(R u126 Z1530 126),(R (R Z7772 u98 98) u108 108),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2613,(R Z4274 u90 90)⟩,⟨⟨Z626,Z6834,Z626,Z626⟩,(R u107 Z1802 107),(R u116 Z3106 116),(R (R (R Z4951 u63 63) u90 90) u127 127)⟩,⟨⟨(R u76 Z790 76),(R Z7023 u108 108),(R u76 Z790 76),(R u76 Z790 76)⟩,(R u71 Z2007 71),Z3503,Z5296⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5540,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1222,(R Z7590 u28 28),Z1222,Z1222⟩,(R Z2346 u125 125),Z3763⟩,⟨⟨(R u71 Z366 71),(R Z6131 u28 28),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1591,(R u117 Z2761 117),Z4383⟩,⟨⟨Z663,Z6866,Z663,Z663⟩,(R u116 Z1850 116),Z3319,Z4984⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z7075,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,Z2057,Z3569,(R (R (R Z5339 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨Z267,Z5601,Z267,Z267⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z7689 u28 28) u98 98),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R (R Z2426 u43 43) u63 63),Z3864⟩,⟨⟨Z440,Z6724,Z440,Z440⟩,Z1643,(R (R u56 (R Z2903 u52 52) 56) u64 64),Z4558⟩,⟨⟨Z701,Z6895,Z701,Z701⟩,(R u117 Z1914 117),Z3376,(R (R Z5035 u63 63) u127 127)⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R Z7163 u108 108),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,(R u121 Z2115 121),Z3616,(R Z5368 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5381 u63 63) u90 90) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R (R Z7217 u28 28) u75 75),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,(R u121 (R u107 Z2125 107) 121),Z3632⟩,⟨⟨Z287,Z5625,Z287,Z287⟩,⟨(R Z1364 u28 28),(R Z7697 u98 98),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u107 Z2434 107),Z3875⟩,⟨⟨Z460,Z6733,Z460,Z460⟩,Z1652,(R u57 Z2943 57),(R (R Z4587 u63 63) u127 127)⟩,⟨⟨(R u7 Z707 7),(R (R Z6913 u75 75) u108 108),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1931,Z3386,(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5438,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1102 u18 18) u30 30),(R Z7339 u108 108),(R (R Z1102 u18 18) u30 30),(R (R Z1102 u18 18) u30 30)⟩,(R u107 Z2232 107),Z3690⟩,⟨⟨(R u7 Z317 7),(R (R Z5716 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1469 u30 30),(R (R Z7741 u28 28) u98 98),(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2490,(R (R Z4118 u63 63) u127 127)⟩,⟨⟨(R u76 Z589 76),Z6788,(R u76 Z589 76),(R u76 Z589 76)⟩,(R Z1735 u50 50),(R u121 Z3046 121),Z4924⟩,⟨⟨(R Z754 u75 75),(R Z6967 u108 108),(R Z754 u75 75),(R Z754 u75 75)⟩,Z1977,Z3451,Z5248⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5508 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1146 7),(R Z7461 u98 98),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2318 u46 46),Z3739⟩,⟨⟨(R u7 Z339 7),(R (R Z5822 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u126 Z1546 126),(R (R Z7799 u98 98) u108 108),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u116 Z2645 116),(R (R (R Z4311 u63 63) u90 90) u127 127)⟩,⟨⟨Z635,(R Z6843 u28 28),Z635,Z635⟩,Z1819,(R u62 Z3181 62),Z4964⟩,⟨⟨Z798,(R Z7048 u75 75),Z798,Z798⟩,(R u71 Z2018 71),Z3517,(R Z5314 u90 90)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5549,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1235,(R Z7596 u28 28),Z1235,Z1235⟩,(R u126 Z2384 126),Z3829⟩,⟨⟨Z386,Z6431,Z386,Z386⟩,(R (R Z1605 u87 87) u127 127),(R u62 (R u56 Z2786 56) 62),(R (R Z4419 u63 63) u127 127)⟩,⟨⟨Z679,(R Z6878 u108 108),Z679,Z679⟩,Z1871,Z3335,Z5000⟩,⟨⟨(R u114 (R u82 Z897 82) 114),Z7102,(R u114 (R u82 Z897 82) 114),(R u114 (R u82 Z897 82) 114)⟩,Z2071,Z3589,(R Z5345 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5401 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1046 u53 53),(R (R (R Z7253 u28 28) u75 75) u108 108),(R Z1046 u53 53),(R Z1046 u53 53)⟩,Z2140,Z3644⟩,⟨⟨Z291,(R (R Z5637 u63 63) u127 127),Z291,Z291⟩,⟨Z1385,(R Z7707 u98 98),Z1385,Z1385⟩,Z2454,Z3879⟩,⟨⟨(R u76 Z477 76),(R Z6744 u108 108),(R u76 Z477 76),(R u76 Z477 76)⟩,Z1658,(R u57 Z2948 57),(R (R Z4648 u63 63) u127 127)⟩,⟨⟨(R u7 Z716 7),Z6926,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1945 u46 46),Z3413,(R Z5206 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5452,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z1113 82),(R Z7362 u98 98),(R u82 Z1113 82),(R u82 Z1113 82)⟩,(R (R u107 (R Z2239 u75 75) 107) u108 108),Z3707⟩,⟨⟨(R u71 Z322 71),(R (R Z5746 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1485,(R Z7749 u28 28),Z1485,Z1485⟩,(R Z2502 u108 108),Z4199⟩,⟨⟨(R (R u76 (R Z597 u75 75) 76) u108 108),Z6811,(R (R u76 (R Z597 u75 75) 76) u108 108),(R (R u76 (R Z597 u75 75) 76) u108 108)⟩,(R Z1790 u43 43),(R u121 Z3059 121),(R Z4937 u90 90)⟩,⟨⟨Z774,(R Z6988 u108 108),Z774,Z774⟩,(R u7 Z1987 7),Z3458,Z5263⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z5519,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u20 Z1183 20),(R Z7470 u108 108),(R u20 Z1183 20),(R u20 Z1183 20)⟩,Z2330,Z3753⟩,⟨⟨(R u7 Z343 7),(R (R Z5846 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1556,(R (R Z7812 u98 98) u108 108),Z1556,Z1556⟩,Z2658,Z4330⟩,⟨⟨Z647,(R Z6852 u108 108),Z647,Z647⟩,Z1825,(R u126 Z3209 126),Z4969⟩,⟨⟨(R u76 Z802 76),(R Z7060 u98 98),(R u76 Z802 76),(R u76 Z802 76)⟩,(R u71 Z2023 71),Z3531,(R Z5325 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5567,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1274 121),Z7613,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u126 Z2391 126),Z3854⟩,⟨⟨(R u1 Z398 1),(R Z6611 u98 98),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u56 Z2832 56),(R (R Z4468 u63 63) u127 127)⟩,⟨⟨Z686,Z6888,Z686,Z686⟩,Z1899,Z3352,Z5014⟩,⟨⟨(R u20 Z924 20),(R Z7145 u98 98),(R u20 Z924 20),(R u20 Z924 20)⟩,(R Z2079 u120 120),Z3596,(R Z5353 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5418,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u117 Z1067 117),Z7294,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R Z2161 u46 46),Z3656⟩,⟨⟨Z296,(R (R Z5662 u63 63) u127 127),Z296,Z296⟩,⟨(R Z1392 u75 75),Z7715,(R Z1392 u75 75),(R Z1392 u75 75)⟩,Z2472,Z4062⟩,⟨⟨(R Z514 u12 12),(R Z6759 u75 75),(R Z514 u12 12),(R Z514 u12 12)⟩,(R u1 Z1669 1),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R Z4672 u63 63) u127 127)⟩,⟨⟨(R u7 Z723 7),Z6935,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1954,Z3425,(R (R Z5221 u63 63) u127 127)⟩⟩,⟨⟨⟨Z35,Z5466,Z35,Z35⟩,⟨(R Z1126 u118 118),(R Z7388 u108 108),(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2254,Z3715⟩,⟨⟨(R u71 Z329 71),(R (R Z5767 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1496 u125 125),(R (R Z7759 u28 28) u108 108),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R Z2506 u108 108),(R (R Z4251 u63 63) u127 127)⟩,⟨⟨Z620,(R Z6829 u28 28),Z620,Z620⟩,Z1794,(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z4945 u90 90)⟩,⟨⟨(R u76 Z785 76),(R Z6996 u28 28),(R u76 Z785 76),(R u76 Z785 76)⟩,(R u7 Z1995 7),Z3472,Z5275⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5531 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z1199 20),(R Z7584 u108 108),(R u20 Z1199 20),(R u20 Z1199 20)⟩,(R Z2342 u125 125),Z3759⟩,⟨⟨(R u71 Z363 71),Z6049,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1579 u63 63),(R Z7843 u108 108),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u116 (R u114 Z2695 114) 116),Z4372⟩,⟨⟨Z653,(R Z6860 u98 98),Z653,Z653⟩,Z1833,(R u126 Z3306 126),(R (R Z4978 u63 63) u127 127)⟩,⟨⟨(R u1 Z825 1),Z7069,(R u1 Z825 1),(R u1 Z825 1)⟩,(R u56 Z2044 56),Z3564,(R Z5330 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5586 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1280 121),(R Z7623 u108 108),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2403,Z3861⟩,⟨⟨(R u65 Z430 65),Z6715,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1639,(R u56 Z2894 56),Z4515⟩,⟨⟨Z696,Z6892,Z696,Z696⟩,(R u117 Z1905 117),Z3372,Z5029⟩,⟨⟨(R (R Z964 u84 84) u87 87),Z7155,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,Z2083,Z3613,(R (R (R Z5362 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5430 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1092,Z7302,Z1092,Z1092⟩,(R (R (R Z2186 u98 98) u108 108) u122 122),Z3672⟩,⟨⟨(R u7 Z305 7),(R (R Z5692 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u76 Z1439 76),(R (R Z7733 u28 28) u98 98),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R (R Z2480 u46 46) u64 64),Z4074⟩,⟨⟨(R Z519 u43 43),Z6774,(R Z519 u43 43),(R Z519 u43 43)⟩,(R u65 Z1703 65),Z3018,(R (R Z4708 u63 63) u127 127)⟩,⟨⟨(R u71 Z740 71),Z6941,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R Z1973 u98 98) u118 118),Z3441,Z5237⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5487 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1139 7),(R Z7419 u108 108),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2267 u12 12) u43 43),Z3733⟩,⟨⟨(R u7 Z335 7),(R (R Z5782 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u126 Z1535 126),(R Z7783 u108 108),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2632,(R Z4275 u90 90)⟩,⟨⟨Z628,(R Z6835 u108 108),Z628,Z628⟩,(R u107 Z1805 107),(R u116 Z3115 116),Z4952⟩,⟨⟨(R u76 Z791 76),(R Z7031 u108 108),(R u76 Z791 76),(R u76 Z791 76)⟩,(R u71 Z2010 71),Z3505,(R (R Z5297 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z5541 u63 63) u127 127),Z141,Z141⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z7591 u28 28),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,(R Z2347 u125 125),Z3764⟩,⟨⟨(R u71 Z367 71),Z6331,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1600 u87 87),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z4384⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z6870 u108 108),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1851,Z3322,Z4989⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z7077,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,Z2058,Z3570,(R Z5340 u90 90)⟩⟩,⟨⟨⟨Z268,(R (R Z5607 u63 63) u127 127),Z268,Z268⟩,⟨(R (R (R Z1314 u18 18) u28 28) u30 30),(R Z7690 u28 28),(R (R (R Z1314 u18 18) u28 28) u30 30),(R (R (R Z1314 u18 18) u28 28) u30 30)⟩,(R u107 Z2428 107),Z3866⟩,⟨⟨Z447,Z6726,Z447,Z447⟩,Z1646,(R (R u56 (R Z2904 u52 52) 56) u64 64),Z4562⟩,⟨⟨Z702,Z6896,Z702,Z702⟩,Z1919,Z3380,Z5037⟩,⟨⟨(R Z969 u87 87),Z7166,(R Z969 u87 87),(R Z969 u87 87)⟩,(R u121 Z2117 121),Z3617,(R Z5371 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5390 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52),(R (R Z7223 u75 75) u108 108),(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52),(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52)⟩,(R u121 Z2126 121),Z3633⟩,⟨⟨Z288,Z5630,Z288,Z288⟩,⟨(R Z1365 u28 28),Z7698,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u107 Z2438 107),Z3876⟩,⟨⟨(R Z462 u12 12),(R Z6740 u98 98),(R Z462 u12 12),(R Z462 u12 12)⟩,Z1654,(R u57 Z2944 57),(R (R Z4588 u63 63) u127 127)⟩,⟨⟨(R u7 Z710 7),Z6919,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1934,Z3388,(R (R Z5056 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5442 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z1103 82),(R Z7349 u108 108),(R u82 Z1103 82),(R u82 Z1103 82)⟩,(R (R u107 Z2236 107) u108 108),Z3691⟩,⟨⟨(R u71 Z318 71),(R (R Z5731 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1470 u30 30),(R (R Z7742 u28 28) u98 98),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2495,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R (R u76 (R Z594 u75 75) 76) u108 108),(R Z6789 u108 108),(R (R u76 (R Z594 u75 75) 76) u108 108),(R (R u76 (R Z594 u75 75) 76) u108 108)⟩,Z1765,(R u121 (R u107 Z3047 107) 121),Z4927⟩,⟨⟨Z758,Z6976,Z758,Z758⟩,(R u7 Z1981 7),Z3452,Z5251⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z5509,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u7 Z1148 7),(R Z7463 u98 98),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2319 u46 46),Z3741⟩,⟨⟨(R u7 Z340 7),(R (R Z5831 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1553,(R Z7800 u98 98),Z1553,Z1553⟩,(R u116 Z2646 116),(R (R (R Z4312 u63 63) u90 90) u127 127)⟩,⟨⟨Z641,(R (R Z6844 u28 28) u108 108),Z641,Z641⟩,Z1820,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨Z799,(R (R Z7049 u75 75) u108 108),Z799,Z799⟩,(R u71 Z2019 71),Z3519,(R Z5315 u90 90)⟩⟩,⟨⟨⟨Z194,(R (R Z5550 u63 63) u127 127),Z194,Z194⟩,⟨(R u57 Z1239 57),(R Z7605 u98 98),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u126 Z2386 126),Z3830⟩,⟨⟨Z387,Z6515,Z387,Z387⟩,Z1606,(R u62 (R u56 Z2787 56) 62),(R (R Z4420 u63 63) u127 127)⟩,⟨⟨Z680,(R Z6884 u75 75),Z680,Z680⟩,Z1893,Z3337,(R (R Z5001 u63 63) u127 127)⟩,⟨⟨(R u114 (R u82 Z909 82) 114),Z7123,(R u114 (R u82 Z909 82) 114),(R u114 (R u82 Z909 82) 114)⟩,Z2074,Z3591,(R Z5347 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1049 u53 53),(R (R Z7261 u75 75) u108 108),(R Z1049 u53 53),(R Z1049 u53 53)⟩,Z2151,Z3645⟩,⟨⟨Z293,(R (R Z5646 u63 63) u127 127),Z293,Z293⟩,⟨(R Z1388 u75 75),(R (R Z7708 u98 98) u108 108),(R Z1388 u75 75),(R Z1388 u75 75)⟩,Z2459,Z3881⟩,⟨⟨(R u76 Z479 76),Z6745,(R u76 Z479 76),(R u76 Z479 76)⟩,Z1659,(R u121 Z2956 121),Z4666⟩,⟨⟨(R u7 Z719 7),Z6927,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1948 u46 46),Z3415,(R (R (R Z5207 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5453 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z1114 82),(R Z7366 u108 108),(R u82 Z1114 82),(R u82 Z1114 82)⟩,(R (R u107 (R Z2240 u75 75) 107) u108 108),Z3708⟩,⟨⟨(R u71 Z324 71),(R (R Z5752 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1487,(R (R Z7750 u28 28) u108 108),Z1487,Z1487⟩,(R Z2503 u108 108),Z4211⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z6813,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,(R Z1791 u43 43),(R u121 (R u107 Z3060 107) 121),(R Z4938 u90 90)⟩,⟨⟨(R Z779 u12 12),(R Z6992 u28 28),(R Z779 u12 12),(R Z779 u12 12)⟩,(R u7 Z1990 7),Z3469,Z5266⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5520 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z1193 20),(R Z7475 u108 108),(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2332,Z3754⟩,⟨⟨(R u7 Z344 7),(R (R Z5852 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1564,(R Z7823 u108 108),Z1564,Z1564⟩,Z2659,(R (R Z4366 u63 63) u127 127)⟩,⟨⟨Z649,(R Z6856 u98 98),Z649,Z649⟩,Z1827,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z4971⟩,⟨⟨(R u76 Z803 76),Z7061,(R u76 Z803 76),(R u76 Z803 76)⟩,Z2030,Z3533,(R (R (R Z5326 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5570,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1276 121),(R Z7614 u108 108),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u126 Z2393 126),Z3858⟩,⟨⟨(R u65 Z418 65),(R Z6675 u108 108),(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u117 Z2863 117),Z4469⟩,⟨⟨Z689,Z6889,Z689,Z689⟩,(R u117 Z1900 117),Z3353,Z5016⟩,⟨⟨(R u20 Z926 20),(R Z7147 u98 98),(R u20 Z926 20),(R u20 Z926 20)⟩,(R Z2080 u120 120),Z3606,(R Z5355 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5421,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1070 u87 87),Z7296,(R Z1070 u87 87),(R Z1070 u87 87)⟩,(R Z2162 u46 46),Z3661⟩,⟨⟨Z297,(R (R Z5671 u63 63) u127 127),Z297,Z297⟩,⟨(R Z1393 u75 75),(R Z7719 u108 108),(R Z1393 u75 75),(R Z1393 u75 75)⟩,(R (R Z2475 u46 46) u64 64),Z4065⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R (R Z6760 u75 75) u108 108),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,(R u1 Z1672 1),(R u62 (R u57 Z2966 57) 62),Z4702⟩,⟨⟨(R u7 Z725 7),(R Z6938 u98 98),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1959,Z3427,Z5224⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5471,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1132 7),(R Z7392 u108 108),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2256,Z3725⟩,⟨⟨(R u71 Z331 71),Z5769,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1497 u125 125),(R (R Z7763 u28 28) u108 108),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u57 Z2521 57),(R Z4263 u90 90)⟩,⟨⟨Z621,(R Z6831 u98 98),Z621,Z621⟩,(R u107 Z1796 107),(R (R Z3094 u28 28) u64 64),(R Z4947 u90 90)⟩,⟨⟨Z787,(R (R Z6997 u28 28) u108 108),Z787,Z787⟩,(R u7 Z1996 7),Z3475,(R (R Z5276 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5532,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z7588 u28 28),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,(R Z2344 u125 125),Z3760⟩,⟨⟨(R u71 Z364 71),Z6083,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1580,(R u116 (R u114 Z2706 114) 116),Z4379⟩,⟨⟨Z654,Z6864,Z654,Z654⟩,Z1836,(R (R Z3315 u120 120) u127 127),Z4979⟩,⟨⟨(R u1 Z830 1),Z7071,(R u1 Z830 1),(R u1 Z830 1)⟩,(R u56 Z2047 56),Z3566,(R Z5332 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5591,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1282 u90 90),(R Z7627 u108 108),(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2405,Z3862⟩,⟨⟨(R u65 Z431 65),Z6716,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1640,(R (R u56 (R Z2899 u52 52) 56) u64 64),Z4523⟩,⟨⟨Z699,(R Z6893 u98 98),Z699,Z699⟩,(R u117 Z1909 117),Z3373,Z5031⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z7158,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,(R u57 Z2089 57),Z3614,(R Z5365 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5431,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1097 u18 18) u30 30),(R Z7303 u108 108),(R (R Z1097 u18 18) u30 30),(R (R Z1097 u18 18) u30 30)⟩,(R (R Z2187 u98 98) u122 122),Z3675⟩,⟨⟨(R u7 Z306 7),(R (R Z5701 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z7734 u28 28),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2482,Z4082⟩,⟨⟨(R u76 Z583 76),(R Z6775 u108 108),(R u76 Z583 76),(R u76 Z583 76)⟩,(R (R Z1706 u98 98) u113 113),(R u57 Z3020 57),(R (R Z4730 u63 63) u127 127)⟩,⟨⟨(R u71 Z745 71),(R Z6942 u108 108),(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1974 u118 118),Z3443,Z5240⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5492,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1141 7),(R Z7440 u108 108),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2295,Z3735⟩,⟨⟨(R u7 Z336 7),(R (R Z5788 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u126 Z1536 126),(R Z7787 u108 108),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R Z2635 u52 52),(R Z4283 u90 90)⟩,⟨⟨Z629,(R Z6839 u28 28),Z629,Z629⟩,(R u107 Z1808 107),(R (R Z3120 u108 108) u122 122),Z4953⟩,⟨⟨(R u76 Z795 76),(R Z7033 u108 108),(R u76 Z795 76),(R u76 Z795 76)⟩,(R u71 Z2012 71),Z3509,(R (R Z5306 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u20 Z157 20),Z5543,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z7592 u28 28),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,(R u126 Z2377 126),Z3789⟩,⟨⟨(R u71 Z368 71),(R Z6333 u108 108),(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1601 u87 87) u127 127),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z4391⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z6874 u108 108),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R u116 Z1854 116),Z3326,(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R u65 Z849 65),(R Z7078 u108 108),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2061,Z3572,(R Z5341 u90 90)⟩⟩,⟨⟨⟨Z269,Z5610,Z269,Z269⟩,⟨Z1341,(R Z7692 u28 28),Z1341,Z1341⟩,Z2429,Z3868⟩,⟨⟨Z457,(R Z6727 u108 108),Z457,Z457⟩,Z1649,(R u57 Z2938 57),Z4582⟩,⟨⟨Z703,(R Z6897 u108 108),Z703,Z703⟩,Z1924,Z3382,Z5040⟩,⟨⟨(R u20 Z976 20),(R Z7167 u108 108),(R u20 Z976 20),(R u20 Z976 20)⟩,(R u121 Z2119 121),Z3618,(R (R (R Z5372 u63 63) u90 90) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21658 ok21658)
