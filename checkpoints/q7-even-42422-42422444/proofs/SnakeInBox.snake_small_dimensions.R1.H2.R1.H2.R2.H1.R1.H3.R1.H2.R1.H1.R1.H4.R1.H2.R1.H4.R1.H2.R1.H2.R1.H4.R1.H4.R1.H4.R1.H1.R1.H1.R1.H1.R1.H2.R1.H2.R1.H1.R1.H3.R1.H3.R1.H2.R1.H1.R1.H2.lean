import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s19080 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123157516910646) (lf 90117) (lf 90117)) (lf 7449468971) (lf 14966939803) (lf 3391803)) (node (node (lf 1663115) (lf 9150639015030982262860) (lf 1663115) (lf 1663115)) (lf 12685107357) (lf 1892455) (lf 112159246352395)) (node (node (lf 14295408773) (lf 8781388844198808289288) (lf 14295408773) (lf 14295408773)) (lf 13893181639) (lf 131407344877774) (lf 8634103132980131954716)) (node (node (lf 1017911383462019235) (lf 7969903248337021779988) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 16040730831) (lf 3482023) (lf 864785690750517292))) (node (node (node (lf 1204359) (lf 116560715481146) (lf 1204359) (lf 1204359)) (lf 12886352044) (lf 192420978090062) (lf 3342663)) (node (node (lf 647185) (lf 9150639028225121796196) (lf 647185) (lf 647185)) (lf 35738356162593) (lf 1108016365720617126) (lf 136348770959412)) (node (node (lf 10404224881745549475850) (lf 7969885227341442498568) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 14564270279) (lf 2007267) (lf 125351036878888)) (node (node (lf 56628540203047) (lf 891802890870751264) (lf 56628540203047) (lf 56628540203047)) (lf 123709085524113) (lf 3244303) (lf 9150611975841031946284))) (node (node (node (lf 10000343173) (lf 9150539929242110165056) (lf 10000343173) (lf 10000343173)) (lf 11363716796102272647188) (lf 1585320401457250336) (lf 3342687)) (node (node (lf 3288473613) (lf 134703462531104) (lf 3288473613) (lf 3288473613)) (lf 5033746499) (lf 13282196221107966115880) (lf 16644104312)) (node (node (lf 18143888187405) (lf 7674512144379207122956) (lf 18143888187405) (lf 18143888187405)) (lf 15772246211) (lf 16712130791) (lf 1116998268757737512)) (node (node (lf 26940786647049) (lf 7674737337554715590692) (lf 26940786647049) (lf 26940786647049)) (lf 14967054535) (lf 3440925) (lf 1026932871938015284))) (node (node (node (lf 1630343) (lf 9150593976835685220424) (lf 1630343) (lf 1630343)) (lf 16711688377) (lf 7181475939) (lf 3252619)) (node (node (lf 1812111379) (lf 7010429355525432049672) (lf 1812111379) (lf 1812111379)) (lf 15369674957) (lf 892973) (lf 7379517370382741323804)) (node (node (lf 14966841503) (lf 936849886958714892) (lf 14966841503) (lf 14966841503)) (lf 14832738445) (lf 2105581) (lf 14227767336)) (node (node (lf 97318390243469) (lf 936853188446388286) (lf 97318390243469) (lf 97318390243469)) (lf 16711885013) (lf 3244331) (lf 9150422830154240180278)))) (node (node (node (node (lf 155659) (lf 136351656640566) (lf 155659) (lf 155659)) (lf 1450033) (lf 14899822746) (lf 3350935)) (node (node (lf 81000833945388945089052676) (lf 8634103163766457532500) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 864795044787617948) (lf 61029808136231) (lf 9328558120)) (node (node (lf 152835740327942) (lf 7674593206973476683784) (lf 152835740327942) (lf 152835740327942)) (lf 8486430125394151096454) (lf 663601) (lf 128653330300956)) (node (node (lf 55528357437477) (lf 108863999754262) (lf 55528357437477) (lf 55528357437477)) (lf 14966972615) (lf 3211529) (lf 9150422824656682041388))) (node (node (node (lf 1335435) (lf 126456320278586) (lf 1335435) (lf 1335435)) (lf 3691421747) (lf 15101321423) (lf 3244369)) (node (node (lf 1187975) (lf 136354877866086) (lf 1187975) (lf 1187975)) (lf 175926222913568) (lf 843849) (lf 13422878792)) (node (node (lf 10671595675) (lf 8781587002582412951560) (lf 10671595675) (lf 10671595675)) (lf 14564335817) (lf 1859763) (lf 837769590141796392)) (node (node (lf 88859811120685952352403462) (lf 891809487940616224) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1008921229322190992) (lf 3178773) (lf 136350985551916))) (node (node (node (lf 11074117765) (lf 9150611986836148224064) (lf 11074117765) (lf 11074117765)) (lf 11437512784544503578662) (lf 123710025179345) (lf 3514795)) (node (node (lf 5435957257) (lf 101166210834470) (lf 5435957257) (lf 5435957257)) (lf 13624729795) (lf 131407546245347) (lf 819740897712603164)) (node (node (lf 1279039888305586188) (lf 693631310174011404) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 59928551710733) (lf 16577781943) (lf 1026930672914726952)) (node (node (lf 25841543503907) (lf 909828290939273254) (lf 25841543503907) (lf 25841543503907)) (lf 16510599384) (lf 3178785) (lf 14227767348))) (node (node (node (lf 79791760605864921497911300) (lf 126457259802696) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11585104751532957909034) (lf 15369789603) (lf 3506553)) (node (node (lf 12013756563) (lf 101164196741128) (lf 12013756563) (lf 12013756563)) (lf 1026937276964864194) (lf 15906726117) (lf 7527136358968959959068)) (node (node (lf 1297071879269613584) (lf 693635708220522516) (lf 1297071879269613584) (lf 1297071879269613584)) (lf 5436465223) (lf 1941725) (lf 15033172008)) (node (node (lf 130303739076749) (lf 999907981276201030) (lf 130303739076749) (lf 130303739076749)) (lf 1843417) (lf 3244337) (lf 7822320307239519846454)))) (node (node (node (node (lf 548883) (lf 7822320309438543102010) (lf 548883) (lf 548883)) (lf 4362477615) (lf 1810589) (lf 3506497)) (node (node (lf 112710479093893) (lf 136353669906516) (lf 112710479093893) (lf 112710479093893)) (lf 1432179870104207406) (lf 135805726941383) (lf 125353654517800)) (node (node (lf 14564139157) (lf 828759097586614280) (lf 14564139157) (lf 14564139157)) (lf 44535120453641) (lf 974899) (lf 864785690750451752)) (node (node (lf 125905692565667) (lf 747682203089240090) (lf 125905692565667) (lf 125905692565667)) (lf 53331750412361) (lf 3326217) (lf 7822320301741961707564))) (node (node (node (lf 1597603) (lf 7822320312737077985344) (lf 1597603) (lf 1597603)) (lf 12282388643) (lf 1826975) (lf 3473749)) (node (node (lf 1695883) (lf 1103463281961631756) (lf 1695883) (lf 1695883)) (lf 141300197744825) (lf 827465) (lf 14228185172)) (node (node (lf 10671579283) (lf 6051198665889813790732) (lf 10671579283) (lf 10671579283)) (lf 972891882211819656) (lf 958549) (lf 1035927976698888232)) (node (node (lf 1035927981061849222) (lf 122058139484192) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 48933972369429) (lf 3211543) (lf 12482723892))) (node (node (node (lf 1351813) (lf 136352327729216) (lf 1351813) (lf 1351813)) (lf 135802102669479) (lf 141302345441489) (lf 3539301)) (node (node (lf 11879456909) (lf 6124949611188743929864) (lf 11879456909) (lf 11879456909)) (lf 14295867587) (lf 129758144512202) (lf 10469310492)) (node (node (lf 846763051944411276) (lf 7305604284502109274124) (lf 846763051944411276) (lf 846763051944411276)) (lf 14027432139) (lf 1153058410315284696) (lf 13422362664)) (node (node (lf 1417261) (lf 1071957877524906022) (lf 1417261) (lf 1417261)) (lf 53332287332425) (lf 3326241) (lf 15704342580))) (node (node (node (lf 13490069641) (lf 9150539935839179931724) (lf 13490069641) (lf 13490069641)) (lf 105015911276699) (lf 15772442819) (lf 3375485)) (node (node (lf 46732801122309) (lf 7305604282303086018568) (lf 46732801122309) (lf 46732801122309)) (lf 1026937276964814980) (lf 15906676909) (lf 109961632350236)) (node (node (lf 2617548835) (lf 7010456383720266088468) (lf 2617548835) (lf 2617548835)) (lf 6375989323) (lf 17249018081) (lf 15301640232)) (node (node (lf 1062952877965025420) (lf 999913478834339920) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 136904298930389) (lf 3424565) (lf 9150485880549023481910)))) (node (node (node (node (lf 1138821) (lf 109963645616186) (lf 1138821) (lf 1138821)) (lf 4362477609) (lf 14832804045) (lf 3211591)) (node (node (lf 7526974222789667537028) (lf 128657893703776) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 105565935583390) (lf 1108016365720846534) (lf 918828891312324652)) (node (node (lf 14497022100) (lf 936849886690279432) (lf 14497022100) (lf 14497022100)) (lf 48933703852041) (lf 811059) (lf 11543085096)) (node (node (lf 125355399856260) (lf 828753601236353050) (lf 125355399856260) (lf 125355399856260)) (lf 6510223433) (lf 3260685) (lf 109962706092076))) (node (node (node (lf 2483101701) (lf 7822338327135587500096) (lf 2483101701) (lf 2483101701)) (lf 837769598262853778) (lf 53332689952801) (lf 3162463)) (node (node (lf 927828394321723526) (lf 936825696562053132) (lf 927828394321723526) (lf 927828394321723526)) (lf 1153027620231151800) (lf 991305) (lf 1117019160485757030)) (node (node (lf 1286173) (lf 828743704692031500) (lf 1286173) (lf 1286173)) (lf 13758980291) (lf 2007253) (lf 1116994970222805032)) (node (node (lf 2751782949) (lf 828753601907441700) (lf 2751782949) (lf 2751782949)) (lf 1531287650886656020) (lf 3326231) (lf 1035937872303685684))) (node (node (node (lf 319495) (lf 8634031099575349706824) (lf 319495) (lf 319495)) (lf 1107989974220161190) (lf 1153045214564909264) (lf 3408241)) (node (node (lf 14027202705) (lf 7674476113383164837896) (lf 14027202705) (lf 14027202705)) (lf 15369609417) (lf 7315742797) (lf 1116978477548339228)) (node (node (lf 8117414155484147122316) (lf 828753600296828940) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 13758980237) (lf 1007723) (lf 13690830888)) (node (node (lf 26941055082509) (lf 8781587019075087368230) (lf 26941055082509) (lf 26941055082509)) (lf 1549291054346960968) (lf 3260711) (lf 7822257256844736544822))) (node (node (node (lf 352267) (lf 9150611993433217990732) (lf 352267) (lf 352267)) (lf 103366643826842) (lf 13134604257418382426148) (lf 3473789)) (node (node (lf 14295408787) (lf 6125057697579801018376) (lf 14295408787) (lf 14295408787)) (lf 12027736542807803314182) (lf 7449960551) (lf 116558702215196)) (node (node (lf 12013838499) (lf 891813891221798932) (lf 12013838499) (lf 12013838499)) (lf 7449862223) (lf 3187075) (lf 1117021358502264872)) (node (node (lf 4228259887) (lf 8781587036667273412678) (lf 4228259887) (lf 4228259887)) (lf 15101272265) (lf 3359031) (lf 8265096208204882935862))))) (node (node (node (node (node (lf 155653) (lf 125356540198966) (lf 155653) (lf 155653)) (lf 4228243495) (lf 14899970250) (lf 3506491)) (node (node (lf 1155085) (lf 136353133035596) (lf 1155085) (lf 1155085)) (lf 12953559213) (lf 7449927751) (lf 85771235426332)) (node (node (lf 954848892909928580) (lf 6494001586253917896712) (lf 954848892909928580) (lf 954848892909928580)) (lf 15503794375) (lf 909393) (lf 9150611967044938924060)) (node (node (lf 1351717) (lf 84664543035414) (lf 1351717) (lf 1351717)) (lf 13893198023) (lf 3547567) (lf 1116987273641361452))) (node (node (node (lf 1335431) (lf 123157785346106) (lf 1335431) (lf 1335431)) (lf 11879678096) (lf 192420978090062) (lf 3195211)) (node (node (lf 647215) (lf 128658162139236) (lf 647215) (lf 647215)) (lf 175926223028272) (lf 843877) (lf 12214951990)) (node (node (lf 1270030489893355530) (lf 8191246156226359771144) (lf 1270030489893355530) (lf 1270030489893355530)) (lf 13490512009) (lf 2007219) (lf 126450682724392)) (node (node (lf 88858040197222780681601030) (lf 101166210138144) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1008921229322191048) (lf 3260687) (lf 125355869110316))) (node (node (node (lf 11074084997) (lf 116561118134336) (lf 11074084997) (lf 11074084997)) (lf 1387172460461588500) (lf 1585320401054597152) (lf 3408225)) (node (node (lf 5435957261) (lf 792723702625468452) (lf 5435957261) (lf 5435957261)) (lf 1630403) (lf 1925227) (lf 16644137080)) (node (node (lf 1279039888305635348) (lf 7969660049559096819724) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 8634004080183119200394) (lf 2040055) (lf 12885426216)) (node (node (lf 3288670245) (lf 101166210170918) (lf 3288670245) (lf 3288670245)) (lf 16577667271) (lf 3473693) (lf 1117004865827602484))) (node (node (node (lf 1122313) (lf 123158724870216) (lf 1122313) (lf 1122313)) (lf 136352328261814) (lf 15504023779) (lf 3408249)) (node (node (lf 1812127763) (lf 7305577260705321746440) (lf 1812127763) (lf 1812127763)) (lf 14295867525) (lf 7315693645) (lf 100066027552796)) (node (node (lf 122058542669978) (lf 999900281742016524) (lf 122058542669978) (lf 122058542669978)) (lf 8707854109071898132620) (lf 2105565) (lf 1026943867054456872)) (node (node (lf 130304007577765) (lf 972881985465417790) (lf 130304007577765) (lf 130304007577765)) (lf 1777877) (lf 3440941) (lf 7822284278442500816950)))) (node (node (node (node (lf 286731) (lf 7527136375461634375738) (lf 286731) (lf 286731)) (lf 35737416622125) (lf 1843421) (lf 3375425)) (node (node (lf 95118293082253) (lf 9150611997831264501844) (lf 95118293082253) (lf 95118293082253)) (lf 1564735) (lf 131407143526599) (lf 102263909990440)) (node (node (lf 1252030384766599174) (lf 8781397851398063046664) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 1646665) (lf 1657385143260282928) (lf 136349911810076)) (node (node (lf 55528894308389) (lf 114361557975062) (lf 55528894308389) (lf 55528894308389)) (lf 16040714439) (lf 3227913) (lf 8412580083304722071596))) (node (node (node (lf 1597579) (lf 9150639005135377612858) (lf 1597579) (lf 1597579)) (lf 3959857203) (lf 15101321375) (lf 3342673)) (node (node (lf 1302673) (lf 136355146301546) (lf 1302673) (lf 1302673)) (lf 106115691421881) (lf 843817) (lf 13422911560)) (node (node (lf 102814874558611) (lf 666609712141336588) (lf 102814874558611) (lf 102814874558611)) (lf 14027399305) (lf 135256306630834) (lf 900819985864507432)) (node (node (lf 127005875298467) (lf 104465953177632) (lf 127005875298467) (lf 127005875298467)) (lf 1008921229322158224) (lf 3195157) (lf 900819985864507444))) (node (node (node (lf 1155205) (lf 125357211287616) (lf 1155205) (lf 1155205)) (lf 11437512784544503578646) (lf 141302345490649) (lf 3424613)) (node (node (lf 3288604689) (lf 101166881923120) (lf 3288604689) (lf 3288604689)) (lf 15235342531) (lf 1071986469458690250) (lf 1026906483658653724)) (node (node (lf 86322065875085) (lf 6125012663782550487052) (lf 86322065875085) (lf 86322065875085)) (lf 1495254455284244554) (lf 2023607) (lf 1035937872303685672)) (node (node (lf 58827831877675) (lf 936849888703545382) (lf 58827831877675) (lf 58827831877675)) (lf 16510550214) (lf 3211553) (lf 15033172020))) (node (node (node (lf 9740205152082650513412) (lf 128656283091016) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 11585104751532957909018) (lf 15772475619) (lf 3539321)) (node (node (lf 97866870849683) (lf 891787497707847688) (lf 97866870849683) (lf 97866870849683)) (lf 954875284611940484) (lf 15906726093) (lf 9150449837458353291292)) (node (node (lf 1297089471455658000) (lf 972858889278242836) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 6376005711) (lf 1941693) (lf 1035953265466703912)) (node (node (lf 846773498580074636) (lf 1071965575314260038) (lf 846773498580074636) (lf 846773498580074636)) (lf 16711885001) (lf 3309873) (lf 8265042165009354391606)))) (node (node (node (node (lf 548899) (lf 8265042167208377647162) (lf 548899) (lf 548899)) (lf 3288703017) (lf 15101305045) (lf 3522881)) (node (node (lf 112711552835717) (lf 8634103170363527299168) (lf 112711552835717) (lf 112711552835717)) (lf 106115691405495) (lf 135805726941351) (lf 136348770959400)) (node (node (lf 14564139145) (lf 7305703361494888349704) (lf 14564139145) (lf 14564139145)) (lf 5973286983) (lf 1007699) (lf 1008900880973791272)) (node (node (lf 125905692565637) (lf 84665214173210) (lf 125905692565637) (lf 125905692565637)) (lf 53331750395977) (lf 3178765) (lf 8265042159511796252716))) (node (node (node (lf 7158066364012550996100) (lf 8265042170506912530496) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12282388627) (lf 1843297) (lf 3490133)) (node (node (lf 1302663) (lf 792710508485935116) (lf 1302663) (lf 1302663)) (lf 141300197744817) (lf 827433) (lf 15033491552)) (node (node (lf 12550660251) (lf 6124985642184786214924) (lf 12550660251) (lf 12550660251)) (lf 1663051) (lf 958517) (lf 1053942375476805672)) (node (node (lf 126456052375686) (lf 891817184522125344) (lf 126456052375686) (lf 126456052375686)) (lf 1531287650886656082) (lf 3227927) (lf 918839882200645684))) (node (node (node (lf 1105927) (lf 8486421118188385828936) (lf 1105927) (lf 1105927)) (lf 855785096552530086) (lf 9445746397716005191888) (lf 3228009)) (node (node (lf 14026940557) (lf 6493884492663606050824) (lf 14026940557) (lf 14026940557)) (lf 15369609411) (lf 1941613) (lf 774704901304713244)) (node (node (lf 990878240020267148) (lf 76968632778764) (lf 990878240020267148) (lf 990878240020267148)) (lf 121510062301387) (lf 1153058410315284664) (lf 1026932871938015272)) (node (node (lf 26941055131685) (lf 7453376409769309945894) (lf 26941055131685) (lf 26941055131685)) (lf 66526963769429) (lf 3195173) (lf 16643981364))) (node (node (node (lf 900799099506311300) (lf 116561923440716) (lf 900799099506311300) (lf 900799099506311300)) (lf 104466222637234) (lf 15772442787) (lf 3391869)) (node (node (lf 10182836931262867980292) (lf 101164196823048) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1026937276964864132) (lf 15906480301) (lf 8412634117704157593628)) (node (node (lf 2885984291) (lf 81366679289876) (lf 2885984291) (lf 2885984291)) (lf 7449731147) (lf 17249018049) (lf 1053968763756265512)) (node (node (lf 1062952877763625100) (lf 7674737351848366751806) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 15101272277) (lf 3473717) (lf 109963377180726)))) (node (node (node (node (lf 1204357) (lf 112162668904506) (lf 1204357) (lf 1204357)) (lf 91880723694654925561987088) (lf 14832803997) (lf 3227975)) (node (node (lf 7527046280383705464964) (lf 136354475212896) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 105565935550622) (lf 1108016365720846502) (lf 1026915282369413164)) (node (node (lf 118759605043336) (lf 999900281473581064) (lf 118759605043336) (lf 118759605043336)) (lf 5436416009) (lf 679987) (lf 100059182432296)) (node (node (lf 125355869642884) (lf 855785094605422618) (lf 125355869642884) (lf 125355869642884)) (lf 5436416017) (lf 3326221) (lf 8412634126500250615852))) (node (node (node (lf 1409392645) (lf 9150503900445091135552) (lf 1409392645) (lf 1409392645)) (lf 29140480991253) (lf 53332287299617) (lf 3211615)) (node (node (lf 1187857) (lf 792714906532446228) (lf 1187857) (lf 1187857)) (lf 1153027620231151792) (lf 991273) (lf 15436144742)) (node (node (lf 18143888236565) (lf 7010429357724455305228) (lf 18143888236565) (lf 18143888236565)) (lf 129206375243971) (lf 2023543) (lf 12482723880)) (node (node (lf 26940786663433) (lf 8781397866791225835556) (lf 26940786663433) (lf 26940786663433)) (lf 14564368533) (lf 3162395) (lf 1117002666804314164))) (node (node (node (lf 581639) (lf 9150539933640156676168) (lf 581639) (lf 581639)) (lf 12953526455) (lf 1153045214430691536) (lf 3457393)) (node (node (lf 936845489248239752) (lf 666607513789169672) (lf 936845489248239752) (lf 936845489248239752)) (lf 15369674953) (lf 7315742765) (lf 10469408796)) (node (node (lf 990895282651824268) (lf 8781397853597086302220) (lf 990895282651824268) (lf 990895282651824268)) (lf 15906513101) (lf 1007675) (lf 1026937269984591912)) (node (node (lf 11068532859376786292772) (lf 891809487940616234) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 1549304248956297288) (lf 3309863) (lf 8264979114614571089974))) (node (node (node (lf 614411) (lf 125358016593996) (lf 614411) (lf 614411)) (lf 104466155454618) (lf 15369789605) (lf 3506557)) (node (node (lf 117108525670547) (lf 6493992579054663139336) (lf 117108525670547) (lf 117108525670547)) (lf 12027736546106405347334) (lf 16040935654) (lf 8412724189696705167388)) (node (node (lf 15235063971) (lf 936849887495585812) (lf 15235063971) (lf 15235063971)) (lf 14027448523) (lf 3252619) (lf 15704342568)) (node (lf 7449485359) (lf 16711950553) (lf 3408183) (lf 9150539923744552026166))))) (node (node (node (node (node (lf 286725) (lf 126456051843126) (lf 286725) (lf 286725)) (lf 7449468967) (lf 14899970202) (lf 3522875)) (node (node (lf 42334217805837) (lf 8634085149367948017748) (lf 42334217805837) (lf 42334217805837)) (lf 12953559197) (lf 7449927719) (lf 1116978478823964700)) (node (node (lf 1252030384766599174) (lf 828753600028393480) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 15503777987) (lf 909361) (lf 125354795368476)) (node (node (lf 29140078338083) (lf 108856349032470) (lf 29140078338083) (lf 29140078338083)) (lf 14966972619) (lf 3383707) (lf 11543150636))) (node (node (node (lf 1597575) (lf 9150611983537613340730) (lf 1597575) (lf 1597575)) (lf 12886352016) (lf 23488880718) (lf 3457357)) (node (node (lf 9961593105863934033926) (lf 136354743648356) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 175926223028256) (lf 8121016421) (lf 1116994971498381370)) (node (node (lf 1270046982567772170) (lf 7674755336560062316552) (lf 1270046982567772170) (lf 1270046982567772170)) (lf 119311039013063) (lf 2023651) (lf 136347495333928)) (node (node (lf 88859811084653856798556166) (lf 891803990382395424) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8265082710607389065360) (lf 3293455) (lf 9150638997438796218412))) (node (node (node (lf 1122437) (lf 9150593972437638709312) (lf 1122437) (lf 1122437)) (lf 1499191) (lf 123710025212121) (lf 3440993)) (node (node (lf 2214731785) (lf 101166210785318) (lf 2214731785) (lf 2214731785)) (lf 1663171) (lf 61030076604459) (lf 774704900767809564)) (node (node (lf 1279039888305635340) (lf 8191020978444014092300) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 1679437) (lf 16712130743) (lf 954873077803057192)) (node (node (lf 2751766537) (lf 828759099599880230) (lf 2751766537) (lf 2751766537)) (lf 16577716423) (lf 3490077) (lf 13690830900))) (node (node (node (lf 9740061023700435124228) (lf 9150611991234194735176) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1531963) (lf 15772459235) (lf 3424633)) (node (node (lf 10403094675) (lf 7453151213295266594824) (lf 10403094675) (lf 10403094675)) (lf 15369609349) (lf 7315693613) (lf 9150422815860589019164)) (node (node (lf 53328528777233) (lf 7674737324360576057356) (lf 53328528777233) (lf 53328528777233)) (lf 1695823) (lf 2105533) (lf 1035951066443415592)) (node (node (lf 103915728511117) (lf 936857586492899398) (lf 103915728511117) (lf 103915728511117)) (lf 15101272265) (lf 3457325) (lf 105565330604086)))) (node (node (node (node (lf 548875) (lf 8633941019886220738618) (lf 548875) (lf 548875)) (lf 35737416622121) (lf 1810645) (lf 3408193)) (node (node (lf 112711552868493) (lf 125358553464916) (lf 112711552868493) (lf 112711552868493)) (lf 35738356244535) (lf 131407143526567) (lf 112159246352424)) (node (node (lf 12416360585) (lf 101164196904968) (lf 12416360585) (lf 12416360585)) (lf 48933703852103) (lf 1007735) (lf 94561490010152)) (node (node (lf 55528894341157) (lf 122058139484182) (lf 55528894341157) (lf 55528894341157)) (lf 16040845519) (lf 3260681) (lf 9150449846254446313516))) (node (node (node (lf 1335443) (lf 128655343566906) (lf 1335443) (lf 1335443)) (lf 3959873587) (lf 15101321375) (lf 3391829)) (node (node (lf 1695889) (lf 134702523547656) (lf 1695889) (lf 1695889)) (lf 106115691421873) (lf 8121016361) (lf 1026932874555457612)) (node (node (lf 10537361555) (lf 5682263784414951669772) (lf 10537361555) (lf 10537361555)) (lf 14564270217) (lf 991349) (lf 954863182198259752)) (node (node (lf 100066766635142) (lf 108863999754272) (lf 100066766635142) (lf 100066766635142)) (lf 1008921229187940496) (lf 3326229) (lf 1026920777309929524))) (node (node (node (lf 11074183301) (lf 126456722931776) (lf 11074183301) (lf 11074183301)) (lf 101717107957927) (lf 141302345490641) (lf 3457381)) (node (node (lf 5436088337) (lf 972891876976427088) (lf 5436088337) (lf 5436088337)) (lf 14295834819) (lf 130857723322594) (lf 1035913683047612444)) (node (node (lf 103914386186389) (lf 693631311247785996) (lf 103914386186389) (lf 103914386186389)) (lf 12249124497688531386380) (lf 2039929) (lf 1053952271081603112)) (node (node (lf 90067113590792198824411146) (lf 972878685722574886) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 16510599366) (lf 3244321) (lf 1117018059967332404))) (node (node (node (lf 9740205152083120300038) (lf 136352864600136) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 11585104749883086422042) (lf 15504007363) (lf 3187075)) (node (node (lf 1220629) (lf 936823494652641288) (lf 1220629) (lf 1220629)) (lf 1026932878649868420) (lf 15906726061) (lf 105563585773596)) (node (node (lf 1297089473536073744) (lf 6125012668180596998164) (lf 1297089473536073744) (lf 1297089473536073744)) (lf 7449747535) (lf 1810621) (lf 1053967664244621352)) (node (node (lf 1062952877965025444) (lf 999910180299456586) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 1777865) (lf 3375413) (lf 8486403093894271664182)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486403096093294919738) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 35737416605713) (lf 15101305037) (lf 3547567)) (node (node (lf 112711552966797) (lf 125359358771296) (lf 112711552966797) (lf 112711552966797)) (lf 864796144299327646) (lf 131407143297191) (lf 1105960)) (node (node (lf 12349243528) (lf 891813890416492552) (lf 12349243528) (lf 12349243528)) (lf 48933166964745) (lf 1007667) (lf 1026915279751708712)) (node (node (lf 94569074278532) (lf 855768595756744730) (lf 94569074278532) (lf 94569074278532)) (lf 5436448841) (lf 3195149) (lf 8486403088396713525292))) (node (node (node (lf 872488965) (lf 9150485886046581620800) (lf 872488965) (lf 872488965)) (lf 12550824099) (lf 53332690018385) (lf 3539285)) (node (node (lf 1695879) (lf 101164466003980) (lf 1695879) (lf 1695879)) (lf 106115557171377) (lf 8121000009) (lf 15033524320)) (node (node (lf 12550627475) (lf 666609713483513868) (lf 12550627475) (lf 12550627475)) (lf 58829174317131) (lf 2040053) (lf 12214255656)) (node (node (lf 26940786663461) (lf 936857579513495584) (lf 26940786663461) (lf 26940786663461)) (lf 12544308436063486623764) (lf 3277079) (lf 1026926274868150324))) (node (node (node (lf 73735) (lf 9150503904843137646664) (lf 73735) (lf 73735)) (lf 1107986675685277862) (lf 1013431976714764496) (lf 3441003)) (node (node (lf 11879456905) (lf 828739306377019400) (lf 11879456905) (lf 11879456905)) (lf 15369674947) (lf 893035) (lf 8412490002516081475612)) (node (node (lf 990895282651873428) (lf 855760899175350284) (lf 990895282651873428) (lf 990895282651873428)) (lf 14832738507) (lf 9445854497302812229816) (lf 1053954470104891432)) (node (node (lf 26941055131661) (lf 7674737338654227218470) (lf 26941055131661) (lf 26941055131661)) (lf 66526426865737) (lf 3162407) (lf 7084387493895012302902))) (node (node (node (lf 106507) (lf 9150593979034708475980) (lf 106507) (lf 106507)) (lf 855787295844221082) (lf 8634112179769926238370) (lf 3416479)) (node (node (lf 10182981046450943836164) (lf 891787497707929608) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12027628456416746422278) (lf 1067481769849749676) (lf 9150503880653881835548)) (node (node (lf 2886000675) (lf 855765297221861396) (lf 2886000675) (lf 2886000675)) (lf 6375989319) (lf 17248821441) (lf 1117019159478976552)) (node (node (lf 3288719403) (lf 8781560015069509140550) (lf 3288719403) (lf 3288719403)) (lf 14564368585) (lf 3506485) (lf 9150503894947532996662)))) (node (node (node (node (lf 1335429) (lf 8265096210403906191418) (lf 1335429) (lf 1335429)) (lf 106114751766673) (lf 14832738461) (lf 3260743)) (node (node (lf 7527046286980775231620) (lf 9150621013826612281444) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 105015844192414) (lf 1071983720075411622) (lf 1053936880133685292)) (node (node (lf 14497022088) (lf 7305766411889671651336) (lf 14497022088) (lf 14497022088)) (lf 5973286921) (lf 111830139851395718072385586) (lf 105557411659816)) (node (node (lf 30239724216359) (lf 999900282681540634) (lf 30239724216359) (lf 30239724216359)) (lf 101553310987325458780586000) (lf 3162383) (lf 8633995055385167888428))) (node (node (node (lf 2483134469) (lf 112163071557696) (lf 2483134469) (lf 2483134469)) (lf 1387172460461703204) (lf 1585320401457315920) (lf 3277151)) (node (node (lf 1140957193) (lf 12349038624) (lf 1140957193) (lf 1140957193)) (lf 1153027620096901296) (lf 598057) (lf 15436177510)) (node (node (lf 18143888236557) (lf 7305577262904345001996) (lf 18143888236557) (lf 18143888236557)) (lf 15772262603) (lf 8121147495) (lf 1026926274868150312)) (node (node (lf 3288670247) (lf 828759099465662500) (lf 3288670247) (lf 3288670247)) (lf 14832803989) (lf 3195163) (lf 13422362676))) (node (node (node (lf 1122439) (lf 116561655005256) (lf 1122439) (lf 1122439)) (lf 136902151184567) (lf 1859683) (lf 3482023)) (node (node (lf 1204243) (lf 6124985639985762959368) (lf 1204243) (lf 1204243)) (lf 14295834757) (lf 893029) (lf 6863008536317934354460)) (node (node (lf 12819095707) (lf 855785093665898508) (lf 12819095707) (lf 12819095707)) (lf 14027432077) (lf 1007725) (lf 1035944469373550632)) (node (node (lf 11068532859376786243596) (lf 936857579513495594) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 15101272277) (lf 3162411) (lf 8412553067204515938358))) (node (node (node (lf 1155211) (lf 8634112166567665778764) (lf 1155211) (lf 1155211)) (lf 12953559227) (lf 15906676901) (lf 3539325)) (node (node (lf 10537312389) (lf 828752500516749320) (lf 10537312389) (lf 10537312389)) (lf 12027736546106338197510) (lf 16040935630) (lf 8634085118581622439964)) (node (node (lf 12013854883) (lf 7674737328758622568468) (lf 12013854883) (lf 12013854883)) (lf 14027448519) (lf 3260675) (lf 16643981352)) (node (lf 3154468903) (lf 14967087307) (lf 3522871) (lf 116560447045686))))) (node (node (node (node (node (lf 548869) (lf 128655075131446) (lf 548869) (lf 548869)) (lf 7449600047) (lf 14765605018) (lf 3309887)) (node (node (lf 80999653353768227677749252) (lf 123159530176596) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 12684992669) (lf 6912794663) (lf 94567328481320)) (node (node (lf 152833659912198) (lf 7305658325498614562824) (lf 152833659912198) (lf 152833659912198)) (lf 15503843527) (lf 7315529777) (lf 126454307012636)) (node (node (lf 29140078370853) (lf 101166210138134) (lf 29140078370853) (lf 29140078370853)) (lf 16040714443) (lf 3178761) (lf 8412535047308448284716))) (node (node (node (lf 1204363) (lf 125356808634426) (lf 1204363) (lf 1204363)) (lf 1466419) (lf 1843423) (lf 3490125)) (node (node (lf 1187979) (lf 128658296356966) (lf 1187979) (lf 1187979)) (lf 1441187619047604256) (lf 991335) (lf 12885426187)) (node (node (lf 102815008792731) (lf 7969930263337716285448) (lf 102815008792731) (lf 102815008792731)) (lf 114912455614601) (lf 2023603) (lf 426024)) (node (node (lf 88859811120685952419553286) (lf 108856349114400) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 941365585509941392) (lf 3326223) (lf 128654404042796))) (node (node (node (lf 10000375941) (lf 123158187999296) (lf 10000375941) (lf 10000375941)) (lf 34638307581975) (lf 123710025212113) (lf 3490145)) (node (node (lf 3288473609) (lf 134702523793446) (lf 3288473609) (lf 3288473609)) (lf 1859779) (lf 109412288176133265261609034) (lf 85765396955164)) (node (node (lf 1279038238836817932) (lf 8781316788803793485836) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 44535388921869) (lf 2023655) (lf 1008916274136809512)) (node (node (lf 3288670217) (lf 891813892429758502) (lf 3288670217) (lf 3288670217)) (lf 14899937478) (lf 3522845) (lf 1117009263874179124))) (node (node (node (lf 9740205138888510980100) (lf 125357748158536) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 34638576050203) (lf 15369789635) (lf 3449251)) (node (node (lf 12013707411) (lf 7674512142180183867400) (lf 12013707411) (lf 12013707411)) (lf 15369674885) (lf 7315497005) (lf 102265050841116)) (node (node (lf 53330676293661) (lf 8781541968785162420236) (lf 53330676293661) (lf 53330676293661)) (lf 5436465227) (lf 2007229) (lf 1117015860944044072)) (node (node (lf 130304007577741) (lf 972886383511928902) (lf 130304007577741) (lf 130304007577741)) (lf 16711950553) (lf 3522861) (lf 7527172402059630149686)))) (node (node (node (node (lf 286739) (lf 105565599039546) (lf 286739) (lf 286739)) (lf 3288719401) (lf 1810637) (lf 3440961)) (node (node (lf 95118293049477) (lf 128657088397396) (lf 95118293049477) (lf 95118293049477)) (lf 11732417495893935570990) (lf 127008828350631) (lf 123154362794024)) (node (node (lf 14563844233) (lf 891787497708011528) (lf 14563844233) (lf 14563844233)) (lf 5436416071) (lf 974931) (lf 819749693805658152)) (node (node (lf 88253503491431971867082756) (lf 936857579513495574) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1712209) (lf 3293449) (lf 105564659515436))) (node (node (node (lf 1597587) (lf 136351925076026) (lf 1597587) (lf 1597587)) (lf 12550856883) (lf 1827023) (lf 3424597)) (node (node (lf 1302667) (lf 1103490769484300296) (lf 1302667) (lf 1302667)) (lf 106115691389105) (lf 991333) (lf 1053954472319729740)) (node (node (lf 12550643867) (lf 666609712812425228) (lf 12550643867) (lf 12550643867)) (lf 119311039013001) (lf 958565) (lf 1026920777309929512)) (node (node (lf 126455045701766) (lf 114361557975072) (lf 126455045701766) (lf 126455045701766)) (lf 1744981) (lf 3162391) (lf 12214255668))) (node (node (node (lf 1220741) (lf 128655746220096) (lf 1220741) (lf 1220741)) (lf 105015777091751) (lf 123709890961617) (lf 3506533)) (node (node (lf 9731940489) (lf 5460866824533992112136) (lf 9731940489) (lf 9731940489)) (lf 15369576643) (lf 130857723322570) (lf 1116978477548240924)) (node (node (lf 103914386137229) (lf 7010456379322219577356) (lf 103914386137229) (lf 103914386137229)) (lf 1495254455284244492) (lf 1693419988264583256) (lf 1117002666804314152)) (node (node (lf 90068884478223274941366282) (lf 999900283486847014) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1777753) (lf 3277089) (lf 15301640244))) (node (node (node (lf 9731907717) (lf 8412670172889455689804) (lf 9731907717) (lf 9731907717)) (lf 105016045559963) (lf 15504007331) (lf 3219847)) (node (node (lf 46732801187861) (lf 828747002958528520) (lf 46732801187861) (lf 46732801187861)) (lf 1026937276696379524) (lf 15906676941) (lf 8486403079600620503068)) (node (node (lf 1335331) (lf 693635709294297108) (lf 1335331) (lf 1335331)) (lf 5302214727) (lf 1153055660864929980) (lf 1117018059967332392)) (node (node (lf 1062946280693858444) (lf 972891881070067792) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 2040025) (lf 3391797) (lf 8633977046484216512566)))) (node (node (node (node (lf 1106053) (lf 9150485882748046737466) (lf 1106053) (lf 1106053)) (lf 4362477613) (lf 15101304989) (lf 3162439)) (node (node (lf 6346382602072256233604) (lf 9150621011627589025888) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 105565935583414) (lf 135805189808295) (lf 1138728)) (node (node (lf 14496727176) (lf 909828288926007304) (lf 14496727176) (lf 14496727176)) (lf 4899528713) (lf 811091) (lf 1116987273641295912)) (node (node (lf 125355869642914) (lf 891797393312579610) (lf 125355869642914) (lf 125355869642914)) (lf 6510223437) (lf 3244301) (lf 8633977040986658373676))) (node (node (node (lf 1409359877) (lf 109964048269376) (lf 1409359877) (lf 1409359877)) (lf 12550824083) (lf 53332690018337) (lf 3342681)) (node (node (lf 1695903) (lf 936825696159399948) (lf 1695903) (lf 1695903)) (lf 141300197695665) (lf 8120999977) (lf 15301927012)) (node (node (lf 6862900449933387776138) (lf 6493920523659648335884) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 12175328513094859710474) (lf 2007269) (lf 1008908577555300392)) (node (node (lf 22542605918217) (lf 6494001601647080685604) (lf 22542605918217) (lf 22542605918217)) (lf 1531287650685304852) (lf 3293463) (lf 12885426228))) (node (node (node (lf 188423) (lf 112163608428616) (lf 188423) (lf 188423)) (lf 1107989974287311014) (lf 1153045214564942040) (lf 3285391)) (node (node (lf 14026940553) (lf 7305541231908302716936) (lf 14026940553) (lf 14026940553)) (lf 14295867593) (lf 7315742821) (lf 1026906483658752028)) (node (node (lf 990895282651873420) (lf 891789696731185164) (lf 990895282651873420) (lf 990895282651873420)) (lf 15906480331) (lf 1121531563521802424) (lf 1117004865827602472)) (node (node (lf 24741897609229) (lf 8781559997477323096102) (lf 24741897609229) (lf 24741897609229)) (lf 66526963769417) (lf 3227943) (lf 7379535399074901999670))) (node (node (node (lf 221195) (lf 123158993305676) (lf 221195) (lf 221195)) (lf 104466222637210) (lf 1876069) (lf 3441021)) (node (node (lf 10537312403) (lf 936823494652723208) (lf 10537312403) (lf 10537312403)) (lf 98531217785703672605851654) (lf 1957999) (lf 112160655638556)) (node (node (lf 11208532131) (lf 828753600833699860) (lf 11208532131) (lf 11208532131)) (lf 7449731143) (lf 141303889002688) (lf 15435874344)) (node (node (lf 3288719399) (lf 7969930297422576746566) (lf 3288719399) (lf 3288719399)) (lf 16711885013) (lf 3522869) (lf 112162400469046)))) (node (node (node (node (lf 1597573) (lf 9150539925943575281722) (lf 1597573) (lf 1597573)) (lf 105564995944592) (lf 1826911) (lf 3293511)) (node (node (lf 385041) (lf 126459138850916) (lf 385041) (lf 385041)) (lf 1581121) (lf 1108012517094375590) (lf 1116987274916986924)) (node (node (lf 1269787) (lf 7674737322161552801800) (lf 1269787) (lf 1269787)) (lf 14027399367) (lf 2023669) (lf 109955995041832)) (node (node (lf 56628003282983) (lf 7674737332057157451802) (lf 56628003282983) (lf 56628003282983)) (lf 123709085556937) (lf 3211535) (lf 9150503889449974857772))) (node (node (node (lf 9463472261) (lf 8265096213702441074752) (lf 9463472261) (lf 9463472261)) (lf 1387172460461703188) (lf 1585320401457315872) (lf 3318163)) (node (node (lf 2214731789) (lf 104461859536928) (lf 2214731789) (lf 2214731789)) (lf 1597507) (lf 8120770601) (lf 1117021359777448042)) (node (node (lf 15944730714125) (lf 7453151215494289850380) (lf 15944730714125) (lf 15944730714125)) (lf 15772278987) (lf 8121147447) (lf 1035933474257109032)) (node (node (lf 2751782921) (lf 7969849213937586257956) (lf 2751782921) (lf 2751782921)) (lf 1098999269854716052) (lf 3244315) (lf 1008918473160097844))) (node (node (node (lf 1368199) (lf 8634085142770878251080) (lf 1368199) (lf 1368199)) (lf 16711622839) (lf 6913040483) (lf 3359091)) (node (node (lf 1543675923) (lf 6493920521460625080328) (lf 1543675923) (lf 1543675923)) (lf 15369576581) (lf 893005) (lf 7084369465202851627036)) (node (node (lf 14966579355) (lf 891813890684928012) (lf 14966579355) (lf 14966579355)) (lf 130306155323533) (lf 208915397509228) (lf 1117009263874179112)) (node (node (lf 103915728511141) (lf 7674737344151785357360) (lf 103915728511141) (lf 103915728511141)) (lf 14564368585) (lf 3195179) (lf 8633913996089433210934))) (node (node (node (lf 1269899) (lf 126457528238156) (lf 1269899) (lf 1269899)) (lf 12685107373) (lf 1099008066820260004) (lf 3383707)) (node (node (lf 14295474325) (lf 7010501413119470108680) (lf 14295474325) (lf 14295474325)) (lf 13490512067) (lf 16040902862) (lf 123155772080156)) (node (node (lf 15235080355) (lf 8191246162823429537812) (lf 15235080355) (lf 15235080355)) (lf 14966989007) (lf 3318163) (lf 819749693805723692)) (node (lf 4228243499) (lf 14967087259) (lf 3359035) (lf 9150593966940080570422))))))
set_option maxRecDepth 524288 in
private def p19080 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15e602d85788cf7286c1e441cd80f2073233ac203154d19ce1b88a668cdf01d4545466d8a6a2862333c535145519860308ab68cbb0da455146578ab6280a034c05500d1019602a806480d70154035406780aa019a036c05500d9131e2ac84c688f314bc23c412180ee04820d1c0590345073e03c81ce824701dc091412580ee049217cc05b05f10bde02d82f6810f01d404342f580b60bd217ec05b05f90bee02d82fa835301640d441a580b206920d3c059034d042602b8108866f01ec19b408980ea02221a5c397069509062998240847f14cc11f42438a66090a1dcc53107710ede29883b6876b14c41da423d8a6608f2134c55b04d109b62ad826c84d7156c13543b38a620eca329c5351581192e333864a8c9b19d433946498cc2194a30ac66d1531184e30a86128c0b185430245f78c2a17da2f3c6150bcd171e30a85c68c8f192432346338c9218ca313c6490c4d171632485c48c4b197431246418cba1932304c6090c8118de30486368c57182431545cf8cae173a2e9c66f0ba5157e33e855e8cf319ec2af46738ce6157a33bc6790abd15f633b855e802b15f400a4ac781c6041602b810494e714cc5394a138a6a284a04ec07d0139026e03e809a88ff14dc23f41ad80be06b21a1c081068506c602f81b0835f017c0d741b380be06ca2a8c5350aa10efe29c83be86130184184409980fa026204bc07d012d01ce02e80728aa714d42a945578a6a155a2aac5350aa904de03f8136889b010c2264ac580ee038409d8120958711c4019465f8be6179632e85e482a7031c32f415182a615b40a84ac187d6286252bc1f901960a8410d463f818e016452b865e8c0f18fc30345bb8cda16ea01ec0750182076401e8086957f037c0824abd84b6089255dc0d5044918f60bb81988b470c0c1e540a5814a168c32b863d08412ae62d180a4956f03641be80b8953f03642d9c37f0171168602a80a500aa168433085b3153e041255ac6170b0d2ace2de8618956329f40b646238cde188a2cec055014a1674336858700d200140cd4aaf80aa2aba30dc0a50b3a168433686610b0e186c557c067000e0bd2556c3e508b52aae02f80b8954f01dc5534aa9848e176a553c0e3048e042a552c58b0bc12a76063836f15392a861b3805505822a82551c05515430c4417b45a78b4e0292083c055020d2a7e12281ac953b071c18b857b80aa15ea54dc213042e1d0a54cc59d0149066e0cd81a4952f01540db803900c92a560ff8267051d17a62c585e894af295c2c34a93818a06ec0fb85da852302ac1488a4d853e08922edc05514ca18fc2ed81a3001e00145264a6580aa163c2db8a64952301540844a8f83a2087a2dfca610b7d18863048620951b0abc112459f8b3e029252cc17714b12a2e02a80bd010e019c544c58b0b2d073613381cc950f057414c4a8580f20732541c1ed03e603441124a8181da0f3c08b46018cea180253fc055018a05a40828a7d94c2173253cc0d114f1177e03e80d103c2177a53dc6650c1d29e60f0822294ef157c33186750ce529d629f8249037a0a8a332c6670cc916962d280a48c5b19d431645ff8a6608ac11f4585854616142ff4a73845608f2538c38109f929be1c684fc94d30e0405c4a038a6608ac50145dd8cda17722ebc6610bad297e2e6858b8cc2162a32fc0590376197a51cc057020d042e02b810a940708f451c826a8cff19fc2ff465f806e01922cac66f0b29147628e855f1406197a2efc049012d175633785de8aff016453445798baa176c2bc857f0b0e187c52f4a6d8b4202922bdc0a50b3a16842bc857b0b0e186c52fca5f00d129ae330861a94d305d40d24a6785820bf2532c06500060412531c08106f602e2530c6610b65042e05285a10af616cc08545eb8afe17aa52fc00705ed16be33685ae94bb062c3c24a5180ae294252dc05700720314522c065014a29142c34a5980be093c0d64a499492175252bc5790b5e041a52ac66d0ba916f633785bc8c2f19b430b4a538b9205aa528c0e3149f02942d0857b0b66041a2dac5b50cae1762526c10500ca292e2d78a498cda161a2d5c66f0b55291e2bf85da8337176c052857f0b49065e0cb801d03352916336859c8cb7017c0bb81ac8b03160432d4a0d803e00c40ca4671808a28322fec6710abd160e2c185fc947328e42ff4a438a720f842aa4a4182fa05fc29545ef8cea17ba305c17b006516162c2860a8bf319fc2fc4a3f8c5a19d43214a3d82ce0a9251dc53907c6106c07f83be947319fc2f64a1d847e17c62af8a1d0be1153e296854e8c5f199c3174a378cce17c251ac02d005e11d2519c2850add0eb621e86650cce19121d1c3a3015a0eb2518c01b005e0baa517c17904f128b613f82789457150c2ab4a29850615ba513c0610a8e0c22512c61d1447195c2da4a21816202d40194a1f8abe192c50ec6670ced05ee0bc817b0a55286e2a383c700c20e0c1844a198a86154250bc38d0171285629283c8942715042ab46398cda18e2226c05d01aa01ca223c44d088e15ba508c3c9078e151c507c37d00c20c7c1618308941b017406b832b00e5282e02e837d064e0c22504c55f054619cc33a860c940f1074143856e940b10742b74a038cfe19c2500c1db13ff157c2f2865d0cf127f6296853f0a9d27ee2ad822d051a09a21a5c4df06950e561ca839910e9) (ReplayFast.packedGroup 6 0x22212ec54504ba25c25f4c4f10add2ba61148ae897cf086415446418c8208f25f2c06107952f8e1f780610a860f2a5b3c28716cd2f86208812f02a92f7e06f8a4e97bb02a41124bdb8c6a17fa5ecc1bb036e26f25ebc01305f92f56030805f17a7118c24f4bd1816a02a41d54aaf8b1a18741888aae9417282c2a582ca979f292c08445798af206925e6c20503492f2e1c58308979302b42804bc7948206b2502c28114092b5e071813b15ad2f16067807296d709f45b54bc380be06bc01480b8978309f42b74bbf8a9614aa514c57514512ef62a58687177525be287851112dd2eee20182f307992d5e23f805116ad2ee623284cc976f139c0428bb58cee18941a7425784ae0d2a5d9c28709e602540f84bb1859e0b7c0194ba9809602724a9c53312a513164e189c9098a274253ec6c3148712ec34b494f88c60c0c24f4949830614cc2be8a3704791abe2b98a428d5b14b41eb8a768aa7150c2a946a396fe10fa34ec3cf02311a2e27386ac8d0f0fb41e442bb94fa05b20a8c2610d860aec345815109761a1a344c0810d111a6e11f86918bee19ac2a7468989c6136434d8af30d391a0e076899282a31a8c0a884bb095e1a420a8cbb1005206b415782b7050601f403f853709e207cc2b781830d1205444a486828d13156c29684111752106435784bb0afa25cc3444949929a253c133894897630a0c5d7c07d03e207ac27889948c8319042f9468b84c21a2c3614bad845208fa5d0c28517412d3e2a385a28d1712ec3454b4388262d3a4b9ca3714e50aee0e880a704460aea4a4c07d00fe25244a742bb974615b42b180af0575254e2f88a7285770a7415d494d929a254c09e813f12e5254e4a6807d126a04ec4a9468389761a0a4c9c52d07a619e42be863316851ab604084db09ca1ab24c8c08100fe260e206840692df0ed411f86358bee18d24b4c019129700a40ca49499296091c4b48983028225224b6c22503d5252e03e807f132225b40a0894a8aab09842aa494d80fa01fc4a68993028225ba5d5c1f1014e0892597c36f165d2e6e231852a932b00644bac0290331160633b85810a151abe04084d509be1374356c6af15e61ab24aac55b0c99253e03e807f12aa253a2c1c53f0b0525565cd8975027e25524a7c94f1329160e125854f0b0619aa5d4c0270032040a5d3c3ab06c52e961158a1c9747020403f8406943314fc116823f1432092a5d0c07d00fe105c0ab45558a8615525a2cb450af92e7e5a983b2973b150c4b8c3ef0ae615524a7c9710282253a5cdc13b027a24ea5ccca4b02092e5e025809a972b05dc0d74b9396b60a1c04c4b9180f60dc430a4b8f840629b2211c43508452e361be83a69717118423c4b8980fe09e25c3c21714112c7e58f82f4970b01841e34b8386d20c4455acab505f52e0624a81b096ff191c33c4b7d81920d9c5274b7b89d613325bcc0df01c624b2527c057149d2a965528a8496ef07545bac17515092dce028803296e311b42a4852a839f07d40b981d3039d0bce1c182f28b8702141a785c3028d2dbe1ee83e505d52db6068809a8c1f28dc3074b6b85262da6117827296cf107404a815a96cb2c0439284b30f992c0625d84af0e410af615e8b0108b52d8e20b845696c315cc2b74b5f81ca04da5aec3e116a10bce164830885d30ba400f82f296b7034c04d4b5980960d645abc2c505d52d5611485f704792d4e319867896a310341df4b4f87ba0efa5a6c4df0af92d2e2a583cc899711942654b49881e0cf42014b4788d200ca5a2c62f07692d0e33283b50a1e153a5a0c46908ce00ca59fc12f080929ee53d82a4967b03fc1df4b3b8abe14342a74b398bfa08ac33f826c94ef29dc2a745c38c4a170a30fc0590c3e29ac5238a6d0016069259bc01b03292cd620784069667012c04c4b31809a066230cc5950c312cbe1608317165b0bdc55acab500d12cae02b8673144a0412594c03b00ae02fc5928abf164f16bc2c94b258282021a591c1f905421694303828e9643105c0ad4b1f956a019a58ec03f01312c6e217840288b30fe422ac4590ac6115257cc08715f205aa58cc24702092c5e205842708052bce2748af2958711cc5614b1589161244295447588ea14aa165c2cb0a552c4e1578b0a96230b1c1754b0f86fa0c22566c1e715992c360b88a971492068a585c0d904492c2615a856e95132a240444b0789d61342529c5af14a50a6614c829b05022c0a582c051032904861338120960708bc13c4b0182c22a7a50bc161142d2bfe27f84fd08d6134257ec43b07392bee02882ea95f316542e54af7858e0bba57ac38d09fd2bce23284d095e316d40d34aef94be05aa576c419077d2bae01a806495d308f42f7860d05452b9e21d816a95cb28e42da81a895c719fc2fe4ae185860baa56fc03105d929f653e8a3895bb18545294adb88920eaa56cca2f03292b5e51c85bf02452b56011819495a70e2c568c2c306112b3e1328294959b0d7c04d4acb89da07b2564c0e3147107be1c580b883d707bc2b581ea9583288c51c4ab789d615ba553ca1f08f12a8e132829f05292a76069835d01352a6616182ee951713b40f84a678b2e298451c4a2b8abe184c15242c7858e14aa50dc06514962b1a50cc5f90bd9280e33c86470879095e313867884a7094c29382568b43017c2d0419b80b2066a33ec07b1539)) (q (ReplayFast.packedGroup 6 0x11442b740b5816a02a4012801711590ade18588e88557067407682b6851f07dc0f3c0cb149d079615484430c8e18420efc34505d505d618b805282e3037c51c415396a20baa09fc2170551025e0ef81e480a7014c0ce806100be025c4d689a502a626a409f897f03ce05c40f089a1036e02a400b809900c2230418580b50d721a3420b83a50d1e0e4c4da417192fe079c03088c106c21ae209fc061130a037c02f89a5006e0c2c012801712ae02f409f81750b2e021c04481d1068a07944d08a970b1216ac0b8417580c2255c05e805f134a00dc155413f80c2255c4c280df00be269401b80b30152008409c813f026e09941c889b30406091c58c85b70c0e0a3c14f817487230084059813704ca02a403082af02eb269c547805f00c226940ba81fd017a2a142f082ab8b1606fc0324153833a018404b805f134a014c059802102a607dc2c385dd055604e41c88957027e04dc4d3826516ed0e460ce8053012e018415581390152005c04c831b06ba26d2155c061130a037c02f89a502a616242d58595018e00dc18580f5075e0c6c4da8061004a005c175834506ba02244ab40978556025c029819d00c2017c45789d5131e277c06f863e812f22bc04b417181ea0ebc1754097812e0aac029819d00c2017c4f289d5131e037c5ee829f055e239c53f40978556014c0ce80c5016602a4030805f0042005c09c8141027622bc4ea8965133e025c09b81d104ca0e442ef89c113ba2a5c0b881fd15490e4601080b3026e0994030805f13aa277c1c881530b0e17745ba89dc915f0c6c029444b881e0d8a1c8c06103ee07f44ed435f833a03b402e811485570c2c05a80a905560eaa15bc05d022d0aae0ce80ed11b9079600b8ad480a7018402e819d061602a4457891511d6037c155892111ea28e453085cd0722112c48f844f00a602fc06588d7122623841af82b703c9014e227843300ba0184457816b00a6050447088d6889710cc02e806111d6037c51c8a610b9a16e430488af0152005c066816b00a604e40a088d70132025c20584f30ade112c491836b08410e4602e806111d6067447a80df147229842e6830b17a2247c066839902d604e40a088d700ba01840548017012e074448780cd00ba018447580df147229842e685b10baa017c48380b3004201e40fe8175149e2a141c8826502d604dc09d88f0888b050422245cb8076111605f808885570174540429588360efa029c05d00c223ac06f805f120e02cc029844502d617342e58a610b7a2afc58c8245123a0aac14a826504de2b14478444580c201740a088d7016602a4030805d0042005c09c813b088a025a470c4510ade0d7e05a80a906be0e9a46fc2471525236e21086090b7122b65b783a4833b22b41858025002e06741cdc3e305d5067647088ad022222b41f4819d11c60c2c18b839a8d732f7415bc2b716110e6e02e80b50152237a0cec19d11c60dd4470805d06220e6c21c88da87370174472839b0d71239603a807b119e0d6447246b98d72014c05248e380c223bc47188e1022222b2479c5f70485238647088ef861622b4474c3e917a1238602e88e111d20c5c48c48e9833a238402e88ad062223cc21c83e90d65238603089e500ba018418d8914915b067420f8b848d0318545278587000601922bfc175033512860fe857e889306dc586444591e209fc09b419d894206742138b84843f13542f8419d8942238402e819d043e1124222421f833a238402e821f088b044448d421f91c212840ce89290616017c02e8445089625f408883f3120a23a445688f312c615bc10f88ef01c61a040fe890c8d0301741858025002e0bac1a28681019a23a41b48a4e92ff02a4111497d833a01745f888e09253067449488e0833b12844708061033a1124088831b062e2792348c6910bfd258e012801705de13bc175419d833a04444d8419d80c2067408889e8833b0c2c188897d089e11441ee80c500be014c012801705de0bac29b84ef068a0d441ae856f0222087c4ce89cf131a27b44b180e3033925f608889f09253018402e81111229128625086b291cf091c4f948e392fa018402e831b11c52386470806100ba238c473831b12f9239e03088e112fe239c4a848e1862e23820cec36f027a0672473c05d0892045a470c05d061602d405488dd17de237e1d588e691bb01741f481168d73017402f88dd0152080c0fb88e1151a237a250c05d08660e6425086b912a2239a493c61d14d6288c536800914711ae621984a107320c2c05a80a900c2017435c83ab123d1ae6250830b016a02a41d586b8922f118c23f45258a4a0f2a35cc39917c602d402f805d12122fcc49383d7122e1ae424484ff12512fce02e839917e3044448c49f784062aa248bc54717c91286250891707320c2c05a80a900c20c5c18e8111075627da250c31707320c2c05a80a900c22fc224ec4a10a4a12725f8c3ab12f9265e01280170a7214dc177491787320c2c18b891692a30c2c5e84917816a02a403083ab13c9087e0108017029a040a0cec075006a02242cb85930b16298430a8065033a041209fc21f132e04fc4ab421f828204ec4a841e583ca087a46ac6630bde08f2340c05d00ea01ec34088d506b2245a5f7c06100ba0c3c4714b2d802600145964bed80c2017418788f497c30a045f04beb8b0e185c17a46198c32) (ReplayFast.packedGroup 6 0x1f4c0c686828f4b139426b87a4970b14a40ba4ad981da28723c2c18d0f0927ce08f81548f0b27cc3c2428f872e0a3a1dac57d143a18bc1da46838a5e1a0a566c4b30ec128be326860d027d171e26a85c681ff03fc0acc3f7077d024609784110122150c203898d07de0f2a048c411025e0a045d18b3517c60ce413c8b2501fa02440ac460f854a183c11f41ef80c207ba50fc41b025e101a362c5590a621a0e50f88ac84eb04bc13a86c517c61a0a362c12f08221b1436b497189761caa2c0c2170b01238e2a0826112e1155e2a285568d8b101c10ac3850d89082e10a820b15711a0e20e84ef05b20b945a98a2e8aaf0fac1a6c25f0aad09d613a87d3069a28ec140812f15b209d420888e30f3a1a0c3e44a7b87a61a8a35ac28115a90d363e5827595b209d444d8b9d0a661e74140812f082219e43138883072e055c041840706660d3213acb9f15b209d435a43ad872e0eb213ac281025e09d43ce8411147629ec56685590d071a0c0aa4acd87a60a04097827508222abc4038229159a1a6a53dc533111e15642be8a3714f61ff235ac12f15b21e745cf8275170a22642ac88010d661ad44cb8b8b07aa08d411b8bb110c52e7e36b8281025e2b5656a8b03053609da5cec55911552c0e140812f16052e6e1c28342971f118c5c74b93845228725c7c30302e92e2e1408278970b28ec44343ad875a153a5c1c9970ff92dfe00e803105d52df625c885c96ef143c4f249e98a6e27a2288cb0d0bee08f428a851114ed28be140883f09de11fc1698a2f16592b66277812f050220fc1728ad908fd2dd6592827896df2dbc44383d710b91ffe3ff83d10fe1239647287d296df0f4c1ea886296c308a429f8248907f14a413c4831907e0f5c41847f98ff20f543f54b5380fa020405380b1174d2d1e5928272967f14fc29e8804967712e438fc4bb0e3d2ce603f8276965b0a045928033025609e2592c235046e00ca58ec07b16f928762998a1c961b19ac59d4a03872e280a584c537046a11a42954af981da242255fc4d5157d1e7626a879c95ab058413b4acd81da0552562c1871381265e29f89968553193430682a8957f13843d24a7b94f6055217ec033046a0bf23cec4df09c21e72557c53f100d2426484850d0a2a1a6a3d3c167087d171e3d384e51145170629985c10b8e28dc2af8515047d11be2a4846f0a552a960c6818b0e2d24262968908952f14b453b4a8f851609da540c52904e529fe5a882c5009e0bb253dc0ed175924264cb857d0a222422533c9970a7a1c1a43fc53d10fd295e2a382fc936714cc4d949938a6a08bc2a2852a8e2306340c587108a4303bc4c9451f8a3e148424c49f383161c624f8c47f05ca2d1a4f6c18308fd19b61f7866c93d3152c5cd49e58a622e7a46ac8d513f9277e2a583c893bb012404e49db87a6265a4eac18d138308a411e48f391e6157a4dac9b1112926ce5aa855e84eb09f4117829304e926c61e989a981de23ba4d3c0490131268611489a092df059c51546518c9e19442fb8633134a0902477c96f11dd269628d83b69343060c11e499f826a10124cec5f50bee18cc2af8513076d23b647683b6932f14cc53b498f96a60ee24c6c2c907060d0a46ac22911a92616231897f8a8e14aa3eec5ff047e08a43ee47df84521f7a4bec0b705352596296852f0f99258e00b86a892af035c03949518a6a15c42b74929896e1dea492c55b124714cc5d249218c66193a42fc3d307aa217a477c54f0cc617bc31688ee876b146c1da46358c6a0ed248fcb53076d247651b8242922b03bc48a491b806608dc29549198c6a0eda48ac167175a244e30782a8921f14d45b0490d94f627f2484ca37047d241e29685310f8d23de2a1852a91eb046419681148c6b18d412148f181ca040a477c3b511db146c11f48eb8ab62ce2474c4dd1141239e29f853b04b21eba472c9fd0f5d238e2ac87d091c302fc57c48dd81922aba46cc059171d235e062816a8b87139c2e1442386d6108a469c0c91705234629c8bbe918300ec59241cd83fe0732339c05b0ce519be01a866e915f103459f444580761112456c4d717151abe13086ae90cb0354111474b82c20a6a3a4c0d317251b5e2088b3e8dab034c56644cb89d2132a344c4e70d111b4e01f8bc48d8f09845ce46c5858a0d0a347c3e908ad1a362f18a370bce14cc11e85150abd18fe1f683c68c3700b400d81988bc3186c000800d163d177e23284e908fd172e52580668b7f074c52b4579965a15e2228c04d0205113e2a4846309310e6e25384bb0e950e461c8886509761d221c8c4bd09721dba1afc5b502110d5e0678b1c86ab057c5af42fd8a560b1c15bc46f00650aae14e829b04fa09e20cec19d05561b4c0c586d48557061c0c486d6833b1b14365818d0d8d05d62a38498816b16fc092405389122f3200bc2ab00a60c5c02e801707d2014c4a8830f11d9005e029819d055605d400b830f01690a3e5bf8442816b0adc06f805f00ba2494484836f058228e42dc8621090e0bf200bc2ab0616009400b839b0616265c1af835506ae1ae41ac830b055602d40ba805300ba0a3c03a830f11b10a3e18582ab016a05d402e828f17da23da147c359068a0c2c15580b502ea067406f805300be01741c888d911a2234c1b4828e8723067406f8390816b0d4405a43918282299c2e54361889e))) (q (q (ReplayFast.packedGroup 6 0x1e42bf4c71928631be08989388b670dbc1b4893f128202042d94aa9955224aa636c1c1126131ae0f08910909b061c3e74829909a20a4146880498d3200c425828d104d319e1e1852a98cb0f145204c639086211c1e9885098c303140b4463d8ab62872094c4110251165e2cb8a6102e1175629b863c839b17540e6476393621d8a62fc04f020531761bc8a5a936f293c493801105e923f64db81bf037223f24dbc9b9038a2412480c1b9037e2402481cba3017123ee074813691f3240c4db88f9120626dc47d4c5b8ffa208414688428e3b1c74388873c98b3150c1f085509207070c0e281b9120523e60de88f897fb156c40c4a4381aa30e24d2c0ef134a2872361ca430d850546141807f04b62ff40a84c5789aa31560778a1c855314b41544c538ac6101a628c07d0ac215940f94a0789e6281a5c3c4e1170d313e042834e8d871b0c2a1808100fe101c2b183ef0aa126de0df81c7038a26da626c55b02ce0aa2625c4ef05b22d4a5c4c22f171131261178a2c988f04f40b54b0f80fe2ace13e82768ce719cc559812493e313bc4f8436385e62c3c1b14b35805e2cd4573cae70805311613f8b46988708dc09a8a2c988302045794c3f84fe2b2c61ec1f301a2026261dc55909aa2a5a61cc04500e530de0628066986b0d7459946198186048c1a38618976b138c5da4c338a6e14d43ba426d8456072c1364b5b966a2b7e1aa840293f7007456f49f5809e0efa4ebc4f108fd086e02a80c703ea2ae2011c0310052008c00e8281168d026e61081c1043500fe01f809a93a701245ad489d89da09dc1398529080213420d3c203034d16164fd828d0b091f362b883f10aa11eb63d689d30906275a3d6c487090a27d23bac76b113a1dbc25187748e4b1dbc392818d0e2d1e1e0c381890f991dae25d84af094e1daa3bfc77f0f5a061c3c3477f831606243bf489d896612ac44e4c2180723082618c1c700d930be01c8066985b06ec2ec4c2b80560bb2614c035010d106e5a183bb0835309e0bd8b30984b0a140ab4c23968615d420983bb0bd3109c22b421b8bd2086a610c1c100c9307e2e7816c983b00d40334ab180362ac2135c22d04d52b9e0af8136956300bc176461f95620412009c0cd15cd003630f82f7001a004c0cd4afd861a2bf260dc407042a10125dcc4e91771306619e8b34982f0f3c46a4c158a4e0f22609c4eb121d30461a08402981f0144408475589aa137c3aa4c0d948206c22d9c0d700ba05842d9412386de0b0417a40e181c2048a605c43711ad30262068404980f031c0344c018b1a019a59ec46b18011ace2ad825789be095a358c28d0c59106e20d8b3c8d5303bc5d6462d845609aa00bcc090a8e1aec31680170d520b6c25286b68c5b301c3598c090a76017408b80ed0d620f4c2a786630c5a0ee2604c5430d81301e00b83ed0d5130162068402849308b4146824898072a04600c4ed09992fe624a81ae88c3135c23040ff883603fa565c27f1595230605f88c097eb102c5fa4b0588222c1258fc4f117f1259629989648523081c148492780ae249a2ecc5d90b1a019400281a491bb23741888a23020e00440018b1e97ff01dc5284913922617fa4c7c531131d0cc618183ed0661087610e80b8910b013c175485f87d2115242cc85f10b20f5c442488189aa137c4404bfd855e09da14cc3cb17360f22067c28100fe02bc14c8b388137033c04d47fb88221fea5fdc54b07951fae20887ea97e3124c2954b1b850a2c823fdcbf1080e2c6c0af80b88fd31fa43fd4bf988d2064423f47eb97461fac01947f18fe221425fbc033025609da0edc1cb03b52fd6213840497b3156c2ac882c902302044084b3791d62efa582c12d080920760bc8b04902700b459b4811858a00ca3fcc7f910260f5440e47f987a620423f4c7f907ae1fa2483c533120d20ce0d7883297370e2418447f1905e0a3440447eb882204b43f58b9b080d1fae2088bf1080a0d0c0968a20825304a420247e98fd21fac1e987f096df1524475852a967f139c0ee4a9d8e6a1cec1468742836b06d447e8bd9137120461eb881094e7061c539479382c20f1a3c8c79307a61e4253bc52d167e29da475c23111d524460258a9c836b06d448848eb846600ca1d2c37f0749211628783b2836b07040da89049083152c119852a81f7106c01980fb077d20d65b78bf49067152c12a47ff8a6623aa3fdc7ff0ff520c6418883510820f44422483190620f541e9883297eb21b444883d1113524464e28bd91221178602d85e097e7039c2954bdd97ba27140df891097e3104420147db845608a43ed4bef8116055a5eec1bd038e24125e8c38709fd2b561438bd1025e104456a840497a3119427684cd09a202045ee852717a20a1c0978411080a09dc50b8bd515e92fb6276841714512f760978a2c97a30a1c045821d03e12f36258886c978b151c24d4ba7896a1fca556c0ab0535131e25887ba88c3118426346838122109c36b45118ae2150c1f3855084eb0e7c55640918d0609d444a82750d06228c51d80910d0609d45e28ba70a5a1f3c3d18511030e1dc25e2c4db0f452e9e1e9888c974b265c4014b9f8452265c1e78ad9077d2e2e1e987c8856f11b415b46418c8222b2325c57d0c9628dc11e851908f11e961ef83be8d0712bc048c09104ea229404887a9012222ac04887a5173a) (ReplayFast.packedGroup 6 0x4844a181bf06260004133412182120c8449e4109925600344a0892f06d2033446e88cf18e224bc0068941061a0da421d81090b72188431b82fb094e0f6a084c06b12660424090820083fb31bc467400d801a17820bacb73126500360068059818a24ba006c17500d624cc0df8059127a121c18b800d0337080c49d8121024b292c0364059864e0be449f807b00d624cc0df8291128a05d402c8065000a283c2408b730335016603d806b1266016405b80ab0b0e16342c585af0b762e442e788d903fa07dc49d815d01c624bc495892d07562de421981250b0a05b2189c06b126606fc18e8312864f0be449f807b00d624cc0df817506160c4e03685870b1616bc46c812112750be618f82f884cf01ac4998059148a01dc496815d04cd0be605b80ab056905d60358933037e02dc05580a1052225141b8893f02ea0c2c15ac351074d05d605081750b0e01b2148c06b126605840bf4267955224ea100c247127505d62d780a100d624cc0ba817f927627dc495417582ba24ac5bc81068197032c497412182ba05fc49540c7818e3082071c15d052224aa059cc75127501ae0358c6f024101ae497892b022e233c0ba80c501c6251c0358177126200e403285870b5e0ad4059417f96f228e2071c8cf018a05d410080e302fe0004001831282ff05d407180c502fe01940048b9882ff01540ba80c501c6286c522892d040e057449d412182fe05d4090871300d6251c55e8ae482430464495817f048a04242d885b70b7a181c1e3817f049a093c122892f02ea057c5bc815f125a24ec49a827b04ce2a540908167085a1cda0bfc431035a02ac00e87130c7e01ca0bac92b02ea299417c4175835a00740d980ab05f201cc0ba8495064e2bc44a34175835a007405582f900e60c2c497893500f205dc49881b3090224f40ba81c3127224dc0bf8941019a0da417d89b70c3a07fc511893b056b28e40ae8b7882ff06b40bb80b71616219415a81f309da13f20bac1ad02fe05d40d94a65957a296e49b86711559249e11189368627325408542f9919e071449889390cb6093c49580b3125d01ae5fc893d062606b44958245035e120408485b9144618842c68c6f119e0c5c035800705f10c4e0d78bf9127a06b4122848112860c4c49581090b72288c310858d05f20bec003836900d625042f0c671119d124e0e2893084030ddc1bc893d07822512071c4f7048a02ac0d681b302ee24d449880790402038c62e8927119d038e12281ad02fe06cc27b80b30e2605d2059c8cf116202cc4a380e3038a24c449c865b172a058e128824d091a14aa071c0b3128e22c40718245036606b42498a4081c7233c06280e3126200e4644806481c702cc4a388cf018a24ec0b1893d062e038c03689450b0e057c2d78291958e24b20e6c8cf12760a840fc80c50137196c49881cd013502ce57288cf018a02cc496815f128a325449d88b10522071449889390cb6038c5ca8251049a24f4247852a852325141bc8291048a196c4988a5b0b4301e449a42919276031453286070521058e24a8b9481c7031418b83750bc207fc49a40b3992a233c03b80b3127a120c1bb83170af6038c0e28177126102ce08f81631162319464a88cf01c60db41b98941127e324c16480b30d8622c432d8051141e23ac2478bbe81c7038c03b85a0992b080449a4c93926200e40e28a1b192309140d64c8f80c2323636180b898bb05844978c5d1289249e00e8073124e0c8c49e4927803a01cc1858935128e0804240837705f624ac49789270196033449b8941065e2c2c1578118836f08044a381f5126e073c0db4c8b8d86322c49a4b2f83f2081c5974c8b83ea0804597c937128e03641c08aaa957b035455e893895e3140c4a04ae58a0a24da556c50912812a8e578810891a7015c123800b14da042c2eb800f0351002e004800b15c9073e05680ab014e073c46780d7190631ec4a041cf892a24f424080bb015a00e418b81c500d22cbc2c3893f0bba234c49b81cf09861424162894106a20d0a469c0d91282234c1b4836d127a12544a348d381b2250401c84811546234c49e4aa3925e01e424a89470402296c49541b781aa233c49780d9128202ec0db8933155a2a8c0d74c8994962a42556c0bb01aa233c06c8941125e06dc4998c89127a2ab40d74c8981aa233c06c894101762372556c0bb01aa233c06c8941125e06dc499817d02fe00c402a80ad11620c24633830b128630bc21d85870b1a162c2d785cf18fe04240b6893b048a0a7c5564aa391620da41b5893d18ca25120dbc07903fa06dc2248a5b13ee09141b5893912762514542c2af0e95074e0fa81d301362a8c5424a59927229644984c8781ae250406a8c7a990b0f044a141a5801e0692641c05d01aa02e2640c265027204da63fc07903fe29b25b9c1fd12692926524806c858f0b1c5b94a4d949a05b263ec1f51269167e1868c70839b074c49a416f82ee07ac4a0836900b6074449780cd18fa0a0c0f9856902b605bc157893882df24d403c817d02de00b449d827303fe04dc2cf81cd125931f60bb8abb03d51c4e0bb89310e26007419180728e2722c40bf817d18ce060c06b80d5126e07ac49a81d312862504497843b1162319422a81c30e2516ce1ba85b3128931ee284893698f3140c4a34c778cb624c263ac24f127131ce1918c388aff)) (q (ReplayFast.packedGroup 6 0x2f042648bc88003000449e8053125a002c1ba836f128a100449f400b805a002c4998c91001624cc49580b301ba00342d0810a801b00b417c8481035d002e495800b048e003449d400b800224f40dc8947091224ac05980dd05f2002c085400d82be24dc0048245001a24e20dec291127506e649580b301ba080c2d08a4e82bf032c2d0892b016603745274053837a24ec0138053126e0084004815f1266047c000893d125600bc00d81b90b66233c4978a93048a073a0dcc1bd1276009c0108009023e00bc00d81cd048a06e414e41cd80ee24ac0298937019607320dec053037a24da029c053128e24ac03b8001127a02cc01080270012080c10080b901b225041b48a508403014c4a3892b00ee000449e805701660d941c383810b4e24fc4a086210582080417a41cf853a2c9415541bd8196057c499892b0cea000449e892b0042009c004836506d202e44a080d7119e237c4974053800224f40af8933091224ac06e8021004e002417d80530176048406582f90172250449b824706fe0dec49d8939128a24fc1578acf0ce5014e000893d06ee057c4998489125601dc02b80b30b4a169c5238621039e24dc0de8052839f24ac0af8933039e24e4123893b05f6002400641cf8002073c49e42fb800224f41bb815f12661224495807701660374122810b05f3000449e892b01ba008401380090176048405c894106fe0dec4a28b2b127d057e08f815f005a0be40d8415f805a057c63a81ac839f0ddc4958077039b0374059810a82bf047c000893d12560084013800902be080c17d836506d202e44a081cf01b2035c4978587126e16bc563824503990bee000811f02be080c495807700ae02cc55c8a2305f62b1a0afcb8501d500161be8940800324ac002815f126624e4123893b048a00240008937001b0abc14d4001925600344678001090202cc06e80cb035306ec56085d882bf0bec002400d80020c0c017801b001a01cc0568a2718de0f22084c1ad1265000601781090612000418f8940800300bc084815f119e0484184830b125602cc06e8a3900022c74511893f0b1a0c4c03681bf1265057e017810906460c22000c02f02120c24185892b0166037451c8a4f144600046004109925602cc06e836507060df449f894100f604845274005925602cc06e800506ca0e0c1be893f128201ec090810a800b006c08480051282057c4ab88ce82bf057c49b802f02120c2449580dd03520f044a281051446032c240892b016622c4616893303ee12540748947125a0de45ff41a982be24dc0658943064e288c2c6831d1861057e0028941004e00243304005805e04241848481016604841ed89450782250c00688cf06be0c9c18c89370b6e288c0af8a470b1a24cc033800503510d7e1ed89450782250c1938a23063216341af43db824200bc0848309090224ac05980dd11620dac0858077001624b449980e903ed042618583271446163419188cf021224cc0af893706bf032c6184313805a0db41b58947128a2e04119840101d5057e01680090626057a084c323119e0c9c511858d0b6e291c18580b302120d7c49b80a102bd0d7e18580b3037e0d7c0344109837604241afc00503450c9e49580dd0209057e49580b301ba008401380090172198464180bb1282233c082810b144600042c6815e8627069c5fc894685f700b464842f9846603aa029cbd700a50a46589893884cf06fc0364207801206f40df89371906233a101c021004e002405d812101720e044a041f7891e125c29541cf9282036406b8937119e0c5c61840b382ea00b40d68175039e251c10380b2839f05d406e802d039e0e041c58387128224f449f81f703620914100892b020a289409142018622167c46741f782ea00bc00d8021004e22c41008b2503ed08060e78481070e24fc1c68945071624f406e8009126a07fc49d829d03fb0914595892a839f05d40108027005a002405c893503fe24ec0d781cf14b107de2468bf083732c9407541a786da0ddc1b98941127a24fc04086608343162c02b812118fe24d20cfc1251912066e090815f8636019a092c0570242000400380030072041449885b914c22e5431084810cba24f424a894706da081c53641098376301a071c38b00121b0c641406f8a0a251a006c2c3173600344998495128e01ae281867112810036035867112820e2400486c3001a01bc0fb8c83126d01be5cd8481024215fc49a406b8ce225044958b9b0902017400488b101460db41b38947127e2c54040800d00d624ec50b8aa3048a0a740378b2480d7091c1af81a6801b06e40de8931089a24da004c00d119e002418580ab18710036004800d06362502004c00d128200241b58945021224f4642806b126600344a0800906d625140b0893b1256091c497815f16f2048421d819b0c3d0026006894101c624ec0ae816112562de44a28009128628e42dc86090845002600481fc81c700344a0812101c60494495419b81560a7c1508225126d04960358933001a2504090820311a500260068941024201ac499812500ee0004004892d02ba24ac49d85cb1631049600689410242038c0358933037e066c2ce4121819a24ba071c481021224f407188cf0646042449e80b715a1038e2408109127a02dc071812115a1038e0358933040606840cf893b024a038a090c06b1266) (q (ReplayFast.packedGroup 6 0x48625884af10d904261b488dc820f14dc1728b36820b00b40188b7f13e20bba071c8450a9d036e12d82b88197055c0238154816b2b7c20340b3808e0262054c3ed0b45028e2ad8a96814313b413f81f2813714cc50440979202242c0e289ba80df0a1c0aa406b88da0c1424c40698aea0a1415c405f87c60efa02cc0ef17b60ee2029c4f7177100e62ef8c1a801b17c4562400b89da1342004c2d1006611cc002c33d160d000e27d84ff070e1342000c003048a002c499892b0002001432d8931036e24d2001c0010006002c499800112560014004893b126a06dc52c4009800a03644a0800b12660024495806b119e000405180bb024a0684032400b96e60002004c00102ea00040518005014e01ac467800900d224ec0fc8b2f126e25040508038800731f449b4001800201bc49b806b119e06ec02c893280030004035806f000a036c005893f125e026c49e892b119e003449980030b0e16bc52a805f0742025c029894680bf0bcc24081a5020d002e495806b06e60dc40054003925e0034499892b00d6233c037800501b624dc000809b127a02ec0328003141e12040d4400d801a31dc03588cf00de24dc00680050176002461085870b1e17742f589350b7e017c49d405980de24dc000806b119e0164636406f801a00044958005017602b4053806b119e03644a0836b00de25144998939150a24ec10389f6801b00044958005017602b4053806b119e09140068933040e176a006c2451256001405d806b119e0034498806f1282036449b8bcf184101be04d893d06d60db44a28947092a02ca006c09b127a05dc0d7800d126e1254037409b925601ac1b4837706ea2504005c9470016251202cc17700d6233c0d7800d038e24da006c005001203640d38941128e0da424a893c80030004006893300b201a663a806b119e196c249405f82e6074a006c00d00b316844958005017601ac46780550d01003600280ad014e081a000c92b000a02ec03588cf1276000400689328003016449b8001127600e603588cf0cb624c401c800501b2250405d8055126a31fc2c5819a80b3000403588cf00be07040dd8059126205dc499405f800a02ec03588cf00aa24ac49d85a114da175c53080691266091c02f800f020901a6000806b119e01a401c8c7680d301ac4678055000a02ec2d08a4480bf091c0d1405980d6233c0dd8108800324ec02c89330b42091400280bb00d6233c02a861514da1724530805f1256001405d806b119e01540008009128203644978937158e0a84591892d1902318202fc06b0142233a02cc92b1276001405d806b119e00360df89f6800b00140068940800b001449e837d0012323a002c00500b224cc03588cf0376032c2438317126a2924250405980be0024006894114c624fc0348059127901a6006894100be00241be8c8c80b300344a0805f000a01ac46780090d8602e41c08947090607ec33e400d800a082463d4005926e01ac46786c3001a12040718059126602d45ca816f126200e4002893d09060c5c4a38069070e161c04d893e800b01ac46780a90009016600686c300121214243894703de24f2006c939001a2a3403588cf00be24cc0df805902fd0036361806b119e0004458800d037e071449989311272196c0bb8251049a0b1a006c00d128e1b0c0048121033e24ca090c1b9001a1b0c0048aab06ca0c1c49e8b85024225041bd8c8b127e01ac467807b062e01642bd41218d8600044588121037a24c432d81770a920b1a0dcc6c300d6233c00481b9126602d45ca893102de06f449e8661015225020dec06b119e0c5c01c8365156906e600689470d8600240cfc0b9040a1b0c03588cf00120d940b7819f127a1984578419f862e15e20b7c06b00b2233a006c6c30012003405c40e380d6233c0df81c512662e54498400d80121b0c006894100d6233c1c3893f071624f455086210b220e344a2831b0242038c499806700d6233c0018039126207f432d40e380d6099c467406b81c61204643806a81c7321c071893d02de24cc243806b94b6038c49e806b128e1b0c497805d001200340af8225128202e449f829f02420da4187838d0582251417b8439183e18720b7c0e3127a01ac4a386c300ba00240d78c8701720e044a0816f0a12249a071c06b128e038c49b819f01ae2ab20cfc06b128e0e2c361805d001202e20afc387190502a6054838b18f102a60548009178502ce45880b2816b002455580a9836603644a080a192720914127892b033e24ea04dc6170245025e36180090cc22b92029c00b128a0dd449e8371127e045c19283510745003606c8a68801724bc467800b001a24dc0de8061127a0dbc49f80a10146017c499893901520d944588247089224c4111809703c61ae422383530751002e3618009153e002a006c00900be0184499893d1526237c1b78245127624fc200829d16f224b4132800c801724bc4678937001624cc029893b0136091449782a1119e02d44968a910b6e181c54a8934813724ec15088cf0142028c04d40b5916202d2029c92f119e002c49988b100a602d6200893f06de24f424a80b398ca06ba029c00916f224b4006826518ea0a72005c0091526237c49c824512761d2c14e82b104ca002c5bc892d001b02d4083400b86ca002405c88b104e2100449f836f127a0f141ff8b150a56) (ReplayFast.packedGroup 6 0x2362a5835511f60fb408b8a0b079500862b3827f050e05640e282f9084e10c400f81070a9615b45d1856b05b20a9460c833d11f604dc225802d004202342678a17035e0962083c2d9064e0a9200fc2f9085e109c13f8287038a152c0ac856d1746159400f82fb024a0f2c15e840705920b2c2948107038a152c00f83cb050609fc143815905f20af420f84270aca049426f8c19106a1f141eb82f6820f0d0c08382a485970bcc2b281250ace2efc4f4846b05490af6218854b0ace23ec09b8bbf0596006c5cd846315ed00962a5898d0795007e012801f05f2109c0ac83ef050e0af4152432788d6306447d8bbe804b009417c8287079e109c20f815909be0a0c1f782f790ea1bd4438883b0f860c9c3d3402582b20be4213801f09be0a1c1898025057b0a1c2b6827f057a0cf417b801b05dd0c4e1eb87c4804b009426b83a0804b0c4c3e7401f85f215b413f8287079e109c20f81c502b2137c5d182830ace15ac1f7801f004a0e2c211846312c6041a211c4230da212fc3784423884610b642189a90f6d108e21187a70c8a19942a7853d10d212fc3bb44238f9626a4443438b850609fc143815905f2109c20f87d30e160e2c41785ff01de22421c5c5f50c8e226c3d38850804b220c211838a803f0a1c13f856d00620094017801f10220bda211c427083e108c231887f0a9e19a432388770f4e1bda211c84116ae0bda1ebc8770dee26c443942f985f20d5c0e2438b90721ecc4d486e886af15b42018b4b059201845d1856b06ae27a448b819311d50d5e2b68bbc85f30714143856d02b2137c17c41f78ace07dc12c42f98806277c1f783cf05f20cf426e88790de621bc4d487c085f30fa4152c4dd09aa0be20f7c4af0ee107160e283cf02b20a1c13f828306ae0e2c1eb81ef051a1b8c62d80ef11de0fbc40441ef838a0fa4152838b050e05640f783db910e059c37c41ef854a0f5c1c5827f050e05640e28357079e0fbc0f780ef02ce23bc44d41ef84561c2c37188ef0b0627f456b81ee854b09fc1438159038a0d5c1eb822b07160f3c2b682a50c1a18442f786010c8e08fc316811f17ea101420f843f110e03bc37f43d78f5e0e2c13f828702b207141ab83cf051a0f5c48686db02ce0fa43e543d7838a0fbc3e9438b85061edc14181c507de214414181c504fe0a1c0ac8357079e0db436f89a90fc50db629f81b70d210d5e3d883cf07de20841ab80ef0dcd0d5e477882e83cb1b9c41089b1105d07160ac84df050e09fc1418357038a07941b685650ada0f5c1ed84d507150f6e2b5841483cb15ac40584d5082a20320e2c3570506137c0e2856b107a135420a884e838b09fc14384df02b215b40f281c50ad60d5c14683db06da109c26a841507150f6e202811f0cae28544f641c589be1f1413f828709be07941ed81c5083e2d2421141c5851a0714135811f1832108e26a87d0838b180c30086470c1a1b6c0b381c508810f6e2b6856507b60f5c3e543db8ada15942f487be83cb1ebc141827f050e137c0ac83db0aca108c3ea87d90dba059c4d887e10ca61f5c1e8839903ca1ca2211c28304fe0a1c26f815907b61ff43f286e301de059c48982190e691056232833d09a10f6e3fb856d0aca20041ebc2bd162e109c229839f0cf50d5e0ac84df050e09fc141835682170d9c085438b8fa22264384882d100e223c114816701de0a34307436d90e61bdc3e2881b0fee03bc114828d047e17b42f7867f0c1a1ac4152811f02ce2fd443b435789ba135443d884b111a1c1441387cf1006228c0778c190fba047c2f6867f0d6105662b6828704fe0d5c1b6838b02b202d419e84dd09aa228a1c5c5650ace15b413f828706da0b5c15e838b0773017c1a9813b016a094417943a1896a21aa1c5c28304c60db42b6828304fe0a1c1ab856507160cf414b82bd05ae0f8c02f85e90cf60d44076835906aa0e8463484d70fa221ac44c88ab155e0f5c34d86910fbd0e864f189e112ba266c4d5843b027a1bec26b86fc87172d6c02f436d86ae0d7e26f84dd10f50d5e2b6856505aa2c7c1a9cba307c6017c2f482fb03f10ce629383ca864f28fc0de4313911a26d438242fb802e2f9217cc7010fa2224c45089b1111109a61358269159216d425042f795ce101a0fcc0f9020200ca0b9c17303f102a62a380a885db14e44bf42bd86722cd215cc27f1139076e26d81da843701e410d42b58aea2d8a035c54700d5057e040815e856702f460e413b87c62fea070c13b01c10ab60698c34854f14e452b42a185022fda148c4e30d890a3e2968b0c84eb13842c042678a62267212dc41504e90946118846e849f236c0b8404d809a182a123c0bf188d081e1ac8b5914760d5a102c1d51851080e02582c506b20bb2100c37b056907f615682b30add07e60fc809083cb08640f241f989e628120f7c6630c0209aa0f1c46908fd036e14280da83a7118c537849880d315d420b8285057a01a20e7c41708b5073607689f2838b141c15341c189c215f20dfc53717d106f607783b8828703bc0a141bb915213e445541b98a8e0f2a0dbc84301de1bb2094c7fb067e02e42188128835302144ff81dc834f0f742138b17058a19ea0d2c81308a1068e2a186ae8343137c147419f8a622d120cdc3bf009e0bb40bfc2c3079505d62b9855482e713ac502416f84321c62092c25f0aa5))))) (q (q (q (ReplayFast.packedGroup 6 0x17540d781ad00e6029c5ca82bd091a06641698b3682c7065402181770baa06b45ca81630579091616a8b6e832b05dc0d786d3008601cc06b8195035a0bdc17c81d1048a26bc4c58b2912c10be617c830f13590be6021819503a20914369830f13122ca44af42f7835e0b2c17d82f7021e0be217bc2cb05ed0bee021807301ae25ec08789ee85f30c3c4bc42f7861e279a165c177035a0f3c5fd42bd80862e540bb82cb035906be0bb82bd035d0b2e0bb844f03310af6191832d03710aa638b82170e810a962ad882e84fb13b423984cc84e309fc54542698a6603bc479425982ba09c447d425388e211cc0fc425184fa09ca030c061142908e63b482391129092e3c287270473062452e422596ea0a5a032c037018a019203cc07903ea29b20ffc5690ac2116a0fbc35507fe0efa0f5c1eb10f2139c3d041eb89ca138c3cf41e589be17f20e2c473030106de1618b9a82cb017c09d82c303f105265c587ca828b23ac019847311a1050e00c8c2a826f059c5f341318b5e05c2089c2690495042e146822d143208fc2f685ef0bf219fc3068b6114ea129c13440ab80fa07aa010c0210e15028e44884bb0ec1024e37c83d50de10236257839080c32e6c2924025858604ea010c4bb0da1007e05e8aea802f005c1f485650ada17a400bc28304fe0a1c00f808d0042152c01280610a76005c3e580a31045005e010854b050609fc14385470ada007c046802500c2024c414801700be02d407c81011022129458f8c688147156c11580ab0145024e296829702161b6c04987b68217044c407810b0fc9044e296829701261b9c371810b8ab62e7a049c167117e25ba030c70b11361f4c428882f1012059c2998130804b0a0c13f8287003e0234010853b0a8e152c01287cb0dfe208c44387db0ab63152012c093120e00942ad81e50f61009601286ed0f6e14844214025804a1b6c4ed86f8804b059c53b8a2b07a6316a010c08d050609fc143801f0ada0184202841f004a024c48380210f961b6c3db87b10f92059c2ad8a7a8043042c37f88230042221a085c1e50ab6042c2908843104231344a981c30ec1042e37386f90ab60f4c5bb89da804b0a0c13f8287003e02342b68061080e1014085856707c6017c07c810105f603b4408802502f6044c3db8925101d044e143827f02261b6c49286e6822714b413f81130f961ec43d781670263156c1468a2a822709fc08988230fb618f2089c28302ce17040a4808303d6082415482631179042e20f870b11361f4c428882f02ce14cc115855b0d4602ae1e78ad916a100965a8856d009e0b145d18567166e15941a983b908e60b5c0124061850e09fc0308355011a02ac3d8882301320792055c0ab0a5a09fc1438061086204dc06e840106aa107c08f808d0506007c2ad85fd0cfe044c37687b70ffe18b40ff810b079e0f8c216410b8d4e211c376852d0cf21714326864316a2210c63181b70286265c4b5843d130205940854113803e02ac296827f050e156c326864300c20d5420f81130f961b6c3d383cf07a62d443e441138156047c00f8131079e0f8c2ad8953030614b4115857d0c5e193433182870226038c37c41318ab6007c13f82870156254c0c1852d0bfa19fc08f862d051608ac030843111f60d541e58b5102261bfc12c86f907a607dc53341138a5a19e42e2828718aa0f6c0a282a9010608240f540ab850e09fc0308355083e047c0468283003e1c2c44d87d310a220bc0b385330ab61a8c33c83cf0b8a2d440a1889081330f8c5a8406187920fb403040938e161f4c41788910043156c01040618ada2eec04c83cd07920f3c046801f0ace01842358c67044e0d5c0498183015603a65e688a481570a3c2fb823d1601024e046809904fe0a1c2b383cd079215b45dd806108d6319c47d815d06ae2d2405584030506024c24a8b3c812725941998253044a044c47c87590e761acc3b440618ada09fc5dd8099079a0a0c0308a8703ed0186143827f079a15b4201898d0132159c5dd8251059201845d188fb01d223ac05580930506089460781ea813315b4201828704fe0f341e482830ace07140558131054a26341f68bbb08d6319c11c801d02f602644b642a587920fb42b6827f05062d245ec81c50262100c1e682c900c20f241e7811f011a007c5d182a512ca0af41658ba511490b2e5ec83cf0bfa19fc1658997174d0b2e404882f0d62214215ec56d1746100c13f83cd00c20b240e28131054a2d245ec87d10ada2eec1e483cf08060ccc04687cf057a13dc23086550cca239215ec27f05060a5c046801f0ace2f1c5e28529057909ae146826a857b1f4c3de87cb11ce1ab2152c9f1163e303a0e2c56d08060a1c13f83cd079202342b388fb026e14ac15e8b49038a0a945dd84630f9e12bc26342bd931a11ac1f682f2854b0c0c16c8a34838b09fc5a48bd9038a0f24046801f07c60f3c5c18890838b14cc2b3827f050e23ec295856d07920f3c08f808d0506007c0e283ed1776118c41383b501de12bc37241c5875e14cc1158c55038a0964571862c84b30a3437141c58dd60db436f415982b203bc28a8267047d056629981078cf218cc4d2408d8aca19b2010c0ef1245007e2b281c5024a0be4213828702b2137c00f83131105007e2b3827f050e05640e282f9084e10c400f81070ada00840468351080d) (ReplayFast.packedGroup 6 0x9a600482690abe2d54370409387aa0024296891709a615f431789a5012505de0bb84b90f7a060c02c88d512e105de21f891709a612e40048176800303bc000444191aa1c9a21fc54d011910f65c3870c85ef12ec17b424d897609321f9c4a707e5046e25d811a871703dc1c5442d882e15d4519442389e228a21f9c4d509be21f21d9c559114d0e6e253875c85ef129c39142678976129c1d98764849b129c39f41ab88f62efa08ac5590ef5016602c84bb0229046e25383f30ec90456253877680d712e41cd405986da01642a486c306062f4c0d5823f0846045202cc36d08c601644eb86c3032613c458f8537108200cc17b82c300d62d2c1c68afe80b30db4133847d06da099c02c84e90a920c1c08a405986da099c274854900b20b0c08ac1d3169501661b684630a6e1b0c420805902c60964137405986da099c27484fd06da013c02282e708c614dc2a4844f09360164633811680b308bc126811b022a0f3c25d805884cf0db448b84630a6e1b0c506805104cd016639387610da2016439d44238a6e119442044198a960a621f9c7230d9a26c43ae41f1934e07c21f8c25911a10f6e294881d08fd0186233806087af0fd41c88b5087732d4405a82c503f10ed6205856e87670f4c3ae43ad98120e1405ac40d01690e86025815a85a310641df82d103f1045607e81148353139c0d44391859a07e21c5c12d01d50db62a6808d01521daa1abc55911450d56181813a86a712ec26a876c869712ec365432789761d6a189c27f18050c3e1cb8bb685fb094417642fb850e0ad604a841d02ad04ce43384b70ea101a65d080690569049e093821c81d30a1c099405d80ba03a20b2c05d02c9051602e8144809b017402641f980ba07e2112c05d044904a602e812880d30174034410580ba041215bc05d056d0be602e8a56858f017416342f780ba303a165c05d16dd0af602e8b408573017448142b180ba246a153c05d168d087602e821c854701743f542a180ba0a82147c05d165909be02e82a684cf017459b40fb80ba03ea12cc05d11d5094602e8b248493017417e423f80ba2ec205cc05d017100ce02e8032845b15f451b8bad01da2d9a104c2a304122eca0bbc9e50a1e2a5a09ac7f9102d04ce279809503e5044e116828d0a7e044c1244121802e15ba04eca81001500260bb800905c201745fe855910d604cc0bb800905ce1aac04e8af306821004592827a813b215c0bb840d0012156443582e702661aac5fe899f080622bc13383410de208d409082510f32027441b8085042e0884459412180ba0b9c622400982ee156443586ab17fa048460c813500ba0b8c004412182ee2ff442b823f10c60e8c1cb826f04b2287c09083e114fd096642b81330ab221ac12c8bfc82430484433426f90ce05dc206840314fe0f84090423f884e05dc206840307e629fa0bbc55910d605dc2328005047d096615c86f10f3202145d488b8847f05dc2ac886b08ca13a45ab8af282ef219c174855910d6001423584a310d104ce02e855910d61aac5fe81770a6a04cc1378253047e11941f08b51009e0b5459288f6847f09bc206823f10c605dc2ac886b0d562ff442b839707c229fc5a88a1f080e03b402786f1023e04d412285c304b109be2ac886b04de1194099817717fa1b1c4c9874a84df04cc2ac886b05d2094e275833d000a133c2358af4826705dc2ac886b17fa2d24129840d18123014099826f07c229fc2748465121e264c14d4253847e15644358b4910c605dc1748253079e150c1e442538ab221ac232885d10ae0e5c289855d04a6104437883b30c6218941a5834f0666021412cc00b0f31094e2ac886b08ca13a45ab8402847f109c20581770ae208fc1f88456847f05dc5fe823f04de2fd211fc5710ab221ac205853512a208fc27482e882ef01742ac886b0d562ff4436828f079e096441a8b51009e094c09084a710ce21a416a854702ed0966213805d051e0f3c2ac886b0d562ff415888350a7210344578c09180a2d445a4899f04b20cfc53f804f14ae13fc5dc42b188160a3c1e78bfd17ea277c09984570aea0a6a147c86d051615644358bfd0aba0b2c43187bd05ee0af442e8539081a0be4378812110ce13a4147883705262f040fe87f30562235445e8183121205041708acb175222d2147c55d147a184c14742f990c6107c2ac886b17fa14340978c19075a215a17bc2cb10c6156443582f710ba2d2442b83a3072e0f8c46642f78f7a21b45fe88ef01de1b5c37842cb90da15743de82bd10ba2be45a142bd97fa23bc07680ef17c21bc2133c05d182200ca122c05d158508fe2078ab6835f13b42b7405d80ba1b1c34a84bb0d81017602e81af04be1b0411f86bb095a1a5211fc1af0a922f5435b84b30d2906be5f1826300bb258c1f6805d023906662948527178e127a0cac267047e145428d891e82ef14dc584891a81d314e45f9804c80e711a40bb847e80830104039408d811a03a20b1c2ef05d613bc48b40e380ba010c0bb85d5035e01cc0d680a7172a038c24782c3166d038e5ca8177035a038c12f83ef1425038e02e804302ee17540d781ad00e6029c5ca82bd091a066412285490596060c0b18195162208bc17b80e30e3e1eea071c0e3102e21542ad84df12a5038e113823d0bea17dc319866b01c50bde42d84bb0e89065602e804302ee)) (q (ReplayFast.packedGroup 6 0xcee0c9819100650b2e062806c8313062438e87b5030e1e2a028c05105950b9613f82e5067609440ae43c5830602da0f4c53311e503061e2817a809301243a489d303d2111a03cc0c100f111c61f7866688df0c5c26042ef80360bba1bac9c706ea273a0e5c1cb0d7d11b610c82170e29110e0b38442803b0b5c12d801d02f607b2233c4e90859000e232800288c30144019445d8a6e0a945ce822f08ca2efa22dc5330e41116616982e504b1115e25986ce84e3020403f8c530249062623b8188825704ac07b8154813b027413841cd8bfe0734316445389ee2dea0e2c23503890a2600b8288883300bc20c445189be280a1c3c5311769094e1298b488627084c0d4412787ae0db204ec09d15660c4c1c38126889f12bc25d8714889b1c643b889d50e4d112e218863e889315d434743a188c6275a165c04b03e503f607e83a0843f0b9c16a82ca8127087c5a882c5012510fe5f98c5e85430b7c16782a0826b156c39d40a1826a012c05043b58aea0ed21ebc5df00d50aa61eb82a880fb01f4053896c87af08641eb441389661e821fcc17b08e90fd6255889687e712cc3ab43f189661de21f2c75f0966222a083c049020d0f5e109878c87ab1ce42598824879b138426e8714877f138426f879e8773135447443b38a5e2a9a1d8c55b0ab220aa0aec273053609cc0ae8278875b138426e87a0848b11cc122433b88e20cea0f6cc3d03d90e7e34586890d310e5617f83cc83971a7c0e586a486970e541a5424588e2091451084fe86770cec583439b89c2137c26e879a87230c140cc4357810a2cfa1a9c2f31796132a177c02f05dd0d2e42a839710c10c46188890486870d0c242848713d50d0e4e3848313a10c464e383111395000e00184cc848b133426780810489075e4dc895903ae270a193c9eb090e2742165c2bd07e10ade5b882b705950c3e03e8baa85f3145c1db42f780fa07ca0d3c2d7034d0a3e03e828e85db118c17641898e221c740c4878080c3118c03042a785062fba133c3dd1421081605e8204820b00a40824113819a044a084c0c50211096e4c883d6813b09fc04e41ff8a6625520f0c0551489041600e8104826b13b461f411386d22bf205bc55b12a502d659c82a6812702d41a180b716be0eb2035c059094e12ec03581130e6101ae1b6806b012614dc17c409380d6129c25d813501261dcc2ac82db03fd04d616c8754812701ac0f080930976129c03587730ab204d416d839a826b0bdc114853f0a5a0fe44cb855f172617dc07683b1138214740c1845d13ae04d423f41ff8a7e01ac0ff82d907e507fe1338a9683c307c42a3830303a611620a4c6271636020c1a7410783c22db2049c09302260bda07dc3f904b5024e07d84bb00d6024c08a84af0826016416d872f06a62e7a049c09309760e6c25d84a700b21b343b987310452156462b4093829201ac16c80fb012614b41fc84bb0eaa041c08a855f0bee27040c181ff122d041e035814905b212ec3aa80590a5a1b2439687330ab2041a12dc57508b5052602c84bb095e1d6c3b686cb0e5e0d4c07785591725046e2ba825a81f703ec03582db0ed6044e054806a81f703ec08980fb0291044e3e884bb00b2044c38d40fb823603ec29b806b05f30164361830304d20b7c0cc81ad005a0be207dc4bb095e0c9a049c09300d60b6404980fb05b601aa07dc09300d603ec0f882f681f712ec25380fb0f3a024c035852d03e20c3c1d9855f0bee1c1c354875c861f01ac04981f1094e016440241f194e22e3a089c53f1875024e035809305ae03ec1c7852d097612bc08940938a9a2d9407d84af0b8e024c25d805903e2200a07dc06b06960c3c16d839f00b2129c25d8755022a0d5c17e875d0d9a03ec398435789761c9a1a5c30f00d60f9425384af063e06e444f430f80d6016418782fd05b6046a187c06b00b21534538830f0ee90c9e193876306950c3e18185470a3e2f1c24e42fd963e0b460d68268850b0fd41c883be8333148c0cc42698a8e253a0f8c229143a1b2c077875a81271564494835680d7024c035413383e207b207dc22918a9024e14284b901261b0c168813308c62c7c17389d705aa060c07d8b3b182e09a2168c43f01261b0c16a82d108c60b9c17e42d1850a10fc23189d70306024c17084b900b20b44142843f08c6275c0c18b3b11aa0f3c0498b1f0d860ee2168c0090fde1eac3f387d709b2254a142c09314760b4414284b90126104c3de8093097200242248b9e85a312e4004809302660b8429688630de21e641878856850b12e41344147823e051a10fc0b516a1073e1f182d082ef07e402f41138e2a1db436587530ab22eda049c43f08c6024c59d84b90012275c0c180590a5a12ec395874d043e2702049cb7d09721ef40bb83cf087e024c25c8449039e016400484810a5a19342be855f0bf628dc30284bb02261fcc11489c1143a060c0768917026b15ac0ff89111641044e2a687e9106202440898134839f1ef4004852d0cf218cc4d286f0812705dc1ea8449087e024c1348285167626840e7428587aa002429685f084d301644b841cf922e134c2b08569050a0f5400483cf0a5a157c2be85f70c0a18bc47680ed02aa047c0e782690f21073e0e78911163509a62a68859012209b409a409382ee10fc02c8b3b07aa14b4049818304d2112626a84e10f2d) (q (ReplayFast.packedGroup 6 0x3944cc80dd000e10cc51c8a610b9a091c4d1404787d2001a01ac03512b2268c0a780470272001c007804f06ba01e4024805b8ce22412024c9c70866231c062816b0b9a173c2c58049137230bc0638315138a273436a836080930d744638c6b009227144e183750435013e01a89591346052c4cc80770272001c21989cb019a05ac2e685d10b1618ac02789c700b60da456e8063120a0c441658c2f00aa083c4dc81071389018e4e5804f138e0da44d18007086604e4066810f139a0c3403f404f801e013c6398904809f00d44ac89a3000e10cc09c89cb019a05ac2e8862b0b9a162c031804f059630bc4dc8055020e2f7202ac34506b201541ce404f8636272a01ac007027210cc0278905134600d44e5807506320fa44e64075817a029201ac075133205344d1804f120a02f400381390866003c4638035139a0eec194836106b601e4174816b138e11dc274847d0b9a0e9c03588fd0c920e041a1846e806b02f409c8433001e00d403c89c7062a029657782b280f30c7c5c64035806a02f4463834506b602242238599139e173c60540759346001c21982470b9a2984069404f934601d44e58007009e003c08789cd027210cc03c89c7061a0da403fc98702d600442e440798646036203ac00f021e0cac06c404f817e268a026c2b3017a2a22003c04d000e0c2c194832b063e24144e38987009e272403a812312b218741568a2302960292027c905138e273402780a6809b272c03c804d01a901e64e580070616268c06680790646271c4c38369002217240b68509053e2aec4e240118c2e16bc17a8011147101e608e804d87da001a020ca7911f9001e02689c7000e043c48280411346261c08483a31395010602689c7120a01044e5890506ba25641a889c9062e01d2020c04d0027035c4e34007809a271c4e68041120a004c1a2804f1396268c1b48315022618a4535858b000e0bd2027c35d06a2256403c89c8802701344e3831501a2003c44282c5139201e409189590c3a2ccc2e789a30272302c4e78013074a272a026c04f01a2231c54c82c305d60d14026899900fe317c0738987130a0b0c179830915a627241b28ac90b62188c262833680ff034402782c305d62a6420e8c4b01ee03440278a9905860bac01982bd00fe07944e6800f1872241418e822317ba1d143a383d30cce1d3a03fc0d1118e04140bc8c66809b03440278a9905860bac277800f118e01fc07289a3027a27341e0810f139e24140818139083a052c4ac8363006a0f0c183804d03ae0eac4708439139504f600783cf01b330e408e40d187c6034408e40d5939a10ec4d140d181a20106007804081a72b244c340d187c6199c16d80bb81521dd2053c00f06f60ea2052cac9133101e618a807585820dbc5f582b2801f003c053405586ce2722007c9a3014a241401a80d1139a01d402a800f139610ec61b85890b1a16442ca85cf0c56091c4cc8079068e036203cc055001e272c05d8089073a0d9c03c40d181a2029606a80a481a303444e389a3120a003c06989ca81b310044e440d79346034e084898681a30f0403ac9cf00ea003c4e580ad8872268a003c007186d01d605389cf00ea02b448280d503ea2712056c00f13960dac05685870c721082056c055056501d603a80a792b20344052c9c5001e14244e54075801e272c4e7836b017601d44c38057014901e605689c880ab003c4e5831b120a035428489c4803f05045298170801f036406980d7138a2564482800f038e007a007c1ad13a2035c48289a301a6256406c89c5014e231c2c5800f06160c744e6820512ee04f402a83bb141e0b0c0278491091606d40b14055920a01541ba8078827b241409e8317138d04f618e83c1139902b609e82d2807b07544e1400f801e035c08e400f83f6003c4e482f903c1003e06c89c501a625644d180d7120a06b44e8820512ee07ec19289870b12174c2ca85870b5e00d405680a7118e0b241798a27162a2f7451c80e7001e01341f183e908e226e43a287470e9e00f40ec89b1031d0be605d80d9138a035c482858700aa2e440fac1f5138508162c48595028208144e141fb938e161c2d780d7120a0154069895901b227140fd836f06ea27244c38ac905a710044cc41fb8b1601e603c89c283c30f044e741b597e601320d6c1ad138e0ddc06c89c503f6035c48280d312b200d403a80bb03c2035c48280d9038e27120d6c0d9138a07ec06b890501a6256401a8075134602ec05680a7118e0c7c1618a27035a0f044e7898706f207840f381b501ba05ec23041ad863e03644e281fb01ae24140698959006a01d44d188c7035a261c169837313920d4421383a285a70b0c05d80a703c2079c0da80dd018211820d6c0d7120a268c4e680d9138a07ec02a80d312b201d405d89cf086e0de4052407380e606b20edc1db12e6178a146c28d04110ad62a0855083cb2d9c14382b501ca01fc07482d306750736299855b09be07942af867f039908265b380ed0bfe17bc3068208832b14c40ca41cd8bee0732105c2410ca217d423c863305f1072629b84668293193c0768148830b16641a4837100f602fc4608ab902d206140e4820b14010e4639283910f0e2a943c143918ede1e1c3d04119872225fa050c3ef023100162328ad5000a0282239c213030e076c32f8a7288db11b439e82130f15) (ReplayFast.packedGroup 6 0x6ba033c3d7146e2682032c2d70125018e0c380b680b71384006405789c2232c2be40558ac207ca002cc410009013e12f80a0809b0a04095404989ce313a023c46b0489010e13083fb00d100fe1998256807b13843cc403b8a6607040c3891c807314cc1164037806e13940c6821703ba14cc2f88243028228ba01bc18d09ca1a32005c18d04561902002c00b000900d629b8984803f1dfc38d870f031a1cba00ac24b0ee221343d140138a6e108a005c465001606440c98c43068200ca006c5330019003e007896500b2098c2278221095e11b446584af00b212ec39784e10abe17dc226400f801e104c38b400f84420aa40cb8391137a098c46183ad16ca25942af80b7001e184c2f385f707aa2e1c09f81dd048608bc145814104e60a0422b8702801f1d042598848800f00441eb877d0bbe003c00381f10661003e1eb8011095622a2003c00705b20f5c2ef801106560c8c16d832d0c7e14944eb801317f6003a009c54703a5003e01f84fb0366004a003c0e304d2010c191847d000e02c44a584ff002e2ebc187815106861af2003c47d08f60b3c16d82d9000e038c13480110676003c26683ed00e20cac191806b099a2e5c0718013973a06ec454890700261eb410a84550029004e009801f068e259c243895a802b226c12b8882801f038c1918269001e2f44579400f801e18fa003c5370022038c13482db08f611f40038015065a0c8c5fd863f006a134427d8263068500d61fe84270aee15bc00b8812802b0c8c19688a900d618fc1e584d108020ff42938bf501d60e2c2bb81210349001e29b847b08fa0b6c16c80e304d20044191802701c601c431f8015021a03dc0d28007002e13441c28431043a04ca00ac323065a0f2c293863f0656038c075840109a2204c01b8015006900de1ff8a28802b01ac27d81bb002a004c1cb801f93b2121c4fc400789f6001c00f803580d622a200fc485064d00561fa8766802712ac3ab40118022150c1f583ca80230fac2a183c90646194c2b18ba30a6e150c1f58011018211ec11f8bf3022d00461f586530ac6158416d81e30bbe0b6419182df002200e4478811680230bfc151400f871a1402003c9a3002600544e580cd002227241b8807b000e25dc0078bdf130d003e4c380150026272c21c80cd001e007c4e2803514c217345264035800e05c44bb401f800e25dc06f8013002a272c21c80cd04220aea00ac00712ee007c4c3817114c2288c2e6858d002a027c0b4829f0ce2241401a8064802b004c4c3800712ee037c00a830b002227241b8807b149e079c06289c51486241201ac20d1616271200ac00712ee261c00a8905006e031403381310b0d005601a89cd065200444e4801512b20d741f483a2806b007c009800712ee10dc02d8037186e297c46b401f800e013c4bb4013806a273c1e0803b0026011c00f803d0621011e4e7803b001e0dfc56d403d8da62562009c013139d007e00389770282007a009c3c1138e00444e48007002625da01dc3c1138e00444e4800712ee0c2c009c123130e28940b84011806a004c0088958803f001c4bb801f01be261a00fc9cb008e2734024801f0076241433781d1009a00f44e2404d801e088a01dc00f18e600ea025c2c502a500ee4e58047139a012400f800712ee00ec02580f50b5216b42dd8637009a273c21a83d8809b001c4bb8401133203844d1404b93960124162804b068a01141d782eb0a0614244e889c50896057a025c9cb138e011c4e680c3000e25dc01d80890b3618ac08989a2803f0c3400f89c68093011c4e689cb000e25dc01d800f13920d1c024890500960c2c61c404b800e25dc01d89cb139a27241a38049120a003c30c8c73138d012618c804c808f272c0038977130e011c061803b068e05c45938088808f00444e440138102003c1ac8b33008e004c094898c808f0d640078b33000e0a54007835916661044007804b06b20b14178808116662e5c02384f1160a0cec15e847e808f003c1ac8b971666001c200806e8027004c1f18b58802300441908013865a0ca44e3890501ae272a008c2c5000e25dc008801f130e05c42d88a230b2a16341598905008a268c1f181df0889004600889cb06a2011c4d14011802624141f18b5912b2012416289c706d201141758345000e25dc4d18987088a00442c94049858a0e3c4e3800712ee0c2c1868311139a011410383e305d625644d18345088a165c4c3401f8616003c024801f00a901264e7830b001e012410089ca8093001c4bb836b130e02b4127401f8616003c1e089cd0632272c1a8840117ea0e9200ac987000e25dc06f8057028202fc01d807b001e23144648171003e16c45308a23086616542d585cd088a03d40798345075e011419582eb074a0afc4e781850029011e1bd800f008e241419783a6808f001c4bb80c5008e16342e78049009f04e40a082ad12b101261bd800f075210cc0b54047818a001c4bb803706f6003c033830b074d00d64e6869d000f00d40238007084e0f1a01ac047000e00d4020c42708a900d6020803518be001c0d3831f06fa003c1d34041806a001c219800f01ba261c024895901660ab44e58041147216e4315804f00ab30e4482404f806a0ab44e5800f0166011c4e680070866032418c805480830c2c191890501920154314858b00da01045ee4049930e)))) (q (q (ReplayFast.packedGroup 6 0x6244b7819c822304441d941198f96208c11c80b680870e4c00440318062073a000c0010085045e00088a4805f0004017409f8002027a00ec0010039024e000809282270004454411180020e42087c0010395042e000845c821300041a5410780020ec2082c001077d040e00082a481f700040f540f780021fc207ac001173903ce00086a081d7000434240e780021fd2072c0010f85038e000877c81c3000442840df8002220a06ec001105d034e000889a81a3000440f40ab80021b9204bc0010f050226000871680e70004440406b800222aa033c0011011019600087a880b300043e94057845e02ba023c287047a060c02a40018976011c02c873503de0f5c0c1800105b61d841e984408003016402b806700ca015c3b4872706da011c08d8001024d019602b876903de0a0c27880d080031d644ee87190da2021403281a500021d82033c76906da0724035405783de01cc02b806b03de019c14381e515aa1da420b8a9d0e4e1d640e6873a80cf1b4402b81ef00d6019c002813480cf01ac29687270e6a019c0328b4d0ec21d64077809702161cea039c04700d601cc126405783de153413187350e4e088429680670e3201dc02b407d89da2a0a036c99500f9010e40f89250f8d004e0098043083602ac1744013882e004a021c4170026010c20b80fb0236106c069806b01120e3c5b283e5114a0fc41f9877d031601b40a488ac805f00bc2ac88910a62079438584d50fa6157c2fb8b6b0d52202206cc73d09461cfa037c27f01a900b62ac806e803300b400c4069805a01a206bc02d0231035601681ae81a700b45f640d1805a0ed2066c02d085903260168172818f00b40fe40c5805a0ac2061c02d184d03060168c0c817b00b458840bb805a0922059c02d178d02c6016856e815f00b4295401f83d22e4c00f40ad944e12441c184ca815700b42ba8a0680e709a4274807281530b541738258814f12a4004406f89aa01fa032c4b905b60022023c4b9001100f65b5800e805f1df425988a4805b30cc05485350a6e0232004c0090a2202b2006c3f700590026056800904be11c40564009815a1b1c41b87bd10c6011c378803d014e1fcc114802f001a00244a48916807b137426f803d10ce079442b4047808e135426f886b04a6215a023c5330012193430681370ea100be43484ab0ea100363de800d106e15a42b5806f10ce15840df8799015600bc2b4856b00de219c2b081bf0f32085c277885709d221ac299800903b606a440c86f1025e0192017c5690ad601bc4338561037e1e64277885709d214cc00487f30ea2061c058831316061bc2006c00d09e2029a006c751005e02bc2698009008e12cc43384e90fde00343cb4047805e02b42b585690fa2304c27482e9034602b2017c75109661d440178265098615ac2b4856110ce06fc058402f8ea202ec25588150166011c278802e816713bc01740478f2a02bc3f687b9158a17cc2f284c3015a05d4429804701661bba05dc8e3015902ce1f38090816321ac3de881908e61e62057c25d015b1d4425d886c8157061c3a840a780de219a052c4df078a177a050c23504f1027e36c89250dc9006600c802b171205742948527056202d4057829a812f3104172406389c2018a03fca1d0a36067a02ec2d503f211a402e847e80f314dc21f4077953605bc3c7406d8316138c03c85190a3611e449083b6804f137c1cb802680a70e5c029827480cb085c5478ae880a306c40be82aa808f061c03b404589c2059c517402f8966219a016c5450699009e05b81ff0cb2070c285401d8f861b6404287828037001c00e801b0ac60ef447a8c5904c5007616d83df02ea02ea00dc01b09da0b743d280f9008e096c00d84ed1476005c29c827d09a20cfc00e854709fd006e00d82cd05ba005c05a8a3b07be0192012c2511459006e1ef800700361e4c14e801b004a009c36180f907be0b3416e800703f20944137852503660602013c2dd14760b5c00b80270f490096054801b07be0ce416682db0a7200b41fc401b80360c8c18182db05ba0b3429c8975004a05ec016c5430ee900961ef81f9022d006e1918303000e049c00d8025005202ac62881b10536316415788fd0d25009616b8a3b06020c0c28082dd002e009414280278ad207b2012c30305ae0b7400b8a3b024e0c8c4c6853903da15846028c5918ca06ec04b877c8037049c18083030a020c8c00381610d0e150c0dd807f0ef9001e00380270036152c29c817b132a186c1634007804e009405d800702760f8c01389fb1562050c16181f90066011408b400787c60b5c2798aed05c6005c17b801b0a960eec1e589df05862e6c29c8007056d009e00d88d105b60f8c03040258036152c29c802504e2097c12a8a4102c900962b181248037009411882331322006a012c3e3002e27d42b48050803700940194007805e009c01681f9000e28c4177801b00da0444052406d846600b4050401b804e027a003c01b004e00b41f680070c3611ec03640078aae02a40038774814b00bc00d81630831028601a8832813f14dc22c81aa8127157c50e85f70456090c39c81870f1102261dc888103ca2afa03fc1b3012d01ee1e581b7079101e60c584e304150126313804880ef084c1ab40758a5e116a038c6cb09461b32037c4b30ea101b629b88410a9605fc0194069850e) (ReplayFast.packedGroup 6 0x1c3b0400d959a22343b080058002004401440038d8e000600380590042000c00980810001000e299800f0006157c2fb800516d600640068013003609040c1801e8007009c03280a30ab201ac28980130036038c27684b3022e0074001402783a200840098533001e009c04081030125009e0e8800c80430994009801b0001004e015802f01ba038c0158005002614cc00780b70246079405180d301be04f401380a509ee01ac07e8b8f004100060078195000100ae006806501c6018c06e401d922e060c48c40058146001402c800f02560652002c00f005603840518531000a019400e80f5170e0a2c01880dd05022da2018c00500610076007800500ca00fc06e805900c6038a002c00501ba016449280ed016e060c143841114fa056c0aa808f025a007408b82bd13ad00c6071806500d611cc02c402b805600bc006402b80b200ac299813300c900ae07080f701ba0164208802b006208240734031850e10440e6402b850e0a340e680de8043156c2fe867f0afa18bc33b8625015a0684228898f037a095c1a780bf083e03c41998335084a18ec2048595023e09b4043401f81fa00741d08116800b001408b801d8966038a002c059000e00bc01080a302b2001426a806a801f135426f806b04a6037a006c00d007e024402685690ac20fa42f4400d803a01940068059000e003c08580e3003600ea00ecb6b001b019402c800d000e1384010801d01a6006c03385c1172603d4205842708060cf42028085028d0076010806701c2028c10b8914801b003402c8533003e13842be8a37003a2eb4033401f8112003400e805900760192006c0fd0ab201ac006855d003a01642a3846b015e019411a80070146038c0c384b300fe045c1688834803b001c00dc12b014500661148066801b102c0944007801a001c00c808c800f0264003800d01f20b5400d8a7d0675006e003847d001a00641ed801e800f0b84003800d14760ef40768019003a0e8c084810105aa006a00ec00707ba109c60a4007800e00742138266803b001c1ee8040800f003400e800714760f8c1de82d501f204040768577005601cc07a80591726019a015c01905da0a640308007188213a4018803301620f1c14484d1038a1004218805104f5007600c800d003a007e01a80a6803b308c0068019077a0b540808a3b01da0e8c084801b97460944081801b1752041400e80930cf2027c0728049012d006e278801703d900661ef8b4f001a0b6c3ba400d96ba0f8400f81b907c205d4006801b003e01b407c810101fe150c18283c9003202ec0fb40198a860f840ba800d0036005c00c80c300fa260c4c684f3040607ca00fc0190a860f8400f802b0531007e00c800d0a860f842a885630335006e006801b00ea065c07c810101fe00642a183e102ea001c00f86670aa204342b08563079a0f241e5819b07120b0c5a98ad101760a5c09a8a9d023623fc09089be803f150c3e6401b80360f840ba822080370f8400d810d0ccd006e00681970a86001c05988f88033316400d800d0a86065c1f081750442040416b839b01da001c2b18565059a00f4025810d169e0064060817711f2071403a80b5022a036400f828b0879012e1f08666807b0f843338571003600342a1819707c205d411080ff05ae0e6c003810d169e030447c8075026a2a7406c811912de01c2006c54307c205d400682b508c615842b28b5d00ba11fc1878968801b0b6c2a183e100f5001e006803d05ce001c07c8094800f152c1f1808b007a018402b82e11476001c02f88d1009615a405484d101d6043c4a6409587c6022c01e80610a9602bc113810b01da0b84003821f073e2874079408b85b600f6206800d007a017c07c813b058604043618145020e045c08e811706aa044c22f800705ae03ec088403d800e00f201fc03f09d20132040c0ab01de034201fc03f005e02040488281025e104403480a1184a032c1474081812a022c017808109e90256066803e81030a040978279050204bc050841700d208dc2038081019600ca045c02f09d61a0a026c12f08222e8c02680cd08221ad4202404d882200bc048806905020284065804d006501a61a08406807f003c017c12f050209dc0178013007e0584624829a807f0bec0178013082e0a040ab808b189225f401f83a710bd00fe01784170502032c00980cf04f208942938394805f00bc06f80d30172045c297812f082202542bb806901ea00fc2034095882204bc06b402f819202542bb8a3b005e01aa04ac4ed012a10740648bb30aee031c04e40b9817a033c140812f08221b5c0df8577085610a40ab808b0171035e36b82a7086210bc15c40bd947602f406d80d681fb04c408940d78a8e029a05ecb6b03ca036c098811301ae0a0407e80bd15c2066206dc131022613c448b819105fa0a041498b890541035e098811301b6035c09b413d872e034a06bc2fd03ca118c06b8afa826f0e8408940db8ac60a4c06d40258196009203fc07f0a2618d2053c0a7022504ce08180e101ee2e1a098c4ab01c5021604280de8257016407780208253109c2244085810a0192093c52f0c95048e08b818b00b100261cc800882430c7400440ad87a20022014c4bd001100660148018800713a40014031815a0d4a015c02b00610276587809c803b14cc00e88b6823b12c4004411b8472)) (q (ReplayFast.packedGroup 4 0x212a004c00f0e4e0024005877109ba0562005c0030002002c393800901de00643b48743002213c4056801f005a1d6420a877a8017000400185430e4e00240778139075e14cc3a180190ed21c640098077044201143b881151176119403c40098006000436880210e4e14cc3a180290012159400b82810e322e1c0928a9c8013000436880190e4e00243bd801b00221dc401587190122002c39d402b800200243bd80190ed21c9c01086d10052135400d80110ee214cc2be8a3700561d641cb8291070e065411d8083008e19b2015c0010e4e00e42ab873480370004001874300321da401086d100521c9c29980090ef613542af8605015a00b40768155009e047c39a826b025e1cea004c0210da200a4393800900362b540f2873b014a1d6200dc7270ee2137400d8183024d006e01080d500321da40748759072e0e1c041805480131c9c38c84e10012006c3b84009800600043a187270a6600643b4801108ca014c004875908a609d2014c0010a861a5c09a8115050204bc41f80690142032c06240278006065c00a80770442230a010c02108221b42010c0010ac6194c001872700321da43a1801f081e1d6200fc0ad008606f451f8442803b0fbc000401b802a049a00cc5110001004e001874308ee065c38c824b00ee08844618036801f) (q (ReplayFast.packedGroup 3 0x2425987ce800300140048001000612cc00540018002009c2ac855b0012003c20584b3104e01bc45140038002009c00185590ab600440048219001a12cc44a88271146245413f8705082204bc03480248003001c0048005000212cc4464001801212cc00a800900320014008805b0002225400587a304322ba44d989150516004c1af870500462d9c59880e8802b002400c8005002200040c18015031622540058219122a1c14074835f01362e4c00980ed17c10036003800c8023000400484b31006001600280088003004400e80008007000c03640018cce0002009c00318d1004612f8000801f15c4000400b8006) (ReplayFast.packedGroup 0 0x50002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19080 : (runProg 6 (evenMask 217) (s19080,get4 s19080 0) p19080).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h15 h28 h30 h46 h52 h56 h63 h64 h75 h76 h80 h84 h85 h87 h90 h98 h107 h109 h120 h127
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u45 := (R u109 Z2295 109)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u109 (R u107 Z2121 107) 109) 121)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s19080 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5493 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u7 Z1145 7),(R u109 Z2336 109),Z3591⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5748,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u126 Z1536 126),Z2613,Z3931⟩,⟨⟨(R u76 Z481 76),Z6805,(R u76 Z481 76),(R u76 Z481 76)⟩,(R u107 Z1796 107),(R (R Z2877 u87 87) u127 127),Z5043⟩,⟨⟨(R Z859 u85 85),Z7159,(R Z859 u85 85),(R Z859 u85 85)⟩,(R u71 Z2013 71),Z3335,(R Z5195 u90 90)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z5550 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z2423 u15 15) u43 43) u45 45),Z3651⟩,⟨⟨(R u7 Z306 7),Z5858,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1614,(R Z2664 u116 116),(R Z4308 u90 90)⟩,⟨⟨(R Z620 u15 15),Z6865,(R Z620 u15 15),(R Z620 u15 15)⟩,(R u98 Z1846 98),(R u121 Z2951 121),(R (R Z5082 u84 84) u90 90)⟩,⟨⟨Z935,(R Z7404 u80 80),Z935,Z935⟩,Z2074,Z3385,Z5301⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5615,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1312 u28 28),(R (R Z2478 u46 46) u64 64),Z3757⟩,⟨⟨(R u7 Z337 7),(R Z6322 u80 80),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u1 Z1672 1),(R u52 Z2690 52),(R (R Z4730 u63 63) u127 127)⟩,⟨⟨Z663,Z6896,Z663,Z663⟩,(R u109 Z1914 109),(R u121 Z3046 121),(R Z5125 u84 84)⟩,⟨⟨Z982,Z7547,Z982,Z982⟩,(R u107 Z2220 107),Z3454,(R Z5367 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5691,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u76 Z1439 76),(R u57 Z2512 57),Z3854⟩,⟨⟨(R u1 Z392 1),Z6739,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u98 Z1755 98),(R u62 (R u56 Z2787 56) 62),Z4954⟩,⟨⟨(R u71 Z751 71),(R Z6996 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u98 Z1968 98),(R u126 Z3201 126),(R (R (R Z5156 u63 63) u84 84) u127 127)⟩,⟨⟨Z1114,(R Z7736 u28 28),Z1114,Z1114⟩,(R u107 Z2271 107),Z3521,Z5429⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5508 u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1182,(R (R u109 (R Z2347 u105 105) 109) u125 125),Z3613⟩,⟨⟨Z269,Z5775,Z269,Z269⟩,(R Z1547 u90 90),Z2632,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨(R (R (R Z518 u12 12) u15 15) u43 43),Z6813,(R (R (R Z518 u12 12) u15 15) u43 43),(R (R (R Z518 u12 12) u15 15) u43 43)⟩,Z1814,(R u56 (R u52 Z2897 52) 56),(R (R Z5053 u63 63) u127 127)⟩,⟨⟨Z877,(R (R Z7250 u28 28) u75 75),Z877,Z877⟩,(R u71 Z2021 71),Z3352,Z5233⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5580 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u57 Z1239 57),(R u109 Z2429 109),Z3691⟩,⟨⟨(R u71 Z319 71),(R (R Z5868 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u56 (R u52 Z2672 52) 56),(R (R Z4510 u63 63) u127 127)⟩,⟨⟨(R u109 Z629 109),Z6877,(R u109 Z629 109),(R u109 Z629 109)⟩,(R u98 Z1855 98),(R u121 Z2962 121),(R Z5088 u84 84)⟩,⟨⟨Z943,(R Z7437 u80 80),Z943,Z943⟩,(R Z2080 u120 120),Z3412,(R (R Z5312 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5641,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1363 u28 28),Z2485,Z3763⟩,⟨⟨(R u7 Z341 7),(R Z6411 u28 28),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u65 Z1698 65),Z2746,(R Z4906 u84 84)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z6901 u75 75),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z1934,(R u121 Z3059 121),(R Z5132 u84 84)⟩,⟨⟨Z1024,(R Z7591 u28 28),Z1024,Z1024⟩,(R u107 (R (R Z2238 u75 75) u105 105) 107),Z3469,(R (R (R Z5381 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨Z164,(R (R Z5701 u63 63) u127 127),Z164,Z164⟩,(R Z1469 u30 30),(R u121 Z2542 121),Z3863⟩,⟨⟨(R u65 Z430 65),(R (R Z6754 u28 28) u75 75),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u98 Z1759 98),(R u126 Z2803 126),Z4980⟩,⟨⟨(R (R Z779 u12 12) u15 15),(R Z7037 u75 75),(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,(R u7 Z1984 7),(R u126 Z3207 126),(R (R (R Z5177 u63 63) u84 84) u127 127)⟩,⟨⟨Z1121,(R Z7751 u28 28),Z1121,Z1121⟩,(R u107 (R u76 Z2275 76) 107),Z3547,Z5444⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5522,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u56 Z1191 56),(R u126 (R u109 Z2384 109) 126),Z3618⟩,⟨⟨Z291,(R (R Z5788 u63 63) u127 127),Z291,Z291⟩,(R (R Z1578 u15 15) u63 63),Z2656,(R Z4168 u84 84)⟩,⟨⟨(R u76 Z588 76),(R Z6829 u28 28),(R u76 Z588 76),(R u76 Z588 76)⟩,Z1825,(R u57 Z2941 57),(R Z5060 u84 84)⟩,⟨⟨Z897,(R Z7294 u80 80),Z897,Z897⟩,Z2035,Z3359,Z5248⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5588,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1276 121),(R u109 (R u107 Z2440 107) 109),Z3712⟩,⟨⟨(R u71 Z326 71),Z6030,(R u71 Z326 71),(R u71 Z326 71)⟩,Z1639,(R u56 (R u52 Z2678 52) 56),(R (R Z4586 u63 63) u127 127)⟩,⟨⟨(R u109 Z638 109),Z6887,(R u109 Z638 109),(R u109 Z638 109)⟩,(R Z1869 u116 116),(R u62 (R u57 Z2971 57) 62),(R Z5097 u84 84)⟩,⟨⟨(R Z967 u84 84),(R (R Z7450 u28 28) u80 80),(R Z967 u84 84),(R Z967 u84 84)⟩,Z2140,Z3424,(R (R (R Z5339 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z5652 u63 63) u127 127),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,Z1376,Z2497,Z3783⟩,⟨⟨(R u71 Z363 71),Z6718,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u98 Z1743 98),(R (R Z2770 u85 85) u125 125),(R (R (R Z4920 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z699 u80 80),Z6925,(R Z699 u80 80),(R Z699 u80 80)⟩,(R u98 Z1951 98),(R Z3118 u116 116),(R (R (R Z5137 u63 63) u84 84) u127 127)⟩,⟨⟨Z1076,(R Z7596 u28 28),Z1076,Z1076⟩,Z2253,Z3475,(R (R (R Z5414 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z5715,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1485,(R u121 Z2550 121),Z3873⟩,⟨⟨Z460,Z6772,Z460,Z460⟩,(R u98 Z1763 98),(R u126 Z2816 126),(R (R Z5001 u63 63) u127 127)⟩,⟨⟨(R u1 Z814 1),Z7059,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u7 Z1992 7),(R u126 Z3302 126),(R (R (R Z5182 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z1126 u85 85),(R Z7760 u28 28),(R Z1126 u85 85),(R Z1126 u85 85)⟩,Z2280,Z3566,Z5452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5531 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u56 Z1200 56),(R u126 Z2391 126),Z3644⟩,⟨⟨Z295,(R (R Z5849 u63 63) u127 127),Z295,Z295⟩,(R (R Z1603 u87 87) u127 127),(R Z2660 u116 116),Z4212⟩,⟨⟨(R (R u76 (R Z595 u75 75) 76) u80 80),(R Z6843 u28 28),(R (R u76 (R Z595 u75 75) 76) u80 80),(R (R u76 (R Z595 u75 75) 76) u80 80)⟩,Z1836,(R u57 Z2946 57),(R (R (R Z5072 u63 63) u84 84) u127 127)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z7322 u28 28),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u56 Z2047 56),Z3376,(R (R Z5257 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5598,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1282 u90 90),Z2463,Z3750⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z6083,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,(R Z1655 u80 80),(R u56 (R u52 Z2683 52) 56),Z4702⟩,⟨⟨Z652,(R Z6891 u28 28),Z652,Z652⟩,(R u109 Z1902 109),(R u126 (R u121 Z2997 121) 126),(R Z5113 u84 84)⟩,⟨⟨(R u52 Z974 52),(R Z7491 u28 28),(R u52 Z974 52),(R u52 Z974 52)⟩,(R (R Z2162 u34 34) u46 46),Z3430,(R Z5358 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5668,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1393 u75 75),(R Z2505 u80 80),Z3827⟩,⟨⟨(R u71 Z370 71),Z6726,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u98 Z1750 98),(R u62 Z2780 62),(R Z4950 u90 90)⟩,⟨⟨Z703,(R Z6961 u28 28),Z703,Z703⟩,(R u98 Z1957 98),(R u62 (R u57 Z3129 57) 62),(R (R (R Z5147 u63 63) u84 84) u127 127)⟩,⟨⟨Z1088,Z7626,Z1088,Z1088⟩,(R (R Z2264 u12 12) u43 43),Z3503,Z5421⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5741,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R Z1498 u85 85) u125 125),(R Z2585 u34 34),Z3877⟩,⟨⟨(R u76 Z470 76),Z6793,(R u76 Z470 76),(R u76 Z470 76)⟩,(R Z1789 u43 43),(R u56 Z2826 56),(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R u65 Z845 65),(R Z7130 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1997 7),Z3318,(R Z5188 u84 84)⟩,⟨⟨(R u7 Z1137 7),Z7826,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u76 Z2286 76),Z3572,Z5466⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5498 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1146 7),(R (R u109 (R Z2342 u105 105) 109) u125 125),Z3595⟩,⟨⟨Z247,(R (R Z5752 u63 63) u127 127),Z247,Z247⟩,(R u126 Z1541 126),(R u52 Z2619 52),(R Z4052 u84 84)⟩,⟨⟨(R Z491 u90 90),Z6807,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u107 Z1799 107),(R u56 (R u52 Z2884 52) 56),Z5045⟩,⟨⟨Z864,(R (R Z7173 u75 75) u80 80),Z864,Z864⟩,(R u71 Z2016 71),Z3339,(R Z5206 u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5571 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z2426 u15 15) u43 43) u63 63),Z3663⟩,⟨⟨(R u7 Z316 7),(R (R Z5859 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u56 (R u52 Z2667 52) 56),(R (R Z4368 u63 63) u127 127)⟩,⟨⟨(R (R Z621 u15 15) u45 45),Z6866,(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,(R u98 Z1848 98),(R u121 Z2953 121),(R (R Z5083 u84 84) u90 90)⟩,⟨⟨Z938,(R (R Z7413 u28 28) u80 80),Z938,Z938⟩,(R Z2077 u120 120),Z3386,(R (R Z5302 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5616 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1314 u28 28) u30 30),(R (R Z2480 u46 46) u64 64),Z3759⟩,⟨⟨(R u7 Z338 7),Z6359,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u98 (R u65 Z1689 65) 98),Z2719,(R (R Z4732 u63 63) u127 127)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6897,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1920,(R u121 (R u107 Z3047 107) 121),(R (R (R Z5126 u63 63) u84 84) u127 127)⟩,⟨⟨(R u52 Z983 52),(R (R Z7568 u28 28) u85 85),(R u52 Z983 52),(R u52 Z983 52)⟩,(R u107 Z2223 107),Z3455,(R Z5371 u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z5692 u63 63) u127 127),Z141,Z141⟩,(R (R Z1442 u84 84) u90 90),(R u121 Z2535 121),Z3859⟩,⟨⟨(R u1 Z398 1),Z6741,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u98 Z1756 98),(R u62 Z2789 62),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R Z6998 u28 28),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,Z1974,(R u126 Z3202 126),(R Z5172 u84 84)⟩,⟨⟨Z1115,(R Z7737 u28 28),Z1115,Z1115⟩,(R u107 (R u76 Z2272 76) 107),Z3530,Z5433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5510,(R u1 Z13 1),(R u1 Z13 1)⟩,Z1184,(R u126 (R u109 Z2377 109) 126),Z3614⟩,⟨⟨Z287,Z5777,Z287,Z287⟩,Z1553,Z2651,(R Z4136 u84 84)⟩,⟨⟨(R (R Z519 u15 15) u43 43),Z6817,(R (R Z519 u15 15) u43 43),(R (R Z519 u15 15) u43 43)⟩,Z1818,(R (R u56 Z2902 56) u64 64),(R (R Z5056 u63 63) u127 127)⟩,⟨⟨Z879,(R (R Z7252 u28 28) u75 75),Z879,Z879⟩,(R u71 Z2022 71),Z3353,Z5241⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5582,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u57 Z1242 57),(R u109 Z2431 109),Z3696⟩,⟨⟨(R u71 Z320 71),(R (R Z5871 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1633,(R u56 (R u52 Z2673 52) 56),(R (R Z4512 u63 63) u127 127)⟩,⟨⟨Z631,(R Z6884 u75 75),Z631,Z631⟩,(R u98 Z1857 98),(R (R u121 (R Z2964 u105 105) 121) u125 125),(R Z5090 u84 84)⟩,⟨⟨Z958,(R (R Z7444 u28 28) u80 80),Z958,Z958⟩,(R Z2081 u120 120),Z3413,(R Z5315 u90 90)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z5642 u63 63) u127 127),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,(R Z1364 u28 28),Z2486,Z3778⟩,⟨⟨(R u7 Z342 7),(R Z6495 u28 28),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u65 Z1701 65),(R Z2766 u125 125),(R Z4915 u84 84)⟩,⟨⟨Z683,Z6919,Z683,Z683⟩,(R (R Z1945 u34 34) u46 46),(R u121 (R u107 Z3060 107) 121),(R Z5133 u84 84)⟩,⟨⟨Z1032,(R Z7592 u28 28),Z1032,Z1032⟩,(R u107 (R (R Z2239 u75 75) u105 105) 107),Z3470,(R (R (R Z5402 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5704 u63 63) u127 127),(R Z165 u12 12),(R Z165 u12 12)⟩,(R Z1470 u30 30),(R u121 Z2544 121),Z3864⟩,⟨⟨(R (R Z436 u75 75) u105 105),(R Z6757 u75 75),(R (R Z436 u75 75) u105 105),(R (R Z436 u75 75) u105 105)⟩,(R u98 Z1760 98),(R u126 Z2806 126),Z4989⟩,⟨⟨(R (R Z780 u12 12) u15 15),(R Z7049 u75 75),(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,(R u7 Z1986 7),(R u126 Z3208 126),(R Z5178 u84 84)⟩,⟨⟨(R Z1123 u85 85),(R Z7753 u28 28),(R Z1123 u85 85),(R Z1123 u85 85)⟩,(R u107 Z2276 107),Z3550,Z5447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5525,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u56 Z1195 56),(R u126 Z2386 126),Z3619⟩,⟨⟨Z292,Z5839,Z292,Z292⟩,Z1580,Z2657,(R Z4184 u84 84)⟩,⟨⟨(R u76 Z592 76),Z6832,(R u76 Z592 76),(R u76 Z592 76)⟩,(R u52 Z1826 52),(R u57 Z2943 57),(R Z5066 u84 84)⟩,⟨⟨Z909,(R (R Z7295 u80 80) u85 85),Z909,Z909⟩,Z2041,Z3372,Z5251⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5591,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u121 Z1277 121),Z2454,Z3713⟩,⟨⟨(R u71 Z327 71),Z6059,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1641,(R u56 (R u52 Z2679 52) 56),(R (R Z4670 u63 63) u127 127)⟩,⟨⟨(R u109 Z641 109),Z6888,(R u109 Z641 109),(R u109 Z641 109)⟩,Z1871,(R u62 (R u57 Z2972 57) 62),(R Z5098 u84 84)⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R Z7454 u80 80),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,(R (R Z2157 u34 34) u46 46),Z3425,(R Z5341 u90 90)⟩⟩,⟨⟨⟨Z88,Z5658,Z88,Z88⟩,(R Z1388 u75 75),Z2501,Z3795⟩,⟨⟨(R u71 Z364 71),Z6720,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u98 Z1744 98),Z2772,(R Z4921 u90 90)⟩,⟨⟨(R Z700 u80 80),(R (R Z6934 u80 80) u85 85),(R Z700 u80 80),(R Z700 u80 80)⟩,Z1952,(R Z3119 u116 116),(R Z5142 u84 84)⟩,⟨⟨Z1077,Z7612,Z1077,Z1077⟩,Z2254,Z3489,(R (R (R Z5417 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5716 u63 63) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,(R (R Z1495 u85 85) u125 125),(R u121 Z2551 121),Z3874⟩,⟨⟨(R Z461 u12 12),(R (R Z6783 u28 28) u80 80),(R Z461 u12 12),(R Z461 u12 12)⟩,(R u98 Z1764 98),(R u126 Z2818 126),Z5006⟩,⟨⟨(R u1 Z817 1),(R (R Z7070 u80 80) u85 85),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u7 Z1993 7),(R u126 Z3303 126),(R Z5183 u84 84)⟩,⟨⟨(R Z1127 u85 85),Z7777,(R Z1127 u85 85),(R Z1127 u85 85)⟩,(R u76 Z2281 76),Z3568,(R (R Z5453 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5541 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1203,(R u126 Z2393 126),Z3645⟩,⟨⟨Z296,(R (R Z5852 u63 63) u127 127),Z296,Z296⟩,(R (R Z1604 u87 87) u127 127),(R Z2661 u116 116),Z4232⟩,⟨⟨(R u76 (R Z596 u75 75) 76),(R Z6845 u28 28),(R u76 (R Z596 u75 75) 76),(R u76 (R Z596 u75 75) 76)⟩,(R u52 Z1837 52),(R u57 Z2947 57),(R (R Z5073 u84 84) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z7353 u28 28),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u56 Z2049 56),Z3380,Z5262⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5606,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1296,Z2472,Z3752⟩,⟨⟨Z334,Z6127,Z334,Z334⟩,(R Z1656 u80 80),(R u56 (R u52 Z2684 52) 56),(R (R Z4706 u63 63) u127 127)⟩,⟨⟨Z653,Z6892,Z653,Z653⟩,Z1903,Z3018,(R (R (R Z5114 u63 63) u84 84) u127 127)⟩,⟨⟨Z976,Z7500,Z976,Z976⟩,(R u98 Z2177 98),Z3441,(R Z5361 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5670,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u76 Z1426 76),(R Z2506 u80 80),Z3829⟩,⟨⟨(R Z386 u80 80),(R Z6733 u80 80),(R Z386 u80 80),(R Z386 u80 80)⟩,(R u98 Z1752 98),(R u62 Z2781 62),(R (R (R Z4951 u63 63) u90 90) u127 127)⟩,⟨⟨(R Z704 u80 80),Z6970,(R Z704 u80 80),(R Z704 u80 80)⟩,(R u98 Z1962 98),(R u62 (R u57 Z3131 57) 62),(R Z5151 u84 84)⟩,⟨⟨(R Z1098 u30 30),(R Z7636 u85 85),(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R (R Z2267 u12 12) u43 43),Z3505,Z5424⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5742 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R Z1499 u85 85) u125 125),(R u98 Z2596 98),Z3878⟩,⟨⟨Z473,Z6795,Z473,Z473⟩,(R Z1790 u43 43),(R (R (R Z2873 u87 87) u120 120) u127 127),Z5036⟩,⟨⟨(R u65 Z847 65),(R Z7132 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u71 Z2007 71),Z3322,(R (R (R Z5189 u63 63) u84 84) u127 127)⟩,⟨(R u7 Z1139 7),(R u76 Z2287 76),Z3574,Z5471⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5502 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z1148 7),(R (R u109 (R Z2344 u105 105) 109) u125 125),Z3596⟩,⟨⟨Z267,Z5770,Z267,Z267⟩,(R u126 Z1542 126),(R u52 Z2620 52),Z4116⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R Z6808 u28 28),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,(R u107 Z1805 107),(R u56 (R u52 Z2885 52) 56),(R (R Z5046 u63 63) u127 127)⟩,⟨⟨Z869,(R (R Z7195 u75 75) u80 80),Z869,Z869⟩,(R u71 Z2018 71),Z3341,(R (R (R Z5207 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5575,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R (R Z2427 u15 15) u43 43) u45 45) u63 63),Z3675⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z5862 u63 63) u127 127),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u52 Z2668 52),Z4416⟩,⟨⟨(R (R Z625 u15 15) u45 45),Z6869,(R (R Z625 u15 15) u45 45),(R (R Z625 u15 15) u45 45)⟩,Z1849,(R u121 Z2955 121),(R (R Z5086 u84 84) u90 90)⟩,⟨⟨Z940,(R Z7416 u80 80),Z940,Z940⟩,Z2078,Z3388,Z5308⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5636,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,Z1341,Z2481,Z3760⟩,⟨⟨(R u7 Z339 7),(R Z6409 u28 28),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u98 (R u65 Z1692 65) 98),Z2735,(R Z4904 u84 84)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z6898,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,Z1924,(R u121 Z3048 121),(R Z5128 u84 84)⟩,⟨⟨(R u52 Z986 52),(R Z7578 u28 28),(R u52 Z986 52),(R u52 Z986 52)⟩,(R u107 Z2232 107),Z3456,(R (R (R Z5372 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5696,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1447,(R u121 Z2538 121),Z3860⟩,⟨⟨(R u65 Z418 65),Z6742,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u98 Z1757 98),(R u62 Z2790 62),Z4977⟩,⟨⟨Z773,Z7017,Z773,Z773⟩,Z1977,(R u126 Z3203 126),(R Z5173 u84 84)⟩,⟨⟨Z1116,(R Z7749 u28 28),Z1116,Z1116⟩,(R u107 Z2273 107),Z3531,(R (R Z5442 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5517,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1187,(R u126 (R u109 Z2380 109) 126),Z3615⟩,⟨⟨Z289,(R (R Z5778 u63 63) u127 127),Z289,Z289⟩,Z1554,Z2652,(R Z4146 u84 84)⟩,⟨⟨(R u76 Z586 76),(R (R Z6819 u28 28) u85 85),(R u76 Z586 76),(R u76 Z586 76)⟩,Z1823,(R u57 Z2938 57),(R (R Z5057 u84 84) u90 90)⟩,⟨⟨Z882,(R (R Z7254 u28 28) u75 75),Z882,Z882⟩,(R u71 Z2023 71),Z3355,Z5245⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5583 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1248 57),(R u107 Z2434 107),Z3708⟩,⟨⟨(R u71 Z322 71),(R Z5990 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1634,(R u52 Z2675 52),Z4532⟩,⟨⟨(R u109 Z632 109),Z6885,(R u109 Z632 109),(R u109 Z632 109)⟩,(R u98 Z1859 98),(R u62 (R u57 Z2966 57) 62),(R Z5092 u84 84)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z7446 u28 28) u80 80),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,(R Z2082 u120 120),Z3420,(R Z5321 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5646 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1369,Z2488,Z3780⟩,⟨⟨(R u7 Z343 7),Z6675,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u98 Z1740 98),(R (R Z2767 u85 85) u125 125),(R Z4916 u84 84)⟩,⟨⟨Z684,(R Z6920 u85 85),Z684,Z684⟩,(R Z1948 u46 46),Z3071,(R Z5134 u84 84)⟩,⟨⟨Z1044,(R Z7593 u28 28),Z1044,Z1044⟩,(R u107 (R (R Z2241 u75 75) u105 105) 107),Z3471,(R Z5406 u90 90)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5707 u63 63) u127 127),(R Z166 u12 12),(R Z166 u12 12)⟩,(R Z1472 u30 30),(R u121 Z2547 121),Z3866⟩,⟨⟨Z440,(R Z6759 u75 75),Z440,Z440⟩,(R u98 Z1761 98),(R u126 Z2807 126),(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R (R Z783 u12 12) u15 15),Z7055,(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,(R u7 Z1987 7),(R u126 Z3209 126),(R Z5179 u84 84)⟩,⟨⟨(R Z1124 u85 85),(R Z7756 u28 28),(R Z1124 u85 85),(R Z1124 u85 85)⟩,(R u107 (R u76 Z2277 76) 107),Z3563,Z5449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5527,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1196,(R u126 Z2388 126),Z3620⟩,⟨⟨Z293,(R (R Z5842 u63 63) u127 127),Z293,Z293⟩,(R Z1600 u87 87),Z2658,(R (R (R Z4186 u63 63) u84 84) u127 127)⟩,⟨⟨(R (R u76 (R Z593 u75 75) 76) u80 80),(R Z6841 u28 28),(R (R u76 (R Z593 u75 75) 76) u80 80),(R (R u76 (R Z593 u75 75) 76) u80 80)⟩,Z1827,(R u57 Z2944 57),(R Z5067 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z7298 u80 80),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u56 Z2042 56),Z3373,Z5253⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5596,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u121 Z1279 121),Z2459,Z3715⟩,⟨⟨(R u71 Z329 71),(R Z6063 u28 28),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1643,(R u52 Z2680 52),(R (R Z4672 u63 63) u127 127)⟩,⟨⟨(R u109 Z644 109),(R Z6889 u85 85),(R u109 Z644 109),(R u109 Z644 109)⟩,Z1874,(R u126 (R u121 Z2992 121) 126),(R (R (R Z5101 u63 63) u84 84) u127 127)⟩,⟨⟨Z971,(R Z7469 u80 80),Z971,Z971⟩,(R Z2159 u46 46),Z3427,(R Z5346 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5661,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1391 u75 75),(R Z2502 u80 80),Z3805⟩,⟨⟨(R u71 Z366 71),(R Z6721 u28 28),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u98 Z1746 98),(R u62 (R u56 Z2774 56) 62),Z4931⟩,⟨⟨(R Z701 u80 80),(R Z6937 u80 80),(R Z701 u80 80),(R Z701 u80 80)⟩,(R u98 Z1955 98),Z3120,(R Z5144 u84 84)⟩,⟨⟨Z1079,Z7613,Z1079,Z1079⟩,Z2256,Z3498,Z5418⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5736,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R Z1496 u125 125),Z2556,Z3875⟩,⟨⟨(R Z462 u12 12),(R Z6786 u80 80),(R Z462 u12 12),(R Z462 u12 12)⟩,(R Z1787 u43 43),(R Z2821 u120 120),Z5010⟩,⟨⟨(R u1 Z823 1),(R Z7073 u80 80),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1995 7),(R u126 Z3306 126),(R Z5185 u84 84)⟩,⟨⟨(R u7 Z1132 7),Z7822,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u76 Z2283 76),Z3569,Z5462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5544,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1222,(R u126 Z2394 126),Z3647⟩,⟨⟨Z298,Z5855,Z298,Z298⟩,(R (R Z1605 u87 87) u127 127),(R Z2662 u116 116),Z4240⟩,⟨⟨(R (R u76 (R Z597 u75 75) 76) u80 80),Z6849,(R (R u76 (R Z597 u75 75) 76) u80 80),(R (R u76 (R Z597 u75 75) 76) u80 80)⟩,(R u52 Z1838 52),(R u57 Z2948 57),(R (R Z5075 u84 84) u90 90)⟩,⟨⟨Z922,(R Z7359 u28 28),Z922,Z922⟩,Z2052,Z3382,Z5264⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5607 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1310 u28 28) u30 30),(R (R Z2475 u46 46) u64 64),Z3754⟩,⟨⟨(R u7 Z335 7),(R (R Z6311 u28 28) u80 80),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1658 u80 80),(R u56 (R u52 Z2685 52) 56),(R (R Z4708 u63 63) u127 127)⟩,⟨⟨Z654,Z6894,Z654,Z654⟩,(R u109 Z1905 109),(R u57 Z3020 57),(R Z5121 u84 84)⟩,⟨⟨(R u52 Z977 52),(R Z7512 u28 28),(R u52 Z977 52),(R u52 Z977 52)⟩,(R u98 Z2180 98),Z3443,(R (R (R Z5362 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5671 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1427,Z2507,Z3830⟩,⟨⟨Z387,Z6735,Z387,Z387⟩,(R u98 Z1753 98),(R u62 (R u56 Z2783 56) 62),Z4952⟩,⟨⟨(R u71 Z745 71),(R Z6992 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u98 Z1963 98),(R u62 Z3181 62),(R Z5152 u84 84)⟩,⟨⟨(R Z1102 u30 30),(R Z7668 u85 85),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u107 Z2269 107),Z3517,Z5425⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5743,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u126 Z1530 126),(R u98 Z2605 98),Z3879⟩,⟨⟨(R u76 Z477 76),(R Z6796 u28 28),(R u76 Z477 76),(R u76 Z477 76)⟩,(R Z1791 u43 43),(R (R (R Z2875 u87 87) u120 120) u127 127),Z5038⟩,⟨⟨(R u65 Z851 65),Z7153,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u71 Z2010 71),Z3323,(R (R (R Z5192 u63 63) u84 84) u127 127)⟩,⟨(R u7 Z1141 7),(R u109 Z2323 109),Z3579,(R (R Z5472 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5505 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u7 Z1149 7),(R (R u109 (R Z2346 u105 105) 109) u125 125),Z3611⟩,⟨⟨Z268,(R (R Z5773 u63 63) u127 127),Z268,Z268⟩,(R u126 Z1546 126),(R u52 Z2623 52),(R Z4124 u84 84)⟩,⟨⟨(R (R (R Z515 u12 12) u15 15) u43 43),Z6811,(R (R (R Z515 u12 12) u15 15) u43 43),(R (R (R Z515 u12 12) u15 15) u43 43)⟩,(R u107 Z1808 107),(R u56 Z2894 56),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨Z875,(R (R Z7217 u28 28) u75 75),Z875,Z875⟩,(R u71 Z2019 71),Z3351,Z5216⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5576 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1235,(R u109 (R u107 Z2428 107) 109),Z3677⟩,⟨⟨(R u71 Z318 71),(R (R Z5865 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,(R (R Z1630 u30 30) u64 64),(R u56 (R u52 Z2671 52) 56),(R (R Z4467 u63 63) u127 127)⟩,⟨⟨Z628,Z6874,Z628,Z628⟩,Z1851,(R u121 Z2957 121),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127)⟩,⟨⟨Z942,(R (R Z7427 u80 80) u85 85),Z942,Z942⟩,(R Z2079 u120 120),Z3390,(R (R Z5309 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5637 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1358,Z2482,Z3762⟩,⟨⟨(R u7 Z340 7),(R Z6410 u28 28),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u98 (R u65 Z1695 65) 98),Z2740,(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6900,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1928,(R u121 (R u107 Z3058 107) 121),(R Z5131 u84 84)⟩,⟨⟨(R u52 Z989 52),(R Z7590 u28 28),(R u52 Z989 52),(R u52 Z989 52)⟩,(R u107 (R (R Z2237 u75 75) u105 105) 107),Z3458,(R Z5380 u90 90)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5697 u63 63) u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,Z1461,(R u121 Z2541 121),Z3861⟩,⟨⟨(R u65 Z421 65),Z6743,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u98 Z1758 98),(R u62 Z2792 62),(R (R Z4978 u63 63) u127 127)⟩,⟨⟨Z774,Z7021,Z774,Z774⟩,(R u7 Z1981 7),(R u126 Z3206 126),(R Z5176 u84 84)⟩,⟨⟨Z1118,(R Z7750 u28 28),Z1118,Z1118⟩,(R u107 Z2274 107),Z3534,Z5443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5520 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u56 Z1189 56),(R u126 (R u109 Z2382 109) 126),Z3616⟩,⟨⟨Z290,(R (R Z5785 u63 63) u127 127),Z290,Z290⟩,(R Z1574 u15 15),Z2655,(R Z4162 u84 84)⟩,⟨⟨(R u76 Z587 76),(R Z6822 u85 85),(R u76 Z587 76),(R u76 Z587 76)⟩,(R u52 Z1824 52),(R u57 Z2940 57),(R Z5058 u84 84)⟩,⟨⟨Z885,(R Z7273 u75 75),Z885,Z885⟩,Z2030,Z3357,(R (R Z5246 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5586 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1274 121),(R u109 (R u107 Z2438 107) 109),Z3710⟩,⟨⟨(R u71 Z324 71),Z6002,(R u71 Z324 71),(R u71 Z324 71)⟩,Z1637,(R u56 (R u52 Z2677 52) 56),Z4540⟩,⟨⟨(R u109 Z635 109),(R Z6886 u80 80),(R u109 Z635 109),(R u109 Z635 109)⟩,Z1862,(R u62 (R u57 Z2970 57) 62),(R Z5096 u84 84)⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z7448 u28 28) u80 80),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,Z2136,Z3422,(R (R (R Z5326 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z5649 u63 63) u127 127),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,Z1372,Z2491,Z3782⟩,⟨⟨(R u71 Z361 71),Z6713,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u98 Z1741 98),(R (R Z2769 u85 85) u125 125),(R Z4919 u84 84)⟩,⟨⟨Z695,Z6923,Z695,Z695⟩,(R (R Z1950 u34 34) u46 46),(R (R Z3094 u28 28) u64 64),(R Z5136 u84 84)⟩,⟨⟨Z1046,(R Z7594 u28 28),Z1046,Z1046⟩,Z2242,Z3472,(R (R (R Z5407 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z5711,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1476,(R u121 Z2548 121),Z3868⟩,⟨⟨Z459,(R Z6769 u28 28),Z459,Z459⟩,(R u98 Z1762 98),(R u126 Z2815 126),Z4997⟩,⟨⟨Z811,(R Z7056 u85 85),Z811,Z811⟩,(R u7 Z1990 7),(R u126 (R Z3210 u125 125) 126),(R Z5181 u84 84)⟩,⟨⟨(R Z1125 u85 85),(R Z7759 u28 28),(R Z1125 u85 85),(R Z1125 u85 85)⟩,(R u107 (R u76 Z2278 76) 107),Z3564,Z5450⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5530,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u56 Z1197 56),(R u126 Z2390 126),Z3642⟩,⟨⟨Z294,Z5845,Z294,Z294⟩,(R (R Z1601 u87 87) u127 127),Z2659,(R (R (R Z4188 u63 63) u84 84) u127 127)⟩,⟨⟨(R (R u76 (R Z594 u75 75) 76) u80 80),(R Z6842 u28 28),(R (R u76 (R Z594 u75 75) 76) u80 80),(R (R u76 (R Z594 u75 75) 76) u80 80)⟩,(R u52 Z1828 52),(R u57 Z2945 57),(R Z5071 u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z7300 u80 80),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u56 Z2044 56),Z3375,Z5254⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5597 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u121 Z1280 121),Z2461,Z3732⟩,⟨⟨(R u71 Z331 71),Z6081,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1650,(R u52 Z2681 52),(R (R Z4690 u63 63) u127 127)⟩,⟨⟨Z646,Z6890,Z646,Z646⟩,(R Z1895 u45 45),(R u126 (R u121 Z2996 121) 126),(R Z5108 u84 84)⟩,⟨⟨Z973,Z7490,Z973,Z973⟩,(R (R Z2161 u34 34) u46 46),Z3428,(R (R (R Z5351 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5662 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1392 u75 75),(R Z2503 u80 80),Z3823⟩,⟨⟨(R u71 Z367 71),Z6724,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u98 Z1749 98),(R u62 Z2777 62),(R Z4946 u90 90)⟩,⟨⟨(R Z702 u80 80),(R Z6939 u80 80),(R Z702 u80 80),(R Z702 u80 80)⟩,(R u98 Z1956 98),(R Z3121 u116 116),(R Z5146 u84 84)⟩,⟨⟨Z1082,Z7622,Z1082,Z1082⟩,Z2259,Z3501,Z5419⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5737 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R Z1497 u85 85) u125 125),Z2560,Z3876⟩,⟨⟨(R u76 Z467 76),(R Z6788 u80 80),(R u76 Z467 76),(R u76 Z467 76)⟩,Z1788,Z2825,(R (R Z5011 u63 63) u127 127)⟩,⟨⟨(R u65 Z840 65),(R Z7097 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1996 7),(R (R Z3315 u120 120) u127 127),(R (R (R Z5186 u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z1135 7),Z7823,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u76 Z2284 76),Z3570,(R (R Z5463 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5549,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1229 u84 84) u87 87),Z2401,Z3649⟩,⟨⟨(R u7 Z305 7),(R (R Z5856 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1606,(R Z2663 u116 116),Z4248⟩,⟨⟨Z599,Z6864,Z599,Z599⟩,(R u98 Z1845 98),(R u121 Z2949 121),(R (R Z5076 u84 84) u90 90)⟩,⟨⟨Z924,Z7378,Z924,Z924⟩,Z2067,Z3384,Z5266⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5610,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1311 u28 28) u30 30),(R (R Z2477 u46 46) u64 64),Z3756⟩,⟨⟨(R u7 Z336 7),(R Z6315 u80 80),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1659,(R u52 Z2686 52),Z4716⟩,⟨⟨Z657,Z6895,Z657,Z657⟩,(R u109 Z1911 109),(R u57 Z3022 57),(R Z5122 u84 84)⟩,⟨⟨(R u52 Z980 52),Z7535,(R u52 Z980 52),(R u52 Z980 52)⟩,(R Z2185 u105 105),Z3445,(R Z5366 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5689,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u76 Z1430 76),(R u57 Z2509 57),Z3833⟩,⟨⟨(R u1 Z389 1),Z6737,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u98 Z1754 98),(R u62 (R u56 Z2786 56) 62),Z4953⟩,⟨⟨(R u71 Z746 71),(R Z6994 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1966,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z5155 u84 84)⟩,⟨⟨Z1113,Z7713,Z1113,Z1113⟩,(R u107 Z2270 107),Z3519,Z5427⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5746 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u126 Z1535 126),(R Z2608 u116 116),Z3881⟩,⟨⟨(R u76 Z479 76),Z6797,(R u76 Z479 76),(R u76 Z479 76)⟩,(R u107 Z1793 107),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R Z5041 u63 63) u127 127)⟩,⟨⟨(R u65 Z853 65),Z7155,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u71 Z2012 71),Z3326,(R Z5193 u90 90)⟩,⟨(R u7 Z1143 7),(R u109 Z2325 109),Z3589,Z5492⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19080 ok19080)
