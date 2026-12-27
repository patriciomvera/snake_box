import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s32555 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080958476085461003) (lf 57349) (lf 57349)) (node (lf 10537345169) (lf 9150503893848021368884) (lf 10537345169) (lf 10537345169)) (node (lf 125908377247941) (lf 134704134553680) (lf 125908377247941) (lf 125908377247941)) (lf 131407143526599)) (node (node (lf 221195) (lf 1117012562409111563) (lf 221195) (lf 221195)) (node (lf 12416589989) (lf 136354072559706) (lf 12416589989) (lf 12416589989)) (node (lf 8117504253868195217548) (lf 666609717644263436) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 62129789599792)) (node (node (lf 1812127763) (lf 8043735262827291246616) (lf 1812127763) (lf 1812127763)) (node (lf 16040452267) (lf 1035940072937799756) (lf 16040452267) (lf 16040452267)) (node (lf 48933972369429) (lf 7674728321559367811092) (lf 48933972369429) (lf 48933972369429)) (lf 69826907979838)) (node (node (lf 12416393367) (lf 9150666010240467468316) (lf 12416393367) (lf 12416393367)) (node (lf 105015911276699) (lf 1103478675124649996) (lf 105015911276699) (lf 105015911276699)) (node (lf 8265136760400524181660) (lf 101166881767472) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3178801))) (node (node (node (lf 1597573) (lf 13691314252) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 8486529193584326639668) (lf 1335331) (lf 1335331)) (node (lf 15503777987) (lf 134703731114058) (lf 15503777987) (lf 15503777987)) (lf 66528037642341)) (node (node (lf 112711552835717) (lf 85772107743256) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745468587) (lf 16644030584) (lf 11745468587) (lf 11745468587)) (node (lf 14027448523) (lf 765688908372852748) (lf 14027448523) (lf 14027448523)) (lf 974899)) (node (node (lf 46732801155093) (lf 9150620972045170425880) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607919) (lf 9150666041026793046100) (lf 132504104607919) (lf 132504104607919)) (node (lf 14161600663) (lf 936849887629803542) (lf 14161600663) (lf 14161600663)) (lf 3178761)) (node (node (lf 120409073885339) (lf 125355869110316) (lf 120409073885339) (lf 120409073885339)) (node (lf 105565935583390) (lf 1103492969312894996) (lf 105565935583390) (lf 105565935583390)) (node (lf 1008928926708908190) (lf 909834889216999492) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3342663))) (node (node (node (lf 4630683653) (lf 864793387331960843) (lf 4630683653) (lf 4630683653)) (node (lf 55528894341157) (lf 126456320278586) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893214411) (lf 7674512142180183867400) (lf 13893214411) (lf 13893214411)) (lf 130857051963562)) (node (node (lf 81605370723245044590002182) (lf 774702707247513624) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741830492172) (lf 8265096213702441074752) (lf 24741830492172) (lf 24741830492172)) (node (lf 12396716473473078771728) (lf 8191264172823892541452) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 2040053)) (node (node (lf 117110136316053) (lf 102265050841116) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170915) (lf 9150621011627589025888) (lf 12148170915) (lf 12148170915)) (node (lf 1549291054346960920) (lf 828753601907441700) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 3293455)) (node (node (lf 10537361557) (lf 8412724198492798189612) (lf 10537361557) (lf 10537361557)) (node (lf 1597507) (lf 1103490771363348516) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 104460584681534) (lf 6913040483) (lf 6913040483)) (lf 3244383))) (node (node (node (lf 1122439) (lf 105561572507659) (lf 1122439) (lf 1122439)) (node (lf 125906229436549) (lf 125358016593996) (lf 125906229436549) (lf 125906229436549)) (node (lf 43985633050636) (lf 74773770731528) (lf 43985633050636) (lf 43985633050636)) (lf 13503584177088541343790)) (node (node (lf 3288473609) (lf 125354526933016) (lf 3288473609) (lf 3288473609)) (node (lf 3288719403) (lf 8265096220299510841420) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 7674593213570546450452) (lf 1728595) (lf 1728595)) (lf 8121024600)) (node (node (lf 1252017190627065862) (lf 8043735265026314502172) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1098979476296204436) (lf 1103472077786349576) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 120410684874907) (lf 101166210678822) (lf 120410684874907) (lf 120410684874907)) (lf 3244315)) (node (node (lf 1302683) (lf 131953475846196) (lf 1302683) (lf 1302683)) (node (lf 11953868503918561476612) (lf 134701583630378) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 57181383196708) (lf 954846692946640920)))) (node (node (node (node (lf 548869) (lf 12080021515) (lf 548869) (lf 548869)) (node (lf 15100780689) (lf 8412670159695316156468) (lf 15100780689) (lf 15100780689)) (node (lf 8412670172895966150788) (lf 1103489673596534846) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 135805726941351)) (node (node (lf 42334217805837) (lf 1117015860944044043) (lf 42334217805837) (lf 42334217805837)) (node (lf 828759099600830600) (lf 131956428636256) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8707854109071898083468) (lf 675616915825278988) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 141303419363505)) (node (node (lf 14161191059) (lf 9150539907251877609496) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 8412724220483030745172) (lf 1450033) (lf 1450033)) (node (lf 48384216547348) (lf 8191291198819703324692) (lf 48384216547348) (lf 48384216547348)) (lf 17249018049)) (node (node (lf 828746454143238280) (lf 7527082324569524437036) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 104466155454618) (lf 1103496267310956556) (lf 104466155454618) (lf 104466155454618)) (node (lf 69825498701903) (lf 891809489148756016) (lf 69825498701903) (lf 69825498701903)) (lf 3326257))) (node (node (node (lf 1335443) (lf 15033491552) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 8855473082258443518004) (lf 11208532131) (lf 11208532131)) (node (lf 14027382921) (lf 134704133898320) (lf 14027382921) (lf 14027382921)) (lf 16040960203)) (node (node (lf 918828891648401540) (lf 8412417942723020161048) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 102816082649251) (lf 8412580091001303466042) (lf 102816082649251) (lf 102816082649251)) (node (lf 13893198023) (lf 936849886958714892) (lf 13893198023) (lf 13893198023)) (lf 64877763379250)) (node (node (lf 83418980840614172431630340) (lf 1116976278928293912) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106114751766673) (lf 8486511200076538052698) (lf 106114751766673) (lf 106114751766673)) (node (lf 16577519767) (lf 891795195497594902) (lf 16577519767) (lf 16577519767)) (lf 3293449)) (node (node (lf 120409073868947) (lf 11543756844) (lf 120409073868947) (lf 120409073868947)) (node (lf 1581121) (lf 1103512760522489876) (lf 1581121) (lf 1581121)) (node (lf 6510329944) (lf 936859785516154954) (lf 6510329944) (lf 6510329944)) (lf 3342667))) (node (node (node (lf 11074084997) (lf 1116994970222805003) (lf 11074084997) (lf 11074084997)) (node (lf 11611185315) (lf 112163071557696) (lf 11611185315) (lf 11611185315)) (node (lf 13893198019) (lf 828753600028393480) (lf 13893198019) (lf 13893198019)) (lf 1941677)) (node (node (lf 1695889) (lf 8264952076524132401176) (lf 1695889) (lf 1695889)) (node (lf 95119232770189) (lf 8265123235300205346880) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174948559) (lf 828744804740546580) (lf 16174948559) (lf 16174948559)) (lf 2023543)) (node (node (lf 117110136283269) (lf 119857237147676) (lf 117110136283269) (lf 117110136283269)) (node (lf 837768498751226002) (lf 1117015861346893920) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1794139) (lf 891802892078989348) (lf 1794139) (lf 1794139)) (lf 3227925)) (node (node (lf 10537312397) (lf 1026915281496997932) (lf 10537312397) (lf 10537312397)) (node (lf 13356277955) (lf 134701181108260) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 936857580050448454) (lf 15369789603) (lf 15369789603)) (lf 3228009))) (node (node (node (lf 1122313) (lf 1117004865827602443) (lf 1122313) (lf 1122313)) (node (lf 1324114368157466630) (lf 13691240524) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 114912724082829) (lf 6051198665889813790732) (lf 114912724082829) (lf 114912724082829)) (lf 16175194287)) (node (node (lf 1187981) (lf 10201579544) (lf 1187981) (lf 1187981)) (node (lf 3154468903) (lf 954875279644983372) (lf 3154468903) (lf 3154468903)) (node (lf 6107586579) (lf 891813891221798932) (lf 6107586579) (lf 6107586579)) (lf 136905708437688)) (node (node (lf 711652314142883974) (lf 9150539909450900865052) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16711622837) (lf 134702523547656) (lf 16711622837) (lf 16711622837)) (node (lf 990912328639266970) (lf 936849888971980842) (lf 990912328639266970) (lf 990912328639266970)) (lf 3195173)) (node (node (lf 10671579287) (lf 8412553066105004310580) (lf 10671579287) (lf 10671579287)) (node (lf 13758931139) (lf 1103489672657010736) (lf 13758931139) (lf 13758931139)) (lf 1099008066820260004) (lf 1080947482513244184)))) (node (node (node (node (lf 548875) (lf 981883680853491723) (lf 548875) (lf 548875)) (node (lf 15101075609) (lf 954862085505450036) (lf 15101075609) (lf 15101075609)) (node (lf 1468229558381068294) (lf 1103512763341062206) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 1108016365720846502)) (node (node (lf 81000834017453136398098442) (lf 1117018060974129252) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 101166882275464) (lf 131956697071716) (lf 101166882275464) (lf 101166882275464)) (node (lf 6376005711) (lf 8191048000041778364428) (lf 6376005711) (lf 6376005711)) (lf 1153054011731837136)) (node (node (lf 12013756563) (lf 8486511163792654336024) (lf 12013756563) (lf 12013756563)) (node (lf 11216124826914795126800) (lf 1008922873220038740) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121510330671253) (lf 738672808166719510) (lf 121510330671253) (lf 121510330671253)) (lf 1157561459784024256)) (node (node (lf 85232590831888008332066826) (lf 9150395803058917769260) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 1103472078591655956) (lf 1564735) (lf 1564735)) (node (lf 12913288357382577569822) (lf 1071953475720118320) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3195205))) (node (node (node (lf 1089541) (lf 15436144742) (lf 1089541) (lf 1089541)) (node (lf 11476983971) (lf 1080962875072053300) (lf 11476983971) (lf 11476983971)) (node (lf 114362498449544) (lf 134705073422430) (lf 114362498449544) (lf 114362498449544)) (lf 16040878283)) (node (node (lf 139271) (lf 702645113209454616) (lf 139271) (lf 139271)) (node (lf 837765199746654370) (lf 8412670162993851039802) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 16040714439) (lf 7453340366678639755276) (lf 16040714439) (lf 16040714439)) (lf 2007219)) (node (node (lf 99516339626131) (lf 98966515908636) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174817457) (lf 9150612001129799385178) (lf 16174817457) (lf 16174817457)) (node (lf 135254024700054) (lf 1071939182068957206) (lf 135254024700054) (lf 135254024700054)) (lf 3244301)) (node (node (lf 981886983818403986) (lf 9150503889449974857772) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953575609) (lf 134702523695130) (lf 12953575609) (lf 12953575609)) (node (lf 15101321437) (lf 1071971072872398928) (lf 15101321437) (lf 15101321437)) (lf 3293521))) (node (node (node (lf 13221601413) (lf 981890277923356683) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436579) (lf 125357211287616) (lf 125906229436579) (lf 125906229436579)) (node (lf 1679437) (lf 792708308187611144) (lf 1679437) (lf 1679437)) (lf 15906676941)) (node (node (lf 1433759) (lf 9150395792063801491480) (lf 1433759) (lf 1433759)) (node (lf 130304007577741) (lf 9150593972437638709312) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027432081) (lf 675621314945531924) (lf 14027432081) (lf 14027432081)) (lf 16712130791)) (node (node (lf 7822230218758660702340) (lf 131951865233436) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557064724) (lf 1080989263351119972) (lf 3557064724) (lf 3557064724)) (node (lf 51683154018330) (lf 828759099599880230) (lf 51683154018330) (lf 51683154018330)) (lf 3162391)) (node (node (lf 990878240020267148) (lf 102266661453876) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13624729795) (lf 1103486373450989606) (lf 13624729795) (lf 13624729795)) (node (lf 1859779) (lf 1071967769371279434) (lf 1859779) (lf 1859779)) (lf 3285391))) (node (node (node (lf 1188963496369373188) (lf 1026937269984591883) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15503581351) (lf 126458065109076) (lf 15503581351) (lf 15503581351)) (node (lf 121510062301381) (lf 828743704692031500) (lf 121510062301381) (lf 121510062301381)) (lf 1080995317645164718)) (node (node (lf 11879456905) (lf 8265006119719660945432) (lf 11879456905) (lf 11879456905)) (node (lf 7449468967) (lf 9150593979034708475980) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 999900282278887444) (lf 14295916691) (lf 14295916691)) (lf 2105565)) (node (node (lf 48929945346057) (lf 1008892086894460956) (lf 48929945346057) (lf 48929945346057)) (node (lf 1116998273120764056) (lf 1103496267042521096) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 14832853197) (lf 855777393594843178) (lf 14832853197) (lf 14832853197)) (lf 3227943)) (node (node (lf 14966579351) (lf 8043645206227906461748) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311491) (lf 134701986283568) (lf 125907840311491) (lf 125907840311491)) (lf 1892455) (lf 1116978477548142603)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98964502642699) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008911880251736216) (lf 8486511179185817124916) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 1630403) (lf 1103512763743715396) (lf 1630403) (lf 1630403)) (lf 9076870067985174806694)) (node (node (lf 112710479126669) (lf 1117024657037197323) (lf 112710479126669) (lf 112710479126669)) (node (lf 10994466657705893576714) (lf 136354877866086) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449731147) (lf 828753600296828940) (lf 7449731147) (lf 7449731147)) (lf 1153054011731607728)) (node (node (lf 29138736029715) (lf 8855464059666025971736) (lf 29138736029715) (lf 29138736029715)) (node (lf 106114751783085) (lf 1026937271729553492) (lf 106114751783085) (lf 106114751783085)) (node (lf 9003002017000365523092) (lf 7010555464011580047382) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3252619)) (node (node (lf 102815008792731) (lf 112161729380396) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691405487) (lf 134702523645972) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101321423) (lf 104465953390654) (lf 15101321423) (lf 15101321423)) (lf 3211591))) (node (node (node (lf 4630585349) (lf 16644104312) (lf 4630585349) (lf 4630585349)) (node (lf 15235113123) (lf 116560715481146) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 7010393326728413020168) (lf 1663051) (lf 1663051)) (lf 130857723248842)) (node (node (lf 647179) (lf 8412490000317058220056) (lf 647179) (lf 647179)) (node (lf 24741897609229) (lf 1026922978078392378) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192783) (lf 7453376395475658784780) (lf 62128917192783) (lf 62128917192783)) (lf 1859795)) (node (node (lf 99516339658901) (lf 8486313007608072929308) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466419) (lf 8855464099248444571744) (lf 1466419) (lf 1466419)) (node (lf 53332287332377) (lf 7674701303260138422298) (lf 53332287332377) (lf 53332287332377)) (lf 3162383)) (node (node (lf 1946370068) (lf 9150539918246993887276) (lf 1946370068) (lf 1946370068)) (node (lf 12953526449) (lf 1103475378200330276) (lf 12953526449) (lf 12953526449)) (node (lf 15101305041) (lf 891817185730150462) (lf 15101305041) (lf 15101305041)) (lf 3277145))) (node (node (node (lf 73735) (lf 1080969472745799744) (lf 73735) (lf 73735)) (node (lf 12148056197) (lf 12885934144) (lf 12148056197) (lf 12148056197)) (node (lf 44535388872717) (lf 7674701293364533772296) (lf 44535388872717) (lf 44535388872717)) (lf 69826572574823)) (node (node (lf 1187857) (lf 112160387203096) (lf 1187857) (lf 1187857)) (node (lf 1062946280693907596) (lf 1026926276613275712) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15101206673) (lf 7010501419716539875348) (lf 15101206673) (lf 15101206673)) (lf 66528440295513)) (node (node (lf 10256524826167014998022) (lf 8043645193033766928412) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1098979476296319140) (lf 1117019159881777254) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 121510733373595) (lf 909828290939273254) (lf 121510733373595) (lf 121510733373595)) (lf 3293463)) (node (node (lf 6375596059) (lf 119858847760436) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 134701315325990) (lf 15235375299) (lf 15235375299)) (lf 57731139018789) (lf 3187075))) (node (node (node (lf 10268844169) (lf 116556688949259) (lf 10268844169) (lf 10268844169)) (node (lf 11208532105) (lf 123159932829786) (lf 11208532105) (lf 11208532105)) (node (lf 130306155323533) (lf 7453151215494289850380) (lf 130306155323533) (lf 130306155323533)) (lf 62129856716849)) (node (node (lf 14027202705) (lf 8412634115505134338072) (lf 14027202705) (lf 14027202705)) (node (lf 12819243183) (lf 9150611993433217990732) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 8191210134026410508308) (lf 14698569923) (lf 14698569923)) (lf 140753864851676)) (node (node (lf 10268893333) (lf 1026906485403975708) (lf 10268893333) (lf 10268893333)) (node (lf 34088820293658) (lf 1103463281961631756) (lf 34088820293658) (lf 34088820293658)) (node (lf 15101304989) (lf 1071950177185234986) (lf 15101304989) (lf 15101304989)) (lf 3162411)) (node (node (lf 15100797085) (lf 864790092957876276) (lf 15100797085) (lf 15100797085)) (node (lf 13758931077) (lf 134702926594110) (lf 13758931077) (lf 13758931077)) (lf 65427989127239) (lf 954857684640038923))))) (node (node (node (node (node (lf 90117) (lf 1116987274648551468) (lf 90117) (lf 90117)) (node (lf 12953297049) (lf 918833288486420532) (lf 12953297049) (lf 12953297049)) (node (lf 117111747289221) (lf 16443179096) (lf 117111747289221) (lf 117111747289221)) (lf 131407143526567)) (node (node (lf 352267) (lf 119855223881739) (lf 352267) (lf 352267)) (node (lf 11879620745) (lf 14630764634) (lf 11879620745) (lf 11879620745)) (node (lf 8707800064226900869260) (lf 8781316788803793485836) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 62129386946608)) (node (node (lf 10134659219) (lf 8412670144302153367576) (lf 10134659219) (lf 10134659219)) (node (lf 12819226791) (lf 9150666036628746534988) (lf 12819226791) (lf 12819226791)) (node (lf 46734814781461) (lf 7674737328758622568468) (lf 46734814781461) (lf 46734814781461)) (lf 69826371108926)) (node (node (lf 10268876937) (lf 1080949680932519964) (lf 10268876937) (lf 10268876937)) (node (lf 105015911211163) (lf 134702523580428) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 1071957878195994672) (lf 1826911) (lf 1826911)) (lf 3211569))) (node (node (node (lf 1204359) (lf 14228185172) (lf 1204359) (lf 1204359)) (node (lf 2617548835) (lf 8855464075059188760628) (lf 2617548835) (lf 2617548835)) (node (lf 15503843527) (lf 134703731245130) (lf 15503843527) (lf 15503843527)) (lf 1621357445551800420)) (node (node (lf 112711552966797) (lf 7822122132363240767512) (lf 112711552966797) (lf 112711552966797)) (node (lf 102815948431523) (lf 7822284280641524072506) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448519) (lf 855785093665898508) (lf 14027448519) (lf 14027448519)) (lf 811091)) (node (node (lf 46732801187861) (lf 1035911485635477528) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460909) (lf 1080980467258097748) (lf 12953460909) (lf 12953460909)) (node (lf 16577716423) (lf 101165136805910) (lf 16577716423) (lf 16577716423)) (lf 3211529)) (node (node (lf 102815008776339) (lf 126455380754476) (lf 102815008776339) (lf 102815008776339)) (node (lf 864796144299262110) (lf 1103496267847827476) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1843297) (lf 936856486981271620) (lf 1843297) (lf 1843297)) (lf 3162443))) (node (node (node (lf 4630814725) (lf 918836583665713163) (lf 4630814725) (lf 4630814725)) (node (lf 10773132750418740527108) (lf 131953878499386) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 120410282221763) (lf 828744803935240200) (lf 120410282221763) (lf 120410282221763)) (lf 1974509)) (node (node (lf 1187975) (lf 98966247473176) (lf 1187975) (lf 1187975)) (node (lf 26391299260428) (lf 8412670166292385923136) (lf 26391299260428) (lf 26391299260428)) (node (lf 12396716473473078755344) (lf 909804097522712588) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 2007269)) (node (node (lf 99516339626117) (lf 105563585773596) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170899) (lf 1035951068054077536) (lf 12148170899) (lf 12148170899)) (node (lf 1549304248486494232) (lf 855785095276511268) (lf 1549304248486494232) (lf 1549304248486494232)) (lf 3326223)) (node (node (lf 10537361549) (lf 9150593961442522431532) (lf 10537361549) (lf 10537361549)) (node (lf 4765294659) (lf 1103492970386636836) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 1071961172301512766) (lf 15504023779) (lf 15504023779)) (lf 3277151))) (node (node (node (lf 1237127) (lf 981896874993221643) (lf 1237127) (lf 1237127)) (node (lf 8412526040113556504708) (lf 126457528238156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912724082885) (lf 1071931485487693832) (lf 114912724082885) (lf 114912724082885)) (lf 110621361578709332299202606)) (node (node (lf 5435957257) (lf 126454038577176) (lf 5435957257) (lf 5435957257)) (node (lf 3288719399) (lf 8486457149184428113996) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 7674611227969055965204) (lf 6107603027) (lf 6107603027)) (lf 141303956299961)) (node (node (lf 10268893331) (lf 8412670146501176623132) (lf 10268893331) (lf 10268893331)) (node (lf 12953526453) (lf 1103473177297993736) (lf 12953526453) (lf 12953526453)) (node (lf 999920078253867210) (lf 1071957877524906022) (lf 999920078253867210) (lf 999920078253867210)) (lf 3277083)) (node (node (lf 1302679) (lf 136351522422836) (lf 1302679) (lf 1302679)) (node (lf 11953940561512599404548) (lf 134701583761450) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 125909316706469) (lf 954846689523597323)))) (node (node (node (node (lf 155655) (lf 864790088797028363) (lf 155655) (lf 155655)) (node (lf 15101075613) (lf 8486457135990288580660) (lf 15101075613) (lf 15101075613)) (node (lf 1630279) (lf 134702925807678) (lf 1630279) (lf 1630279)) (lf 131407143297191)) (node (node (lf 80999653353768227677749252) (lf 123153758814219) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101166882275492) (lf 136354475212896) (lf 101166882275492) (lf 101166882275492)) (node (lf 1695823) (lf 6272586616372495335436) (lf 1695823) (lf 1695823)) (lf 132507191877809)) (node (node (lf 10403111059) (lf 954846692342661144) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446959) (lf 8486511196778003169364) (lf 62126769446959) (lf 62126769446959)) (node (lf 46734747664404) (lf 936830093333495828) (lf 46734747664404) (lf 46734747664404)) (lf 17248952545)) (node (node (lf 1269787) (lf 7822230229749414133804) (lf 1269787) (lf 1269787)) (node (lf 104466155389082) (lf 134699570364428) (lf 104466155389082) (lf 104466155389082)) (node (lf 69825498701855) (lf 909823887658270768) (lf 69825498701855) (lf 69825498701855)) (lf 3162431))) (node (node (node (lf 1597587) (lf 15033171979) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 9150620987438333214772) (lf 11476967587) (lf 11476967587)) (node (lf 14027366537) (lf 1103512764549021776) (lf 14027366537) (lf 14027366537)) (lf 16040960171)) (node (node (lf 918828892453732493) (lf 8486204919017992585240) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11745452195) (lf 8486367067296275890234) (lf 11745452195) (lf 11745452195)) (node (lf 14966972619) (lf 101164465717260) (lf 14966972619) (lf 14966972619)) (lf 2023669)) (node (node (lf 86321931657363) (lf 94568469331996) (lf 86321931657363) (lf 86321931657363)) (node (lf 132504104607917) (lf 9150593986731289870426) (lf 132504104607917) (lf 132504104607917)) (node (lf 135254830104774) (lf 909809594007109654) (lf 135254830104774) (lf 135254830104774)) (lf 3326217)) (node (node (lf 837756402579759250) (lf 8855274919476792344620) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4362584112) (lf 134700241453078) (lf 4362584112) (lf 4362584112)) (node (lf 6510329936) (lf 111063023157322) (lf 6510329936) (lf 6510329936)) (lf 3178833))) (node (node (node (lf 13221568645) (lf 102263037575179) (lf 13221568645) (lf 13221568645)) (node (lf 12148056227) (lf 116561118134336) (lf 12148056227) (lf 12148056227)) (node (lf 14698537163) (lf 7010528434717234380808) (lf 14698537163) (lf 14698537163)) (lf 16175177957)) (node (node (lf 1302663) (lf 8412526029114077249560) (lf 1302663) (lf 1302663)) (node (lf 130303739125925) (lf 8412697187890150195264) (lf 130303739125925) (lf 130303739125925)) (node (lf 132506252353743) (lf 7010438369321756573716) (lf 132506252353743) (lf 132506252353743)) (lf 8523817079)) (node (node (lf 6641530511650192507012) (lf 123155772080156) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482805) (lf 9150621013826612281444) (lf 1482805) (lf 1482805)) (node (lf 52232909840411) (lf 909817290588504100) (lf 52232909840411) (lf 52232909840411)) (lf 3277077)) (node (node (lf 14832345237) (lf 9150620983040286703660) (lf 14832345237) (lf 14832345237)) (node (lf 13624713411) (lf 1103512761596231716) (lf 13624713411) (lf 13624713411)) (node (lf 1892579) (lf 1071965570348023878) (lf 1892579) (lf 1892579)) (lf 3309929))) (node (node (node (lf 9739988966106397196292) (lf 112158642372619) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1324114368627269638) (lf 119860995244116) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 112713566560397) (lf 6124985642184786214924) (lf 112713566560397) (lf 112713566560397)) (lf 132507192058031)) (node (node (lf 11879456909) (lf 7822257240352062128152) (lf 11879456909) (lf 11879456909)) (node (lf 4228243499) (lf 8265123241897275113548) (lf 4228243499) (lf 4228243499)) (node (lf 1745107) (lf 909828289731313684) (lf 1745107) (lf 1745107)) (lf 140754200461496)) (node (node (lf 1253401) (lf 954848891365916700) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 1103489669972656136) (lf 12953526425) (lf 12953526425)) (node (lf 999919527894007962) (lf 101166478983210) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227941)) (node (node (lf 12819095707) (lf 8486340042399976734772) (lf 12819095707) (lf 12819095707)) (node (lf 14295802051) (lf 1103490772168654896) (lf 14295802051) (lf 14295802051)) (lf 1099004218327990436) (lf 83571944439832)))) (node (node (node (node (lf 286739) (lf 1008905279020367883) (lf 286739) (lf 286739)) (node (lf 15101075601) (lf 8412697181293080428596) (lf 15101075601) (lf 15101075601)) (node (lf 1468229558850871302) (lf 134703328460868) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 1071983720075411622)) (node (node (lf 95117487743109) (lf 1117018059967332363) (lf 95117487743109) (lf 95117487743109)) (node (lf 101166882259080) (lf 136354743648356) (lf 101166882259080) (lf 101166882259080)) (node (lf 7449747535) (lf 8781343810401557757964) (lf 7449747535) (lf 7449747535)) (lf 1153054011731837104)) (node (node (lf 14161240211) (lf 8855446045267516456984) (lf 14161240211) (lf 14161240211)) (node (lf 11216124835161333678096) (lf 8486529211176512684116) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1098999269653364932) (lf 828753600967917590) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3162371)) (node (node (lf 85232590957988797898440714) (lf 810742499382820908) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 69823350956091) (lf 1103473178103300116) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321435) (lf 891817192172601406) (lf 15101321435) (lf 15101321435)) (lf 3227973))) (node (node (node (lf 872488965) (lf 15435874315) (lf 872488965) (lf 872488965)) (node (lf 12013854883) (lf 1116991672091082804) (lf 12013854883) (lf 12013854883)) (node (lf 13289160840) (lf 134706147213416) (lf 13289160840) (lf 13289160840)) (lf 16040878251)) (node (node (lf 253969) (lf 94568200896536) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 9150539925943575281722) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 855760900920426508) (lf 16040845519) (lf 16040845519)) (lf 2023651)) (node (node (lf 117108525670547) (lf 7822230220953321111580) (lf 117108525670547) (lf 117108525670547)) (node (lf 16174686353) (lf 9150621008329054142554) (lf 16174686353) (lf 16174686353)) (node (lf 135254830006422) (lf 828753601236353050) (lf 135254830006422) (lf 135254830006422)) (lf 3260685)) (node (node (lf 981886983952621714) (lf 918828890439909420) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953575601) (lf 1103492969715548186) (lf 12953575601) (lf 12953575601)) (node (lf 141302345490641) (lf 12348883032) (lf 141302345490641) (lf 141302345490641)) (lf 3342673))) (node (node (node (lf 11074183301) (lf 1008911876090232843) (lf 11074183301) (lf 11074183301)) (node (lf 12148121765) (lf 126456722931776) (lf 12148121765) (lf 12148121765)) (node (lf 44535388921925) (lf 855785093397463048) (lf 44535388921925) (lf 44535388921925)) (lf 15906676909)) (node (node (lf 1695903) (lf 810731504266543128) (lf 1695903) (lf 1695903)) (node (lf 130303739076749) (lf 8486529200181396406336) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353741) (lf 828747003763834900) (lf 132506252353741) (lf 132506252353741)) (lf 2040055)) (node (node (lf 7822230220957683957892) (lf 136349911810076) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973740181) (lf 1117018060370149476) (lf 101716973740181) (lf 101716973740181)) (node (lf 50033282596890) (lf 855785095410728998) (lf 50033282596890) (lf 50033282596890)) (lf 3211543)) (node (node (lf 1302559) (lf 105565196386356) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 1103489671985922086) (lf 14161600707) (lf 14161600707)) (node (lf 1859747) (lf 114356189331536) (lf 1859747) (lf 1859747)) (lf 3309935))) (node (node (node (lf 1188963496839159814) (lf 1080980467862077524) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1035923583015338118) (lf 131955623329876) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323589) (lf 7010429357724455305228) (lf 130306155323589) (lf 130306155323589)) (lf 1974385)) (node (node (lf 14026940553) (lf 8486367048604578218008) (lf 14026940553) (lf 14026940553)) (node (lf 7449600047) (lf 1008918475173527628) (lf 7449600047) (lf 7449600047)) (node (lf 1794259) (lf 101165002719252) (lf 1794259) (lf 1794259)) (lf 2007277)) (node (node (lf 48929945329673) (lf 8486529180390187106332) (lf 48929945329673) (lf 48929945329673)) (node (lf 1531963) (lf 134699301928968) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 8191210146121038413866) (lf 14832853149) (lf 14832853149)) (lf 3260711)) (node (node (lf 14966841503) (lf 8412580087702768582708) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182403) (lf 1103503966308384816) (lf 125908377182403) (lf 125908377182403)) (lf 57731273482311) (lf 11543085067)))) (node (node (node (node (lf 1106053) (lf 12483354682) (lf 1106053) (lf 1106053)) (node (lf 1008911880251736208) (lf 8855446060660679245876) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 15503777987) (lf 1103492972668338246) (lf 15503777987) (lf 15503777987)) (lf 62129454243941)) (node (node (lf 112711552868493) (lf 131949851967499) (lf 112711552868493) (lf 112711552868493)) (node (lf 10994520702001000833034) (lf 15436071014) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 6375989319) (lf 7453232280287582666764) (lf 6375989319) (lf 6375989319)) (lf 1153054011597390000)) (node (node (lf 29139004497941) (lf 9150611964845915668504) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030849709) (lf 8855473099850629562452) (lf 132503030849709) (lf 132503030849709)) (node (lf 1098999269653250196) (lf 792716003695263766) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3260675)) (node (node (lf 120407194837147) (lf 116559775957036) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691405471) (lf 1103486372243030036) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101321375) (lf 999903583229689918) (lf 15101321375) (lf 15101321375)) (lf 3227975))) (node (node (node (lf 1409392645) (lf 16643981323) (lf 1409392645) (lf 1409392645)) (node (lf 8338730055520019054755) (lf 119859250413626) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 7453115184498247565320) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 130857723248810)) (node (node (lf 385055) (lf 8486276976612030644248) (lf 385055) (lf 385055)) (node (lf 26941055082509) (lf 1035930177333149754) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192781) (lf 891789697939456012) (lf 62128917192781) (lf 62128917192781)) (lf 1859763)) (node (node (lf 117108525703317) (lf 8855247889082935050268) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959857203) (lf 9150612004428334268512) (lf 3959857203) (lf 3959857203)) (node (lf 66526426865689) (lf 7674755346455666966554) (lf 66526426865689) (lf 66526426865689)) (lf 3211535)) (node (node (lf 1946370060) (lf 954857687458938924) (lf 1946370060) (lf 1946370060)) (node (lf 17248559289) (lf 1103478676735262756) (lf 17248559289) (lf 17248559289)) (node (lf 17248821457) (lf 909831584239665214) (lf 17248821457) (lf 17248821457)) (lf 3342681))) (node (node (node (lf 188423) (lf 1080969471201902603) (lf 188423) (lf 188423)) (node (lf 15369412773) (lf 116561923440716) (lf 15369412773) (lf 15369412773)) (node (lf 43985633099844) (lf 855758701897170952) (lf 43985633099844) (lf 43985633099844)) (lf 69826572574799)) (node (node (lf 1140957193) (lf 116558433779736) (lf 1140957193) (lf 1140957193)) (node (lf 1062944631225090188) (lf 8855473088855513284672) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16174948497) (lf 7674584206371291693076) (lf 16174948497) (lf 16174948497)) (lf 66528373178456)) (node (node (lf 10256524826167014998022) (lf 9150449837458353291292) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1098979476296319124) (lf 1117024657439916144) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122610245066955) (lf 936849888703545382) (lf 122610245066955) (lf 122610245066955)) (lf 3326231)) (node (node (lf 4228112407) (lf 123157382692916) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 1103478677137915946) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 57181383442500) (lf 3219847))) (node (node (node (lf 1187977) (lf 1008926169741606923) (lf 1187977) (lf 1187977)) (node (lf 12416589991) (lf 125358956118106) (lf 12416589991) (lf 12416589991)) (node (lf 121509793800333) (lf 7674512144379207122956) (lf 121509793800333) (lf 121509793800333)) (lf 62129454063665)) (node (node (lf 1204243) (lf 8486421091800106762264) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 1026932873683042380) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 855765300040679444) (lf 14698569875) (lf 14698569875)) (lf 69826438225983)) (node (node (lf 84122774184073) (lf 8855473069064303984668) (lf 84122774184073) (lf 84122774184073)) (node (lf 34088820228122) (lf 1103466580496564236) (lf 34088820228122) (lf 34088820228122)) (node (lf 14832804045) (lf 855785096081817648) (lf 14832804045) (lf 14832804045)) (lf 3195179)) (node (node (lf 12953313433) (lf 7822338320538517733428) (lf 12953313433) (lf 12953313433)) (node (lf 15369674949) (lf 134703329247300) (lf 15369674949) (lf 15369674949)) (lf 57731273252903) (lf 981879282806915083))))) (node (node (node (node (node (lf 155653) (lf 1116987273641295883) (lf 155653) (lf 155653)) (node (lf 15100780697) (lf 8043735278220454035508) (lf 15100780697) (lf 15100780697)) (node (lf 125907840311429) (lf 16443179112) (lf 125907840311429) (lf 125907840311429)) (lf 127008828350631)) (node (node (lf 614411) (lf 1026943867054456843) (lf 614411) (lf 614411)) (node (lf 12416491657) (lf 125359358771296) (lf 12416491657) (lf 12416491657)) (node (lf 8707854109071898132620) (lf 7010438364923710062604) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507192107185)) (node (node (lf 10403094675) (lf 8486457120597125791768) (lf 10403094675) (lf 10403094675)) (node (lf 16040452263) (lf 1117004866230616140) (lf 16040452263) (lf 16040452263)) (node (lf 48933972254741) (lf 7674755343157132083220) (lf 48933972254741) (lf 48933972254741)) (lf 17249018097)) (node (node (lf 12416393365) (lf 1116978477951549468) (lf 12416393365) (lf 12416393365)) (node (lf 102816351084699) (lf 1103490769752735756) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690034767) (lf 855780692129726512) (lf 53332690034767) (lf 53332690034767)) (lf 3244337))) (node (node (node (lf 1335431) (lf 14227767307) (lf 1335431) (lf 1335431)) (node (lf 2885984291) (lf 9150611980239078457396) (lf 2885984291) (lf 2885984291)) (node (lf 14027382981) (lf 1103512764146368586) (lf 14027382981) (lf 14027382981)) (lf 1621361844068098150)) (node (node (lf 774704907479523460) (lf 8043483061248158040088) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11611234467) (lf 8043645209526441345082) (lf 11611234467) (lf 11611234467)) (node (lf 14966989007) (lf 882806691430170636) (lf 14966989007) (lf 14966989007)) (lf 811059)) (node (node (lf 83417800140907063963435012) (lf 9150666008041444212760) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879686289) (lf 1117009264277127252) (lf 11879686289) (lf 11879686289)) (node (lf 14966907031) (lf 7674701301061115166742) (lf 14966907031) (lf 14966907031)) (lf 3227913)) (node (node (lf 120407194820755) (lf 131952938975276) (lf 120407194820755) (lf 120407194820755)) (node (lf 105565935485086) (lf 134700107235348) (lf 105565935485086) (lf 105565935485086)) (node (lf 53332690018385) (lf 108863999901766) (lf 53332690018385) (lf 53332690018385)) (lf 3195211))) (node (node (node (lf 9463472261) (lf 981886979388424203) (lf 9463472261) (lf 9463472261)) (node (lf 10773348923200854310916) (lf 136351925076026) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13758980291) (lf 7010438362724686807048) (lf 13758980291) (lf 13758980291)) (lf 1941733)) (node (node (lf 1302673) (lf 7822230218754297856024) (lf 1302673) (lf 1302673)) (node (lf 97318390292645) (lf 8486457142587358347328) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448525) (lf 8781559983183671934988) (lf 14027448525) (lf 14027448525)) (lf 2007253)) (node (node (lf 117108525670533) (lf 112160655638556) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550824099) (lf 9150666047623862812768) (lf 12550824099) (lf 12550824099)) (node (lf 1549304248956297240) (lf 101166076330020) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 3178773)) (node (node (lf 86322065875085) (lf 1008900882987483180) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 1103496268921569316) (lf 5033730115) (lf 5033730115)) (node (lf 1876195) (lf 1071964470836396100) (lf 1876195) (lf 1876195)) (lf 3318163))) (node (node (node (lf 1368199) (lf 1008918473160097803) (lf 1368199) (lf 1368199)) (node (lf 1324083581831888902) (lf 131955086458956) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 121510062301387) (lf 5534689831825006821388) (lf 121510062301387) (lf 121510062301387)) (lf 16175194343)) (node (node (lf 5436219409) (lf 131951596797976) (lf 5436219409) (lf 5436219409)) (node (lf 4228259887) (lf 8855392030659290234956) (lf 4228259887) (lf 4228259887)) (node (lf 5704933395) (lf 828759098391920660) (lf 5704933395) (lf 5704933395)) (lf 140754200477940)) (node (node (lf 10671562903) (lf 8486457122796149047324) (lf 10671562903) (lf 10671562903)) (node (lf 106115288703129) (lf 1103475376321282056) (lf 106115288703129) (lf 106115288703129)) (node (lf 999920078253867162) (lf 855775194571587622) (lf 999920078253867162) (lf 999920078253867162)) (lf 3293467)) (node (node (lf 1564831) (lf 12080627764) (lf 1564831) (lf 1564831)) (node (lf 11953940565910645915652) (lf 134702523875376) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 130307497435301) (lf 1026904286984699928)))) (node (node (node (node (lf 155659) (lf 918833285130780683) (lf 155659) (lf 155659)) (node (lf 12953264273) (lf 8855392017465150701620) (lf 12953264273) (lf 12953264273)) (node (lf 1468216364241534982) (lf 1103503967247908926) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 135805189808295)) (node (node (lf 81000833945388945089052676) (lf 1080989263955099748) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96768164659336) (lf 15033417824) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436465227) (lf 7010456379322219577356) (lf 5436465227) (lf 5436465227)) (lf 132507057660081)) (node (node (lf 12013723795) (lf 8486484142194890063896) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446957) (lf 8855446078252865290324) (lf 62126769446957) (lf 62126769446957)) (node (lf 48384216432660) (lf 8781587009179482718228) (lf 48384216432660) (lf 48384216432660)) (lf 17248952513)) (node (node (lf 50031738724379) (lf 8412526040109193527340) (lf 50031738724379) (lf 50031738724379)) (node (lf 102816283967642) (lf 134699570495500) (lf 102816283967642) (lf 102816283967642)) (node (lf 12913153249393756454942) (lf 936845485422542896) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3350935))) (node (node (node (lf 1597603) (lf 15301927012) (lf 1597603) (lf 1597603)) (node (lf 12013838499) (lf 1035926878798266420) (lf 12013838499) (lf 12013838499)) (node (lf 13960265924) (lf 16442523736) (lf 13960265924) (lf 13960265924)) (lf 15906660555)) (node (node (lf 918828892453707908) (lf 8855139800492854706200) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12550791339) (lf 9150449853951027707962) (lf 12550791339) (lf 12550791339)) (node (lf 16040714443) (lf 101164465848332) (lf 16040714443) (lf 16040714443)) (lf 2007267)) (node (node (lf 99516071190675) (lf 9150359765465805717532) (lf 99516071190675) (lf 99516071190675)) (node (lf 132503030833297) (lf 8486529214475047567450) (lf 132503030833297) (lf 132503030833297)) (node (lf 122059885166742) (lf 936831191771381782) (lf 122059885166742) (lf 122059885166742)) (lf 3178765)) (node (node (lf 981871590655615122) (lf 9150422824656682041388) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 532542) (lf 134700241584150) (lf 532542) (lf 532542)) (node (lf 6510280784) (lf 114361558040656) (lf 6510280784) (lf 6510280784)) (lf 3211601))) (node (node (node (lf 10000375941) (lf 918839882200645643) (lf 10000375941) (lf 10000375941)) (node (lf 15369281699) (lf 119859653066816) (lf 15369281699) (lf 15369281699)) (node (lf 14698504387) (lf 7010555456314998652936) (lf 14698504387) (lf 14698504387)) (lf 16175177933)) (node (node (lf 1433735) (lf 8486313005409049673752) (lf 1433735) (lf 1433735)) (node (lf 130303739125901) (lf 9150566950839874437184) (lf 130303739125901) (lf 130303739125901)) (node (lf 15101206733) (lf 7674521155976508391444) (lf 15101206733) (lf 15101206733)) (lf 8121147495)) (node (node (lf 7822122132367603810436) (lf 125354795368476) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3557179428) (lf 1035953267077333092) (lf 3557179428) (lf 3557179428)) (node (lf 51683154083914) (lf 1071946878650351652) (lf 51683154083914) (lf 51683154083914)) (lf 3293461)) (node (node (lf 14832345229) (lf 9150666019036560490540) (lf 14832345229) (lf 14832345229)) (node (lf 14161584323) (lf 1103478676869480486) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 936859779073704010) (lf 15504007363) (lf 15504007363)) (lf 3342697))) (node (node (node (lf 9739988966106397196292) (lf 981901273039798283) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745419427) (lf 123159530176596) (lf 11745419427) (lf 11745419427)) (node (lf 121509793849485) (lf 6272559594774731063308) (lf 121509793849485) (lf 121509793849485)) (lf 16040911055)) (node (node (lf 14026940557) (lf 7822284261949826400280) (lf 14026940557) (lf 14026940557)) (node (lf 7449468971) (lf 9150566957436944203852) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 936849887495585812) (lf 14698586323) (lf 14698586323)) (lf 2105589)) (node (node (lf 13745439023113) (lf 8265123215508996046876) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711688377) (lf 1103490769484300296) (lf 16711688377) (lf 16711688377)) (node (lf 15101305051) (lf 101166479114282) (lf 15101305051) (lf 15101305051)) (lf 3162407)) (node (node (lf 14966579355) (lf 9150422829054728552500) (lf 14966579355) (lf 14966579355)) (node (lf 15369543875) (lf 1103492971191943216) (lf 15369543875) (lf 15369543875)) (lf 9003074083391570215076) (lf 10469212171)))) (node (node (node (node (lf 548883) (lf 1080962874132037643) (lf 548883) (lf 548883)) (node (lf 864778000343957648) (lf 9150566944242804670516) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 12027736546106338197510) (lf 1103503967650562116) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1108012517094375590)) (node (node (lf 112709673787525) (lf 125352782102539) (lf 112709673787525) (lf 112709673787525)) (node (lf 1400875) (lf 15301853284) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 828752500785184780) (lf 5302214727) (lf 5302214727)) (lf 1085498367919390896)) (node (node (lf 7748434236364146507923) (lf 1008889887871205400) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11216124835161333661712) (lf 8855464092651374805076) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1098999269653364884) (lf 747680007421476886) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3187075)) (node (node (lf 85232590957989897410068490) (lf 102266124582956) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956063) (lf 1103475377126588436) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025195727) (lf 909831590682116158) (lf 123710025195727) (lf 123710025195727)) (lf 3342661))) (node (node (node (lf 1409359877) (lf 16107233392) (lf 1409359877) (lf 1409359877)) (node (lf 15235080355) (lf 105565599039546) (lf 15235080355) (lf 15235080355)) (node (lf 13960265864) (lf 5460866824533992112136) (lf 13960265864) (lf 13960265864)) (lf 16040681643)) (node (node (lf 385041) (lf 7822194189957278826520) (lf 385041) (lf 385041)) (node (lf 26941055131685) (lf 8486529196882861523002) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 8191210129628363997196) (lf 1712209) (lf 1712209)) (lf 2023635)) (node (node (lf 117110136283283) (lf 8043591149838238384156) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607889) (lf 9150666044325327929434) (lf 132504104607889) (lf 132504104607889)) (node (lf 1108007568218308758) (lf 7674611231267590848538) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3293453)) (node (node (lf 1286173) (lf 8265096202707324796972) (lf 1286173) (lf 1286173)) (node (lf 141300197744817) (lf 134700510019610) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101321425) (lf 130854232637528) (lf 15101321425) (lf 15101321425)) (lf 3178841))) (node (node (node (lf 13221666949) (lf 1026926274868150283) (lf 13221666949) (lf 13221666949)) (node (lf 11611185285) (lf 131954281152576) (lf 11611185285) (lf 11611185285)) (node (lf 44535388921869) (lf 936849886690279432) (lf 44535388921869) (lf 44535388921869)) (lf 15906480301)) (node (node (lf 1695919) (lf 102264782405656) (lf 1695919) (lf 1695919)) (node (lf 792728653582860428) (lf 8855464081656258527296) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132505178579089) (lf 7674539170375017906196) (lf 132505178579089) (lf 132505178579089)) (lf 2023655)) (node (node (lf 7822230220957885309060) (lf 10470015004) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 99517816152213) (lf 9150666050922397696102) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610379350219) (lf 882806693175001126) (lf 122610379350219) (lf 122610379350219)) (lf 3227927)) (node (node (lf 2080595991) (lf 112162266251316) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 1103496269055787046) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 1071971067906162768) (lf 1876069) (lf 1876069)) (lf 3342703))) (node (node (node (lf 10268778629) (lf 1117009263874179079) (lf 10268778629) (lf 10268778629)) (node (lf 11879637157) (lf 136353669906516) (lf 11879637157) (lf 11879637157)) (node (lf 114912724033677) (lf 7231790286609372577804) (lf 114912724033677) (lf 114912724033677)) (lf 62129856913489)) (node (node (lf 1450129) (lf 8855301930079440338968) (lf 1450129) (lf 1450129)) (node (lf 11879702699) (lf 8486529206778466173004) (lf 11879702699) (lf 11879702699)) (node (lf 1728707) (lf 7674701299961603538964) (lf 1728707) (lf 1728707)) (lf 2007261)) (node (node (lf 48380189523988) (lf 8855464061865049227292) (lf 48380189523988) (lf 48380189523988)) (node (lf 34638576050203) (lf 134699302060040) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305045) (lf 891806190613872682) (lf 15101305045) (lf 15101305045)) (lf 3309863)) (node (node (lf 10671595673) (lf 8486367063997741006900) (lf 10671595673) (lf 10671595673)) (node (lf 14295867589) (lf 134701986414640) (lf 14295867589) (lf 14295867589)) (lf 61029942616135) (lf 864785690750451723)))) (node (node (node (node (lf 1204357) (lf 12482723851) (lf 1204357) (lf 1204357)) (node (lf 1008911880251703440) (lf 9150593965840568942644) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 1695943) (lf 134703462678598) (lf 1695943) (lf 1695943)) (lf 66527500755045)) (node (node (lf 95118293049477) (lf 136348502573176) (lf 95118293049477) (lf 95118293049477)) (node (lf 10994520702000933650442) (lf 136355548954736) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449731143) (lf 7231889365801174908940) (lf 7449731143) (lf 7449731143)) (lf 974947)) (node (node (lf 46731190542357) (lf 1026904286380720152) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953460911) (lf 9150621005030519259220) (lf 12953460911) (lf 12953460911)) (node (lf 14967005383) (lf 8191147084731138834454) (lf 14967005383) (lf 14967005383)) (lf 3318163)) (node (node (lf 102814874558611) (lf 119858310889516) (lf 102814874558611) (lf 102814874558611)) (node (lf 864796144299262110) (lf 1103489670777962516) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14967070927) (lf 104465953521726) (lf 14967070927) (lf 14967070927)) (lf 3260743))) (node (node (node (lf 2483134469) (lf 1106046) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 123157785346106) (lf 1351717) (lf 1351717)) (node (lf 12175202411205714526218) (lf 828743704423596040) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 130857723052202)) (node (node (lf 647199) (lf 8855211858086892765208) (lf 647199) (lf 647199)) (node (lf 26391299309604) (lf 9150666026733141884986) (lf 26391299309604) (lf 26391299309604)) (node (lf 12396644407632502292496) (lf 7674755338759085572108) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1728691)) (node (node (lf 99516071190661) (lf 9150395794262824747036) (lf 99516071190661) (lf 99516071190661)) (node (lf 3557187619) (lf 1026943868799320160) (lf 3557187619) (lf 3557187619)) (node (lf 66526963769369) (lf 936833391868379162) (lf 66526963769369) (lf 66526963769369)) (lf 3244303)) (node (node (lf 15944663597068) (lf 8265123224305089069100) (lf 15944663597068) (lf 15944663597068)) (node (lf 17248559281) (lf 134702523777060) (lf 17248559281) (lf 17248559281)) (node (lf 1153045214564942032) (lf 936853182003937342) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3162463))) (node (node (node (lf 319495) (lf 1116998269764829248) (lf 319495) (lf 319495)) (node (lf 15369281669) (lf 119860458373196) (lf 15369281669) (lf 15369281669)) (node (lf 43985633099788) (lf 8191210127429340741640) (lf 43985633099788) (lf 43985633099788)) (lf 13503584177088541540398)) (node (node (lf 3288473613) (lf 119856968712216) (lf 3288473613) (lf 3288473613)) (node (lf 1062946280693858444) (lf 9150666030031676768320) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132506252353681) (lf 828753600833699860) (lf 132506252353681) (lf 132506252353681)) (lf 8121139304)) (node (node (lf 1252013892092182534) (lf 9150503880653881835548) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 9002839869819446395028) (lf 1103458883646619656) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610245066907) (lf 101166210547750) (lf 122610245066907) (lf 122610245066907)) (lf 3162395)) (node (node (lf 6375596055) (lf 125356405981236) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 134702523826218) (lf 1613893) (lf 1613893)) (lf 57181383442468) (lf 10201653272))) (node (node (node (lf 1253513) (lf 1026940568519524363) (lf 1253513) (lf 1253513)) (node (lf 11879637129) (lf 126458467762266) (lf 11879637129) (lf 11879637129)) (node (lf 130305886822541) (lf 666609716570521612) (lf 130305886822541) (lf 130305886822541)) (lf 62129789796432)) (node (node (lf 1543675923) (lf 9150503878454858579992) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 8855473095452583051340) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 8781505944386189901844) (lf 1744981) (lf 1744981)) (lf 69826908110942)) (node (node (lf 101715094462613) (lf 9150620974244193681436) (lf 101715094462613) (lf 101715094462613)) (node (lf 32438948806682) (lf 1103472078054785036) (lf 32438948806682) (lf 32438948806682)) (node (lf 14832803997) (lf 936849889374634032) (lf 14832803997) (lf 14832803997)) (lf 3244331)) (node (node (lf 15100797081) (lf 8412634130898297126964) (lf 15100797081) (lf 15100797081)) (node (lf 14295801989) (lf 134703463465030) (lf 14295801989) (lf 14295801989)) (lf 61029808136231) (lf 1008900880973791243))))) (node (node (node (node (node (lf 286725) (lf 94566456066059) (lf 286725) (lf 286725)) (node (lf 12953297041) (lf 8265096207105371308084) (lf 12953297041) (lf 12953297041)) (node (lf 125908377182341) (lf 134706147819630) (lf 125908377182341) (lf 125908377182341)) (lf 135805726941383)) (node (node (lf 1155085) (lf 1080987063388209163) (lf 1155085) (lf 1155085)) (node (lf 12416589961) (lf 126458870415456) (lf 12416589961) (lf 12416589961)) (node (lf 8707854107422429315212) (lf 7453160222693544607756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 141303419363537)) (node (node (lf 12013707411) (lf 8855392002071987912728) (lf 12013707411) (lf 12013707411)) (node (lf 16040583343) (lf 8412697198885266473044) (lf 16040583343) (lf 16040583343)) (node (lf 48384216547396) (lf 936830092259754004) (lf 48384216547396) (lf 48384216547396)) (lf 17249018081)) (node (node (lf 12416393353) (lf 98967589650476) (lf 12416393353) (lf 12416393353)) (node (lf 104466155454634) (lf 1103492968776024076) (lf 104466155454634) (lf 104466155454634)) (node (lf 69825498701915) (lf 8191210149419573297200) (lf 69825498701915) (lf 69825498701915)) (lf 3309873))) (node (node (node (lf 1597575) (lf 14630469643) (lf 1597575) (lf 1597575)) (node (lf 2886000675) (lf 1026919679543509044) (lf 2886000675) (lf 2886000675)) (node (lf 13356277897) (lf 134704133767248) (lf 13356277897) (lf 13356277897)) (lf 1621361844068098148)) (node (node (lf 918820095555379332) (lf 8264843990133075312664) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12550774955) (lf 8265006138411358617658) (lf 12550774955) (lf 12550774955)) (node (lf 16040730831) (lf 909828289194442764) (lf 16040730831) (lf 16040730831)) (lf 679987)) (node (node (lf 83418980732527781374738436) (lf 1080947481909264408) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16174686381) (lf 8412724223781565628506) (lf 16174686381) (lf 16174686381)) (node (lf 16577716375) (lf 855766398478565398) (lf 16577716375) (lf 16577716375)) (lf 3260681)) (node (node (lf 120409073901723) (lf 136350985551916) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015844126878) (lf 134700107366420) (lf 105015844126878) (lf 105015844126878)) (node (lf 53332622901328) (lf 1071965575314260038) (lf 53332622901328) (lf 53332622901328)) (lf 3244363))) (node (node (node (lf 10000343173) (lf 1080966172666970123) (lf 10000343173) (lf 10000343173)) (node (lf 10773348927598900822020) (lf 12483280954) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14698520779) (lf 675614717875765256) (lf 14698520779) (lf 14698520779)) (lf 1941709)) (node (node (lf 1433745) (lf 8043591147639215128600) (lf 1433745) (lf 1433745)) (node (lf 97318390292621) (lf 9150539929242110165056) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206735) (lf 1071933684510818316) (lf 15101206735) (lf 15101206735)) (lf 2007221)) (node (node (lf 117110136348821) (lf 116558702215196) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550824083) (lf 1080987064327864416) (lf 12550824083) (lf 12550824083)) (node (lf 12691900407449987481624) (lf 855774095059959844) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3195157)) (node (node (lf 121506572230805) (lf 9150611975841031946284) (lf 121506572230805) (lf 121506572230805)) (node (lf 5033746499) (lf 134701180977188) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 909835982286176326) (lf 15369789635) (lf 15369789635)) (lf 3342687))) (node (node (node (lf 1630343) (lf 1026932871938015243) (lf 1630343) (lf 1630343)) (node (lf 10847144907794593103878) (lf 136353133035596) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130306155323595) (lf 5682263784414951669772) (lf 130306155323595) (lf 130306155323595)) (lf 16175194319)) (node (node (lf 9731940489) (lf 136349643374616) (lf 9731940489) (lf 9731940489)) (node (lf 7449485359) (lf 9150539935839179931724) (lf 7449485359) (lf 7449485359)) (node (lf 6107586627) (lf 7674638249566820237332) (lf 6107586627) (lf 6107586627)) (lf 1153058410315284664)) (node (node (lf 10671546515) (lf 8855392004271011168284) (lf 10671546515) (lf 10671546515)) (node (lf 12416622745) (lf 1103478674856214536) (lf 12416622745) (lf 12416622745)) (node (lf 999920078253801626) (lf 8191210143922015158310) (lf 999920078253801626) (lf 999920078253801626)) (lf 3178789)) (node (node (lf 1826975) (lf 7527109350565335220276) (lf 1826975) (lf 1826975)) (node (lf 11953940565911115702276) (lf 1103486374122078256) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 1099008066820260036) (lf 1035911486239457304)))) (node (node (node (node (lf 286731) (lf 954862082686615563) (lf 286731) (lf 286731)) (node (lf 15100747921) (lf 9150539922645040398388) (lf 15100747921) (lf 15100747921)) (node (lf 12027736546106338197510) (lf 134702925938750) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1108016365720846534)) (node (node (lf 81000834017446539126980612) (lf 1080989262411497483) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101166211170440) (lf 126459138850916) (lf 101166211170440) (lf 101166211170440)) (node (lf 5436465223) (lf 7453178237092054122508) (lf 5436465223) (lf 5436465223)) (lf 141303419117745)) (node (node (lf 14161207443) (lf 8412724187497681911832) (lf 14161207443) (lf 14161207443)) (node (lf 11215908654132681342992) (lf 9150593983432754987092) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 117112149942421) (lf 81370840498196) (lf 117112149942421) (lf 117112149942421)) (lf 17248821441)) (node (node (lf 85231410240267290920763402) (lf 8855247897879028072492) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855786745484361882) (lf 1103464382010146836) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12913288357932668928030) (lf 96764003287088) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3178821))) (node (node (node (lf 873787397950718084) (lf 15301640203) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15235063971) (lf 9150666023434607001652) (lf 15235063971) (lf 15235063971)) (node (lf 114362498449544) (lf 134706147213400) (lf 114362498449544) (lf 114362498449544)) (lf 15906463915)) (node (node (lf 139275) (lf 9150287705672744402968) (lf 139275) (lf 139275)) (node (lf 12550758563) (lf 9150503897146556252218) (lf 12550758563) (lf 12550758563)) (node (lf 14966972615) (lf 1071957875780075532) (lf 14966972615) (lf 14966972615)) (lf 2007251)) (node (node (lf 117108257235091) (lf 774704906270769180) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953460881) (lf 8855464095949909688410) (lf 12953460881) (lf 12953460881)) (node (lf 135254830104726) (lf 82470352125974) (lf 135254830104726) (lf 135254830104726)) (lf 3195149)) (node (node (lf 981886983952629915) (lf 9150449846254446313516) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 532528) (lf 1103475377529241626) (lf 532528) (lf 532528)) (node (lf 123710025212113) (lf 114361558171728) (lf 123710025212113) (lf 123710025212113)) (lf 3244369))) (node (node (node (lf 11074117765) (lf 954868683179196480) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565667) (lf 123158187999296) (lf 125905692565667) (lf 125905692565667)) (node (lf 981897982156300482) (lf 7674638242969750470664) (lf 981897982156300482) (lf 981897982156300482)) (lf 16175177901)) (node (node (lf 1695879) (lf 8855247886883911794712) (lf 1695879) (lf 1695879)) (node (lf 97318390243469) (lf 8412724209487914467392) (lf 97318390243469) (lf 97318390243469)) (node (lf 16174948557) (lf 675621313871790100) (lf 16174948557) (lf 16174948557)) (lf 8523800679)) (node (node (lf 7822230220957885309074) (lf 126454307012636) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3557179412) (lf 9150666049822886068324) (lf 3557179412) (lf 3557179412)) (node (lf 51683154083866) (lf 828755801064947750) (lf 51683154083866) (lf 51683154083866)) (lf 3326229)) (node (node (lf 121506572181645) (lf 1116987274044571692) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235326147) (lf 134702523793446) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 999910174259609674) (lf 15504007331) (lf 15504007331)) (lf 3162479))) (node (node (node (lf 1188959098322862084) (lf 1008922871206674439) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15503515811) (lf 125358553464916) (lf 15503515811) (lf 15503515811)) (node (lf 130305886871693) (lf 6493920523659648335884) (lf 130305886871693) (lf 130305886871693)) (lf 16040911023)) (node (node (lf 1187977) (lf 8043645190834743672856) (lf 1187977) (lf 1187977)) (node (lf 4228243495) (lf 8855446073854818779212) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 101165002588180) (lf 14295916739) (lf 14295916739)) (lf 2105581)) (node (node (lf 48929945346069) (lf 9150593952646429409308) (lf 48929945346069) (lf 48929945346069)) (node (lf 16711622809) (lf 1103492968507588616) (lf 16711622809) (lf 16711622809)) (node (lf 14832853205) (lf 1071957877793341482) (lf 14832853205) (lf 14832853205)) (lf 3211559)) (node (node (lf 12819095703) (lf 7527136372163099492404) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289283) (lf 1103496269726875696) (lf 117111747289283) (lf 117111747289283)) (lf 1099008066820014244) (lf 954848888546885643)))) (node (node (node (node (lf 548899) (lf 1116991671687872523) (lf 548899) (lf 548899)) (node (lf 1008893188419813520) (lf 8412724202890844700724) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 13893165251) (lf 134703328591940) (lf 13893165251) (lf 13893165251)) (lf 1108016365720617126)) (node (node (lf 95118293082253) (lf 1117024658043895920) (lf 95118293082253) (lf 95118293082253)) (node (lf 90067113590792198824411146) (lf 131956831289446) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 738667311682322444) (lf 6375989323) (lf 6375989323)) (lf 9445818464107209818288)) (node (node (lf 1220629) (lf 8486529178191163850776) (lf 1220629) (lf 1220629)) (node (lf 11879702701) (lf 9150611997831264501844) (lf 11879702701) (lf 11879702701)) (node (lf 1098995421161226388) (lf 765694405930991638) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3227907)) (node (node (lf 87421711769747) (lf 105564659515436) (lf 87421711769747) (lf 87421711769747)) (node (lf 96114251527134608856825886) (lf 1103478675661520916) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123710025195679) (lf 936853188446388286) (lf 123710025195679) (lf 123710025195679)) (lf 3162439))) (node (node (node (lf 2483101701) (lf 16107044875) (lf 2483101701) (lf 2483101701)) (node (lf 12013887651) (lf 112162668904506) (lf 12013887651) (lf 12013887651)) (node (lf 13960249480) (lf 6272523563778688778248) (lf 13960249480) (lf 13960249480)) (lf 15235375275)) (node (node (lf 647185) (lf 8264916047727113371672) (lf 647185) (lf 647185)) (node (lf 26941055131661) (lf 9150611983537613340730) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412365) (lf 7453367388276404027404) (lf 53331750412365) (lf 53331750412365)) (lf 2023603)) (node (node (lf 86321931657349) (lf 8412526031313100505116) (lf 86321931657349) (lf 86321931657349)) (node (lf 8855301943827497320592) (lf 8486529217773582450784) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526963769429) (lf 7674638252865355120666) (lf 66526963769429) (lf 66526963769429)) (lf 3326221)) (node (node (lf 15944730714125) (lf 8855392013067104190508) (lf 15944730714125) (lf 15944730714125)) (node (lf 17248559295) (lf 1103473179177041956) (lf 17248559295) (lf 17248559295)) (node (lf 17248821471) (lf 130854232637544) (lf 17248821471) (lf 17248821471)) (lf 3227993))) (node (node (node (lf 13221798021) (lf 1035933476472012864) (lf 13221798021) (lf 13221798021)) (node (lf 15369347237) (lf 136352327729216) (lf 15369347237) (lf 15369347237)) (node (lf 42336231399437) (lf 101164197281800) (lf 42336231399437) (lf 42336231399437)) (lf 1957999)) (node (node (lf 927837191354318982) (lf 105563317338136) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1062946280693907620) (lf 9150611986836148224064) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16175079633) (lf 828752501322055700) (lf 16175079633) (lf 16175079633)) (lf 2039929)) (node (node (lf 1237015) (lf 9150422815860589019164) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 1080990362862747750) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610379350171) (lf 891813892429758502) (lf 122610379350171) (lf 122610379350171)) (lf 3277079)) (node (node (lf 4228112411) (lf 116560312827956) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 134701315194918) (lf 14161633475) (lf 14161633475)) (node (lf 57731139264549) (lf 130849266532440) (lf 57731139264549) (lf 57731139264549)) (lf 3252619))) (node (node (node (lf 1122437) (lf 1117009263874179083) (lf 1122437) (lf 1122437)) (node (lf 12416508069) (lf 14228111444) (lf 12416508069) (lf 12416508069)) (node (lf 121510062301325) (lf 7305577262904345001996) (lf 121510062301325) (lf 121510062301325)) (lf 62129856913457)) (node (node (lf 1712273) (lf 8265060162915189489688) (lf 1712273) (lf 1712273)) (node (lf 11879702695) (lf 8855464088253328293964) (lf 11879702695) (lf 11879702695)) (node (lf 1728659) (lf 855765298966937620) (lf 1728659) (lf 1728659)) (lf 1941725)) (node (node (lf 48380189507592) (lf 9150611967044938924060) (lf 48380189507592) (lf 48380189507592)) (node (lf 34088820293674) (lf 1103512759717183496) (lf 34088820293674) (lf 34088820293674)) (node (lf 15101305037) (lf 909820589123387434) (lf 15101305037) (lf 15101305037)) (lf 3326247)) (node (node (lf 12953313437) (lf 9150449850652492824628) (lf 12953313437) (lf 12953313437)) (node (lf 15369609413) (lf 1103512762401538096) (lf 15369609413) (lf 15369609413)) (lf 61029942616103) (lf 918828887084204043)))) (node (node (node (node (lf 1335429) (lf 12885426187) (lf 1335429) (lf 1335429)) (node (lf 1008911880117485712) (lf 1008905281033994292) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 1892551) (lf 134703462809670) (lf 1892551) (lf 1892551)) (lf 66528037642343)) (node (node (lf 112710479093893) (lf 136347898544139) (lf 112710479093893) (lf 112710479093893)) (node (lf 102816082665643) (lf 16107159664) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449862223) (lf 7453250294686092181516) (lf 7449862223) (lf 7449862223)) (lf 974931)) (node (node (lf 29138736029701) (lf 8855473066865280729112) (lf 29138736029701) (lf 29138736029701)) (node (lf 16174686383) (lf 1035944470984310868) (lf 16174686383) (lf 16174686383)) (node (lf 14967005335) (lf 855785094336987158) (lf 14967005335) (lf 14967005335)) (lf 3326211)) (node (node (lf 120407060603027) (lf 123156845821996) (lf 120407060603027) (lf 120407060603027)) (node (lf 105565935583406) (lf 1103490770289606676) (lf 105565935583406) (lf 105565935583406)) (node (lf 14967070879) (lf 1071961177267748926) (lf 14967070879) (lf 14967070879)) (lf 3293511))) (node (node (node (lf 4630618117) (lf 1032203) (lf 4630618117) (lf 4630618117)) (node (lf 55528894275619) (lf 125356808634426) (lf 55528894275619) (lf 55528894275619)) (node (lf 12175256455500754599946) (lf 7010429355525432049672) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 129757540335786)) (node (node (lf 647215) (lf 9150359763266782461976) (lf 647215) (lf 647215)) (node (lf 26391299309580) (lf 9150503900445091135552) (lf 26391299309580) (lf 26391299309580)) (node (lf 12396716465226540220432) (lf 909804096448970764) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1108019663920054450)) (node (node (lf 117108257235077) (lf 810733703289798684) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550840499) (lf 8855473106447699329120) (lf 12550840499) (lf 12550840499)) (node (lf 1549304248956297300) (lf 8781587012478017601562) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3260687)) (node (node (lf 1946320908) (lf 8412697176895033917484) (lf 1946320908) (lf 1946320908)) (node (lf 1153027620231119024) (lf 1103489671851704356) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1859683) (lf 999903577189843006) (lf 1859683) (lf 1859683)) (lf 3211615))) (node (node (node (lf 581639) (lf 105562176995392) (lf 581639) (lf 581639)) (node (lf 125905692565637) (lf 123158993305676) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336164282380) (lf 936823496263729160) (lf 42336164282380) (lf 42336164282380)) (lf 13503521126143398363182)) (node (node (lf 5435957261) (lf 123155503644696) (lf 5435957261) (lf 5435957261)) (node (lf 1433647) (lf 1116998269160849472) (lf 1433647) (lf 1433647)) (node (lf 8855446076609906966672) (lf 7010510426915794632724) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 8121139288)) (node (node (lf 1252017190694215686) (lf 918820094346887196) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 1098977826827436180) (lf 1103463281693196296) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610245001371) (lf 999900283486847014) (lf 122610245001371) (lf 122610245001371)) (lf 3195163)) (node (node (lf 6375858207) (lf 126455917625396) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 1103489672254357546) (lf 55531042086981) (lf 55531042086981)) (lf 55531914428452) (lf 864774700399067160))) (node (node (node (lf 106507) (lf 1080983764853276683) (lf 106507) (lf 106507)) (node (lf 12416508041) (lf 131956025983066) (lf 12416508041) (lf 12416508041)) (node (lf 8707854109071898132676) (lf 8191020978444014092300) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 62129789796400)) (node (node (lf 1812111379) (lf 918817895323631640) (lf 1812111379) (lf 1812111379)) (node (lf 12819226795) (lf 9150621000632472748108) (lf 12819226795) (lf 12819226795)) (node (lf 48933972369477) (lf 7453367392674450538516) (lf 48933972369477) (lf 48933972369477)) (lf 69826908110910)) (node (node (lf 10268893321) (lf 1035913684658733084) (lf 10268893321) (lf 10268893321)) (node (lf 105015911276715) (lf 1103475376589717516) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832738461) (lf 101166881636400) (lf 14832738461) (lf 14832738461)) (lf 3309867)) (node (node (lf 15101075615) (lf 8855355988668131672116) (lf 15101075615) (lf 15101075615)) (node (lf 15369543813) (lf 134703731900490) (lf 15369543813) (lf 15369543813)) (lf 4353927054535982596166) (lf 1026915279751708683))))))
set_option maxRecDepth 524288 in
private def p32555 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd821acc6c706b11ba636086e89c571b1c7154dd980ca37627a7c3071d851de63bc82989e9b018c0f1818102d13a060f1806302f23a027a5c5d1005d3d262c486fc9e8f11e46fd4f4580c6078c0bf81689e870acc74947198102075c1ba810100ba0bbc11387189e83195423f4ed383ae01747694719853a1c643be4f3f8b423cf627985689e77192416c4f398de20efa3d4c78d0f513cde267847e8ebb1f643ae4f3580fe037415d803d01153cce01584089e6307b478d4f2f820a00ba796c06503c605a2795c1e301ad3ca601684089e4f05942984f25883e14c23bdc77b05393c8e1c98a9e8e7f19ec260426780ba099a060c73f01813c8622a8af49e3f03e478ec4a301ad3c6e07c8f19894a035a78bc4b101ad3c5618e80d69e270c7c06b4f1181e2035a3a5c7d10e953c3e33c84be9e1b135c34d4f0b81061cf2784c7970e413bae02c8eea9e0f03b40554f0581da029239dc0c10f4a1cea781c3c7087d3c0625985349ce70ba47394eff8f321e963ed87a49dfb0bd406b473980b2030439c87d90e4201bc003815a9df70cb406b4ef981ea085a77bc051014d3bd603282f701ad3bce02780ac89a3134406b4ef18066023a777c7250ef93bb607084950f353bae1898e371ce53ba624680591d45103e02c840e9dcf030439c87d90f5612fa3a1c743018139d602c8e748b231bec2c84ee580a20292771c7250f5d1e6e02c879a9dc31ce40604e7581821ce43ec872100dd056e73a826680e701640ad807280d7016403547518e4a1e120adc7210fb21d440ad4e9f80b201ca035c03700d539fe02c803900d91dd602c8e9f0f8a1dd41328013000e39fa74fc0590e521d6474f4edf883e185276ece970ec11dfe3e2877e8f271f5c3c94edb82063a1a3d0c78d0f413ac675880c09d130dd40608e89031d37fe06084c11bfe1ce276cc2fb0d213b5e02c80db011601b476ac7250e613b4e0808158852f0dd414b4ed181060a5a767c39307553b363d9878d0e6d1cd63bf87c50e693ade07582cf1d6d3b2e271853b0a111d063a080c09c6b0cec1a747798ef238d41874ec986760df2763c61d0db93a4e0748e928e8f1d1c3ed87229d8b0cec1bc4ec3894e035a760c4b30b413a560738e949d7f03147344e8780c607bc0b4477b81823a1c3bd4ebd8fb21de275dc3a906251dc63eb87708e4b1f5c392473d80b61cf275cc33b06991d5606983a68e7b030439e87198e321d540b04e9b8ef63a6c188472f8fb61cba736ce6d06213ade02780a49d4b020c02e82271d4a0a643b78eb58fb61dea759c05d1d493ac639c87d90e593abe07684751d5b01440544e95808a02923b6c045008e074238ecb1b123e14ec5aa47158eda1dd438a871d0e421e7c74a4eab8e7a03023cdc0c10e721cf438a87190e421e6c74ace9500dd3aa63eb879a9d4f1dd43e2879e9d4b089c1334ea3878e1052750c1e5074d3a7e035800502b13a76045830f0e5e3a6e3ed87829d33128406b4e978fae1d523c3c71d0f0d3a56004840e9d2707247344e918fb21d42742c05b1d0939ae03580c11cd61c823b1c7d10ec539f673e876c9d1f07540ac4e8d8fb21db23afc7db0ebd1e5e3ec87969d170304744c75f1d0f1f6c39d4e8582023a0e060873d0e321d540ad4e81820605a23abc7570fa21dca73fc15900d61d4473ec7d90e4139ee3ed87469cf310a42954e778e3a1dd273ac77501821c743a04e73844e0992738c10b036539be1878e6d81821e04735c7d90e7139a602680a49ccf031c1d34e658d961bfa731c6cf0dfd0e8636586dc873f0e84068839e9cc31b141fa857b0a251b9e36286e6846b08cc11a86be9cbf01f41484e5d8d4e153a72dc099091106e60c681b89cb31b2c3804e5789b6035a72ac3090755394e712802e9ca3138c2a74e4f8d8a13ac2be813b0a29393603e84348dcb1b043724321866a0c8406b4e4b8d5a37ba724c2ff056113a627184e907c200643c787d90e25391e3238571088e11fa722c6c30bce1bdc2894e43845a08ac1c64e418a4a147408a4e3d8de215d471e4e3f8de215dc71ec219042e07941df4e3b86aa041c0a54e17891e19ec70b453387a214ca71cc6c706c60d6257ec17915ef040c0a54af595ea2bdc30d862115fd2bde581861d15f92bd657c8af70c3e2bd2375c7070dd538de3b68e358fb21e02719c0c5019216823c5c7d90f1538c606480d3042d000600480050002123c206815b1c5f1e74716c7d10ead38ae19f83589c53079c2d04e27819e00ba712c22d045e1afa711c6d30dc9388607781e302fe085270fc6910d360bec70ec4b301ad386e2bb84849c331acc35c852e9c2f0024000840d1c0212fa384c7090dd5385636886e89c27161c2d54e1181de078c0bf82168f7b1f643de4e0f82f23836081814c9c1715dc244421f8186032c10d4219843e031410c4e098d821baa703c0d10435381607a83369c0712f4700c7971bff1f643d54dfd85f619c2299c4a9089d14b629986b50a5937ee2dd85b90df116ce2d985af0df137e60f38215042e1c3c2d886f89bef10942964df3879637ca6fac4a50b4137ce23182618942113a128c26104a200ba6f8c53d0dbd37be2bf86f89bdb08c41584deb8d5e37a632a8de78aee1be26f2c60b1bb1378e26384d901ad378608981ac9bbf13bc278802e9bbb1b7c6edc6a10699376611882fd04e5) (ReplayFast.packedGroup 6 0x422607680a8a10f161c2d450858ade13b428a508387be117a840c4ed0a3141fe1c9837aa0fb01fc04182bea0f706840e850798e1a0cc4349507787f641d62758516a0e714dc36f507184b60d82837c53b0dbd41b638785bca0d703d42de81e71c3d41a638586f8a0cf13ac28a50658ca20fdc7e55063854e0e32830c6210db9417e2e28638a0bb15c42238562a0b714dc8284e4587f6391282cc081010a415e2c38550a0ab01f421b505381020214816437d8d4e0df2828c6cb0dbd413e17f83a2a09b142434f86dea0971a742ed5049828a1462796c5c91e59411e0d0904589e6159277dc31b1df5410e10481f901ad41060a3835e857f0c3415f503f824606f281ec2a70c7540ee2e285e8a0730a9c1c35037810a01fc819503586460efa819c4bb08b940c6040807f0375137626e80d6a05f051c28a502d89c6154a815c05d0f3e3aa473b8eab001e099a814c0e901ad409e2b885689f8303dc7e050258e5e1e626c3c1df03ba346268ecd8703b63472811c3c72043105480fcf0900dd40760f380f71e313a8e02d8ea31c5e058280dce910e59406601c901781c201ba80ac5cb0c71404e06e8457007e023a808c045014d403e2ce84f30ac540360f4810b0355402e32a8486a01315746f050078cea17d432f50058aae16bc2d0500382220cfc0d550018e121bac10d4fff83b60562777c0e105d2089c7774ffd89e615b42c985629ff704140f081c103553ea63228fa89ff306ac0d781130ac53fde15a82251d353fd60f183b304393fce7f68e930392013416882cf04323edc3628dfa9fe3079410e4fef9e5638827d2cfa50ce13d2e2e98f4a8c03180430386be9fdb0ee407a8e930392013416882cf014e3edc2bd86c51fc13fae2be86f89fd30be419b4fe787aa0f4c35f4fe588e63f82744c08305d63a223bdc08305d60dd43bd4e7d9cfa099a769ced30eae0992739c0fd1ce61d5c0ac4fe3800a01c27f0c3bd0df13f7e27585129f9307247e44f7785a23dda7eec1ef07493e9e0f1821484d33e9c1344fdb8b6a08727ecc03308b23f5e0368fd59daa02327e9c72b0f6613027e8c17d02953f3e0f881689f9b191c31f4fcb8b8a179a7e4c17904293cae1918e948d1f018c795468d8d1e1a3437c4fc78b82177a7e2c0db006601b27e1c2ed1d553f062da821a9f7f0dd4175875d1d7a3ef4009829c9f7b0dd40eb818e9f770e6c06b4fb983e638727dbc14d02aa041c1ac4fb58ce2172c31f4fb389d639827d8c3c308193ebe33380d69e9f07bc0318f4e9f5b12cc7c74fab85c617dc33b865e9c3b0c1c70e4fa98b8a18fa7d3cea708253e962e586149f47190c31f4dd19d3e3b8c25e4dcf9ba2127c6e74fa18eba06427cfc45901193e7665c85fb19853e6e0368f998e423a447a8471b82b238b438d4f9786760dda169c2d30df1073e07681cf08ee029a7cac02904c53e4e098824b005d3e4628281269e070acc7814f8f860e19c27c6c1f31eb13b760ac8edd03213e2e31f85c50ba6098a7c4c7211d3d3bbe15b80331ddd3e1e1b9818e9f0b38941314f8380de39f47394f81806e01ba7bfc6c70d820dc27bec0e11d3d3dee0538f4704353de66fd821c9eef11e40544f75820605a27b9c3071e2d3dc632482d69edf133c34d4e9b85c23a6c14c4f6d8c8e1be27b5c029021a0d6c1314e4b87ee194472585e69ed30c1c1ce4f6787220eb27b2c37307520e72777c2991dde01b23bcc083056a08943bc4f6381ee085a7b0c08b0e623d7e392806e879f0f3c1e686be9ebb013c169847d01513d6e0ec87ce9eb30c1c1d24f579d2205627aac7051c113d4e1db839e89d3037401e82bb09d13cb62e3802e9e3f3a5c0b04f0f8ee638b40b04f03836a0292778c26b1d4e105274ec10102c11de6170877889d301fc74e415b80ba056a273c4e709d13bb60728f0e9dd702147764ee185c63baa38ac05f0e290a5e04182969daf038c25e4ea5810a3c0a2c8c49f0b213a8e24b8ea29c7f01fc76b4e1781ca385a71ec57f1c7d388e2be8e3c8fb7019c78f440f891e103a3ecc07f1de11f5e1748ea480df0164037407180b201c2036c05900d9063e040818e84cb0174132408f80fe023a14cc083053106460408190832b02040ca441180be1042045c07f011510f6042843c881b017c206441580be1052209c05f082509a602e826884d70174135416180b605820aec05b02b9057e02d815e82b3016c0ac443b810a10ea046c07f0119024603f80908fab12ec22d429d81060a7221fc085087d0a6e041829a832702040c947d38d82388a3e8c1811e591c5e3eb87168f931f5c3e447b78fae1eda3b5c7d70ed51d263eb87488f9f1f6477047138fb21c4a3e6c7d90f9d1e8e3ec87a28f1b1e343ea47cb8f1a1f323e3c78d0f8d1eee3c687ba8f671e343d947958f1a1e523e2c7c50fa51f0e3e287ca8f731f443e147918fa21ee23b4c7db0f211c7e3ed876880331c7c00c471b8e36006238bc71700311c4e38980189ce701747394f5182023a3e02d8e8e8dcf1b4c37346eb8d821baa70ac6c11c2938ee0298e3a8e131b0438445e98d8617a21aec6c706b90d7e363835e9bcb01946f2427380ca09ca28ac6c50a2905a603181688bcf1b0c2f345ef8d8617ba2f5c6c30bd517b636185ec8a371b1428d45178d8a145a289c6c50a251466362851886b71b1c1ad43618d8e)) (q (ReplayFast.packedGroup 6 0x16f2407c811246e204c829880f0dee1bbc04080850aa6154427085832473427c91185bd1d0237da91bc643102a40dc91ac647101948ce276909ea4631414094522f8d761852916c5c50c8a17a2877d0ef0c7548ae0708714a4530cfc1c450218786104238ad0210e29489e0f985a0a44b014c0a94ab58c42187c55a52238aea145257fcb1d07be2bfa71fc0331c7d063e089818e9c3b01840738e1ca4431d5c0af521f844648761778264a023039c808521b89da159290cc1ed02a9485e2e7802ea42b14dc36d52138e1a1a5a21dc3c508a610ea908c38d074d158608985610365483e0e08de09f93078c0748fc8a41b010c2ec83e2a41712ac2af85a09d0f042c74352098c8e17442228638a40f15e48eac70b23a9481636a860ea40708a41394ce5854e0b5a66bcce5187a0a0c66b4dff85ca039433d8dfea403085c8b98214a31b17f48c651ff8e621dac12251fd8386029a8fdc55f035947e635786ab0a6947de03180670a5a033c06590850b4143fe87f8530a3eb03f40ac51f383ba0562274c2bb05c613a48f983a90e621dac121834b06e147ce15d808aa3e30c341d751c983b647228f7c571090947b62be9066a3d700ec0db8126a3d3019c03291e78daa18528f2c2bb011d43061d890c08f8f16343e3875aa3c71d0c3e3858ca3c3088c13245ff8cb217fa2c7c75b0f8e163a8efc6bd0d6e14d28eec58321d9476e1208350a3b317dc8c74eb385d23aca8ebc71f0f05475632786f8a3a7008c00d86c70d8a05428e8c6a1069d473e3ce8ea91c5a3aac0068158a39b170c2f451cb8d721acc29851c985de1dd230bc70d0df1184e30b86b30c25471e2bd9066a38b004420a51c38d1a0a428e0c6cb0df946fe2238638a37b19540518488a377088c8c851b9878e10ea742c1d51d0946de2718506a043005c0039020a36b114420451b38c96179a8d8c03900da46be1f191ad8ed21c8a8d5c72123531e5c2065025a04a02328d3c1210a19469603380610869468e3a88310a34343b4369919b819e032c0338063233616828cfc06700c613ac298519d8d9e196437e519b89e614c2787cf0f04cd46662b986f8a32f019c03291958b8618528c9c6350c6e183a8c8c2e302b51c5638a8266a31f088c8c6c2f104cd462e0a8814b0afa144a7afc4bd1ebe1eba8c4c66d0b96183a870c46b0eff0f2c227455d81fe06dc0c8418f8aba06ca002c375056e1dfc0c78005002643823bfc7650ec61dfc3998297000e022a8c3c54b0329438617090e09d3b075474e518589ea0f6435f46998abe14ca34ac6950dde1a628c1c1db02c144c6898865ea303101c02985eca2ff18c435f517d8b7a43b46f1517ba2f645f4454812112c545f608d8123120545ee4658937023a28228bcc8e30c3a23828bbc6cd0db545d631083a0a2e71c3c37c51718d3e14228b7c62122db17748b5c69d0db945a60f290dca2cf1b2c36d45038d46140c2ef5165888e121a8b1c5c10bb545862e282a10c75457e37886ef088212128aec5870a99456e32a80a305b145661f683ff005d3cce00e8f32a2af0144056515584a60d828a9c3fb086539f673e806ea2a301f4149514f8b821aa28a6c3df0bb5452e1ef8506a29315fc242514786621a6a8a2c6570dfd450e03e9141883e10ca89fc6650d2544f6090834ea277048c1a751398dee0b6289bc11703a13c9636a8f24a26b15d483351338cc644c63e28740a25f14dc826512d89c614e40908508a25713b42b451298066408e24a9022a24f1b1c37c51258b0e153a891c03300da3b543ec51218dda08de11b82390d7d447e24a83c7223b105477f843ea23703e426f4499893244661e385fd0829445e04284970f9d445617781df1d55090e1118242a2270d94888c13d06c1443e2d2858ea21b03ac16380a8a21703d4866510981ea441e0f380d6a20b0bd4162910384560ac287bc6cd0db943d630f86dc87ab13d429183d50d7d430687a837121ee079410a821d073e44142da83a5019a0bfc1c681c1033a0d7c86082590496440c21a510583ca0e7c88280d50749441687681e521ba0e340e0819d06be3d3412c824b0a5a440e20c802ea1db018c876502f89d640ba880cdd9051943fe35c8614a1fb138c28450fb88aa114c63a50f9861a0eaa87bc33f073d43d60f290f3a17e0872878cc7d02e23192860c28506be4302877c6410c8e113a876c0670a5943ae07b80e918f543a6247901f0825439e15a8ed0a1cb152c21d50e1856e4382871c05302a1438604587351da1437e30582729f3700cc06d8f9a9f2301047c850dd85fe035a86dc6470c75436601a90d781c601b286ac5050a811d1e282874700d9434e07e810118cd1d1e3a38126a1a304440d950cf9fa601b2866c1e501ad432e1d890c983ca031c1d250c7806a01b2741c05b1d05431602b802ea187089415c8ed0a1830dc485fc6d30e0e1b9285ec2e1044a0ad414c50bb893a17d420a50b98cf20c4a85bc1eb0706413a85ac3831c9142ce0448460a1630e4414a8386a15f0b44856c0eb015142ae2e085dca1530db438450a782720d6a852c25306b1428e0a0836506b542862ba86f8a13f15d42894155820a06aa0a7c155003a053a84ec5130d72179a84dc2ff074942662768512a12f190c37c509581da137a849c7050df1424603f8083211f0904160508d8d4a177a845c64b0d35) (ReplayFast.packedGroup 6 0x1a529b6c64d1bdd4dae10380d6a6d309048b7536780a63e522a7c69f0a9d4d9625d85aca6c714e4090923aa6c304841a8535f8da64d761b786e8a6b70f742ef51d1a3a21c0209bc137013e07429acc3370519134626284d09e2f019c78b535784820d329aac12123b544ae2be81a122554d4e2978531095e16829a8c04d02a14d3e88d8434a69b03dc10e80d309bd4d2e27a841907b54d261b290a6a68f14e42d4534584b617aa9a1ce7b0f314d062c3818b1ca14cfe02881d0a67b45642f3509b871a426c1c4467f861a19fa99dc6590cfd4ce617a83869dbf1b5476f5337883e10d299ac26f0c294cce30a933184f210ca971c53b25c54cbe20f9204a65b195c2c191c0a657192c2f7532983a203a4054532780960a32992c6df0d3e141a991c25d0bdd4c863668a7096232c4429e890aa63f4c5c1c34e5b81ee396a974c6cb25d14c760f28388a6370fec988531987124c5e1a28347005d4c560e880e90439172636183450b921afa989c33906994c462be8fdea61f09e43095137810e44da7eec389071a0bfc7ee530d847a17aa22ec4bb01121172340c659061a1a02985c5c30bd54c2615d8350a60f19442f353058b0e1c02981c27d0c25100e2bd809f08061222980c6c50c9a15ec30b52ff8d760e1a97ec5c9049a17a297dd1d10dbd4be636586cd1601093e2e4824f0bd14bde04481baa5eb1b5435f52f38d921b7a978c56f09da015c977c0530a314bb632583d8a49b193c9264e5b8afe396a975c7c50f3d4236846834ca5d31b3454d52e784823772972c4cf23794b8e090904ca5c30f7c28552df8a6e2a1296ec0e901494b6e08e88d2a5b31aac356860ea58b15dc96252d78d6e1aec30752d586661a6a969c6cd13bd286629b8a189cab0e4472a52c9896a4b22968c331077d4b3638692cc9db33b6434d52cf81a20852966c3311edd4b2e19980d6a5930ebc184869aa58f090492552c589a616f2789c3331e254b0e36a841f0a554b06279852aa57f09047e348118ae6204295ec7050fa52cf68978b3ca577135c34852b98ae6068437c86af0ac90b0604482c0a56f022422f52b5809e029a959c32705ad45de30e9176a25f048c89752b1847a0d32957c293255b404416e52ab89f606a42b252a9810e0b72763c6cb1d8d4a9e25a869aa54b048c91bd2370a154a8e091904ca5431af41c4529f885a012c21a52498796492294ec38703d606b294dc3a5070d4a66040807f207d4a5e43c905311054a56740852ca527161c72c529181a60e92797c5130a2a0f2c79750498af6100c824528fa46a1b7a946c10502954a2e015802102a14a26365906ea50f1b0438386f8a50b13d4017528386120eba940c117069d49fe0fa80d6a4ef048c71a43d987b249da93ec4f7005d49ee30f83a0a4f31b3487a52778796179a93ac6210cfd49ce8e886dca4e30fdc922526f8722062c1c4526d824606fa935c5c10c36176a934c4e30a15499e369852aa4cb1b4c35f5263824604844585261805e0d1c92fc4f70d7d4576271915ca4bb039477350938d82424a92dc11d1d9544962719124a4b30ca416e525781a208722f6c32305b9101602b848884bf101412f85eca4ab0fe424452539302048c59052518cb2398a927c1e101ad49361959212a497048c1a8524984ae17b2923c3930759491612b85eea487095c2f452418246143291fc10502a548f60f0821aa477142491bc6a7069d48d636589e4a46714dc29c88d09ebf038c7af400585ca00127c9c2591f253a260eb8e888ef7075c3bd4f6b82063daa918c041246147ae30e90f68bff1b3c2ff50b981ca42e288ac05d2229443e248910ea1d3038c874500583da4012751c1dd1d45401e24e90069ce7076c7394ed385de3b4a776c4931dd93b860708ee099cb19246724ff581ea3fd28f2c0ff23d5461e01e91e4a2cb07648c3510b8ae24592121c03704853e7e06f8f9e9b0f0be48854d1d9b0e3472786c70b1e193dbe3268f6e9fb3037c7ec429785d60a5a907c4951d4916460ef8590902715cc409443b891a10ea905c1ed241547ee0f691faa3ef44d48fb51bd8afe46f28b0c64922c145be30d90aaa1bf0c1486f50478ae6411a7e0c1e71f8141c6325903aa0bf0d8c8384f7781da3dda3ecc0db0fb1402619f83869bdb191482f418f83da063a433c1ed2011073e02681ce901b0bf46f647e38c861f8c322888f101a1924400824110cd4246027826290cf01fc04182c1100121561438694902b17f438a48138342159a408c1a10fff159435e838c8ff302040418ec88feb12cc3f7c30101ad1f8e40688670fea204481b88130416203440888670fea191403f808508be40dc40987f904221924228814f042602ac40a917b07be1fbc08d87e28ff709048b747f9810a01fc408845f07ba40dc40986490dee0204041851b213e079c74984ed241e323c3178c8a8feb19243fa858310220204042807f20fa1ffc81b845f0aa2204c1ee83df0ff648cc3fc47f58c92191403f80830fea423c42a4867901a204443390371025219e40688110dee1bbc042807f0b7a12d422e4815810a01fc0418c6d0c5e31e23ffc6490c8a1ffa409c07f0106192432287fd211e2212408c6451022191c4334811a122192432387f6901b203491a480f8c421b82406c08500fe117432188150c8e203425d8813096a203c37b86ef0b26))) (q (q (ReplayFast.packedGroup 6 0x1ddc3e58622a05740ac20a8011292f005c0ad52eba5d6197aa1fc64b20f1409e322943e9e93111c813465b8cb63d22a4acfbb20123bf41df54938aca15a425583cb1f764c62a48c14106c1468e07091a300dd523e18292029e53015c7948262a32f13dc8cb86bea91b123425f548b8a5614c40f880d709b6522603d8434a90f015c13154858da61ba2a41d3cf005e04b41ad54818c2610a4148547f883e183aa3ec57509ae1c2c2de547b80fa4cda9b8c62126e151e626b8436a8ef050428b54758ae6424aa39c4ab089d26d635e86b70a5d22de4da88b70a6e22d2a38c9b9138614e445f49b58a7a14ec4da47bf8b1a06443af87bea8df172c308546d9bbe144a7cbc2951f2d51ae2268562a8d313dc29854678e1a0cc489f546581ca1244737546380ae4fba84ac469212951860319319021600ba915c2e32455517e3238dee9f7b078407b8e989e073ef47818296a8bb07140d6545b81ca0c4425f87b30f115166229920ca8af07748fa545589363ec2a29c48f1f6104a63a98e7b02515146079806103e63c62a27c495078e10327ebc4571fad08e615882390c71513608591faa89711a478380a7009e3392a24c1e30302085a3a3c0350e8d511e1db86f8a88b07740b05443878614141f0544181da128423480a70042113aa1fc5c50c75486e2b7921aa87b036c81143e38f260f8a979c23d051d20b62e5903c843f1b4c416821f10524bcc41c853d0a6e208c72787dca5e74bcc8d0883890370e4c40d543b81ca0ebaa1cc4390c71208641a84bb104150de1fd91b2905b50dc36a88312872033c06590ed0b4242641fd91eb105950e6414943728721b2403180610046006ca1e820302a650ec0c4543da0e61f82a1dc6c920e60dac3f05439905250dc3648df0a86f1b4c41c54358c9e1c341958692a80b40f415392fea07b192481e50b985ce42e2802c4a52009500e3219402a017028c80553998ae64e6279bc57b1e6d491632992449c3b07cc70e518781ba461a885c6472215473e2b694048fff15cc3ff424f8ca6093a84cc56f213113a606d84e89ef703b47bd448380b6473a240c4830dee1202742c0811d0950ce0248e52a6134c241d74329864e094c149431986520c6406b51cd84ae4732a18c2710c2150be2f392fd22b150b61a1835aa85703dc761542985f6442262bccef18ae05b46915259812e4962a13c4970a9646e2a12c31f0cd61a52a11c6b50d6e0452a10c31f0cd21a52a03d317005e04ac0ce84f7280d507e07380a8a83b171c1f985e6800b037400253b18ae64ec2a0dc6090d7d50661c988d4a82f07cc1d153b1a76215a480781ed01ad50560f2904ea827031c92b541183c206caa07c05502a150360c0852ca81700bc0ce9318a81313d41ed540782c60452570c53d15c150162c99044a807199431d525f8daa497aa00c80d274135ae32585e8995735ac6bf82b719554ffe2d0920b27fb07cc1c44995872626521bcc39306f14fee09c821c8fff067c3ff53f985ea0bec31d53f785ea0ac29fac0570bcd3e7e01f8f9ea7e70cfc1ad53f183d2042c0b45349867e4d229f7c3cb005d4fb62e2864b0c7618fc33392ed089d4fae19582dc87af0f5c22753bfa77e1c029f4d19b21d94f9e35d86b32396429c1ad852b03e204c40b453e58b8a192c6f6863f04564f4a9f1c44308fd4f860cd8564a7bf00dc87453bda77a33da9ddd3bb14ad4f7617b8610a7b70f249e753d98c964f4c6f653d7818e03141d14d459afe351415a8d6aa7ab17a435d8358a7a718fc33482b0a7a304c401753cf86820d0c01753cda5d21b7a9e5c4f327614f260f39314a78f05a42964da5884e3692834c57d1bbe00bc09985149cc715e48344b338e06398c599858716814f160519148a78704e41b053c18a6e28e29dfc6cf15314ef6693816d18b54eee1c98a4486ef0e4c1bb53b9959a161c56853b78af24a1a9dac10702121afa9d9c0c901a6087293fc20124fd402e2bf900aa76315cc2b1536d867628f2924c5c5248719249215197821a14c23bdc2270ef51ffe27d856484bf171432482a70c76097c8cb81a10ae61ffc7c6838aa32f492432482a70146095c16d4e4b812e0b6212fc5c50c920a9c31d863f095a1b0c9d58e4b0d6e097c0d085730ffe0e2c30b8fb9232e3eb212fd2490d860a9c2e286490c7e18ec25693ab1c961adc12f915b088a4db498b91971bf9492615385c50c9218fc31d84ad2492113a7ddc3991f754ebe32493ad8af245ca725c38d070e06640d0839901ae009c2278e4b076a456a9d5c09706520b629d4c01b004e0184033840908654e9e1b686eaa74b12bc21a53a388ce1be29d0c6d50c214e7e20c84349f9f14c47e7852aa73b1b2c54f539b8c3a18845145399834215a29cbc1f90382426a26ec3030511132e26584dca72b135c21a5393a5d21b6a9c8c2f907494e3e9bd8358a71b27341208a2ea71708f42ef53898f4a1eb29c3c57d0a294e1629e88e0a6fb14f44815335a0a22a52940d28120cd485e36a86bf0b9b173490b4f378c9a0fd479b45cf8b9e4cd2968c70d25a1411e0d0937d208d4e0e2be937f84824dfa9c0c5830b514dfe1a8834d022e1a949ad8518a6fb167c84d4f679ece0e1a9bdc24b04b200ba9bcc5cd083618529bbc41f08594db6386936ca6eb3b3425e537380fa10ca9b8c6df0d3a17729b7c33309b6) (ReplayFast.packedGroup 6 0x25f4a87803516e9543e35786ab2a1a14c40c0807d2a1e2da2812c0df289e115481255138dea544aa87c97d143a01f4739950d0a0a05ac03887210f2e543aa8bc6c30d821b1c512812312ed54561398288aa231c843cb944f022e086ca888bff0dea1b0c36283cb0efe10242af933eaa231bd4a88846b2a27482c0e855118f2e513c5ff550f982e260421a8c1f01ee137ca27846318455436a7e8e5700fa05ac4be84af0a4a54342828b75006a01c439087291d221e1c60b8bad084a543c6148c0f1f1a361c6198bf5075a42e2a86d50d006a1b1420f816b2a1a01c439387910a864c844be86dcaa1f076c8fa550d80fa25f45ba54fd92fa1aac357852f03023012747c0f505b939fe0718e7e9ce701f473985b51d1e10daa73d2e90db93a3e73985b503fa08142d1807d02d625f436186c529ce2dd4614803500e21c8474885930a4a2eb407e91f51d1e02f45da8f5f035a114479954e780fa39cc96ac5b5086939ce37a86ab0dda1abc2de8e73084a14aa739c97d1ce6141460b4e738b4601f40b5897d0a821e443938c1716ea01040384e1f8d561abc297496f92de048c5874a1d92fa4b540b5807d16ea00d403887211d22287470f81d303c647d45d64a1d82d61bb4379831f0d260c04182830717c62f641488c0f1ce606045d6497d9cae1b0c36086c712fa2ac49be8a1d29f253f4a7354f98d861b043629500943b287437686f329f153ce36086c514e9287672b8ab126fa53cc50e92d51c3e541e35586af03ce078c2974e1f9cae387c06b54f39cae1bd4376906b29e6410c0fc94fb8b3245f29bec6c326fa14eca83906b29f6542e48b95098c3e2462a83c53b0a6e48cc30e890ea6fb1b0c36294f520d6541430e937d16115416585853d120953f6a7e8a250c3628ba919c5370a76244250ec6c30d821b14a8086c10d8e53f49198a1ca9e71b0c36086c50d8e45eca7d94f3115e540e4b48121127953eea7a86210c3a53ea489c5370a76244aa80cb17164253fe30d8b1ca9fb1b0c36094e70242249430d891aa9f714ec48f4ab19cae1b0c35686ab0d8a1abc20f860f0c2a14c4295830503e212cc0b4801d0056035c03d843508661344204497d8d5a1aac4be8ab1083e09c430a4ab19cae2ac436186c10d8a29c454c8a8f0a6e1884543906b152d2ac64be86ed0d821bcc55892050c362a74a7cc31f291719a434952058d861b045494ab180fa187430f92050d861ac437686c50de61b1ca7a8a09063e1a4c1808307060a0e1c1468ab1259708f475c52059cae1b0c29b9205150a395c361906b040a25d2902c6c30d8e4814091906b144525f603e898112fa4b2c20f807d29da260472b86c301ae083c96a94f50a6e53e459c861d291553e636186c10d8a187c3108b4aa9eb1b0c36294f529ef187c3108b12a9eb1b0c36294f1962a187458d54ed8d561abc0b281e70a5d4b5637686f325a9522e20f807d1302395c37a86ab0dda1bcc357948b0a5e059406b917d167e4b5626d92d4a917107c4c08e570dda1bcc0f3901d2212035c34d820f167d4b2e03e8e570d561abc295901d0869481636186c70a6e048c50b49818d561abc20e852b094a10d24bece570d861b0436286c712fa2c5c512812324fe25da4bece570d561abc4c0920512fa107c29781e70d82035c93f936f29e925f6902841d083e395c0b2852512fa035c9b794f2a40b01f472b86ad0d561b04357852b086a129493f9205291653d24c0ce5729da260272bc6ab0d5e018c033853093031aac37686f30d5e53c425894f70a5e05944be94f31cae4b2c34d497d8d561abc297816512fa186c06b80f70dda1b0437980d724fe03d434d898092fb1b0493f897ca9ef53c425886ed0d821bcc0f3942b221249fc34d94f5a9de53ce36086c50d8e53cc30d8b21024628baa79c6c10d8a1b1c58e8123145553c603e86ab0d5e14ac21a84a50d5e1aaca458670a9df25f430d8980a9db01f435686ab0d5e47a420f9337203a14aa835c6f50dda1bcc83554eba8521a42835c4d720d63c3270fc6ab0dda1bcc35780c9083a132470f852aa9d3136c34d54e78d821b1c49081211455539607680e70869510e0209442a9c7172c31d4feb8d8a3faaa70c24122d9537e151838ca9bb090475c54db81de085aa14c4b32851204e2238812a9b30a2c146807d06e14ff60f693fca9af13cc1eb54d58ae2158a035c75100d525ce3108972a9a71b142b786f8a9a3161c8e054cf8ada15e40d6546d8afa51b2a0fc045283d53360279088a99744d42ba94c980aa144a8e6c6532399500e2e59402a98f11a40269088a98b04140848564a98715f428c54c18cca4052a5fc301285552f66c985fb1aa552ee928892884d70bbc1354ea79d4e4082778c5fb05de3bc2a5cc6d50b9e4de40174815893a20528d7c039078a115c8d794b781b601baa5ac5870a9e1bf2a59c57b0a3547fe01e82bb23fe461aa58c033011552be11b82b09ff307ac1c18ff8a95b12ac3bf54ab8a9206b2187c2b705c20c3a3a8c751061d3f460818fd0a9530f1c24a84149357263c71a89aaa94f020c0408c8a8e3331cc6328c6718d61c646364e6f81060b8415a8e6ea94b0b8418954a38f2a1cda9dbc649276d5286077949f83c608726fac1f11be94c560f1931495ef011c57b549d808e0542a4dc0ef04392d2e59b8b130a6e2d2aa4cc5f7231e)) (q (ReplayFast.packedGroup 6 0x320407780611bfe31dc2588e9d18da475c06b868f03ca078438c51d7a3c231ac64082fb18de039433d9587044e0ba463a8c692a52010c15a954b23ae09128f0d1e124bb31f4640842b084e31ec6ff8c76a3c332046358c8324ba561c8f0525d990219dcac851e198d254a4a4c4f73878a516274ec4b101de01848b4830118e6035c34782ef03c231946338e9d0eb239dc8f095a09e1f17ec2fb8c771ee6320a75dc1db00b63aec755873d0ee2567275dc00d001e3c3a71bc67901ca0b7c18182ff18d631b475d8c691d6638dcaa54f658cf24972768cb79091e124463b957118fd01ae17082b500d63d947684de58f2e37946ec8c772b4f17c420955a598e209dc63455a38bee3202ad0d58718d1567e00a801702b21d5c133479f8f3a1e7c7168e7702b2567600982669e230184788559b81060bac7555599830231c2862c3cf2189565e20a95958bf63202ac9c0ef21d630d4ac7c0372b1b038c0374dff81de0184247805f2b1e00441e38c792b26563425695950bf631ac18280d703a6079c0f28c7f18e616946ff9590ab2b123c209558fab1e564e64183952b21563e247840d2b1b03bc030848f0f3e3aa473b87af2b26563c637958d0e7d564e75487af091e12cc63f85a50e7e5646637958f850e31c239fc0e50e7d56362d28c7f03ce035c16f8301060a31b463582272b1717ec1335589872a3202aa5c2b50621514624e84129d773aecac4518d8bfa12747548771082a3eae00b918c9d77039417888148cbb02cc2fb8eb30eee1e341c886770bee0b8c7d5865d0926127c63d8c7f03e6552c003822718da0bfca288c3500de1ca43c38ebb0749552e33b85f705c6099c3bb87cb1cb21892898c2e300ba44c273ec5f71cfa552aac4cc352b0f0a1463850b998ca401e2928c7e9cfb000c0078e7c8e73021424687388eeb319487887748f8b560c6384395ab0e42e42fa82e7091e0e5420a879f0f8a401a1cac67905ce03942fa848f00be0044209879f1d521f0c3e287af1d56189433184c1072a162c72c55878bea123c3c28ea908254f7e9ef958584ee31c29efcc810bea4f7c63455839e9a06040858c6703ae31ccac0c3b121924302abfd18d18ed55be33c956eaafb17f41e1849d0829229e45188a70a6e22baabdc3f92af301dc21b557780a60532abac4eb0a5d2c2629d853d1611544632783272a212b0e5678537158555ceab98a95153647ac5505573a776265c8f58a4194a20e4c51f499794a60e4c5204995932e26544d455718a3a148c11a556f81ca3a6aab6d3c114ee4b6c29c853b169155ae9018292a5b74b6c4745569803e09caa87d3bb15414f069dd950f07264f04a9e550f949614dc5274b3396664ba437f54719732543c6014ac7958e256c09189f6916f22dca385567a2f2239aab2d2631215558e29095618a521afaaafc4911d054f862b993e0aabb15fc23f50fba1f63402aadd55b1a0a115c63d555b88b2114c63c5559978e04645c85557878642eaaaac0570811448e06d9122aaa701340a954ed80a21b0c36294ecaaa31eb4aa7c7a50879553602a8152a9db0f2ca76548d88a65232aa5c2f10e71433e07190ceaa93307408c8b9eaa8f04645af4ecd9d9a12faaa2c1a7245151be332946eaa873a0c2418965802a103249cc38d03d60e1a455c8ab12ca048449c541983da155c0d752dba832235a931d26325b624fa4cfc9db133e090454255418d7618cc908553f847a3392a9ec393147954ee08881aaa917190c9fc948a86bb4dec1ae553989d64bd29eac64b04b64f52a9bc4250bcd54d61ee94788baf175c354526d811249b2a99c53d20a154c68e78216aa5f19546f7552d847a0b52917c6b7245d54ae3e58776aa5331a42ec8c74aa4f094c9e150938c9e424aa92c12f02c60622a91c2c705f20e340f580d6aa43547c151931eaa3f00bc0d49318aa3b171401582a7068e40f47d4838d095a06a4227551b854e3394a8cc2db2a2703ac053551184a60b5aa7dc3070c753c267848a0e9143230c46d8123114153ce258868ea7371bb4379869aa5d7187448f506ba736288430f8a229e130f7c5004b1f87623e32585c0e301c22fba558cef50c2128762358ef692fb0f2420445ff8f2e1ed211fd2eb0825046608c897d143a141411f81210bfe0e8408c897d143a141411f81210bfe1b0c48e8ab123d6248a43ac0710e273c24a2745ff8d821b0c48d8ab122c6248211fc6c30d821b1c11f8a251562458c515423f8d8e1b0c29d9511119504664be86c10d8a1b1c08c8a0f0742284208cca1d12fa1b0436281192a26242208cc1190a7a53ca08cce5702321b1450e86c1161e2ac458586c323d62c2208cca1d0d8a236c50e897d0d821b145588119163e43dc592411faa0e0824a7d4119943a2ac48359519023e04644be86c30d821b1443b8b17164214fc58e88750f6a17fc389823f22dd17fe2e085db0b820f0c2ff551992fa0e82a89cab121ee2412a7dc6f50dda53ec06b55118d8e1b044688ab123d6233250eca1d06d6543e4be8c04aa1b3c2403854fd8b46137a701c48f1c06513aa76c46b08115396219843529ca39ce23a8ef69763109460b4a1d80fa28740b581170d561abc73994ed29fa543429881812a1e2ff45b4803500e21c8439187971cf6513c5ff9511170647945d895132899544625580e9212a5444217550f80fa) (q (ReplayFast.packedGroup 6 0x1d5c759437580463b4c07a80d6821f464463540c1ab22320a02ed45901f62de4085810d021e319c04080c1087e164464182fb060e0c041828c6f18e631b4635958706ea01743028c770a4a31fc74e8c7922ca125c745460581821644641830518d60c04636822728b21814aca82668c0b03042c88c83060a31ac0858c67060e31cc1808c6d06ea089ca2c87628b2303043028c6f05ea0bdc6368c6b0b221dbc30685f11d6518362c8876f0182181463782f718d60bd463682272afe03043028c6f05ee31ac0858c6705f231cc17a8c6d06ea04341c78e4118fe320437d85f7157516460858c670182181463782f918e60bd4636837505ee31ac11394590b2118163028c6b0e3230d402c810b18ce03041818c7305fa31b4ac3843f018e0204a2c80fb1da618343a08e8902c61e1c0da8743075208523a1d5871e1e3202302d587087e042c63380810c0a31fc24f8743186a568cac391bb2b411d0e21f948d190118163069587087e01740858c67010251647558525231a31da21fc0c1018e042c6339459004602cc0ec81d718fe31cc7dc87190606320c61a8c6b0a4a205463b40c18216319c3a18c770182076480340c180463b4c21f80d721d6030464191e118de19e424980d90c0a31ac0858c67010244c40608c830c0a568c63547438182320c0118ed3087e035c3028c6b28b20364300c719102a30d2060ced3018231cc085810f021a2de430095410d7d180621f86010ce219cc769810b021a0304639878d18f2008c06b80d918ce516407d83a7074a0dcc1d4832118de0c4c3c1875f22ca149c63f460196f23b4c085810d021e0304639878d18f217c4300874318ed1e3631a92108e87008c769843f01ae03643028c6b28b2125438c8715186910fe3a1843e8ef73aa4a274743818231ccaa58c7b0e3230d40708c6f02c6131c7fa443f8f8a122c3028c6b00ba042c633808128b21d0475587431cee3aa43d4877b190610fc2548c770bfa3eac2458414887f042c633808128b2122c3028c6b00ba1d0c3d4877b018231cc63c8c8309160204a2c805d0e861ea475587251d5210fc2a58c7f095e446463b443f891610fc1e383c518ee31d42138c350f1a3a7a3bdc48b096212cc2568c7718fe31e42a58ea48ec71dbc2c8ceb5053903062c880c10f36042c633860518d6043408787b900ba2de429386bf0c661dea060c5910f36042c633808128b2075c3028c6b00ba043408787b90e861ea4060876301f62de463f910f18f2152c8b2837518da18cc35f843f078e14a463b510f98ce017431a877b8ef631b23dccb790f7231fc24d849718ee31e474ec6312ac11ee65bc852518ee1ee424a8c788f7318c429386be818316443cd810b18ce075c3028c6b00ba0204a2c80231da6030424580d70f7231fc74e848f0a4a31da74ec5910216319c0eb808128b21814635805d0f3603040118ed3091643ac06b47b9892243aa3cdc0231da60364aa580d7094e31ea2c8c10b18ce181463580231da6320c3cd80d92a96035c63d84a3094a128463b8c7f18f2152c24c950d0b211e6e641810b18ce075c3028c6b00ba0204a2c860d01823aac3dc8ea90f3631dc2fe949708291e6e0858c6703ae008c769852518fe31f437d8591221e15242a58c7b18f21344299460d821a042c24f849d18fe390463b4605821e04340148b7904e61e6c63b86050c1a1afa3cdcb79021e043401482730c06320c2f8810b18ce5164ac0879b093a552c63d84a1094a31e463f83c70a9644723cdce9d0f3630d2ac0cb79021e043401482730c06320c0118ed301ae560461a8ef101e631eaac0c0231da6035c06c810f021a00a4139810b18ce51643cdcb790c06320c24e85f101021f143cd545985be008c7699459190600a4ac082730cda035c2f8959718ee02fc2098c710f4209dc395959318d1565eac0959128b2320aac8c02921bd5166ac082e728b1506e13986038c06506aac0cc6b05de31cc1718c6f2b02008c6c3558198d60bbc63982df1da60e9c1788c83095a31e42588c77078e12cc63f82e918da0bbc63980bf01f60dcc1c18c6722ca1d8475495968f1b05acac08c708cc717dc17882670eee1ecc3c68662ab13124c24e8c7b0fb631da207c5f10c16103c63b557189260bcc755522185f63c42761c2fb1d85120e241840c84d7488413555519cee3acaaa5c0e32ae153ceaa884bca1a7020c0428c6d0c6a31e2769d57121a631ac0f181e103ca31946338c7329e6552c7698e2d000e1c9c038548d85e239f2869d48d29e6434aac3c0e12ae31c6461a50d3a1a6078c63250d383ce31fcab88e9103c2434c8f955718e4255c4a464f0f85ce3c3aab8cf7d28b1552e0f181e118ca3d4463355298eb61e84209550d8f721e72a79c1e321e1523674e8c34a8b331bc8c8c27b18e13c3e33b83128cbb019c06b90dd06060be46368c6b18de020c1138f0f01c219748c8466385e2122c25784a30952198c63f8c7b18f2038c39c858b098149762fa950d0825478607a868ea3af12341e2843c9de309f4ac48c6e8e333a7438c4ea7860a53ca74ec27f18e11c6638c8c7c9bff039433d948c8e3347846358c8101de018492e8c750e3231ec2538dff18ee0f0c74e8c6d22d20c04639901d18fe126c7784e9d98d632046ff8c770bf6497463a8ea71d6537fe38c842918f51c6692e91e118d6) (ReplayFast.packedGroup 6 0x128c2ab8719186a3b4c306c65d1901155e0048c7700ce02d40b08c6b05c61c6461a95871da6122c2c8841521e231cc86e8c6d0aae31ec3068c83084a31d401c806d0e42320474685f71d65155e2ab8c7f016a058463582e32b0e1c6461a8591082a31cc0048c7700ce124c7dc8c828c1b155c63f80b502c231ac17195870e3230d42c8841518e6002463b80671f71155e05a816118d60b8cac38719186a164420a8c73001231dc0338ed30922127c24b8c7b190631e41838e988013155c05e80088aaf1c6461a80b52b0e058463582e30aad002638a80630c1a12540048c788c1b02d40b08c6b05c6561c30640098cc631ec7698e99016a058463582e30e3230d4ac388151906320418085fb18da3acc3bb8e8d0f421c842088009202d1c5605a816118d60b8cac38715190612743ab4715816a058463582e30e3230d4ac38c810bf63bac63c863518da3acc746872121e23a7a331c0b502c231ac1718719186a561c2478557ab2a1c52211c55703590e5601b806f0e423af485e416182c20bf46368305190602d4ac38c810cee56147fb8c6882c30194769816118f63a6463c8423072a31da211c16118f601947698f1c872b058463d80651da60e5478c8c7e872b058463d8065190202d438c8c351da6035c2538c830bea0b9c775826b84d631c20b0c065016a0c247698c8101ae05846408395084631da1cac0b5072a19b4641426bab06077463240b598de02d4640410f8b4a3f4cac640b5821e02d476985f70bf6320c63b826785f63c5a05ac719186a09ac031806500ce02d46358c7718e20a046348223006e01bc39087971d1a099c05f841284d709ac08744998f2e104a135c75919061c6476986631dfa035c636826b1d663a343908719186a3a7c0b5849921e1198e1788719186a3b4c06a848b0ec61c5463b87db095e12a463d8c7f18f219d439c866303b2077c1138c6718e631b41c19105044631a23b1c719186a164405a47598e3230d4769805d05f631ec06b954b091612c425684b318ee31e463f8ee9010a3aa4811803718d209d46358ed3222a31cc300c3b307490dd6256922082c331bc33d958704e608a41188c691fee31b2035d191095e019402c8ed318de149463290f106ea1c940b0806b01ad0586aa5830305fa0c146398c6d1906076c041957080d71d640038ed318de31c4300800700d61f44632406b8e423af40358c7303b60364063816104e63b44875406b818e09dc63480d91da609cc6ec822100d631b23acd5a5006e1d0e06c806e8e8308cc1394605ab0e001c76987251d3e18060b5816921e110fe39f8c80882b31940ed8774816b43c4632958718de552c63d8ed300d209ac3ed8c77016e02cc05a843f18fe3c6c0328c6b0bf6567c3cf8414887f43c4632958718de552c63d8ed300d209ac3ed8c77016e180421f841300ca17ec63546018f3a1e84716872b1fc647ca135cc3504d61646acc8499800e3b4c0b4426b98ca43c4ac38c6f05ee31ac17c8c7305f6320c2fb80b304d510fe76980d92a9631ecac38c6f1d86320c3ed80d718ee128485d83c718f1058602c8dd9240631b4634808305d600dc73540c18c920b7202ec0f91d85001e015800718ee1814633805d0916126c24a848f18fe31e463d855f089e1334905405d800e31dc2c88c6b0046017464180c118fe50a46378719186a5654915405d80ba030463f800718ee1644635843f28b2180202ec59118d6001c63b805d18ca51643a081610e86320c2fe8ebb18e60be417f8c6f18da38dc7598c7b0eee1e8424c957d18f237cc63a41618b2231ac0038c7700ba319407d80b32b0e31bc17d82f502c2320c63687590bfa55423a1c05d18ca516407d8307060231cc63681db1e151d060608c7f0c0a319c02e8c6528b203ec2af8c79010a1d043a18c83060e31cc0ed873c8e87181463380c118fe157c63c85490b2231ac0038c770bfa447a3a0c0c118fe017463280fb016605843a987a50c0a319c0038c770a92157c9078c788b231c6461a859105ee31bcac3805d18ca0c0c63981db05fa31b4041945901f643c474145918c0a319c089811100522de42c8941b190516462c88741186a001c9ef8c768e83001c7788c768b23030463f8023203a31ea21fc0231da60364aa580d7094a31ea060c43f18d6017463281dd000e31dca2c919118de31c4ac3827f04ee30d4634803700de1cac0608e750f4217c48e2443f8e8631bc0038c770ec6320c2fe859100ba319407d82f518da10fca2245918b221d023b1c74318de017463281dd28b203ec17d879b21a61cf23abc5fd20551d0eac3874180ba31940ee800718ee5164306d5952055181602e818b2846001ca344591800e31dc02e8c6501f6008c76980d92a96035c63d84a5094231fc7518c7882bb0bdc13940c1a8b2376463680831ce9001e02e8c6528b203ec003848b095e12a42518c7f18f231ec0ee80852a961cf2003c05d02ba38b43938719186a001c63580c118de43c41bad5871d3d0306769837505ee562406040078e3230d40ae8e2d0e4e1d6473b94590b22001c63780b706e9001ea2c800700dd164680b8007800e09920aec719186a017463280fb21e205721bac05d18ca016ca2c80fb06ea0bec17b82f905ea320c6358c7318da076c0418f1f1d56552c63d8c810bee3acc73b84290eb230d48788ffe887f))))) (q (q (q (ReplayFast.packedGroup 6 0x467e6ec82d485d70bbc1758d4e843f087c8cf53b19bb209cc1829026a6f31adc298532384ae4caa59ecb19167a25e2520ca411529466e10f919a835706ac2b452cf825e04fc0174fff81ee3ffa962c6c52a710c3e06e830e9fb7079c7ed528581da512a002c1d7000946e624a91b8a4e3114c8eb52338caa49c263ec70d18f939060308e4080d703e4035522b86ce549a57bc17b15ed4886a7a94f8a41f00cca5b51fd82fe52828e2c6d526f142562509094a37f05bca2b51bb8c9e4faa63bc1c918ed31e60e08c78a35b19147e551918c8653028c6c07f294d460e27594ca9ce307a47384e7381da39ca8b2c0612865451e25593fea26713cc9d851319cb24efa88fc64327a5447607090229ed700747b551198ae24f8a09bc57f026d1f1e3e391f48fdf18e431f84b10fdd4456ab58290a21f03a477b510781d247f2729c0531ca543c60a5814f00aa4262875c2e32b15437615b94b0884707ac86e41c783da04140e38422876b0ed437c50e583be1bec89945a78e164b122a6c5a70a9a12d421c955ca1a712ec70950cd8c9e3faa865c70d0662422a7d7d4351f5e24d285cc4af1c99428609f83fd0a2d40ae1f58512a03f107c36a84eb0a55401e29d86da9fff129c2074ff78316473a6c1c30505212c7e3628b1e8eaf1c343ab4d6f9da637641c34caf9ade32bc15b8d8282bf036c019806d0e423a440ee815e9feb1b542984fe3a762112c06b8fd38b3e4f82161c08905850d2608683489f5f129c96880f7081d3eae2e28fa587ee46ca78fc63f0c723c7618086709e331c3c89347398cb21ce2785d4eb0d353c162bd85129de303d410e4eeb8a62040c7e74ee99d523ec276ec2af04753b4e18182729da312ec3414ec38c8a17ba752c4ff0d513a8e279905c9d3b00fc1f094a301193a2e30286b91e9139f67a58fa29cef1b547d246858d121a1437c41b180ce4f6a0d5c1ab036207b42b14e6b803e00a40a64905818e4b3a466c35721c522ae4558905023a048c4664905920a046c5054e5b81d202aa720c0ef22d138de3cc8723081a02dc0364de78a6609842174de58bb201c48d683e49a4303fc3a34ced892e4392664d58d091e46aa641c053009e0742640d01f289d31fe084928486bb0d9c2ba81410a2a1af427784f106b931f632794d298f704140d64c79820a07840d64c7781d231d602680a698e71bc437b914698e337744c24c6f89f613e41284c6d8e16425a635c6c7279e1afa634c0d505f60bd48774c678c7e0b6c632c4ad21c1315e2cb93e098ab191c8df4c43805a0ac41809208987b192415382da986b12ec33e4b798c9a1c2c6f34b1f8e164282502c6432982500c299919292cf50bc97e8f2d22b24c8a49ac70d0c9e0cac34d48158cd23eba3edc6cb15051f4632a82dc8f8b00ac010814a8f731ee408e812112751ee64b3811b14191ea63d48961023628123d4c11d024224d23cfc9cd138612ec4d8479ba46654123c6c4ab220d1dd637783be8ee7133470547719a4233b40b68c548ec70784a6d475998ae1d64664817318851d660b8816f18791d5e19583be8e8701fc17082b71cd91ce630d867c86530d9c19447198e92049a331c1011db9197632482a70c7d18360a492f1001d18162238fcc8b23030c72d80f728c61212243c6f10dde11fc78284868aaf19549e2443f843e4fa220ac49103be1f3a207c307219905860309068816b0414a2e406b85f61a2c19b40138ce212b431f400988d202aa003c007001203d463782e118da0b9c64182e318d602fc0098de50e41004e00480f518de001c1718c6b2b265692003c5910012036438c8c35000e43ac2488493002631fc6418c6b082a31c458f8c728027004c63b8719186a12442498c7f1906182c03540138012123c8754007800e00248658c70801f0cfc1af40078012001c07a8c6e800f002406c8719186a01642c88c6518e6076c0078eab0ee23a5c0038c6b04ca004c8c140078b22319463981db0e3230d402c800901b2003c3e78721081e31d405a8031006e31a41148009018e030c38c8c35000e09cc2f8802f27de0f2463c8eeb18ed02d62c88c6518e6076c38c8c3500b2002406c800f0f9e1c8405a400f8012030c0038083010a003c6368c7902c231a4115946318ea103c3908e8d04ca5614635440f80121c6461a871521d50586006859118ca31cc0b08c6b243e09ae3b98e2d2305058600490eb01ee1c6461a808318da0044001830901b23764640867b00de1c843cb840f0d2a20da05ac719186a1d0c004c00918ee058405a84af04d631fa05ac66318e605842ab800918ee019c38c8c351da602d463281dd18fe3ee43068c82816b197463d8557001231dc05a8719186a149463e8c7f0b4a18143d7843e8cc70584004866318ed05863ab8c6d0aae002463b8067016a058463582e30e3230d4ac380591da61ce4755808518f212a406b83011906107c0b08c6b2b4620ca3abc557016a058463582e30e3230d4ac3805901063aac39cc719186a181405a47158072563232ec557001231dc03380b502c231ac1718719186a561c02c8ed30946197406b830118da020c38a8eab0e4a40642128c748e2b19740048c7700ce128c76980d7060e31cc331c1db03be42e232ecc830aae002463b80b502c231ac1718719186a561c32e8c731902105473e852503be31fa32ec00918ee) (ReplayFast.packedGroup 6 0x18421a8433275211c47f247eb86ca009c066806500c2006c012832306d616be131828e86cb0d94066802300360dac93e82030fd6054a1b2c0cd00ca01841b2815e804f009c066806500c20dac148443f8aea19248b940279006469421f806700c210cc032828d004e006c266883508121b0c2f288390b5e43b241cd173019920d6011801b106a082c0664835829647da418c6470aee3c62411c70d2115200e066806500c20d8c14847e98c9218ea3f3c6bd24451f960a394c28fc315bc84047df891e103209cc549089d03363f2813900ca019c30980cf019a39da340c25b245904e641886810272032c06190f28d031a043f088910b8201843ef80650fce2244030806708660f749c546818fc21f7c06780c300ce018c0308433086a0fdc25a87e509be1fa441191cb24862274340880290471f940308067086a10cc1fb80c3019e42fc26f47e9a17e225a3f2c9d1019604e4061821c8fc31b348f587e121ea1fa23f0d1eb0d9a04e403380610dbe10cc42c89d1105214f43f283fb0fc11fa609c806700c21fa4446843307f641bc439481b80ce018421947eb80ce01848a947e7a5060a323e8c0a30fa10e76059806c8273477409c883d00ce018c8e5806123d220c48ce9395106904e6414813900ce018c0c291cb23ee208c8d0883920e61b348f4883082bf096c1474139a3361f740af839d0272208a1cec0cb018649f409d821a82bf0814033806300c214b47e084348273521441c919b0272019c03191cb0fd647a41d090512a4e1f9a09cd529105213f493e885d0272018c033815f0a5a1f7c1c8859318f248a440d883c82bf466c033806300c20e7468f8c5329ca10d46518fc102be366a1cec6c7019a032c1ce8e2b00ce0184013801b086a10cc2668dfb0bca1022a94c53700ce018c9c0852caa4f187c42c87e890bb018c42e53798d7a4de28cdc0c302d6019c03090ed1fb610d289ec1472986217e35e835a90bb081489e485980ce018429b843509ae20a242bc5750b791f7e3ef885e909f0fec8d647df8fbe019c03190ed2396160c8f4919d10ad1f7e42c92bd10ba1b2c4e8882921da466c36f85370a7a213c3ef814123ed274603084d713a1543635e8f5b2a0b0abc1c6533f80aa4cfaa81c2a720c60e2c35d81f31eb240f2a7cc6f7295d428e0a08365214649f603080630311428e85186bd06ca53e493e54af8c7218fc18094aea4fb4284a4183eb24f953e61a090a2a9eb0fdc983509d87f61b9437786f1213953ae2be851a9c8b1acc35a8e448b931b0c2e49260a9971b149da850f1ca5530633a867b1b213d068088e950aee3d02241c089000d0046aa180110905323e03f8085191d52dea948158a963193c78654a78aea146aa50cddf0a314b5e20d92d6a8ef4b3c28b53a18a0a01041f2527d9bbe51da7fbc6bf1eb713ec7ad4f659e4a13d493e4f5b89f200ba6bfcdb50cf235fa3b9c6550ee53a6e07a83b3066d3a2e0f385bc9c83171499e8f1e9b6f1974256903c98bf2af456e924716b53146518912f16450ba611382e90531313e6278c510cf2317a627c6750cee313a6d8c6490ba60a9431d407382e201ca6d7c67512324bac4924d8d9bb218ea6c0c2a71e7535f60d484fb022935b60408f5a9ad3088cac5438183d60e04a9d4caf8ba2174c9674cad834a167c82249c1809610224d5c4f30a5d22b635a86b30aca1bdc31d479f8ba2113432043b180fa0ec407781e5031654c2316c7b9115a048c46743b181de0794030818b0ae6390474594a32942113406b840f06060ec490d85650ffe1ae435e863b0c921db4994802f030652747c9823a8763062c720806101de52841d886bb0d5a18b43cf47d789263d923cfc573288e411c1cf43b1831601840778e412942156c2c185732946103c81381e501ae0c0c6c3844d1d160e4431d86ef0de61924321876d2652507c08b81831fee137ca4d83990762382414593a11f26098c1108e250d9232bc3eb879f195a26644d58621097627025accdd50cee36325a9cb5916b6186c5a94caf995e1f5c65686751ad21c045ab91eb16a135a651791d116b532b66c08cad1ad235b25a4cb250a722d224e5c39f262e426a4e3c9cb139a186c4e34d6981be0adc74d956f0cf636da3ebcdb1195235a46ad8d7d1b5e17dc15b87d6a94315cca5054a3889652862b385691f721ae43204e418ae603bc0308e41089652842b385691f721ae435e84ed09f613e462a86390c921db4994802f030652741158e39276552862b685950acd525e7178f50a91b079c76051b981060b847554effa3723bfca274ee58d7a13bc278937b208111fe2428ee508fd5176256877ea8b30a9411d5457a13e146c82a944b89e2052aa22c6cf26094a0619d9280a86707b40d7542f810e54b2a0dc4ad089d4ffe33b83aaa4c730fc0b88cca92d7498cab2896b0236284289ec01b0046018489e47db8fb61b72669c37119a54cf63379014849f093c99e49d180ce10d24a0c9d11282048c51c53eb92aa048c53b48c7918e250289ec153031124061248255005d231e89e89428f531ea44808123118d4fa6275909e91a32344a81811d0236283a468c909115e048c46853e38726274289ec39312a9367e19d913c9af7365c6bd86791b3d4f7e71a8a4295c314ec57053db968a14e4590495f95e6257c8978ae8a7a718dc35f53c58512)) (q (ReplayFast.packedGroup 6 0x550a89ec147227a0d6c1fe83eb1fc9550e36a841f09d63bac83345978b2e3c4aa40d54304b2092ca40556589ea3f3aab0cc7f1dd5554635e83431f9d552e546853714ed550e1ac836102863f92a40c0251fca0d6aa12c1f303de14b2335c33125a207941d3866b04e25204a12554187d2106c2184f278daa107c79350e5893e439290bc341242d43fe36a841f21fd501e03e86d509d6107ca9290a126e6173ca03553ba8523ce47ff869aaa730dac8a85531896a51eaa96d12f150954a62c99238a97352e416b40e981d20b62a93d39d0dbd548e2cd9238aa4346dc833551f8ada06aaa58c64f12720b5c16c86b1240e4ad2a07cfb9001d4cc61b386c7067e38ac9f9824b04b204b42e692f4a55b4ab4146530785f60a2a1f8c3f1260d01e61928079052546569989194a76b4ed40a6409b81361212586c79b0c3e244a47ac8f30c3e23d22f5c3fb213e17ac27784f126f5244e4898b0d0a7a241a9bdc25d049a00ba2f7c109281d17ae2f585ef0d724dea127c653049d179e06380d509bd146607b84de880f007420394b1283a1b0c2f386b90d661462a86c133298552fe7ef856f297e14baa65cf311e5a179aa64c6670efd52fe0f993529ed307ac7b454b9a56a0b62a58c5ef0bd2101c79654a38192034c10d54a1915223e404488b8a92b0c9c672490f921e14dc481549387d63fe2a41c56d0df13f4e2798fd2a8ef1c343ba869295f708e431e497992f227240448afaa8db132426d80d68c07180c34a546b92be280a301d39b0c053cbea318f2ea75305249d45463a9921452a15c70b09a719342698f0b0b4d50a637b86f10d2514667298518a64f015c9935411864e52c2a05c6df023a45c2a03c3eb005d4fbe25982fb01ad4f4644e80d7279f107472653a9826a00ba9cad2e316294e3e513953311954e2e1868ecea6fb0d8c9f9833f1c72092c12c86c70b964bd663f92f4a6f71bdc28951a189ea46829b5c105029935fe6bf8daca69f0f7425d90b2a63f3eec88453198b964b1298bc33f208d399e0f28e67042d48e62ba84eb247140be2be902ea5ff15cc82245d78bae3ae296ad1cf0b2640344d548738aee21ca967c66d0cde035a95dc66d231212a480a527f86d63eba93ec6c50afa425a878c3dd022e146a81ac36b2069381ea6290f09b530c5c19280d69b47031c7034da18192034c10a4ca98a963bfa652cca91b4211542298ca49b43368422c8ca6995332a46d484571b454986a0881d0a49f4fc498a52179cd60d7a78ac32f1e2947de07580aa8037006ca8651ef8036532a8f4c01b29411fd600d87f4a3bb006c9274ff780363fda7adc01b1eb5474e00d94769ecb006c7b24caf803632ba2e4c01b0b91394e00d8e529dcb006c7724901803624028dbc01b259d469600d94a29397006c4e547ef80361fba127c01b049d3f8e00d8fe29fff006c7ff44238036108a785c01b1e153ebe00d8fae9e27006c789435d80360d72637c01b18dd1e3600d878c98ff006c63f45cd803617328d0c01b242d31ae00d8c6a902b006c40a4e9980363a62862c01b2189466e00d946280bb006c02e440f8036103a8c0c01b2a4545ae00d936aa2d3006ca9051598036547a796c01b1e59047e00d811ea2af006c9304f1580363c528a9c01b28d944ce00d94b8a257006ca5f510980364c7a879c01b26f90c6600d8318a1db006ca1550a38036524a7dec01b1f79420600d9494a0d3006ca41505f803650a24b3c01b12cd417600d940aa097006ca035043803649fa814c01b2265407600d93ee9f77006c7dd4ff9803641a27f2c01b279d132e00d84ca89a3006c2684fb980364dea7c9c01b262d3d2e00d93189e5f006c7974f318036456278dc01b22d13bf600d8efc9e33006c8844d878036361a77dc01b1df53c1600d90289cfb006c8214e778036407272bc01b1f25378e00d8fb89bbf006c79849d180363c6a190c01b0641094600d825081af006c06b489d8036378a017c01b005d225e00d8dde9123046c939488d867e0d9c85248738caa449a42ec0cd207921663639096907b046c71a483987be412c90a48358a761b822a6d1b707ba1532414c18b052a3b22410c6c716f1206e282834e9007195405182da8fd7412c36e44d5a2d645321c1c6bb1f1a18ea04ac01b1e9206a482e84470c860e0c73e863d1f72135404a91ee8fbb0a9c97f865c8ee3006c0d0912b089a4c6239ac407230214622d7c0ad22ae013c7614297852e0e0c7a4436589663cfa14bc647088e181431e85cb1f59087e82e88130d7215c422386051ff2159a0afc01b1eb651ac01740cf8d7e033600d8f4a819704b4061c01b271d019e2b88f6c80cb192437c406387de3c12030cc770392052c0a781091cc1009e01e82b9044a022c39a8296804b006c0a193d080471c2c95d401b804e018c1b2802523a6200c066801b06ca018c011802502a20d8c032806102bd009672b8063019a009c012905f1005009606680c30416009c40d8331019e019c030802507ee4d3a012c0cd004e0ee4191806500c2006c01285ae80c7030c2be8fdf019a018c1b180c30416087a031c3f507f6009c066832300ca018400d80250b5e009c06680c30662033c0318061028e082c414911b019620843b840cb86ca1f72061c3650196030c033806121da4b5410b4365804e03341b287eb0d8e428c401c0cd00ce) (ReplayFast.packedGroup 6 0x18ea7dacedb0eaa489c2964ea18c7218fc1808ea09b1f106c1e7933298c70984299842c96830ed4ab0824b04b20d8c631937d1f6a053408284c51b1d2c764908b1d0a722d02494cb49125148a69ed8924a01f243c8f5879a96ab112c8074b3596aa2cd45ad94451689472e1ef8b209f6b55841258363026a55941f58419213238c472bce292529318eab0825904960ed41aa825306c6318c3788e57029a3834abb8fb5195a363ea6d8d8e9f6b05340158c630de21bbc7188d8f00f6085c06891030ce23ed49148429239548a674a8489084e472e8e580129f6b113c31e4ecbaac2092c12c86c706aa57a272bc363026a5684ab24b2d8c42187c48b8b131d962cb2456c19909890ed6ab083b51cae04c41978283083210cc21a83e909be034c25293c6876b0ed4197831d083a035c0f395612bde3ee4082831d065e0ed420e80d7098a441420f8dfd06c60424129825b1ed614bc70c88ad21dd13161cd922888e7186c238c62115310ed6ab095ef1f7204141b1825304b63dac12582592ba60c7414186c7086610d4204846308e2131423983b5245244147da91cb21b557c628694f0abdf5584141825900560534af6c3eb083210caab0c3632ac201dcaf6556186c60a4ca16c363063a5584a1655eda7ce0d62721c1430d8e1b4c35f81c11c8631faaf5c80d1d420c14320553b8e1a54eaa16c359051e0d04139461986c60a4a2e6c6d50b9a1862697ce81285a05a2687c037190131866878d2f18c157a62e5925eaab7190c34d525fa4be468401750fb8efe3c7a094c0fd025247d267fd55b21f633faaf3c70d28523ffe7ff83beabcb31e49144ea1a20618fc75087749b1f363c88a870f1ccd578e10992ceaba73f94ae9485f90be145aaf0c44509e1577e6ae81711a25577632485ec9b4f57742fb85fb1b4d57766ab85f51ac5576e3248635088a5462009c0130c75576618082b09c4f575c6fe80130ba2389aaebc0cd0c753d8e6fd8f62abab350464c82b91a9d3ede015802102993b4e7db83609ccf031c06882169ba700d401980069b1f0a4476983be98c7399c1df4c4f989e318a5accb591bae363c33c8dd2aba74ea41ad55cd8caa48023aac0d50ea938361ac835b00a63832abbc41f0daa5544298835906b613dcabb5171ab9a0d82560d1710db52326464853d0a762b02752c033021f124408743799d4a1b6a0c6ca4b128e28e45358a77031a0de296fc4d720a9400e11e916c9e5b3cb436d48f1a5be29ba285c6a30a150556801815491db133c82a432980fa0ca2464c8ed0a6e23c2462c8c50a6e2322488c911097623eaa32c2e528c918b631687b9120d574635b9550a7cf1adcaa884191fc943764828f049dcb1b1c73147e59dca1f927ebc0db1fad032e19f80caa0f7036c86e45ef8a1e17ba7edc57320f53a6e17c8e9a8b8f03dc7ed43f18b8e0fc2647c081191d319e633863a8b2302642c844e9806613a26f2c0371bc91d0e06e8742a4bb127492e416180960582087c0e3021d1f5e17387d69faf00fc7eb47bf83b21efa7f1c6b927cd3f2e2798fe29d7719447e54d2182e63482177c2ef1d75546e324951a8e8f05cc3a355cf91c2046c4a655cd80aa3eda58fc64f163d572e1f49372a53724e494d55c980aa1022ae3c6d5083e13ac7e7466b86ce19aa888c25922215716911909e8c07085c07780f70c060a42ae1ca771496491c51c4d2f82da34baadfc25900aa0d82ab2d3a91f720d82210c02b08425592ab0c41f0daa173cab044f186ce3f94adf40c386c61af427884ef0185488e1fe83eb2752225c91154c1883e1b542758eeb20e92d66a608b5885ab15f48338fdf28c604cc1f58f93120200bc151838d038a0b52ae0c069051d5586aa883631c720d6c12c956083630d9c03e90551c9a4e7c0d895bfa0d200a406153cf898a4f3a9a2c25b268a0d9c1ac4b5796a218745ab55bd833e473a9a2c6bb06820d0c7989344a15b0b3c85652eb8aea550a48cd2eb123156ee539853b11c9032e1b380cb27e5444e12c911292f741bc467497392f6187c4b955b987ba4a92adbc4f30b264b0aac4d5890a6e14f446d5101a0224402adaca890a6e29ca4bdc97b0c3a25d2ad9c1170fc10f961ee9142803300643ca83e4ab632a4430e8a96ab5f282c9e655ad86d6501aad5c117294d0fe636a841f26e6173c1f483f9005e058c7b255a9ab4a14dc5444d1f9a3e05c462955a594e6188453755a3ab46244c310890eab471b7c365895514ee4a8c4f255a187d63f7a0f5c1eb1eb152662ec9498ab3f0ff4029851aa057225c815814b005e0fac8f4502b8a2a40ac8db559d8c3a265aaccc41f2265565e30e8a2692fb39344be9054ab2b1b3454755939bb20b5a987c429261d564621a843708361022ac5c3270c9e562ca88558da0220a32ac5cdd904a64ab2aa0c1a72a82159c35e93fcaa83069c2b4550d899e55020d1c34709ee059c0d18114932f265c54d532182ca4ff4296514b8dbe3cb634f86cd2642298c8a58a8e880f192c2be943707f6101c35c950d1e59562646f853b14d9561e3cd861d121d2b1658c853b123923ce562853b11e556165a1853d1245560e54a95818c3a2a6a50cca870c3a2a12505ca19141555fe543957d8a6e29c26bec3471af9243e584890eaadf01f41b5947786620a4c1489203060a0c0ca3b415582aa0d6aab5c57d1c9e))) (q (q (ReplayFast.packedGroup 6 0x4b412d8259049608f406188c720d2265401585d10d462b964e8901d07a210ca4bac62110711a8e52086a3132e3a8485546a38836564421984b507ba42cc2f085df0c421a8c1b1850715c9249601585cb089a3d6c0d586f716ad248612c824b2bc213142e89068898b191c7e695d90c7104b63b9814906c20d6409e834100fa04b4149828f063e09cc262950d20d113161ac834100fa0a3c149831f04e61aec6b586b706c204f4ac8868b28fd04b63b9814906b21aec35b86bd06c204f4096885f1242030c9a2807d06b20d0435b86bd06c204f44928409079214ac2988df528f61312492c07d06b20d0435b86bd06c204f40619143098a13c420c852a92431b1c490844d09e12486a7c81aa90bf1b1caf08647295d1dce0a4814129220d6c12583432aca0fac42f4149818605243b9833f1c564fcc12c936b263a38e245ec56d255522ee5978b1524b625d23b9cecb02921bac45d825322e24554769804d0ee601dc7db90a52822192435d86b72aa2107c20e8f1f25aa379a45dc8bb1d96052445e825b02923b2c45d88bd04b2092c26b870b0d8e2bbcaad8b79081223d61418436917b135c8b895791da522ee0618149169a096c12c8b5325b63834abb88bb117a2494a5d8920917b4ba445e86dd21f223d245ec92712320e8245dc8bb117a49444604b5382922d3412d82590496030c7658e0d2aee55cc1cf8d1f1d2a55dc5a991cf0ada164c0aa8cad02bd2d4e1cf8d1f16a614b488f84271c1614ca5a9c583226236743aac75516a5447e2968e19083a10a478f86ef0dee16f268fcd1f1b31444e8f58996969b05245a64e0b899a191c7054b4d9da601dc90b836101862d34abb89051c0a54527f2d5870db93ed630d89249ed7188448c4e0da7ce38323cdc79b12413c663109526898b3c642d08e3301aa131278cc0d1018a13120a4c149049609647658edb912e5712765c0c304313a86520959d2a1d05261ac836102924f9a72bc8152bad390e17b83369c730cfc9f98d7fa6d6426a697cf6b02d12d6e0f18d2e8fcf1f9c1ad4b578c7e4cf41584b4d818638347ba835510620a4a11cc33f1fca310c11c4b2da806172c332940095df00ac2e8814d06b64fcc35b89d107a255424e8c643223e18e2418c0d1018a0cda3cfc1ad21351dd69f88edb0711131619b951484731aec3018fe48187030c108823886c72bbc29b8ae4847308e40618775067e032c20c9321005a4df46b7836327e610642e8844d2812444c0168c7f00fa0d8c148939f098a05e46fb4775818608e49a4833f019600ac20c9321035a0e241b1802d26fa35bc03e83b305211d565ab861f0c422d32335d2cf0c251866321953a876b1744301863f00260f441e585e7085d08e6061823900fa0d8c335947684730ed41b1835b0d6e1af41b091550186444c278802d083214ac0fd820d098a08e41df8e490eaa378c3cf92268473030c88984f10ba20d8c3778d7f04711316889831d13a206c21dac4c506aa094c061911309e200ac01683630d8e468420c82390dee191c1da87751c921d545ad8e56876b444c27891050362446c25084a7115908e612980c3222613c42e8802d00fa0d8c30c83b52bc20f2c11c842e8c3300ac016831d220a389a262ce390186444c27886b70d7a106474085308473179c109c2b10025030e1b182390e1e084c061833125a2135c78681e50d2a1bdc1838de322f9030e1b180c306c2390c1ad4303889a547a061c239041608e430c824b0186096412d836304261c3c0a6830305060efc0f284c507323eec418889d1e663a82262c2390c32092c061825b04b2053401584c510621022262c4c504721c3c1b1861906060a0c1df82130eaa103c129824b1c92030c375839104b20534082802b06aa383459691cf21de38642c193bf15412cb626292e90c32096c11c824b01861c3c1b1830305060efc1c8825304261d542078e4904b20534082802b06aa383408b91cf21de38642c18e59165a1b7272cce59153d131611c870f06c618641818283077e084c3aa840f261e4dda181c61904b608e412580c306aa0c0c4188259029a04141c682ad098a227479984369d43107421643038472186412580c306c63a8438783bf04b20534082835504a639240f2921106060a42750c61904b208e412580c3029a096c18e8ea1063a16d49d28f189d4300ac38781ff113a10dc2de85770811030e2ba92230186144a30cc2390d8e38e435e86b70d760d04ae2820b276a01dc30c86c71c721aec11c86bd0682571435b820b276a01dca16423986c608e41ad95611c8709649f34431a12a10c26bfc615231209d413c880d2bd6180c1e5851908612d6e3cf8fad02bd180e2228fcc84730d8c11c92d103ca0cc4386956106aa096412586c718fe180c0e59096968314ec48a4603842e399c301807b222922b62e88640876b17447504239aac2092c5a0802504b231fc11c83b5089a4e621dacb41047255841da8355049600942e88e430d8e096463f86bf0d9204c445681691d9610640a3811704b60d8caf283910a5a160c2d08ec1228e1294a048b5b201e48a458e919d12512d6e1ee8fb51afe1c045ad4fb59f6a2cb49c94fb5abe2459c2d48b4684732d0411c9561049600942b9844d1ff63cf211cd56104a6092c5a0802508320ed41b18fe31f6a1dd40fb92951c523b0406a84ab0472) (ReplayFast.packedGroup 6 0x2b5a1bcd3a9281d0d661a9931886ab46842044343863e3bf43458e990c790d0673592f486074fe419b4239a2360a4a03cca3707262922033c6c700ce01e42bc8c6d0471096e1bc9260847308e4033807901860cfc9cb93f2847301e437580672902030c033823906b6051c1ac825b214e0e7c1a086c709ea174435f86c908320c0c5ad852d0b06367418187010ea90c0ea878ea12b86401c96d42798b26057a11cc0672902008435b86bd00f215e413c823927860c0a11cc35504a60d0c930823926520de605480c503650d861f48647088a1334aae43418d8e0d041ac824b04b257a21a0c07900ce0814181c067290200849f342799ffa164ca4083d10a5506c60d0857309f211342b4407980f24fcc19f8067214e1dd4a4080c3262e06c406592270427106429641b180f20cfc03393f303820e220a4c149076a1884a7f40cb81aa4a4203cc0672902032c033807926de0084015802d0186482432185d10c72575c22681b1214a094c19382a125ae09cc14541b181520ac49fb80d12852084a03cc0cb2412106403c414996262c6432c8b1480f3032c2e880790c721bbc7048021019600ac2e880790c721924456880d005a0ac406886f70186019c06380a90426173427c83db07ba179c9fb8ded073e44f414581b1047a3f3c0a486c92ada3f946bd922884274fec93040798796112403c842c81e703cc26f40cb80ce520420c80ca827b143428185068197019c065813d0426402ca4085d11886180a109c3e9290104f603380cb088a5202065d485019504b606380c90ce1032e0618067019648ac03e8e4d03ea01ac6c190ec819704b4033902f019604f4109807706060d04125825b04f21022181c06701963f8ca04948084f317444e842138186019c81786c7086610d4adf806b05220a4c182825b222a10243049551079d04f60618067205e032c32b830300ee507c09e83dd08560d0411e825b04f23ccc20483cd029255b47e791c504250526061839f238a05246dd8dbd1b823c8465941499d4205221a0c06706c20d6409886bd0d6e3f3a194c2fb066d04f609e842c860710d4253851884271b247f286ff125105262f08a40827b129c03c40cb80ce032ca4083cb26e5032e065812daba24292065c6c700ce5204ae8918506b60d6412d83cb0daa032c216868703962162065c4ad0ce203442268d2f1d8214b203cc4df00f610ca033c0790292032c0969209042601e40a480cb067e1b1c1ea80790292032c10983d3027a04b4a6a80c3029201e4446813d025a032c10983c90d8e444419f93f30056121c7f3860700ce1204258879f01a2133c33840679d7e019c3cf4213825a01e40a495cb019506ae37e8a810b0e2a2a09ec12d02924444af0412d80f205240658419029204b403c911100fa032c015802d067e030c09e879f1ffa4074219412d829201e40658419025a052403e8079019600b419f8435086613241e591911ade0a4409e8f12825b01e40a480cb005a0cfc0968d6f111a030c0d585e700fa0a4407c8336835701e40a480cb00fa4e7a0c6c5e1169d04f620c9320825b05249988079825a429435d9243025a429435b86e90292444409e807909e201f426683e9083210ba03cc12d04a601e4193864f255d01e60a4813d00fa04b485283410d761adc35e91110d8e1924278830300f206340d583cb21f618e4259852a835710bc2d9852a831b0f4420b8f1e80f3030c0a4812d214a094ca48911109e201e403e839f0be2454496b841b2a26576c6518c531a86364c6ca803d287901e619c8a4100f23a841bc40798d7a4b5c03c8f27259d0556a8c82d6827b04b40a4832902924444096813d0caa13c485283e90d761af4af083db082e106c78f413d825a094c324813d064e4aba09ec149222204b432484f104a6524485286bb0d7a030c38891270b02113431c813d1e3e034c25981550ad504f603e86490c7219b48a8911b273d04b609e93d5027a04b43638b790292444409681ab027a135c4be413d8292063488895e1027a13c412585d1098906360a49345018606345208213152a2a3c9288a90831b084c0a49111025a06ac06186eb093208f4125818d060713c47ad802b060506360c6847315ea0ed41ef85df0b822a5a1dad4f1164106362f085dd21561a743528aff0db60ed40c64499829201f41098359068205721dac4ff07be0ed48a78a62876b4be45334379aa1e265cae192e90b820de48b14213829204b488881ab00fa564406184d904260ed42e586c70daa363c2049142876b030c35e8fc12585084e03e91511c860a3a0d5c1410fcd04b6a42812c82bb0a4c0ae828e827b0d841ac813d0d7a1adc35d885e825b06ac0a48921025906ae09687730292096c12c824b047a030c109906900fa00ac2e88ae52a1e01f40d58b4d15262cd423985e122de2bfa109c149025a09641259069029201f40968259049600ac2e88ae50ee604b4125825b04b2052403e80c3073e3bcc35181ab093201f40b5841909ea2bbc4788cb318b63cb46dc89790066497459941ab8ba200ac2268f5b124a06ac37b83b50c720c0410944998ee604b4125825b04b2052403e80c3073e3bcc351823d09322cbc5a6c41b08660f345774b2fa9ce1884ad44aef80fa56447b28df5258512666598c5b26e245dc90784191cb21c846dc849b09311a8e3b9814900fa)) (q (ReplayFast.packedGroup 6 0x493220dd1f71e0e1a5a1edcfc11e1503ce2168433094203ca1eac4cd04c10f3e58783df15e10f3632a900922d2551414f84d122310de618492a886d3472c581436787ba41d21afc9b915ce02244b4435984c21a421a1cef323ee3a5405580ad051a031cab44303962e14e459d42798c7618f42e8844e84b300bc63f81030a5d094ea8d804d1879092e21b841d09bd084e40a863a828712cc78f41358cb219fa098c6cd2afd030e29e8b3e80cf190c011400f8d02003c0a194110261003e0618067001e04d41b4950f1482050c5969112831b15e46364135875a019c1b480c314ae030c52c8143026250440a180c3001e2cb45288ec714a504c603383690186003c0a183670426019c1b4818d15160634546806706ce050c0989511054a4144ac4902f026a09620c6c06706d2063409881432a22019c061800f06ce094c12583ad0286019c1b380c3119240bc12cc3032b15094e193824b0a7a14dc26786950c6a3cdc464890b248e23aa125c3ad20a22962098c06706d2030c007814306ce04c4109c213151a54f45274213aa1e4b6c29e81ab828e4f32098c06706d204c40c6c0c3075a295a098c3d500ce003c0a18367165a4ba4098902f1fc904c69e68143165a003e12986c7001e050c3218e6301864c5c0338367067e0f6c09885d1083214b49fe91471d8218e2098c00f026209e2007c6810426050c334800f031904d627580632752471a007c0c3067e4a6c157814300ce04d400782850502419caf686f106f2556c0d1946c831b092c00781ab0286190c03382811e1a08f40c6836706d20d0a0d5c06706d2030c0a186430496003c1408f0d04b208f4109833f0cd24a6c3198635055e195c0c683670d8e133c7b786f1090e11fc1ee83e9018a43247dc909b22b2044c35f86c906b23f940d5892886b31b7c53a813d1525092e0a1864300ce0d9c7db83d510423c3426b82872b9210da109c681031a019c1b3814306d2190c0118213047a0d5c1258259050250a434a84cf0686225c28a434386be29d45498a6707be04f47e38b1c8427019c0618143067e0d9c0078135068601dc42a936b0852426ca128388826b030c0338367067e0f6c09a82128687003c0c6833f00ce0d9c90b8d6f051a0c247db814306d2030c1ac95c90286190c01180c300ce0da41b3833f031a003c90b8d6f051a0c241ac936f07b61b1c21b84b509920d0c34693fd0b023864aa28639072210e41af8a75079a0f3c1ef845a879f0eb455f435fa01e4f321acc1170c86008c1ed84cf2af610dc348936b029a0f74378909b071204241ac93fd072214bc3648341098a24a41d593b90e010d0680786de831b050c0a3c6650555050e34081470186019c1b4814308362a64550950f24a22a720a1c33f04a606340a187e520820fac1fe824b1ff1050e20d806706d2051c5498449068104c619f806701860d5c0a18131004a03341af434180ce0da420d8a93028e29d41a0800f047a42ac54c43418186019c1b48253031a106c549833f0d8e045c1ab8143026203341af8025079e0d04a2f441b828e4ba403383690836051c1d0848187a6105e31095b087a72a3c30f95b084f3003c12c824b067e030c7dc905d033a079484d4253867e030c12982a719ca0c5c94d418d831a09e409ac0c300ce0d9c19f83db026a003c3f08d7d07d63ee209ac60d0ade0cfc03380c306ae04d40668fdf09e20d7e76e82af04da4a6a13cc18d00ce0da4061814706ce0cfc1ed8213001e09641258edb0e221b1c1e98897050a145c28a95ed0dee3ee40d1811526a61acc87d841d0a5a401421a4213867e04d43cf93fd12720abc10993a8831b030c0338367067e0f6c0a3836906be003c11e8259050a0a0410c8279082e29d4549818d08932a6430d8a9c831b2a4c47389051b424b743388953023a0f3c705844907ba0632224c4cd189e31840b8817319a1106e3aa86dc84f3003c12c824b0186019c1b3833f07b615b46be8278882f4ba436e841723d63dac310906f1635105e20b88bb1231105e30f891720de2c4a1edd3f11fb90d7e19f814700ce0d9c06183570eea3edc1ea835f07b601dc0a6936b2136034c9fe88bd089e447a1edce6b1ade0f6c146435f80ce0cfc1b380c306be4dac98e909a87b7112424c838926d6015421b43d58186019c1b38218879f299c1b0c3df0a1645321afc055009a382a1acc4471c8e550402a8d7e86ab160c38143538c422a7a1a0c3610e210c0e36a841f2aa24c620a3c1470b96019c1b386d5083e554430a827706bd0aae2e5932e847703e4181414780ce1b1c1ab83530556050c0a384812bd1051e1a082ab00ce0d4c1ab85cb06b208ec13f81470852479a0a3c1310286051c363835526ed08ee0988143028e1b1cac8823b04de0f54219840907b60f3a1eac41b004908ee061828d07aa03e420d823b00490d66155814300ce0d4c1ab85cb0d8e105c97a4341855604c40a1806706d2030c363857f1eda1c441b0802504de5662155c06706a6172c9628067055601dc1a042ab80ce0d6426c423b8b9609bc11d82ab26b113c61f593a8882f172c20b44d9a2820154033834186a6172c1b386c7068113162868a74893343247f444818b9609bca2c444981f23fa499c8336882f09bc76e43d587aa0a321edc5cb04de2034304901d0c810f56035861287a715ec7b643cd875a) (q (ReplayFast.packedGroup 6 0x19f430e8915028e2a6a48ac1470c3a245482886d7150e55fc1d69533075e0e447509179061201f427595ed11d642846ec9108922b051c529490d8c3a003c479c14713bd19f633e87eb24e60f7441a88d3822e41d241ac7eb07be106e1d08a7686a7106c1a98835118318845324353801e20d4916885511220d4c310820d14aa491c5218253134a0904458c351069a045c35288aba6b6529a448c62113c1215631089e10c4256941ef92a512a120d63f583dd27d21a8c33ec00f0d01106e20d85cd2b02173430e820d0c861c2c26b80231e1a195c33383091e261b2c82886fd0b06215c0fe83af11e5106e0078835292a106c1d088551405106ea4a86430e16003c1d094e70cca106c33e89e4906b1c2c41a832729ce190c89f4835965a539a2eec39126090d0e22e8912852717042ee420da45a083454a82930c9257744be9011083e5392149c29320a225ec916820d068620d4448836b280e0f4a448ca91150a14f4a8588f9117222a49a794c0906b4144149897b245a1b5c41a8683143214f4ab345ed919614f450b4293841a0e849168a94841b083431088ab125e08341a182932b5a11762758f252b8e043498c42938c3a188454b86d9001e25ec91688350c8641e432b86fd0b06229450c853d29a22432106c92f068625ec46083a1041a0a4c579853d11fe54e480f947b094a446a149c20d068625ec14983232a725304aa1901f07fa1bdc2b78e33014e17b2149c8c1074225ec497800f052654e418491f708ba19f64d489b312a911765188ed1143d0a4e00788910a7a22c4469420d874225ec4978343001e0a4c5018af30a7a23fc1068854852724541b5829308b9083603e84eb21420c8c1b593c5041a029a22ec45d07422a6c85582411351117649d891506d623041d08343001e28c4516807d09d65494850845d06d60c8c14486492b25117649f8993019a12ec8b1867d07ba195c7ef845d0dee50e249dc3a112f643dc5a145dd8482177248ac3a112f624bc00788910a7a43dc491489192e2287c448891485270c8c149828b2022467a460c92f12f60e844608faf06d62a3429e88e8918325ec49783a1118224ec1988af30a7a23fc4b5915091830e844bd892f12760cc44af853d12d64544458c8c1116209040448e5b192d25ae1b594e11181257ea7089c492770cc40078a1f0a7a54e4469492f8dc2188482888ab953e48b432194672b051a0e3219466868725ec91688ab068623c4341905116791a0e0078a1714464d944fe434392f622ac1a186212b6a3c621a1c683068621661b588588d0724bc341485986464542341c8ab06860dac007922d0d0641ac3109151141a27fc19183df2a6224ea341c00f115625ec1a1836b12be459c007885922a20c2493a86830cb212d4a3d8a0a92bf287c41cca111072280a455c343106b0dac1989150868725ec007922d0686568c4b58343001e48b441a89e10c4227721a1c00f12f648b44e88a8f0c8641e4332897d0686561c455917b209a29ba455c14f0c3a22ac828800712be26a4044897e951f25ac4e8c00f12f648b441a864320f21994ac3928e931f19e4a2d497b801e08444bc922d131e25ec2ba870f0dae54a491c95232306419c975858318f6045c3e2906b0eaa47441a78391067656c47a58ab492f708444bd8979245a263c0a7917b13a22a8c2e586d50556107c3378615151e33bc36c88e120de5692551d50b1546187c9718b1295474e54a8549d19196282483589370daa496c509841f0b264b024bdc21112f248b44c78621273a053c316897b13a2172c36a82ab083e19bc30a8a8f2b7633ba547c27f266e07fc44e49d18c421b5c57a89731ed60ed41ef853b248125ee310897b1419263e10889d0927724ec4ff90b3131d2746a7392eb04222742497d4e1074249cc4dd8123125d25ae00783a112d529668bd92731412232c29d8ac093a30e8441a800f12d725ac9394835801e0e844698835142126ce1208089192d25f619185ed22020b5a4bcc3310c863c3245ec5d31db9180e32288bc89df1744301406389de018a492ce45213924862ba945685ab13ac16a490b89d652fa475c00f29b1232606294b08b23003c7c2438385e6439214bc57f0b21087e1bf838280c301340304095812a0a5c10f48bd81aa390245dc0c9234905861f58160872b03841ca48ad81d64602452c56f1c0e4212446c3a11529216642c89fe84a70a9ca8d866d04a6007401087e110be1aec94e906290bf19746db844e887f1b1421f4859943620e450643198c920c6242ad4e113652086386927c901b1c3484b47e78cae50e23f2c4eb23a51f1e2e286450c7e532481347a9a8ba409a3cfc7a911491dd6198850287ff0ffc1f6905c8ee70abc7fc401ba75a15e40d081b1267e3d2c00d8c5713950c667e992590ae62d547e5831905420b5a374c3ed20951b6e09192728d470e849f592728d0348d436e467f854e319a336d51b00a230f2320c6d522ad183629b8b4085530aa498f46098a76502a303c70f290517862b685648b9b190c33280228ad707743e3450ba04e37b415880d50efd096e2789261009e096a281c64b1e1913fe292842e879b45a41f483cc89e3320c99444d9809e42b2098c6e102621b72262caf115ce14e447e449995464854553431b8c9e031c18d82ff29720b6423b869688ff1ae431c4449a8da) (ReplayFast.packedGroup 6 0x126c6af4af189561682577c3b301d303a4a5c4ae583c23bc245fc4a71e3d120e24188be915f19149d6448391fa053c46880ab090622ba560d46d152d2ad602792dc954f18cc31a93d88fdf12a43f74aa384c6521c9774a9ba7f2389a54bc643102a1a42547c9b9024624b253ec5d1033a0334480809d187929a61e38cc893ab298c4ea4a658afa051499f94c294c705141fe94c294b341247fc4a2f80ae0a3a515ca2f0c3628aa52acb0507be2c92529c12d0651292629982611c9928de02982629463021c0df4a1f87fa41d250cc6572029285e3218212940f575c31f84ad081d27fe152815e8893205422449d5a926454a497ce612896471a1fcc01d033e04ac994409f87f2133c04f83f90d020c9c8ad85570d4718d434a409f87f2133c04f448581ea47721f4c647088a0fa4aae409f8d020fe404f86470047008c33486671cf9027e7d9809e87df191c1f784452ab9105e2e990da83573b8c74f409f813e0fe42ea86a30356051cac3409f87f2030c32386810afe07d41009421208620542209209090a027c20b41ab83560fe220bc815074a1f8457d44058afe027c20243f98d02105c1fc84cd0aae11040fc89d4882f3ecc1fc89ff082e1a040fc8209125e24645034a0d8afe027c92a4a078c421b5c2ea8f6b0a760ed2497c00f125d105e34084170146003c1fc80c30c8e1b5c4ff8371180654bc0fc8dfb22be27524ffc681040a0fe24eace7d1b520a848ad496b84c608ac7c5441787f21a0420b81f90412246696782aa8cbf0bcc32f441781861b5c007841706e225ac6d940998c8e386c31c8fcd01321fd245ec19d0719105e1fc85d5099a01f445e9337082d22f600788bd0dbd050e0a1863887f31a8c31083f913fe24624e8c445005d246678c86a287f30fe435148919daa483a1b2c95f0d720d920afc5730ffe057a306c60d1621030e340820b01850d0ea1a820703ee2052061c68101861c34321833120f2556c33481f728d9030e448861d0c4217544e889d50686030c48c49ff9f66244a4eacf1911212746101868087f317541fc8416938b4fc429746a387421a8c370495f888e4e62462c8c50a7614f450343658afe111c62a8813034255041b2494fa7563eea448c89107421b84aa586810afa080caa191eb2b0924ee2be84eb2622518c1f587e1927641723b8c57d03421dc40a2933f0fc123ce9f88169068e0e22448c20b0d011a8e7d9954a8d03003c34085d5129e1a8c31088910c3a215447989512b62257c4d989a492bf18842ea95b10482257a4d9c2a712e226cc337494f828e1a0430e862110aa175426792e911e6253ca158a87225e37c4538917907ea41524d9c4ef12f9224644886810baa1874310885513662714ad88a43107a0fe447249c590aa1a8c310861d0baa26cc4e284472856051c36b8ea1153629f49498a18938b18748c88f3714e24b1c89789a328222a1a4d9c951028e253a448c8910d0123ce47989e092fb0d1c4804971854e339461e84ef01423e4c88480cb1159245619c823d1229258e153929a92770abc884492f8dba22f6365893b24691a8e007885512c63ecc497861d0c42215435188bd259a25c2351c92f0c421a8c4bdd5b520a125c66288b4692c724bc310885512c64b3454f496390aa191c2bb91730422215449784cd0e1e15dc82890f31d16578c155492f801e1a02351d2cd10a91a063518855125e1a02351c6a30d0124be2bd892e927753844d4490d8e1e37ac84f4095888e19743ee86b9012921562ea88548cdf0a9c416866f253522a6332943490ab003c42a88a90c42187449d8a6490ab243442a896306a608f48b68621028e257c4a8496386a608f48f58ddd2afe22c61a683510d4a045c1b385de90ab0d4c4868963047a45b4458885492d718848f58a9692c7190c1a98f0d0046199c26b870b28220a0c78984372a463ca2486c8a911232434448495fa4960d3419c93192b49255602988cb9f2a052a45ec97f0d06260a454d00306a748b41a9820d14c11826391807088c30d1445e43db88720a5431f420d801e18241ed895508c2094c1a9922d041a1b6a230c95506a648b4106894d1342022445481bf022e419c37b846123e22d42230d07520ce0f7437892c908c122a604484eb0db62a141d6953325ee06fc1c888e10316045c850907507d63d2a36dca4107590f6e30486db226a045c1a9922d24e60f6c89a8117069e0f4c19c931887b70834321870b07b648e236dd22d06a62772304c609245a0d4c36d88a913b91b6e91683531299182691683530c121b6c4a689dd119629bc1e995b92285232e385864314de048c26b80231e1a48dc0fe8ed90cce3c44a9a46db929a0e8458c86db144d22a6a968a6e8c130d4c916917b1152257c30492fb0db229bc83788e08c13282430488ca92bf48b41a98a58915324dc45492e312c52556106922d06a629424a2d46d20a924be3f590f124e5245681c8e5519c9234e31c867d8a9214ca1a9c9150cfa230433e8353001e275452f8945225e1fac9398a5b07ba234a33ec353122a19f4497800f0c4248b444895b11512254489795a512aa26941298a431e460eb24aac9510566090497380890686396c64a84eb03023c92497c20d0c42295248ac915125e187449dc14714c524be48a820d001e2754a708a491332525451b924714d12456916820d06a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10d425883c923ba55543ba8281042a078c0f287591e964b6c24c47c783fa19b407a82fb0d133c5c726467f91ea19b638585bd0dee3c3232fc8df11b212ec47246538abe51ca1b6c6b90d760452136c36d0ca6003c4ef800f13ba186c4f0423384da08cc94d436da57a0db459f465384ee48b22f6ca2b14490db6007836d145a1b3413b86dd245a565a1b6c00f0dae0db413b83a1245a0dc42f68a21013e1a041028e4f1416452a2f6c00f245a18744ee436d84ee0db4061922d0bd90db61b68b3e8c9b51b4aad45ed86da003c51292d30dba003c061836b04f641ac3218f0d144e17b4828460d8c3a030c56d865f0759178636b80c306e1165e0418fc28a4f553c3cc4523878e10f2242c675097d0fe6547899087b3096c6b543558286158a1a4c70d16a10b166ed86dc8257194c2e2825f054e3b0c33f86050cd9043e11e922c80f343e485882bc80e7192c109822d07b201cc22791ad245a032406984ad0f8e2a5c34a82c502561c34a5140738c96084c1a486950c6217a4332807304524ec2039c21306921a5431891b307f601cc32583d904260d2434a86350c6217a48d9805722120f7425686690cca422c3828823045a10e4242852700f2410c9218355021e26521aac64b04260d2434a86310bd2208c25683d90c6a422c37891b30cca19a40398057045a1c1411e9109090a149c821924307ba10e4361937b09f6159472685230d7e0ce41aa85e1069a165a1aac34904261a54318864b07b201cc32585e921161bc434a865726f613ec1aa856480f3084c116834910461a5432b864b07b218d484587050c6246cc25686650bd208f402b91090cd201cc242852707ba1bc421c9243049a4dec7ad83f90aca160c03c87030bc2165c4d492b718e1165e49f92b7132501e6ae1899500f2231a293c3710a4e36644cb8db31aba17ec6d28290890b192c2f491b300ae422c3788c6f18d609442b28cad0a46522406b407384260d2434a864b07b212b484586310bd246cc116920b0c6a015c88486690de210e424287ff298a06940858815001e036407d94370c9646cc1ee908b0e0a208c3398f0501d20864077816b00e62654ae188c7021e01e692092b700f2280a087c8c727824adc2f040738b2e01cc0878c5d1ace32d47778d72821f043c30640739a32313468e80728c1b30e464281dd00e5043e3068ccb188a349401d810e8c1b016c0ee815900e63a5c62c8c4b09222cca2cbccb31b0a349c6de8d711b7e01fc17081dd2abd1216325937b0bd10d2691683490ab2121488286c30d0a409a242d22d06921564116920b0c960f64955937a8693192c2e285e90b8a084c36184850d0a31cc1a445278a4e562453a8539151513c630689288693084c24286890c960f64a6986c3233208b41a491b300ae3d2c26c823d0612003c9218283050213c44ca88c7257a165c16185e1a8d62c122cbc2c300f113c6339849998a6366c6518d971d4a3662242c64b07b217148d6863b00ae3d2c88243498b3e12ac789422d8426192c385908b0d223b642568631236617a43bf8057090a165c2f0824d1eb5084e25085c5245a46b43bf83cb00ae12641a48213235a48b402b85c504590d266378c6a845b0d247c9822c86931b0c1268ff6845b08b41a44213a35a126410984a113561dfa24cc5c5235a48b4109824d084a1ad4250877f233612642b286f1291651b40b3852c8933042c2964213893248b42e2864b09ae136ca3688150426522c8b0870d0256086a24cc4a1235a167c3bf440580be021424a8eaa86b3500c36a946f04620d6404f8a0486b313b44ea4341865a477212dc12b0c9a133c2028fab12bd04ae095895f0092015ca3c812b12be015c988825b055a0d6495e834086b31c340fb820715810d06095895f04b60ab4024805706821bc464181e128da10da1a0c12b12be014c027825b1fb600841ac919109e20ab4024805724064ba424c829106660d0482181f5128b132454b44f184b60ab4095895f00ae13c424cc00f09320dc2278c12b12be014c027825b055a3f6c0248057004208f414a84992766113c8c8911506120af41d789ae893307d44a2425b96a61bc4095895f00a6007412d8c830e0a4bc40c5870b0e1a0a5424c84f106f629048f58147132d13c6a87837a893329140a392e9093213c455c91eb157512665558aa90c3a1262278c3ad2782452a095c6c30c96398c11591ad0256109427882ad07fe5094a3644f1825608ac8d68f3100ae2d4c9f286f10e1a37cc0af83f90b8d04ae8d6822b02560ffc8828aa70d2904ae325822b235a3cc485a812b0cce13c43788d870d3513c632586c30c2e07947ac412b8d221a54378870d09e204ac0f28ef086b3190c31a835896a708ac15891050cd22d46321869292bf08ac00782629027418c35d865c813315cc323844712be204caa086af0d7216cc04c46039f52180c8814b4d8b0e1bf25a0c241167f003c4f14b3d883e1b547754527ab12239a28fc51f0a4e389228ec5230a3a389259acb2f271210ea599c0dd23712cbe24684531dad2cb601a9022963b03947368ee705661144a0f49659d221e5c24d896523e52c5e16984f0962711949d1412da76604b492b867096230a8416d4b0fa77a498c0b9816f18892b9657281d0960731840b78173188d2bfe8c2844e95f7129c3384af5805200741314af39aae) (ReplayFast.packedGroup 6 0x577c624400585ea07946a981e71abe078469980d30116344c02d8049000a355464c80df00fe05ac1418d5d1ac2003c6a0842702de355c18a8cdd004e053c1fa921b0efe356422a8ca8804f00f406f81b5204a009c4ca8d5885eb022c6898049000a355464c8d5d2bbe31246b0842707060bd46a943839aae091c02d80df00fe076c1c18d5f20be358c6d38a0b2ae10e0e6ab80df00fe169418a837514550c566b18da70cea0e0a17ac2f90c01022e0f180051aaa05ac7ba8cdd011635740b989de811732640f1816b1eea337401d93f11a6606dc024824701be355c02f808b204a3562045c1e302d63dd466e803b27e234cc0db816901f600ac00e802902c2354c0eb8e891a9e0bd47a5808a82c30ecc0658d8680970bec256868e809335440028d551932037c03f816b151e2f3c0078291009635746b0828b0cf6109c6ab805f091e0124689816f19ba17bc0b0814b029e00a40828e2307f634cc55181d505661d0c7368d4f05ca0b2c6a981e5240105860028d551aba05bc66e84271aae123c02f8a8f02d6358433d800f19322f3c0da81c11a6607543a18d4f0456058494583151382114470b808e862b072c00785ef0bca178c92183f70df2096c18a891302a248a406981e727c2385487d43158b6e4a520a8c21d12261c249144049800a35541488a8f02d635446b0867b05163574025800f096a2f3c0f1804919ba05442f285e3049a490c1fd94cb02160c541f1821d0e12208c242c91324510f8e1fb857926510c560b582170a061ee20a8c1e3000a35541488a8f02d6109c6ab848f1aa2358433d828b0096326406f8151042e08542d183a90e7e1ec43c394a5062a353c159895e82a32f3c0b580051aaa003c148828b009206d464c80051aaa3544547816b0522358433d84271aae123c66e803b011e114414590251ab20f2caaa8e2320cd023e06f8ecd01190126213804b02062bf40a892950a3e0582002cc99000a01241848c4900b2116401f80df02d6091c38a8f5f0e461cac39285a30e5e1ecc7cf87d9097e06d415986731df23a6c0e98d532b364bcc15e4049800a31246a88c9913fe116439887a70f5e1f6477682b71ac6353c31a91d71ab1001664c8459007e001402480471a8233746b085d9011e35448c391ff0e62005c1f1408f88b200fc123808f0f260f9c2828d5c811f116406f816b0e621ebc7cf84bd036a06dc2d187631a65001664c8459007e037c6b08005050635042ec808f1ac619d424287af0f261f241f386270a763572047cd61000a091c64c82831a82023c69985d900d2116401f905f1abe18b43b58793241a3dcc00b8d59048a18d4aea462d88b2037c39887af1f3e12f40db85a502ed091e24984911ac6417c6af408f951e0784047848b092636a47898f150652358a047c1e11ac2176422c803f01be05ac0478ac11f3e168c3988ef90ed61e4c0e0920d07ce337400b8121048d023e0f0800f07ba12d40b58a8f036a085c2d18921097a48fc3d78cdd0f2604741f340059ac2003c64c8459007e0f7406f84b502d62a3c6a8828b0cf6001469981e1167e12fc3d6872f1f3e023c0da82b3056e085c10a8d4f12421c3c4af923f211618b466e4b3f896a05ac5478493091e12342488d631aae35646af83d10ca638f43148488800b19ec22c80df02d62a3c59f8dff1dda130c25f8d591ac6168c2458491081e357c6a9878d1cce0c040da80051a9d2cfe22c803f01be1ebc3d687930e5e3e7c04781b5036e0acc15b8cdd1a9e053c4af84fd0baa0f9a54bca970f1d0066141910d1a82353c02185d9044a0062599c0811ac23544145867b163a12fc17282e10f5a354c6a7875f04560b247c38e4885e7116474e42b1801e053a045c07f056218d41598d6301160bcc7584aed801e054256dc1731ab92b0622c93751f3d10ee63c85490abe10ec6ac4abbabbe05cc7408cdc957312346ac4aab884e355a553c4bd1c02514a54bc79728a512162498484951f03bc07a82908ef71dec3984a2b9ab228861e3845529e5282e7549450941319d46b04a059892563c6a049ff8e4a483a4efc427189126ae0b98cdc9353448c15b89958c6a353a47acba70df113ee051910b09f6111c32a8c551b6218f435c86bb0d5a1acc1508f4911ea431406045578f1a39dc2ab482990520742408c1a1054e204249fc00f141113ee0cf84fb1e9124a60f38ef0920b192416e8f71013a27fa08acda1120a4774347811491eb15fc2ab8ddf0ac50de61d78379037d2046a818810918f3eac9f648af8dde025c7474857823606fa3f3c6c3115d1f1e2c3915d0fce1bf23bad3ff1cc91a268bd809f11a119fea87809f148119b618285a79bb2004a24cc52b0a5a13dc7a644838d9e2a82199c00f04d109f64a9812314e909a638585bd04d2083c0fe86f71e1a0c7c34442698e1616f42bc85a709320d4c2b686f710ae053c13484831e1a5044199831f066210b421b8e5b23ba14cc14386eb11a2334c67f8ceb04fa33c2241c4b1085909f62a58aec84d31c2c2de857910ae053c2d3849906a61bdc7868309090610d4034827d050e1bac4688ce919ae33746788cf30936088c2fd826889071c2c2de85790dee3c341998331042a078ca0885a710ae053c24c8353084e1f4c24183710eb1126638585bd0af2215c2d386730cda0bec75b80f50cfe015c3e3814f0506)) (q (ReplayFast.packedGroup 6 0xb347d982d307d60fec02a8d611ab60014547842722660c3c1458d59062a3f4c22580d728420b44488891e862b113ca3980d31eea14b2145c45505150c3e47c88fd0c3a23ea169cd5d1ab600146aa8437213210b42998d5908a623dc2d28d5f03ce4c44a6d42d185a2542448d42d18c3a3ed2166c2cd05a235646aa83c509fa00147ef81cf193200fc22b83e10f1e1e543cb872b289e3f146ab842918910b467d984a1059a426422783d70a6600842898bcf0866060c04542cd9f662a3c28784251ac20b346f984a109be08fc0f3921b03d237da11fc6731aae2a3c06b881505be358c6d3849d047d0b362158c491f6610946ab8d59000a0064145cc77193105be2ff854282933d4469940bb80323122013ce851a2500661e3849523563f12002c00518922aec6ae4005800a356c0b5842b003216e401381490a36011c00780ba8293009c0028d5b003216d46af8d5d0856355421484d70dd635846ab83c328aa1e643b4800f02d6053c66e87b92742188446840279aba00146ad842b1aaa009c66e85050032529c0fc85b51abe168c547842909ae35846ab83c328aa1e643ce87690f224e8429f91eb0c4219ac58d4027836a00146ad80190b6a357c2dc816b085635540e08429099a003c6998d5703b251549888799293a4a2c3af80fb298a09841f18190803300146ad816b0856355400c8c99179e009c66e80470852003c6b08d570786022c05d81b5038234cc988949d01f6040c68981d5029215243ff81910b8e39dc3b0876507520c7475487871aa210441878da702db0c046a74149800a356c29684a51c5102ee0a7814b0212144a045c00f0dee072c7b182191c62053c0f2892f25a21462013cd5d000a356c2158d55151e045c0b78d1303c638448fe94eb004e1bc42bf808b1ab23a6425085e70642579a045cd5d003232640b5845715c23824262402782d6045c6ae816f1a26384400c93f103a100660028d5b004e072466e801908a211a423a8d591aaa0f140458c49085235746ab8495288646a43c7408b804e0724045404989b20a3a00cc0270392337418a8049004e070c69980810392337407f81cd000a356c0b58a8f008a10aca0f84291aaa53ac6ae8d611aae14140b7805f0786344c00c81e3262a35447d784df02a2129c33b8d628093009c0e48cdd039a070c0028d5b179e16ec7a38dfb1aba2c5c0b98c49008a42bc1454027800a356c0b58a8f004e312402482171aba05cc66e84cd18ed01260138c4900b200146ad8e731aaa05ac0e981e103ce07940f18d331abe354c689808102da33747f98c771aa2114423480e105ca35641e284970e7633b2013c0051ab605ac0229011001e13346ae892f029e384466e816f1a2500160b58a8f000a052402480271892404474a85771c7a0c8c10c402780920524002816b151e009c10b85771aba31d44d5402780920524002816b03ca078c0138d13043205b479c8fed19b901260a480491aae123c002816b151e147c2d18027042a0b3405983f502d62a3c0a4851f004e085416680b301761c3c1d48bcf000a16f4159920105a60b446a887511409009e0a4800502d6009c8088e950dd63ecc919800f0d12053c66e402783c6009a166c51f0b4605240248d57091e00140b58a8f179e07fc2de8c4901c60b341face5b25ba114402884bd1aaa3ba43d742cd979e2a3c0b580050292147c0ff85bd1892038c38783a90092355c247805f05a648046a082cd05a20fd22ded0112b9a3a5228fc1490092355c02f800502d62a3c10b821903a607840f381e5075234cc6af8d530102147c74a8f2b056651946a8451f8092355c547816b0292085c0f18d1303c234cc04081e51aa6074c71882191cce123c02f80051892038c0b68cdd18ee3a4c7f684510eae35443eb82e51ac63aac3388ea92b4d052600281c919ba052418a447d895a35621facd511cde353a0a4c005039233741fa81491a2605bc6ae43f5800a01140e68049179e0e0c7f083bd1eda42ba1c1cd610752355c247805f096a3544072867b0706358c6d386950c263c3c3c087890f961f34311860d0c490e0e6a881c31a6602040e681c90cf60e0c1db8d5303ae0b9458e4383851635440728cdd1a6603fc0da8bcf077e2c5c70e84511abe07645994149800a05ac8fe86eb0b46078c00781c919ba070c69981cd0092355c24784b51aba419c8e78d61085a0e0c75487af0e7e35441418149024214ec50a83752606369c54c4375a0be0dd46af83e38a9635621c1cd57289e104c6ac8c651b4d05266b08a8f179e48b40b4866b18da3ccc0a480a314a6358a024c00502d62a3c0248045084e003c6aa8d5d00c233740b785051a260e0c0e181cd29d634cc07f83e323fa1bac2d18d33036a358425a8a8f179e4ddc294841d0a42149420c90450d1e357c2de84910f7e1c2c2a58d5918c646f483281490b224c1c6b143e3800a2a3c0b58049001e018466e8d5d02de344c1c181c31a66020421394eb03c635542828d6104161074292868f1e2a357c16f8d51092207642d2867b10de2c721c1c1e3001e011480880a5125e400491986888093001418a8cdd1d2601340e48c77189201240b58a8f004e078c7e48e0f121a085a18acadb18910bd66c38290809300145478bcf0092022e56d8cdc809305ac63b81c908f611f490081e32bbd00160458005004f) (ReplayFast.packedGroup 6 0x54a0e3cd5d017e168c002854080c704ec25a84350276018c0d5c0110561018e6ab848f002202fc2d18a8f03560f2c0318d591dee326406f8a20835713f46ab8d5d091e02fc2d180050a821ed43db87970f5e513c6ac92950b2612aca3990e108a2326406f84bc8277277c09d84251ab504ee09d8c99006601a40e380bf0b4600147e2872b0f6606ac22884551ab212a429981db219e19cc0ff8a091ac507fe1e485a3151e358439f8d5105f6035c0ff832912020a3a0edc4910b26357a0d5c0051f8a1cac3d980db017e168c25e8493091a358c6ac89a9048e354209dc011000a39cc6ad84271892038c0d5813a838f004405f85a3151e071c64c8c751ce6076c6ad413b802239cc6ad8a8f18ea02fc2d180e30275076e00284271892038c1fa41c78206344c0828d33000a109c7cd8c488383004405f85a3000a0c3c73f8ee31dad004600881da829310ac624413b88a211ac55c84bc807f353c83d8d50802300440e08d3307c604040ea80051eae312400287211f89004601f8d55036a02fc002813b0292356c0e08d33084e35846ab848f1d02344c0ea810100220004a5b82df204a369c23e8e7c829300fc2158d548277037c06ec42b1ab500fe04380bf000a2a3c01f80df01b603746ad8c491aa208140fc8283098e35846a08efd0bb257546d4922d117100fe1f180bf007e06d400281490f3a1ccc09d808d1aae114422b8d590a6615240e08d3303aa198a0a4c005029104eea2994551ab616d46af40bf800a04ec05f81c71aaa084c16681b5079a11442348c99007e1034624842902f6355c6898411011a1cc43968e9712ca3d446af920b1a65104605f8005059a06d41e68451042611a464c81c71aaa00fc2068c490852355c09d817b1a2602dc7d8879d029307047168148881b3f1406d8fd4879b02fc10984a1151e137c1668d6103960f34214929503ce08fa1e6c4a1151e137c5e791c2859b084c05f8a8f059a11a463a42cd82760b3418ecc49056301f415842cd993200147e287211d220b34169c103020a0b4a166c13b2b820a2e007922484270a2c64c813b04260aa414581da8553040c00795528517358409d821302f6071c6248d551ab20f140028fd701b6115c0da91b10bb235040298e0e842735640e38d551ac2084c026804700a632646248d410bb246ba109cd131ab202fc00282130852355ca27879d1c5a3d4469981c1000a02fc2148d57289e1e747168f511a6604ec0c1936a8427344c6ac81c71aaa02fc09d8005151e312421980390946084c10b87211d223d44699923f03c231e47fd923d21021c347dd84df079a121a10bcc49000a01c2109c1c71aaa00140da8fd703b7072464c41c7817e04ec0028055085610946248d57038e344c0ed8d590032513c64c879d1ce638b40e2814883b731246ab828b151e0f2c25084df042610220e3c13b020601540e340bf82760b346aa8055017e040c0e3c17915d902fe6898d5d03b6356c1668d55038e02fc18e8d5f03ce04ec0028a8f1ac210d40c18217043a003c85481c9038217bc64c8d331e4a037c742879b05be369c25980d683b7356c1668d55038e0aa405fc005017e02dc249848f091a12dc25c82471ac6355c6ac8d51084e31247be87290f0e26a41888f431931071e1668d551ab63a0468981c7091e355c21382470521071e18e8d5f059a355402a8d5b02762a3c5e782a91aae10340ed81d51aa634cc08281c118f23fec91e81c723f648fc2a48e2b288e35647ae8eff08aa3262154c31d1abe079c1668d5500aa356c0028a8f0792109c2578c4901c6035c16f8e851a6604140e08ffb247a0aa4017440d9aba356c002800102b21c843da8545081a435c624440d863a357c0f382cd1aaa357409d8a8f179e060c6b08217043a003c0e585ef167a203458641598f2e3a44206801502b10fd6228846b1ab212346e8431d863a0f8e7408d12863b356c2488d5d0b4a0fd462483e306390fd60ab8583059a3554213852c863b001418e43e383ba001474887bd1ea21634699854918f10c760718f88859b356c18e8d5f092235742d28005151e0b3468983e303ba34cc0e08c7903c2152410b858d03061f0462487251cfd0f8e18e8d5f1aba356c1668d130b4a0f7409d80051ea21d6c71687bb0e4e151473f8c49030635849bb91ad2b0d0b3609d8a8f02f2078c0bd8217059a312218ec3dd1ab604ec00281e7063a344c1f1818329b606d40e481c1193234cc7cf901b1ea10f8e09d83dd063a344c6ad8005189239fc3908e910f4610ec0a4431d89fe05ee081804702f62bb218ad49728a50c3e547845108b231d464c42d38292344a166c005036a07247ec8c988517001423a8463193200646ac413b9aba0b346ad84fd000a2a3c145813b1f6631d464c8e4d083246dc16987910e4e3f140c18c4885a700145e785410a8616941a9851d1abd0a2e1668fb305a60fac1fd85110a1e01546b08d5d1ab613f40028a8f290a0c5418e8d57086a123c007814b15ee03ec0828d130a5a3fd4699830f03aa0a2ca5b8d591b4e0b44a398cad10290c765478ef7193200145e7842718923f1439387910a86150434085a52942357c3248df8862b52141668fb305a60fec6b08d5b000a0c5421a9337083a0c3c18e828b1ab10c76a428a8f0a663f2c6b08d5b000a0a44a108dfd1b5e358a18ac133290a))) (q (q (ReplayFast.packedGroup 6 0x4fc4699412982fe16d42e38e110e1253ac48480c3235a240a01dcd570786004466e850500be00ec03f8005151e03f40a98d5f03ce060c7d89021017a369c094871b0fea0cf46a782250699060e282879d0f2216ac2a04153a37e38bca2a40bf9aae35740088cdd000a356c00580df036a06dc69981251a2605449058d5f0b4a02fa0a8c01119ba00145e785a3017e357c2af85b723f616c40158f6d28e502fe07e848f03ba2594a5b80bf0f561ed4260927b0a8904960f0944d1c42384408594cf20d9023e62480db009501262348429189203840248d5080973564025805b989235746ad801119ba001401a806d0e423a448df8d1303c61cac3d985a5092210d402d8d60809735740088cdd189200d4002804b011e01b43908e910f9a46fc68984a1151e137c3398a8f0d1e0b7c3348d63093e198437d82f51aa5023e250801119ba00d40028a8f179e1144234846508ce3264036840d0e4206d40db878b1d2234cc8df91dd247a344c16f83a91fc2511c8068d511aa60dcc4d481df072e1bec6b1404b8b4635740088cdd189200d4002806d0e421c9c74887bd0f2246fc689804b21aa3552025c5a3189237cc2a485830022337401a8005151e35842128d5715e649742c68d6303be3d3c6a940158e2601b2005c1510522054409282b3189200540c180570022337404780ff1a6603f4689800b01f6054c6ad80df00760014547840d1f8a114422a87251ab20f2c80e86530456357c6a7849100963a6c6b18d5303be165a0a8c01119ba023c07e8d1301fe34cc07d81e902a1060e0088cdd011e03f468980ff1a6607a407d828f02a301f40b441259892001471f408f811e10d40088cdd0076001400a8183011e31247e287231cf604941a5812709fa1c843ae8e3f0566103422883cb095214cc1478f290bc60a4432285490022337454793f901ae074c9bd855d034a34ca047c015084e356c00a8d5d0306004466e803b000a023c2288151024e1d143a7875d0f7606ac6af81c18b4a15020d5c3cb0022337432994ad1a6615242ae81d70762354a0a8cd5b01be054c0c180150796355c247808f08a213f40a88d611382004466e8d5d0a0206ac33d8d51050648b20d5cd5b1aae123c0c180df0022337401d8005151e13043d787ad1d521d2475a84130fbe04946d385f30bf2005c2568635081e1aa46a78d5306760bac14e415189fa11446ae8005151e168c2d284bb1abe1e340f3865305be0544699817f004d023e6ad8d57091e35740c180df0022337401d8a8f011a023c39887371d521ecc25e85a51abe104c3c68d610cf6369c17d8d5083070054002801119ba00ec6ad8d5908aa10346249025155500566ad8d55000a004466e8d5d1f3e1cc43a480df0a0a3e4400a82f282a7356c06f801119ba00ec0028d5d02a635542828f9f05e61cc400a871882a719cc6ad801119ba00ec0a98d5908aa1234047415382a635743398d5b0022337401d80050306357c2d28491219e277a0c1c1530792277c0b6c01119ba00ec0028fc5081a114429986530a9200fc69941539ab619cc6ae8d57091e004466e803b011e11546ac845101be00140a98d5f0a5a16948678c4902fe05b20a9c6731aae123c0088cdd0076023c22a8d590956079c0a9416d9ab635746ab848f02da19cc0028a8f257a35840c18d5f0b4a13043d78ea90f6e104c2a08da709fa12b4199945d102a229ca6b93e0830712ac0f8823e82db14b425594ad0b3e054e11f8d60829b11ac5478ef7002247b4547846b1d5a01441e59249081104eea2e850a821301fc0088cdd000a2a3c07e81dd1d060b7c8ee403f802233740db80ff0e421c8c3ae872f0322004466e81b7151e07640eb8d5f1aa612ac78d8d87007d03762a48df2817f03f42c791f28177004466e80ff093600143df85491be6355405ad45526863e4202dca8f09821cfc33a8d5104ce358a02ace7f1dc62cba008c3e300aa35540028011020a34cc02d8c4900723e6410b405b802202fc02a8109213e06aa008c05b1a66357400880bf0b4600147a8875b1c5a1eec393854109fa0c7402a8d55002202fc0028a8f1cfe3f146ad8c990b7639a463a88732aa5016e02d80551aaa004406e8d5f03ba31e47fd90990176060c62480b51ab612440e040b580223fec02a8c79213202ec0c18c49017e08441b9854903c202d46ab85a3000a2a3c5e784a323ba0b7c09d8f7b1bf6326403f8fc501b61c8488b91e31ab2127c3148d6282770b7c05f85a3000a01340298c991a8201fc7e280db0e42478c75e849f218605b46b140dd80aa004405f81ed23f6219c90c8c7b1ab2427c2a480bb00aa355405f85a30b6a060c6ad8b35189102ee0a7814d00a638aa05ac0bf016a01549f440b5802202ec64c80b50552344a05ac15701ba2a3c00880bb193239a432a840b00aa355405f8005179e14b42c9859b016a16cc69983151ab502ee06e80bf017613346ad40dd951e004463a8c990176356c20580bf1d02344c06e85b515e503760088d5d00aa355405f85a3000a3ec43ce8e2d0f223d442a28d3306a6041414540bb80aa355400880bf0b46123c18780df154d018e002801880ab0044002813b1aae018c6ad8e73193201546ac80bb00c6037202ac0631ab610ac62483cb08c600447398c9900aa00147e287210e4e3a443c881c709fa102491682d304a2) (ReplayFast.packedGroup 6 0x12cc6b182e705da35441638d4e809307540088cdd000a47d201fc0ff1a6500ee229944280632a3c33d86751aa24fbc6b140178062012400b84271aa9005e02581b500920f44254803f1a66005c6af81d90022337407f803b1932357400285051f221d143a7875d0f7606442a4844f08d207046ad404b807632640188045002e357c6ae801119ba001454780a708d211ac6ad8d550b4a14142a085a50922011454780a708a2004466e87b50f6e3a443d791bf097a344c0728fef1aa1012601d8c99006201146ae801119ba2a3c6ab8049014e1144234846b1ab602fc6aa4049802e357c6ae8d570022337401f8d3301fe00ec64c8005036a02d40a68d548063005c6af803f1a6600ec64c8d5d08722a3c5e78c490096021c0708d5b1aa21284234804909b2355c01881b5039a02ec34694fc8063004466e80051ce60d4c6aa850502de515200bc01119ba00ec64c8d5d000a2a3c5e7803108a211a4235846d08de356c6aa8017014602946248e7f0e461da4a218d5703ce02ac90040a5806200ec64c8017014611bc2368a8f179e079c03e9200802f004466e8d5d00763264018846b1aaa141402084691ab652cc228803f1a6603fc0028a8f016202940da8f910e8a1d343a7874b1d7a1d743c387950e4e1e341f383e11cfe0b7c2ea8017189202f4141895f1aa2353c6b080e51e0619ec1d68312817b004401d8c99006211aca598d55151e337401f8d3301fe11442348d5b016202940da80051aba3e4402085050e9e1e541f38d410bb23582058c01119ba35742828041000a01140278c491a8239fc39187691cf6510c1f392311aae090445a80ab8a4a0622018c4ab0022337401f8d3301fe00ec64c8d5d000a2a3c0588d55006202ac054941f036a00846248f911a42113c3a280b30a923e82018c01119ba02c46aa8041007e34cc07f8081007632640028a8f056600c4022804f1892350402c878d05be0a846a7822505321df439287171cfe01b41e18d5b0092355a018c0b11aaa00c40088cdd007e34cc07f803b193235740028a8f014e06d47c88745039a06d46998a8f179e01943c682a11a9e3efc7a98d52816300ec0a68c98806300fc01d8c991aba004466e8a8f0162156c2aa8031017a14146aa846b1d5a01440844031816215542ad803f007632640088cdd151e00c40208d5508d63ab4084d0a32a0502f60088cdd007e34cc07f803b1932001454780bd0ec21c943a48109024e35540da8a1c8213079c547878d016212ac0088cdd007e34cc07f803b193235740028f91036a04246248e7f1ab611a494285b51f820c8426f4109808a3a54808829f088603767c9838c817b079c547878d016215241b9801119ba00fc69980ff007632640028195032602f40ea81d7036a344c6a98de305f20e646b18d51250a388410d8d5b1892168c33c90ce81632a3c058878c817f2a5ca2140b1802233746ae803b193212ac8708d550a0a01049f98373007e34cc07f8005151e0b7c1568d4f0162049c3a28ebd1f7e02fc14d8d53044208941598de31a82409c84840b18076326454781b50162029c0109472816300fc01d8c99036a111405886bb1f2631a4022804f051102c6156838f20c60be455a8e950511023e00e834720c6029201fc03b19322a3c01f8d5b011e357c255855f03da035c16f80b1036a47ec0d7801d0222029c052903908a20acc6f182f91ac63544249898e816300fc6ad8d5d007632640478d5f0956157c8708d5500223374282804103da2a3c06b80050162344c07e8f910e8a1d3c75e87970f2a514c6ab853308a20f8400b80bf038650ca05fc2df06e60ab414e8d4e8163023c6af803b1932070ca26408f807632640e1808f0076326421c803f1ab6021c6ae801119ba0014808846b1aaa52cc282807d1145023e01d8c99087200fc6ad80871aba1694248801119ba00140da901108a211ac6aa80410a0a023c25e87af0f261edc1f386810a8d023e01f8d5b1aba00ec64c81b50872021c808846b1aaa004466e804108a23a542d284910316001405880af01ca354409282c71d6e344c6a78d41044a15ac2738552810f3124071804a807f00ec64c8439151e2f3c234803f1abe021c2ac808f036a40447838c49009603846a886491fc237ec91e408f810e15640089085179e2a3c01d8c99007e357c23484a11aba10e466e808f20223c1c73992b51892012c6aa835301c214144b48d510c924a1c849911a811f00ec0e18c98810f00ec64c81c3288100fe234855f03da194c01580210ba206cc0548649207a16cc760403b9aba004466e80050076312406d8fc5010e34cc0db8d21007e002c06e8d54810f00ec62480051aba021c6ab8fc50e4e1e4439187690e421e5c21c808f1abe004466e855f017e37cc6aa8505078640842a191eb274102fe21c803b011e357c2af8c491aba021c6ab84ab01b6356c00581b5289a38a40a88d12810f10e401d808f1abe079c547878d0956312400883d1010e34cc2af80bf001606d46f081ad035e513400e8111055a062498f8114817f16d4905408787a2004466e81b702d900ee01d84290076109c2548087002233746ad800b036a06dc69981e1024a344c05f8d5f0d32157c70585a0817f037c24881088077355c6ae801119ba001405f84b5085635546b085050076344c0bf81291abe51543cc8e7b23ca)) (q (ReplayFast.packedGroup 6 0x19242e9821a845719241f584eb2142393c7d99521054a09240aa4225844a393c7d98649221e07941d98aef1b020a841d342258c920fac27590a11c9e3ecc362910f044a419c7f0812f1e760b74115802e844b1bc481a421b854a07b210bcfc71525084e0178f9329bd08360b1802e83ff1c3486641ed8c76506c31f41e9869a276a0edc1cf086d0766213946881cf039c2174017802e3ce20ebcb990df1075636a8420838f47b448741c590ce518c946851483833eec1c4405b9142016c4a38121126106ee00a8f1c836f136c19a955a835f38d451e41ab801e276a0d2c193001e00ac09081950236045c0d291ed12e506968f694ef12ed06561da94f72a01064e168891f08e2245a0c8c4eb1dd5062602b85908307060c54586210c3a2a240a38a8683074af4544861b150e1b440c1935d11bd060e9b08a6c82df0b8411290e682db067427780cd0c8e44240f5863a817b02f40e18da081bf1c3406f4159801e0dc20a9c603245905461d58eb9061208f47cb82d6829b161c3814149a0ce1bc437340bd83c202f2095c649162100260768008813302641b24129860e0c6a093c6431cad04969f4890a823b2c241814115a32a4c2a088d0670de21f4a084c23d06f103fe965922c81fb48dc1ee930d06a103ee16083db256d038e27589d481bf190c36185c507b2466446340498092143205fc8d10d0245ea05ec1c321b902eea9f834c814b02944d340b58b8a50da059d42f037502c64a0835081574fd42f440a981521b0c5bc40a9801e140c1168ded0cce1a2c789859b04d102965a08a92810f107c36a94692b8d01b600789e080c74b3c416405f953a186c549405b823a046c4eb4055a87616b2026c2570255012e8d687a91f5101261ee91ac80830104340884f14450106020931b144501060208a1b1c9e233c29e86e10baa55ac83540418092288c7d980411c9e2152020d2eb00810126020922d0b864fa489a86d507e647ba020c5eb0dae28a4366802b0db900fe0268105038a052a01dc57f014620a44014031805a0084131402ba0d617b2013c09d05b100662bb9286802f0794a6d400b9532543c00540158962129c21640118d9a120a005d4bd1b39001606382fb1561000600080051abd000600a8d55000210946ad800b1892038c02d40058022114400a8d55000210946ad80171ab2115464c8051000a002c62480e3220e34cc2468a8f03ce12bc06b852505be009a008c005001631240088cdd006a000400a8d55084a356c071806d0e561ecc00b8d59091a35846ae84bd097e16946af81e7006100560088cdd0016312401a80050c12004466e8d5d0a0a00140058c49002e35641e280351ac237946a08a8f0ed239ec1f0845108ae326495a81b5038600fc7c8400b8002109c6ae800b1ab6005c6ac801119ba355402083c508a614141f0878f0f4649c2005c4290003005c6ac801119ba00146ab8495000200540da800b003210ac6aa8d5d1f621e6473d8f9101f63d1200ccc490022337401a80171ab2355c00288748017355c00b8d59002233740028d5b289e1e84395800b21b23122005c0171ab2355ca278ea90f5e1e743c887990ed21e9400a80190b46004466e81b5001632640e181cd1ab600041e38495000a1db46ae803b0a82355427e8d610e7e35447a28283087a48b401591b48033004466e8015036a002c64c81c31a6603fc0e68d5b0002078c6ab80171ab200145e7944f0f321d7c00c80b301c603940c88c491aa205fc3b691fd06ea3f841de83312606358c85787d31ac219446d74019802e35646ab944f0f421cac00a81b5001632640e681c31ab600040088cdd000a2a3c8638c490eda47f400c845101520c8c1c140198002005c6ac8d57289e00540da800b19323aa43d787990f4a070c6998d5b03c61254a1384bf1abe00c46b040158002355c00b8d590022337400280191ab601247088c49006a038c00a40498032356c00081e31aae005c6ac8a8f179e168c024817f0096326406f84551c05012e80885bd08f63d02024c0191ab6005c6ac8d57092a012462440198002355c00b8d5900223374002804b0b4616d42dc8d5d1abe01540bf8c4900323264a278e730f3a35543c890d480ab078c00b8d5900223374002816927e2419c7fe810d1a660d6c2a5879e8097000400b8d591aae0f1c0088cdd000a2a3c7088c49006a357400c8c99289e38dc739879d0ed235543c894430a0a11442a192b50419012600b8d5900223374002803501c601540368d550e561ecc25e845108aa443c64c40018002005c6ac8d57289e005c6ac83c7092a149a000c01119ba344c00b8d591aae125400284510002355422b8c99009231240208fb10f3a1e84716872b073a47d2024c01119ba03f400b8d59092a00140229011220e06d46998d5d03aa3e440ac87448003344c0008d5b1aae012464c8149002e018c6ac40499a2600046ad8451002e35646ab8495002233740028bcf1ce6070c69981d5009235442158c49006a038403681590e41012673981cd00a23ddc7f0868d1bf64d342158188800311440088cdd01fa005c6ac8d57078e017c0428005151e11542298c991aaa01448878ead220e06d469981d5009203946a882c7059e353c6a08001044a1c6a024c1d50022337407e8d57002e356402487531d2e1d7c202819105be152c6af81e71e0a) (q (ReplayFast.packedGroup 6 0x2040418811037207040ed8d351a720b2416382ff282e24120edc081010612ec435907f1085070605181c10976073e4358393108507060408085010634ec69a82c70c6a34dc69f86771a7906f684a8f3c8373020404188411d92003c40541b79022222c0d7c8530102020c0d5d07f1479065681b886a83070204041818310a2220c83f884483070204042808320ae154c1be884a82cf033432e41559ce214cc36086d323be14d457f80d30ac104c604b809d014620440cc819d054e3394031820d019a2a6a093d07f108d041e057800d00fe020c61b8ca10e8e327204ac095274e041c1a587e3026202543878081010a1be43038575024e2202098c6f30d8a21dc09887f1012a1c3c040808500fe40fc816881711021b1ca41414b8c920a9c4a7413184160252093d02d10ed025609380952152220482c889e824f42a44444095a1520252092c08500fe3e7464d4095801e02543f88889024a026443487e3024e40dc44c4127834215cc040808500fe020c386861725721ac45d78bb316f612ac0e0863501d603b49094125801e049440b4095812a041e0078816812b020403f8095100a40fc43b81bd020e56ca04ad29910ee2224042807f18fa226481988690102020c04a8ec9109104963fc8848820f0f74042807f0106423c44992b7080221a2074c2a70c921f7440981eb0c79022e074808b23d6041c0a38125074203a404591eb020e051c092862112f504965468a7712ea2a7a083c08b150e4ba48398a7081171a0404580172ad647ac4d140e9813e022c0748017133103a6074809f020e04948f58b00824b027c82d91eb15c5041e0a380e9013e003c08383a120a218841b1410794062ba4971853711fe0f9499240f38c4201b2074c09f14bd033e0ca81308117027c42a80cf011617548f580e901e6393c491853d2b061b82079d56b011503a68f5808b019e2d0c1ac8b470c4253840d540cf818603a40678a35001e53744e940e98d02033c0459051248e28f429e8e4f11a9033e340808b019e00b407140cf8116033c0a281331f261dcc3f080cd2536032c823830721dd033e8f6808b81d2022c04f862129c2003c06789da81d3051c04f80f323d645b400780e91bba55f40c140f3813e090400780e993b6033c30e95ae819f0e8441c408b801e278412095b51bb9021e7c980ce80a72e8c5cb8679175100fe0d789da802f00fc07395c70052021c086801707fa1b14af4403f801e005c1fe83dd01ce1b14029803f0116030c54c80f3024a419c08b814b020e0414406906324d603a2092c053007e022c0618a99002e0fec1ee81250dee00fc079801707fa3ecc0aa8dd906464ab2092c23d042d03ce01f81ff007e005c00780530116030c1918a9909d64e1c08b83dd22c6186c16a80e8811700fc00b83eb1f66022c071821b04920c62045c03f087e005c1fd800f00a60f740738fb3011615bc4528c7d038a3cf421c812716762be43ea8b4e811700fc21f801707fa0fac0738fb309d6022c153885f22121aec359839b071a4fc49a9408b802e0fec07388e1002e0fec007803f087e192402983eb1f6613ac0458353024e1c3449a9079120206dc264881502ce38a46fb408b944a25dc5988ab701e606e201fc08b039e00fc09241cf8116014c01f8681039e2a6201fc649163e44d4007801707fa0fac0738fb30266033407182a51b62086c31f84ad1bfa473c01f8f3a839f44d400780e7002e0ff40a581050d02041c2ba83dd0d8a31b4831926b18bd04960459135001e039c00b83fd0296041408383fb00a615d43628c6d20c60494093d59502c50496512891b12ee20f455b408b81163ecc0928127041a038a093c0e7043104960738219210a15bc00b83fd0d8a038c0998fd30c9e0a946d881270d0a392a045c0530d8a022c09286810afa1c4403241258116014c00b83dd153249ac54e408b80a6039c00b83fb01162a4a079c11702364e1c4bb408b8116565459c90f5166d022eaca86df0a7a064c36e40539f6613ac36286d30fa61bbc378906700a6092411b8c7705b5014e073801707d60ff485490bf1ff2086200bc225001e49148548fdf0dee08ac83a80f32622039c71d823d022e13ac9f490990d8a005c49a9079039e195c89c86330d7e1b24029835113b628cc5a68a1480a7030c1a889db144e2d34509401781e608f483a811706a241d427580e701e6014c8c58103262249143e290a9045653049f490991fbe3ecc362802b03b63ce400b8061011604946f38ca50d9208b20edc28503b603dc21b422d8dba299a115c323044b4c4407393e9043103ce073931127d2086419180f283b7092c21940f39fbe1bdc9888fb320ea0b7480881da81d34f7c4f040e781e60c9c07490751f6642641068caf0fca4d2c20c8fdf0dee393c11286351e7652e40e780e6844b03a407994291fbd0836016821a81e703a484c8fb309d603cc10d91d281e703a49f48fb3083241d465780f3269503a627590a11c9e3ecc1f58225045615d42b7821b041a03a4a518e2882c7120436e40e989d64b0c074822b0ade19241f58fb31c3214b40f68533083a0a84338863881d30fac27590a11f6608ac2b7821b005e058c28885750de208943248e4f2946368c3bf80e9054e08b431c948d1bee55d4aad8341284508b670c941906d903a63248fa304f203a482f8e188437) (ReplayFast.packedGroup 6 0x9456b412581f2122c18f868e80d7127c69884971a56126c69480af09160acc035812502aa346a092c68b1bf901ae05780b70be2182c03580351a2a01bc3908e8d1d660492035cd230566333ca638c8900d6346c15b81258c6a345a035c2b3077201aa06ec8cd06ae4d9a057c4911a5a126c2488dad1b9214842948491184e125c6e6849f015e3752055c491093e02ac6ea80ab01ba127c6da83a901ee06040f1821d0b76049206ec0ab093e34c2055c497056602ac06e81271a3634ac0aac6351a2e0adc15a8c8902863442093c0dd0156125c09382b31b5618d46558d450287013c006412781ba02ac24b848b024e362c0a18d77060203dc347414398420ea415982b7056a32fc6a580ed299a11e40c081e31ef102b631880ad2ac504ae07b81811f4d049e24d8497021a160c1e88635075218c40938605030203dc0f183d50439049e1d48533030203dc0f182150ffe05a2092c7d302b104366e38d89021a32ec15b86351ae90436159800d009e18d46a482b51ae9037624b849b092234b46e485211b9a14a46d68c27015f45fc056c10d1e9902ae15983a900d61244696848b01330bec8f0409783261214ac3811d0c362a6204ac2cb12bd02164ed936d03d1020e17b8dd92535020689d8915249500ee08b803a80ff192c0d081b10b8a02ac1ec80dc809b280449e80891321000e040809700fe000c417804d20fa1fca001c081000645d441f4081800620dc040882f011647ac2e68832810320dc00180a9105620fc8288537109e209203fc0830006207c0618895103e0204041807f0006030c43e864320f225e432b94d1110902060408003103e020c061888e8107020441b807f103e432ca1f9249245a46b43418df3084a3abc419948f02490206001881f018620bc00180810dba187c41986450d86172c4b386d5083e465a040c0030d9620fa03fc081106e000c03f9279106501fe0018097103e030c27986d50106473491685c304ba17241f891c504ee021403f81b1089a02b4653408380062254961932d0555020640f92cd103e000c061882f2492171406f86c30c961c3437c808100fe020c2d7809525da02640f685591915026604a8635287d025606f85af245a171432591910c7220cca4781252a6e432a001d03100061fb2043c2a70c92418c81c85590722451431e40258ada4a1a001c83b012a42fc0958099004a1b0441380030da60dbc8298a6d0afa13ac988906728c63bac09983c9010d000e00180af0132003c4138081010a049c3f187051fd641640ca412b8132209c057800300fe020c7aa81270ffa0afc443412780fe020c82c8807057e226a05cc12114d90266007802500060264057882b0fc651d405c87f7206e2002083c1a1036213b43b88a651fa6272a05cc7e328ea01fc04182bf106d02be0128853015e214404c884d001e1f8ca3a903710b502be4298081010a415c4304025804a207204bc00f10121fe440e4025804a0204041837a804b20fc40f83931039003623490888007009404b800d191e01fc0428083193e041c0018cb127ae108a001c085001a01fc04b80af198a000c083812719821bec0c140af804a000c0838097001a323c7388127010a01fc7b48cb10a5a021403f8c8f1ce2321c0418c9f015e4af478e40af815e02e4042807f0be2182c1778c9a804b000c0838097001a049c324807f010a020c64f8c8f01a606cc08990d10d8200943199264804b323c7388e190c71003609381070006003406a80d3095a0e8c012844102a9003609381070006025c006918d0286200c8ad8da9032e04aa0a1c155231904ae2228900801b1b4c08380030c6a1b04006904f004a43442b093d2804b049c04b808100fe32446498c8d0df620fa006c127020e18d404b808100fe36c4095857f241250540f08c911926074464686fb004a0032095c00307ae14cc933812783ce000c083809715e21b4c3608c8f21a2063c35f85a100fe021425984af0b96331465c88330bea330a083c097020e0a9c6db8a7d2319041e6c082a7231a06646d440039022000a006c84b0ff22062001c003012e00340cd8655010a01fc041844709f645248958c9e801b111c64740038ae6424c04b808100fe020c0dc800d0006322ca0a8c8d020e40dc0e7410791360e4c42340039ff6000c083400d8102020c0d5888a8007157c03f80850106025c64f82a120520a942b98b550d820194324819f0336424c0da8003000e22bc821934d293632f461d800d196e015c066802f02860f242f890e919710036057800d010a01fc3a38cbe820f13cc369819f0336005c2b99093012e1b040da807f279611340d78fcb024e04ac150916122ca394caaa8107000d06be9e5844d0ae61b04032819f120222ba093c649010a01fc04192cf024e327c3198354824f192422586351bfa0b6204bc0a30102021404b87050c9e4334a3a8127252e097c0d7886520ae218a0d7c1af010202140db887b205a29b20dbc08500fe4164841886c835f0204442887d224a21c20cad02d10f1049e04b864f28ea049c0c1c1831115049e04b864f28ea060c0d74097814602040418127036e065404b81830356214a0cac1951115025e0e18097013a418c32482a70d760d1c503838a836f020404288871136415c43f4127838606dc2b981bd0382226c42d80810106204409341c18146))))) (q (q (q (ReplayFast.packedGroup 6 0x70a030c18500c106f620f8045808a017c6188c0f03be2dd45e48037000a2fd417280e10386307c21281bd0376073e1ca8be28387126c05b41c1800a038408f8c7702322e5a0dec00516ea2fd45e48c0f186230cc070803705ca077c24f80b6837322448c341b796ba0e545bf411f800a038406d8b8081e300141464045894a017c00280f1008a305c5ba8bf51792038407b8e770b6a137c228806f0e461cbc3b49187171a425461183c507c2001437a86ed0de61b1c616850511ea07240308da3030a0efa022c04516d6010c5b040f180be00145ba8bf51792038401b8e770b6a179c037845108ea1c8c5c6872f230d017e078805f04ee1aac3568057084a185407c86ad0de622fc31c405f8d861ab408f81b900be3b7c240405f823e06e436081b715321b0c360805e837309dc07841b78d5a3b7a0d9c5fb153106c65cf85fb1725056e00286c30d821b143638be9172e14140b989030bc2239a08fc0f1000a1bd437686c50de610cc5d88b7517ea30b401c811f11ea405c3908e91030a23340818105175a2ed40b88f50823f046461640f98d861b141e58463081103c607c80050d861bcc3638b6917f6056c1148c05290e10945fe80f10bea301c0d894ed023d06c65b4800517ca038435686f317fe18fc1648b8302cb00cc64040f197f610945fe800517ca038437a86c30dda1b1437986c701e255541e58bff165a52a40eb87a125161cac0b58f7c81e300145f280e117f6118c078912917fd056e002829081f303e400286f50d861bb436086c50de61b1c5f28b69180e0b9c01c8291180a08a433b901923461c841598797212228dcaab8b8303ae2ff415b84a317ba300c17e850502e62c54590890720861a0207cc0f907ba10ca09ec0050dda3ffa08fc63505b103e600286f50d861bb437986c70522182c11480f917062f945b48c0520324884391872f180614140eb8a3705663cec809863517fd03e611486c30d8e424412490de81e32fec23a8b82808b00e401b8bbe801b011400640eb8676175a068c3df0279020e06980c9128901c625290b880bb0904a8b403da3922e6a002c05d000a0cbc13d807101063bd40e181f70079020e35586f3257501763568edf00e100f637a86c30dda1b0436286f30d8e053c0e0400580e2051c041883100e217c4356805d000a0cdc07880eb083e3b7c13d827518022da45c18bbd17fa00f487440058d5a1aac002405d90621ab435580f900ba4f7419b408380e2020c06881ef03e6107c8fc40d1862e0e92041c08300e21ab413d8ede810701c418b8bf90d861ac4041903903722902041c6c117f21ac4337950e800b0354002407183621b0c36086c700e2020c01581c3034a0d4436186c1037a01c419180a4810701c41dc8c0480e306c435686f3010630140d9828716ea00dc9fc80711bfa2bec25884ad1852307c5348c2280e31ab40d886f3037a020c9fc8013036630141438b75006e047c3608a99186618e40db815b02d630140d886f50d5a1aac37686f30d5e3c7c0388c2d0e42046474888f502fa2eb42978f5124162ed2041c11f0d8206f454c81b10d861aac35886af0eaa020c13d8281050e3dfc4c08dfd01a236a40b2852f27fa167c91393bb17a217dc60840d18d822a6436187550d8e00ac4e380d10bee19645db8241169d03465e582412409020e3608a990d6203449c88bf92a1e020c00085f70bf6301c5fe84b11bf903463608a990d5a1bcc06880d31bfa301c2fb85a70001047e0e786ad0d821b1437986c702b251c40a793f9023d073e0d886ad0de601f40fe820f13023bf46fe863a838701f40fd89811e2906f6a7381b10d8612020dbc4a9183e17f46ec8bd8836306c414381b725d206f20e0c0bf03ad06f6602807d21e61b7a0dcc08b023e1a020dbc1b1050e0a0c19386c30d8202945de41b397920a0460241b1aa0e260478941af85424fe479d41ab887228620cfc39302a1042608483508337138c2c3854c832f49bc98241959286048c4e9418f84ba48b20c4cc8304c5060e1a29504819f1b5c0678b4b0c3e2ce2067c6d70a6e033a0adc1591809055655b824113d9050e1ec88c680e70e7c03993e482571714a8e824e824f206c2ed41258d8a38940c48a370a2d043636a9143083e173ca4340038006105205bc0031ce902be00187ce8157000c0ad409980061cf2035d4e31531009627a841924cd007600e82b905762f6a00ecbb9056e2eea004c48b015602bc035801d0132125c0048d8b004a02b60f1912a804b0acc7d48d77056e0ad465f8d4b009e5334323800f12d5002605b82b300122fc431a8be10ef20adc5e381431715002624d8497021a18c401280090c6a01a41598125030232aa012c3050c161d04ab140098c6a126c24b810d0b0600240568caa80130acc00484690a664fc497f401d80d602bc24b849b093e122c15985831b9e30bc0128db51b963644093801d0256331c15b8d790c5e078c1dd86f916263d8c2b985328257002410583492129049e24f81811b6900766da80f702561a3c86094131b8616ec7a683d1005200743ff905d04c237cc75d87d30cfd04960a1828c804b127c24d8dcb093e02bc0358583092e373c0558db5024a0a046a6922d004a1bbc3e9818107720562012cdd707720acc11d85cb0c6e10946bc8dc5057217646638ad315aa11a484a861f0a66) (ReplayFast.packedGroup 6 0x15c3398f4f00122fcc60a8c0d01c20b9480c87290f0e0c4c1d48181293d00260018673008a015c02c84db09ae001421284c9001230245f380e1203206040f194490e5208748b5878707520b7c1894009800619cc022805700b2136c26b80050de61bb4349815703be017401c805117e2038417291a3001202da028c003000a1bcc37680450d26135c26d805900ae19cc0288bf50302078c056821d17c60ea47538ee117b1014602b80390006001437986ed008a1a4c21284cf09ae136c02c8051030202b4753815b17b62f3463b811f1f05014601c81df02ae19cc07082e5203202dc39487c30cca017c08c805080bf1b0c36086c509e2561c2c483cf0c4d0176212800517d206040f180ad1d4e08745ef8bd307523b8202cc003008a387c02c81e301ee135c10e817928e1016600286ed0de604f434940578d561abc297804500ae2dcc0028b6700061b0436286f30d8e04645af810326a2438c5ae82dd16c20aec26b88b680af2da40be954716e501460c28181171d0116001803d800a4e6a001c6ab0d5e024400181810a5e02440018181030a0dac0b5805f000a011402b8b0b011a014401e8119184e2f5c5d58679185e47247c68c0a807b00145858b9300a62e3c7c6803c806b2b645619050806719dc73240038122015c0468051008a1b0436286c700062f5401a8ba3029e00cc0da81c9178a13a45c4403580ba011400186c30d8206946144033800a2c2c36186c50d8e053c06e81b503920acc0198b88800701443568edf011a017c33c867b0122001402280571616014414686f50dda1b1437986c717b230cc0018721241e01bc5c6803501f223d2001c2e300b202fc6188491000635b40578c0f176a07747438bac817f3a3437a86ed0de6079c7d684b3181e039447a81e70d861b0436286c702b202fc10387f517c6089c90e40e5800a1b0c36086c50de61b1c0a780dd03920b64180916b02b1017e002805105221b043618a9d00be2a42019c0331ec1024600280510521015e0228437008a2dc404680570cf62dd202bc08d01da015c0788b5d02e601445b182e3008a2dc407286c30d8a0c443c187890e5e1ecc0488249036e114422a8f3323362dba0dbc0050de603c40228b71011a03940768b5d00ae05cc0288b6305c60c443c1872f0f121ecc04882d928b63bb42468b770c6a2dba048c6c10d8e278436186c51e5226dc4e68451012244bc26141738d860acc15b895f16c903c65ba80f1008a2dc4a768b6f091a03b4046805116c60b8c07286c30d8a19eca2d831108a21e14aaa8ea907922db40b2c5fb295103c6a7680ed00ae1b0c37986c7056625aa076c05101e10236022800517de2d9c5858051011a03b45f281850d82001436186ad17ea3b7c0c940ed800a2e5c08c8bf0811b03b4391872f000a02345cb817317e102360b580050d861b14363928b029e06d40b28b8100663e7c0468be908a257220b2c16b0d8a1b1c07cc1c9029d03b600286c30d8a1b1c38a8be91f02483c0378e9f17762e0401a816b172e2f9406e928b029e028cae4405180ba014202fc6c70d02022c10285e080bb4cdc022c05f000a0a340228433083e014635686f30cda3632022c04500be10940de81cf00a22dcc076805d184103b60028bf1178e1b0c36286f3079653b423180f92b920b745c5835303d101760288b73000a2fc402f8bc7006e405c3908797084a30740de8045078e447485d85f103ae30ba028c4250386014402e80ed03820592076c05f01da1094a728051038603840db803719020724aa441b781c210945e08c81006a07245c840ed80ba01440e1805f084a047c0b280ed023e1bcc00282dd0d861b1479986c10d8e00dc80b87230e5e32045c282bb1e6a06d4aa6835307f22e7a0b2c05f000a059202ec0510386017c212800508a211d408f805d02cb2fac6878bba80bb047c02e80ed978205945be405d806e405c39087230f461cbc8c38b85092a148a028c1c300be0014028845108c611d45e18bed03722e1a028c1c300be011421281bd039e001436186c500ba03b4a7294ed00a2306c5e18bed081200dc80b83c10e421e5c85d8c25094e07ba02ec6c30d8a3ccc0e1805f084a06f40e780050d821bcc36382dd03b655341a981e1036e2eec5c08b9706be013402e83f8836f017c379800505ba06f435581f316fa06dc8c98dd883e7011402f83532ab207a636186ab0d821b14363839505760fe44e3919317290786379800505ba1b0436286c717862fb45c38ba105760fe20edc11f000a06d407c8bc317da2e1c7c08ed51e6903e637a81db01f1070e02f81bd039e1bd40e18b6f29da118c07c81e103b73ef499f41cf860a073a0e1c1db084a070c0f480ed29ca07be73e84de83d3076c2128b6d00be2d840028b6716ba07840da877b1e6907865b0800516ce2d7415d86f305ba1b0c3628f330d821b1caa6835307f22d7a0edc42516da0f1c24a805f16c200145b3845108ea2d748c3872d0f4610f200ec005003a2e045be82b516fd075e1828afa839f1ab437982fd0c7506f602f80f0808b1aac3578045094606f2022cb75008a017c0028bf51792073c07b8f1a83871aac35781bd894a14aa022c05f17922dd40de8c1f006e01140de85f1000a1ab43558bf5181e185496c80e105ca0c1403781c301ee1c8461887970f1a52a461141c383be)) (q (ReplayFast.packedGroup 6 0x393c065803501aa0eb452087e11b6e00b40188201083a07d403e891900e250340ae40d58042081472782030116080406a8fcb006a03e442f86da81f3007c101820101aa10740fa8919253e4dcc139946d1c0a4c9a03ac203040a022c727820103ea1ad435e84f5006a0eb41c88a4121361f841c382ad23ba107403a820103ea246403893731bb2126451740f1872224ea077d309037d03b62c3854f260903960d08573054e20441c5820711763eea051ca3309fa04845a4923a80cb028c1538c3d1b0213bc12a83171f26258a01dceb91c6a08f401d40018002019206ec001101902fe00086408037000400d40bb80023db205bc00124bd02ce00091d4815f00049d640ad8002481a04bc00128bd02460008c6c811b0004342407b800254ba035c0011bdd01a6000823480c3000437c405f8ae2007202ececf056a0dda004c001001231b4548403380024eba00ec01d21522934007803313b101161538649070e4a6c065830704f100e632a89b31b6e40f40d78670806700cc01c801d23e2011201cc03914f2267400b8a6b26c6237201cd0bf003900ce9af801d95060074019805d0566014401c8a7a80bb000401c8a810066007402e920700be2c9c00b905b160d017e924805d807200cc00e8051137d00e60008a81006600740c6808a806729fc54087db150200cc3108a7a806729fc916823d150200e49248a830d961b7475c8a3b0c8a2a04541801d235a48b497e823d20ca0ffc0258391052a00cc15e899c80b3171491694f502a646b4126813a80af090484640518b8a050a01ec6570cb201aa00ec01d007a2a02022d2bd14fd00f685f8045257a00f4595804512da051c594805123d62c9a028c6430b8a48b48d98fa5047a0f7457580fb248626f201eca81007a011405a8a830d9600e4028907312c101468978a6a808b016402e8045001e27c44ac8051159a44bc525884f0d022b2a028c04500a2003c02e8aa512b227c419d80571c6901760288a83248e28ea02cc04500a228f456492471505015e89d81170236292c477836f0291014e1c3838b0672062c059834c80a3003c4ec8045149a29fc1d691f10722267481c83af06720c2405d4047800237a2022d0a91502007600e803d008a095c1a94045a0ca00f200ec03d235a48b432285c507ee0fb411e81ed052a007201ec68114f500e600789d8803b25244ce82c114b900562e98029055e0d140c18605253900360078a26801326848f88a50800b003c4ee400387261dd2000c6af0de61b1436086ed0d561bd40018001001a01f4002842925b20022002c0010d5a4cbc0018001000a1bb4379869700fa005400686c30d8200745fb8c19185630cc603867b21e60a145a785d91795007636280030002001437686f30d2e01f400686c30d82007424280970071007635586c5000600740bd86af0a5e005421686c700fa1bd40a780010de61ab42c981c9091214cc31c403997ea19e4614401d800600540068001000a1bd437686f3023251c45d48b9d00a60a1413f8b911726526447a40158006000421392d9001a1bd435586ed0d821b1437986af00fa0026298811902f62ea45cf88f521e60022006c001000a1bb43798693001a000400186c30d5a1aac36086c5185a01f40bd8c03174a09fc30881a4801b000400286ed0de61a4c35586af0a62387c0f3800301de1b0461680690d8612bc06b800d00fa0142006c0010d5a1aaca1840098bea2a62000c00300020a140048119185a00e40008003002a007413f800c803b04640044015801200e40018429084e046400286ed0de61a6c36186c117e200545e340098072000400180050d861bb436086f3001209fc5f88bc7185a003421484270d3600566138c130cf617645a7400d97ae30b435686ab0d82307430a81b280130024006801500061b1c362807b00025274014814f2516011c379800505ba1aac36082592a0e1fd400e8f7f041622da00ac6f3000a003416e80090072000400186f50d861ab437686c10d8a23d401e88b704fe3c3476f89c6801b1b0401c800911ce000400180050d861ab436286f304fe011400a805700b201745c88b970bb204747868b4f1dbe19ec0dd8f1f17460b5c006405d80021b1c030405980021bd437686f30d8e018447a404580061bd435586ed0d8a1bcc363804511ea52740bd81d880af0004363806117390116001800104fe00e435686ab0d821b1c2138615153201840d8403d800a2e445cb82bb000d00e60008003030e00e402286c5000601a436186c70bc200f458c891d144e04840bb4051834a05dc0c94045a0a200e40008003030e00f600186f50d861aac36286c70d5e17847bf890f1cf241b201cc6570b0647040008003030e1b1436186c7007217845624039800a1bcc0008003050a03bc0f387f505ae061c36186c717e22f1c5f082b50bc22722000c001000601f46018c050006001436186ab0d821b1436386af28e2527408185311e4a10a49cd8096801301f40014001980a00145f28001180219ec00480030dea1bb43608e8b180603bc54e807d259e43ca000c0030d5a1aac3608429180a300c5fe8039000218542fd8a9900fa43ca01cc3052a0e2272004c4d70079000e0228003000a1bcc376869309b600240f3881480131abc355852b0d561abc2978003000a1bcc37680450d26109426b84db00b2) (ReplayFast.packedGroup 6 0x1629c80d0800700140048003001e011401a8fb3129a268453089dd0112215c05d88e080371ffc00e40098006005c01a801b00060114004803100b2007402586cb00822b3c078930480b3006c08380028083000c01880f1075900c600d8035008a00c436d8aa88063000c01a857d00064a04022801b001e27a44f992470019002601a801b008a000c2be8008803700d40018041104202ec001801700b2010400188211cce4c041a9800f12aa019c007801b00060104980882106a600c4198870d12be44241cd864c80cf287c001405980b2000a020c005001e011403380031f660d4c11e8095111a1b640b1804106a20434ae7404180063ecc022806700ea003c1a9823d00fe223400e89db0082263400689fd126e534433b82c2812b01148288ddd001901fe0018fb306a64bc400790850176232a03ac00f00ce000c7d9835315ea00c400d870f0aea0184acf809504c644240c182110736071445281ac80cf082c1018045001e019c9c7804500ce01d408b81c7266901d6022938525f5019e0228a848037000c00d85eb00b31c3c7d98005001e44d48c192392a46166478a820b06a6098c11488cb06d6397a00dc01b006b213c001401b808a2a1400d8045152a1b2c36f853d0d0655bc470401b808a003c4ee80031f66011454a8a3f0d961b7475c83d3047a55ac1a94005802e000e00d924900060114470800525c60162001c01b2492019c022894d006a000c00d8859047a492c0024003806a000c00d8005008a2534a0888f12545000e01a804b003600140228a511522253403e912f150a0e8400183d3266e28fc2e591412b6e37cc32e404b808a2a5201ac01b2492016200dc035245a08f4002804b1bba00d4916823d000a3ae451c899b04ba09348d683dd00361714322958920ca0fb48258074809700d4916823d235a0f740028eb9069a0d4435381230a0e00d4916825d049a46b400d85372b1228f4374894a803700d402580050fce171400d800f0422016c07e404b806a01fc00d804b013e1b2c83780a9040a239204fc04b0036001401a922d047a02a49258950809700d4916823d0b8a006c002800f20ca02fc04f804b052a02c407e82bd061a0652058d22d047a492c495409f813e00d4322818f25fa02c4a65409f817e00d4916823d000a003c04f40bf806a19140c792fd299602a4ade80c280ff00d403f922d047a3774002407f806a006c8d683dd015248b411e864525fa0fb429d85c5031e01fc00280bf019e035430f82c481ab249c82592a51305033e491904b254a25fa03fca47000a03fc01a4075928e03ec52d401b806a171432280a9000a48b483291ad047a0f744cd8a5b01f63ae44a38a390036030a01ac03500b301145374035806a01641058045006a01642bc800880cf081402cc059008a4cd202cc04511e100d601a804500b214ec4704059808a003c8bd904c800b0014924800f00b2276c033906506a608f432285c500ea46b41ee905b00fd0166033906506a608f42e2864500ea1b2c00780a90dbe46b41ee896707da01fc29d88c304220164058801d03da49a41568117041e068c9e840b18352473a02cc6cb001e1b748d683dd13c2187c126818f00b2180c06a8f5b0872116c33a91c11cca160c961899680cf019c03ac00f13c9019e00789d7000a019c058807501871f9c322924912ce01640ce834703f2426a03ac0b1000a164c0c7815f049a48b2002c0450009019e02280670152003449f8643251201d2033c00f00ce080c46280c32492037a061c04520a20032033c04500ce24fc00680b1801e416c4ed4067a492019a04fceb90161022e3238a0d07d21f82039cea30039019e2e28fa500e501160228017019d011604f80cf01161a0405680451182019a022c09f0186033c340808b01d603a405680e5008a1aec6db877f10be1adc29986d723d620d4310939d0dbe10cc03e84210e3903ae08d811d09aa1a04067808b015a1884079939d1c6a03ac28086de823b1a04067808b015a1754ad2841a823728e41ef87eb0d02033c04580ad0c42290a08cc57b23d1040e277890081f3158c00e40e7a436007206ac98913de279c9c58a02819f022c06780d50c42203c3f583a107ba4fa4474853b14ed035600786810af2024406789e101aa15e404894e1134903564f085d509022394ab592e301aa1b2c4cd80e720c22782073c5d52b4a538206ac9bb14221fec59140cf819e1a02033c00f0baa019a067c205011501ce916805100e501fe4fd893301f6262a028c07f00a101d61028ee51185019e37086dd0742106c34e86a1152a049c4f24035806a01d40fe820f04221a0452880cf1342035440a806681ab47c454840cf80ea07f410780350d022a5448c86cb28220f4c36e4075806a01d405dc0e71f660d4c27590a112be08f434080bb0696098c0868031045e56547d9835102c63e8c08b9085149102ee340800480eb00d43408a6f129a2a148978004806b003c10186d7040a00d42bf80bb0e22133c9e79421208500d603a86bb0ba6174406782050116393c1018a41075a00d2067c203040a022c7279047008a412c01a80f920860ab47b3407581aa080c36b820103ea01d40a38a172086376477e82a104b623aa03ac2050116393c06a80750402137c0678f25083e05fc21a40cf840a4ba436f80cf0db9035610182050116))) (q (q (ReplayFast.packedGroup 6 0x529c079414b826e064c03a8241029a423206ac6bb02ae03541c2863e81ab009c057857901aa064c0c1814b0d7a0ce419f834713aa03cc271818925c2045c0e8820503f2507c0c7815902d21d620abc0270af203540c9843902ae060c0a586bd06720cfc0b689d501e505b6271816d031304f4059834c82db0f7c970913708bd055e21c80d50316055c81680f282af003c057818b087215e404880d5026e064c2a9855109c2160c9bf811d203e00aa09ac02f055e575c31f84ad027100ae4f08187005604d20a5c38d07120bfc10581f9074903560d080d301aa0e241c682ff0c5e07140da8e7c81ab06840c1857901aa034c04880270d7a0cfc1a3801d038606240da862f005e0e2c3b6820b040a39f474d814a829b0f741ef93e901e504de0138066826348b40c940f7814603ca06bc40307de3fe43b9816d0305028e01380670117035c12080970dde034c0518391017e42341a885050116066c26680d081d316fc34e87c681af09040a483df2119028e06980bf01ae028c06840d7804643e402c400980d6034c06880d701760024869815281af03440f580d3225a03b2051c58722ba05340d5913080d715fc051806101a2009c035871100a2064c05181eb01ae019c0358711017e009c028819301a64d540c781370306073c2e8904a81af009c06980f101764d5c19c86a10bba0e22051c06b03d6009c069818b01461c44028819301ae03a407880bb26ae161c72e40e981a639442c380be81af03a4536824109c642342a983dd0872133caae40a381a2003c06b80bb014603b6101818e81af03cc9a080d38342035a064c18b224a0682030c0ed00c203dc06983b704060e2447986bd0d6e1aec0648f010c7103de06984a909560edc101838911e6477a076c0f701d9035e0d6806101ae04c40ab86bd07120e3417f8e7c82af06b42db801c826306b40da81c881af06b403080f701ae06f40e281c3096611fa07bc2ad071a0e2c35d94fa81af06b4076871101ae07140f38f3e81af03b40d680d701ea03dc06283a50d460e2a06bc0d70f1a0794950801c81db07dc8b540d5835e06e40e140ad81ca055c9b4811c807b0354074936913b5006e2bf865505460a7c0d0838919060d1c14b85570035009e01e803301da06640ce80ad216e19249c88f59004d02b681c803d067e041c19c80ed006602b49588649026230f2076c0ed03d1052e1b884dc81db00f4019820901da426c06586bb06fe103c3f440ed83f200f200dc01b003a06bc109403d807a06b40d082a7102600041c581bd008e052c388403d817e03b401e82a720c60e2c35d8391008e40f406a8657029900f605f80ed0c920a9c1c5803d0722053406840ed81a202fc0c580ed280a195ca5a40ed817e062c1c880ec83db06940d9801c83d7003c08341e9854e0e2a013c02710b906ce0d881b301ad07160d081ad0389078629c923a8193034c06487ee8287050c8ed813c81d703ac8ed89e083bb0d44a9f81dc83bf0d4411e922d0149077608c834e83b701d499d89e083b301d4091804083af3ae403f40f9835203e20e7c7c722ba1b3c21c9191030d07260d2801c838f15242d0401d8aca00720e2c5670039070e2b4801c8383111c00e41bd889600720d3c1a7003906e6226801c836f156400e41b58b2a00720d9c59d003906c62cf801c8343068400e41af89f200720d6c573003906a62b7801c834b13cc00e41a3846208ca0cac117160505ee95e80f28237491c08d412788e63b444ed40ef827a049c077813a8257067c022411986760222059c13d0482050a023c017008d023e95a8252810f0054050846b005e0464082808e808f0a9c32792b301660a9c02383910256500c0c381930b8208f404381850bbd021e0c99403030e1b3c2e0823d0bbe1c0437f817b0b06195ca22903d003a1aec2e8808725562402094c34d00e903fe1a388bc816700144b882a709de00144be84cf071a0c9c0f58694810b0eb45254047864e011c32780230e1602cc09484cb0d35011e193870b008e0a9c4644005801e06540d182a1089207dc45481a31bb200148dd80dd065624d423b958c800b068c11e82a72492064c4bc92cd24fe063c1a18085034a31f40bb8351027a001407f41a592f20d0c96680dd002e16020d1c19501ba0cac386864f1e763dbc0e694b8819b0db4066419586561c3432794e88007000c4b7419380062a4a051c003014500f6001803c82ab000c0aa404d800601320c7c00311cd029600180a48017000c005418d800609f20c3c003153106160018a548303000c9c6417f8006494a0bec0031e1105ee00183ce82f3000c1b44177800623420b9c0032a1d058e0018ac682bf000c313415d80062ab20adc00315a1055e0018adc82a7000c57341498006299a0a1c003136104f60018a008277000c55f41278006257208fc0031259047600189f68237000c4f641078006278a07fc003141d03f6001862481f7000c52b40f3800629d2078c003137103ae00189cc81d3000c4e140e5800626ba06fc003139d03560018b4481a3000c54540cf80062b7a061c003160902fe0018aa08177000c59240b180062aba04fc003135902560018abc8113000c522407f80062aca03ac0031465019e00189a680b3000c54e404b8006256a022c00312ad01060018984806b000c49e40318006254a004c0031641) (ReplayFast.packedGroup 6 0x8675c802306a100560b18e34802300040238027054e1f74a02903907160d1c0088015018a040c327832729710056a028667102a3bec0288d808023199c1538f7112e230f4196808d004206da000c027009a00e41c880010022061c337833f007a0212000c06b0072432401382a70c9201c467294b9009e00542778f93005e418c4b1811302160c1c31e90db08da1acc00087110b6e14ba038c06b0072032c1c882a7115a1aec3f486570dfe02fa035c03902c2360201cc027054e1f74a028387071618c4256803900c70a9c1c38345068e50143ee84ad0716014403181a7004202844e84021814e008409c4063854e0e1c1a394050fba12b41c5864900c652ac6fe81c1297101461538387068e0e2c03e87dc809b0a9c32480510d760d1c31f8071071601ac026807d818a024ca5581b91f2501ae15386bb0fd236dc01ccc3d1b0209d46fe832500721aec15386490c7e018c03581a680e30a9c02886bb0fd236dc324863f21920e0410f8f8f01ce013461e8d8104ea00e4035c67d245d0136026808e80a30a9c3248963207224e40639391060e52e46c0863d009b1114043403d804e041c018808101f500b6004802c806b068400e402d80ce00b40f58351047a0904098402d83d6002c0c6402983b202ea00bc32303b9002e01e80b50016051c01e400b80a2061c0c98017001e002c01a8107005200b406f402980a200f47d98011001e041c02681730052160c37e86570c8601ac37881a92852020c78981f127fa1aec4699378805300f4028800f1f660044083804d02e60e44275947d01a201ac37b86f10352161c10c86fd214201f432b80292bda1a448e994611bed01ae028801703263f7c1ee92bf00cd01360288193002e00f400884eb0e021bfc2c1865728fa034432193050352039c07c8fdf28c6419c0c581051e5e0f7476295d7257e0abc04f403580a2002c00b800f007a3ecc386833100ce01ac09e8035009a06fc08b906706ce1bdc95390b280d701440168192801700f42be80dd09d64e1c099931107d6298c0288193002e003c727802f003e15f40ac817300160c2403383ab26fe0472005c173073e01ac114800b084e0a42035c0a51a8500f600b8051007a4fa42f583dd032601ac0c3800f011501ae275806b167a04bcab5803d06ba460c20f86d50aea173c815403d807a1b5420f807107f60452038c06b09d600f459e81412ad63c9457b813f1fa2407c00b8fb328f604340388238807b213c0078051002e064c0c3806b022e3ecc01e80eb030e064c2398143186a196406f829300e901ae028801720ee41d40c983dd001e01ac0c3808b8b82177c935818080d7419c0d484eb226a3c9480f81f108ba01c40e3405180a20442034c1e7038d0146369935d257a005c00789250da613ac3e98191167a1bbc378841d024a3f7ca31842700a204cc071912100d20a346fe95d680c3230c46a92db1d89014685490bf043100b612088b08013007c322800880470114091807e801300b4057802b00460022016c0fb0056016400f85c5026e0c34916823d04ba093415e829501fe18fc80e91ac8057009c028801e8047007c011823d2075008e0078fb3003e008c2be806101a617140ce857d09d61cd4a0e813480473fac00f84070e2244d408b8351020d007e016801f028a47b200fc00f003e034c09b819301e6008c015806b0bbe09040f5406b8d4a03a4045402b81e6003c015806b032605f41ef80a30275007e0078137032601ac015802d003e009c32180e3012e1b5420f80cf06720242016c02d0b9602b405b826f1dbd033e2e586150c1e09c4315929a815b0ce40078027005a00ac09b81930123052c0c4408b80ea0904094402d801e00b411e8193030e1704015802704c6060c0d0802922de177c37b864307ba3f7c0bc402d830e00ac0c9800f0122190c0698029015a03cc271802d0d9e453c01191250672065a011c02300d6064c09b815b0116276a016c06b032601d407b80ce805300a401685d3026902b60c98137020e225c9c1409180d6003c056809103461182056c023005601ac0c98137004e1c447f580968123009c035800f030e008c015813703261bdc06a8897015a00f406b916f012202ca06bd37f13c1035600780270326061c2e0802b01aa06040bc85de81ab01ac0c380230056064c09b84730526047409e830d024d025e0c380ad012e0c348b784730482076a04bc9e102f24afa048c30d08e63b42015c023005601ac01180970c8e1c4427580910d0e035a048d049241229643b9841680d7008c0358fb3005501ae048806b07ba4c42035c06b00460244410857d0406003c0c989db027a278425d80750e72550c0c340918406063c09b819301e64d540f5406b8326015c09b402b8c8e01aa011c20b001e15e4011864701aa02440138137032600ac0c381490297041c120908d07be55ac079402b832617c4056802b048242348b783dd27d205e206ac00f00ea064c09b82410046191c846835107ba56ac0c24023826e064c0578023019e0354061800f00ea022c7d980ba81ab008c007814a8047003c0a680d5004505360078193026e05347d980f30116041a0a6c0af01f5008e09b8193004609040834023815e008c09b814d13c2047403cc30d00f10536057813723b60d3408b86a5029a04ec05188ab01e5053684683dd07be)) (q (ReplayFast.packedGroup 6 0x28e44cd801f14b61f448ad908700350286005802114ee0784546409f834a00e4378801d80b2271400e4079a62601e2014c27f0051017602e802881370a1c014409784f600a204ac2810051024e142802881230eb4028403f80c200fa047c05300ce0184011806f011e022e03080470de2022a047c41f011901a60378068811b0164298852d00d20692045ce8100f900b6038802c805700ac4f2406580a6019a008c01100c9009600889b280030094000408980222b92043c0110179006600c8000810b00449a64083802204b2040c0111de101fe008896280fb0044927407580224b6a039d3b7000101c600890c880df00449d9406b80224f22033c6e500010186383800080bb1b8c00040598da60002029c6d1000101460088a4a809b00444f7404b80220e7a023c0110431011600889f4808700444f94041802227e201ec01111ad00ee0088a4e80731f4c0004037802224a201ac001005200d41428cdb04fe33841118d0b0076339c95e80370072340c213841f1a02010c2ec82450ece3af474691d91a1a06ec85e8ce2807300ec6738029006a09fc67082e3050a336c68585fb1ad21dbc3bb8eb50f42104ca54849d1a0a343485e863519c500de0148035050a336c13f8ce11a1600ec67382b30576001ca0f80370eee1e8401c842708d6340c0b28d048073004400080370eee1f2c014803504fe0dbc3e990bf0de20acc01d8ce7050a336c15d80071d2a493c87f82b519c64af46858d0103761764686867702bd00de0088001005200d413f836f0fa642fc37882b30076339c1428cdb0576001c74a924f21fe0ad467192bd19c2088c68590eb23b2340c6868427037500d601d8ce7001e00a401a8437006e09dc67082e3007a1c8401c8e8d0566521c1108264807b00040088d07086a107401d8ce71882038485f802906de3a7c03781711ba633340f194131e0900e6000803b19ce00a401b827719c20b8c21a841d083e4af462080e11a161c843948ebd0f0e0c4433b8d0d1e3a0ba46714037886a107c01d8ce7188203846858cdb051a00dc03787211d7a00e201dc001217e00a4685827b19c20a0466d8223050e00ec3908e8d23b2343421a84b1243a361c67a403b80760044000802904f633841408cdb06de036401893b3282600b48ee8ccd19ea335490f810104d500ee014828119b60a1c7c08c40807300a413b8cdb04da376471a816f19c500d6000802906de1b4c01a93f119aa10d42928521086e1b940128d09083a0fdc378801d0272152c682403599ce31040708ccd0002004485f86d300520dbc0078c411a0e1b940b886ef1d3e259c3908e911ea23354030819d0431005600a801f803e251a00ace13002a16aa019c011019500c600880f5293d00b60088ff0805700449f189d280535214000402785e202aa011d35f0001008685f8000803f29dc00780170022292c53989d723e2491c1d6899b075e28e41c88309054e014a00bd2bd000100560d285830b0e06b401a4011a1520002004c0b913b500162fb918f2a5603f2001c8b304822382000c00b03d600240028015013e000400180450046004411e8a312bb90056001818d0002005c0164009856600b40044011800a01fc001924b00890026044800581e6000c93b803080070014924800101da064c0028027000601fc00480b107be00040198a3d0a72469a004c005004e000c03f800106461f4411e820326c2063a001c00500764b2c00280010646000c01986492bba3dc41509259052a3b240c58203039a063c6cf80bb14da054c86981ec800b001408780090021001600f8005002300440c7936103ad00461018000800b007c0c98241013e03c40008d9f01d9000e0008059000a000c00481eb002203c403f8eb9047a09048388192802307ac00a8003000204840764003801e00040018011002b003c0838059000200140ef401186d605da001c05900020cc430c80dc8003000c008806d00420054001801102fe38d400080948043000c00a801100da05fc71a802d0129004607d8015002207ac0c683508023008400a81eb047a0044016823d069600a493b92a5013e0f74761815480530104022938b023d00460f5801500221924014812b008100a60f580210c92048c1bc40218042000c00091f101e1008603f80bb248e292a00ac0090029000e007810700060dcc00ac173075a03ea001c00300560222001c015005a000c010807e802b004400a808880434a94022401581f60044327817302a1000e0078003023a0084072801102ba0054001802101ca292c01e804702750086001800f023a0f74010802b02ba00a475c4021801e000c08e82b31496012c93b802d02b9000e0bd80030042003c015811b00e90086001802b0042193c01e8039008f0f741ef9323032500f61ee92e48073030c0cf80b08043000c033800907ba0084014c23d04824cac0c9402182320d32001c029007200f41ee8067001e000c0839363031e00b44768021024649b4077402180820114010833b00b900f601c80a903260f7c014800f007a05dc02380a903261c2c1a884d30165011e385813d25063dba001c00f13b6000c71a802d147900f61ee92de807300a405d9247005a01fa014c011001e041c3278029004604240224029801e041c71a800f020e193c0cf8028805f01cc0d8805f09a20704039809b0365) (q (ReplayFast.packedGroup 5 0xc00280110011000e0038001001e230c00588d51166000c03c400b9186000c75c400980420004474800b001e00044618005000e236c47088d90cbe0f7c02b87391166238c029841f0b9e075401c86f10dde010435c86bd09ee3b7c05b8901012e027416e400780022392002c021008d0006007800b000e00040908a7700160014000800702420242002c00b0002001c0908051072629cc010800b0242014400a8008800327840058005003200ac0b5800700b60e4401089db0a72045c0b580390dde1bc403e8013019206744b385a9001a160c2968001083e1f8451680770c360652009c38900d626d2002c08f02d6001c08b8021007200b403780830116023458784290136024c01480131b822d646e18d47000a3592009c01313b5006600589d6800f006c0078019009600ac01089db000e33dc009c00b0a720242003c16b003a001c010801300164924007928b2b9231dc04280c1012610da009c01b001e0064025802b0042004c003801d0c9205ac3e8915b00f6095412482a100ba023c041808b241200bc034809304b22c3a009c16b008d001e005800f00360064015804b003a0acc0b5809b062e025c04a800700c201cc0a78cd9187e33ec66f82430ece1c7c746872323b2563c67e803500ca2bea003c01d064a025404b83170136003c00d801902d6004c16389db0056012c0478081006e01bc02391dd0106074c00381cb003e07b4a2289e4803f023c5168045248e27aa003ccd9187e33ec66f8089000e33e467e8223035a036c2c285f7004d004e04a801d062e19240b5804710060b6c04e808f0062021c63b80cd0025006600e8649054e006418b807f0d76023c0094019803a0a9c3248d81003e006403994b900e2018a00fc01d19ca024c6c0804f054e007c01280ff1202059c1e583d1086100966c082a70c92018c0388033297200947c7401f82d600b4a02401d803e003c005803b003600fc00e805123e2262a01fc043131a0c341d78042803b006c00e861b007e023c0224041967a01f4792401d8042006c02089db0a7205ac87e850906c2138434f865b009201349c0805f0039012629c850909ca0ebc2d4805502ea0c2c2c580988083264c8f880408077003c00f801b007600fe8f889868077002c00d802113b6014429c8048803f01b400dc0210016006c02881e10076006e050801b003e002c0b58a730a724d1c8438583013d007e00d80211511006e01080590036019c0058a6d0696007c91b936107ba46b44cf401f801629b41a59361069e245401f401b8142491c00ac00b003614e451c80150b4a46740478a708037002c9b283af075a47c4184839126c6) (ReplayFast.packedGroup 1 0xb8023000223940028001000647c44594003a492000a002c0010079000e000803d0002000c03a83ac8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32555 : (runProg 6 (evenMask 217) (s32555,get4 s32555 0) p32555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h46 h54 h58 h61 h64 h69 h80 h84 h91 h94 h100 h107 h108 h116 h117 h127
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s32555 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4243,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 Z795 80),Z5371,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1755,(R Z6550 u28 28),Z1755,Z1755⟩,Z2651⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4643,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1007 84),(R (R Z5486 u27 27) u91 91),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1972,(R Z6899 u116 116),Z1972,Z1972⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u1 Z398 1),Z4860,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1171 71),(R Z5746 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2140,Z7147,Z2140,Z2140⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨(R u80 Z578 80),Z5054,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1485,Z6058,Z1485,Z1485⟩,⟨Z2396,(R (R Z7695 u28 28) u116 116),Z2396,Z2396⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4326 u27 27) u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,Z5403,Z811,Z811⟩,⟨(R u107 Z1805 107),(R Z6658 u108 108),(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2677⟩,⟨⟨Z292,(R (R Z4736 u27 27) u91 91),Z292,Z292⟩,⟨(R u117 Z1053 117),(R (R (R Z5508 u27 27) u91 91) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2007 71),(R Z6978 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2941 57)⟩,⟨⟨Z456,Z4896,Z456,Z456⟩,⟨Z1217,Z5786,Z1217,Z1217⟩,⟨(R u107 Z2230 107),(R Z7252 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3351⟩,⟨⟨Z635,(R (R Z5216 u27 27) u91 91),Z635,Z635⟩,⟨(R (R Z1602 u91 91) u127 127),Z6146,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R Z2451 u127 127),(R Z7742 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4371,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z882,(R (R Z5426 u27 27) u91 91),Z882,Z882⟩,⟨(R u117 Z1900 117),Z6743,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨(R u7 Z317 7),(R Z4783 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5610,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R Z2055 u36 36),Z7024,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z482,(R (R Z4952 u27 27) u91 91),Z482,Z482⟩,⟨(R u121 Z1270 121),Z5845,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2264 u36 36) u43 43),(R Z7491 u28 28),(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,Z3388⟩,⟨⟨(R u80 Z679 80),Z5292,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1659,Z6374,Z1659,Z1659⟩,⟨(R u57 Z2509 57),(R (R Z7792 u108 108) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4467 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z910,(R (R Z5458 u27 27) u91 91),Z910,Z910⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R Z6879 u108 108) u116 116),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R Z2849 u53 53)⟩,⟨⟨(R u7 Z340 7),(R (R Z4807 u27 27) u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1132 7),Z5710,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z7102,Z2083,Z2083⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z5013,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R Z1340 u94 94),Z5974,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2339,(R (R Z7595 u28 28) u116 116),Z2339,Z2339⟩,Z3445⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5324 u27 27) u91 91),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1734 u36 36),(R Z6478 u108 108),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4255 u27 27) u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u80 Z799 80),Z5376,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1763,Z6570,Z1763,Z1763⟩,Z2657⟩,⟨⟨Z267,Z4667,Z267,Z267⟩,⟨(R u84 Z1017 84),(R (R Z5491 u27 27) u91 91),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1976,(R Z6913 u108 108),Z1976,Z1976⟩,Z2913⟩,⟨⟨(R u65 Z422 65),Z4866,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1182,Z5768,Z1182,Z1182⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7164,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z596 u108 108),Z5197,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6082,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2409,(R Z7714 u108 108),Z2409,Z2409⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4342 u27 27) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),Z5409,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1851 100),(R Z6682 u116 116),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u117 Z2748 117)⟩,⟨⟨(R Z296 u69 69),Z4745,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1060,Z5515,Z1060,Z1060⟩,⟨(R u71 Z2016 71),(R Z6996 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z464,(R Z4903 u127 127),Z464,Z464⟩,⟨Z1222,Z5818,Z1222,Z1222⟩,⟨(R u107 Z2235 107),(R Z7274 u108 108),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3357⟩,⟨⟨Z644,(R (R (R Z5221 u27 27) u91 91) u127 127),Z644,Z644⟩,⟨Z1606,Z6166,Z1606,Z1606⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R Z7754 u28 28),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4415,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z891 84),(R (R Z5432 u27 27) u91 91),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u117 Z1909 117),(R Z6808 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨(R u71 Z322 71),Z4792,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1108,Z5625,Z1108,Z1108⟩,⟨(R u100 Z2062 100),(R Z7043 u28 28),(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z3018⟩,⟨⟨Z486,(R (R Z4958 u27 27) u91 91),Z486,Z486⟩,⟨(R Z1282 u91 91),(R Z5852 u127 127),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2295,(R Z7548 u108 108),Z2295,Z2295⟩,Z3415⟩,⟨⟨(R u80 Z689 80),(R Z5302 u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u65 Z1689 65),(R Z6394 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),(R Z7823 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3795⟩⟩,⟨⟨⟨Z141,Z4547,Z141,Z141⟩,⟨(R (R Z941 u20 20) u27 27),(R (R (R Z5463 u27 27) u91 91) u127 127),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1954,Z6887,Z1954,Z1954⟩,(R u117 Z2855 117)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R Z4812 u27 27) u91 91) u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u7 Z1141 7),(R Z5716 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2102 57),(R Z7130 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R (R Z3121 u108 108) u116 116)⟩,⟨⟨(R Z540 u91 91),Z5019,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u84 Z1435 84),(R Z5990 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2346 u125 125),(R Z7647 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3489⟩,⟨⟨(R u71 Z742 71),Z5334,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1739 100),Z6502,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R Z2608 u116 116),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4283,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u80 Z803 80),(R Z5381 u127 127),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R (R Z1789 u36 36) u43 43),Z6598,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,(R Z2661 u116 116)⟩,⟨⟨Z271,Z4686,Z271,Z271⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5496 u27 27) u91 91),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1986 7),Z6929,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z2925 u116 116)⟩,⟨⟨(R u65 Z430 65),Z4884,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1205 u20 20),(R Z5773 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2180,(R Z7211 u108 108),Z2180,Z2180⟩,(R Z3315 u127 127)⟩,⟨⟨Z621,Z5206,Z621,Z621⟩,⟨Z1553,Z6114,Z1553,Z1553⟩,⟨(R Z2427 u43 43),(R Z7729 u108 108),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3633⟩⟩,⟨⟨⟨Z35,(R (R Z4350 u27 27) u91 91),Z35,Z35⟩,⟨(R u65 Z849 65),(R Z5416 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z6702 u116 116),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,(R u117 Z2757 117)⟩,⟨⟨(R u7 Z303 7),(R Z4750 u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1070 u69 69),Z5545,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2022 71),Z7003,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2953 121)⟩,⟨⟨Z472,(R (R Z4937 u27 27) u91 91),Z472,Z472⟩,⟨(R u84 Z1226 84),Z5826,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z7289 u108 108),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3375⟩,⟨⟨(R Z650 u69 69),Z5266,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u80 Z1638 80),(R Z6254 u28 28),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u80 Z2484 80),(R Z7762 u28 28),(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4439,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z899,(R (R Z5437 u27 27) u91 91),Z899,Z899⟩,⟨Z1924,(R Z6837 u116 116),Z1924,Z1924⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 Z330 71),Z4797,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1118,Z5636,Z1118,Z1118⟩,⟨(R u100 Z2069 100),(R Z7051 u116 116),(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u121 Z3046 121)⟩,⟨⟨Z490,(R (R Z4963 u27 27) u91 91),Z490,Z490⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5861 u127 127),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7578 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3422⟩,⟨⟨(R Z703 u94 94),(R (R Z5313 u27 27) u91 91),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1698 65),Z6414,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7839 u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4567,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z950 84),(R (R Z5468 u27 27) u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1961,(R Z6891 u28 28),Z1961,Z1961⟩,(R Z2876 u127 127)⟩,⟨⟨(R u71 Z366 71),Z4831,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),Z5736,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),(R Z7134 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3202 126)⟩,⟨⟨Z555,(R Z5041 u127 127),Z555,Z555⟩,⟨(R Z1443 u91 91),Z6010,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R u126 Z2382 126),(R Z7656 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3501⟩,⟨⟨(R u71 Z749 71),Z5344,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1744,(R Z6518 u108 108),Z1744,Z1744⟩,Z2613,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4311 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u80 Z807 80),Z5398,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u107 (R u100 Z1793 100) 107),Z6626,(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,Z2665⟩,⟨⟨Z288,Z4723,Z288,Z288⟩,⟨(R Z1046 u53 53),(R (R Z5501 u27 27) u91 91),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1993 7),(R Z6961 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z2929 u116 116)⟩,⟨⟨Z443,Z4891,Z443,Z443⟩,⟨Z1210,(R Z5778 u127 127),Z1210,Z1210⟩,⟨Z2187,Z7239,Z2187,Z2187⟩,Z3322⟩,⟨⟨Z628,(R (R Z5211 u27 27) u91 91),Z628,Z628⟩,⟨Z1581,(R Z6130 u28 28),Z1581,Z1581⟩,⟨(R u107 Z2432 107),(R (R Z7737 u28 28) u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4362 u27 27) u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z856 65),(R (R Z5421 u27 27) u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,Z6722,Z1871,Z1871⟩,(R (R u117 Z2766 117) u125 125)⟩,⟨⟨(R u7 Z310 7),Z4778,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1082,(R Z5576 u127 127),Z1082,Z1082⟩,⟨Z2038,Z7016,Z2038,Z2038⟩,(R u121 Z2961 121)⟩,⟨⟨Z478,Z4947,Z478,Z478⟩,⟨Z1235,Z5840,Z1235,Z1235⟩,⟨Z2255,Z7365,Z2255,Z2255⟩,Z3382⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),Z5275,(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u80 Z1649 80),Z6354,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u80 Z2495 80),(R Z7778 u108 108),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4458,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z904 84),(R (R (R Z5442 u27 27) u91 91) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1937,Z6851,Z1937,Z1937⟩,Z2830⟩,⟨⟨Z334,(R (R Z4802 u27 27) u91 91),Z334,Z334⟩,⟨(R Z1126 u94 94),(R Z5642 u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u100 Z2074 100),Z7086,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3079⟩,⟨⟨(R Z514 u27 27),Z4983,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1336 u94 94),(R Z5868 u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2330,(R Z7591 u28 28),Z2330,Z2330⟩,Z3428⟩,⟨⟨(R u7 Z720 7),(R (R Z5319 u27 27) u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),(R Z6442 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2576,Z3866⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4587 u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z999 84),(R (R Z5481 u27 27) u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1966,Z6895,Z1966,Z1966⟩,Z2888⟩,⟨⟨(R u71 Z370 71),Z4853,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1163 71),Z5741,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),Z7142,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨(R u80 Z573 80),(R Z5046 u127 127),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6030,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2390 126),(R Z7684 u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3517⟩,⟨⟨(R u80 Z788 80),(R Z5351 u127 127),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u100 Z1751 100),(R Z6534 u28 28),(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2621,Z4215⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4246,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 Z796 80),(R Z5372 u127 127),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1756,(R (R Z6554 u28 28) u108 108),Z1756,Z1756⟩,Z2652⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4647 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1008 84),(R (R (R Z5487 u27 27) u91 91) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1973,Z6900,Z1973,Z1973⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z415 65),Z4862,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1172 71),Z5750,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2145,Z7153,Z2145,Z2145⟩,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨(R u80 Z583 80),(R Z5055 u127 127),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1487,(R Z6062 u28 28),Z1487,Z1487⟩,⟨Z2401,(R Z7696 u28 28),Z2401,Z2401⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4330 u27 27) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),Z5405,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1808 107),(R Z6666 u116 116),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R (R Z2689 u20 20) u36 36)⟩,⟨⟨Z293,Z4741,Z293,Z293⟩,⟨Z1054,Z5511,Z1054,Z1054⟩,⟨(R u71 Z2010 71),(R Z6992 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2945 57)⟩,⟨⟨Z459,(R Z4897 u127 127),Z459,Z459⟩,⟨(R u84 Z1219 84),(R Z5787 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u107 Z2232 107),(R (R Z7253 u28 28) u108 108),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3352⟩,⟨⟨Z637,(R (R Z5217 u27 27) u91 91),Z637,Z637⟩,⟨(R Z1603 u127 127),Z6150,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2454,(R Z7743 u28 28),Z2454,Z2454⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4379,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z885 u20 20),(R (R Z5428 u27 27) u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1902,(R Z6754 u28 28),Z1902,Z1902⟩,(R u126 (R u117 Z2800 117) 126)⟩,⟨⟨(R u71 Z319 71),(R (R Z4784 u27 27) u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5611,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R Z2056 u36 36),(R Z7025 u116 116),(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z483,(R (R Z4953 u27 27) u91 91),Z483,Z483⟩,⟨(R u121 Z1271 121),(R Z5846 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2266 u36 36) u43 43),(R Z7522 u28 28),(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,Z3390⟩,⟨⟨(R u80 Z680 80),Z5296,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u1 Z1663 1),Z6378,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),(R Z7793 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4523,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z915,(R (R Z5459 u27 27) u91 91),Z915,Z915⟩,⟨Z1951,(R Z6883 u116 116),Z1951,Z1951⟩,Z2850⟩,⟨⟨(R u7 Z341 7),(R (R Z4808 u27 27) u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1135 7),Z5712,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),Z7113,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3104⟩,⟨⟨(R u107 Z523 107),Z5015,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u84 Z1431 84),Z5978,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2342 u125 125),(R Z7596 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3446⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5325 u27 27) u91 91),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1735 u36 36),(R Z6486 u116 116),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2596,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4263,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u80 Z800 80),Z5377,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1765,(R Z6586 u108 108),Z1765,Z1765⟩,Z2658⟩,⟨⟨Z268,(R Z4671 u127 127),Z268,Z268⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5492 u27 27) u91 91),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1977,Z6920,Z1977,Z1977⟩,Z2914⟩,⟨⟨(R u65 Z424 65),(R Z4867 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1191,Z5769,Z1191,Z1191⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7165 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,(R u126 Z3304 126)⟩,⟨⟨Z599,Z5198,Z599,Z599⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6086 u108 108),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2411,(R Z7719 u108 108),Z2411,Z2411⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4343 u27 27) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),Z5410,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1857 100),Z6686,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u117 Z2749 117)⟩,⟨⟨(R Z297 u69 69),Z4746,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u117 Z1062 117),Z5516,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2018 71),(R (R Z6997 u28 28) u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2949 121)⟩,⟨⟨Z467,(R (R Z4922 u27 27) u91 91),Z467,Z467⟩,⟨Z1223,Z5821,Z1223,Z1223⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z7279 u108 108),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3359⟩,⟨⟨(R Z646 u69 69),Z5232,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6218 u108 108),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R Z7755 u28 28) u108 108),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4419 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z892 84),(R (R Z5433 u27 27) u91 91),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u117 Z1911 117),Z6820,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u126 Z2809 126)⟩,⟨⟨(R u71 Z327 71),Z4793,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1109,Z5626,Z1109,Z1109⟩,⟨Z2064,Z7044,Z2064,Z2064⟩,(R u57 Z3019 57)⟩,⟨⟨Z487,(R (R Z4959 u27 27) u91 91),Z487,Z487⟩,⟨Z1288,Z5855,Z1288,Z1288⟩,⟨Z2310,(R Z7553 u108 108),Z2310,Z2310⟩,Z3417⟩,⟨⟨(R u80 Z691 80),Z5305,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u65 Z1692 65),Z6398,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7829 u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3799⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4551 u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z942 u20 20) u27 27),(R (R Z5465 u27 27) u91 91),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1957,Z6888,Z1957,Z1957⟩,Z2858⟩,⟨⟨(R u71 Z363 71),Z4816,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),Z5725,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7131 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R (R Z3123 u108 108) u116 116)⟩,⟨⟨Z546,(R Z5020 u127 127),Z546,Z546⟩,⟨(R u84 Z1437 84),Z5998,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2347 u125 125),(R (R Z7648 u28 28) u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3491⟩,⟨⟨(R u71 Z745 71),Z5335,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1740 100),Z6506,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R Z2610 u116 116),(R Z4046 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4287,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u80 Z804 80),Z5391,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R Z1790 u36 36) u43 43),(R Z6614 u108 108),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,(R Z2662 u116 116)⟩,⟨⟨Z285,Z4687,Z285,Z285⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5497 u27 27) u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1987 7),Z6931,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z2926 u116 116)⟩,⟨⟨(R u65 Z431 65),Z4886,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1207 u20 20),Z5774,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2183 u108 108),(R Z7217 u28 28),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3317⟩,⟨⟨Z624,(R Z5207 u127 127),Z624,Z624⟩,⟨Z1557,Z6118,Z1557,Z1557⟩,⟨(R u107 Z2428 107),(R Z7734 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4351 u27 27) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z851 65),(R Z5417 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z6710 u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,(R u117 Z2758 117)⟩,⟨⟨(R u7 Z304 7),(R (R Z4769 u27 27) u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1076,Z5549,Z1076,Z1076⟩,⟨(R u71 Z2023 71),(R Z7005 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2955 121)⟩,⟨⟨Z473,Z4942,Z473,Z473⟩,⟨(R u84 Z1227 84),Z5830,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z7322 u28 28),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3376⟩,⟨⟨(R Z651 u69 69),(R Z5267 u127 127),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u80 Z1640 80),Z6270,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2488,(R (R (R Z7764 u28 28) u108 108) u116 116),Z2488,Z2488⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4443,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z901 84),(R (R Z5438 u27 27) u91 91),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1925,(R Z6839 u28 28),Z1925,Z1925⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z331 71),(R Z4798 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1121,Z5638,Z1121,Z1121⟩,⟨Z2070,(R Z7058 u28 28),Z2070,Z2070⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z491,(R (R Z4964 u27 27) u91 91),Z491,Z491⟩,⟨Z1317,(R Z5862 u127 127),Z1317,Z1317⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7588 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3424⟩,⟨⟨Z705,(R (R Z5314 u27 27) u91 91),Z705,Z705⟩,⟨(R u65 Z1700 65),Z6418,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7844 u108 108) u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3824⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4578,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z969 u91 91),(R (R Z5470 u27 27) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1962,Z6892,Z1962,Z1962⟩,Z2878⟩,⟨⟨(R u71 Z367 71),Z4833,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1149 7),(R Z5737 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z7135 u28 28) u116 116),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u126 Z3204 126)⟩,⟨⟨Z561,Z5042,Z561,Z561⟩,⟨Z1447,(R Z6014 u108 108),Z1447,Z1447⟩,⟨(R u126 Z2384 126),Z7657,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3503⟩,⟨⟨(R u71 Z751 71),Z5346,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1746,Z6522,Z1746,Z1746⟩,Z2616,(R (R Z4195 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4314 u27 27) u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u80 Z808 80),Z5400,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u100 Z1794 100),Z6630,(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2667⟩,⟨⟨Z289,(R Z4727 u127 127),Z289,Z289⟩,⟨(R Z1047 u53 53),(R (R (R Z5502 u27 27) u91 91) u127 127),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1995 7),Z6965,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z2930 u116 116)⟩,⟨⟨Z452,Z4892,Z452,Z452⟩,⟨Z1212,Z5780,Z1212,Z1212⟩,⟨(R Z2188 u108 108),(R Z7244 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3323⟩,⟨⟨Z629,(R (R Z5212 u27 27) u91 91),Z629,Z629⟩,⟨Z1582,Z6134,Z1582,Z1582⟩,⟨(R u107 Z2434 107),(R Z7738 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4363 u27 27) u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z859,(R (R Z5423 u27 27) u91 91),Z859,Z859⟩,⟨Z1893,Z6725,Z1893,Z1893⟩,(R (R u117 Z2767 117) u125 125)⟩,⟨⟨(R u7 Z314 7),Z4779,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1088,(R Z5580 u127 127),Z1088,Z1088⟩,⟨Z2044,(R Z7018 u108 108),Z2044,Z2044⟩,(R u121 Z2962 121)⟩,⟨⟨Z479,Z4949,Z479,Z479⟩,⟨(R u57 Z1242 57),Z5841,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2258,Z7383,Z2258,Z2258⟩,Z3384⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R Z5276 u127 127),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u80 Z1651 80),Z6358,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u80 Z2500 80),(R Z7783 u108 108),(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3732⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4459,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z905 84),(R (R Z5454 u27 27) u91 91),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6852 u108 108),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z2833⟩,⟨⟨(R u7 Z335 7),(R (R Z4803 u27 27) u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1127 u94 94),Z5644,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u100 Z2075 100),Z7090,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R Z515 u43 43),Z4989,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1337 u94 94),(R Z5872 u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2332,(R Z7592 u28 28),Z2332,Z2332⟩,Z3430⟩,⟨⟨(R u7 Z722 7),(R (R Z5320 u27 27) u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,Z6450,Z1706,Z1706⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z3868⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4623,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1001 84),(R (R Z5482 u27 27) u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1968,Z6896,Z1968,Z1968⟩,Z2897⟩,⟨⟨Z387,Z4854,Z387,Z387⟩,⟨(R u71 Z1165 71),(R Z5742 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),(R Z7143 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3231⟩,⟨⟨Z574,Z5048,Z574,Z574⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6038,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2391 126),(R Z7688 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3519⟩,⟨⟨(R u80 Z790 80),Z5363,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R u100 Z1752 100),(R Z6538 u28 28),(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2623,Z4223⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4247,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 Z797 80),Z5374,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1757,(R (R Z6562 u28 28) u116 116),Z1757,Z1757⟩,Z2655⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4651,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1010 84),(R (R Z5488 u27 27) u91 91),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1974,Z6908,Z1974,Z1974⟩,Z2908⟩,⟨⟨(R u65 Z418 65),Z4863,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1174 71),(R Z5752 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2151,Z7158,Z2151,Z2151⟩,(R u126 Z3301 126)⟩,⟨⟨(R u80 Z584 80),(R Z5056 u127 127),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1490,Z6074,Z1490,Z1490⟩,⟨Z2403,(R Z7701 u108 108),Z2403,Z2403⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4331 u27 27) u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),Z5406,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1845 100),Z6670,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R (R Z2691 u20 20) u36 36)⟩,⟨⟨(R Z294 u69 69),Z4743,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u117 Z1056 117),Z5513,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2012 71),(R Z6993 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z2946 57)⟩,⟨⟨Z461,Z4901,Z461,Z461⟩,⟨(R u84 Z1220 84),(R Z5788 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 Z2233 107),Z7260,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3353⟩,⟨⟨Z638,(R (R Z5219 u27 27) u91 91),Z638,Z638⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z6154 u108 108),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2459,(R (R Z7750 u28 28) u108 108),Z2459,Z2459⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4391,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z887 u20 20),(R (R Z5429 u27 27) u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u117 Z1903 117),Z6755,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u126 (R u117 Z2803 117) 126)⟩,⟨⟨(R u71 Z320 71),Z4789,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1103,Z5612,Z1103,Z1103⟩,⟨(R u100 Z2057 100),Z7026,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z484,(R (R Z4955 u27 27) u91 91),Z484,Z484⟩,⟨(R u121 Z1279 121),Z5850,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2267 u36 36) u43 43),(R (R Z7527 u28 28) u108 108),(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,Z3412⟩,⟨⟨Z683,(R Z5297 u127 127),Z683,Z683⟩,⟨(R u1 Z1666 1),Z6382,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7814 u108 108),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4527,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z938 u20 20) u27 27),(R (R Z5461 u27 27) u91 91),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1952,Z6884,Z1952,Z1952⟩,(R u117 Z2852 117)⟩,⟨⟨(R u7 Z344 7),(R (R Z4810 u27 27) u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1137 7),Z5714,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2093 57),(R Z7118 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R (R Z3118 u108 108) u116 116)⟩,⟨⟨(R u107 Z526 107),Z5016,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1432,Z5982,Z1432,Z1432⟩,⟨(R Z2344 u125 125),(R Z7601 u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3447⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z5326 u27 27) u91 91) u127 127),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1736 u36 36),(R Z6494 u28 28),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2605,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4271,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u80 Z801 80),Z5379,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R (R Z1787 u36 36) u43 43),Z6590,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,Z2659⟩,⟨⟨Z269,Z4682,Z269,Z269⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R (R Z5493 u27 27) u91 91) u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1981 7),Z6923,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2920⟩,⟨⟨(R u65 Z427 65),Z4878,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1197,Z5771,Z1197,Z1197⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7166,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,(R u126 Z3305 126)⟩,⟨⟨Z609,Z5202,Z609,Z609⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6094 u116 116),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2423 u43 43),(R Z7723 u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4346 u27 27) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z845 65),(R Z5411 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R Z6694 u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,(R u117 Z2751 117)⟩,⟨⟨(R Z298 u69 69),Z4748,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u117 Z1064 117),Z5519,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2019 71),(R (R Z6999 u28 28) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2951 121)⟩,⟨⟨Z469,Z4935,Z469,Z469⟩,⟨Z1224,Z5823,Z1224,Z1224⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z7283 u108 108),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3372⟩,⟨⟨(R Z647 u69 69),Z5233,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z6226 u116 116),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R (R Z7759 u28 28) u108 108),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4427,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z894 84),(R (R Z5435 u27 27) u91 91),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u117 Z1914 117),Z6830,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u126 Z2812 126)⟩,⟨⟨(R u71 Z328 71),Z4794,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1112,Z5630,Z1112,Z1112⟩,⟨(R u100 Z2067 100),Z7048,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u57 Z3020 57)⟩,⟨⟨Z488,(R (R Z4960 u27 27) u91 91),Z488,Z488⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5856 u127 127),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7563 u108 108),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3418⟩,⟨⟨(R u80 Z693 80),Z5310,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u65 Z1694 65),Z6406,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),(R Z7833 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3800⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4559,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z944 84),(R (R Z5466 u27 27) u91 91),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1959,Z6889,Z1959,Z1959⟩,(R u117 Z2863 117)⟩,⟨⟨(R u71 Z364 71),Z4828,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1145 7),Z5730,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),(R Z7132 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3200 126)⟩,⟨⟨Z548,Z5029,Z548,Z548⟩,⟨(R u84 Z1438 84),Z6002,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2377 126),(R (R Z7650 u28 28) u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3498⟩,⟨⟨(R u71 Z746 71),Z5338,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1741 100),Z6510,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2611,(R (R Z4063 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4303,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u80 Z805 80),Z5395,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R Z1791 u43 43),Z6618,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R Z2663 u116 116)⟩,⟨⟨Z286,(R Z4691 u127 127),Z286,Z286⟩,⟨Z1023,(R (R (R Z5498 u27 27) u91 91) u127 127),Z1023,Z1023⟩,⟨(R u7 Z1990 7),(R Z6949 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z2927 u116 116)⟩,⟨⟨Z436,(R Z4888 u127 127),Z436,Z436⟩,⟨(R Z1208 u20 20),Z5776,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z2185 u108 108),(R Z7223 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3318⟩,⟨⟨Z625,(R (R Z5208 u27 27) u91 91),Z625,Z625⟩,⟨Z1563,Z6122,Z1563,Z1563⟩,⟨Z2429,(R Z7735 u28 28),Z2429,Z2429⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4358 u27 27) u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z853 65),(R (R Z5418 u27 27) u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),Z6713,(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,(R u117 Z2761 117)⟩,⟨⟨(R u7 Z305 7),Z4774,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1077,Z5572,Z1077,Z1077⟩,⟨Z2030,Z7006,Z2030,Z2030⟩,(R u121 Z2956 121)⟩,⟨⟨Z476,Z4944,Z476,Z476⟩,⟨Z1228,Z5835,Z1228,Z1228⟩,⟨(R u107 Z2241 107),Z7338,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3378⟩,⟨⟨Z652,Z5270,Z652,Z652⟩,⟨Z1641,(R Z6286 u116 116),Z1641,Z1641⟩,⟨(R u80 Z2489 80),(R (R Z7765 u28 28) u108 108),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4447,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z902 84),(R (R Z5440 u27 27) u91 91),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1928,(R Z6843 u28 28),Z1928,Z1928⟩,(R u126 Z2818 126)⟩,⟨⟨(R u71 Z332 71),(R (R Z4799 u27 27) u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1123 u94 94),Z5640,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2072,Z7063,Z2072,Z2072⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z492,(R (R (R Z4965 u27 27) u91 91) u127 127),Z492,Z492⟩,⟨Z1322,Z5866,Z1322,Z1322⟩,⟨Z2323,(R Z7589 u28 28),Z2323,Z2323⟩,Z3425⟩,⟨⟨(R u7 Z716 7),(R (R Z5316 u27 27) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),Z6430,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,(R Z7845 u108 108),Z2560,Z2560⟩,Z3825⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4581,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u84 Z997 84),(R (R Z5471 u27 27) u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1963,Z6893,Z1963,Z1963⟩,Z2884⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4835,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u71 Z1158 71),Z5738,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7140,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u126 Z3205 126)⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u140 140),Z5044,(R (R (R Z569 u16 16) u28 28) u140 140),(R (R (R Z569 u16 16) u28 28) u140 140)⟩,⟨Z1461,(R Z6022 u116 116),Z1461,Z1461⟩,⟨(R u126 Z2386 126),(R Z7669 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3505⟩,⟨⟨(R u80 Z785 80),Z5347,(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R u100 Z1749 100),(R Z6526 u116 116),(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2619,Z4203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4315 u27 27) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u80 Z809 80),Z5401,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u107 (R u100 Z1796 100) 107),(R Z6638 u108 108),(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,Z2668⟩,⟨⟨Z290,(R Z4730 u127 127),Z290,Z290⟩,⟨(R Z1049 u53 53),(R (R Z5506 u27 27) u91 91),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1996 7),Z6974,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2939 57)⟩,⟨⟨Z453,(R Z4893 u127 127),Z453,Z453⟩,⟨(R u84 Z1213 84),Z5781,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u107 Z2226 107),Z7245,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3326⟩,⟨⟨Z631,(R (R Z5214 u27 27) u91 91),Z631,Z631⟩,⟨(R Z1600 u91 91),Z6138,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u107 Z2438 107),(R (R Z7739 u28 28) u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4366 u27 27) u91 91) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z864,(R (R Z5424 u27 27) u91 91),Z864,Z864⟩,⟨(R Z1894 u53 53),(R Z6738 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R (R u117 Z2769 117) u125 125)⟩,⟨⟨(R u7 Z315 7),Z4781,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5584,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R Z2052 u36 36),Z7022,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u121 Z2963 121)⟩,⟨⟨Z480,Z4950,Z480,Z480⟩,⟨(R u57 Z1244 57),(R Z5842 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2261,(R Z7390 u116 116),Z2261,Z2261⟩,Z3385⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5285,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u80 Z1652 80),(R Z6362 u28 28),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R Z2501 u108 108),(R Z7787 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3750⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4462,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z906 84),(R (R Z5456 u27 27) u91 91),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6853,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R Z2847 u53 53)⟩,⟨⟨(R u7 Z337 7),(R (R Z4805 u27 27) u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1128 u94 94),Z5650,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2076,(R Z7097 u28 28),Z2076,Z2076⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z5010,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1338,Z5954,Z1338,Z1338⟩,⟨Z2334,(R (R Z7593 u28 28) u108 108),Z2334,Z2334⟩,Z3441⟩,⟨⟨(R u7 Z723 7),(R (R Z5321 u27 27) u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,(R Z6454 u28 28),Z1712,Z1712⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z3990 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4627,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z1002 84),(R (R Z5483 u27 27) u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1969,(R Z6897 u108 108),Z1969,Z1969⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R u1 Z389 1),Z4857,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),Z5744,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,Z7144,Z2136,Z2136⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨Z575,Z5049,Z575,Z575⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6046,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2393 126),(R Z7692 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3521⟩,⟨⟨(R u80 Z791 80),Z5367,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R u100 Z1753 100),(R Z6542 u28 28),(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2632,Z4227⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4251 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u80 Z798 80),Z5375,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1758,(R Z6566 u28 28),Z1758,Z1758⟩,Z2656⟩,⟨⟨Z247,Z4663,Z247,Z247⟩,⟨(R u84 Z1013 84),(R (R Z5489 u27 27) u91 91),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1975,Z6911,Z1975,Z1975⟩,Z2912⟩,⟨⟨(R u65 Z421 65),Z4865,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1175 71),Z5762,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7163 u108 108),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u80 Z589 80),(R (R Z5193 u27 27) u91 91),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6078,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2404,Z7702,Z2404,Z2404⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4339 u27 27) u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z823 1),(R Z5407 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1848 100),(R Z6674 u108 108),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R (R Z2692 u20 20) u36 36)⟩,⟨⟨(R Z295 u69 69),Z4744,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u117 Z1058 117),Z5514,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2013 71),(R Z6995 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z2947 57)⟩,⟨⟨Z462,(R Z4902 u127 127),Z462,Z462⟩,⟨(R u84 Z1221 84),Z5817,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2234 107),(R Z7261 u108 108),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3355⟩,⟨⟨Z641,(R (R Z5220 u27 27) u91 91),Z641,Z641⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z6162 u116 116),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7753 u28 28),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4411,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z888 u20 20),(R (R (R Z5430 u27 27) u91 91) u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u117 Z1905 117),(R Z6762 u116 116),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨(R u71 Z321 71),Z4791,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1105,Z5615,Z1105,Z1105⟩,⟨(R u100 Z2061 100),(R Z7033 u108 108),(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z485,(R (R Z4956 u27 27) u91 91),Z485,Z485⟩,⟨(R u121 Z1280 121),(R Z5851 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2268 u36 36),(R Z7535 u108 108),(R Z2268 u36 36),(R Z2268 u36 36)⟩,Z3413⟩,⟨⟨Z685,Z5301,Z685,Z685⟩,⟨(R u1 Z1672 1),(R Z6386 u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),(R Z7819 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4531,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z940 u20 20),(R (R Z5462 u27 27) u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1953,Z6885,Z1953,Z1953⟩,(R u117 Z2854 117)⟩,⟨⟨(R u71 Z361 71),(R (R Z4811 u27 27) u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1139 7),Z5715,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2100 57),Z7123,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R Z3120 u108 108)⟩,⟨⟨(R u107 Z532 107),Z5018,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u84 Z1434 84),Z5986,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2345 u125 125),Z7602,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3488⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5329,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1738 u36 36),Z6498,(R Z1738 u36 36),(R Z1738 u36 36)⟩,(R Z2607 u116 116),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4275,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u80 Z802 80),Z5380,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R Z1788 u36 36),(R Z6594 u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z2660 u116 116)⟩,⟨⟨Z270,Z4683,Z270,Z270⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5494 u27 27) u91 91),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1984 7),Z6926,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2924⟩,⟨⟨(R u65 Z428 65),Z4883,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1203 u20 20),Z5772,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2171,(R (R Z7168 u108 108) u116 116),Z2171,Z2171⟩,(R u126 Z3306 126)⟩,⟨⟨Z620,Z5205,Z620,Z620⟩,⟨(R Z1499 u125 125),Z6102,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2426 u43 43),(R (R Z7728 u108 108) u116 116),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3632⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4347 u27 27) u91 91),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z847 65),Z5415,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z6698 u108 108),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,(R u117 Z2755 117)⟩,⟨⟨(R u7 Z302 7),Z4749,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u117 Z1067 117),Z5540,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2021 71),(R Z7000 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2952 121)⟩,⟨⟨Z470,(R Z4936 u127 127),Z470,Z470⟩,⟨(R u84 Z1225 84),Z5825,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R u107 Z2238 107) u108 108),(R (R Z7288 u108 108) u116 116),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3373⟩,⟨⟨(R Z649 u69 69),Z5245,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),Z6246,(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2482,(R (R Z7761 u28 28) u116 116),Z2482,Z2482⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4430,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z897,(R (R Z5436 u27 27) u91 91),Z897,Z897⟩,⟨(R Z1919 u69 69),Z6834,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u71 Z329 71),Z4796,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1114,Z5632,Z1114,Z1114⟩,⟨(R u100 Z2068 100),(R Z7049 u108 108),(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u57 Z3029 57)⟩,⟨⟨Z489,(R (R Z4961 u27 27) u91 91),Z489,Z489⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5860,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7568 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3420⟩,⟨⟨Z696,(R Z5312 u127 127),Z696,Z696⟩,⟨(R u65 Z1695 65),(R Z6410 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),(R Z7837 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3818⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4561,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z947 84),(R (R Z5467 u27 27) u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1960,Z6890,Z1960,Z1960⟩,(R u117 Z2864 117)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4830,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u7 Z1146 7),Z5735,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),(R (R Z7133 u28 28) u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3201 126)⟩,⟨⟨Z550,Z5040,Z550,Z550⟩,⟨(R u84 Z1440 84),Z6006,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u126 Z2380 126),(R Z7651 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3500⟩,⟨⟨(R u71 Z748 71),Z5341,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1743,Z6514,Z1743,Z1743⟩,(R Z2612 u116 116),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4307,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u80 Z806 80),Z5397,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u100 Z1792 100),(R Z6622 u116 116),(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R Z2664 u116 116)⟩,⟨⟨Z287,Z4722,Z287,Z287⟩,⟨Z1044,(R (R Z5500 u27 27) u91 91),Z1044,Z1044⟩,⟨(R u7 Z1992 7),(R Z6957 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2928⟩,⟨⟨Z440,Z4889,Z440,Z440⟩,⟨(R u84 Z1209 84),Z5777,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2186 u108 108),(R Z7234 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3321⟩,⟨⟨Z626,(R (R Z5209 u27 27) u91 91),Z626,Z626⟩,⟨Z1577,Z6126,Z1577,Z1577⟩,⟨Z2431,(R Z7736 u28 28),Z2431,Z2431⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4359 u27 27) u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z854 65),(R (R Z5420 u27 27) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),Z6719,(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,(R u117 Z2764 117)⟩,⟨⟨(R u7 Z306 7),Z4777,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1079,Z5575,Z1079,Z1079⟩,⟨Z2032,Z7010,Z2032,Z2032⟩,(R u121 Z2957 121)⟩,⟨⟨Z477,Z4946,Z477,Z477⟩,⟨Z1232,Z5838,Z1232,Z1232⟩,⟨Z2254,Z7348,Z2254,Z2254⟩,Z3380⟩,⟨⟨Z657,Z5274,Z657,Z657⟩,⟨(R u80 Z1642 80),Z6350,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u80 Z2490 80),(R (R Z7768 u28 28) u116 116),(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4450,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z903 84),(R (R Z5441 u27 27) u91 91),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1931,(R (R Z6844 u28 28) u108 108),Z1931,Z1931⟩,Z2825⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4800 u27 27) u91 91),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1124 u94 94),Z5641,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u100 Z2073 100),(R Z7085 u28 28),(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z3071⟩,⟨⟨Z493,Z4977,Z493,Z493⟩,⟨Z1328,(R Z5867 u127 127),Z1328,Z1328⟩,⟨Z2325,(R Z7590 u28 28),Z2325,Z2325⟩,Z3427⟩,⟨⟨(R u7 Z719 7),(R (R Z5317 u27 27) u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),(R Z6434 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2564,(R (R Z7851 u108 108) u116 116),Z2564,Z2564⟩,Z3854⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4583,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z998 84),(R (R (R Z5472 u27 27) u91 91) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1965,Z6894,Z1965,Z1965⟩,Z2885⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4852,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u71 Z1161 71),Z5740,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7141 u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u126 Z3207 126)⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u140 140),Z5045,(R (R (R Z572 u16 16) u28 28) u140 140),(R (R (R Z572 u16 16) u28 28) u140 140)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6026,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2388 126),(R Z7674 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3506⟩,⟨⟨(R u80 Z787 80),Z5350,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u100 Z1750 100),Z6530,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2620,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4319 u27 27) u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u80 Z810 80),(R Z5402 u127 127),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u107 (R u100 Z1799 100) 107),(R Z6646 u116 116),(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,Z2671⟩,⟨⟨Z291,(R Z4731 u127 127),Z291,Z291⟩,⟨Z1051,(R (R (R Z5507 u27 27) u91 91) u127 127),Z1051,Z1051⟩,⟨(R u7 Z1997 7),Z6976,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2940 57)⟩,⟨⟨Z454,Z4895,Z454,Z454⟩,⟨(R u84 Z1215 84),(R Z5782 u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u107 Z2228 107),(R Z7248 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3327⟩,⟨⟨Z632,(R (R Z5215 u27 27) u91 91),Z632,Z632⟩,⟨(R (R Z1601 u91 91) u127 127),Z6142,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u107 Z2440 107),(R Z7740 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4367 u27 27) u91 91) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z873,(R (R Z5425 u27 27) u91 91),Z873,Z873⟩,⟨(R Z1897 u53 53),Z6739,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R (R u117 Z2770 117) u125 125)⟩,⟨⟨(R u7 Z316 7),Z4782,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5606,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R Z2053 u36 36),(R Z7023 u108 108),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z481,(R Z4951 u127 127),Z481,Z481⟩,⟨(R u121 Z1268 121),Z5844,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2263 u36 36) u43 43),Z7391,(R (R Z2263 u36 36) u43 43),(R (R Z2263 u36 36) u43 43)⟩,Z3386⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),Z5286,(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R Z1654 u94 94),Z6370,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2507,(R Z7791 u108 108),Z2507,Z2507⟩,Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4466 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z909,(R (R Z5457 u27 27) u91 91),Z909,Z909⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6876 u116 116),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R Z2848 u53 53)⟩,⟨⟨(R u7 Z338 7),(R (R Z4806 u27 27) u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1129,(R Z5652 u127 127),Z1129,Z1129⟩,⟨Z2080,Z7098,Z2080,Z2080⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z5011 u127 127),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R Z1339 u94 94),Z5958,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2336,(R Z7594 u28 28),Z2336,Z2336⟩,Z3443⟩,⟨⟨(R u7 Z725 7),(R (R Z5322 u27 27) u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,Z6462,Z1729,Z1729⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z3998⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4639,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1004 84),(R (R Z5485 u27 27) u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1971,Z6898,Z1971,Z1971⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u1 Z392 1),(R Z4858 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1169 71),Z5745,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2138,Z7146,Z2138,Z2138⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨(R u80 Z577 80),(R Z5050 u127 127),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1484,Z6054,Z1484,Z1484⟩,⟨(R u126 Z2394 126),(R (R Z7693 u28 28) u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3524⟩,⟨⟨(R u80 Z794 80),Z5370,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u100 Z1754 100),(R Z6546 u28 28),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R Z2634 u179 179),Z4231⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32555 ok32555)
