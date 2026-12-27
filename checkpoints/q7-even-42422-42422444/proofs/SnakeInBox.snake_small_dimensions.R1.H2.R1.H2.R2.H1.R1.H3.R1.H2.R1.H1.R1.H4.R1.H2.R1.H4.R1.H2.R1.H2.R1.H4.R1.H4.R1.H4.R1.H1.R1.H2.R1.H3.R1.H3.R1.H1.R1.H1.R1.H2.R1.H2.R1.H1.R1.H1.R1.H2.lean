import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s24790 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8855473069064303984668) (lf 155653) (lf 155653)) (node (lf 8412526040113757855906) (lf 1117019159479009382) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 5302214727) (lf 2105589)) (node (node (lf 112711552966797) (lf 8486322023603420708908) (lf 112711552966797) (lf 112711552966797)) (node (lf 24741897609229) (lf 1103489671985922086) (lf 24741897609229) (lf 24741897609229)) (lf 123709622509781) (lf 3187075)) (node (node (lf 6641530511650192507012) (lf 8412724202890844700724) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 34638307581975) (lf 855768595756695574) (lf 34638307581975) (lf 34638307581975)) (lf 15504023779) (lf 6346436649659320827928)) (node (node (lf 2080595991) (lf 9150666026733141884986) (lf 2080595991) (lf 2080595991)) (lf 1613893) (lf 7584211047) (lf 9150611964845915668504))) (node (node (node (lf 873787397950718084) (lf 9150395800859894513704) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6715398561535624495238) (lf 1103473177566429196) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1974479) (lf 3187075)) (node (node (lf 1695903) (lf 1117010366875762732) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 1103512763743715396) (lf 7449485359) (lf 7449485359)) (lf 15101272217) (lf 1035920280117379083)) (node (node (lf 2214797321) (lf 8264979114614571089974) (lf 2214797321) (lf 2214797321)) (node (lf 8120606761) (lf 882809985133166614) (lf 8120606761) (lf 8120606761)) (lf 1099004218327990436) (lf 8412490000317058220056)) (node (node (lf 6509830169) (lf 8855473095452583051340) (lf 6509830169) (lf 6509830169)) (lf 125907840311429) (lf 7584202800) (lf 8412490002516081475612))) (node (node (node (lf 73735) (lf 8412670153098246389800) (lf 73735) (lf 73735)) (node (lf 2751766537) (lf 1103503964429336596) (lf 2751766537) (lf 2751766537)) (lf 14295916739) (lf 3326223)) (node (node (lf 11879587985) (lf 963870387895451700) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 74773770190856) (lf 1450033) (lf 1450033)) (lf 15101305045) (lf 1116992772206690358)) (node (node (lf 10671595675) (lf 9150539923744552026166) (lf 10671595675) (lf 10671595675)) (node (lf 12550750362) (lf 891800694129475616) (lf 12550750362) (lf 12550750362)) (lf 1108016365720846502) (lf 963870386016403480)) (node (node (lf 11208532131) (lf 9150611997831264501844) (lf 11208532131) (lf 11208532131)) (lf 13356277897) (lf 2007267) (lf 7822239228152575868956))) (node (node (node (lf 10268844169) (lf 1080956277062713384) (lf 10268844169) (lf 10268844169)) (node (lf 96768365985928) (lf 1103490771094913056) (lf 96768365985928) (lf 96768365985928)) (lf 9003002018649834406036) (lf 3350935)) (node (node (lf 86321931657363) (lf 918833287144243252) (lf 86321931657363) (lf 86321931657363)) (node (lf 1080961228892078224) (lf 720652908340887564) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 6510329944) (lf 1117018060974129252)) (node (node (lf 15944663597068) (lf 1035927976967716918) (lf 15944663597068) (lf 15944663597068)) (node (lf 401441) (lf 8781505959779352690736) (lf 401441) (lf 401441)) (lf 13282196226605860044840) (lf 8486457120597125791768)) (node (node (lf 99517145063587) (lf 1117019165787357286) (lf 99517145063587) (lf 99517145063587)) (lf 113263389532354) (lf 16712130791) (lf 954848890023739420)))) (node (node (node (node (lf 548899) (lf 6715389554328785485864) (lf 548899) (lf 548899)) (node (lf 8412526040113757855876) (lf 1103469878763061256) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1695947) (lf 2007261)) (node (node (lf 918828892453707908) (lf 8265060173910305767468) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 26391299260428) (lf 134701315325990) (lf 26391299260428) (lf 26391299260428)) (lf 15101272279) (lf 810731504870522904)) (node (node (lf 7822230220957683957892) (lf 9150593965840568942644) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16510337207) (lf 855771894291628054) (lf 16510337207) (lf 16510337207)) (lf 15504007331) (lf 7822176175558769311768)) (node (node (lf 6375596055) (lf 1008923977966157900) (lf 6375596055) (lf 6375596055)) (lf 14295802051) (lf 132507192058063) (lf 1080947480969691160))) (node (node (node (lf 4630683653) (lf 963870387090145320) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 1103490769752735756) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1679505) (lf 3318163)) (node (node (lf 2214731789) (lf 1026915280154820652) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 134703731245130) (lf 7449600047) (lf 7449600047)) (lf 14832787659) (lf 1035922479140667399)) (node (node (lf 88520954912905) (lf 7822338321638029361206) (lf 88520954912905) (lf 88520954912905)) (node (lf 991257) (lf 118754235842582) (lf 991257) (lf 991257)) (lf 61029942616135) (lf 7527082313574408159256)) (node (node (lf 88521223381137) (lf 1008923978503028820) (lf 88521223381137) (lf 88521223381137)) (lf 12027736546106338197510) (lf 16175194289) (lf 6715425576528734748700))) (node (node (node (lf 1122439) (lf 1026938374059753512) (lf 1122439) (lf 1122439)) (node (lf 7046832169) (lf 134701583253526) (lf 7046832169) (lf 7046832169)) (lf 14430134419) (lf 3227927)) (node (node (lf 1543675923) (lf 819754095341912116) (lf 1543675923) (lf 1543675923)) (node (lf 7583703081) (lf 7010483398720960593928) (lf 7583703081) (lf 7583703081)) (lf 14832803997) (lf 112157300195339)) (node (node (lf 102815008776339) (lf 117659958853686) (lf 102815008776339) (lf 102815008776339)) (node (lf 516151) (lf 792723701350400036) (lf 516151) (lf 516151)) (lf 9076870067985174806694) (lf 819738702179123224)) (node (node (lf 15235080355) (lf 9150666041026793046100) (lf 15235080355) (lf 15235080355)) (lf 1777861) (lf 1859795) (lf 8486322014807327686684))) (node (node (node (lf 106507) (lf 7527082324569524437036) (lf 106507) (lf 106507)) (node (lf 90068884478223274941366282) (lf 1103512761327796256) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 135804653068487) (lf 3227975)) (node (node (lf 117108525670547) (lf 8265096207105371308084) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482805) (lf 6493947545257412608012) (lf 1482805) (lf 1482805)) (lf 123710025179297) (lf 1117019160485757030)) (node (node (lf 86322065875085) (lf 1116992771199942710) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 8781532989073698357310) (lf 5033730115) (lf 5033730115)) (lf 60480320782378) (lf 1026938372986011672)) (node (node (lf 125906229436579) (lf 1026943867457142880) (lf 125906229436579) (lf 125906229436579)) (lf 5167988748) (lf 16577781943) (lf 1026938373254447132)))) (node (node (node (node (lf 1335429) (lf 7527082322370501181480) (lf 1335429) (lf 1335429)) (node (lf 100616656707747) (lf 1103486371437723656) (lf 100616656707747) (lf 100616656707747)) (lf 13893198023) (lf 7919747166)) (node (node (lf 1187975) (lf 9150503889449974857772) (lf 1187975) (lf 1187975)) (node (lf 130303739125901) (lf 1103489672657010736) (lf 130303739125901) (lf 130303739125901)) (lf 14564384921) (lf 1035911486239457304)) (node (node (lf 10256632915856673923078) (lf 9150611980239078457396) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 8120623157) (lf 87967909806102) (lf 8120623157) (lf 8120623157)) (lf 57181383442500) (lf 8486258962213521129496)) (node (node (lf 12819095707) (lf 1117010369023246412) (lf 12819095707) (lf 12819095707)) (lf 125908377182403) (lf 1080995317645164718) (lf 6715371533333206204444))) (node (node (node (lf 11074084997) (lf 819747498272145448) (lf 11074084997) (lf 11074084997)) (node (lf 3288670247) (lf 134699570495500) (lf 3288670247) (lf 3288670247)) (lf 1974417) (lf 3227913)) (node (node (lf 3288604689) (lf 8855473077860397006892) (lf 3288604689) (lf 3288604689)) (node (lf 16040468655) (lf 134706147213416) (lf 16040468655) (lf 16040468655)) (lf 122060556353690) (lf 1008905281637974068)) (node (node (lf 87971199090824) (lf 918834386655871030) (lf 87971199090824) (lf 87971199090824)) (node (lf 34088820293658) (lf 720660609754202138) (lf 34088820293658) (lf 34088820293658)) (lf 61029808136231) (lf 8412526029114077249560)) (node (node (lf 725166411895472272) (lf 1080981572541087828) (lf 725166411895472272) (lf 725166411895472272)) (lf 15503777987) (lf 974947) (lf 8264952078723155656732))) (node (node (node (lf 79790579942186610048679940) (lf 1117010366607327272) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 92919941079177) (lf 1103469879971020826) (lf 92919941079177) (lf 92919941079177)) (lf 46734814781461) (lf 3195173)) (node (node (lf 14161240211) (lf 8486340042399976734772) (lf 14161240211) (lf 14161240211)) (node (lf 97318390276241) (lf 747672311913824264) (lf 97318390276241) (lf 97318390276241)) (lf 15101321423) (lf 123159664713824)) (node (node (lf 837756402579759250) (lf 8486511180285328752694) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015844192430) (lf 7969849215037097885734) (lf 105015844192430) (lf 105015844192430)) (lf 66528037642343) (lf 8412553050711841521688)) (node (node (lf 55528894275619) (lf 1080987070233444448) (lf 55528894275619) (lf 55528894275619)) (lf 118760544960648) (lf 2007253) (lf 9150422815860589019164))) (node (node (node (lf 1155085) (lf 8486313016404165951532) (lf 1155085) (lf 1155085)) (node (lf 837765199746654370) (lf 1103489671851704356) (lf 837765199746654370) (lf 837765199746654370)) (lf 1108004270019068102) (lf 3162443)) (node (node (lf 117108525703317) (lf 8855392017465150701620) (lf 117108525703317) (lf 117108525703317)) (node (lf 29140413874196) (lf 720652913172807692) (lf 29140413874196) (lf 29140413874196)) (lf 15101272225) (lf 6198808653873847435288)) (node (node (lf 990879889489084564) (lf 9150539925943575281722) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14161584323) (lf 8781541996272953114686) (lf 14161584323) (lf 14161584323)) (lf 16175177901) (lf 1117010365533585432)) (node (node (lf 99517145063557) (lf 9150621011627589025888) (lf 99517145063557) (lf 99517145063557)) (lf 14832738507) (lf 8121147497) (lf 8412724189696705167388)))) (node (node (node (node (lf 1597575) (lf 8412526037910170271784) (lf 1597575) (lf 1597575)) (node (lf 127005875314855) (lf 1103512759717183496) (lf 127005875314855) (lf 127005875314855)) (lf 16040714439) (lf 17249018097)) (node (node (lf 1302663) (lf 954857686116761644) (lf 1302663) (lf 1302663)) (node (lf 1062946280693907596) (lf 134702925938750) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 16711885013) (lf 1035913683047514123)) (node (node (lf 1677910025) (lf 1080962874132480052) (lf 1677910025) (lf 1677910025)) (node (lf 8120623129) (lf 855777391849848854) (lf 8120623129) (lf 8120623129)) (lf 130307497681093) (lf 6641602569237720039448)) (node (node (lf 1318945) (lf 1026932872340865100) (lf 1318945) (lf 1318945)) (lf 14295801989) (lf 1974385) (lf 6641602571436743295004))) (node (node (node (lf 11074183301) (lf 8486421100596199784488) (lf 11074183301) (lf 11074183301)) (node (lf 7046766631) (lf 1103473178103300116) (lf 7046766631) (lf 7046766631)) (lf 5704933443) (lf 3244301)) (node (node (lf 1187981) (lf 9150666019036560490540) (lf 1187981) (lf 1187981)) (node (lf 12819226791) (lf 720650709317632008) (lf 12819226791) (lf 12819226791)) (lf 1843421) (lf 1080962874132037643)) (node (node (lf 118757994471560) (lf 8412670160794827784246) (lf 118757994471560) (lf 118757994471560)) (node (lf 105015911211163) (lf 8781442900588476366880) (lf 105015911211163) (lf 105015911211163)) (lf 135805726941351) (lf 9150395792063801491480)) (node (node (lf 1008894837687255184) (lf 8855446078252865290324) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 127008023044291) (lf 811059) (lf 8855247889082935050268))) (node (node (node (lf 9740061028098951421958) (lf 8855464068462118993960) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 96768366002340) (lf 1103472079396962336) (lf 96768366002340) (lf 96768366002340)) (lf 46734747664404) (lf 3162411)) (node (node (lf 46731190542357) (lf 963882482523537460) (lf 46731190542357) (lf 46731190542357)) (node (lf 797232803100295312) (lf 8781442887394336833544) (lf 797232803100295312) (lf 797232803100295312)) (lf 14967038111) (lf 136353804247160)) (node (node (lf 15944730714125) (lf 8486529194683838267446) (lf 15944730714125) (lf 15944730714125)) (node (lf 860289795624386718) (lf 7969849217236121141290) (lf 860289795624386718) (lf 860289795624386718)) (lf 62129454227497) (lf 9150503878454858579992)) (node (node (lf 55528894341157) (lf 1080989269256700004) (lf 55528894341157) (lf 55528894341157)) (lf 12175328513094792527882) (lf 8121147495) (lf 9150503880653881835548))) (node (node (node (lf 81000834017446539126980612) (lf 7527091331768779194412) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102266259726498) (lf 1103503965503078436) (lf 102266259726498) (lf 102266259726498)) (lf 66526963769429) (lf 3309929)) (node (node (lf 99516339626117) (lf 1035945574119817268) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499191) (lf 7969687075554907602964) (lf 1499191) (lf 1499191)) (lf 1859683) (lf 8412417942723020161048)) (node (node (lf 1302559) (lf 8855464078357723643962) (lf 1302559) (lf 1302559)) (node (lf 15235342531) (lf 8781623061066245931070) (lf 15235342531) (lf 15235342531)) (lf 1080994217999302828) (lf 9150593950447406153752)) (node (node (lf 125906229502117) (lf 9150621013826612281444) (lf 125906229502117) (lf 125906229502117)) (lf 130305886871693) (lf 1153058410315284696) (lf 1026906484061798428))))) (node (node (node (node (node (lf 286725) (lf 9150620974244193681436) (lf 286725) (lf 286725)) (node (lf 8412490009117514285188) (lf 9150666050922397696102) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 7449731147) (lf 2105581)) (node (node (lf 774704907479523460) (lf 819749697295401004) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26391299309604) (lf 1103490771497566246) (lf 26391299309604) (lf 26391299309604)) (lf 14564384981) (lf 3219847)) (node (node (lf 7822122132367603810436) (lf 8486511179185817124916) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802505322663) (lf 1071941381091704854) (lf 135802505322663) (lf 135802505322663)) (lf 15369789635) (lf 6641584554839210524696)) (node (node (lf 4228112411) (lf 8486457149184428113996) (lf 4228112411) (lf 4228112411)) (lf 55531042086981) (lf 7449960551) (lf 1035911484293300248))) (node (node (node (lf 872488965) (lf 6863008542915004121128) (lf 872488965) (lf 872488965)) (node (lf 8486285992611741450374) (lf 1103475376589717516) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 16175079631) (lf 3252619)) (node (node (lf 1695919) (lf 1008900881645305900) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 134703462809670) (lf 7449468971) (lf 7449468971)) (lf 136904298930329) (lf 1116985075625295912)) (node (node (lf 48930482233353) (lf 8412553067204515938358) (lf 48930482233353) (lf 48930482233353)) (node (lf 8120606745) (lf 891817184522125334) (lf 8120606745) (lf 8120606745)) (lf 9003074083391570215076) (lf 9150359763266782461976)) (node (node (lf 88521357631641) (lf 9150621000632472748108) (lf 88521357631641) (lf 88521357631641)) (lf 125908377182341) (lf 7584153648) (lf 8486276978811053899804))) (node (node (node (lf 188423) (lf 8486457129393218813992) (lf 188423) (lf 188423)) (node (lf 7046766629) (lf 1103512760522489876) (lf 7046766629) (lf 7046766629)) (lf 14295916691) (lf 3195157)) (node (node (lf 1319057) (lf 8264961099116549947444) (lf 1319057) (lf 1319057)) (node (lf 3288703017) (lf 5903651732698609958920) (lf 3288703017) (lf 3288703017)) (lf 15101305037) (lf 1035930175722176523)) (node (node (lf 102814874558611) (lf 1008923976489762870) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564735) (lf 972865487422292000) (lf 1564735) (lf 1564735)) (lf 1071983720075411622) (lf 8264961083723387158552)) (node (node (lf 11476967587) (lf 1035944469642133588) (lf 11476967587) (lf 11476967587)) (lf 1777863) (lf 2007251) (lf 963870386284838940))) (node (node (node (lf 11342585993) (lf 1116985074618548264) (lf 11342585993) (lf 11342585993)) (node (lf 1400875) (lf 1103492970118201376) (lf 1400875) (lf 1400875)) (lf 9002984002601856041108) (lf 3195205)) (node (node (lf 99516071190675) (lf 8855355988668131672116) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691421747) (lf 792710503452557324) (lf 3691421747) (lf 3691421747)) (lf 53332622901280) (lf 126452897759334)) (node (node (lf 17594132365324) (lf 8855473083357955145782) (lf 17594132365324) (lf 17594132365324)) (node (lf 4161142816) (lf 7969885249331675054128) (lf 4161142816) (lf 4161142816)) (lf 61030076604459) (lf 8855392002071987912728)) (node (node (lf 125905424130211) (lf 136353804124266) (lf 125905424130211) (lf 125905424130211)) (lf 1679437) (lf 16712130775) (lf 8855392004271011168284)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963864889531924520) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1103472077786349576) (lf 1368103) (lf 1368103)) (lf 1695943) (lf 1941725)) (node (node (lf 385041) (lf 8412634126500250615852) (lf 385041) (lf 385041)) (node (lf 97318390292645) (lf 1103512761730449446) (lf 97318390292645) (lf 97318390292645)) (lf 136904298930391) (lf 819738704125280280)) (node (node (lf 7822230220957885309060) (lf 8486529193584326639668) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16510279846) (lf 882793492458504214) (lf 16510279846) (lf 16510279846)) (lf 1035953273856082082) (lf 963862689434894360)) (node (node (lf 10805829787) (lf 1026938376475672652) (lf 10805829787) (lf 10805829787)) (lf 15369543875) (lf 132507192058031) (lf 1116976278525526040))) (node (node (node (lf 4630814725) (lf 8264961092519480180776) (lf 4630814725) (lf 4630814725)) (node (lf 1384489) (lf 1103492968776024076) (lf 1384489) (lf 1384489)) (lf 16175079629) (lf 3350935)) (node (node (lf 3288473613) (lf 8855464070661142249516) (lf 3288473613) (lf 3288473613)) (node (lf 11879702699) (lf 1103512764146368586) (lf 11879702699) (lf 11879702699)) (lf 14832722075) (lf 94565113888779)) (node (node (lf 119307817394325) (lf 8265060179407863906358) (lf 119307817394325) (lf 119307817394325)) (node (lf 8120508441) (lf 130849266532374) (lf 8120508441) (lf 8120508441)) (lf 61029942616103) (lf 7822230218754297856024)) (node (node (lf 123705863938201) (lf 1026938377012543572) (lf 123705863938201) (lf 123705863938201)) (lf 1468229558850871302) (lf 16175177905) (lf 7527082315773431414812))) (node (node (node (lf 1368199) (lf 1035945573314510888) (lf 1368199) (lf 1368199)) (node (lf 57727649128457) (lf 134703328296982) (lf 57727649128457) (lf 57727649128457)) (lf 1728707) (lf 3277079)) (node (node (lf 1812127763) (lf 8855256909476329340980) (lf 1812127763) (lf 1812127763)) (node (lf 97318524526761) (lf 7969714090555602108424) (lf 97318524526761) (lf 97318524526761)) (lf 14832738461) (lf 1080976068271767563)) (node (node (lf 10671579283) (lf 1080981570527821878) (lf 10671579283) (lf 10671579283)) (node (lf 4228341815) (lf 792724800862027814) (lf 4228341815) (lf 4228341815)) (lf 62129454243941) (lf 8855256894083166552088)) (node (node (lf 15235113123) (lf 1026943874704900192) (lf 15235113123) (lf 15235113123)) (lf 1613961) (lf 135256306630866) (lf 819740901202378780))) (node (node (node (lf 221195) (lf 7822230229749414133804) (lf 221195) (lf 221195)) (node (lf 102816082665643) (lf 1103473179177041956) (lf 102816082665643) (lf 102816082665643)) (lf 9076798002144061571270) (lf 3260743)) (node (node (lf 117110136283283) (lf 8412670159695316156468) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187621) (lf 7969687071156861091852) (lf 3557187621) (lf 3557187621)) (lf 15101321377) (lf 1117019159478976523)) (node (node (lf 88521223348365) (lf 9150666024534118629430) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033746499) (lf 7453376422963449479230) (lf 5033746499) (lf 5033746499)) (lf 58830449360938) (lf 1035945572240769048)) (node (node (lf 99517413531813) (lf 8855464099248444571744) (lf 99517413531813) (lf 99517413531813)) (lf 42336164282380) (lf 16577650871) (lf 1035945572509204508)))) (node (node (node (node (lf 1597573) (lf 7822230227550390878248) (lf 1597573) (lf 1597573)) (node (lf 127004935774371) (lf 1103489669972656136) (lf 127004935774371) (lf 127004935774371)) (lf 14966972619) (lf 7919747134)) (node (node (lf 1302673) (lf 963886880033243180) (lf 1302673) (lf 1302673)) (node (lf 97318390243469) (lf 1103500667773452336) (lf 97318390243469) (lf 97318390243469)) (lf 136903762043033) (lf 1035911484024225803)) (node (node (lf 1253401) (lf 1035926877456089140) (lf 1253401) (lf 1253401)) (node (lf 450601) (lf 1071944679626637334) (lf 450601) (lf 450601)) (lf 57181383442468) (lf 756688307395821592)) (node (node (lf 14966579355) (lf 1008918473831350348) (lf 14966579355) (lf 14966579355)) (lf 14295867589) (lf 131957436039342) (lf 8264898035527627112476))) (node (node (node (lf 10000375941) (lf 8855256902879259574312) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663433) (lf 1103512759985618956) (lf 26940786663433) (lf 26940786663433)) (lf 16175079569) (lf 3260681)) (node (node (lf 9731940489) (lf 9150620983040286703660) (lf 9731940489) (lf 9731940489)) (node (lf 11745452199) (lf 7969624018563054534664) (lf 11745452199) (lf 11745452199)) (lf 122060556288154) (lf 1026919677798285323)) (node (node (lf 972865490711117960) (lf 9150503894947532996662) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 34088820228122) (lf 7010528447911373914144) (lf 34088820228122) (lf 34088820228122)) (lf 4353927054535982596134) (lf 8486313005409049673752)) (node (node (lf 1008894837821505688) (lf 1117010369560117332) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 14430101703) (lf 974931) (lf 8412526031313100505116))) (node (node (node (lf 9739988966106397196292) (lf 8412724196293774934056) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318121824393) (lf 1103475377529241626) (lf 97318121824393) (lf 97318121824393)) (lf 48933972254741) (lf 3227941)) (node (node (lf 115459056894099) (lf 8855274923874838855732) (lf 115459056894099) (lf 115459056894099)) (node (lf 132503030833321) (lf 7305703361494888349704) (lf 132503030833321) (lf 132503030833321)) (lf 123710025162959) (lf 125358687969380)) (node (node (lf 1286173) (lf 1008906379203444790) (lf 1286173) (lf 1286173)) (node (lf 105015844192414) (lf 855775195645329446) (lf 105015844192414) (lf 105015844192414)) (lf 62129454243881) (lf 9150422813661565763608)) (node (node (lf 29140078370853) (lf 1117015867252473952) (lf 29140078370853) (lf 29140078370853)) (lf 1663051) (lf 2007221) (lf 8412634117704157593628))) (node (node (node (lf 42333143932933) (lf 810742498040643628) (lf 42333143932933) (lf 42333143932933)) (node (lf 95669055742114) (lf 1103490771363348516) (lf 95669055742114) (lf 95669055742114)) (lf 1108007568621101254) (lf 3195211)) (node (node (lf 99516071190661) (lf 9150539922645040398388) (lf 99516071190661) (lf 99516071190661)) (node (lf 16376045732) (lf 8781442889593360089100) (lf 16376045732) (lf 16376045732)) (lf 141302345441441) (lf 6641530511643681980440)) (node (node (lf 990879889489084556) (lf 1080981570796257338) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15235326147) (lf 7969903271426765963326) (lf 15235326147) (lf 15235326147)) (lf 15906676941) (lf 8412724187497681911832)) (node (node (lf 125906229469349) (lf 1117015860944126048) (lf 125906229469349) (lf 125906229469349)) (lf 15906480331) (lf 8121147481) (lf 1008892085552283676)))) (node (node (node (node (lf 1335443) (lf 8486313014205142695976) (lf 1335443) (lf 1335443)) (node (lf 100617059360931) (lf 1103463281961631756) (lf 100617059360931) (lf 100617059360931)) (lf 16040845519) (lf 17249018081)) (node (node (lf 1433735) (lf 9150539918246993887276) (lf 1433735) (lf 1433735)) (node (lf 1062944631225090188) (lf 1103500669115629636) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 14564368537) (lf 810740300963545128)) (node (node (lf 48929945346057) (lf 1116991671688314932) (lf 48929945346057) (lf 48929945346057)) (node (lf 434217) (lf 891809487940616214) (lf 434217) (lf 434217)) (lf 130307497435301) (lf 6715389545532692463640)) (node (node (lf 2214830105) (lf 8855464088253328293964) (lf 2214830105) (lf 2214830105)) (lf 15369543813) (lf 62129856913457) (lf 6715389547731715719196))) (node (node (node (lf 13221666949) (lf 9150503887250951602216) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241161) (lf 1103486372243030036) (lf 57727112241161) (lf 57727112241161)) (lf 5704933395) (lf 3162383)) (node (node (lf 10805715081) (lf 6863008549512073887796) (lf 10805715081) (lf 10805715081)) (node (lf 16040452263) (lf 792708304429301768) (lf 16040452263) (lf 16040452263)) (lf 1810645) (lf 1116991672695062580)) (node (node (lf 972865490711117960) (lf 8486457137089800208438) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12752216234) (lf 7305766425083811184672) (lf 12752216234) (lf 12752216234)) (lf 131407143297191) (lf 6863008534118911098904)) (node (node (lf 1335331) (lf 9150593983432754987092) (lf 1335331) (lf 1335331)) (lf 8486466157489704943750) (lf 679987) (lf 9150395794262824747036))) (node (node (node (lf 10268778629) (lf 9150611973642008690728) (lf 10268778629) (lf 10268778629)) (node (lf 792726454291169416) (lf 1103473178908606496) (lf 792726454291169416) (lf 792726454291169416)) (lf 48384216432660) (lf 3195179)) (node (node (lf 46732801155093) (lf 8265060178308352278580) (lf 46732801155093) (lf 46732801155093)) (node (lf 1080961229026328744) (lf 7969849198544423469064) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 1008928926440472734) (lf 1035951066443415563)) (node (node (lf 18143888187405) (lf 1026920777712959542) (lf 18143888187405) (lf 18143888187405)) (node (lf 516145) (lf 8781505956480817807402) (lf 516145) (lf 516145)) (lf 66527500738601) (lf 963886878691065880)) (node (node (lf 88253503491431971867082756) (lf 1117018066275729508) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 13893214411) (lf 8121147447) (lf 963886878959501340))) (node (node (node (lf 112710479126669) (lf 7822239236948668891180) (lf 112710479126669) (lf 112710479126669)) (node (lf 1417261) (lf 134701181108260) (lf 1417261) (lf 1417261)) (lf 53332287332377) (lf 3285391)) (node (node (lf 117108525670533) (lf 117659824635956) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228309031) (lf 7969714097152671875092) (lf 4228309031) (lf 4228309031)) (lf 6913040483) (lf 8486204919017992585240)) (node (node (lf 2214846491) (lf 9150611983537613340730) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 1071961172301643838) (lf 14161633475) (lf 14161633475)) (lf 1957999) (lf 8486529178191163850776)) (node (node (lf 125905692565637) (lf 1080989262411546724) (lf 125905692565637) (lf 125905692565637)) (lf 13758931085) (lf 140754200477940) (lf 8855464061865049227292))))) (node (node (node (node (node (lf 548869) (lf 1116978477548781596) (lf 548869) (lf 548869)) (node (lf 8412526037914533249156) (lf 1117024657037197418) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 7449731143) (lf 2105565)) (node (node (lf 918820095555379332) (lf 9150404810258172526636) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 26391299309580) (lf 1103492970520854566) (lf 26391299309580) (lf 26391299309580)) (lf 136903762043093) (lf 126452897726475)) (node (node (lf 7822230220957885309074) (lf 1008905279691817012) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12752183462) (lf 765699900402040854) (lf 12752183462) (lf 12752183462)) (lf 15369789603) (lf 6715371531134182948888)) (node (node (lf 6375596059) (lf 954875278302806092) (lf 6375596059) (lf 6375596059)) (lf 11953940561512599404548) (lf 7449960495) (lf 8855473066865280729112))) (node (node (node (lf 2483101701) (lf 7527091329569755938856) (lf 2483101701) (lf 2483101701)) (node (lf 8486322021408760414342) (lf 1103486371706159116) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1843405) (lf 3260675)) (node (node (lf 927837191354318982) (lf 9150593961442522431532) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228243495) (lf 1103512763877933126) (lf 4228243495) (lf 4228243495)) (lf 16711884953) (lf 918828887084204043)) (node (node (lf 5972959257) (lf 8486340043499488362550) (lf 5972959257) (lf 5972959257)) (node (lf 335897) (lf 972881979022753814) (lf 335897) (lf 335897)) (lf 1099008066820014244) (lf 6715425574329711493144)) (node (node (lf 123705863954589) (lf 1117004865827848268) (lf 123705863954589) (lf 123705863954589)) (lf 8412670172895966150788) (lf 16175194349) (lf 774704904928591900))) (node (node (node (lf 319495) (lf 9150539916047970631720) (lf 319495) (lf 319495)) (node (lf 57727112224777) (lf 134700912082966) (lf 57727112224777) (lf 57727112224777)) (lf 1761491) (lf 3162391)) (node (node (lf 1450129) (lf 8412535051706494795828) (lf 1450129) (lf 1450129)) (node (lf 62125695672361) (lf 7969687068957837836296) (lf 62125695672361) (lf 62125695672361)) (lf 15101304989) (lf 1026932871938015243)) (node (node (lf 10537361555) (lf 1026938374999277622) (lf 10537361555) (lf 10537361555)) (node (lf 4228341815) (lf 8781623044573571514400) (lf 4228341815) (lf 4228341815)) (lf 1108012517094375590) (lf 8412535036313332006936)) (node (node (lf 15235063971) (lf 9150621005030519259220) (lf 15235063971) (lf 15235063971)) (lf 1630345) (lf 2023651) (lf 8264961085922410414108))) (node (node (node (lf 11342651529) (lf 9150666016837537234984) (lf 11342651529) (lf 11342651529)) (node (lf 58827831877675) (lf 1103500666699710496) (lf 58827831877675) (lf 58827831877675)) (lf 9003002017000365523092) (lf 3162439)) (node (node (lf 117108257235091) (lf 9150503893848021368884) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959857203) (lf 1071933684510277644) (lf 3959857203) (lf 3959857203)) (lf 6510329888) (lf 126450951569419)) (node (node (lf 88521223397525) (lf 9150620988537844842550) (lf 88521223397525) (lf 88521223397525)) (node (lf 1597507) (lf 1071953475720249392) (lf 1597507) (lf 1597507)) (lf 60480320979018) (lf 9150539907251877609496)) (node (node (lf 99517413499043) (lf 1117024663345496176) (lf 99517413499043) (lf 99517413499043)) (lf 42336231399437) (lf 16712130743) (lf 9150539909450900865052)))) (node (node (node (node (lf 1106053) (lf 9150359772062875484200) (lf 1106053) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 1103473177297993736) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1827023) (lf 140753864851676)) (node (node (lf 647185) (lf 8486421102795223040044) (lf 647185) (lf 647185)) (node (lf 97318390292621) (lf 1103489672254357546) (lf 97318390292621) (lf 97318390292621)) (lf 123709622509721) (lf 117657945825304)) (node (node (lf 84022336846697872777953286) (lf 1026919678201331764) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135252682399910) (lf 891800691847462934) (lf 135252682399910) (lf 135252682399910)) (lf 1876069) (lf 8264898033328603856920)) (node (node (lf 12819112095) (lf 1035945575730430028) (lf 12819112095) (lf 12819112095)) (lf 117111747289283) (lf 131957436235982) (lf 9150666008041444212760))) (node (node (node (lf 9463472261) (lf 8412535045109425029160) (lf 9463472261) (lf 9463472261)) (node (lf 2751782949) (lf 1103500665357533196) (lf 2751782949) (lf 2751782949)) (lf 1974497) (lf 3178761)) (node (node (lf 2214731785) (lf 9150611975841031946284) (lf 2214731785) (lf 2214731785)) (node (lf 11879702695) (lf 134704670769240) (lf 11879702695) (lf 11879702695)) (lf 14966939803) (lf 819754097288069172)) (node (node (lf 119307280490633) (lf 8412634131997808754742) (lf 119307280490633) (lf 119307280490633)) (node (lf 1531963) (lf 7010483408616565243930) (lf 1531963) (lf 1531963)) (lf 65427989127239) (lf 963869286504759320)) (node (node (lf 123705863938193) (lf 1035945576267300948) (lf 123705863938193) (lf 123705863938193)) (lf 13893165251) (lf 17248952497) (lf 7822230220953321111580))) (node (node (node (lf 1630343) (lf 117659019329576) (lf 1630343) (lf 1630343)) (node (lf 7046766601) (lf 134704670638102) (lf 7046766601) (lf 7046766601)) (lf 1728659) (lf 3293463)) (node (node (lf 10403094675) (lf 9150404814656219037748) (lf 10403094675) (lf 10403094675)) (node (lf 132503030849709) (lf 720650714149552136) (lf 132503030849709) (lf 132503030849709)) (lf 1826911) (lf 117661972357204)) (node (node (lf 12550660251) (lf 1117010367546851382) (lf 12550660251) (lf 12550660251)) (node (lf 105015911309487) (lf 8781442903887011250214) (lf 105015911309487) (lf 105015911309487)) (lf 66527500755045) (lf 9150404799263056248856)) (node (node (lf 1017906985415508131) (lf 1035951073959657568) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 14564237449) (lf 2040053) (lf 8855256896282189807644))) (node (node (node (lf 352267) (lf 8264952087519248678956) (lf 352267) (lf 352267)) (node (lf 102815948431523) (lf 1103475378200330276) (lf 102815948431523) (lf 102815948431523)) (lf 999917878962176198) (lf 3293511)) (node (node (lf 86321931657349) (lf 8486457135990288580660) (lf 86321931657349) (lf 86321931657349)) (node (lf 3557187605) (lf 6051252709085342334988) (lf 3557187605) (lf 3557187605)) (lf 141302345490593) (lf 136348502524010)) (node (node (lf 121506840682645) (lf 8486421110491804434490) (lf 121506840682645) (lf 121506840682645)) (node (lf 13356277955) (lf 7969885257028256448574) (lf 13356277955) (lf 13356277955)) (lf 16175177957) (lf 117657945587736)) (node (node (lf 95119098552453) (lf 9150612004428334268512) (lf 95119098552453) (lf 95119098552453)) (lf 5167939596) (lf 1117028512710705334) (lf 117658214023196)))) (node (node (node (node (lf 1204359) (lf 963869287578501160) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 1103500665089097736) (lf 100617059377319) (lf 100617059377319)) (lf 16040714443) (lf 7919616062)) (node (node (lf 1433745) (lf 8412670155297269645356) (lf 1433745) (lf 1433745)) (node (lf 792728653582860428) (lf 1103489673596534846) (lf 792728653582860428) (lf 792728653582860428)) (lf 15101272277) (lf 1116976279532273688)) (node (node (lf 1677910037) (lf 8855473082258443518004) (lf 1677910037) (lf 1677910037)) (node (lf 450585) (lf 972868784883023894) (lf 450585) (lf 450585)) (lf 55531914428452) (lf 8855193843688383250456)) (node (node (lf 14966841503) (lf 9150593979034708475980) (lf 14966841503) (lf 14966841503)) (lf 15369609413) (lf 1080995317645164718) (lf 8412471988117571960860))) (node (node (node (lf 11074117765) (lf 9150404808059149271080) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128487) (lf 1103466581033435156) (lf 57727649128487) (lf 57727649128487)) (lf 1080987069697327248) (lf 3293449)) (node (node (lf 10805715085) (lf 1080958476085968940) (lf 10805715085) (lf 10805715085)) (node (lf 12819226795) (lf 7969660047360073564168) (lf 12819226795) (lf 12819226795)) (lf 120960373571738) (lf 1035926877187244043)) (node (node (lf 118757994471572) (lf 963886880704331830) (lf 118757994471572) (lf 118757994471572)) (node (lf 32438948806682) (lf 7969786161343779700768) (lf 32438948806682) (lf 32438948806682)) (lf 131407143526567) (lf 810731502924365848)) (node (node (lf 1008894837821505680) (lf 8412724220483030745172) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 15503843527) (lf 974899) (lf 8486313007608072929308))) (node (node (node (lf 9740061023700435124228) (lf 9150593959243499175976) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318121808009) (lf 1103489671180615706) (lf 97318121808009) (lf 97318121808009)) (lf 48384216547396) (lf 3162407)) (node (node (lf 1220629) (lf 9150422829054728552500) (lf 1220629) (lf 1220629)) (node (lf 132503030833297) (lf 7969786148149640167432) (lf 132503030833297) (lf 132503030833297)) (lf 123710025162911) (lf 126458199597158)) (node (node (lf 18143888236565) (lf 8855446061760190873654) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015844126878) (lf 8781505954281794551846) (lf 105015844126878) (lf 105015844126878)) (lf 66527500754985) (lf 8412634115505134338072)) (node (node (lf 55528357437477) (lf 1035953272982913124) (lf 55528357437477) (lf 55528357437477)) (lf 12175202411205714526218) (lf 2023543) (lf 8486421093999130017820))) (node (node (node (lf 42334217805837) (lf 8855247897879028072492) (lf 42334217805837) (lf 42334217805837)) (node (lf 102266259734699) (lf 1103492970386636836) (lf 102266259734699) (lf 102266259734699)) (lf 1108007568553951430) (lf 3293515)) (node (node (lf 117108257235077) (lf 1008923976355545140) (lf 117108257235077) (lf 117108257235077)) (node (lf 16376045716) (lf 7305766414088694906892) (lf 16376045716) (lf 16376045716)) (lf 17248821409) (lf 6715317487938654404632)) (node (node (lf 990878240020267148) (lf 1117010367815286842) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13624729795) (lf 8781560010671462629438) (lf 13624729795) (lf 13624729795)) (lf 15906676909) (lf 8486511163792654336024)) (node (node (lf 125905424130181) (lf 9150666047623862812768) (lf 125905424130181) (lf 125905424130181)) (lf 13758980237) (lf 8121032793) (lf 9150593952646429409308)))) (node (node (node (node (lf 1597587) (lf 810740299017388072) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 1103469879031496716) (lf 127005875298467) (lf 127005875298467)) (lf 1695949) (lf 17248952545)) (node (node (lf 1695879) (lf 1008923975818674220) (lf 1695879) (lf 1695879)) (node (lf 1062946280693858444) (lf 1103503967650562116) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 136903762026649) (lf 819747500218302504)) (node (node (lf 5972893719) (lf 9150666023434607001652) (lf 5972893719) (lf 5972893719)) (node (lf 434201) (lf 96764002959382) (lf 434201) (lf 434201)) (lf 1099008066820260036) (lf 7527046284777389129752)) (node (node (lf 53328528777241) (lf 9150611993433217990732) (lf 53328528777241) (lf 53328528777241)) (lf 125908377247941) (lf 7584202856) (lf 7527046286976412385308))) (node (node (node (lf 13221798021) (lf 963886879764807720) (lf 13221798021) (lf 13221798021)) (node (lf 3288670245) (lf 1103489670777962516) (lf 3288670245) (lf 3288670245)) (lf 14430150867) (lf 3211535)) (node (node (lf 11879456905) (lf 7527091336166825705524) (lf 11879456905) (lf 11879456905)) (node (lf 16040583343) (lf 855758700152012808) (lf 16040583343) (lf 16040583343)) (lf 1810637) (lf 117659959091254)) (node (node (lf 1269787) (lf 954863183674900534) (lf 1269787) (lf 1269787)) (node (lf 12752216218) (lf 7969849211738563002400) (lf 12752216218) (lf 12752216218)) (lf 135805189808295) (lf 7527091320773662916632)) (node (node (lf 2617548835) (lf 8486529211176512684116) (lf 2617548835) (lf 2617548835)) (lf 1630405) (lf 64877763379250) (lf 6863008536317934354460))) (node (node (node (lf 11342520453) (lf 8855473075661373751336) (lf 11342520453) (lf 11342520453)) (node (lf 92919873962120) (lf 1103475377931894816) (lf 92919873962120) (lf 92919873962120)) (lf 121510599237781) (lf 3244331)) (node (node (lf 46732801187861) (lf 8412634130898297126964) (lf 46732801187861) (lf 46732801187861)) (node (lf 1080961229026328720) (lf 5903624713299868942348) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1843297) (lf 1035953265466703883)) (node (node (lf 17594132414484) (lf 8855464076158700388406) (lf 17594132414484) (lf 17594132414484)) (node (lf 516129) (lf 7969849220534656024624) (lf 516129) (lf 516129)) (lf 66528037642281) (lf 8265096191712208519192)) (node (node (lf 88255274378863047984037892) (lf 126458199359590) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13758980291) (lf 974951) (lf 8412670146501176623132))) (node (node (node (lf 95118293049477) (lf 8264961094718503436332) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055131685) (lf 1103512761596231716) (lf 26941055131685) (lf 26941055131685)) (lf 66526426865689) (lf 3309935)) (node (node (lf 117110136348821) (lf 1080981570393604148) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228309015) (lf 1071938082557460500) (lf 4228309015) (lf 4228309015)) (lf 7181475939) (lf 8855139800492854706200)) (node (node (lf 2214846487) (lf 9150620990736868098106) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 1071964470836527172) (lf 15235375299) (lf 15235375299)) (lf 62129856929895) (lf 1026904285038542872)) (node (node (lf 125906229436549) (lf 1117018059967381604) (lf 125906229436549) (lf 125906229436549)) (lf 14832738445) (lf 136905708437720) (lf 9150611967044938924060))))) (node (node (node (node (node (lf 286739) (lf 9150666010240467468316) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 134699301388296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 7449862223) (lf 2007277)) (node (node (lf 918828891648401540) (lf 8412553061706957799468) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 24741830492172) (lf 1103500667102363686) (lf 24741830492172) (lf 24741830492172)) (lf 119311441764505) (lf 756688309341978648)) (node (node (lf 7822230218758660702340) (lf 8855446060660679245876) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135252682399910) (lf 792721498568917014) (lf 135252682399910) (lf 135252682399910)) (lf 15504007363) (lf 7527028270378879615000)) (node (node (lf 4228112407) (lf 9150539935839179931724) (lf 4228112407) (lf 4228112407)) (lf 13758931139) (lf 110620845065368920025317422) (lf 9150620972045170425880))) (node (node (node (lf 4630585349) (lf 7822239234749645635624) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707362447494) (lf 1103489670241091596) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1974477) (lf 3293443)) (node (node (lf 1140957193) (lf 8486529189186280128556) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 1103503968053215306) (lf 7449468967) (lf 7449468967)) (lf 9150593986187843240088) (lf 1026915279751708683)) (node (node (lf 5972893705) (lf 9150422830154240180278) (lf 5972893705) (lf 5972893705)) (node (lf 991273) (lf 104460584468502) (lf 991273) (lf 991273)) (lf 1892455) (lf 6862999526919656341528)) (node (node (lf 123705863954585) (lf 9150666036628746534988) (lf 123705863954585) (lf 123705863954585)) (lf 1468216364241534982) (lf 17248952559) (lf 9150359765465805717532))) (node (node (node (lf 581639) (lf 1008923975550238760) (lf 581639) (lf 581639)) (node (lf 3288670217) (lf 134701180551190) (lf 3288670217) (lf 3288670217)) (lf 14430134467) (lf 3211543)) (node (node (lf 1204243) (lf 8486322028001467220020) (lf 1204243) (lf 1204243)) (node (lf 7583703085) (lf 6493974564656153624584) (lf 7583703085) (lf 7583703085)) (lf 14832804045) (lf 1035940071326973963)) (node (node (lf 12550643867) (lf 1035945574254034998) (lf 12550643867) (lf 12550643867)) (node (lf 516155) (lf 1071944679627227168) (lf 516155) (lf 516155)) (lf 1108016365720617126) (lf 8486322012608304431128)) (node (node (lf 11476983971) (lf 1117009263874359380) (lf 11476983971) (lf 11476983971)) (lf 14564253833) (lf 2023635) (lf 8412535038512355262492))) (node (node (node (lf 6198790635083801870468) (lf 6715425585324827770924) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 90067113590792198824411146) (lf 134700912672800) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 9003002018649834291348) (lf 3211591)) (node (node (lf 99516339626131) (lf 963886880570114100) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959873587) (lf 6272586616372495335436) (lf 3959873587) (lf 3959873587)) (lf 6510280736) (lf 1080990361923141643)) (node (node (lf 88521223397517) (lf 1080963973644107830) (lf 88521223397517) (lf 88521223397517)) (node (lf 4765294659) (lf 7969876249829001691198) (lf 4765294659) (lf 4765294659)) (lf 60480320978986) (lf 1008923974476496920)) (node (node (lf 125905692565667) (lf 8486529217773582450784) (lf 125905692565667) (lf 125905692565667)) (lf 5167988804) (lf 16577781975) (lf 1008923974744932380)))) (node (node (node (node (lf 1204357) (lf 6715425583125804515368) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 1103478674856214536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1958095) (lf 7449862207)) (node (node (lf 81605370723245044590002182) (lf 918828889097732140) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 95119232770189) (lf 1103492970789290026) (lf 95119232770189) (lf 95119232770189)) (lf 16711885015) (lf 1026904286984699928)) (node (node (lf 10256524826167014998022) (lf 8855464075059188760628) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 450613) (lf 972865486348091414) (lf 450613) (lf 450613)) (lf 57731139018789) (lf 8412471985918548705304)) (node (node (lf 14966595743) (lf 117661435248716) (lf 14966595743) (lf 14966595743)) (lf 125907840311491) (lf 131957436235950) (lf 6641584557038233780252))) (node (node (node (lf 10000343173) (lf 8486322021404397453352) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241189) (lf 1103503963892465676) (lf 57727112241189) (lf 57727112241189)) (lf 1843345) (lf 3211529)) (node (node (lf 3288473609) (lf 1035922479409578028) (lf 3288473609) (lf 3288473609)) (node (lf 12819243183) (lf 134705073422430) (lf 12819243183) (lf 12819243183)) (lf 122060556353738) (lf 117659824873524)) (node (node (lf 119307817394313) (lf 8486421108292781178934) (lf 119307817394313) (lf 119307817394313)) (node (lf 34088820293674) (lf 7969714100451206758426) (lf 34088820293674) (lf 34088820293674)) (lf 57731273252903) (lf 8264952076524132401176)) (node (node (lf 123705863905425) (lf 117661972119636) (lf 123705863905425) (lf 123705863905425)) (lf 14430036163) (lf 1153054011731837104) (lf 963869286773194780))) (node (node (node (lf 1122313) (lf 1080981569588297768) (lf 1122313) (lf 1122313)) (node (lf 97318121824421) (lf 16442523670) (lf 97318121824421) (lf 97318121824421)) (lf 48933972369429) (lf 3326231)) (node (node (lf 14161191059) (lf 7822257255745224917044) (lf 14161191059) (lf 14161191059)) (node (lf 132503030849705) (lf 6494001586253917896712) (lf 132503030849705) (lf 132503030849705)) (lf 15101321431) (lf 1035944469373550603)) (node (node (lf 12550627475) (lf 8412724203990356328502) (lf 12550627475) (lf 12550627475)) (node (lf 105015911309471) (lf 7305766428382346068006) (lf 105015911309471) (lf 105015911309471)) (lf 57731273498665) (lf 963872585039691800)) (node (node (lf 1351717) (lf 123159664476256) (lf 1351717) (lf 1351717)) (lf 1777801) (lf 2007269) (lf 9150404801462079504412))) (node (node (node (lf 614411) (lf 8412526040109193527340) (lf 614411) (lf 614411)) (node (lf 102816082649251) (lf 1103486373316771876) (lf 102816082649251) (lf 102816082649251)) (lf 1108007568621101266) (lf 3342663)) (node (node (lf 99516339658901) (lf 954862084163272756) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557072917) (lf 7969714092754625363980) (lf 3557072917) (lf 3557072917)) (lf 15101304993) (lf 1117024658043895920)) (node (node (lf 121506572181645) (lf 963886880972767290) (lf 121506572181645) (lf 121506572181645)) (node (lf 13624713411) (lf 891817186803892286) (lf 13624713411) (lf 13624713411)) (lf 16175177933) (lf 1080981568514555928)) (node (node (lf 125905692598437) (lf 1035951066711900256) (lf 125905692598437) (lf 125905692598437)) (lf 13758980293) (lf 2039929) (lf 1117010365802020892)))) (node (node (node (node (lf 1335431) (lf 8264952085320225423400) (lf 1335431) (lf 1335431)) (node (lf 127005338443943) (lf 134699302060040) (lf 127005338443943) (lf 127005338443943)) (lf 14966972615) (lf 7382745150)) (node (node (lf 1695889) (lf 8486457131592242069548) (lf 1695889) (lf 1695889)) (node (lf 1062946280693907620) (lf 1103500668712976446) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 123709622493337) (lf 819740903148535836)) (node (node (lf 2214797335) (lf 9150620987438333214772) (lf 2214797335) (lf 2214797335)) (node (lf 991287) (lf 91266444738582) (lf 991287) (lf 991287)) (lf 57181383196708) (lf 9150341748868272947224)) (node (node (lf 999903581619609754) (lf 8486529206778466173004) (lf 999903581619609754) (lf 999903581619609754)) (lf 15369674949) (lf 131407076245678) (lf 9150341751067296202780))) (node (node (node (lf 13221601413) (lf 9150422822457658785832) (lf 13221601413) (lf 13221601413)) (node (lf 2751782921) (lf 1103469879568367636) (lf 2751782921) (lf 2751782921)) (lf 1728595) (lf 3178765)) (node (node (lf 11879456909) (lf 1116987273641803820) (lf 11879456909) (lf 11879456909)) (node (lf 16040452267) (lf 693629111150755848) (lf 16040452267) (lf 16040452267)) (lf 122059885199514) (lf 98963160465419)) (node (node (lf 118757524668552) (lf 8265096208204882935862) (lf 118757524668552) (lf 118757524668552)) (node (lf 279255615845777434) (lf 792721502327144480) (lf 279255615845777434) (lf 279255615845777434)) (lf 127008828350631) (lf 8855247886883911794712)) (node (node (lf 1008894837821472912) (lf 8486511196778003169364) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 15503909063) (lf 811091) (lf 810733701947621404))) (node (node (node (lf 9740061028098481635332) (lf 8486529186987256873000) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 792726454291169416) (lf 134700510019610) (lf 792726454291169416) (lf 792726454291169416)) (lf 48384216547348) (lf 3309863)) (node (node (lf 29139004497941) (lf 7822338320538517733428) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030800529) (lf 792708308187611144) (lf 132503030800529) (lf 132503030800529)) (lf 14967038159) (lf 126458199326731)) (node (node (lf 18143888236557) (lf 9150593966940080570422) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015575691422) (lf 7305766430581369323562) (lf 105015575691422) (lf 105015575691422)) (lf 66528037642341) (lf 8486421091800106762264)) (node (node (lf 55528894308389) (lf 125358687731812) (lf 55528894308389) (lf 55528894308389)) (lf 99740291179273090748661770) (lf 991351) (lf 918820093004709916))) (node (node (node (lf 80999653353768227677749252) (lf 9150395803058917769260) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102266125508770) (lf 1103500666968145956) (lf 102266125508770) (lf 102266125508770)) (lf 1777753) (lf 3318163)) (node (node (lf 117110136316053) (lf 1026938374865059892) (lf 117110136316053) (lf 117110136316053)) (node (lf 134152566636692) (lf 720657306387398676) (lf 134152566636692) (lf 134152566636692)) (lf 9445746397716005191840) (lf 963856092365029400)) (node (node (lf 990879889489035404) (lf 9150593969139103825978) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14161600707) (lf 972881980096708670) (lf 14161600707) (lf 14161600707)) (lf 15906480301) (lf 8855446045267516456984)) (node (node (lf 99517413499013) (lf 8855473108646722584676) (lf 99517413499013) (lf 99517413499013)) (lf 112713566560397) (lf 66528373178456) (lf 8486529180390187106332)))) (node (node (node (node (lf 1597603) (lf 8855247895680004816936) (lf 1597603) (lf 1597603)) (node (lf 127005875364007) (lf 1103472078054785036) (lf 127005875364007) (lf 127005875364007)) (lf 1843407) (lf 141303889133792)) (node (node (lf 1433759) (lf 117659287765036) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 134703328591940) (lf 1433647) (lf 1433647)) (lf 16711950553) (lf 117659019567144)) (node (node (lf 1677893641) (lf 963872587052957750) (lf 1677893641) (lf 1677893641)) (node (lf 991285) (lf 1071953475719790614) (lf 991285) (lf 991285)) (lf 1099008066820260004) (lf 963864888458182680)) (node (node (lf 6509830173) (lf 1035940071595622476) (lf 6509830173) (lf 6509830173)) (lf 117111747289221) (lf 62129789796400) (lf 7822194192156302082076))) (node (node (node (lf 7231862348606289805445) (lf 8265096200508301541416) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26940786647049) (lf 1103492969312894996) (lf 26940786647049) (lf 26940786647049)) (lf 1745107) (lf 3244303)) (node (node (lf 1187977) (lf 7822239241346715402292) (lf 1187977) (lf 1187977)) (node (lf 8781505959783715651750) (lf 972852292208476168) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1810589) (lf 1035927976698888203)) (node (node (lf 102815008792731) (lf 8855392018564662329398) (lf 102815008792731) (lf 102815008792731)) (node (lf 104466155389082) (lf 855771897110446112) (lf 104466155389082) (lf 104466155389082)) (lf 1108016365720846534) (lf 7822239225953552613400)) (node (node (lf 2885984291) (lf 1026937270387376212) (lf 2885984291) (lf 2885984291)) (lf 14564253893) (lf 2023669) (lf 7527091322972686172188))) (node (node (node (lf 92919001391241) (lf 9150620980841263448104) (lf 92919001391241) (lf 92919001391241)) (node (lf 96768366002312) (lf 1103489671583268896) (lf 96768366002312) (lf 96768366002312)) (lf 9003002018649834406084) (lf 3309867)) (node (node (lf 83418980840614172431630340) (lf 8486421107193269551156) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1080961229026295952) (lf 7969660049559096819724) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 53332690018337) (lf 1080989262411497483)) (node (node (lf 17594132414476) (lf 9150611981338590085174) (lf 17594132414476) (lf 17594132414476)) (node (lf 4228259873) (lf 855780693203468336) (lf 4228259873) (lf 4228259873)) (lf 13282196226605860044900) (lf 8412670144302153367576)) (node (node (lf 95119098552483) (lf 1080990368768327782) (lf 95119098552483) (lf 95119098552483)) (lf 13893198019) (lf 974903) (lf 8486457122796149047324))) (node (node (node (lf 112710479093893) (lf 8412535047308448284716) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055131661) (lf 1103475378334548006) (lf 26941055131661) (lf 26941055131661)) (lf 66526963769369) (lf 3252619)) (node (node (lf 117110136283269) (lf 1117010367412633652) (lf 117110136283269) (lf 117110136283269)) (node (lf 3691307031) (lf 720660604922314774) (lf 3691307031) (lf 3691307031)) (lf 7181492323) (lf 9150287705672744402968)) (node (node (lf 4228128799) (lf 1116994970223198266) (lf 4228128799) (lf 4228128799)) (node (lf 8338874188302428700867) (lf 1071975465952804952) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7584211051) (lf 8855464059666025971736)) (node (node (lf 6641602578041397330052) (lf 9150666049822886068324) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8707854107422429315212) (lf 140754200461528) (lf 1035913683316555804))))))
set_option maxRecDepth 524288 in
private def p24790 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ad425f85eb0ba603e417984af0b960df460a4c7b86221afc63cc5eb18ef12442374c75886e115a636c0d500d601a463681610d3131ce2f5848708dd31c60a384b098df0e5c5da4c6d81fa31a2635c5050a060082634c31f0d69319e21f84ae981b0b346064c0583323012632c2c70509318e0f982f298c30ef422f4c5798ae1a6262fc1c304e5317662c86dc98b701bc03483e898b301bc0368c5098af01ac0348c55833e057a219c4330149314e037806d0ada1b743728c5189fa15aa19bc5c7097e12c40a386c30bd61afc1a582e700d601b419b4bfb856a0ce45fd4c4f80de100c0474c4d816a0292625c00f03fd312625e84b489d7030c2754c118752304402a4637831e030c31b4c478ba6173c1024c45898a05da016c02d0109164620785909887135c22284ae988315dc1ff4c3f85fa043261ec5ff036930ee22284b9099e12ba61cc2af05b930de1bc83770b9516b62e285fa8b5716b42d5860c986b13ec28a4c338046014a275c4eb036930c61a0835498270abc0ca8c12975706545d54c2f85e6042a616c483087a2f5a5d5c2bd17550ff6172832e82df02e40b783fd010930ae0e28202982b039c0f0802097e307141034bed88160eea5d2c3950a392e861b983710b951a0e0288bed0195197630c8ba28ca7076c329865c8d0302ec094802f17b919fe27581b680f301a403c4005808e0012239c0f308e50f6603783d880ef01a403b467d81822e8233cc04d182918ee034863a87af17345d2405580820152028c04100a1015e020805684d301b413443a9808e0ea21d5c06f07ad0e9e02383a6841f011c1d54045808a083a086c04302190f5603783d48bf317342fc46538cfe194a047c681011d19c634086708cef19dc33e46638cee19e2328c6830cc5189634186508017189400540cb8196010c5f845ff8b9a17fa5d3c5cd174d147e2e7851e8443012c1104229809608a2112c04b0449088e0258222844f012c11344618ba2118228ec5cf0a3914962e785248a43173c29045238b9e148a233c5d108cd118e2e8846288bf174422f44658ba2119217bc5d305ed17ee2e685fa979717845e542f38ba60bca5c2c04b170930a630f860c8bf3123c2f185f8877701341dd4c2789b6309622284b4984700741d24c218326304a60fc0cd0041307600f83a4983707041014c19876e11c2003c419000d305e15b8596924b0d1c4924c15818a102c0524c13818a18de20680a480f318dc03c4c118c9218b2339c6670d0619ca607c2ab0149303616a80a4981700dc042486190ba160c4304bef80960ab405240078576001a48fc0350111000618080008cdf10a4052463b804601e21ecc56307b1023e31d808e80b3010402c4657868e208a106c349123d014e0208052800f14ec2cb40018082000433b8657041a001c0018bee8003010431a864d00011986330866e8c6f18dc0474c098072301e0e081fe80ef010405380768c73024c16c407780ee014c318c6310c712f860258be08c470644311426780da099a602c47709ed300e05b829305b1197e0e382b304f1189e32f800b0cee189a600c3b708e92f861568be097ff15ec2a04bfd85ca0cc25fdc19106b1196e173834b0661019e02480bf00cd18f6134808f0c7a196a32cc6810cb118c633f86308cdb02841ac465583be0962320c6830cb518de31d86810c6d18ae01b80868c5315fc45846218cde023c3158640800b195432b86210c5218b433680048c7f18fc0474005800a01525fcc08f075218fc334c67f0cd10446021811080030144000810c97ef06341aa4bf588120292002c005075122d62c188708c8b1a04322410f8086043a457c8b50b0222ba5f9c19106a92fc60c0810c97bb0124033466581262f72324c6810cc918f6341863c8c470abc1aa410f8196023c31f86230c92043a5f7c10d00a22fb632286810c59190e341864297d718a432b4be989fa15925f3c2b90615082615a827484030804008820897cb024c04a835897c7012c15c8be1838208825efc04b057207041114bdd812a0d525edc5d70c250d4e009801f03fd0d461a9809f06a12f662f5830897af17441c984c708bd07260e485ca97ab019412f4bd38bae18525e8c0ef05eb174c17a4bcf832a2f0c1aa45fd8b9a123c2fe4bcd8bca2f225e5c5cd0c3217e25e4c5cd0bf92f1e0e28020978b177c30a4bc38146136a5e0c5d1087a121c26480f108c12efe2e880f705e92ef62e685e10bf52eee2e685f89773006c00e850a835b132c03d81ad02e52ede1598272976b173c28e860b08bd2ece0e1834097630cf41a081c3175f0ad4139467b8cf6152c2ab89a28cf7269c2a689a08bff186c2ff464b8cf6192a5d6c09d004107160e285ca9757106c0524ba98b8a17242374ba78bc217f20dcc091013206d20d9c1b9012606ca5d2c49f0bfd2e8e2e685fe97430b7c5cfc09f036913d606082dc88e7038c0f2802088db11cc2e3846c89df13d4277860c973b174c0f985249737111c22485c305e62e660fe81e900412e5e265860c972b0adc13a4271838e09c2261c4c30c192e4e10c830a9723170c07c82f4971f033c0688170971b107c21780a4971717242e385450a7e0aec11049d193a211e44d84b898882110c0104b87858e168a1a2c2e7068a0cba5c2c1c7056608a25c1c317064e20a25c0c317064e20ca141c2c70505) (q (ReplayFast.packedGroup 6 0xc5c46448cb91960c5c48e4d59833e05726abc26b029a02926aac31f0fc9354e4758c5111dd1c9639c83170e49354618f87fc9a9f0c7c4024d4d81ba05826a5c2b70b25352623c88fe9a8f0c5c3564d45831606d260ac32710390eae20183aa81bf07c460a40298052037a022c6070089350e2228c78996b103465a4d038652340a568c2af15a10f6620183d880ef008c03b46c389821b0a62cc4bf18b11a9e25d86a6965f09445974d418a96324a654c2bb195132b625f8cac89d7063c27543d78c360f5a245c61b091505be019816e84e30acc13846c9810a00dc3644d3f8d8a34dc0434d3d87c210fc69dc36f08c934e61f0801f06f631c413b4d378022004c62dc27301460f82001c531000531660a384b28dbf10241f046cb8d921a9c04446c9806631ea362c095012e09cc00f83e08d4b13fc2b5406f80de316c35246ab803e08a2353c1471a551a96034806d0d4e15d42b685730d96319435246a78d5601a403686c50aee15bc3538c650dbd1aae69b86ab0aee31643644d3780d201b435cc1d9050d1aae62c86aa8d6f075c66346b38906117a037c06f0d7215b435b8c590d6501be037806d0d9e1ada229c49108d9037e22980de980f006c0078204844b07041124be18bd20c2a597c031180d00161278be08007000c0024aef8072042255ac329063e1c9a0aac3831955047e0aa8aef165d045608f8abf022a2ad269ac4c108c134ce649851309fa267a698c5e90a0214fa697c34105162ec23d0c9c50706268a016c0b300591e7e3ce87a107061e7a696c1c3040534ae21f84b09a53064c0854d278b962e84692c50900412ede23c85f68da3071c5db4051824202b4028458f838208a22c6c58d0146163a366c6cd08f21b42691c4c708c92bae2e185bf08e905560ad815515d500060c380009a4301340068017188e29ca68fc5eb061934762e484649a370a9c03c4d198b020d2456b4d1789de04e268ac5010a3d34462e485c508e1151e2e98b96854b313c3164001854a00022a1c5470b8a150a608c5d70c210f561b583d4821f060408740038012000c60846518ada14721c2c3850ca218ba04ec09d0132013468884da9a2710f42384d11888a11c257bc11d1571047e090811f02322bda687c04b0bca0c2a686c4bf0c19342e025830a8cef14042a24045988e0a6a002c005008919d60de82a70089161e0098019003e2e2423144e98dfe0c7c37941b1818206d40d884e9026d0eae1d585870cee19d261fc1870192045461f4d09888e341e1be85ca9a0b12f41ed8c429a070c9418e88209a030ca43a54cff882a0df41f04cfd8096029267dc7470a9a1d1267cc07502c533de2ec85f699eb17ac2e54bed97da0f42679c49917ad33c627e851099df06346534ced8bae17da228c5b708a21452675c60b02e605c4019808699d3140428e43ed80ea0fb2673c5eb08d5339627f856499c715dc040829899c30e2c1cd80209847003c6114cdf80ca09821a5c2e7069632ea66ec4fb0b79320624f8bba8917122c6404cdb8b6e0bdc06a845899b315b43064cd780ca04da66ac49b08c1334e2bd861299a3019424883b707a1333e0328138999b179c60c4ccb8982120436b4cc989fa144a663c5590a2533162b882989987099419a44938926320231dc2650acd18c601180530c6218ea577c15915dd330615981c7044532fe15681c1049e088a65ec58315ad32ee132832e9973072c2e54cb78b96072c1a04cb589b6024c21a4cb3818a10d2658c4bd0db532be07982f69697064419c815095af17743094ad18182063405242378182063c052423184622b5c11b8b4a848f02ec0188bdc84630924118824715a132b62228c70995713f428a4ca98a7608a2653c2b50149329601e8020994706fc14082669943141c64fc5e90b95327604b80950b250ea620285290751326e2b382e18686098c19d42db85c2025416d4b5b84ca15fc5ad4c99894213da64bcc97193220842ac8910993315742ab8818992f247440f855b121d32561578358962b0bf458a4c9389f6144a648c5810c25323e1a48bc4991b130422f4c8b8bca315e30c85fa8db71114258410b819a0542082c10b001e041235fc57f0c2507160378069038a1b6c21286be838b071462b4c8987021152643c45f0b921472629c43f17ad1bae15a83568dcf10fc22f46e5890a31fa0e2c4bf00de01b437281c50d9e1b9a0e2c1c50dd6173430c8c530c19321630c860c990702e40434c818bc62eea63fc4bb087e11820e2c1c50dc931761ae84e2838b071462e4c7d828e0d0263dc43f08c91ad62f584748d4310f423141c5838a0c9c18f86a118da1ad263ac39708cd31b60f982f698d3187430646d7887a1182363c4cd17a51b0e24a845e8d330e74291468583f20bca0e2c6d7038a1b6c06a84b900d601a40b086990d0a1b0c363814717a61b7626684b08daf111436b46cf8afe15a2363c3430d27051c19e468580d601b4199c34706650cde1a1833c863312fc63841c598da1b3c23c84e10dae133427380d518ea175c2fb83190d26116c1c08c7d066e1b740e280f318f61ad219bc55707061b9c21386c6838b07140718c68838b173c34280210a0a14840f481c5066e042263ec38118fa12bc30584bd0d8e0e0c36e85030a3931f6037806907ba1afe1f486c686331a14195819d06320c8c35086990d7e) (ReplayFast.packedGroup 6 0xd404246ed8dda1e3c64284ab89560d026f9ce2d06ad355645f8df311e522fe18f88be8f1f1e3c70684271bee1e3c7098d550f59384e213878f0dda37fc1e98e13063e38644dd8da30b7e17042e789c117d215ec2c1853f1389384e70c88e91b4616fc2e085cf11d62fa42bd85830a7e23b26f8ce1f05e1379e18f8dee9b170c3c4ab478f884e362c3c783d31c4e368c2e78de7063e388a6f3c90d1c0a23823c7cd8b084e37dc37683d31bce37c46d185cf0f1e0c7c710478f8f1e1eea6f8ce250fe9379e21386ed1be2368c1a085bf0b82173c09e814d06760d0c70e8d4d00e20a646f38e129c3b18746ff83d31c3a175c309857b0b060c9c2d7853f05a6206a709c409181937c66c586ed1c2638a46cbcd97063e37c26c5c6ed084e37dc26e8e131c56362a716c09501460b341f08299002602126c5ce291b1637a43dd4d8b9c520c7c6c54e2b8dda3862714c2d303de0a5a70cc19f06820cec09e834318aa0d8c03882c10531384e376842707a638647098e2793e60c7c4824e1f8b761162709ce1f13da384c4ca4e25863e1ec270fc31f1202384c46d4e19884e0f4c70c8e1f1c4727f470289a49c3f11e418f8e01921a33b418b8e010a9a232419482d3122608645ea87349c331bb42138df707a6386470f8e218ffa384c3ec4e1f833e387406e8d5902c604f4038833f0532385e1a18e169c3b24444728e1387060fac7098caa9c331bb42138df71c220c7c3c7c7b30f5613f41c185110ab638643c74e1b8172021270cc2d3052e0a640f684310109385e16083629c2b0fac709c1cf00e20a6a708c4791ad9383e46e88df1b83160c5f44d5b86fa142a6a7c31f1ab5273e18789328ddb273c13684271a9e1bb46e08e0d9ad223ba6e0c26d1b82353c13183d31c1a0c7c35289c49c1b1a944764d4f8c3237046a7828b0a3e32261be86de8ddb273c13684271912383470886ed1bfe278c18789691b2a383a708c427139e322418f8e0c9c1f338428e852506fa07ec0104e0d9bee246c193881d03de382e1698ddd84c236ce016829c9913273c13684271bee32246e083d304c636cc6ee4dc19b82007436f4de3863620ea6eec31f0d4a200a6e0c5010a3e14740fd836f175a0f82644c3d3084e37fc131826b04da273c2e78da31911204619388109b47187425c860c99131a942b585691b46322427c857b0a3e150c0f782209b471a942b4857b1a6232262b585b7122e240c23c8c891bc535ae670851c9aa311340a784b08fdb11dc3f684451b81353e2d78409182d305648686a51215273e13184271bfe0f4c60a89cf088a353c6b58c51063e368c4e34d4f939e111460a8263084e37fc6fb83d31aa237746a74e0587060f9a6a7cda31a9d35464e78445182a098c2138dff1bee0f4c6a88ddd88ee11b26a8cda31bba15ac2db845701ba35424e7cc1504c6109c6ff83d3139e35ac62889ae9ad726fc35289bd0ad615a427c857b1b3a35aa4e7cc15084e37dc1e989cf1c0a11dc32e4e0993aa1a944eb4e0584c6381462887ed18a20374703898e9c0b275c13187e901ba36ba4e7cc1504c6109c6fb83d31c0a31446a789e3085a273a6a7cc511a9e037418f89a51c0f0e0c22d4e05982a0c7c4ed4c1584c6109c6ff83d3182a32142548da31c0723ec62888f69bfb0e0c22a4d5d892211aa6abc5690ad631442bd84f909fe36e44854c15884e355c302860909520f4c1318df9182a10241f085af0af6305c65085691ab9355e2138dfd067a10241f080190862355a700c90d0ab620726ffc37508220f8260ac2d3182a31446c64dfd884e0ce46fdc4b106f61b7a4e7c479139e31444e54df99222314448d4df7897e051c25883410b8611341bd826d0c1a0f8430e809701422eb403e817502e603b40db4df5861e0c7c4a04df3861e25026f8c31b10a937be18787ce9bdb208418988cc9bd7175c2ee89f89bd30c6c3cb4de7801a005c14c829b05a608126f2c19f03361dca6f1c56b09f2147269dc021020234ea6f0c31d0f01377e0508356983f117c230836f183d377618f89fc9bb70c6c4324dd9864e204a6ebc31712b9375618e878a9ba7111c0104dd188b6115417784509b9f177c1a48612917f0c5c45f4dcd8186068c0524dcb8432150a6e4c18d0679371e0d481069b8b0ca43984dc386521cd26e0c5e708d536fe2f1846a845b08b42994dbd86fa0dbc28e4d61855635826c0c1cb1b0136ee22480209b73179c29f4db7872a33a26dac349119136ce06e856b09f216dc2dc82f108b2073c1c085229b630c5c4614daf8ad616dc22b4d5198a235426d6c0dd1b57067c0b14da983de14926d3c5810c213696114825c9b47178c247846a9b430d3c1844d9f84be0a2c12e4d9d8bc214fa6cdc57f0b0624526ccc4490b95365e40b83271211365622486b49b27067c2714d91861e25326c7c31b063e218a6c6c3271031362e193878e990b17346424d89982a246a04dc017013609e26c3c30f0d810cbe1a3832e92e70d1c4b94d85868e25ea6c1c4b10b8618326c0c1c30a3d35fe18f830f12bd35f618b87c69af70c2c1ab4d79862e23126bbc1fb0a4535d618f89fe9ae7160456b4d71831602926b7cc51063e27b26b6c19f09cd35ae18f89c09ad30c7c4e34d67827a35626b2c135079a04c26b1c3170f511bce0d086f29ac30adc2d74d5f8786150a6aec91b1ab7))) (q (q (ReplayFast.packedGroup 6 0x13dc30a84df132907461e989bf063e265a039c5bb05e101be037807307a63812039c06f07ce15c42b78d6104fe182c301879d01ba0f4c6288263068204f40ae819911120c7c0cd84f71122128c38e406f87ce15c42b78d6104fe01bc2b68603095217a418f85fb115901be037857107a6194c3cc8073137e1e8a039c3830ae20cb41e980dd07d601cc1c18be918a216142c186a902aa11640e88ca3087210ec31347998ade15c46e0888c8ca715b42b889bf114d09fe1f385710ade35842b683d30ca61e64437888b0ade1eac2b783d318a20d241318341027a09fc21688da90df237436287b28f33194c1f3856f0ada0f4c3cc886f117a222c462486f8ca60f9c2b8856f1ac20f4c437888b0bd215bc6ff856d07a62b7467f87ec90df15bc2b688dd0f6601d42b7856d0fa623723cccce50ca70f9c2b8856f1ac215b4301832d07a61e6445a886f10d2194c5de88769ac3182c2b48c7c99cb0f9c2b7856d07a635841e983e71ad20f4c6724d698ade15b42c18d6191be222c48547ed8bd215bc6ff87ec916b15c42b6886f09fa22d42b24d57863e1f3a44bc479120516b62d6851c912b0efc2a243f7912a370444b43a1897a35441ed814718fa12c42e48bb1067a148c15a83f7074209cc0b9807b002e33ba6a9c44519cd34e60a38d829a6f15ac1318c7d1ac501ee03d81731b8e05d2683c5eb08dd0f9e21383e699130adc19d4c0585c2184a16bc2d7059e0292235c5e7076e11aa5e5c6d1060d1f960cf819b0e5d1bb62c1890284ff067c62a827f06c512ae187892889530c3c43f43e7895231f41f384ab0f5a1bb460a87dc8ddb0f4c3f089bf0fbe37fc5f4857b063e34e43f244ab8dda0f9c2558899130a1ffe03a87d387a60fa2255cc1507ce1bb41e984ab07a626fc3ff87d317d215ec3628dff130634e44c347d39bfe27044de85cd08120f841bd837d194236743e989388fff37fc1e988951136225c5f485e10af61fb6644853e89570c7c43586c511ad0f9e2548c7d1bfe1bb42558c0507ce1f5c3d287d5182a1fe23eac1d907061f5440285150b6e13ec22a87ff08ee2f2a3eac5170a9a14543ff85b70fda11521f3cc1507cd1e7e4df87d487cf1bb42548c7d0956301418f83e71bfe0f4c3cf888b0ffa26fc2e684090fee0f842f0837b06fa328429f87c70fa715ec6e7479f9bfe0f4c3ec87d308122fa44df83e10af61f541be8d9c87cf0f4c3ce879f07cd30163cc8c150f6e0f4c3d587b311170e0c62883eb05020552255cc150dda12ac445831f01ba37fc1e9888f0d8a26644d28c050b9a179420483e1113f0dec683488f911e22a445b838308b6116423b84371b7e227a441c0dd111e22a41c183111106116c22c8477086e339c44f488b87a6305443944ab982a12ac25486ed063e222c06e83d31a6e1b146ff83d3137e265c0ec8be905e215ec2dd82e308ae102423b83e117460df44d189330bd214fa4cbc99d177a265a6a6c5e50bf534de06e861d0c320d0409e8d4d00ea35644ca488b81ba34dc1e9888b1c0a22b44df8bbd114d222e6ff83d3111622445f489bf0af6223469ccc891b3934de30e86190682359c4524cf988f2272a62dc1d919920bc42dd85f508ad22260cf8888895712ac60acdbd0dbd26fe27f85830ac912ae25484ab137e0f4c60a8e0511ca383c30c8bbc982b321448849bf895212ac4df46538ca631424dfc6ed137d2b767078be90af614fa4dfc3d315ba0cb44df8c150ca70e0c27e8be905460fac0aa851100ea01cc0df8ca30ab6194a60ac9bf07a637fc7078be90af630542a185af081203141f08bef06f605342584c158c3a384446d49bf87a626fa56ecc51137f237443786c580ea0fa22b4c6d11a72051c05180a109620cf42e38d7a89531bb462d8d81095215a44df86c50fc212fc6428d688d8b0c7c36882631bfe0f4c56e86c4937f1bb43d684bf081234e22b4c4a90dda316c6c08263182a26fc36882631bfe0f4c2b44c1587a61bb41318c5b1b0212a46a949bf913226146ab89be8ad331443528569137a15ec2a14c05911e24c40ec82e305e123862f4830689531bb462d8d811a7e1b441318dff07a62b7425488e10d8a20144d289fd097e051c0ba83830962035421b84588d8b31442b585690ffa13e427f857b097e051c36289f891c312a43768c5b1b021b44131831f1bfe0f4c47087b7097e051c6fd48e18ad215ac628857b09f21ecc60a84bf028e1b162a485c7096112a637688e115ba316c69b8153021236041318dff07a6383425486c495bb186420483e1003e358413946c5916e26946ab89fc8953098c6ff83d318a212a436284b91ade15ac2b486a509f215ec6ce89e68d8b037413183d3190a31444f68add0c3a30146d744a987a6098c62880dd033e1b1430484a915ba33e43528daf08ee2f2c0b18075114d33e6628830f125a15ac2f284f90b952b764568cf913391b160cf84dd07a6098c62880dd02a634fc36286d11c1235146428add115a01d44ce4e0987a631446ff84b10db6171c2e4837b1c120f8420a85489c1b37e44398c510ad215ac60a857b09f236726abc1d9050f01d414348e18dda316c6c083d31bfe098c4704c5b8036007462d48e1863e355c439c873121a23846fbc38300ea0faa6c0cd371b7a0f846c08bac9aaf0c7c6ab8df69c0721cc470807502bd37de18f8e028f1f) (ReplayFast.packedGroup 6 0x37be2f48b929b7b14046de4c5d98ba2f4a6efc56d1af5371e28086c89b83070c4c94dbf8a0214826dec3b71b7136be2f48dae9b6f15b468a4daf876e15126d3c17102ea02d40434da38b6611526bdcd7b1762147a6c7c5cf0a02327a6c1c1f50a49203e18b8327101d36062ed85d9127535ee28286ec95db041c5764d7986361c5a392cbaf0e4935be20684da9ad3104c26d426f802e073413780a49ac3012409b47ff8ffe3546213861e9a6f0e5c69b4d3d89fe15f42b34d3b8e720c544664d37899210fc353814708be12d443984130906136a673c5450a7e085c2c94ce581fa0bd2651c6030a39326e1d8854298b70ca43974c5591ea11fc3964aed95da0cf40c68170983f008460ac1430dd902ce0d48177016604ca5e5c50503992ebe18f830f063a1d32576c17102ea02d40db4add8ae614724ccc31f132f0c3c18d883493270aac139498786de0f824c2c57f182123762e785050b951ace21e84c90d6522d621e86b2914f13fc2c18c9b197922962eb8da6914717a410c85010a81226630185fa911f179424c8bc8893b179424e8bc8911716042a8859c91130c7c6c54883872e12a2439c195067921be2b98db68fff173c2b98b968d53098c35447f3861e0c743a147ed863a1dd23f0c57f0aca16c430947dd897e05d40b88d3f07b631323eac4a5174d1ede2f18bc88f3301d46d543a1897e31f42b4857307411b962c086b1858e1682329c1d90a2d0fae03784bb07d610fc2588d510d4e10ac3cc43eb80de174425d83eb0c321f8421f86e5096204f4353815f07a6194c3db8905033e380a329c619097610fc258813d0d62194c1878d4d0f951b961f587d500dd194e6ac80d501ae31fc372849d0ed90fae213806f097610fc258813d0d4e057c3ee891b0f6e24141f5819f1c06194c70043eb82be01bc35387b7033e12ec21f84b1027a35441f58e028fc315c430647dd82be01bc35384bb087e12c409e831f100a27cc6ac80d501ae31fc24d878a8d63264c3f986b111451f5e2b6852482bf01bc0af861909322e8a3eac43f19e51ece0cf83628f5f2f2c19d47ab8bd214242e547a786ae0cf23d2c3290e6515262e485c70a911e8e19388148ddb0d045d7833c8d97028c6ef4549843a1522354c343067d189e28281e30a3d057e213815e895315b4674415f82be15b460a43eb8ada356406a84651a7a0e8c1b78bad03cf14140f3851e82bf109c354806f0d4e12a421f84bb1aa212c4313815f0f320fac3fa87a703b232ac1c0845f08ee126c27381a10dfd0fae037843f09761a9c6a884b10f321aa4254862702be0f4c37688a5132a076403a83eb07021b2c22f8465093606cc3bc810103361c7457646ed887e12ec258813d0dd91e7e18788848d5301bc35384a9087e12ec6a884b10c4e057c456879f08561a9c3fe843f097612c409e89ed1ab2035406b86a908c11e7e3fe813d0f3226743ce89ec82bf04f41e988770f3e10ac3dd8911121237e40cf815d02be03541408465070232aa3cfc7bb027a1e6447289090f3b01d462a46c98bce172a313c31f00de1a9c31387b3084e01bc35383d3137e1ed427e806f087e17441e9840907c2328469b4627895201bc353843f097612c46a88427027a0f4c3cc86270d911e6620483e1003e00640098d3b092e307a364c86d11b61ac603a83eb02c20e0406a84648953109c25446539ab211dc35844a98ae201bc25d85d11b4610fc258813d1aa21a9c32986c9097610fc2548d8b1bde1bb66ac80d501ae118423283810d520bbc65546a98f02121c4ed44a98ba210fc1e986ed04c61aa42548e19137e200a354c4bb087e17442f48ca10b960f8428480970d522eb2376cc510d4a15ac4fc84f9193d1b2618f86528d63035463f46538ae201bc2e88da30d4e0f4c3298df912121eec1318e188ca701bc35384bb087e12c4329814d1af215c41e98c5104c637cc19d46538ae201bc25d85d11b463544353843f07a6194c358890117d2314437682630bd232842e583e10a12025c01086a98d921c7414d46539bfe15c403784bb087e12c409e86a707a61aa4329471d897610fc01e803908c91aa6353843f18a2098c70c87af0906339a329c7b30c4f067c6ac80d508c2161623b84e689bf0b4c14e44ab9b1e3622254c9bf13e110ee2c185dd0c2110e610c88e087ef01c4131829a87cf11e44a7427f8b7e170429f406f80de0f9c2b7857107a6358413f89850fc21b1444c427f84fe0f9c2b8856f1ac201bc1fb856d0fba0f4c5f484390b061f7a21cc56d0fba0f4c5f4857b061e1fb43e043f7887209fc1f3806f07a60fdc362856f130e15bc3018d4d09550fde2b685710c060f4c44d8bbd07ed10e618f827f87ce15c42b78d6100de21ac46b87ad00ea15bc3e988d683a3098c628406f87ce15bc6ff856d0ae20f4c6b0806f03a21fe43db87a50faa1f5a0e8c56f0ada15c430181d110e6037413f81d91bee0bc42dc85bb0a26115c23b85f51746269213fc0dd1106223a0e8c9990d8a22a2037c3d300de074444583e70ada15c42b78d61087209fc30183d3137e1fdc18f8bbd0ff910e60e887ff00dd074613f83e70ae215bc6b081d10ade180c1e98439063e2ef43ec44398ade1e7a0e8c27f00de0f9c2b7856d0c16180c1e981d103b2037462882630682316c178813d0b7616d40ae84570676066423b83431746)) (q (ReplayFast.packedGroup 6 0x3816732887699eb173c67a85cf1ca63812726c615178a393273dc0ef026d39e60e58bd91cef0ae41114d699ad212d273ac2bd0b2d39ce25f844d028a39cc6fd84b49ce712fc71f84b107c205145d64e71828212c2737c0e90286034a731ce63173139b62b183aa8caf0d2432b4e6b91fe39a618d88509bb30c7c6ec4e67868e32f2732c8d504ca246a731c0e705e9398628f85030a0a0bdc72fc0e7004139762228e3e9cb70aec1114e598c22185c2ee834712f91e8e18f87a29caf25fc2c1897c9cab059c0984e538bd63662728c4c917120084074846098d313146344e4f81de0bda106c347041939362ee89649c630d6c1ae8b349af338c46818d788e07340c19387029c97392c18983150e2d392e3a68325106939261948317064e1c12723c845063623ca722c349068e249a567c141096908c6118824d049208e45674e43819e172a1fcc5d707f1390604b80a1036d31062658c409c7f12fc2574e3d868e35ca6f6c44d0961265e40789971bd938ee48e82c91041203e18f880e935f003400c8049009a0e941e8476d935e11f43b64e398a9a155c48a47258bde0ca4392456b84c615aa71bc5dd13c138c668187388ad70f4c2b54d05812a024c1ab4cb983b2075c4064433884610ca640c2af06ad27b62f485408fbb0c7c47846a7930a0bca26bc5790c190e8619b83a0894704fc43943f98bbe253203fc5e100fd0cde212807a82bf186c2518bba813b179403fc61b190101ee26b833700f601fc71889ec80f7341404e8147088a0fe403d86ed068217ac2e98cb8813b057c26b8337013a0c6618f88f6813b339404e417188fe1da204ec1470dda005c18c833d069e0d3404e8437068212fc19b84d702be387c4d5845701aa05c43ee81990d4e316270fccf9135533560788cd49c3b179c2e58d258a0e349269dc5090426151269cc7ab004134162e8843f028e387c2b485eb07f101ee03d83f899d708446794cad88fa1c32614c38d08c93056194871889af30a426b8319087a17ac2e88d3889af30a418c8ceb00f730540a38445195a12fc19e86ed096a136426b834d0022005c00f83e100f60292449c479112533ce032825c985330a418f815e9853057c67581470682098c19e8343097e2f4c2668e1d11f50c661fc8e1f06310fe60a38cf319590c66675807f028e12fc04e833d06821bac2e18873031a12cc18c817300de0fe46144baf975e34ea353c4cd09c5057e0af85d10d4e341421e85eb1a73051c2b44d059c3e057a353c14702be1bac43986a699e713643754bff89061b5a4c2c1e103e200823d3c5e90432141c1d8854484df0d5c15e82b90a85057e19b807f02be27f445389f9182a1b840a384bf067a0d043768011003e276c65684450bce21cc26b84b50ad2329c1f085d300f5057e03f8ceb028e0d04368815f12360c3c4b489e3039717ac185415f828e0d0437681cb00221b44131833d056a0d0c03f8bff097e057c18c8da7099a21cc06a8e0f0f4e15ec2c1826f070618542d9845884df26444d185eb0a81057e03f8ceb182a051c19e834104c61bb4008801703961b445d884bf130a01ec0af834f04de0f6c6828c4918b22eac20b8e0f0a92160c4f0415f897e051c03f86eb19e621cc2598d3902be187a364c4470a0e1b2213ec57f0ab209f271ac44719412ffe03f8ceb11e6051c4e3830f12820d0437688a704c61b440e589c51c1e17a45ff4e319c6238ce18f89009c630cdc5e883290ee538be18b831f118938b618f88ea9b17362c4844e2b80ca0f424e7c9cf11c909f6664859f04fa383a713c1d911411d9e23e87669c4b0ca439f4e238ab2332260ac01b1829388618a872e9c3f10fc04e4e1d89660f4c6284e19899a1852709c0391835372e1db8dca9a6f0b242ac859e996f179460fc4a5179118a62c186288ad332dc376407f80fe0e8625f81470dda0d0419e8011002e0ad469b8319897e051c2b484b2813b12fc0a38319096a21cc6b4407f897e051c2e683a1094a01fc70985e3195a111404e8c4907ba32dc60f4e139c320e8425285c7179101fe076807f02e933ce25f81470dd6068c4398e12874312fc0a38ceb074233cc4c243a1887e0e8270cc14718920c641ed887309b5384e25983f902e538460ea87029c1f13f42b34985930a1bb2337c41d0cdd38360e782f29a6f320c31b8172866f33ac0a38d37066d33ae0a38cea9c13031405182dc9c0b111c5cc4e0181aa0bda6fcc2c51c01377e0f985209af7111c2e548999132115a675cbb105e532d607c88dd83fa0bda44cc0d505e90e860a384bf11b90cde1d088730dd6051c19b85e511312e962bf8dce8dd70d04375833c95db0b1c2cf49858022006c57648ef8736148246ec44d0dda00445764899913235ea2fec5e30bf917e630c85f88fff15cc5d24337866e1ffc46e89088fff32d469b81470ffe377c19b84bf0b9e0e84266861f0c1a26140cc88ef08f2138a4c2c87302e633ac04a8097067a30c469f8c2691df23bc4c288f0996b34dc6ef8337120e24146fc83a0866f0cdc46ec7ff1a6e377c1d085cf097e187c306814710e6133446e84e5033233ac04a87a691bb051c3768cb5088a17ac46e4e03858e38062bf85a0866f0c7c69b8ddf13ea27cc0a383a1099a15fc19b86169bbf051c6ef4dfb88260f821d0c147097e0e842594df9899a26126f9c2630acd) (ReplayFast.packedGroup 6 0x62c0984015802a04362108c0c818f16fc2e685d31ed1002e16982d50abe3ccc166800a805727842ad884a8017044c2e985cf180e005400d85c10b7e170c2d483c5079610b42108427079e14fc052822302f211c40058a9f14e22a0433a822f1095002e2df85c308e2170429f85d30b9e301c06385cd0ba2002c53d8a770cea26f478c83831319002e2e085bf0a7e00ac3268f391562293c5518a8905f2010c0868367037a14c432581c500151936287864d0ceb19d4295852f154919d65458529150519362e785cd0ba2215c4de822f150d157e169800f1e66044c2e985cf180e031c00e801b0ba20b342cc8a0b1e720be450385a9142e28647b98a0902fa04343268beb0cc610b421383a51426143c2af8223141a14ac11786748abf285c2e785c10b7e149c29f855f07860edc50a8cf91e693dce79c80150b7e3dc62108f6f95a20c227b6c309132d3dae1fa8dfe808b007c00980449ecb17347b24f698616265a7b3c87307d53d962e98d029ec7053419e4f5f8682064419d47df8df61f7c06d87b48f271e4c7af4f61868e0d2449047938342066c3c94f5f8e1a067c3784f5d877a147277dc3951df52b7e03a80dd02c5047e08f8ade9eb70e5c45a4f598982125463a4f578bde1c0a5cbc577172d3d561a386129ea7086412f4f51888a12da7a7c0e5090e04da68ec4c7073a347434c409b85360a7404d8c0e9e9b00742258c4915cf2b9c2574eff9aee09b419d4d779dfe00821edc3db09a212ba1d1c575074635da7a5c29b016e02127a4c1eb052d3d1e1c18cf09e7b3cf44794f4586520c7c3984f43807a08127a0c5cf0ba638e44858551121d3cfe0e08ebc9cd30c7c7344f3d8706239279bc5d31e6e3cf46cb84791cd13cf62e685d10ba635266a488e69e770ecc2384f398b9a174c4cb4d499a9223d279bc5cd0ba2174c41e89b30642239a79ac5cf0ba2174c41e89ab03ae239a799c5cd0ba61c0a798ca5b122d3c8e05c83fb181529861de8a9e8f9b0c5c3e64a5b89f61442155ca6114d2297452d82ab14c51b3623b85cd0ba2029479186cd0db13cbe2df85c3031e11ba791cf2308420292796c9b708fe1d82795c47908fa1dd2794c47908fa1dda793c01b04513c9615d825e9e4716fc2e1804d08e13c86167821504bd3c662e685d11e3226ca78fc47d0ed13c7618d89109e3710b477a4f198b9e17444d5855b1079330e1728cc29e2f15f42ce4f159c860082694cd29095d3c4e18f872e811300cc0444f118aea07e468a4f0f83de3c362ba851e9e17131c1ce845e91a3394c0104873832621ca438c87111a209944894ab9830205ec55c4f09887a3a92783c5d10976183276ac4c91da931ce21e8c729e0b332c26084810076117a781c57f0acd3c0601c81011dff053c19e4efd88363bca77dc5730a493be606680cf09611196264846496bf0d841ae8b5e9dc3171c18343858bce34ec7708020800710140014055804e0da41f28385014e015277bc21904b12bee263846695f3155c6784adf95be2be40ab8afa9deb217477a885b10ca152c42f485d9dee217442c855110ad21762a6855710b93bde2aa855b0aba27da77acef513fe154c4fc4ef58a9e15645014ef3857a164a55fc1170242049455f4b0182fe2c0269ac4951a69261e20489869de30f4c2574eef85ce0cc2573c19302a101ae036806b15cd3bb6018820503fe0ace2ba851c838f071c1598220820f00bc08340bb817606da4dec9e7137a11e44fc437588220dd41dd46f78342067c37b4eeb862e0c7c45e4ee98c06147a773c0211dcb038c17a4ee38782096a770c50707721512740ce811cf13b7e2ab8edd8bee16c42894edb81ee126c2314ed98ada07cc3138b9d0a3e0bdc1b9803b01c60082059c0ef01653b5e2e98ca09dab2e2422f4ed3970a0962768c03d1cc93b3e4b2830f122d361e12881c104410e9e15980a486d710041b583a69a5712ec69546af9a8e1abc025830b061e1af26a3cd471b0e17942f186bd061e1aba6c3c6bb0db217ac6c34d47863e351c2f586ae99ab132466a4ecd872e1942765c109026d342e2f58d0a9d9313ec2a685129d8f17141854ec584c60a5a761c08505393b062f48d0a9d7f0e5c6744ebd8a76396a620c081188136a62ba8da88d3315cc34c4145897e05120f3c57503cd1b9e25d86e682bf17940af41b1831a06c2087c06b021d3aee0188bc69d7331a403d4eb785a607ac1304eb58a3a189c6704eb386521d22758c2c706c53abe0f582f29d5b036422b4eab80ca124409b4ea99d520c8c19588129d531cac19087089d4f027c05085929c63094418543918a060e4428e4b3d9c622d741b08b3c911322246d84c43897e310a5d7c725175d3a962f584709d470c14127851f1d4317141844e9f842a0d5274ec48d1a2138de2eb8e369d3714e42e54e99868e1cea74bc19506a9310e71f84b51886064c0524e958bd21512737cb891cde0082749c58b04f13a4673980209d1f14146f64e8d8042050c19e4e8b888e0dfa6bdc5eb1af53a260a18e8781c2034a6bcc29b053a0b3413c47039af20c7c3814e85867a06343754de39bc62392741c1ff1d0307040e5433384ca0cca6ccc5e71b3137b62b6851e87570d1c19842ab86d6158c29883aa828b05146f64275855609d273fc03d0a3918e604f86389cfb070c13b4c4b8036312a732c36f0041)))) (q (q (ReplayFast.packedGroup 6 0x174c2e182d3020e04a4096842d14ca265c184801508de11c41d98195181900de1b383a8801300dc1e185a9006e002400185c10b7e0b4c166853f197e089c79983090096173c2df85c3182631dc1e783c9142e282c50982430a1e212201bc009009618242e085bf0b860b4c16680370b520f14213853f0446089c00f83090dbe304c257403783320b4c09c8f32804b106401240278b9e174c0e08204804b3af429d801f0775005e3d089f880130b4c063400380160024001828d05a60b5416685d30b9a265c2e88017009e18242df85c306120c2c0c68bef004a06c40da84af07b60f7c0374025831a059c618401782d600da001c009009e002c2e685d10ba60b4c3818003006e04c2001c2d30ba617344cb82f90e06044c001824100120a34012804f04f6020400b8477026203540b48027037e01045288a4500ae032a020c241004a17342e880510c5e18940ee81db063e20ec7038844804f294c5248a5d015a1a0a00bc2d30ba61734381804f027100562e68f36801317342e982d31a0617342e982d30e0615c400181cf0536002c2e885d305a60b54166827b0012005400b8109001a00ec02280a70c6201dc619862d00822d2c029815714ce009c52f405394aa009c52b4041814e01a402085a900a60f940138aa914ce2ac454c840902ae0aa40bf8c0f14ae023c0c98407155d009e2e785cd0ba6009a029c069152a2a8452f817f0552055c0478a55080e308454e40458b9e17342e98a271462009e122850f10b6008e18f8818802f18240a9817300ee287400b835d1449005e0c8833906a900560958017031a00540a981ab00ee28b421086cc802b17442e98109001a005200bc5bf0b9a174c7b64015831a329c21181b4801315c400181cf0536010400582d5059a09ec0048a1b0b5201a405380771866290c0a9862d002a28dc2758a41080e005c51a8185011e0aa41538a3b1472063402584330369005e2168d44802b054c0348157146a2d2c51d817f0552023c6278407147e12b4520400980060b4c02785bf0b9a174c4cb82ef0482108434d8f6f0261000e169801500060a2c02285cf0ba2002401e84270749002600a801705a60b3400480230b5228cc2038405145e348431b402380120234169801700063d9400a828b008a09ec318807707c6054c36f85a909d6008c5558407154d008e20183e515410026169801500060a2c02280170012008c51584270dbd008e2d48a33051617045188a230b7e0b342b180230cf228a429f85290dc60432011ca33031a063c512860f145d00261698f6504f6029c31882d3002a000c145804500820b341f180091446289c2d4806d004e28c451986df054628ac1b48f330226014c3168649011e0ea40bc8679145100261f182d3002a000c1458045002e17342e982d504f61b7c03c83e5151a16a45508d030ac60a8c01180530c5a1964338826900120f6203cc02300d2010454785a915560a8c799811300a601dc3168153011e05e40de406f87c237ec050806f02a212c2001c015002e010416982d50ae209ec14d8a1f00d2029c0118f330226014c31880770c5a054c2d4800309d629f45388a7907ca101c53a8409148e062404782a9054e29bc535818d0096329a01bc0330211005601b8293051a29b400b82d3059a09ec2d4800314fa0a8c00a86090b8601e201bc293051a29b400b86090b860b4c16a82cd04f6022c01b801500f301347b58637095d005653885a914fa29ec2e085bf14e614fc1b383a9002a199c02582230c8218dc0dd826714f20cb43078bf714dd00de2e785d1006e0fec04283a5084200646e68f32802f0b4c1668017015a029c52c8c031439015601d8108802f01042e085bf05a60b342cc85a90006005c52c8a5f14d2300c1458027143a011452e82a300aa299421383c30dbe14fc5318cbf07ca0aaa02ac5a914d20a8c50e8a5f08ee16a453485cf0ba209ec21384210dbe26bc6068a6302f2100c1f28078802f000c2d485c10b7e0b4c166857104f6005c2a0853f0096102c60683c300aa29c454d8c030382311c0918a27007201dc0ad8a3c80ab05e4020802700aa0a341498a6d14fa29dc1518f6b024629d4152805280ab009c02785cd0ba601540e08c47007204cc381405582f229dc14d8123038e014c17c862d0c8a0444523401780820b4c1668017009632fc1118cc1003e06ec53685a914fa0a8c036827b084e108436f8c0d14ea05e42b184030c79005e00185a905a6005402a8017001a311a02ac5a905a6000c00a828b059a300c022804104f61664213842107c230340bc8055153e2ac45188aa91512009c1f284031a3501562e6855f15422a2c5198aab047601541f2822f0a9a20ea2afc55f045e08ec5408a2114fe2a14151836907ca39b22afc0410cea14ac1e18a87144229fc542812318660a8c152422f8b9a174c42f81c5863e206a00ac5cf0ba229ec53e8a6b14e214ac11d88571086109c1c18838800716a42e785c10b7e174c16982cd084e0ef429f801504463d0c53d8a7d14e629ac153823b000500562e785d100223072005c0150ba60b4c2df85cd05aa1c0c4cb80e10612071416985d30b9a1c0c005804f02720b3400d82d30b7e174c2e689970616088c2e085a9078614fa02bc64b0c66015a0e2c18d037b10b40da40158b9a174c16987030016013c2e1801501a6) (q (ReplayFast.packedGroup 6 0xba412882470d022cac089812f15fa2dfc0648c3f0c8e190c01483cb16f9023e1288be31562023c0e08e77165e0bd4520c5e91a62140461b802e84e3033c5774187863e28620c1c78d063a24720c0c9d113c905f655c8ac302fa2ada0bdc17b030205f40c38b2c82f709c40bd8183161109c65808afe841309c410483068e6f0bfc593402f809200bc78a46fd917235cc45940db81b61bf406e8736947f24d43a0847d129919ce21f844d02050f56415883508f2209a1b5c3d50ce60daa51ac575146a079c6704a3d842209720eec49b03b928de2488139146e019400d8449080e39e2113c43d044e121c4c6890506da117a51dc1ef05a61f5c791829c94730edc4c64a35946a147251bc135027200bc0844a25956a289251acc6b03f61492519c1e71ad528c612282b9114928be6ab87a8945b077c0f68020945717ac5f38bd8945310f46464a2786521caa512c8d5063a1d4a511c31f1b1928866ed891c89d313a451083290f75288618e84e8943f3c7442d4a1d943a1c5418e881e943b0c6c192873690230c7c40849cf9dd6273a50dcc0b052928661948736941735d44874a099412206418e870e94130c9418d87308dbb04f436e49bd9e8a26f2501c34717f926f63c0831d122126d657384b4935f0c5c4a2490581ca03d4010477b89761dea299c5dd0a65101e2f384068cff0f747a6418f831e19fa200c01b12090f5620083d4903b126c40e48dd81fe2372129c2ad04a50a9e2f382a6811f00c40474179818a05e24d4c4c7185126362438f08874f0abc5fb416b80960e9a05ac4bb18cd01ae0b580b480d301a40354987887a3c12492c0491d75246e6088e5892331114621491397a63932486c5711af124160078e7291f7033472a48ef9c92392a465c5751c51232601c8bc6915f0404082803b0dcd22962e3830a8e6b03ec0748d248d9b30f409c44938d9a246c24988fb062e2324222832918f21cd2444cda3176d132626480f1093631d242bc47909cd20e65cb807a8ecf173c66c46cd8bfa23ea249c4cd0bae124a24fc43f19a9124e366873511f6127c24987671235207607a839908c51d9e47d8317119218cc5e946cd893e0ca43b3891a89271864249449f91f6127c48685fd1236246436685e7076e1f8e28086770a7e0aec20d449f923223ec24f85570bfa246a24fc919093e241427285a306be18523efc4f90a211b3645289128c370e2422f441b8836164a24fc49f0c361b323dcc35b0b3d1eae0f78efa893f127c366c91b0d9a370a24fc49f0d9a1cd4194891b062a2eec2f288c88ef71b9c0538c668e5317845dd46cd885a24643948d7311f6244c3bd88c9062e1b323bdc15f08463622394c42d12320d0c6da815f12360c9c445872910391d9e645831511911d76246846c8e5310e448943e583c60f92371c3b70daf179c673840f1b711b36245891a8d7310fc38e8c2a8c7f18fc5c2833a8d3703740ae4683858e18a233ac8cb061e0c7c4b546298c5222ba1ffc3ff1406160c50243ff8afe1604500438f897a15cc1ee838f07fd19c62f384708ccf3b9c07982f48a6713fc2c185328cc3136400a428980ea0a2232cc42d094d05be0b7820e8c9f0e54328464d8b02090a324c4c708bd19166258aee8c830b94178415b86120c2c15c815a8c7f0ae4114463d83220d5a319c34317b118c6077813a8c5f0c6c406462d854a3a0a312c1cf1c9d188617a82f301e6306a01bc047006d18760c485408c1f004400d81028c1303e40738d2481af1f7c06b80d901ba1cca06bc76101ae23b2129c253044517061328d3c8b1f033c6e9455f898203dc23084410886261417b4549982e39d419d453b9dae34e20e4c3af0bd610f42e8839907823d3c0e581c90041143e6948c2489bf00cc70d40b5816a130e0198084895b11342258b98884708640e5440789223062201c8891b1500de01b84050c410fbe00d800f04050f96635852087b7124471543d98ade187426143698ae207b426f43679d6a189c6358ce11b050ade1c185108557140447742a98b66115a153c507077214fa152c039006204da151c3b70ced036e15180d901b61ee2151c7e301ae23c2146c28d08fa11fc4d442a19e563cb2123c251048d0a364e9847b136509a63b882690ece1d72134c4790eb5099e1908736848b171c18442438a961672056c04b0159013e55f804e84830b940ec8cc304ca1ae40ac82f0845f10f47854227890e1b5a107c5d30c1907761c98afa83b717142e38c6e837f132423083c908c906f62f48317037a2f441948742837b17a42f088888377065426d41b183ee03fc17b41898b8a0c1a0c2c57503de3452095c0b1025505fe1a48e9882f30ac42d482dc82b7072411140ad838202b2095c2a10c7d048e15b8542821b14d474d41078a921eaa063c64f0cc2083a056cba11949029e1f78986811f094460d408d85e60bd4045c039020501e6194877a8013002418e832911c901de23e847f136901be2b882d31e91015e2488cce80a70d241a3892280a30d2449240418082089a027c045159604645874045824e2bda020c58f04c1005625f8e70801715342fb40098eb20c7c39440038b7e0b4c79c830b0016000c0048a0905a63ce42df804b1ee1002e2e685d305a6265c1e782d30ba61734381800b0b7e04d41848049031a0432005c0490012002c2df85cd0ba2) (ReplayFast.packedGroup 6 0x10160058baa87eb002c23943f380162e621f2c00b1735029600580a48753002c5c64021801600821b2c00b17110c0e0058b8a85fb04f4259429f8b6217da129c383176e16c4288425188fa3ab2040c57701020a6a112c1cf03730994141417b819a0bd20a9c31f092505462438c7e8257038c088c00b0d4d043e00583e4818f0e343244099801603e472f4091843a27b2026cac102422c42025c119022e2b32024c5831c1d006625d8c7a801b2dec5aa852f16e1002e00c80c7062e0c7c00586ad001a2f4434b400d8016031c18b8019063e1ab4006849b01ee3582006c0c702a60c9c18b800b0d3a0c7c356801901320244024804d027206d42e9804b0092003412e404d8016031c18b801909221af2005c0c7064e006402588a5009a043c23b86af1d820bcc2eb800a821f012c18580191ac2012409c85bf021e2f4407b82f3001a06e2087c01900962294357804d809a032e2488ea4818f031c36c80c70096032c35d830f1a8e0c2c36040cb803212446b080cb009a114c07784ea819338346494019818e0134025804901920c141a1801906520c9418e86a30d76342c17985d31d82073c0f986e90dc20bd427d8d730dde097c28a838107a2196422e85aa8033031c0648695064e0c7c343868905e63b040e781f30d223b24347400d809a012400c800d07a21094277851b0749032e02484910271002e34f86d503e6002c36940c981920c5c194868a81931b0418a8694818f343c2fe86bd018e0c5434640c7818e02640488049094a39ec36640c78bfa1aba055c2fd05f62c5a054c73716a501a627d854b0a21019e0688da6808f0e5c24c8bbb0c06181464340438b8a171c24c8c6e806f14140e0851e8063224c44e402f8cbe0a5a016c5731a2900a60638110804f09440e08027044601240188067006e0f2c1128e771d423bb407180211462330412983c506fe00a456e83f307ea0a6460d4029878a0c0c0e08251004e39dc01780370d02019c1e582251d423bb40718223013e29240778151009200c4010836504a60a7c17c8e5b19820f3c3218113005a01a406480290086011c1b08b450bea0924097404796c20d7459c404382f60ffc26f8047008617d459a40478bea2d8a021c043080a0ea4294866b0cd2011c325812b0152032c57440298796094401780370d020f3c03381130c86009c0e082531cee396c1128223053e3a8477680e3013e29240778151060603240558028819307e477a80c901572d7c59b8b4116622bc40558405021d009e01b8067079609440e080310092293c07180ef004e306c31485711482027c0108d87076217a43238da10b523a4c21388d0948300c41288027183618a42b8803703820f2c527806701de0184210842702d62fbc468c02d053118a603381c104a20f2c52786290062009c01b80e3079e190c0e7804914ce0d0c2f48a551a4a00841d8853f0af6184c2eb89db0b62279466388508d07103c77946298062094403381c1079e012431440278382094403383cf00620124013862994aa190c058402787960704128803700ce1a040308031004e299c3148ebd148118a6674860b0c0612a44378d31081e10d477e8c9889bf1a0c31482c310c101b6688820e806f0704128806d006e0892146c2c3059222e2134c4950982119a107cd7b11a104b61468268816302c418b831310a102c64148327129901b61e5825103820bd4527402f80ce09440e08303005e094c1128e771cb632dc0588681025a01b45898361163d01b603683ff0bea2cf2058c251005e08940e080379cee0f2c01b406d96222c9c1af8b1c806f3a8417a8eec805f0f2c12881c1149e00bc34082f4805f012401881c100ce09441e58a4f14de299c110829f0146027c0e3833b000a29b45318527060601840178b8b0162038c077810b0c863494010817b06ca0dfc107842509be29c401b806d162500de0348a73006e011c58d4a7396062b940ab87908163019c5318134806f02c41af8b2716462c8401b8b1880db2c445828b0d161600de036803694e329c458380ab15c129c605880a915c5011e023840517f1083e21a861f07e20fcc107402f80ce0704128803114c6009c29e8537076200bc09a4a6f94da070412883cb149e019c018804917c6191c1d88ee694db0c0c535c2bb14d3103c2c94a63838209441e58a4f00ce04b417a4a5d85760882181c3cb00ce01841e28421084e09440e080310092297452784a91836298c15c8be306060bd45e884df14d216a43234a698ae2070414c8647014a36847494a638382094452e8a67000a088415d8a6294cf17a41844a638796297425483c50062094460d85710382293c03384270092191c0e3829917a200b252ec3cb00ce109c12881c10062094c1128cc11cee29745e88ea1005a19446628c1a94bb3a847764463920a118a52cc65f0531295e2e58a53889a294a52ac407088e36ea529c44b00412946528895f064e20b2528c3170626216a3c8c79106260c9c3e747918f220c5c3cb4067806209440334a4f806208142808eec949307041288a479cee330419d4a45831a30c2521c479108d1bc60c681b48c8f17a40e08d310a7e081428386668c872e9c65b8224848f0c9c378412f90ca0b1c40640c7880a031a047c0cf01c6363c1024029811e00a2064cb4706ba2dea014cb7b00520d745a34029965e))) (q (q (ReplayFast.packedGroup 6 0x8c1798e810cc1008e0e28a490aaa008a0e2c54d0ab60712369c3290e21080e00f801304051a1e261829c8ce7206c19187108ce321242aa89d4882734ac20982d88cc317bc2a6802a8c47111433042d9887e12ec02dc9b5019a12d2012c05b004a17a416c80ff01d61b04233c5d1087e172a16cc2f500b506ee1cf82f4832710b421081ba80b718ec53e802503260b64233818d093617a409c8135078a016c07286c10a7d119e24d84c70bd2087c157854113d62a0a0c9c02514fa18ec31184670b16064c470446788ce087c0c9c21d0936131c0c9843f097612d43738c7f103a03943434623804a29f424d877a8c3b0e241bf41bf8b921b4c0df45358ba20d9464f44d9876e10f4241867088cf17a430e42d98686175c6694025804a0b642eb8a6706862f8426c8cd3043a17a4233853e89b308741d88666898f10843d942d99bde009453987a2806712bc25b862313d5009631d84210066087c01285e90c7610c40528195061100ce01284c7006606ec18240338c760edc2a1858b09b21eca012c63b084229f431d8431084e131c2f78535094e37bc2f48a8f17c2087c10e80a5153200cc0128a8d0ce60b6454580208ce7174c2e542d980262432019c21d043e174c31d8def0bd214fc2e583b11bfe299c5f982d905ea00cc04c867285b30b644f584b2953327ec7b1490d86e22432547ca7d0c7610c421384c70bde14d42538def0bd21424283830b0a6e2a3417a809901192a360078c23121b2f741e8403383ee0bdc019890c93f70d344fd4a85829a0d3c19e49fb869e029229ac9fb076e29f45428535043a174c35a820f1b2a2a2e5c8808c93f70edc4fd8e94950b0edc6dc89fb8b921ad2263c42d0c75119e2838666873f03fc4fd438d898e0e7c230845f071a1b821cfc4c708820d94370839f08cd2a0e28485c90a0e1b842304919852e246414c4a7f813205da53ecdef1ead29e62e4853708e929de04c82f4834f069c09c49eb8c1618142d745899b9616242c58a7709b2029416b89ea94ef298c2e483b70d69279e473847d0e5916262c483b50a851ece21880a48e3b10fc38e4785832a029231dc5ef13ce3bd43d987850c752956241843d00ca26345e08c731e9e207409c83b3075e008416f82370422097a3c2c5570a9a0c7c71c8f410f0a12440328a5314ae295453ac3af00d9279e31d855b0aae279c3bf87b314e7111420349e783121eca3c2c3290f091ece31d854d0aae277c31d855b0aae37bc42740c5818a0b723bfc3290e2918ee2f7863b13ce1ecc3bf8ef510a629c624480650272069c1d48215039521062448065035604e23bfc7b313ce18ec24484d50efe29bc42047b38aa21ecc03c89e70c7617bc3d984891dea15442f580651492174c5298a5714aa30dc03647b38c76279c26a855d09121ecc537c3b71a22298a536c4cf1aa5135620383b70b92114c74a84d5043e0ea252bc06514aa294c527802093cf279c4ec4a4f81c6335a4fdc0eb0041279e2a889e713a927ae0318f5293cf15746f78848921f0ca43b4485d87121b8242cc15705091e562f482af05621872341c1ab0942333a31dc6830f2a18ec5e8885386521dfa420c32b10b11fde10e8e948f2b243c341c63b0f2a1a0c2ae8bd10f670ca438746838c761e545e8855105ea0bcc06f87a700f1062610c8a631b961a0c0c4471d8ba21c745f847958bde27ec2a88def149118ee31d89eb0aba214c2a88def13cd18ee2fa863b06521dfc52b8c5c8c7715742a8863b0f2a37bc3fb463b8c761ecc42e8a4f05e60bd401c85d30bea1574194870f177e038c420853b086e2262527c5ef13f70c7c64b47b38f6625e675782f501aa0bcc6b38bb08f671544524843906863d140328f5305821eca31dc5f50c7615744bc8a4f1ada214a4bccdef12f127de2f4854113ee3a524bcc63b0aa217d44f38d6d0fed18ee4bc863b064e21624fbc3b50b2518ee6f789fb13ee13fc2c1863b1d5e243a31dc9fb0c7622aa487c31f121d298e10c8dae94af13346a189d894ab08440f0825c94a707c465743f585ea0fd41794a4f8ff615743ca4a49863e242a520c60b08bd28d622386bc94672ec417a859d819a040a063c365018d157e2bf859c892f125c2af4a2981c60bda240c481145128b62b882d3052d27b61328e0e930b187c2a34919806a0812482c43d0d79234616582d101490b7e04a8b9e816f0a5c14d80b705bd23261088020913b0844103400b801635c2036c00b00d9224e0058a568e6f002c529420f8016083a231c00b08c51cd60058a54844f002c11346ef80162322374c00b14591b8600589048db3002c51a46d5801628ca369c00b0e69199e005866685af002c16b41c9801607222afc00b0abd12b600584ac8b1f002c2c746c18016349235ec00b1c39182600586088a77002c29d46bb80162fd2357c00b1da11ab60058efe8d4f002c6bb46a3801631aa34fc00b1da90e1600583848d3b002c76c469780163b9a1b3c00b06cd1a560058e908d23002c746468f80163732346c00b12311a2e0058e608d13002c737468780163992340c00b1cc519be0058cf48cd7002c7284433801610ca334c00b0cdd196600589848c97002c693464780163382321c00b19dd18de0058c0e846f002c11b46298016329a2d4c00b15a1146e0058c0c89bf002c6264473801618da06fc00b01bd) (ReplayFast.packedGroup 6 0xcc2c9855d0aaa08c401381cb13bd164e01980b904ce08c40138a6686570c7c388426785e600cc05c82670b260cac521426784ce19ca388c81b0aa2207a2c9c59304620f045ec8453068613342f886148b27008c29085c50b9202e42c943538a4214942e48a4084630d4c0118231006602e41cb890d03f207a40fe83651db6217467281cf0e2215742aa8249100222c414489a08e2300cc05c83290e21243629082f70a0b140c282839e921715d436a4353921a008c05c82311eae0e5c24d890b0c5a0d4c5f6490d804602e411883970a421c562e285c90b27173c0ad42318066164c513890d14ae008c0fc82db04611c4638885510e29299e0e58a4294af02e45138e810066290a339ca570aa219ca52bc81f06461c52485c57512161472521c84f0aa2212a513c2f3121926263238524921b164c470c1cb0f45088e11182ad052d164e01980b90046164c1ca83b5044607042c983c911c20bcc7ab48e181720bcc4708cc11cee0ae400d8137027201540b28a4491c32f643d14593817200cc01185930382088c04a80a3086a21762b9890b15b90cae2ae8555063e2452133c55d0656099a2c9cefb0a42141411183b5812a028c21a4193948620f208ac6770a820ed405fcef3060d02e601185010066164c05c857510de3d7421a8c9d1a6102e601185930a0200cc2f7886f0326182c21a8095193a030c05f80b913ee34c404883b707620f0c1de852110ba3d5c1f981fd14fe14d408a485d8cce302409d45938816103c69841938a0217a47ae8d310cee103c10f8592823f0c7c5134033885a047c01180330ada0d9c00e83971d9a17141848645084e1b7c0c980b48c8b12ec45a417b869a131a08fc0230ada00cc1b3801d084e10042fa80230066318c0bd8645023e008c2b6803306ce00742f784a709d221741c0831f144e116c06c872c90bb15b428e87d717da17147184645804600cc63180230ada00cc1b3817b020a11240698645029228ac263464597b228ac5f943bf88f226220bdc023006615b41b3869d02f60194213801d0dbe0efc09b8139019a033c27584b6877f008c2b6803306ce007421386df00ca3c8426383c90a3a17247508193032212da0bdc5eb146e11242758c76823f008c2b680330bd2140410c8f5d0ced00ce011811f0066299c7664033804619142b68a8303fa07a44db801d0d02008c322856d150607f40f489b703f200cc0bd8bb0806719140118a8303fa17bc213811f14ae2174253856d03d226dc00e83bf08421b7c2b688e10b8e00cc4864a838046047c2b6851f14cf15b44854a578ada295c0fe81e9121619441c5869694af242c28f49b78c8e1a8c28e43bf854215544db83bf08fe1c224dbc4791959243e1cb849b121d217608f80230ada217241fc4911e751916011811f0ada21743d140339cea2f3c01943bf936e155441f424787960f2409b411f8bd2008c2e785010ada33a41cd8db7077e07a44494115825a06cc28085e90b9e363c72180d1022a047c12343bf9eae008c2b68ce9071636dc1df8ee507e50efe011850114ce15b467485e91b6e295421083bf0c8a1a3c53e86d514ad29f6070813294cf17a42c5821f0a81295e011856d19d20e6c6db85e903fe00dc1854a558782009c33b4645804615b42f485cf0a02191436a83bf1b6e273618580271357390c09b464580460efc4418db70ada33a41cd85e903fe191401b8677078204da1dfc0230ada33a41cd85010bd2173c1df8677043a224a4bcc78f0531243e1c8851d0b921414231490d85e606cc1828cbf1679242e2e288e186160c2401b8e76845f121c117485d9cf200dc0e5477d812e02840da40ad815a0c2a3bdcbb91c851d5678f89aa8e431be43aa80750e4118ee3bd89ac804718ec21680228ef711f43b54761804e0f423afc0dd08ad1a9e23f876a81bf2ee47294025893631fc42e86e680471a9c06f890f004a1a9c2e880df0046120c18f8dc505e60bd40f881e101d629d401047518936335a353c023004a295406f8bbf0631009606f86a7004a272a353c0df004a243c06f80251c3e009418f80df0d4e2f4447b46a781be35b43f440258ea2009406f8023063e1a9c7a287319d5e01ea353c329004618ec39882f303e20784046801d0d4e28ac1a784c68ea30094011877b0c751ad63b984790ebd009601280df0d6a0ca43a88347197a1df235ac0230c7601947908660804b037c01285d700460c7c48582f303e2078439b807913aa17ac2e9866717b230dc1a18e190d691b1e1c4866a8ce30d0c36340df8ce2153401280df0df70ca43ba40df8ce2037c2fa80250a9a1bec3abc31f0f491bee6728d6d0df5037e338854d004a0a8406f854d004a0ca43b540df8a9a009406f83290ec1037e2a68023004a0c7c3d28d6d0df60bd417980d501be0ca462e845b099a0e0c72e83dd0ead1bee19486fa8f671cdc25b46718c76009401186710ef615344e686710c76008c3bd87b317a22382078c49b01e204da470c54d004a1faa3d9c6710c76008c3bd87b28fd70c7c47c47b38046153401287eb063e25e447c477b80ca3c842f58da1098d19c62fa831f004618ec0328f210cc21534012867117a223e2338c54d004a19c44e6458781ee295c1c485868ce315340128d6d0fd519860328491027207165fb8bd8804700940e2802305e63a0433841c5804a)) (q (ReplayFast.packedGroup 6 0x1401185ef101e0bcc388854d14a215b43994711864e1c423b1ca51004615342ad87108e6707f40f48bb1029e26da35ac89711d91a764a88479127501de2fa80770046001439986b5062e15b4313836700460074007831f06521a7456b858309261a5c3a4469d9d320d1c34e88ba8d6b1ad418b8d6d0f911cce21380050046175c399854d00a6184c2c187f91ada27a2399c733062e2564440893b0f6a1f2235ac31712a101de0028023062e0c9c3888657197a20c2039c0770d690016039800519ca0014039802304461cee392806501e118c62418d128be30bcc0f08a7687d32f441b0c0231c91001621680048623019431840058bea01cc1888427000a15b4254836707161002002c3e900e601ec2f883610622008c17981e114ee141c1d880050e3715ec0dec20d0c25001603d83510bde14fc2a181bd000a2f4427384a703322cf21f4c07306c20edc18885e71a760fa42bd807b0be2008c3098611099a0ca40bf84451ab90fa61538a7686c3109c18885ef00463554717872508063bac1c1806509ce116c0cc80d502610c46039807b04460c442548db707161a02188c7a906210d6e2a18217098d0cce0ca846c86230c5c3b187a507d21dd465d85bb0bea2262039c02300e60c446db81f309520e2c1cd81e90d2e3922188c42d06221e4403980230bea0c5c1ad87c70f961e6c3e287bd18ba0ccc13284cd0f8604f462883d31ea10c46216879100e6008c188835b85e60bd431e8bb1019a162c10b8c9b0cb10c4643f85f50f2201cc011886106a20ca418b885906b60d8438d887d06211c6e0d9873b0e921c6c1328b328623337c0e78427062121fe01180730f220b3c31e82c10bea216243ec06501ee126c09b4859862e21fc1b1819f1242254c43e833304ca216243fcd6d1ec118f617988750c7a2ec243ac2f318be0cea3c8c0230bde1e4421680230bde17d4528855b062e35b441548619cfa0bca3d4c0230f52195a42ec2f305ea0fbc04547a98ab6014a1f4c0231046156c491431180460c4443d8929127a01d414385d707d2184a188c0230bea17c418887a912b61f8e1c18dfd0b6e14523d4c15510fe184c03a83e9050d0c46273892a80e7008c3f1886f09520e040398317117a1ea41f6886680e7008c18887e31b6e220c0e780230bde17d40398d548fc70c7c0118d63084e1f8c18f8317004622f443380230bea21742168db090bb1e7462e813d099a34aa188c5ef062228ba40fc2a5040d200624d86e687d3158c1f447e38fc6008c45f47e3863e1f8c0118d628fc7008c213831f062e22f446288670f6b0e0c1f6407381ba01cc3af42a38bce0a8a3d2c02310fe156c4044775804624e42ad88268ec7008c4ad855b10611cce18b892e8e230c5c41746d58ae228ea33bc979052d19ce76988ca8cc3110c1f9459385b231fa2b2c3171a0115562f78674895b07cc727445f8ba22412168c0230e4909be18b82d083230cec5d8819104dd10e618f88c0865712e44da42d186521d12111c023101d025e04b82dc82ef36cc12d40db8562097a05fc2d100be0982048ccc1044500d67218102806700d401c81768047008c019809101b60c7c1cb832303b602fc195855111f10cae011809101b60e5c19181db006602fc0ff8186864707cc486430786ca117a0ffc39700ca126c5f6850308822ed20edc3970c89036e011809118c60c7c0ed81ff0aa2036c47c41ff8066008c048831f01b6318c47e40bf914617a410c8677083202fa0edc0910066008c2f48219114619dc20c8ef30872024206dc0db033b12242128115987637fc53640db8046024408a80330172036c0f9831f143215443d240db8046024408a80b903b6036c2a882a103fe0bcc27c85c90926240c399857f09ce13840ce84cd0aca1ed41e98e3e83ff008c04880b901b6154408a82a10bae0c8c3ba878309ce15fc35f835f0b41036e019811503fe0bcc01980231df602440ed8503022a0c1c2ba852506ce0e0418f88f108b6100406d43078066008c04881db01720c7c2498875122a366c27c856704ca229c46941ff9e5226e423f876283b7008c29085cf1ca6191c048816d8422072a08ac0910bd6008c08a81f503c6019475584910272163c63b8a2b08e5045604885eb0066008c2e785ef14e20194755849119be097409c861f042a13d406086610aea18346d0816d036902e62808a628123008c05c8091060e04541cb84950d860d4c0ed844117da009c1854115804600cc0488501022a23740ff8534822b008c019809101720cac2ba8f59072e36fc604811486573afc011430789823d6c0114267937e133477840918066099c04882f31d020c9c5214267812200cc01185e91b1e045410e84ad0a02173c155889281230c9c04842318d7e218430940918066024419541ff843a045628085e9022902467ab82310046099c2ba850100660c1c04881fe860f08c405c84a10549099e7ab82310172128401185010bd2173c13389cd0da9099e674803d0bd207fc01b83bd0ced08c611880231b7e0e042808f0d0bd202e401985cf193e10dc04886470616034410f86ed048a0c1c23b8bf704cd0c1e22a8ea884cf345430586031b7e13dc1de87e28463008c01985011e1a36fc2f485cf193e0244323830b1c8603446b28a31048a1b4452240918bd2087404889f7057a0c1a05cc2670172) (ReplayFast.packedGroup 6 0x14240f08213006607320b8c39907120e7c1b28d3480ef37bc002807709b217dc2ed83290e8101de6f780768167084c0e68b950a8101de23b819700ed021e1db85e71a2501de03b84d901dd01de18b8af912a611fc3a440678c16172c721806680672e5413a8ee30a85006610b841b08e9001601180770aa2157418b8171000a20bc6318732800b008c0028177010e05c42f782210066265c0028177010e1a0c110400580ee15440118005037e1cca002c1bf0046203c18b800502e206fc00c81770166008c21c41bf810e05dc03b85510aba05c418b802318c620bc4188f11044201ec4048823044a0bca043c17702e213244878087003105de16880231c92318c0b8c31700ee15742a885570046256441681bf02ee12840b8822103560c447174171837e0c5c03b80230aae05c20bbc31700ee008c2ab81bf0aa225644a7817704422f447174177844601dc01183170aae15444ac81771289088e0df831700ee155c0118479127205c60b88944837f008c03b855704dd05de21e848308d61334270417197822efc00c40ef82e2272a059c06510de12446de83b5081e1a3c09c4087893603dc3058c74806713140d580ef188a00cc250886f1e2202cc0434077800a008c2f7867505462f440df82a302ee2efc03b41bf800a008c2f7861d0ce9044634b801b022105de0df83170546001430e81770446125c5e882208c370e1c2f84033806603e417b42a3800a008c2b242218032008c151867718c60882151c023054617bc30d855714a1186e002861b05470a8c00286890d0e00143448557004626ba344c5e7076e107c74e8ce6825704ac17a4687800a008c2adc31712950a8e00c80230ab6318c34382219b7a088415146878032156c33bcc630e21088615d822103d20bca155c1fd0555187663180050c37008c5c0455b80ee155c0118d7d00ee155c01185f5062e35b44a74077800a008c3e680050046156c18b80768ab70c5c6b689548aab09b40e6454d83ea0aaa281c9b108fa1dba230c81708f2204a1f4c79108f211fc39f4361928611e449a435b92aa11e449f425b8a42140c5f64223804625742a68962803300640df831f0926008c18b8e0310cd07e623c88f4837f008c00285548363266c3fd83ed1155065e1c086e682ef008c4ae855b10650216483847911e101de011808508f2255200cc023101e0064011807703ce07bc6d48f23079605dc1658da482ef3b4c14a401980460064407416f876e079c28082a314ba36e200cc005030a0062042c023127e155c49c4077800a006601185ef0cea155c717400583f202146728023000a00640428077084e05da042c0850445052624186a0810b001400c80230f6a1dd200cc00503f2006404282f303ca07dc1b083650d2e0e2476d413586a206cc0cb4085844600662138018805f126c09a84608033001400c816f03f2008c39d8019000a10c40fc802f03da1e3c0ef8365010904d624d861b0dc1021621882d30ae21e9433b89eb0cbe150c6af8c60805f0b4c2b8802e8033001421882d303f215c400c81eb03620a74672808480330014210843103f200641b481bf06b604d413681df0426073209ac68906ca0ec41c48f6706fd0066002842108620b4c0fc8571004619dc3cd826b098e096c0f680190c8606541f5872506ca126c09a80e50dc21b041d8861c803305243748389004a3c0400c425b85a61a1a0fcc42703f101be16981eb00de197c12c41f98f5207e43e183e882df15c416981eb053a01bc12d865f078a150c17b85a702dd1f0e0028eaf0f53088c00280230f6a10c43d447b585a615c40c281ef0f691ea63d487748f7b240423c88ea8f6b09645c282968f531ea4002857105a6008c01781cf0f691ea6210800503f21ea41adc2d3014a162c10b826b06b609641d8834102861ba23d4c023000a07e4169813f0f5206343e18f5f04c60a3c0b987bd13d51f0e01187c300ca1c923e1c00505a609823d4c1f9027e0cf21b4c07d06d107e621881f88d0f15c46ee40778d0a01da0fcc00503f21b54343417785a615c40bb806e8d0f07e43d484270d0d00be017825882ef2e140f581768d0f0014169857105a207ac34382f68f7b15ec7178e0f1a9d1ece0a687b28f531ea400281f9084e019475b81cf00461ed62f78e2f1aaa3bac0aa8d4e8f5300140fc82d319bd096e017825a8f4b0b4c2b8829d0532077c749479b8022077c761414986760cf41358149014907e60fc871180462e0a181c3eb096507e61b08223000a0c0c36c81f914510c0e002802304460c0c03b468b83ee32ba181c3b7080e0c0c0f282f28083010412f468197a2203a200c5b30bb617646c0892f1bfa256203bc0230e21001600280770ada100465a868b03d226dc00e86808f231d0c23e89368ca3191c3284401800a01dc2b6842704460d9c191c01d0801001619180050f210a86150854d00e50c8e03b8bd10645029e6ff80a707a11d8e2a6805080ef10b403b4323800a1dd203bc76300ee1e6c2b683970646243c168479b800a1d8c03b877510fa1e460118317065233ea3bac0230ee91d8e03b87631d9a0e5c2e480230bde203c76d88ee8ec7008c00287118bde1d8a03bc71100ee001401187910e66229c6a7479185ea18f41798039059e07845d8863f029e097c03281028eeb38bc2a68733862e0c7c463471180ee))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac24c82f303e207cc0f581e10ba619cc30f84d68dc7067c3bc46df8e9635cc3a346dd910a0b1c4b546d796e62d642b18b788d73271c65d8970824f03247224119824e2c9408c8ada824f04740938abc8d43032434ec7530e9a0b9c064817f0e461d4c65d878a82431a74090811715791a76584811915911a663c083170e891a3604f809305b91a265938117167d1a1e4c986d104bd1a0635f89e28cff06044e489ff1c0e269a33bc383134919866b986bf0cc119ce1ed80208cdb332428b8d3319260e0c4e1466193de11e44e146499ad212c21c2c3b117421d842a240198b1e0e142f38019054d14f612f853d07a118ee3c389c508f627c2312c38313910fa61f4855087e3188c1f8868c8bdb0ec41bc85ed0b95187645c8a0513020d2c4b5456b986e11c22aec2f303ca29da20dc5d3083600d22a8cd99146a008229dc5010e2914de5a1811716510fc61ef80a485ff171c1bf42fb87e21b7a026c04d05fe0bec592404d962a2d42025c04b0099136600e80130205132661782f6807b0a2c6e0403b807600f417b44ad8a0e14240dd4487814619b221cc0c30869022e1db85e708e20bcc17a84490115106e29b830a87cf13ec15b435b89120452117c2a90bed05ae75585eb03960d04108816b0b1e20fa064c3e701920c5c117835a819308bc18b83e712b600141938831006603244b0435b864e318c4184311862e08bc1ad84d9035600141f38ced064e11dc188883086b70c5c11784d906b6353c19384ad10610d6e18b822f12a613644a48bc1127a11e41ad896712b60f9c3128ede86b708bc18b835b084e24c21adc317045e001426c835b178224f44a9825312b60f9c256868087cf08bc6a7435b845e0c5c4a4422f845e106c1ad800518c60f9c5c0441b845e00142f7867507cf175c1b0c57f0f721afa117c42d045d0d6e1ad83170bde0d84528803312b213fc2c18567197a098c1a1833b00a50d86002853b06b70d6c2f78d55045e00141b084251dd50d867a38e2e86b713645df861c845f0d6c18b822f07ce0d8420d847909920c9c415441b86c20d6c11783e7062e001419385f70b66176422b80d518da21bc417436189b20d6c11783e7062e0d84002856b064e15442fb43e7845e001420d853b07cd106e117855d06b508be1ad80050bde08bc21c8403083635542fb82d90bb20e04399850115b910e6117831709b200142f78e2f0806265c6aa8cf1176e0e042ec873319a210e2200c38119a108be1ad831709b210041178438880338bc1ad831709b200146788381090e10e21adc35b062e10040bb841b0ad717bc1938c6307a9154618b882700663602200c4d906b60e5c400435b800a15ac32483e71992073c700856b062e001431d864907ce0d6c19384010aa224a423c892a8aa33d1c3e089370f3221ea1f3c317000a17bc52883e7006633dc4ac435b8ad6001418b8649064e13642f78cc9039e0bdc06a840107aa00cc2a8869d1e2e0d6a200c317000a17dc20082a90066209a324c4d9177e15aa31dc56b17a213621f3c3e7127115ae002856b0c3b13640028e2f19e2176e1c088008ad717bc2018eeb1c5e094c6aa436181ee0d822aec4d903bb03dc0ee455b8a2216dc22c4487890e10f4324455785a619ca20dc5ef080611e46aa439d9b261b746ac41f983f2239a1b0c39d08360d843308d228aa3019475b417184d205c40f282f689b313642a885ef0e4a318c4774551862e0ca400287450e4a14ee7068cc88a1f1cac23c872e82df06140b740e981f603a435145058ef6040a26cc3171d6513260f98efa892f0ab4114446b8ada2e72128c7e504a1107e18a878288371a642828d1c88270ab43ca43e98b8a29e21edc4bd0cfd063e061818e86c311044d442d988f22222168c5d30a750a8e2e886b8853f111428742798c76278213ac7331d9d0206040856b188109be6f286f903421fc2128c6f30f61091e3f384790fb508964b7847d0e9d088e1c383da8443044403284a107620e1c1e8421386fe171c2a241bf853a0a6c165827883630b641f080a10216104a059c2cb04b1021e01d83a480673abc6318def006610b400281b10166021c1db83db048e179c1db8d3b092203cc2c78ccc836321f404340d982e21b0a043c087085a00ca043c0d9010e00140bb847701de0c5c7598197832e33c2043c08702ef0014676408788ee021a019cdef0066156c0df8033000a05dc1db80770dc60f6c27c8425070214442f881b082ef084c01982211c1a05da110c31706b5084e43e81bf9bde00cc2b24177800a0a7c00285131bad048e22286bc806737bc01940778762141c36b403380ee2f440198123062e00142f78a3f19d9048e01980d9091205da03bc00500ee019409184a1085e107c2d182c104be085c0d380a480ef048c2128123006600142f7807708ee06440bbc5e7076e107c0bb4191862e28fa091c033000a03640598491076e179c091841d02ef344467340b38bae02cc2fb412380ca12441db83d1076a29a42d182a705820e940f88cde81b3001418b83e919d902ce18b836080ef17dc2d885b30bb601dc71282b708ae1cf406c87be80ef176c2d989390e8a09443e3403380661e9c17a82f301d61962019c03305e60bd40f0839f076218f40c88217024500ce43e807700661b0c13485c70b92110c22080ff00421964059403382e2) (q (ReplayFast.packedGroup 6 0x31402042218a0e0bfc29f42138b8e17141bf40db86220ffc722835116d23abc00b8d730c39018e01d837d01b63674109806307be10d2109c409196606461da804081b7014401d811100a70dbc672837d0a8636e429f82f317a2129c013824f0a7900ee02885f10076106400f8ca90322014c32e8c570bc2165c1e380da832300ec1d8858c80a7174c110403b80a200ec029856f0b4e151a04bc97b12be0644456408b88b6114422a405380a6163404580510c3600ea045c0510be2007c00985070e6e0dfa029c03b00a20f742f8403b8af6014c01d8c570bc60834111403b80a6318c045805119ca025c01d83a518460dc42c685d30bc2192a09ac3c91791025e17982f503e2039c04b82b10b8e29ac2a2858c812f1b042c6405380a22f4475780970796025c028813500a6022c67282f3004e084c0968d111d1617c2109c46b19ca17c41a88213062239145b68b6716ee2d4429780168427141c10942b186fe17c204bc051026a33942e983d1007605e412f8261057607cc02083a50a722e82029c135012e0f2c029417f85620b7204bc0510ba60f4404b817f0a722e842f84053881e014a09aceaf08ee15ec0288ce505ea0c4406a8e450c2616cc2da84570269088e2ea8612835f10840bc8f250b2d025e04b82bb01b5025e2ca80970081022e02885f119fe174c04581af0baa1c6a0d7c5d319fe01442f8808b0bce16342d385a51a19022e009801f1125014e21a806307a10146045842500a6174c028812b035e30dc1bb839d01163abc31e809f08da12f423484ae835f022c212822280bf017c0d7813884470e74045805300a204ac757822308ba11b625e844b095e136c051863c88bb014c75786728447022c028822302550e76045805107ba04aa045c051011612840328c631d5e174c21685791a2d05fe2a1817904bd022e0288eaf0116014409585d302fe08861d783770bd905fe0bf805100ca014c095801f1d5e088431f825f059e18f2110c05302fe3abc11087110a8508862c5863c82ff014c75783b50c79014e7578052814f3d2c14b4053814e10b402940a780a605fc02880a700a6294c11040a798c6029a0f5c97b13fe38f44fc417f87ae044606483ff1c8a2b5c08840a7814e014402985d30af2019468b40a780a21284029c05100a6022e03287d5094a197438a813901861b3203bc261092e0972029c05105e607840f881eb00a60bcc0f981f103c201440458697019239140bf8065039e01dc1ce82fb0af6029c4f084fb0b06145433b89c6814f112c00e83b10a86029c12789eb13690e761d783d1070232ac45b880507da269203bc0c91c8a18746a0811100ee0fe4340411181920ffc6e7896481170bcc0f98053019239140bf81f1039e014423b849105f6278c2bf8cab0b0618743d08111076207840f8873705f60fe42bd86150a86133412782f513d60354258813d011616ec22b89b282ff25ec4af89fd05ce05fa12acd410f4107ae1ed869683230d2c4fe417f92f632ec45641358d72226a045c33112ee35643e84053977e014622e805105e60bd475781f10c75014609a83d71d5e04d4216813508ba07ac0e781f300a2014c34e81910aca3b7c34c405382fe122404580530f1a35cc3c34053862e1b7a028c1eb03e6014422e81cf00a60d441ce811904aa009c23684c9862a28fa236c351009a2d7419486dc873b11740f58051039e07cc029839d0652009c1e382fb0af6150c20fc9e51ae627821cec1eb039e07cc028845d026a014c1a884f102410bee1fc861280a7014c72282fb069228fa17dcedf12e5014622e81eb03e6073c09a848901160144244808b06a2122408c846d09121caa028c05300a216ac64942a18f161d4c3c68b5b0e4507ae22e84c900ba04d4130825d0d1a0ab41d4413588ba0bcc0f581f114660bd4179813502fe07ac15085fd03e2117408184d90b3a033c1ce8c570baa386417d439d82fe0e7436f874f0e3e0d2c20f8d190f110e765d38bbd08ee181406780d502fe3be42668bc50e860e7437a413585e607c40f5845d14661a2415082f308ba0bd41a881b3026a1974350872485f712c417d84b68d4317f4106413583e607c40818bb9019e16742fe81eb03c209dc1a881cf0366174c2c688930baa1a84090806304aa009c15f8135099a1a8430a4135826a1aec25b46a180a6014427d85130a9625ca344c2a10bfa0bcc0f881eb08ba2e9c17a859d17620d440d9820d0e490a8617981f103d6117451982a08c7716745d842a185e607ac15086a088db133448942a18df20bcc1a881f308ba06cc379812104aa1a243998b3d025a0a8431d85dd078a3864236473386a206cc3798725879e048237cc2f303d61a8417983510366117437c808b009e04b412a8b3c8df30bcc22e84a7076e179c37c80270e491cae1e2846c8e4b150c2a2857b0b92300406484cd1c8a185a38ac09f0d1a010237cc1b306a2049c09046f38652391222ec2f303c207c422e80d986ca0362339c09f0c791176179845d0de516ae02987631c8911761e786f905ea117417981e10ce607ac2e985ab04be18fc388c2170c791be61e782f3093207ac1a881b301921a8472281208ce719cc17986f383c20bd41cf83890dcd19ce17a845d0932187c24182f303e607ac0f085d30ce618341cf85790c7a027c05184db07ba02d2339c2f508ba) (ReplayFast.packedGroup 6 0x15e4783861f0bca1264028405b85e607c40f080d8802f016c33f80171a82276a02dc247133a1ff414388ac803300540268019088a047402d84bb1456066a02dc015009a006417a85d3088a17ac14f8d0901dd013600a85e51a9a2f3460f86050932023417a830b0612033c0954019802a3abc01982f501aa016c3058605097612e463182f3039e078409889db048e0e0402683d300320194333807f042606bc0a0830a80ff019479086050c160eb42cb814113d60f0c18283a7027100660198c6305e6073c00c812d0232037a02dc2f50ba6016c17981e103e607c40d0405b80663abc17a85c70b8a016c1e980ef06de377c02682f3039e171417a85c700b603bc1b78ddf0026007c1ba83d30baa00cc75780d5177e036403f81b3018e04640f589db1676184c4f085291925013602689e1137e271c40289a51bee22da077c05b07c237ec050810b096101fe0778bcf013e01fa0f5cd8503d60d1c72b8be883431cdc0d08892809b27f44fc804d0d49047608e801484f30e5c1a941eb868e25fa098c1eb0262091a13bc625134d091e28a85b709f611644e24131802e350450289a702aa2722026c04d13f9037e27389d2818f1c8c3ac86ff0f321de2019ceaf006501ce2c7846e8067318c0198072812f032c2ce40899ade12ba039c015012e01cc17981e101fa05ec0de407981fe031c1cf4073812e109c00a807319ca025c5df842d02420bd4044802300f206cc1378af106521c8203cc02305e6073c6648c930f0611fc4f74073802a09e417981cf0046025c06f842d00f2091c03940df83c2174c5ec81cb042a009c5fb813101be09da13cc01500460bcc0e78279085a025a13cc5d70bee387c6648c9313b901e62fb85b10bb2144c03c42778bd6174c5298bd91d2e083c2c7802106f211d2139c12d0bed066e17a85eb011a09cc5ec8e97078611d20aec4770bed050612785ae82570854077cbf31d2e12c204bc033002a04ac04b814105e60bd40f0839f087a17ac23b85d30ad5025e17981f103c2073c0a0815d002a04ac011836505ea025c23b8c8d01de144c27d86a70df5014607580ff0ba600845d0805082bb0054095814108ee161a095c033028200542e9812b02ba17ac0cd82f305ea2ec43d781f10a0a04fc1a683a900f5066e00a802302560bcc0e7819b048f332428984fb06521e0a0b0ce9717b1057670682768257050423b80150ba6294c179812b03c21cdc0ae85eb186e3a920aec01504f20bcc0f080fd14a62f4417a8737176204f406a81cf025605040118247084a175c33689d913161fa40ae816106ba01d435f88a8848f175c17981cf13a2091c33083dd097a0d0c2578bc310e909e617981e1039e005408e8bd114a6050423b873704f219641ed824706561abc6ff8e2a84f311dc52742778bde1d542818d4104f1091e70f824713a200c41638d4105120efc4c14273819e341c5ec8a2b1d2d08962f782250a0638f413c41bd90ea0854182419b80f2066c42941a19ab6016a0cdce3d0b022bb4443414182420052092c58115d904860118cec823b2f640e58445042a3a5c63c4119833606843fa4111900a35644f940fd813e09cc7af40db98be028e19d8f5f06ad025e1c4839e80ff042c695406f8dc61bfa031c4891999014e07f80d880a303fc183404d92f6099445640198f161d643c081550ec9005600a842d00a20064020ceaf074100ee29b811d024a2c4200cc01507ae044402880190be23abc31e82171936028c7798c88803301442f883b1002a01fc02883111c8a0bcc7578e7d05ea03f400c8c6317a20d4401d80410a860a840138118808315ec7538041042e0ea2020c35100a61324026894c80773abc02882f30076006400a807f17a2318c1888e451cfa0d442e98041004e150c2bd8e4505f5014e3c587530f0227b43914041898a097c10b8a69054204840d284f30cd2135a01dc24f0a8632740bf401980a20bcc17a81e103e2039c2f883b900310056028873100a217c4020806f0082018c028803b19ca10c417f8053084e197462b85fd08ee12942e385d50bc20bcc0de81cf002a025c3f189d5197a275a04bc0970b06263a04bc99f111a25b41a5892e802b007c13b83510c2a133471f801507be06dc05282d7057e009c090875a80c70e2c235405380a20d4401d8041003e09dc17f8053062210c404b806307020dbc1b683870c56050472b80db09f6144428a852916d62d5c57a8563050222da0a0c35116f62dc41b5852d0c25018e028803b00820c44672835105fe007c13b8053084e0d4404b81411cae018c06d84fb054e0e0c7068514854f24cc448834b134905065b48ad70f41014e1888ce5054e0ec4029854305e62f44013812d094e05021b5c0db12f9050608c86d70f15036e4598a0106962592031c9c70b062712020c03b0082014417f806301b60f742258c49028238fa06dc31106a20ebc2fe80da85ff014418886a11c8905060a08d6e81b70ffc5b883e307ba0dac5ba4063808200ec0288507070e0ec41108d9d00a50106757806301b60f1438a83b50cf20102158c1cf0a25036e1d880639d5e018c06d80c58796031206dc06306e60144188803b1b3a36e429f8e451d5e1754340861c80c70144672806300760bcc0f9822101b60ac41098bc88563018c757803b04420f3c06242238a5614a45a740c5876a))) (q (q (ReplayFast.packedGroup 6 0xc7c216819b11da23c471e88ce83370f9c47c4195863e0c5c460417f89f608b4649417b822a19120adc21919e504fe27c8a62825f174463f86e7115e0e043ef8e42821f00440874047802a3a02021c043008d04560e4898c81fb03f45f840ff9022378a074c86d10d2094c43540d7920e094c47840bd91be0e0c47640938ba210f42f5815a806300c40bd80678062032417985ef0126019c3814093806236dc17980c900ce1e8c0dc8bd880cf36dc77b82191146097405e817e80c3123408a403180c200c403380e90a41024618f8c5a80cf0e5c030c06700c203246d4809080cf05dc030803101920bcc033811f0eae1f5c23e8093063e124c38c8a190b821c9a049c20f06b601ea033c17708ee01840648067012207ac032805704b5024617985cf0f4617ac0d8852080cf1f5c030c0c905e617bc030809308ee019c3818f0d0b92083c6888d0717b20ecc1e0819511a20982033c03100c215d406482f300ce024405b88e081270e041798005027e00c4030857501920bcc0028067012202dc0e5821a812315d40328f0d03ce172404881bf06ce23ec74340918b923a2409740678aea37b474785c90b8a191c743830b0286197c465809080c30e0401880c905e600141c5839b01fe01840bb84770126019c0f8811e812717bc6ec82d91b2d019e0f580d680c30bcc030817707160e6c07f80930bde03243818477006208942f581f3041214640cd8066812717cc23b803105e603240d580d701261e8a06bc06514fa232412e409390820782030c17700620324179809300c20d6c107406188ee13141cd82f30356035c32386a3046e018467587a2843706842fb4061894206ac0e5813909a6086c0308cfc81ff0e6c0188ded1d1e171407f4213863e23b209fc213023d03fe2e7832301fd024e2628093034a04fc3158172846f06ac2628ee909ed02de05b8090825f15d41b3839b0c8e1a8c05b855481af050c0708b8f01a500c6018812f02ed00c601882f301ae08dc3d18f0d09f236a41cd8575014e098c18f84931b36159a11bc2f300621b5406b87a284630ecc4fd40d785e6032401880d7000a33b42f9857503c211dc0f942139b4617da06bce8f0daa39e2018c0d700620bcc0bb820f863e279a06bc03105e6001408f820f03e217dc11785d901ad083e064817708ee04520f9c3670a3e112468386711d4107c623c847d1e2506862ec87ea80630bcc064800503e6083c0bb85d703e200c44e8831f058e068424941f185e607c2107c1f301920bcc0028ded1d1e083c2eb85f70f4611dc0328cdf02723a843be85a8841f17142e48491175228dc73c883f145608dc66f41f385e6128421681f30f4601940f5813883e705dc17980c9085a17cc0f8ca3703c207ae0328cdf04ba0ab427a41e18bde12ac5ec83430462184c1908d9a837b0c9c0c940678b9e019c32340e98b9203a423241b99b7a0edc77e8452836317240ad41af8b2631fc373836f036106862bf859e833708445e5417b8aea34520b8c39b07161a420a0c40f182d04c624d8462825f11dc13c40b79982086c05b412b864e1c3a08ec01502150446146812e821b1cdc168410b9d020bca07fc6a3112503f600a85d3185503be00a85d3021a396a06fc0df0aa6269c03a88b881bf268c03a88b281971e5c41d80751019031e07180f30041025e42289c10ab22722020c04113f90236189896480a705c4029801f05e607940dd408983d2013202dc84708fe1c2a026c6a30ca10106500854f10c5005e2a98802802b005c6f78014806726ec1c18994803303fc22f40178032005c2f18bc90032123c00bc019009a00542f282f303e207847578017012e03f425e80330e6e0102026c019002e013400a82f505e603e40f0809d0119013602680188067318c2e981e103e21cdc28585ca8033005c00c8eaf066e005417981f103c2174c019820f05ea163c2f58c63002e142c61b80cb185a1362020c3dd011100ce02d80191d5e005c19b80330032318c75782f3039e0bd406a8bb1027a025c4ed87ef1ab227d46a089f08033005c213801905e607840208017006629dc1ee8e5d099a0ffc48d4097884a005a020c017003200cc75782f518c60bcc07c81cf03c20104215808d8be2132c39b83dd1c7e2b3c6b7404187fe01044c088b913fe27b4502404187fe02340208d411c1e2802020c041068e1bf46b98265140102364bd88ad037227f200cc05b002a174c04685eb00320bd417981f303e2047428240198032023601982f3039e07cc1ff80411c6e3d5202dc427002d01064be897b1a82260200ccc2d002f005c0208017002a3abc17a80f90032179418582151a9a1814641830917e62fdc0b94019802a005c17981e1039e0bd407c80d518c633940198019026210c402d407f8b1e0ebc238405b8bd61a541f882150615006600b803305e6078417a80f90e6e12fc4f089e304ce10ea00bc5d300320bcc17a8eaf03c207cc0f88737002a005c2f5820f1762142c61b805b012d005e00a801905ea03541798eaf00662ec409e807f002e322c08888a713c1005e02d807f00320bcc7578bb103e20bd42ce801501aa07cc0e78033196e0ffc00b8e37180901fe00c82f300b600547578bb103e20bd42ce8a8503c20194343833b069a0ea202dc0191d5e005454281bd00b605ec25d82f31d5e00540f981e105ea) (ReplayFast.packedGroup 6 0x17ac38e800480a301b406b8051084a175c00a81bd004617da06bc06d03ba014205ec31f042621ac09287dc80db01b40288023084a0734676406d80a2109c3d1802f00a2008c24d8065071a2f5c1088ee1085230e412b81cf037d0146017802300a201b405e842d002a0c9c4058b87109d02f6017805100da1e8c06b80bd085a01947a9842f08260b7206bc0510f4601b401781ab0942019409d8a7d01da033c216831f0459033e03285e904321b047a981790a8101b601181d1002a2f440de81f080a7366c2494051977e072424f8004805f00bc2128050805f0144029842d005e0bcc0678051039e005403683270da635043bf4053819e00bc00a80d7005e033c2eb805305e6073c00a80230bee1db4194832702aa1c22067c051084a008c01782f505e60fd4071805300a2073c01c85d3094219b42f486c10709014e0288053005d01e62f4838480a30684017801500f215dc30582f303ca073c17a80cf045e11dc02d85eb00a101e601785ef00f2339406784271309033e01781a10bae0bcc0e78015004604ac2fb817b037901e601781a10bae005401180cf00f206a40bd810a80f30bcc0f282f50046057403c40cf805e06842eb82f3039e0bd401c8015004607ac081812b0bee033c23b8ccd037907ae0d0802f002a0bcc0f281cf05ea08bc0dd805a835317bc13941a1805e005417a80f700460bcc0f2823701c600e42e980470b1e1af20b2cc2d00090176102821d039500fe1d9840d08a500be2f7802f0e06017401f8165091229ba0b2c02f0eae00fc216888b030d00fe02e85ef005e1c0c211802f012200fc08f80fb88f2048201fc02f0eae01742f787030906059407d803f05a607cc108865482cb017461684fb0046090a02ec02f00ba083c090405d8bde00bc381805d0bd208240b28495034200fc0f941a182ca054c27e824480bb00bc011805d041e33b202ec02f0eae06840b284950bde00bc381803f03e608440ef820902a6160c02e41a182ca13ec1224165805e02de0f58120805f02dc539802e816f1e8c6f7802f82ca10b401781a909f605940d08e81004617bc1338bc1016e376415b80fe84cf1094002402f82ca0684420802e848b008c2128243856200120d0c7a302ca1a0c0d0422787520854165825e83530c7c193881a83431e8c017c02f084a0592017c00503da077c0b280bd098200ba0b2c0230342089c5e0816503f2109c113802303422f040b281f91d0202de2bb80b7039505960d0822703520da4755816500ad06a60d08227035228ac20e868f00ad06a60d08227178206a2113c1a1044e090c21382270342090c6168577146e3a0416f877d0cfa02dc14e8d1f031a137a121ce810009089e12281a1044e090c12d40b3842a02ca121c1a1044e124451b8eab039628ac121425b883a28dc129c24719bd090e10885eb03da090a123c5a917b109160d08227004600140e781df03da3b742f58477146e3aac515824388e601ca113cc2d000a077c25d822683e300140e78edc83a3073409041a183a20684011821a83a3127c0f881d080db12241db82f303ca174c0fb806c814b20fc052412b81ae0c9c09541bb89060bcc01c85d314ea06ea02dc32700b508de2eb81bd0bed05ee17981e503ee0bd42c7802302f63332118c3b70bd218c2117c0231db907e62f780ff1b2e094c6ec416182c236520d4c015035221040c3888b0ead06a600a80230bde07e40b5ceab00ae03b40b2c165034606a451585eb02d6029441f8355048908b6112888b11f1089618f88fc843707342fb40bd802a00140e780230a26145c27d831f017907e608f800904a602420e6c31f03f103ee24f8015030e1d5c00a81530afa090a02ec5c5039a098c707403f80fa07b402e839901f600fa104c211061507ce363869e83e30e4c400402f86ca00ba0f5c31f18a9074600281c9839e008c0dfccc902a506e636182690b8e110c22080fb11920c2a0c9c193064207e20cdc50f08fa11fc474417b88ee33b20bbcb6f0a622d4a097c3d303a104ae289851709f60e0c421405f803a28d2002c12b002a001402f8031064e2122095c00500be00c418c40e98b021ee46b9400585e60012030c3290255001618f80c9000a017c0188493064e3d1440c8c730846133421d8a48800b017c018800500c20c7c07440618192017c01880611e8903a63de8cec80bf0bcc02f40d786520c9c383405f80be035c18f88d881af032402f85ef001205ec02f80c90bde00244088eab01aa035c011831f11ae236c23c822e81af017c2f7800910220324011815b085a0c7c46f88e30b021ee45ed405f85e604bc02f80c900460c7c06b80e90f46056c47c85db14b503a647a825311cd035e193831f025e017c064817701ae118451c809281af0324097817b025e032402f805708463aac06a819902ee0c7c01186b507ce222c3d680d702c6337c03a82d301d104be179805f0192008c676847703360c7c62a85eb025d066e2f7813f0e05017e17980c900be065e0118ced08ee0c7c0cb849280bf032401181c903d606e40ad805f063e066c473405f804633b423b8bd900be0d0c5e984cd037d07ae2f78dd91e8e12aa0dcc0c9004607240ad80c9004606e40e4c11f1e8e054a0dfc2310eb9045608a8480827f008c676820f023e0f9c15b813f0ead06e60dc81cb17b20ae45fb8a368373)) (q (ReplayFast.packedGroup 6 0x10b401a800900a200942868c9702b501a62bf849280a300bc2168051023e00bc01280350a1a3bd426a8e6880a300bc0048025006a01c4723805100d101c6017811f004a00d408a8e6880d3109407f402f801200d408f8069005e0094410854f122e29cc47f405d86860c22017c035004a0174017813f025e12aa017c025006a0174034811f0012143409f85eb01020c6c41b834700e215c41fe826314e63a045ec82970cca0b340174071806a0094004883705ca0d1c3178cbb0955017602e813f0bd62f646d0834d004a00d408f850d00d2131c040405d863614340128035023e01a409f8081001237a46cb80710ae220dc0cf82e5068e0cbc1b182630582246414b809300220172038c31b00e1024e0498a3705be0712038c0710f2d02065398ef480e3203441b824110c501a60388025006a01a40c0811f001206245e084ab09fa332467881cf0702020479e4189801200d403488fe80e3009401a800900d220846cb87bb033e23fc5ec83430956332411e836280d3060408f806900e104be25f8147068204bc6124069804a00d425584fd001239a45e08e4700d20144664838101fe073c040413f804a00d47344071804a00d409f81810ae2365c0048de9031212ac66481cf05de35646d5819f027a01c419e8e170539062601280351b2e00246f4813f030215c42558cc9039e075c17782eb106e36ac1fb832e8303009401a80090312208443b81d5030106260048025006a32e466484aa83033324249413f827e0094004803502b738ec2d1891c827f009401a80091bb6157c255411f806a00943814035996e00d2028c38300d100d609f85e500a2223c01282f303ca17f408f8c57030200d42ac83250edd00d62f282f303ee0bd42e6815b006a13e415841818bca315c09f82f501aa223c5e485fd08ee06020adc5e518ae0bd42e6815a8303009441e83090686213c426857f0552184a0adc6090aba172c185837b06e20ec410f8a690441012e17981b30616009c025413f82b604fc2fe817a82ff15642ee858102fd04fe09f815b863600942fe815a82f70c94396415b863a1c2a028ccb70bca00942868051111e315c0ad816510b905e61858bdf0611059617982f501f2306c185415b804a143410082db143a17f40ad815d8e160c7440a415b82b615641628b4882b70c9418d871882930524192831b0e5d0526386831d102d01460e7802505e6014418e8325039e0bcc09fc0250bfa205209dc60f023f0c2473b830a80a3014438081d70e3102de0b38298804b02dc2fe80b7191600540128def023d009605b8c8b004a1dbc0128def0c9a1daa08fc11f0c9a04ae18e88fc823f0c7447c410b863a241a080c7ed120502de0048025016e040400a80fd114e03d2080c009002a009451280b701fa177407a85831ea903f63c3831d122d02de10c80b70b12062405b40f59baa124a05bc025002a0024052c771063a23fa042c8d104bd00fe391831d10ed009601f8025002a01942508def14e2069c216822702be128400480a5010a03d471b80b70706109433d40b79ba203f406a844f05da037409d8cdd0356200a042c425014a02dc042838304ee049444840a5938a272447980a5113503f67138df0816f1e8405b40f5923a152c48b40b794b6245c034c51705de156a01fc025002a00fc0b68eab00ae124403f877d048e337c13884eb1a0d00fe01f8c8b004a00240348def136602dc1698cdf039e30d44f040698012009401f8015191603d4034810101fa23fa080cc8b0706109c004899081fb278427d8e270a2901a60048025007e322c07a815b039e01a405bc38300e7109c4c840699956278a01fccb7007e0094034816d00ae01fc3be8247016e05b403f8eab0922015c2f58cdf03da13ac03940b7802a05b403f84910a1a207c12d40699bde02dc03440a583b23502034c00913c900fe0128cb700d200fc00480a481eb00244d94069996e00946f78069007e02da067c77d087102de326800913c101a60048cb7002a01a40c0803f80ae00fc21c4069819e01a405b40cf923a37444e440b7938a374448b40a593220e0c4d94025814a019401281df1479029624e80090ea203540528065002a00944008211070209740e785150b7213ec1788916814b039407a80ce810b021452d88b2810b194c798405183b23842017c623088a0292004c0510012005417981cf00460ca41938cc90e250026028850d005e021405b80fd0202008c212811f0bde001400481cf0706145a080c9871996040400d820702c903f60288121032e083a05bc051010a02dc2f78703027e109400440b780a202142f787030046048423b81b907120e041cc866b041217a452d8756810b014405b802f010a17ac011831f04a2042c18f83290e3217bc274850d0ba210f46168005001201d40b180fd01aa0e640a440b780a2008c18f810b016e0212085c19b19d902de01186b3070233c40a94085816e0146028802f0a1a021407dc1cb01af0054310408581ae109404285ef1b2e1434017805100da021407d8dd8810b0144538850d005e014403680d70046072c10c8427063e33b435a888b010901fe2f58eab09220384076807f0041035e286802f00a201b401180d703f2175c21684d503c1035e017850d00a2008c06b8005039e3b7423b82a5113a072a06bc16b00a101b66168bc1177e) (ReplayFast.packedGroup 6 0x3c04e80650942069c1d483ff042a097c16085a0806b0d7456f400f800a02740524005800a00d400787030012288c3d18037892200dc3168066806b00140078009006a1c0c50f84910c5a00ec6db8e8f1cf100ee0078005006a1c0c0888a210b4229cc1ff4037872a21bc2b985cf0bd612440d8862d0a4500d60078e6b000b00dc01a8005007602440b68bd90862012a002c035006e001401d8041012100d601b8023000a00d42b68627007617ac6f7843117b20c2c025820b0eae14cc0a9403b806e001401f8def0bae008c10d832903fe1cb201ac0370bae00d400280231bde2edc0ed80bc806b00dc0028def0bae008c01d8035043500ee01d8186807f0c7c01b403b8bae33b45db888b135a07fc3534005806e00247a2803b02da01b4248807f103e096c002403b80120c6201bc03b006e003c01f856d1bde189c2188bd906860114025c05700fe1bc2022c0fd197a03d201fc03b001e00244888de100ae05b4248807f103e1df4129403b801e37bc4f08027114e278a01bc03b001e00dc00489110172245c48e86e510ed00ee01b800f007602e401b800f007600fc020c05702da3aac03f82df09ea337c0fa858f09d631e201fc00f030600fc07e80f50b82229c512403b801227fc01d800914e6378201dc00913f237ac2c086330c2500de6f7800f13ca228437289e0806b126c0ff82790a9a14040f18534805f13fc2b3402793c225d473389e2801f32dc2f285cd001200bc50485fb0c06003c67480271a29003e004802f141217f42f285fb0c0618145e484771916052400785cd008a0c2c0bc8037131100be2fe8c8b001e01042f28bc908ee35343028603007617341b38045020200bc2c085dd006901160258199171e172c27c807b009e011402984930c22159c2ee8870809f013c095876e809f0c743b585810d621c7a025c4e3008b13340a240418bfa009600488f7063a1da2007c5e50b9a009400785fb0c0634546748027007717945c9400f801e00bc08085810bba179401ac05d0c2500be0858776801f17f4007802982ba0c6c0bd4027989602b2007c5fd001e17940128d4d06120d3c302860306ce11340a78648801f17f40128bcd08ee353430186270c0a17942e683670dee003c27184cd089a224c258814b1d423a7c763402580120094480831d0ee50096004826f0b0a2f32004c02f005200ec00482f309422f8410f8027034e0ea2004c029085a00d4004802f004a00a401d808105ea03dc0e784250a1a3bd428b851309f61e8201dc02f0ba600ec020804505ea039c07c8122808f306c5f04045808200ec014802f03020bd417981f703ca163c0314041807617a401780250a1a010417982f501ce03e40b281e5021901060148035004a00240228851027e002401a8041005e0bcc0e78025008e055407d40478ba60f6406a85590abd0116017818105e607dc01d8be1043a03640144041864a1d9201dc029006a00942868f1b023d00ae08882db00e100a601785d301260bd417981f703ca00ac2c7802907ea32840234029805e024c17981e503ee0bd4020805101fe00ec01a8009005e00ac04982f303ee174c0f280410a4e0bd42c785eb004a0be40d981030b3a2f845158027008a0934124817d009634bc20d80ef158e2aec5698ad9022e00a2025c3b702c101160d987170f2621543cb80451b2613341f44041805e0bcc0e7804b006a0094004850d0076013c08a8041108a0554213883a809f03ac664813e807700bc04982f303ca0bd40dd802b805e0bcc0e782f5009600d4004802b01ee278c4d9815500e500ae015802f01260bcc0f281f705ea00d42e9802500122f84013812f094e04b4428803b049a092456a82931566013c04c860900f1013e0d9859d1596013c56281570dfd00ee01a8009005e024c17a82f303ca00ac09784a7025a07dc01d805181ce043201dc1b3007601bc5a1402b806a0094004802b00a1047e012802f05e600d400481cf023e3324431411f839e047a07dc3250eb1024e017850d02b603ec017815b0ba6009428680930bd202041f7820305ea1bbc06b88a4812700d40048093004a00aa0adc093005e009428680810406056c2f5818105ea02640e0830a8303024c0408025005e143442e815b0bd6009428682a2822b153c08a402b90a2153c015415b804a14340048035005e21442a7802b0bd20c2c60d803905e9025e04b880c812700bc28680ff01f6024a09fc3250f15047e28984fb022b0c943c340eb9926217a04bc3250e45012e01780350ba60094004850d0c3e047c04b804b05e60bd401c80d501d6157408a8e351de904562e982f30bd615740e78ce51c6a16341ff8b97174209545be40eb8a1a306c0e540d590ca0c943c6409781f60fd41798447080e011a025c11f006a00bc01280090a1a012c77a83b701d60bd406a82f3007207942c782310206025c6ca8bd9199a13341a1847705521852075c025006a143408a804b823e17ac01a802f004a002417981cf00961c5c3c68e230f1500660758018823f024c01a80250012047a097c5e9095a119a08fc9e50ab2214208acef5005e0bd45f08e130101014601782f3039e00d4004805080e3163403840ff804a00bc1798009006a073c664878b064a218a049c035001202040e78cc913c50206179802e80e30ffc5b240518a2613ec4f0402f805e)))) (q (q (ReplayFast.packedGroup 6 0x1f3a052c005004a0a242138932814700140128cc912d102760898030806f00dc00287f3013a024c01b8e20813b024c01b8015013a0c4c386409d862a024a04cc005063a0c9445e80151049024e0188093000a0c7419285fd118200544144097890a1eda049c031000a17f43a040918a2e14440e78cda811f17bc018403787ae00c601b8030811b17bc044c0050ce9007e00f8013040d01f603e829881030414081803905e501fe1f9810880f315042a284191a9501ce0028be280e309b419b4063800a09d4031801510bd01b600286ca80cf09ac14c4063800a0232030c00514a100de00a803680bb00146aa405b8f9e03744a04057800a38ba029c005032a364447f4051881a1e12027c571052d012e05580a8808f00141a8404583f61ab2020c005101d00fe0028996807720541878828806f00144774031800a2eba015c005019100a60028274804f070c10380151a5900664b4857f04ca00a44998019004d00a64b482650afe159c70784ff12be21bc4b240279c1e257a00cc01912ae15fc13286cf04ca0f4c25c8c3b07f2159c30885b9099a0bf419a40198062221401387cf00ea1b1401b8019058a20d200cc031004e1f3c44286c507da0e041e9850d09ba006413289270052138401584cd0a3a14940f181f50e6e12dc0a786a2805300c401387cf110a1b1428683ed070200642b1847700521b9c4a04019850e073c00c4037850a158c2d04031806e00c43e78d6d08ee0c6c41a818503de259413c857d0052250201bc685119900c62ba83e306460d9c41a82c90b46154c485850112c9009e0188027119900c626e807b124e00c4442402b8c16255c01588cd09c2133401b87cf0d8a0f4c05a84af128210dc3af403784f601ec493803184ca39141fe402b802a37e441a402989ba11ec3a68065129a16641f185a1058209840c881f503c61cd2013c01517a223ba012c1d903aa233400a88348047076461a401992be1f5c6df896b1a7a259200bc2f517660812007c015038e028c15c833a8013028c157833a800b005c00780050012140433782f28013003c00285d3002e38d400481cb07ea035a004c00f000a174c00b8e350bd600540048025007e00c400c8039004607942ae85510836123c6884023800a005400b8031007e00e40234017801e0474002400f800a005c0078be10bd214042e9821d0556224a00bc005002a00dc00b87d5001d005e0048005002a21241928768801f005c0028015001e2f4419383290e15005e002800f17a20bcc17a80e7007200a40448005002a003c5e882f302f21794014868503d2044416d802b0b1a0ffc013801505e605e42f28a4710a208e45a6400f800a00540078031007e07f400b8023007602240718ced085a016a01dc005002e00542eb8023064e213c1b0884c802f012c002800f007e07f40e7803100821a1400a80170112038c0224017800a003c342803f0096247c0e78041002a0b6c088858d07fe01c4579803b0196037c00b4045812e214407d83250089012e0078005072a15cc00a853b0a39011637f82c3051101060078005006200542f28043196e04ea007c005002a003c01b403f85e6001201bc00910920c9c4ed403185ea0012007c00f000900a600a8009001e0096030885b064a1e02007c0150bca05e417940058052009425080050012057c007803f008200dc01840418aea17a46748d150a02079c1cd8a551216023c09b4031801e0094014815f006100fe5118a1e806f079c73c40318f4639aa012c005004a079c00280250aea173c01480310bd2140468a8ce9121629541e489aa8063003c73c800f005232dc0188037032639aa01bc00f005232dc0908e6a806300a401280050aea00c41cb8391026100a600787030bfa00a2018c5c907460d92012c00f0012288c012800f0012287a012c00f001232dc504400f804a10b4002802505a6003c01881ef1e1e36a413083cd07823442018c031004a322c007800902d626f2018c005004a1b54002802505a6322c0078009137a05b42488eab00ca337c0228aef17b210c402040258062003c1ad8024806300143d5800f004a122c0048a71137900960028025006200942f7800f001200dc0b68eab00ae38cc022819910ae00fa01bc02500123d12012c005001e00dc012857503de0d9c2488065017e337c0208ea2804b001400780370aea06140f7804b0bfa36a41b38183004a03d41cd84ff0afa0c8c6f980a6809700143d58036808b26341d786e0806f002401b800f1bde2f641a189f9141637ac64840378bfa003e0078005006e00c60f78030801f011400780051e1e0b4c0f782591196197c750834f0166131a022c00f191600244ed40319df600c2007c005006e06140f7800f0f5600c47878ea10686107a020c139026e063407081b4807f38b44e04037801e002401b400f996e003a01bc31913b500963ab80fc801f001401281ef006e003c01880a4806f001401285e5026a36a2007c0050f560092002c009001e00fc0208005006e288a002c005008229c401f4041800a10b40078023044a157c0a9403f800a10b400785ef0e0637bc3ab803f004604940c3403f863e3052007c00f000a00fc0af842d022228842d0857f095500fe0078005013a1c0a01dc8b9100e0a244d3400f801e0674002400f801e10b4002400f9bde001404e89e5000a) (q (ReplayFast.packedGroup 6 0x1a6034808c818f031c09940d181e6035a064c0050f3d018601880d9094200c40d58ccf0061015e030801500ad02f607780528003000444f40b980021b22057c0011b3102b600088388157000408340a980022e5a04cc0011d71024e0008924811700046344083800215a203bc00109dd017e000860c80b302b462940298082195a00dc0eb0155002606e82f1039e01946df801b00ed001e00380050ae20cec0048d050532109c63e878e800f15c41a082f7052e0a6c16a8169084e130a000c093000217342e980b8800700141ab4001800216fc2e18099015211c2000c0030002017c20b80290b7e18042e685d10c0e16bc50b842d08620f0c0648a15140e28440038a0d061a0164180825f07a9001e01480030c02181c00385ae8003017c20b802900061804303843107860ef42d780bd0192020c54a8a91149602bc045811b00022a0415d847306be297a064c2bd0f09022e125808a8107020c01440bd8052000c30386010b5e10c402f8a93149a2ab4057824b080a2a5c1af8a6508e6063c15d811300022a1a045c22b046608fc5448f3f14f5017e2df85c30132017c2374083884e02f202fc3c315d500a601480030b9a174c0498cdf007d0166001823b046a283a014c0c90052073c02c85d30b9e17342e883d108ee015c045805c80b3037c02080c90052284c0018a91015e016431a866300be00141e18a6104be2a6c0e08ca90bea2a842cd80fd01c500a62e785cd0ba603440448057005200ac2a5808281a3017c001825f077a085c534827e8193017c1c080d1005617342e985cf00ae022404980e91562152c064806281d317342e980930192038e2e683fe81ab00ac1ff40d18006097c15d81c1070217342e98005012608a4064ccd100a502f62e785cd0ba2174c02b805d07060292001c003013317342e980528007173401880030b86101a041c5cd0b1a0ffc5584003810602642e685d30056018c00180890b02163455840998b9a174c01580630006152c04440838b9e17342e98056800716fc30085d30006020c16782d7081a19e45754003800618e404c85cd017902662e680310b9a174c01f82cf0922026426340a98922024a04ccf2f0271024e2e6803080ff1a14026400d812201fc00640738c3215b42d6861907922e8a036c18d19010116022887300da15d406a840d0a3615244f58c85009901b6216804510e635ba026c04d007d01162ba806d0a3e3c3c0228073067a0cec36c80d11982363c0e3404580da0acc02280930c32178444a872881273c3c01f404580da0acc2ba851f03ce011436c817102860d0413580c9051e18140b9818d098d011603682b30c9e15d405483eb03ce01140028d051816019c3d98356808b0acc1c58575008a147a036c06d067a053c36c406d80da17241f580930c0a12ba049c5010a9217142ba85af05a6020a005c2df0efa002c6e481b48123024c00a809111f1024e020884a81230014187894680ff088c0bb4043802a0172020c313063608ac0208327003101060498041000a17f4252865d129501060208005008601fc04c873d0faa24bc0bf85530b0224b4576868510f101fe03f8091094a024a03fc0930faa0014164807f0b4502461ca8add0b8a2f22021c093000a01040218bbf0faa01fc07180e912b20e0c04840e3800a03a449d407f8ab2154c4ac40438082010c04984a505e62e8c5e481fd0c06171417a8bd10a3a038c1c5807e80830c6c0028041119a17f4460404184560102080c0751b5903fe060863681fb149c2b040fb9db600c207cc8070afe201207bc8e50f7601d443b40f5800a3202079c0150119039e5e8803081bf0c54089809280af015c06f891081cb2f040184021812e00c4010880081a70b4c01f402180420e2421e881d0d5a2f0424180e680432f042418c2d000a0ef419980e50042121c07940218712120c1de833301ca0084241833307122f0461680050dc209b46828c811435008621e881d178230b40028bff0c16029c5fd82b506b209b4069802081cb054424187b70712039407b86e9007d03ce5f28c95181618a414a406f823201ba077c015016103ae187809281cf10fc5eb81ae811f023c07385f90e15039e06b80050e0a2e94389408f811e1c5a06bc0d710ca17f442740e1800a28ba058c0050161037e0028d7e81b714243fb401b8036043a06cc00513310236046891c81af00145c040d58a02173c2ba81e701521542065c2630505032614581410b5d00de064890901961f5401b40cb8196241c48180051a32230a065c0c9121219742528036819317bc05fc0050805019e16680668147022417480150146219205ec065006102e6032803e816b06ac01840b38c8200144934025804a2212056c499093600c2055c08f0e7217f439640a99cfe147a02dc05b1199029600289ce81470c4c00c409d81ee00c204ac5cf1b8d020e2fd803e804b00944af405f8b9a174c01f404d83de061400285568033001404e874d119a017c4af8685106a006400288cd013a1d345e882f303fa07a434b87cf039e221406d82c3012a0a24041838f126500660028685110a249c17a82f301e6038c0f48019009a25aa02fc005119a174c41a809d0e9a028c44282f307ea1a2c0e7896909fa144c2a7806300be2532051c005106a028c4b5827d12d1028e00288350e9a028c12480a517a2) (ReplayFast.packedGroup 6 0x12f422584b080670054345810b07060d141318023039e393c0534025800a045200bc0050235000e0008003067a053419d826b098d000600280c901460004010802500ae13f41fc807680030014051802500ae032427e80010afe3c0c1318033000e379c35b8df501ba005c018805b06860cfc09e835d0d35016e56b861300c616cc1fc840108b100ce00a80770bbe01ca012c0250d0a001a012c2e9019200fc45380ee8013002403d805f0c1611142678c7080130024216802100660ba40028009004a016c0758117033e058c2138068805f032465e8062804b0c3c01940098012022c0194009800a00cc015802100660ba400480bf1bce0c3c02d8119005e1094018848d004900be04c808c804b0ba40528adf0332333a004cde709ba009417182e900ba00c401f80dd001100962cc82e900b60b1c0cf8d5906c604f41a1807f1b56024c1788281004a00ba049c2eb01960cfa004c2f1039e076402b80091df60292019c06b00fa00cc1f28094806701f405c8033002a015c0648093012e09f45d283b701e6036c3338030812f041406c8d3681270104068406f899a12ca019c42d00fa0bcc064807d00d6025c02b84fd004202e42f38015039e0fbc28a8381088a024c1db83d1084e11dc248803300de139a04bc0b91b6e140405783f280fb00dc266807c804732ac064402183b6120c21e8ccd0042008c0e78097013a0bda011c021012e015c03184fb087a14541c080fa8043028404b80630156001404b80150bba02b425d80970042015c45a8381004600aa056c0d31c3200da055c09701c9028604b803e8133044c0e980f2811b0bc402082e301e500be031802f0191022e1748088810704f40a3865b024101fe075811700b601a46d5407980020262017c0d5005d0046000801100f501ce02080f2802301cc000805f0af2051c262833d06821bb415a8011190605cc0d2843280e300040388015009101ce000833680e3000402081048087010c09c405f828e000402f85c90b8a020a02fc075097e000402f84b506822ec400086d104c6171c045851f00f201ca02fc07500fe12fc02f800100e212c425184ed02e60d0469f81ad0c520cf2038c07500fe000422583410dda01c41f0407f811612fc00080a109a212c462c85c9082210541a086eb17621bb413180ab0a3e01ca03ac07b0003051c00080b5000213140b9800106820a3c1798061000d01ce064805701aa383a000c073028e01d425f81470c3e017c19e84bf028e31f4136829102e605d4742818d0002316425a8c270896113403f400181920f4c4df80630bd200046fd83e1028a01fe72080ed175901d6001833c80e73544056402d821209f40974025839e00b40124069822601d40954037806e0382026c11f00d2373a01bc42d020600dc0cf8073024201fc046804101be034401b84bd07d612bc02684e681bf00dc0818007033e037c083408d820600dc00381070f3a049203fc13d00e604840818037033e001c083807f1a5612f408e84b3096210dc02683eb08ae02340ac8eb10d52319206fceb1000a034e1a4811e80fb323c03e407f800e04f409280f7025a11143e984b680e7001c1968005023e04cc1a2404d888a10fc6a4401b81be006a022c07300fd00f600a80d6800f03d4046804502420324003805709fa00f402685bd05ce01f201ec0f5011a0d1c09680d30ae2001c02b85b30b761854198832f099a04f41318563196234ac09281311c2a00f207ac59901c301a4069c0051b9e047a026c5df00f9001e0268185000d0136026806b8192229c031404d82420134046812d1c7a001403540c7809a015a035c16f00c50116063804500ae03242b8842700d604d408e8155039e382c01f40c780061a4a03ec005023d01de78182e10d7d01ae0358067024901ae17480a480cf00540074051861e0382027c073009901260158106808f0b941718114800f010407e4003826a000c2b88007008e034c14b4047884e001c0e780c9008a00f602b80a502aa0172003c0070007000c01e82f301a6000a007c0410215000e02380c904da098c001868500ae10c421089fb001e0124031804f0af6383a027cd5f0a860f141d880c70061011e064804500ae13f419c82b504c603242b3857b13d610c40288302802f0c3c0794003831a03d403b818d018606dc0da804700d6000c0948bd1008a15c415a8067009e01f40b38065002d01ae0c68077018606d402381b717a201142b8813b056a0ae40338ce3009e01f4035816704be005a09dc18d000501de2b88076827301040744135804202f208dc30f0229032600280c9023503be0c280628193010418780ef002a124a015c02b019103de01580f680b700ac02d40f9805603e2012c02b004902ce01580b280df00ac03740a38056028a00cc02b0031018e0158062826700ac702413180563cf2019c02b006504460158110825f00ac4f2412d805623fa095c02b1265049601588e4824700ac3ec41218056235208fc02b1199047601588f2823700ac4b441198056250208bc02b12ad04560158926822700ac442410f80561f42086c02b106d042e015883a821300ac4284107805621da082c02b1019040e01587ba81fb00ac41040f3805620d2077c02b10c503ae01587ce81d300ac422400987da0e0400440e3805625a42bf896a81b300ac45c857f116d))) (q (q (ReplayFast.packedGroup 5 0x81c0e08bd48047337c004400f8032003c00880210006005c2e286030a3a3c3c3ff80c4801b0d44106800c80031edc00040218cba000200ccbcd0001005e2ff8000802b1294000401197460002007cbc90001001602080050075002600d8007800a00042fe8001000e003c32e8bc90082005406b85d50d7e0022007c00100820054252808f062a20a2004c0411099001e0028015005200041a1833d05ea033400384a50932051c040400780020bcc17a803906860cec0e1833d019a001c32386a319462e8a003c00106860bcc19d8015039e071c3db80070096010400a883119922122003c0010f6e2e9c00a865d008200f4424854b0121000e5d380018002008405e40018006028c00180170032010c0008007019215fc6e78025002e0d1c3f086130c2e0f4c2da84cd075600dc09e8067097a12ca003c0c9000e15fc00880dd05d20014018805b007d001e064810f01f2048c1a38a030fc2185c09e84bd07a601ba000c009002a000c00080068013000c00480190046003a004c0010012032402b802d012d008e437806a8033010c064857f0032008c6e780248047000c06480010012008c35f800507f1008e06480030afe0004011801502221682011c01700fa000c0008017005600d40284019819215fc1a380410d7e1f8430b85b507a613341d5813d096e1114084801500a5005e0028003002e0ba404480190192380c0384019802e0ba402e8017008e00640938023061e01140894023824e000c00c8017061e008c09580610c3e02a2011c08b008203cc0188e3d00c6061402b838301c6008c177805a8033046c00bc00301ce0132001c019000601f425f812d000a047c64780830065000e00c801705ca0cb40018005024e011402440178006006400b80078012014a001c003002e006400382e5065e098c01f804f145a015c0e780228023001409340078032017400384bf002200641c0805f02420d1c034838300ae12a401740698032109c092405f8032017c21380a50706031a02fc019000e017c00c842d017d017e02484dd00ea0e0402f81cf03b21f5c02b405f861e02cc00282ed024e011408a4007800e017c216806900320122034c01900d201cc21380770202029203bc01900a101ce0818037033e13342724069803202fa02fc01900b9001e00c805d0006006400380170032001c2b882e500be190401f81cf065e0b4c762405f8032001c06e80508067133436d401180f200443018766803300540208033020a0ba400c834900be043400480b080bf0b9c022ccbb019100ce00a804101d20ba400c83490bbe00c40018571008a0fd408680570066185477784cd027a) (ReplayFast.packedGroup 3 0x740098c411d95002e000801700320084001800f001601941e88011076a164409b800d0d56021a008c0190042000c000801f001601941e880c3000e10741fd858d0022027c0d18137001a3c9c02a40118022180c04d8085049e2962005c01700320044301801f0016000c19e833b03162e146cf80650175002e1a88d050d96190c0368e85016e002a00fc019002e007c1a88d0500f61bc200fc0230012006400780030042007c19d833d170a062c01282591c1203fa012c2a5004d008e00180210b19007e00480190002003c0018021000e008c3468e0901822fbc00683bb00ca007c12e40238046001c0078009054a)) (q (ReplayFast.packedGroup 1 0x400180070009000e0018007199e006a001c009002e0084032800301e2016406740038042000c00b8001003e0194003800b06ea0ef42058bed0872) (ReplayFast.packedGroup 0 0x2001c00a801a8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24790 : (runProg 6 (evenMask 217) (s24790,get4 s24790 0) p24790).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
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
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h43 h46 h54 h58 h63 h64 h69 h75 h89 h94 h96 h100 h104 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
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
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s24790 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5048,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z912,(R Z5864 u117 117),Z912,Z912⟩,(R u7 Z1990 7),(R u126 Z3200 126)⟩,⟨⟨Z293,Z5217,Z293,Z293⟩,⟨Z1082,Z6418,Z1082,Z1082⟩,Z2269,Z3866⟩,⟨⟨Z487,Z5397,Z487,Z487⟩,⟨Z1358,(R Z7179 u75 75),Z1358,Z1358⟩,(R u121 Z2535 121),Z4751⟩,⟨⟨(R u7 Z716 7),Z5584,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1712,(R u63 Z2830 63),Z4892⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5086,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z964,Z6050,Z964,Z964⟩,(R u104 (R u100 Z2062 100) 104),Z3318⟩,⟨⟨(R u71 Z331 71),(R Z5283 u43 43),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),Z6626,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u100 Z2286 100),Z4171⟩,⟨⟨(R u28 Z563 28),Z5424,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1409 28),(R Z7257 u75 75),(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R Z2610 u116 116),Z4778⟩,⟨⟨(R u32 Z777 32),Z5744,(R u32 Z777 32),(R u32 Z777 32)⟩,Z1757,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z4931⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5151,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z984 28),Z6158,(R u28 Z984 28),(R u28 Z984 28)⟩,(R u121 Z2117 121),Z3390⟩,⟨⟨(R u71 Z368 71),(R Z5318 u43 43),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1182,(R (R Z6762 u75 75) u116 116),Z1182,Z1182⟩,(R u126 Z2386 126),Z4362⟩,⟨⟨(R u109 Z629 109),Z5471,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z7472 u116 116),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,(R Z2661 u116 116),(R Z4804 u43 43)⟩,⟨⟨(R u65 Z840 65),Z5777,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u100 Z1848 100),(R u121 Z2951 121),Z4956⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z5187 u117 117),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R Z1022 u92 92) u116 116),Z6322,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,Z2185,Z3613⟩,⟨⟨Z467,(R Z5369 u117 117),Z467,Z467⟩,⟨(R Z1234 u96 96),(R Z6902 u75 75),(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z4686⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5499 u117 117),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7704,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R Z2691 u36 36),Z4863⟩,⟨⟨Z892,(R Z5809 u43 43),Z892,Z892⟩,(R (R Z1920 u69 69) u117 117),(R u121 Z3046 121),(R Z5017 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5058,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z916,Z5970,Z916,Z916⟩,(R u104 (R u71 Z2007 71) 104),(R u126 Z3205 126)⟩,⟨⟨(R Z298 u69 69),Z5261,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z6442 u116 116),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R u100 Z2273 100),Z3986⟩,⟨⟨Z491,Z5401,Z491,Z491⟩,⟨(R (R (R Z1390 u75 75) u89 89) u92 92),(R Z7193 u75 75),(R (R (R Z1390 u75 75) u89 89) u92 92),(R (R (R Z1390 u75 75) u89 89) u92 92)⟩,(R u121 Z2548 121),Z4758⟩,⟨⟨(R u7 Z723 7),(R Z5718 u43 43),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u100 Z1740 100),Z2857,(R Z4898 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5093 u43 43),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z969,Z6074,Z969,Z969⟩,(R u104 (R u100 Z2069 100) 104),Z3326⟩,⟨⟨(R u7 Z336 7),(R Z5299 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),(R Z6666 u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u109 Z2326 109),Z4233⟩,⟨⟨Z583,Z5454,Z583,Z583⟩,⟨(R u32 (R u28 Z1413 28) 32),(R (R Z7288 u75 75) u116 116),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,Z2619,Z4788⟩,⟨⟨Z795,(R Z5754 u43 43),Z795,Z795⟩,(R Z1788 u36 36),(R u104 Z2914 104),Z4937⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5159 u43 43),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z988 28),(R Z6186 u75 75),(R u28 Z988 28),(R u28 Z988 28)⟩,(R u121 Z2125 121),Z3425⟩,⟨⟨(R u1 Z389 1),(R Z5323 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1200 32),Z6784,(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u126 Z2393 126),(R Z4539 u117 117)⟩,⟨⟨Z637,(R (R Z5477 u43 43) u117 117),Z637,Z637⟩,⟨(R u63 (R u32 Z1560 32) 63),(R Z7520 u116 116),(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,Z2665,(R Z4809 u117 117)⟩,⟨⟨(R u65 Z853 65),Z5786,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u104 (R u100 Z1855 100) 104),(R u121 Z2961 121),Z4961⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5197,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1046,Z6346,Z1046,Z1046⟩,Z2232,Z3645⟩,⟨⟨Z473,Z5375,Z473,Z473⟩,⟨Z1288,Z6921,Z1288,Z1288⟩,Z2487,Z4702⟩,⟨⟨Z683,(R Z5504 u117 117),Z683,Z683⟩,⟨(R u1 Z1666 1),Z7775,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z4870 u43 43)⟩,⟨⟨Z899,(R Z5839 u117 117),Z899,Z899⟩,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R u121 Z3059 121),(R Z5023 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5077,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z945,Z5994,Z945,Z945⟩,(R u71 Z2016 71),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z319 71),Z5266,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1112,Z6502,Z1112,Z1112⟩,(R u100 Z2277 100),Z4030⟩,⟨⟨(R Z518 u43 43),Z5406,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u28 Z1398 28),(R (R Z7200 u75 75) u116 116),(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z4763⟩,⟨⟨(R u71 Z745 71),(R Z5723 u43 43),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1746,(R Z2874 u117 117),Z4906⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5098 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z975 28),(R Z6094 u116 116),(R u28 Z975 28),(R u28 Z975 28)⟩,(R u104 (R u100 Z2075 100) 104),Z3353⟩,⟨⟨(R u7 Z342 7),Z5304,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),(R Z6710 u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R u109 Z2344 109) u125 125),Z4286⟩,⟨⟨(R (R Z593 u75 75) u92 92),(R Z5460 u117 117),(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z7305 u116 116),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2632,Z4793⟩,⟨⟨(R Z805 u96 96),(R Z5758 u43 43),(R Z805 u96 96),(R Z805 u96 96)⟩,(R u100 Z1794 100),(R u57 Z2939 57),Z4945⟩⟩,⟨⟨⟨Z162,(R Z5163 u43 43),Z162,Z162⟩,⟨Z999,Z6234,Z999,Z999⟩,Z2145,Z3489⟩,⟨⟨(R u65 Z431 65),Z5335,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1220,(R Z6816 u116 116),Z1220,Z1220⟩,(R u109 Z2429 109),(R Z4594 u43 43)⟩,⟨⟨(R Z646 u69 69),Z5489,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1601 u96 96) u127 127),Z7601,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,Z2671,Z4820⟩,⟨⟨Z873,(R Z5799 u43 43),Z873,Z873⟩,(R (R u100 Z1868 100) u116 116),(R u126 (R u121 Z2997 121) 126),Z4977⟩⟩,⟨⟨⟨Z247,Z5203,Z247,Z247⟩,⟨(R Z1070 u69 69),Z6370,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R Z2239 u75 75),Z3661⟩,⟨⟨Z479,Z5379,Z479,Z479⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),(R Z6944 u116 116),(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z1313 u30 30) u58 58) u154 154)⟩,(R u104 Z2498 104),Z4733⟩,⟨⟨(R Z701 u94 94),Z5549,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1694 65),Z7781,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z2813 126),(R Z4874 u43 43)⟩,⟨⟨Z904,Z5845,Z904,Z904⟩,(R u104 Z1952 104),(R u28 Z3080 28),Z5036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5082,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z952,Z6026,Z952,Z952⟩,(R u71 Z2022 71),(R u126 Z3301 126)⟩,⟨⟨(R u71 Z327 71),(R Z5273 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1126 u94 94),(R Z6594 u116 116),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u100 Z2282 100),Z4103⟩,⟨⟨(R u28 Z554 28),(R Z5412 u117 117),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1404 28),(R Z7229 u75 75),(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2592,Z4768⟩,⟨⟨Z758,(R Z5739 u117 117),Z758,Z758⟩,(R u100 Z1753 100),Z2878,Z4921⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5143,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z979 28),Z6118,(R u28 Z979 28),(R u28 Z979 28)⟩,(R u57 Z2091 57),Z3375⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5310,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1172 71),(R Z6749 u75 75),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u126 (R u109 Z2377 109) 126),Z4303⟩,⟨⟨(R (R Z597 u75 75) u92 92),Z5467,(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨Z1487,Z7443,Z1487,Z1487⟩,Z2657,Z4797⟩,⟨⟨(R Z810 u96 96),Z5771,(R Z810 u96 96),(R Z810 u96 96)⟩,Z1805,(R u57 Z2946 57),Z4949⟩⟩,⟨⟨⟨(R Z166 u36 36),Z5180,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R Z1018 u92 92) u116 116),Z6294,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3517⟩,⟨⟨Z453,(R Z5364 u43 43),Z453,Z453⟩,⟨(R Z1229 u96 96),Z6838,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u109 Z2440 109),(R Z4614 u43 43)⟩,⟨⟨Z657,Z5494,Z657,Z657⟩,⟨(R Z1605 u127 127),Z7656,(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2679,Z4857⟩,⟨⟨Z882,(R Z5804 u43 43),Z882,Z882⟩,(R Z1897 u45 45),(R u57 Z3020 57),Z5010⟩⟩,⟨⟨⟨Z270,Z5211,Z270,Z270⟩,⟨(R (R Z1075 u69 69) u117 117),Z6390,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,Z2254,Z3799⟩,⟨⟨Z483,(R Z5385 u43 43),Z483,Z483⟩,⟨Z1341,Z7064,Z1341,Z1341⟩,Z2507,Z4745⟩,⟨⟨Z705,Z5574,Z705,Z705⟩,⟨(R u65 Z1701 65),Z7793,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2821 u117 117),Z4887⟩,⟨⟨Z908,Z5855,Z908,Z908⟩,Z1960,(R Z3118 u116 116),(R Z5043 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5049,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z913,Z5866,Z913,Z913⟩,(R u7 Z1993 7),(R u126 Z3201 126)⟩,⟨⟨(R Z294 u69 69),(R Z5218 u117 117),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6422,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u100 Z2270 100),Z3868⟩,⟨⟨Z488,Z5398,Z488,Z488⟩,⟨Z1385,(R Z7187 u75 75),Z1385,Z1385⟩,(R u121 Z2541 121),Z4752⟩,⟨⟨(R u7 Z719 7),Z5712,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1729,(R u63 Z2836 63),(R Z4894 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5088,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z966,Z6054,Z966,Z966⟩,(R u104 Z2064 104),Z3322⟩,⟨⟨(R u71 Z332 71),(R Z5294 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),(R Z6646 u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2287,Z4182⟩,⟨⟨Z564,Z5425,Z564,Z564⟩,⟨(R u28 Z1410 28),(R Z7258 u75 75),(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2611,Z4782⟩,⟨⟨Z785,Z5745,Z785,Z785⟩,Z1758,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z4932⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5152,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z985 28),Z6166,(R u28 Z985 28),(R u28 Z985 28)⟩,(R u121 Z2119 121),Z3413⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5320,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u32 Z1193 32),Z6764,(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R u126 Z2388 126),Z4403⟩,⟨⟨Z631,(R Z5474 u43 43),Z631,Z631⟩,⟨Z1553,(R Z7484 u116 116),Z1553,Z1553⟩,(R Z2662 u116 116),Z4806⟩,⟨⟨(R u65 Z843 65),(R Z5779 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u104 (R u100 Z1849 100) 104),(R u121 Z2952 121),(R Z4957 u43 43)⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z5188 u117 117),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1023,Z6326,Z1023,Z1023⟩,Z2186,Z3633⟩,⟨⟨Z469,Z5370,Z469,Z469⟩,⟨(R u57 Z1239 57),(R Z6906 u75 75),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z4694 u117 117)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5500,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),Z7714,(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160)⟩,Z2735,Z4865⟩,⟨⟨Z894,(R (R Z5812 u43 43) u117 117),Z894,Z894⟩,Z1924,(R u121 Z3047 121),Z5018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5064 u43 43),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,Z5974,Z917,Z917⟩,(R u104 (R u71 Z2010 71) 104),(R u126 Z3207 126)⟩,⟨⟨(R u7 Z305 7),Z5262,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1103,Z6446,Z1103,Z1103⟩,Z2274,Z3990⟩,⟨⟨Z492,Z5403,Z492,Z492⟩,⟨(R (R (R Z1391 u75 75) u89 89) u92 92),(R Z7194 u75 75),(R (R (R Z1391 u75 75) u89 89) u92 92),(R (R (R Z1391 u75 75) u89 89) u92 92)⟩,(R Z2556 u117 117),(R Z4759 u43 43)⟩,⟨⟨(R u71 Z733 71),(R Z5719 u43 43),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u100 Z1741 100),Z2858,(R Z4899 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5095,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z970,Z6078,Z970,Z970⟩,(R u104 Z2070 104),Z3328⟩,⟨⟨(R u7 Z337 7),Z5300,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),Z6670,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u109 Z2330 109),(R Z4239 u117 117)⟩,⟨⟨Z585,Z5457,Z585,Z585⟩,⟨(R u28 Z1414 28),(R (R Z7292 u75 75) u116 116),(R u28 Z1414 28),(R u28 Z1414 28)⟩,Z2620,Z4789⟩,⟨⟨Z797,(R Z5755 u43 43),Z797,Z797⟩,(R (R Z1790 u36 36) u43 43),(R u104 Z2920 104),Z4941⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5160 u43 43),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z989,(R Z6202 u75 75),Z989,Z989⟩,(R u121 (R u109 Z2126 109) 121),Z3427⟩,⟨⟨(R u1 Z398 1),Z5324,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1209,Z6789,Z1209,Z1209⟩,(R u126 Z2394 126),Z4543⟩,⟨⟨(R u109 Z638 109),(R Z5478 u43 43),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u63 Z1566 63),(R Z7586 u116 116),(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2667,Z4810⟩,⟨⟨(R u65 Z856 65),(R Z5796 u43 43),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u104 (R u100 Z1857 100) 104),(R (R u121 (R Z2964 u89 89) 121) u125 125),(R Z4962 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5198,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1051,Z6350,Z1051,Z1051⟩,Z2236,Z3647⟩,⟨⟨Z476,Z5376,Z476,Z476⟩,⟨(R u28 Z1290 28),Z6928,(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R u104 Z2489 104),Z4703⟩,⟨⟨Z689,Z5506,Z689,Z689⟩,⟨(R u1 Z1672 1),Z7776,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z4871 u43 43)⟩,⟨⟨Z901,Z5840,Z901,Z901⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),(R u121 Z3060 121),(R Z5024 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5078,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z947,Z5998,Z947,Z947⟩,(R u71 Z2018 71),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z320 71),(R Z5268 u43 43),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1114,Z6518,Z1114,Z1114⟩,Z2278,Z4031⟩,⟨⟨Z546,(R Z5408 u117 117),Z546,Z546⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z7201 u75 75),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z4764 u117 117)⟩,⟨⟨(R u71 Z746 71),(R Z5734 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u100 Z1749 100),(R (R Z2875 u117 117) u127 127),Z4914⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5099,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z976,Z6098,Z976,Z976⟩,(R u104 Z2076 104),Z3355⟩,⟨⟨(R u71 Z361 71),Z5305,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),Z6727,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R u109 Z2345 109) u125 125),Z4291⟩,⟨⟨(R Z594 u75 75),Z5462,(R Z594 u75 75),(R Z594 u75 75)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z7425,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R Z2635 u179 179),Z4794⟩,⟨⟨(R Z807 u96 96),(R Z5759 u43 43),(R Z807 u96 96),(R Z807 u96 96)⟩,(R u100 Z1796 100),(R u57 Z2940 57),Z4946⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5172,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1002,Z6246,Z1002,Z1002⟩,Z2151,Z3491⟩,⟨⟨(R (R Z436 u75 75) u89 89),Z5337,(R (R Z436 u75 75) u89 89),(R (R Z436 u75 75) u89 89)⟩,⟨Z1221,Z6832,Z1221,Z1221⟩,Z2432,(R Z4598 u43 43)⟩,⟨⟨Z652,(R Z5490 u117 117),Z652,Z652⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z7603 u116 116),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,Z2673,Z4824⟩,⟨⟨Z875,(R Z5800 u43 43),Z875,Z875⟩,Z1871,(R u126 (R u121 Z2998 121) 126),Z5006⟩⟩,⟨⟨⟨Z265,(R Z5204 u117 117),Z265,Z265⟩,⟨(R (R Z1072 u69 69) u117 117),Z6374,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R Z2240 u75 75),Z3663⟩,⟨⟨Z480,Z5380,Z480,Z480⟩,⟨(R (R (R Z1336 u89 89) u92 92) u94 94),Z6991,(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R (R Z1336 u89 89) u92 92) u94 94)⟩,Z2499,Z4735⟩,⟨⟨(R Z702 u94 94),(R Z5556 u43 43),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1695 65),Z7783,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z2815 126),Z4883⟩,⟨⟨Z905,(R Z5848 u117 117),Z905,Z905⟩,(R u104 Z1953 104),(R u28 Z3081 28),(R Z5038 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5083,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z954,Z6030,Z954,Z954⟩,(R u71 Z2023 71),(R u126 Z3302 126)⟩,⟨⟨(R u71 Z328 71),Z5275,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1127 u94 94),Z6614,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u100 Z2283 100),Z4126⟩,⟨⟨Z555,(R Z5413 u117 117),Z555,Z555⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z7241 u75 75),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,Z2605,Z4769⟩,⟨⟨(R u32 Z770 32),Z5740,(R u32 Z770 32),(R u32 Z770 32)⟩,(R u100 Z1754 100),Z2885,Z4922⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5146,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z980,Z6134,Z980,Z980⟩,(R u57 Z2093 57),Z3382⟩,⟨⟨(R u71 Z365 71),Z5313,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1174 71),(R Z6753 u75 75),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u126 (R u109 Z2380 109) 126),Z4306⟩,⟨⟨(R Z598 u92 92),Z5468,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z7454,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,Z2658,Z4799⟩,⟨⟨Z811,Z5772,Z811,Z811⟩,Z1817,(R u57 Z2947 57),Z4950⟩⟩,⟨⟨⟨(R u100 Z182 100),Z5181,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z1019 u116 116),Z6298,(R Z1019 u116 116),(R Z1019 u116 116)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3519⟩,⟨⟨Z456,Z5366,Z456,Z456⟩,⟨(R Z1230 u96 96),Z6852,(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R Z2452 u127 127),Z4655⟩,⟨⟨Z663,(R Z5495 u117 117),Z663,Z663⟩,⟨(R u32 (R u28 Z1611 28) 32),Z7659,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2681,(R Z4859 u43 43)⟩,⟨⟨Z885,(R Z5805 u43 43),Z885,Z885⟩,(R u109 Z1899 109),(R u57 Z3022 57),(R Z5012 u43 43)⟩⟩,⟨⟨⟨Z288,Z5212,Z288,Z288⟩,⟨Z1076,(R Z6394 u116 116),Z1076,Z1076⟩,Z2255,Z3823⟩,⟨⟨Z484,(R (R Z5386 u43 43) u117 117),Z484,Z484⟩,⟨(R u28 Z1346 28),Z7078,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u57 Z2509 57),Z4746⟩,⟨⟨(R u7 Z707 7),Z5575,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),(R Z7796 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2825,Z4889⟩,⟨⟨Z909,(R Z5857 u117 117),Z909,Z909⟩,(R u104 Z1963 104),(R (R Z3119 u92 92) u116 116),Z5044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5052 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z914,(R Z5869 u117 117),Z914,Z914⟩,(R u7 Z1996 7),(R u126 Z3202 126)⟩,⟨⟨(R Z295 u69 69),Z5220,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6426,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,Z2271,Z3955⟩,⟨⟨Z489,(R Z5399 u117 117),Z489,Z489⟩,⟨(R (R (R Z1388 u75 75) u89 89) u92 92),(R Z7190 u75 75),(R (R (R Z1388 u75 75) u89 89) u92 92),(R (R (R Z1388 u75 75) u89 89) u92 92)⟩,(R u121 Z2542 121),Z4753⟩,⟨⟨(R u7 Z720 7),(R Z5713 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1735 u36 36),(R u63 Z2840 63),Z4895⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5091,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z967,Z6066,Z967,Z967⟩,(R u104 (R u100 Z2067 100) 104),Z3323⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5296,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1146 7),Z6650,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u100 Z2288 100),Z4211⟩,⟨⟨(R u28 Z565 28),Z5426,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u32 (R u28 Z1411 28) 32),(R Z7261 u75 75),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,(R Z2612 u116 116),Z4784⟩,⟨⟨Z788,(R Z5748 u117 117),Z788,Z788⟩,Z1763,(R u104 Z2907 104),(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5155,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z986,(R Z6174 u75 75),Z986,Z986⟩,(R u121 (R u109 Z2121 109) 121),Z3422⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5321,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1195,Z6775,Z1195,Z1195⟩,(R u126 Z2390 126),Z4531⟩,⟨⟨(R u109 Z632 109),(R Z5475 u43 43),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u32 Z1554 32),Z7485,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R Z2663 u116 116),Z4807⟩,⟨⟨(R u65 Z847 65),Z5781,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u104 (R u100 Z1851 100) 104),(R u121 Z2955 121),Z4959⟩⟩,⟨⟨⟨(R u100 Z187 100),Z5190,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1032,Z6334,Z1032,Z1032⟩,Z2187,Z3642⟩,⟨⟨Z470,Z5371,Z470,Z470⟩,⟨(R u57 Z1242 57),(R Z6916 u75 75),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z4695 u117 117)⟩,⟨⟨Z679,Z5501,Z679,Z679⟩,⟨Z1659,(R Z7732 u116 116),Z1659,Z1659⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z4866⟩,⟨⟨Z895,(R Z5814 u43 43),Z895,Z895⟩,Z1931,(R u121 Z3048 121),Z5019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5071,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z938,Z5978,Z938,Z938⟩,(R u104 (R u71 Z2012 71) 104),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨(R u7 Z306 7),Z5263,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1105,Z6462,Z1105,Z1105⟩,Z2275,(R Z4014 u43 43)⟩,⟨⟨Z514,(R Z5404 u117 117),Z514,Z514⟩,⟨(R (R Z1393 u75 75) u89 89),(R Z7195 u75 75),(R (R Z1393 u75 75) u89 89),(R (R Z1393 u75 75) u89 89)⟩,Z2560,Z4761⟩,⟨⟨(R u71 Z739 71),(R Z5720 u43 43),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1743,(R (R Z2872 u117 117) u127 127),Z4901⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5096,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z972 28),Z6086,(R u28 Z972 28),(R u28 Z972 28)⟩,(R u104 (R u100 Z2073 100) 104),Z3351⟩,⟨⟨(R u7 Z339 7),Z5301,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),(R Z6694 u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u109 Z2336 109),Z4254⟩,⟨⟨Z587,Z5458,Z587,Z587⟩,⟨Z1447,Z7298,Z1447,Z1447⟩,Z2621,(R Z4790 u43 43)⟩,⟨⟨Z799,(R Z5756 u43 43),Z799,Z799⟩,(R u100 Z1792 100),(R u104 Z2924 104),Z4942⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5161 u43 43) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z990 28),(R Z6218 u75 75),(R u28 Z990 28),(R u28 Z990 28)⟩,(R u121 (R u109 Z2128 109) 121),Z3428⟩,⟨⟨(R u65 Z418 65),Z5325,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1212,(R Z6791 u116 116),Z1212,Z1212⟩,Z2401,(R Z4554 u43 43)⟩,⟨⟨(R u109 Z641 109),(R Z5479 u43 43),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1590,Z7587,Z1590,Z1590⟩,Z2668,Z4811⟩,⟨⟨(R Z859 u89 89),(R Z5797 u43 43),(R Z859 u89 89),(R Z859 u89 89)⟩,(R u100 Z1859 100),(R u126 (R u121 Z2992 121) 126),Z4963⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5201,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1054,Z6354,Z1054,Z1054⟩,(R Z2237 u75 75),Z3649⟩,⟨⟨Z477,Z5377,Z477,Z477⟩,⟨(R u28 Z1291 28),Z6932,(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2490,(R Z4714 u117 117)⟩,⟨⟨Z691,Z5537,Z691,Z691⟩,⟨(R u65 Z1689 65),Z7778,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 Z2809 126),(R (R Z4872 u43 43) u117 117)⟩,⟨⟨Z902,Z5841,Z902,Z902⟩,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z3069 u127 127),(R (R Z5025 u43 43) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5079 u43 43),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z948,Z6014,Z948,Z948⟩,(R u71 Z2019 71),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z321 71),Z5271,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1123 u94 94),Z6570,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u100 Z2279 100),Z4042⟩,⟨⟨(R u28 Z549 28),Z5409,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z7223 u75 75),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4765⟩,⟨⟨(R u71 Z751 71),Z5736,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u100 Z1750 100),(R Z2876 u127 127),Z4915⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5100,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z977,Z6106,Z977,Z977⟩,(R u104 Z2080 104),Z3357⟩,⟨⟨(R u71 Z362 71),(R Z5307 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),Z6744,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R u109 Z2346 109) u125 125),Z4295⟩,⟨⟨(R (R Z595 u75 75) u92 92),(R Z5464 u43 43),(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z7440,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2652,(R Z4795 u117 117)⟩,⟨⟨(R Z808 u96 96),Z5768,(R Z808 u96 96),(R Z808 u96 96)⟩,(R u100 Z1797 100),(R u57 Z2941 57),Z4947⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5176,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1008,Z6262,Z1008,Z1008⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3498⟩,⟨⟨Z440,Z5338,Z440,Z440⟩,⟨Z1224,Z6835,Z1224,Z1224⟩,Z2434,(R Z4602 u43 43)⟩,⟨⟨Z653,Z5491,Z653,Z653⟩,⟨(R (R Z1603 u96 96) u127 127),Z7604,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,Z2675,Z4853⟩,⟨⟨Z877,(R Z5802 u43 43),Z877,Z877⟩,(R Z1893 u45 45),Z3018,Z5007⟩⟩,⟨⟨⟨Z267,Z5205,Z267,Z267⟩,⟨(R (R Z1073 u69 69) u117 117),Z6378,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,(R Z2241 u75 75),Z3668⟩,⟨⟨Z481,(R Z5383 u43 43),Z481,Z481⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),Z7002,(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,(R u104 Z2500 104),Z4736⟩,⟨⟨(R Z703 u94 94),(R Z5557 u43 43),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1698 65),Z7786,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z2816 126),Z4884⟩,⟨⟨Z906,Z5850,Z906,Z906⟩,(R u104 Z1954 104),(R u28 Z3091 28),Z5040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5084 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,Z6042,Z958,Z958⟩,(R u104 (R u100 Z2057 100) 104),(R u126 Z3304 126)⟩,⟨⟨(R u71 Z329 71),(R Z5278 u43 43),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1128 u94 94),Z6618,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2284,Z4130⟩,⟨⟨(R u28 Z556 28),Z5415,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u32 (R u28 Z1406 28) 32),(R (R Z7246 u75 75) u116 116),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,(R Z2607 u116 116),Z4773⟩,⟨⟨Z771,Z5741,Z771,Z771⟩,Z1755,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z4926⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5148 u43 43),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z981 28),Z6138,(R u28 Z981 28),(R u28 Z981 28)⟩,(R u121 Z2112 121),Z3384⟩,⟨⟨(R u71 Z366 71),Z5316,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),(R Z6755 u75 75),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u126 (R u109 Z2382 109) 126),(R Z4334 u43 43)⟩,⟨⟨Z599,(R Z5469 u117 117),Z599,Z599⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z7457,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,Z2659,Z4802⟩,⟨⟨(R u1 Z814 1),Z5774,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u104 (R u100 Z1845 100) 104),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z4952⟩⟩,⟨⟨⟨(R u100 Z183 100),Z5184,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R (R Z1020 u92 92) u116 116),Z6302,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,Z2175,Z3521⟩,⟨⟨Z459,Z5367,Z459,Z459⟩,⟨(R Z1232 u96 96),Z6886,(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2454,Z4675⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5496,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7701,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2684,Z4861⟩,⟨⟨Z887,(R (R Z5807 u43 43) u117 117),Z887,Z887⟩,(R u109 Z1902 109),(R u63 (R u57 Z3029 57) 63),Z5015⟩⟩,⟨⟨⟨Z290,Z5215,Z290,Z290⟩,⟨Z1077,Z6398,Z1077,Z1077⟩,Z2258,Z3824⟩,⟨⟨Z485,(R Z5387 u43 43),Z485,Z485⟩,⟨(R u28 Z1347 28),(R Z7172 u116 116),(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u57 Z2512 57),Z4748⟩,⟨⟨(R u7 Z710 7),Z5579,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),(R Z7817 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2826,(R Z4890 u117 117)⟩,⟨⟨Z910,(R Z5858 u117 117),Z910,Z910⟩,(R u104 Z1965 104),(R (R Z3121 u92 92) u116 116),Z5045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5054,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z915,(R Z5962 u75 75),Z915,Z915⟩,(R u7 Z1997 7),(R u126 Z3204 126)⟩,⟨⟨(R Z296 u69 69),Z5229,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6434,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,Z2272,Z3978⟩,⟨⟨Z490,Z5400,Z490,Z490⟩,⟨(R (R Z1389 u89 89) u92 92),(R Z7191 u75 75),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,(R u121 Z2547 121),Z4757⟩,⟨⟨(R u7 Z722 7),Z5715,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u100 Z1739 100),Z2848,Z4896⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5092,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z968,Z6070,Z968,Z968⟩,(R u104 (R u100 Z2068 100) 104),Z3325⟩,⟨⟨(R u7 Z335 7),Z5298,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),Z6662,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2291,Z4231⟩,⟨⟨(R u28 Z566 28),Z5429,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u32 (R u28 Z1412 28) 32),(R (R Z7263 u75 75) u116 116),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,Z2613,Z4785⟩,⟨⟨Z791,Z5750,Z791,Z791⟩,(R (R Z1787 u36 36) u43 43),(R u104 Z2912 104),Z4935⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5158 u43 43),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z987 28),(R Z6178 u75 75),(R u28 Z987 28),(R u28 Z987 28)⟩,(R u121 Z2123 121),Z3424⟩,⟨⟨Z387,Z5322,Z387,Z387⟩,⟨(R u32 Z1197 32),Z6782,(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u126 Z2391 126),Z4535⟩,⟨⟨(R u109 Z635 109),(R Z5476 u43 43),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u63 (R u32 Z1557 32) 63),(R Z7488 u116 116),(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,(R Z2664 u116 116),Z4808⟩,⟨⟨(R u65 Z849 65),(R Z5784 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u100 Z1853 100),(R u121 Z2956 121),Z4960⟩⟩,⟨⟨⟨Z188,Z5193,Z188,Z188⟩,⟨Z1044,(R Z6342 u116 116),Z1044,Z1044⟩,Z2188,Z3644⟩,⟨⟨Z472,(R Z5373 u43 43),Z472,Z472⟩,⟨(R u57 Z1248 57),Z6920,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z4699⟩,⟨⟨Z680,(R Z5503 u117 117),Z680,Z680⟩,⟨(R u1 Z1663 1),Z7772,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z4869 u43 43)⟩,⟨⟨Z897,Z5838,Z897,Z897⟩,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R u121 Z3058 121),(R Z5022 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5073,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z940,Z5986,Z940,Z940⟩,(R u104 (R u71 Z2013 71) 104),(R u63 Z3231 63)⟩,⟨⟨(R u7 Z317 7),(R Z5264 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1108,Z6470,Z1108,Z1108⟩,(R u100 Z2276 100),Z4026⟩,⟨⟨(R Z515 u43 43),Z5405,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z7198 u75 75),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,Z2576,Z4762⟩,⟨⟨(R u71 Z740 71),(R (R Z5721 u43 43) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1744,(R (R Z2873 u117 117) u127 127),Z4905⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5097,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z974,Z6090,Z974,Z974⟩,(R u104 (R u100 Z2074 100) 104),Z3352⟩,⟨⟨(R u7 Z340 7),(R Z5303 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),(R Z6702 u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R u109 Z2342 109) u125 125),(R Z4278 u43 43)⟩,⟨⟨Z590,Z5459,Z590,Z590⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z7303,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,Z2623,Z4792⟩,⟨⟨Z802,(R (R Z5757 u43 43) u117 117),Z802,Z802⟩,(R u100 Z1793 100),(R Z2926 u116 116),(R Z4943 u43 43)⟩⟩,⟨⟨⟨Z141,(R Z5162 u43 43),Z141,Z141⟩,⟨Z997,(R (R Z6226 u75 75) u116 116),Z997,Z997⟩,Z2140,Z3430⟩,⟨⟨(R u65 Z422 65),Z5330,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1215,Z6807,Z1215,Z1215⟩,(R u109 Z2428 109),Z4571⟩,⟨⟨(R u109 Z644 109),Z5488,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1591,Z7598,Z1591,Z1591⟩,Z2670,(R Z4817 u43 43)⟩,⟨⟨Z864,(R (R Z5798 u43 43) u117 117),Z864,Z864⟩,(R u104 (R u100 Z1862 100) 104),(R u126 (R u121 Z2996 121) 126),Z4964⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5202,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1060,Z6366,Z1060,Z1060⟩,(R Z2238 u75 75),Z3651⟩,⟨⟨Z478,(R Z5378 u117 117),Z478,Z478⟩,⟨(R u28 Z1302 28),Z6942,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u104 Z2495 104),Z4722⟩,⟨⟨Z696,(R Z5542 u43 43),Z696,Z696⟩,⟨(R u65 Z1692 65),(R Z7780 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z2812 126),(R Z4873 u43 43)⟩,⟨⟨Z903,(R Z5843 u117 117),Z903,Z903⟩,(R u104 Z1951 104),Z3071,(R Z5027 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5081,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z950,(R Z6022 u116 116),Z950,Z950⟩,(R u71 Z2021 71),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z322 71),Z5272,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1124 u94 94),Z6586,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2281,Z4062⟩,⟨⟨(R u28 Z552 28),Z5410,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u32 (R u28 Z1401 28) 32),(R (R Z7225 u75 75) u116 116),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),Z4766⟩,⟨⟨(R Z754 u75 75),Z5738,(R Z754 u75 75),(R Z754 u75 75)⟩,(R u100 Z1752 100),(R (R Z2877 u117 117) u127 127),Z4919⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5113,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z978 28),Z6110,(R u28 Z978 28),(R u28 Z978 28)⟩,Z2083,Z3372⟩,⟨⟨(R u71 Z363 71),(R Z5308 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),(R Z6748 u75 75),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R u109 Z2347 109) u125 125),(R Z4299 u117 117)⟩,⟨⟨(R (R Z596 u75 75) u92 92),Z5466,(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨(R (R Z1473 u61 61) u157 157),(R Z7442 u116 116),(R (R Z1473 u61 61) u157 157),(R (R Z1473 u61 61) u157 157)⟩,Z2655,Z4796⟩,⟨⟨(R Z809 u96 96),Z5769,(R Z809 u96 96),(R Z809 u96 96)⟩,(R u100 Z1799 100),(R u57 Z2945 57),(R Z4948 u117 117)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5178,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1017 u92 92),(R Z6286 u116 116),(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3505⟩,⟨⟨Z452,Z5363,Z452,Z452⟩,⟨Z1227,(R Z6837 u116 116),Z1227,Z1227⟩,(R u109 Z2438 109),(R Z4603 u43 43)⟩,⟨⟨Z654,Z5492,Z654,Z654⟩,⟨(R (R Z1604 u96 96) u127 127),Z7653,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,Z2677,Z4854⟩,⟨⟨Z879,(R (R Z5803 u43 43) u117 117),Z879,Z879⟩,Z1894,(R u63 (R u57 Z3019 57) 63),(R Z5008 u117 117)⟩⟩,⟨⟨⟨Z268,Z5206,Z268,Z268⟩,⟨(R (R Z1074 u69 69) u117 117),Z6386,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,Z2242,Z3756⟩,⟨⟨Z482,(R Z5384 u43 43),Z482,Z482⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z7038 u75 75),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,Z2503,(R Z4742 u43 43)⟩,⟨⟨(R Z704 u94 94),Z5570,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1700 65),(R Z7792 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z2818 126),Z4886⟩,⟨⟨Z907,Z5854,Z907,Z907⟩,Z1957,(R (R (R Z3092 u58 58) u64 64) u188 188),Z5042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5085,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z961,Z6046,Z961,Z961⟩,(R u104 (R u100 Z2061 100) 104),(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R u71 Z330 71),(R (R Z5281 u43 43) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1129,(R Z6622 u116 116),Z1129,Z1129⟩,(R u100 Z2285 100),(R Z4154 u43 43)⟩,⟨⟨(R u28 Z560 28),(R Z5422 u43 43),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z7247 u75 75),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,(R Z2608 u116 116),(R Z4775 u43 43)⟩,⟨⟨(R u32 Z774 32),(R Z5743 u117 117),(R u32 Z774 32),(R u32 Z774 32)⟩,Z1756,(R (R (R Z2900 u54 54) u64 64) u184 184),Z4927⟩⟩,⟨⟨⟨Z87,Z5150,Z87,Z87⟩,⟨Z982,Z6146,Z982,Z982⟩,(R u121 (R u109 Z2115 109) 121),Z3385⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5317,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1177,(R Z6760 u75 75),Z1177,Z1177⟩,(R u126 (R u109 Z2384 109) 126),Z4351⟩,⟨⟨Z628,Z5470,Z628,Z628⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7459 u116 116),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R Z2660 u116 116),Z4803⟩,⟨⟨(R u1 Z817 1),(R Z5775 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u100 Z1846 100),(R u121 Z2949 121),Z4955⟩⟩,⟨⟨⟨Z184,Z5185,Z184,Z184⟩,⟨(R (R Z1021 u92 92) u116 116),Z6318,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,Z2183,Z3524⟩,⟨⟨Z464,Z5368,Z464,Z464⟩,⟨(R Z1233 u96 96),Z6897,(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2461,Z4683⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5497,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u32 Z1614 32),(R Z7703 u116 116),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R Z2687 u36 36),Z4862⟩,⟨⟨Z891,(R Z5808 u43 43),Z891,Z891⟩,(R u109 Z1908 109),(R u63 (R u57 Z3031 57) 63),Z5016⟩⟩,⟨⟨⟨Z291,Z5216,Z291,Z291⟩,⟨Z1079,Z6402,Z1079,Z1079⟩,Z2261,Z3854⟩,⟨⟨Z486,(R Z5388 u43 43),Z486,Z486⟩,⟨(R u28 Z1349 28),(R Z7173 u75 75),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u57 Z2518 57),Z4749⟩,⟨⟨(R u7 Z713 7),(R Z5582 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1706,(R Z7851 u116 116),Z1706,Z1706⟩,(R u63 Z2827 63),Z4891⟩,⟨⟨Z911,Z5860,Z911,Z911⟩,Z1975,(R (R Z3123 u92 92) u116 116),(R Z5047 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24790 ok24790)
