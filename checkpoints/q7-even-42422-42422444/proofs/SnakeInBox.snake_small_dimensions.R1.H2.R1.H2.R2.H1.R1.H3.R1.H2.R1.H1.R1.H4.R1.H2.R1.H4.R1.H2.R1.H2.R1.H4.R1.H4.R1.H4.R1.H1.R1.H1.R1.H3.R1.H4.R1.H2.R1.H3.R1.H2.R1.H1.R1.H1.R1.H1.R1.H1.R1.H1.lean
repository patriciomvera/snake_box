import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s32020 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126455380754443) (lf 936856480001851414) (lf 90117)) (node (lf 16040583343) (lf 1008905279020417076) (lf 16040583343) (lf 16040583343)) (node (lf 135804250415303) (lf 138001863180296) (lf 135804250415303) (lf 135804250415303)) (node (lf 206716307161176) (lf 111055640641544) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1155085) (lf 1035947770123173978) (lf 972881984123240484) (lf 1155085)) (node (lf 136901614280857) (lf 1008906378532159542) (lf 136901614280857) (lf 136901614280857)) (node (lf 1008928926708973774) (lf 138004682096662) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3162383) (lf 122058139484168) (lf 3162383) (lf 3162383))) (node (node (lf 12349284500) (lf 105563317403712) (lf 936856486981271620) (lf 12349284500)) (node (lf 56629748359235) (lf 1117024657037197370) (lf 56629748359235) (lf 56629748359235)) (node (lf 16040911075) (lf 1103500667102363686) (lf 16040911075) (lf 16040911075)) (node (lf 3408193) (lf 7453232280287582666764) (lf 3408193) (lf 3408193))) (node (node (lf 125906229436579) (lf 125355869110330) (lf 125906229436579) (lf 125906229436579)) (node (lf 6375989319) (lf 1080981565829988436) (lf 6375989319) (lf 6375989319)) (node (lf 1080995317913796814) (lf 1130534361507938372) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 3359091) (lf 936853186030469140) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1335429) (lf 1026919677798285323) (lf 104465953931290) (lf 1335429)) (node (lf 12148170899) (lf 1053941275965325364) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769429) (lf 134699569905676) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105589) (lf 108856349032456) (lf 2105589) (lf 2105589))) (node (node (lf 1187975) (lf 1117018059967332363) (lf 909828290939273254) (lf 1187975)) (node (lf 1548461) (lf 8265123229802647207990) (lf 1548461) (lf 1548461)) (node (lf 123710025179345) (lf 138000118136864) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244315) (lf 972886377069330440) (lf 3244315) (lf 3244315))) (node (node (lf 12684845205) (lf 125354526933076) (lf 891820491110137924) (lf 12684845205)) (node (lf 8486466157489704943750) (lf 8412697187890150195264) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2040039) (lf 1130534359763107882) (lf 2040039) (lf 2040039)) (node (lf 3490121) (lf 8191327223218675843084) (lf 3490121) (lf 3490121))) (node (node (lf 10847144907794593103878) (lf 117659287601224) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 62128917192777) (lf 1117024657037197396) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363537) (lf 1103512764146368586) (lf 141303419363537) (lf 141303419363537)) (node (lf 3383707) (lf 8781587009179482718228) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409392645) (lf 126450682773515) (lf 107764488110112) (lf 1409392645)) (node (lf 9002857884217955877012) (lf 9150548929844295155764) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6107586587) (lf 1103500665357533196) (lf 6107586587) (lf 6107586587)) (node (lf 17248952513) (lf 765703198936973320) (lf 17248952513) (lf 17248952513))) (node (node (lf 1204243) (lf 125355869536356) (lf 7969930279830390702118) (lf 1204243)) (node (lf 140750441922744) (lf 1116998268757737530) (lf 140750441922744) (lf 140750441922744)) (node (lf 7181459523) (lf 1130496975964553252) (lf 7181459523) (lf 7181459523)) (node (lf 3227943) (lf 828743704692031500) (lf 3227943) (lf 3227943))) (node (node (lf 14966579355) (lf 1080989265095950436) (lf 7969903274725300846660) (lf 14966579355)) (node (lf 12175328513094792527882) (lf 131948912214088) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9224444023324234301610) (lf 16443228344) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359063) (lf 765693303332274196) (lf 3359063) (lf 3359063))) (node (node (lf 90068884532267569981440010) (lf 1026938374328189014) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107619411) (lf 8634103170363527299168) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 882782497342062600) (lf 2023651) (lf 2023651)) (node (lf 128651921014795) (lf 882795691481792534) (lf 128651921014795) (lf 128651921014795)))) (node (node (node (lf 581639) (lf 117656804573268) (lf 999907975236206624) (lf 581639)) (node (lf 1107989974287311014) (lf 8634112153373526245428) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 53332690034775) (lf 138000118136854) (lf 53332690034775) (lf 53332690034775)) (node (lf 3482023) (lf 936842186350477320) (lf 3482023) (lf 3482023))) (node (node (lf 1243039678052057092) (lf 100065759363126) (lf 909835981346619440) (lf 1243039678052057092)) (node (lf 15235342531) (lf 136347495596090) (lf 15235342531) (lf 15235342531)) (node (lf 1603336999258325028) (lf 1103512761596231716) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391797) (lf 972854491231731724) (lf 3391797) (lf 3391797))) (node (node (lf 15235063971) (lf 1116991675178090548) (lf 15235063971) (lf 15235063971)) (node (lf 14027366541) (lf 1080987063388209224) (lf 14027366541) (lf 14027366541)) (node (lf 62129856897103) (lf 134703463514182) (lf 62129856897103) (lf 62129856897103)) (node (lf 3457381) (lf 8781397857995132813332) (lf 3457381) (lf 3457381))) (node (node (lf 1062944631225090188) (lf 1080989266438127716) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5704818709) (lf 16844505096) (lf 5704818709) (lf 5704818709)) (node (lf 8121147479) (lf 891794094777597960) (lf 8121147479) (lf 8121147479)) (node (lf 136349643374603) (lf 114354578391062) (lf 136349643374603) (lf 136349643374603))))) (node (node (node (node (lf 286727) (lf 131952939163760) (lf 909835981346619414) (lf 286727)) (node (lf 167133284016174) (lf 864790089333997620) (lf 167133284016174) (lf 167133284016174)) (node (lf 1108007568621101266) (lf 138002265882632) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16712130777) (lf 130849265860616) (lf 16712130777) (lf 16712130777))) (node (node (lf 1187981) (lf 1080983764853276683) (lf 7969885242734605287460) (lf 1187981)) (node (lf 16711622809) (lf 1080963973643829302) (lf 16711622809) (lf 16711622809)) (node (lf 1008928926440472734) (lf 1130496975293464602) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3293455) (lf 111063425695752) (lf 3293455) (lf 3293455))) (node (node (lf 14497022105) (lf 1080969473886650432) (lf 909835988728627270) (lf 14497022105)) (node (lf 56630687883331) (lf 1008911876090298432) (lf 56630687883331) (lf 56630687883331)) (node (lf 16040911015) (lf 1103512761730449446) (lf 16040911015) (lf 16040911015)) (node (lf 3547567) (lf 104465953816588) (lf 3547567) (lf 3547567))) (node (node (lf 12148056197) (lf 136350985551930) (lf 12148056197) (lf 12148056197)) (node (lf 14027448519) (lf 1117012562409111636) (lf 14027448519) (lf 14027448519)) (node (lf 1080995317645164718) (lf 1130517868967493702) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 3252619) (lf 7969876226739257507860) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597575) (lf 1053941278180196404) (lf 882795691481792544) (lf 1597575)) (node (lf 1482805) (lf 981883680853753908) (lf 1482805) (lf 1482805)) (node (lf 123709622509721) (lf 1130496974353940492) (lf 123709622509721) (lf 123709622509721)) (node (lf 2007229) (lf 122052099178504) (lf 2007229) (lf 2007229))) (node (node (lf 1302667) (lf 1080992562489983082) (lf 1071957877524906022) (lf 1302667)) (node (lf 105565935550638) (lf 8412724203990356328502) (lf 105565935550638) (lf 105565935550638)) (node (lf 1153045214564909264) (lf 16845881376) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3178785) (lf 999910174259494920) (lf 3178785) (lf 3178785))) (node (node (lf 12617728148) (lf 136349643374676) (lf 936857586895552582) (lf 12617728148)) (node (lf 48933703852103) (lf 8412724209487914467392) (lf 48933703852103) (lf 48933703852103)) (node (lf 136355549855972) (lf 16845881392) (lf 136355549855972) (lf 136355549855972)) (node (lf 3260747) (lf 765693303332192276) (lf 3260747) (lf 3260747))) (node (node (lf 12282355879) (lf 126455380754504) (lf 12282355879) (lf 12282355879)) (node (lf 12396716473473078771784) (lf 8486511197877514797142) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 974947) (lf 1130534362313244752) (lf 974947) (lf 974947)) (node (lf 3506559) (lf 936833390257324054) (lf 3506559) (lf 3506559)))) (node (node (node (lf 4630683653) (lf 136347495383047) (lf 122058139484192) (lf 4630683653)) (node (lf 65424633159703) (lf 8634058110177997701172) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610245066907) (lf 1103473178103300116) (lf 122610245066907) (lf 122610245066907)) (node (lf 3187075) (lf 882796790993436680) (lf 3187075) (lf 3187075))) (node (node (lf 1812127763) (lf 136350985814136) (lf 891813892698193962) (lf 1812127763)) (node (lf 5033730115) (lf 123151745351738) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 134702926430244) (lf 15369789635) (lf 15369789635)) (node (lf 3162411) (lf 7453151215494289850380) (lf 3162411) (lf 3162411))) (node (node (lf 158336117121054) (lf 1080992563630833770) (lf 8781623064364780814404) (lf 158336117121054)) (node (lf 15772278987) (lf 1035945568885194824) (lf 15772278987) (lf 15772278987)) (node (lf 15906726117) (lf 138001998348358) (lf 15906726117) (lf 15906726117)) (node (lf 3178845) (lf 1071938082556870676) (lf 3178845) (lf 3178845))) (node (node (lf 783720904639398026) (lf 1008926174841929818) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698602707) (lf 9150621011627589025888) (lf 14698602707) (lf 14698602707)) (node (lf 2056403) (lf 972854491231649800) (lf 2056403) (lf 2056403)) (node (lf 11543969803) (lf 999889283538255894) (lf 11543969803) (lf 11543969803)))) (node (node (node (lf 1188989884648439812) (lf 126450682986507) (lf 999917870841004064) (lf 1188989884648439812)) (node (lf 101717107974297) (lf 9150639001836842729524) (lf 101717107974297) (lf 101717107974297)) (node (lf 52232909938719) (lf 16845832214) (lf 52232909938719) (lf 52232909938719)) (node (lf 3178761) (lf 107756703318024) (lf 3178761) (lf 3178761))) (node (node (lf 10268876933) (lf 1080963976328511542) (lf 972888576092618800) (lf 10268876933)) (node (lf 1613893) (lf 1053962166686400570) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 137999849750566) (lf 15906676933) (lf 15906676933)) (node (lf 3359031) (lf 747674506507845644) (lf 3359031) (lf 3359031))) (node (node (lf 12013887651) (lf 981884785868357686) (lf 12013887651) (lf 12013887651)) (node (lf 114362766885004) (lf 1080989262411497544) (lf 114362766885004) (lf 114362766885004)) (node (lf 7449960551) (lf 138002669486160) (lf 7449960551) (lf 7449960551)) (node (lf 3457383) (lf 101165002260500) (lf 3457383) (lf 3457383))) (node (node (lf 1433647) (lf 1117024660526923888) (lf 1433647) (lf 1433647)) (node (lf 52232775720983) (lf 137999715434504) (lf 52232775720983) (lf 52232775720983)) (node (lf 974903) (lf 999880487445102600) (lf 974903) (lf 974903)) (node (lf 100067101294603) (lf 108863999754262) (lf 100067101294603) (lf 100067101294603))))) (node (node (node (node (lf 548875) (lf 98959939239947) (lf 936859778536783894) (lf 548875)) (node (lf 1466419) (lf 8486367063997741006900) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 138003205521416) (lf 1777753) (lf 1777753)) (node (lf 141303956054201) (lf 882790193923571720) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1417357) (lf 1026943869403299936) (lf 8191327236412815376420) (lf 1417357)) (node (lf 172627285327898) (lf 1008906378532257846) (lf 172627285327898) (lf 172627285327898)) (node (lf 6510338081) (lf 1103489671180615706) (lf 6510338081) (lf 6510338081)) (node (lf 3277077) (lf 130854635290632) (lf 3277077) (lf 3277077))) (node (node (lf 50031738707987) (lf 125354526933064) (lf 1071965575314260038) (lf 50031738707987)) (node (lf 98531217821732469624815622) (lf 1008911876090396736) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805726941351) (lf 138001461362730) (lf 135805726941351) (lf 135805726941351)) (node (lf 3211591) (lf 972878683977744396) (lf 3211591) (lf 3211591))) (node (node (lf 125905692565637) (lf 981890283426496576) (lf 125905692565637) (lf 125905692565637)) (node (lf 14966972619) (lf 1035953265466703956) (lf 14966972619) (lf 14966972619)) (node (lf 202317723713616) (lf 1103512763877933126) (lf 202317723713616) (lf 202317723713616)) (node (lf 3449251) (lf 7674737328758622568468) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335443) (lf 1116991671687872523) (lf 882796790993436704) (lf 1335443)) (node (lf 169328347742228) (lf 1053941275965423668) (lf 169328347742228) (lf 169328347742228)) (node (lf 123159866687640) (lf 134702926233612) (lf 123159866687640) (lf 123159866687640)) (node (lf 210014640652382) (lf 101166075904008) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1433735) (lf 1117024658043895920) (lf 7969876236634862157862) (lf 1433735)) (node (lf 105015575691422) (lf 8634103147273783115830) (lf 105015575691422) (lf 105015575691422)) (node (lf 140752589619408) (lf 138002265882656) (lf 140752589619408) (lf 140752589619408)) (node (lf 3326241) (lf 1071975465952673800) (lf 3326241) (lf 3326241))) (node (node (lf 1302559) (lf 1080981568514555990) (lf 972888582937837642) (lf 1302559)) (node (lf 44535120437257) (lf 8855464081656258527296) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630363545429098538) (lf 138002265882672) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3211601) (lf 891794094777614356) (lf 3211601) (lf 3211601))) (node (node (lf 1368229) (lf 117659287601236) (lf 1368229) (lf 1368229)) (node (lf 15101206673) (lf 8634103164865969160278) (lf 15101206673) (lf 15101206673)) (node (lf 811059) (lf 666609712007053320) (lf 811059) (lf 811059)) (node (lf 105562176487435) (lf 12348293142) (lf 105562176487435) (lf 105562176487435)))) (node (node (node (lf 11074183301) (lf 117656804573256) (lf 909834881834975264) (lf 11074183301)) (node (lf 11437512780695877238806) (lf 8486511179185817124916) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1126021967331868826) (lf 1103489670777962516) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3252619) (lf 972868784883023880) (lf 3252619) (lf 3252619))) (node (node (lf 10403094675) (lf 981883685014552628) (lf 12752191536) (lf 10403094675)) (node (lf 6644359235) (lf 131948912115770) (lf 6644359235) (lf 6644359235)) (node (lf 15504007331) (lf 1103490771363348516) (lf 15504007331) (lf 15504007331)) (node (lf 3309867) (lf 8781316788803793485836) (lf 3309867) (lf 3309867))) (node (node (lf 2885984291) (lf 864790096044884020) (lf 8191291228506517274698) (lf 2885984291)) (node (lf 129207314768067) (lf 1008926169741606984) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175177901) (lf 138002669437008) (lf 16175177901) (lf 16175177901)) (node (lf 3318163) (lf 8191093040436098662420) (lf 3318163) (lf 3318163))) (node (node (lf 1053937981793255562) (lf 1080983768879988826) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14698569875) (lf 9150639029324633423974) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 693635708220506120) (lf 1728691) (lf 1728691)) (node (lf 10201653332) (lf 936839987327189014) (lf 10201653332) (lf 10201653332)))) (node (node (node (lf 106507) (lf 136348502523988) (lf 7305676355290286866468) (lf 106507)) (node (lf 12416639129) (lf 1026920777309962294) (lf 12416639129) (lf 12416639129)) (node (lf 6376054815) (lf 134703462531094) (lf 6376054815) (lf 6376054815)) (node (lf 3293449) (lf 118753161773064) (lf 3293449) (lf 3293449))) (node (node (lf 810731505810817156) (lf 117657945423930) (lf 107764891713604) (lf 810731505810817156)) (node (lf 55531042054213) (lf 1117015860944044090) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808365639) (lf 138001461329958) (lf 61029808365639) (lf 61029808365639)) (node (lf 3522871) (lf 936825693675978764) (lf 3522871) (lf 3522871))) (node (node (lf 55528894275619) (lf 1053942379906416694) (lf 55528894275619) (lf 55528894275619)) (node (lf 1695823) (lf 1117019159478976584) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 138004682752110) (lf 7449927759) (lf 7449927759)) (node (lf 3285391) (lf 936830091722620948) (lf 3285391) (lf 3285391))) (node (node (lf 3154468903) (lf 8043600170231632674868) (lf 3154468903) (lf 3154468903)) (node (lf 52232641372183) (lf 138000118136840) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130791) (lf 90162369576968) (lf 16712130791) (lf 16712130791)) (node (lf 11543830600) (lf 122058139484182) (lf 11543830600) (lf 11543830600))))) (node (node (node (node (lf 77978150488493595035746308) (lf 963869285364187188) (lf 999917870841004054) (lf 77978150488493595035746308)) (node (lf 3691405347) (lf 981883680853655604) (lf 3691405347) (lf 3691405347)) (node (lf 53332287348809) (lf 138004682096648) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056411) (lf 3221487624) (lf 2056411) (lf 2056411))) (node (node (lf 647199) (lf 1080987064931844192) (lf 972868784883105830) (lf 647199)) (node (lf 12953559213) (lf 1116992771199762486) (lf 12953559213) (lf 12953559213)) (node (lf 6510288929) (lf 134701180551200) (lf 6510288929) (lf 6510288929)) (node (lf 3277079) (lf 972885277557686280) (lf 3277079) (lf 3277079))) (node (node (lf 14698111123) (lf 136349643374664) (lf 999913478834339920) (lf 14698111123)) (node (lf 963883583311200390) (lf 1080969471202066496) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16711999717) (lf 1130517867088445482) (lf 16711999717) (lf 16711999717)) (node (lf 3342663) (lf 972881982512627724) (lf 3342663) (lf 3342663))) (node (node (lf 30239724199971) (lf 1053947877464555584) (lf 30239724199971) (lf 30239724199971)) (node (lf 16040845519) (lf 1080990361923141716) (lf 16040845519) (lf 16040845519)) (node (lf 16175194349) (lf 1103500669518282826) (lf 16175194349) (lf 16175194349)) (node (lf 3187075) (lf 7674755343157132083220) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 5637619723) (lf 107756703318048) (lf 872488965)) (node (lf 103916265447573) (lf 8412679166894570913844) (lf 103916265447573) (lf 103916265447573)) (node (lf 136354476007576) (lf 1130512367516958732) (lf 136354476007576) (lf 136354476007576)) (node (lf 17249018097) (lf 909817289648668680) (lf 17249018097) (lf 17249018097))) (node (node (lf 1695919) (lf 11543969876) (lf 7969885243834116915238) (lf 1695919)) (node (lf 106115691421881) (lf 8855491097756464660534) (lf 106115691421881) (lf 106115691421881)) (node (lf 6778806339) (lf 138003608223776) (lf 6778806339) (lf 6778806339)) (node (lf 3260709) (lf 6051198665889813790732) (lf 3260709) (lf 3260709))) (node (node (lf 2080595991) (lf 1053965468308422752) (lf 999917877283504216) (lf 2080595991)) (node (lf 12101460473106039095304) (lf 119852807913544) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 131407411962027) (lf 134705073340464) (lf 131407411962027) (lf 131407411962027)) (node (lf 3162451) (lf 999880487445118996) (lf 3162451) (lf 3162451))) (node (node (lf 1400875) (lf 126455380754516) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 8634112174264247173210) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 765688905285599240) (lf 2007267) (lf 2007267)) (node (lf 119855827861515) (lf 114354578259990) (lf 119855827861515) (lf 119855827861515)))) (node (node (node (lf 1105927) (lf 126452897726536) (lf 1071964470836232224) (lf 1105927)) (node (lf 105015642841255) (lf 8486529193584326639668) (lf 105015642841255) (lf 105015642841255)) (node (lf 745557) (lf 134701180551190) (lf 745557) (lf 745557)) (node (lf 3318163) (lf 104465013489672) (lf 3318163) (lf 3318163))) (node (node (lf 14161240211) (lf 1053941279052611636) (lf 891820483057057840) (lf 14161240211)) (node (lf 14161584323) (lf 123151745450042) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 1130517866685792292) (lf 1876069) (lf 1876069)) (node (lf 3260721) (lf 104463000059916) (lf 3260721) (lf 3260721))) (node (node (lf 3422871587) (lf 1008905284121002036) (lf 3422871587) (lf 3422871587)) (node (lf 14027415693) (lf 1080983764853276744) (lf 14027415693) (lf 14027415693)) (node (lf 1957999) (lf 134706147819630) (lf 1957999) (lf 1957999)) (node (lf 3514795) (lf 7305658332095684329492) (lf 3514795) (lf 3514795))) (node (node (lf 130303739125901) (lf 1053965469650600032) (lf 130303739125901) (lf 130303739125901)) (node (lf 46734814781461) (lf 137998104625160) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007221) (lf 81367081844744) (lf 2007221) (lf 2007221)) (node (lf 125354527219812) (lf 882798990016725014) (lf 125354527219812) (lf 125354527219812)))) (node (node (node (lf 1155211) (lf 1008923970718318603) (lf 936849888569327652) (lf 1155211)) (node (lf 106115288703129) (lf 8043645207327418089526) (lf 106115288703129) (lf 106115288703129)) (node (lf 123710025195679) (lf 138002668584982) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244301) (lf 108863999754248) (lf 3244301) (lf 3244301))) (node (node (lf 10256777044238822162438) (lf 126454038577210) (lf 118760007991384) (lf 10256777044238822162438)) (node (lf 15369543813) (lf 1080990361923141690) (lf 15369543813) (lf 15369543813)) (node (lf 65427854647335) (lf 1130512369261789222) (lf 65427854647335) (lf 65427854647335)) (node (lf 3473723) (lf 7969732107153134878732) (lf 3473723) (lf 3473723))) (node (node (lf 11611185315) (lf 11543314490) (lf 11611185315) (lf 11611185315)) (node (lf 7449747535) (lf 1008923970718318676) (lf 7449747535) (lf 7449747535)) (node (lf 132507192090831) (lf 1103500669115629636) (lf 132507192090831) (lf 132507192090831)) (node (lf 3408241) (lf 891813891221798932) (lf 3408241) (lf 3408241))) (node (node (lf 12819226795) (lf 864790088797077556) (lf 12819226795) (lf 12819226795)) (node (lf 122610110882003) (lf 16845832200) (lf 122610110882003) (lf 122610110882003)) (node (lf 16577781943) (lf 12348211208) (lf 16577781943) (lf 16577781943)) (node (lf 119858310889479) (lf 118760007204886) (lf 119858310889479) (lf 119858310889479)))))) (node (node (node (node (node (lf 155653) (lf 128654404280426) (lf 972885277557686294) (lf 155653)) (node (lf 1071961176664260774) (lf 1026919677798334516) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 122609976631495) (lf 134703462531080) (lf 122609976631495) (lf 122609976631495)) (node (lf 25233924214) (lf 114354578178056) (lf 25233924214) (lf 25233924214))) (node (node (lf 147335430619140) (lf 1035947767908483083) (lf 7305793448880598712356) (lf 147335430619140)) (node (lf 12953526425) (lf 1026920777310076982) (lf 12953526425) (lf 12953526425)) (node (lf 8265145767599913156766) (lf 137999044313114) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3211535) (lf 130854232637448) (lf 3211535) (lf 3211535))) (node (node (lf 14496768148) (lf 105563317502016) (lf 972885284000301124) (lf 14496768148)) (node (lf 47834058006599) (lf 105558754000960) (lf 47834058006599) (lf 47834058006599)) (node (lf 15504007367) (lf 1130522264866586662) (lf 15504007367) (lf 15504007367)) (node (lf 3440961) (lf 8191102043237306908684) (lf 3440961) (lf 3440961))) (node (node (lf 12148121765) (lf 126455380754490) (lf 12148121765) (lf 12148121765)) (node (lf 7449731143) (lf 1117010363385823316) (lf 7449731143) (lf 7449731143)) (node (lf 1080995317913796782) (lf 1103492972668338246) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3391859) (lf 7305793440084505690132) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1597573) (lf 1053941275965161479) (lf 891813891624452122) (lf 1597573)) (node (lf 12282388643) (lf 1080962874132201524) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865737) (lf 1103472078054785036) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105581) (lf 111055640723464) (lf 2105581) (lf 2105581))) (node (node (lf 1302673) (lf 1053968763756265483) (lf 936849888703545382) (lf 1302673)) (node (lf 106115691372719) (lf 8412697182392592056374) (lf 106115691372719) (lf 106115691372719)) (node (lf 141302345490649) (lf 16442064928) (lf 141302345490649) (lf 141302345490649)) (node (lf 3277083) (lf 999907975236206600) (lf 3277083) (lf 3277083))) (node (node (lf 12684845197) (lf 126454038577236) (lf 936856487383924804) (lf 12684845197)) (node (lf 44535120453701) (lf 8486484164185122619456) (lf 44535120453701) (lf 44535120453701)) (node (lf 1974501) (lf 16443179056) (lf 1974501) (lf 1974501)) (node (lf 3162443) (lf 81366008119316) (lf 3162443) (lf 3162443))) (node (node (lf 10847144912193109417990) (lf 119858310889544) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1513262256791076936) (lf 8486484176279750525014) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16175177937) (lf 1130534361910591562) (lf 16175177937) (lf 16175177937)) (node (lf 3408255) (lf 8191327227616722354196) (lf 3408255) (lf 3408255)))) (node (node (node (lf 2483134469) (lf 128649974464523) (lf 108863999754272) (lf 2483134469)) (node (lf 9002857885867424645268) (lf 8265123228703135580212) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6107521051) (lf 1103503963892465676) (lf 6107521051) (lf 6107521051)) (node (lf 17248821441) (lf 91262686642184) (lf 17248821441) (lf 17248821441))) (node (node (lf 1543675923) (lf 126455381164134) (lf 8191327237512327004198) (lf 1543675923)) (node (lf 140750441906360) (lf 5637734458) (lf 140750441906360) (lf 140750441906360)) (node (lf 7181459491) (lf 134701180649508) (lf 7181459491) (lf 7181459491)) (node (lf 3260711) (lf 855765302456254476) (lf 3260711) (lf 3260711))) (node (node (lf 14966841503) (lf 1117018062114979940) (lf 7969930296323065118788) (lf 14966841503)) (node (lf 12175328519692063694858) (lf 136347495596104) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 9224435015574619766954) (lf 16845881528) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3408215) (lf 891794094777696276) (lf 3408215) (lf 3408215))) (node (node (lf 129204361732267) (lf 1035945573582946390) (lf 129204361732267) (lf 129204361732267)) (node (lf 5839151171) (lf 9150612004428334268512) (lf 5839151171) (lf 5839151171)) (node (lf 2023635) (lf 891789696731021320) (lf 2023635) (lf 2023635)) (node (lf 131950455947275) (lf 891802890870751254) (lf 131950455947275) (lf 131950455947275)))) (node (node (node (lf 1368199) (lf 119855827861588) (lf 936859778536783904) (lf 1368199)) (node (lf 1107989974220161190) (lf 8855473082258443518004) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510338139) (lf 16442064918) (lf 6510338139) (lf 6510338139)) (node (lf 3514795) (lf 999892582073188360) (lf 3514795) (lf 3514795))) (node (node (lf 10268876947) (lf 1008906382290452534) (lf 936857579513495600) (lf 10268876947)) (node (lf 14161633475) (lf 981902372551442490) (lf 14161633475) (lf 14161633475)) (node (lf 195719848296484) (lf 1130534359360454692) (lf 195719848296484) (lf 195719848296484)) (node (lf 3424565) (lf 1071933684510277644) (lf 3424565) (lf 3424565))) (node (node (lf 11476983971) (lf 100067101442102) (lf 11476983971) (lf 11476983971)) (node (lf 15906513037) (lf 1117015860944044104) (lf 15906513037) (lf 15906513037)) (node (lf 62129856897071) (lf 138001998397510) (lf 62129856897071) (lf 62129856897071)) (node (lf 3539301) (lf 765693303735009300) (lf 3539301) (lf 3539301))) (node (node (lf 1062952877763674252) (lf 1117018063457157220) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12544182333624451366932) (lf 137999044263944) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8121147447) (lf 909808493555515400) (lf 8121147447) (lf 8121147447)) (node (lf 98967590330420) (lf 118753161773078) (lf 98967590330420) (lf 98967590330420))))) (node (node (node (node (lf 548871) (lf 136350985551879) (lf 936857579513495574) (lf 548871)) (node (lf 1369155863667154990) (lf 864790090139303988) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1108004270019068102) (lf 134704133701640) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16712130745) (lf 84664543035400) (lf 16712130745) (lf 16712130745))) (node (node (lf 11611021453) (lf 1117012563415990362) (lf 8191246171619522560036) (lf 11611021453)) (node (lf 9150449853405433594008) (lf 1116992771199664182) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1004422578034032798) (lf 137999044444186) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3326223) (lf 114361960628232) (lf 3326223) (lf 3326223))) (node (node (lf 118759605084308) (lf 10201235528) (lf 936857586492899398) (lf 118759605084308)) (node (lf 56630687948871) (lf 1080969471201968192) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781959) (lf 1130534359494672422) (lf 16577781959) (lf 16577781959)) (node (lf 3178821) (lf 882806691430170636) (lf 3178821) (lf 3178821))) (node (node (lf 15369412773) (lf 105564659580992) (lf 15369412773) (lf 15369412773)) (node (lf 14966989007) (lf 1026943867054456916) (lf 14966989007) (lf 14966989007)) (node (lf 1076488969238724782) (lf 1103500669249847366) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3375481) (lf 8191237155624174780436) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1204363) (lf 1080962874132037639) (lf 891802890870751264) (lf 1204363)) (node (lf 29140480991253) (lf 1008905279020630068) (lf 29140480991253) (lf 29140480991253)) (node (lf 136903762043033) (lf 134699570036748) (lf 136903762043033) (lf 136903762043033)) (node (lf 1941693) (lf 130849265942536) (lf 1941693) (lf 1941693))) (node (node (lf 1433739) (lf 1080992560946429963) (lf 972881984257458214) (lf 1433739)) (node (lf 105565935550622) (lf 8486511180285328752694) (lf 105565935550622) (lf 105565935550622)) (node (lf 123709958062288) (lf 134703328296992) (lf 123709958062288) (lf 123709958062288)) (node (lf 3211553) (lf 972891874627551240) (lf 3211553) (lf 3211553))) (node (node (lf 12617728140) (lf 981902376712224854) (lf 972886383914582086) (lf 12617728140)) (node (lf 44535120453641) (lf 9150593972437638709312) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925227) (lf 134703328297008) (lf 1925227) (lf 1925227)) (node (lf 3293515) (lf 81367081861140) (lf 3293515) (lf 3293515))) (node (node (lf 15503646887) (lf 128654404042824) (lf 15503646887) (lf 15503646887)) (node (lf 15101206735) (lf 8634085150467459645526) (lf 15101206735) (lf 15101206735)) (node (lf 974931) (lf 1103512765085892696) (lf 974931) (lf 974931)) (node (lf 3539327) (lf 90162369658902) (lf 3539327) (lf 3539327)))) (node (node (node (lf 4630814725) (lf 136347495383051) (lf 108864402407456) (lf 4630814725)) (node (lf 1396146124410372118) (lf 8855419039062914973748) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 122610245001371) (lf 134700106907668) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195139) (lf 891803990382395400) (lf 3195139) (lf 3195139))) (node (node (lf 3422740499) (lf 98966247637044) (lf 936849888971980842) (lf 3422740499)) (node (lf 5570601027) (lf 125351037042746) (lf 5570601027) (lf 5570601027)) (node (lf 15369789603) (lf 138001461313572) (lf 15369789603) (lf 15369789603)) (node (lf 3195179) (lf 7674512144379207122956) (lf 3195179) (lf 3195179))) (node (node (lf 1297089473536073758) (lf 1117021360649863274) (lf 7969930297422576746566) (lf 1297089473536073758)) (node (lf 14698504387) (lf 1053959967663112264) (lf 14698504387) (lf 14698504387)) (node (lf 1941739) (lf 134703731900490) (lf 1941739) (lf 1941739)) (node (lf 3162463) (lf 828752501322055700) (lf 3162463) (lf 3162463))) (node (node (lf 8633859947400709554314) (lf 1026940573351444570) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430134467) (lf 8855491120846208843872) (lf 14430134467) (lf 14430134467)) (node (lf 2056371) (lf 999876089398525960) (lf 2056371) (lf 2056371)) (node (lf 98966248153140) (lf 101166210138134) (lf 98966248153140) (lf 98966248153140)))) (node (node (node (lf 1188989884648439812) (lf 128651921014868) (lf 828753601907441700) (lf 1188989884648439812)) (node (lf 136901614297269) (lf 9150666023434607001652) (lf 136901614297269) (lf 136901614297269)) (node (lf 6376087631) (lf 16845881366) (lf 6376087631) (lf 6376087631)) (node (lf 3211529) (lf 108856349163528) (lf 3211529) (lf 3211529))) (node (node (lf 12147957909) (lf 1116992773347541046) (lf 972891874627551280) (lf 12147957909)) (node (lf 46734143692867) (lf 1080983764853276730) (lf 46734143692867) (lf 46734143692867)) (node (lf 15369543845) (lf 134702523793446) (lf 15369543845) (lf 15369543845)) (node (lf 3408183) (lf 882782497342226444) (lf 3408183) (lf 3408183))) (node (node (lf 15235113123) (lf 1008906383632629814) (lf 15235113123) (lf 15235113123)) (node (lf 129756332376204) (lf 1117018059967332424) (lf 129756332376204) (lf 129756332376204)) (node (lf 61030076833871) (lf 134704671473752) (lf 61030076833871) (lf 61030076833871)) (node (lf 3391851) (lf 882786895388868628) (lf 3391851) (lf 3391851))) (node (node (lf 3288719403) (lf 7084369478396991160372) (lf 3288719403) (lf 3288719403)) (node (lf 48934106488855) (lf 134701314785288) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 1071938082556772360) (lf 7986798679) (lf 7986798679)) (node (lf 11543199751) (lf 111063023042582) (lf 11543199751) (lf 11543199751))))) (node (node (node (node (lf 286739) (lf 98965106786356) (lf 972888576092618774) (lf 286739)) (node (lf 3691421747) (lf 8633941016587685855284) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348821) (lf 134705073340424) (lf 53332287348821) (lf 53332287348821)) (node (lf 16711884985) (lf 909811792090447880) (lf 16711884985) (lf 16711884985))) (node (node (lf 253963) (lf 1026943867054456843) (lf 828755801064947750) (lf 253963)) (node (lf 1414162721943142426) (lf 1026920777310175286) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690018385) (lf 1130512368456482842) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162391) (lf 891820483057057800) (lf 3162391) (lf 3162391))) (node (node (lf 10404368998033136959498) (lf 126454038577224) (lf 936859785516154954) (lf 10404368998033136959498)) (node (lf 98531217821735768226848774) (lf 1026926274868314176) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143297191) (lf 1130512369530224682) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227975) (lf 999900281742016524) (lf 3227975) (lf 3227975))) (node (node (lf 125906229436549) (lf 1008911881190768704) (lf 125906229436549) (lf 125906229436549)) (node (lf 16040714443) (lf 1080989262411497556) (lf 16040714443) (lf 16040714443)) (node (lf 202317723713584) (lf 1130534361642156102) (lf 202317723713584) (lf 202317723713584)) (node (lf 3473785) (lf 7969885233938512265236) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1597587) (lf 1116991672963498036) (lf 891803990382395424) (lf 1597587)) (node (lf 101716973740181) (lf 1080962874132299828) (lf 101716973740181) (lf 101716973740181)) (node (lf 1117015867454570648) (lf 138001461116940) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 25636552814) (lf 104464610787336) (lf 25636552814) (lf 25636552814))) (node (node (lf 1695879) (lf 100067102097462) (lf 8191237165519779430438) (lf 1695879)) (node (lf 1581121) (lf 8855464076158700388406) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 134704133701664) (lf 1859683) (lf 1859683)) (node (lf 3178789) (lf 666609712141336588) (lf 3178789) (lf 3178789))) (node (node (lf 2214846491) (lf 1117010365533585494) (lf 972891881472720976) (lf 2214846491)) (node (lf 48933166948361) (lf 8855473088855513284672) (lf 48933166948361) (lf 48933166948361)) (node (lf 1630363545428901930) (lf 134704133701680) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3244369) (lf 909808493555531796) (lf 3244369) (lf 3244369))) (node (node (lf 1515687) (lf 119858310889556) (lf 1515687) (lf 1515687)) (node (lf 16174948497) (lf 8634112172065223917654) (lf 16174948497) (lf 16174948497)) (node (lf 679987) (lf 76967290437640) (lf 679987) (lf 679987)) (node (lf 9060286475) (lf 12750946326) (lf 9060286475) (lf 9060286475)))) (node (node (node (lf 13221666949) (lf 117653516124171) (lf 936856480001851424) (lf 13221666949)) (node (lf 1396180759362191382) (lf 8634085131775761973300) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1126021967331803290) (lf 137999044263958) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3260675) (lf 999890383049900040) (lf 3260675) (lf 3260675))) (node (node (lf 12013707411) (lf 1008905282778824756) (lf 107764488110128) (lf 12013707411)) (node (lf 5570650179) (lf 136347495497786) (lf 5570650179) (lf 5570650179)) (node (lf 15772442819) (lf 1130512369127571492) (lf 15772442819) (lf 15772442819)) (node (lf 3178801) (lf 76967961608204) (lf 3178801) (lf 3178801))) (node (node (lf 3422855203) (lf 98967589814324) (lf 8191327257303536304202) (lf 3422855203)) (node (lf 8634058124478159274122) (lf 1026940568519524424) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941733) (lf 134704671424600) (lf 1941733) (lf 1941733)) (node (lf 3342687) (lf 6272640663966070390804) (lf 3342687) (lf 3342687))) (node (node (lf 103915460059301) (lf 1117012565899018330) (lf 103915460059301) (lf 103915460059301)) (node (lf 5973385299) (lf 9150666050922397696102) (lf 5973385299) (lf 5973385299)) (node (lf 9224480056518695862450) (lf 81366008102920) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 117657945825366) (lf 972868784883023894) (lf 117657945825366) (lf 117657945825366)))) (node (node (node (lf 221195) (lf 136347495596043) (lf 891802890870849572) (lf 221195)) (node (lf 16711622839) (lf 1053942375476838454) (lf 16711622839) (lf 16711622839)) (node (lf 105784551419033653416149022) (lf 138001997414422) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326217) (lf 122052099309576) (lf 3326217) (lf 3326217))) (node (node (lf 47832447049751) (lf 119856968712250) (lf 108864403341382) (lf 47832447049751)) (node (lf 55531042021381) (lf 1053967664244621370) (lf 55531042021381) (lf 55531042021381)) (node (lf 56631493189671) (lf 1103489671985922086) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359035) (lf 972854491231813644) (lf 3359035) (lf 3359035))) (node (node (lf 1315079680977813508) (lf 1080963977670688822) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 5436465227) (lf 1080992560946430024) (lf 5436465227) (lf 5436465227)) (node (lf 7449927727) (lf 1103490773510832196) (lf 7449927727) (lf 7449927727)) (node (lf 3309935) (lf 1071938082557001748) (lf 3309935) (lf 3309935))) (node (node (lf 7449468971) (lf 8264961099116549947444) (lf 7449468971) (lf 7449468971)) (node (lf 65426780905495) (lf 16442064904) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712130775) (lf 91262015422472) (lf 16712130775) (lf 16712130775)) (node (lf 11543830612) (lf 108864402407446) (lf 11543830612) (lf 11543830612))))) (node (node (node (node (lf 1106053) (lf 981883680853491723) (lf 1071975465952673814) (lf 1106053)) (node (lf 3691405331) (lf 1008905279020531764) (lf 3691405331) (lf 3691405331)) (node (lf 66526963769431) (lf 1103463281961631756) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105595) (lf 12348293128) (lf 2105595) (lf 2105595))) (node (node (lf 647215) (lf 1117015861950873696) (lf 104465954029606) (lf 647215)) (node (lf 1581245) (lf 8412679167994082541622) (lf 1581245) (lf 1581245)) (node (lf 6510223393) (lf 137999715434528) (lf 6510223393) (lf 6510223393)) (node (lf 3293463) (lf 999906875724562440) (lf 3293463) (lf 3293463))) (node (node (lf 120407194820755) (lf 117657945423956) (lf 1071971072872398928) (lf 120407194820755)) (node (lf 1035941177349128326) (lf 1116998268757901376) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892581) (lf 1103500667370799146) (lf 1892581) (lf 1892581)) (node (lf 3408201) (lf 7305793435686459179020) (lf 3408201) (lf 3408201))) (node (node (lf 56628540137507) (lf 1080969475228827712) (lf 56628540137507) (lf 56628540137507)) (node (lf 1712209) (lf 1117019159478976596) (lf 1712209) (lf 1712209)) (node (lf 132507192107217) (lf 1130522267282505802) (lf 132507192107217) (lf 132507192107217)) (node (lf 3219847) (lf 8191264177221939052564) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 119852807700491) (lf 114354578391072) (lf 1409359877)) (node (lf 101716973625493) (lf 8486466143189543338036) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794139) (lf 1103492968776024076) (lf 1794139) (lf 1794139)) (node (lf 17249018081) (lf 936838887815544840) (lf 17249018081) (lf 17249018081))) (node (node (lf 7600842271574581133446) (lf 117659288141910) (lf 8191246172719034187814) (lf 7600842271574581133446)) (node (lf 106115624304824) (lf 105558753935418) (lf 106115624304824) (lf 106115624304824)) (node (lf 6778806307) (lf 138004682096672) (lf 6778806307) (lf 6778806307)) (node (lf 3309861) (lf 6124985642184786214924) (lf 3309861) (lf 3309861))) (node (node (lf 6375596059) (lf 1117015863091724384) (lf 1071975471321563224) (lf 6375596059)) (node (lf 12101460473106039078920) (lf 123151745450056) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 131407411765419) (lf 138003608223792) (lf 131407411765419) (lf 131407411765419)) (node (lf 3277139) (lf 1071938082556788756) (lf 3277139) (lf 3277139))) (node (node (lf 58827831894059) (lf 128654404042836) (lf 58827831894059) (lf 58827831894059)) (node (lf 5839167571) (lf 8855473103149164445786) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 76969035268104) (lf 2007251) (lf 2007251)) (node (lf 123154362793995) (lf 118753161642006) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 73735) (lf 128651921014856) (lf 909835981346619424) (lf 73735)) (node (lf 855785096552530086) (lf 8634103146174271488052) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 794709) (lf 137999715434518) (lf 794709) (lf 794709)) (node (lf 3326211) (lf 882798990016725000) (lf 3326211) (lf 3326211))) (node (node (lf 945853788618653843) (lf 1080962876816883764) (lf 936856480001851440) (lf 945853788618653843)) (node (lf 15235326147) (lf 125351037141050) (lf 15235326147) (lf 15235326147)) (node (lf 195719848542276) (lf 1103500666968145956) (lf 195719848542276) (lf 195719848542276)) (node (lf 3309873) (lf 882782497342144524) (lf 3309873) (lf 3309873))) (node (node (lf 6644097059) (lf 1035926881885274164) (lf 6644097059) (lf 6644097059)) (node (lf 13624713357) (lf 1117012562409111624) (lf 13624713357) (lf 13624713357)) (node (lf 62129856929895) (lf 138004682702958) (lf 62129856929895) (lf 62129856929895)) (node (lf 3375461) (lf 7453232284685629177876) (lf 3375461) (lf 3375461))) (node (node (lf 103915460010125) (lf 1080987067414872160) (lf 103915460010125) (lf 103915460010125)) (node (lf 5973385285) (lf 134700106678280) (lf 5973385285) (lf 5973385285)) (node (lf 2023543) (lf 101165002031112) (lf 2023543) (lf 2023543)) (node (lf 126454038847590) (lf 972870983906312214) (lf 126454038847590) (lf 126454038847590)))) (node (node (node (lf 1269899) (lf 1035945571099918422) (lf 972878685588357156) (lf 1269899)) (node (lf 136902151184565) (lf 100061195862070) (lf 136902151184565) (lf 136902151184565)) (node (lf 123710025162911) (lf 134704670638102) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260685) (lf 111063023042568) (lf 3260685) (lf 3260685))) (node (node (lf 10256777044239291965446) (lf 128653061865530) (lf 122058542874718) (lf 10256777044239291965446)) (node (lf 125357547602052) (lf 1117019159478976570) (lf 125357547602052) (lf 125357547602052)) (node (lf 13208400242012121219142) (lf 1130514568285077542) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3522875) (lf 6272640659568023879692) (lf 3522875) (lf 3522875))) (node (node (lf 12148056227) (lf 11543412794) (lf 12148056227) (lf 12148056227)) (node (lf 5302214727) (lf 1026938369496236116) (lf 5302214727) (lf 5302214727)) (node (lf 132507192090799) (lf 1103503967650562116) (lf 132507192090799) (lf 132507192090799)) (node (lf 3441009) (lf 909828289731313684) (lf 3441009) (lf 3441009))) (node (node (lf 16040452267) (lf 98960878813236) (lf 16040452267) (lf 16040452267)) (node (lf 119311441748167) (lf 16443228168) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577650871) (lf 12750864392) (lf 16577650871) (lf 16577650871)) (node (lf 123156846141536) (lf 122058542137366) (lf 123156846141536) (lf 123156846141536)))))) (node (node (node (node (node (lf 286725) (lf 128654404042763) (lf 999906875724562454) (lf 286725)) (node (lf 62126769446959) (lf 1080962874132086836) (lf 62126769446959) (lf 62126769446959)) (node (lf 135804653068487) (lf 138001997414408) (lf 135804653068487) (lf 135804653068487)) (node (lf 206716307161176) (lf 118753161560072) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 147335430619140) (lf 1080983764853276679) (lf 7674728330355460833316) (lf 147335430619140)) (node (lf 16711688377) (lf 1035927976699035702) (lf 16711688377) (lf 16711688377)) (node (lf 1008928926708973726) (lf 1130493676758532122) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3244303) (lf 107764890763272) (lf 3244303) (lf 3244303))) (node (node (lf 118759605084308) (lf 963875883574804544) (lf 999906881764573252) (lf 118759605084308)) (node (lf 56630151028807) (lf 963875879145504832) (lf 56630151028807) (lf 56630151028807)) (node (lf 16577847527) (lf 1103503965637296166) (lf 16577847527) (lf 16577847527)) (node (lf 3473729) (lf 891789696731316236) (lf 3473729) (lf 3473729))) (node (node (lf 11611185285) (lf 128654404042810) (lf 11611185285) (lf 11611185285)) (node (lf 7449862223) (lf 1026940568519524436) (lf 7449862223) (lf 7449862223)) (node (lf 8855513644349823500462) (lf 1130514570432561222) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3424627) (lf 7453367392674450538516) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1204359) (lf 1053941277911760948) (lf 936849887898239002) (lf 1204359)) (node (lf 12282388627) (lf 1116991671688036404) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769417) (lf 1130493675819008012) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105533) (lf 114354578259976) (lf 2105533) (lf 2105533))) (node (node (lf 1433745) (lf 1117019160485757030) (lf 972878685722574886) (lf 1433745)) (node (lf 106115691372703) (lf 8486484158687564480566) (lf 106115691372703) (lf 106115691372703)) (node (lf 141302345490641) (lf 16844718112) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293467) (lf 936859778536783880) (lf 3293467) (lf 3293467))) (node (node (lf 12684796045) (lf 128653061865556) (lf 972885284402954308) (lf 12684796045)) (node (lf 48933166964805) (lf 8634058116775067467840) (lf 48933166964805) (lf 48933166964805)) (node (lf 2040037) (lf 16845832240) (lf 2040037) (lf 2040037)) (node (lf 3195211) (lf 738671705165316116) (lf 3195211) (lf 3195211))) (node (node (lf 12282290339) (lf 123156845822024) (lf 12282290339) (lf 12282290339)) (node (lf 1513271052884099144) (lf 8634058128869695373398) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 17248952529) (lf 1103500669920936016) (lf 17248952529) (lf 17248952529)) (node (lf 3441023) (lf 101165404733462) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4630618117) (lf 131948912001031) (lf 114361557975072) (lf 4630618117)) (node (lf 1499191) (lf 8412697181293080428596) (lf 1499191) (lf 1499191)) (node (lf 52232909905995) (lf 1103512759985618956) (lf 52232909905995) (lf 52232909905995)) (node (lf 1157561459784024256) (lf 101166210138120) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1812111379) (lf 128654404419690) (lf 8781623047872106397734) (lf 1812111379)) (node (lf 1597507) (lf 117653516124218) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 137999715532836) (lf 15504023779) (lf 15504023779)) (node (lf 3309863) (lf 7231790286609372577804) (lf 3309863) (lf 3309863))) (node (node (lf 122058542669978) (lf 1053968766843306086) (lf 8191291225207982391364) (lf 122058542669978)) (node (lf 99740291233317385788735498) (lf 1008923970718318664) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224444022773874507946) (lf 134703329247300) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3424599) (lf 909808493555613716) (lf 3424599) (lf 3424599))) (node (node (lf 129204227498147) (lf 1080981569856733270) (lf 129204227498147) (lf 129204227498147)) (node (lf 5839151123) (lf 8634112177562782056544) (lf 5839151123) (lf 5839151123)) (node (lf 2023603) (lf 909804095508938760) (lf 2023603) (lf 2023603)) (node (lf 136348502523915) (lf 936838887815544854) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 1630343) (lf 123154362794068) (lf 972891874627551264) (lf 1630343)) (node (lf 106115288719541) (lf 9150620987438333214772) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510338135) (lf 16844718102) (lf 6510338135) (lf 6510338135)) (node (lf 3547567) (lf 12348424200) (lf 3547567) (lf 3547567))) (node (node (lf 99516071190675) (lf 1026920780799967286) (lf 972886377069330480) (lf 99516071190675)) (node (lf 15235375299) (lf 1008926169741606970) (lf 15235375299) (lf 15235375299)) (node (lf 15906676963) (lf 1130496976098770982) (lf 15906676963) (lf 15906676963)) (node (lf 3473717) (lf 7453178237092054122508) (lf 3473717) (lf 3473717))) (node (node (lf 12013854883) (lf 100067101540406) (lf 12013854883) (lf 12013854883)) (node (lf 15906414733) (lf 1035953265466703944) (lf 15906414733) (lf 15906414733)) (node (lf 7584211023) (lf 138002266832970) (lf 7584211023) (lf 7584211023)) (node (lf 3359079) (lf 828755799856988180) (lf 3359079) (lf 3359079))) (node (node (lf 8707709974640019669132) (lf 1117019162968784998) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1761367) (lf 16441933832) (lf 1761367) (lf 1761367)) (node (lf 974951) (lf 936830091722391560) (lf 974951) (lf 974951)) (node (lf 98967589650443) (lf 12752191510) (lf 98967589650443) (lf 98967589650443))))) (node (node (node (node (lf 155659) (lf 136350985674872) (lf 972886377069330454) (lf 155659)) (node (lf 1369155863667154990) (lf 7896071253637961613364) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1108007568621101254) (lf 138002668584968) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 17249018073) (lf 101165404733448) (lf 17249018073) (lf 17249018073))) (node (node (lf 11610988677) (lf 1117012562409111563) (lf 7969930278730879074340) (lf 11610988677)) (node (lf 172627285393450) (lf 963870381587464246) (lf 172627285393450) (lf 172627285393450)) (node (lf 1843297) (lf 138001058578458) (lf 1843297) (lf 1843297)) (node (lf 3195157) (lf 118760007204872) (lf 3195157) (lf 3195157))) (node (node (lf 1269787) (lf 117657945423944) (lf 972886383511928902) (lf 1269787)) (node (lf 98530627489893313900199942) (lf 1116998268757803072) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15503777959) (lf 138000118186026) (lf 15503777959) (lf 15503777959)) (node (lf 3195205) (lf 891813890684928012) (lf 3195205) (lf 3195205))) (node (node (lf 15369281669) (lf 105564659679296) (lf 15369281669) (lf 15369281669)) (node (lf 16040730831) (lf 1053965465221333076) (lf 16040730831) (lf 16040730831)) (node (lf 1974385) (lf 1103503967784779846) (lf 1974385) (lf 1974385)) (node (lf 3408249) (lf 8781532965983954173972) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1335435) (lf 1080962874132037643) (lf 936838887815544864) (lf 1335435)) (node (lf 169328347856932) (lf 1026919677798547508) (lf 169328347856932) (lf 169328347856932)) (node (lf 136904298930329) (lf 137998104920076) (lf 136904298930329) (lf 136904298930329)) (node (lf 1153058959936815292) (lf 747687700647411720) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1695883) (lf 1117021359509012586) (lf 7305793449980110340134) (lf 1695883)) (node (lf 105565935485086) (lf 8634085132875273601078) (lf 105565935485086) (lf 105565935485086)) (node (lf 140752589668568) (lf 134703462531104) (lf 140752589668568) (lf 140752589668568)) (node (lf 3244321) (lf 999913472794427400) (lf 3244321) (lf 3244321))) (node (node (lf 103364428988556) (lf 1008923974476496982) (lf 999907981678854214) (lf 103364428988556)) (node (lf 48933166964745) (lf 8486529200181396406336) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076604459) (lf 134703462531120) (lf 61030076604459) (lf 61030076604459)) (node (lf 3342667) (lf 101165002047508) (lf 3342667) (lf 3342667))) (node (node (lf 8486322024707295297670) (lf 131952938975304) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16174948559) (lf 9150593984532266614870) (lf 16174948559) (lf 16174948559)) (node (lf 974899) (lf 1103512765488545886) (lf 974899) (lf 974899)) (node (lf 10201653259) (lf 91262015504406) (lf 10201653259) (lf 10201653259)))) (node (node (node (lf 10000375941) (lf 9060384840) (lf 114361960628256) (lf 10000375941)) (node (lf 1396180759362289702) (lf 9150566944242804670516) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 120410684874907) (lf 134702926299156) (lf 120410684874907) (lf 120410684874907)) (node (lf 3219847) (lf 909818389160312840) (lf 3219847) (lf 3219847))) (node (node (lf 5570224147) (lf 98966247735348) (lf 972881984525893674) (lf 5570224147)) (node (lf 5033746499) (lf 126450682888250) (lf 5033746499) (lf 5033746499)) (node (lf 15772475619) (lf 1103489671851704356) (lf 15772475619) (lf 15772475619)) (node (lf 3244331) (lf 7969660049559096819724) (lf 3244331) (lf 3244331))) (node (node (lf 1335331) (lf 1117024659184746608) (lf 8191327255104513048646) (lf 1335331)) (node (lf 15772246211) (lf 1080981565829988424) (lf 15772246211) (lf 15772246211)) (node (lf 15906726061) (lf 138002266783818) (lf 15906726061) (lf 15906726061)) (node (lf 3211615) (lf 7305649324896429572116) (lf 3211615) (lf 3211615))) (node (node (lf 1053937981860438154) (lf 1035947772606201946) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14430134419) (lf 9150639026026098540640) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 1071933684510195720) (lf 1859795) (lf 1859795)) (node (lf 10201653306) (lf 882796790993436694) (lf 10201653306) (lf 10201653306)))) (node (node (node (lf 145140366778374) (lf 131950455947348) (lf 7305658340891777351716) (lf 145140366778374)) (node (lf 12953526455) (lf 100060390441014) (lf 12953526455) (lf 12953526455)) (node (lf 6376087583) (lf 134703328296982) (lf 6376087583) (lf 6376087583)) (node (lf 3227913) (lf 111055640854536) (lf 3227913) (lf 3227913))) (node (node (lf 99516071190661) (lf 10201137210) (lf 999917870841004080) (lf 99516071190661)) (node (lf 55530236715075) (lf 1117012562409111610) (lf 55530236715075) (lf 55530236715075)) (node (lf 9003074083391570215076) (lf 138001058676774) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424567) (lf 891789696731185164) (lf 3424567) (lf 3424567))) (node (node (lf 8338730055520019054755) (lf 1026920782142144566) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129755929673868) (lf 1053968763756265544) (lf 129755929673868) (lf 129755929673868)) (node (lf 7449960527) (lf 138003206357080) (lf 7449960527) (lf 7449960527)) (node (lf 3441003) (lf 891794094777827348) (lf 3441003) (lf 3441003))) (node (node (lf 3288719399) (lf 819754093060210740) (lf 3288719399) (lf 3288719399)) (node (lf 52232641470487) (lf 137999849668616) (lf 52232641470487) (lf 52232641470487)) (node (lf 7986798647) (lf 84664140349448) (lf 7986798647) (lf 7986798647)) (node (lf 11543199755) (lf 114361557975062) (lf 11543199755) (lf 11543199755))))) (node (node (node (node (lf 548883) (lf 98965106884660) (lf 972891874627551254) (lf 548883)) (node (lf 3959857203) (lf 98961684234292) (lf 3959857203) (lf 3959857203)) (node (lf 48934106603593) (lf 138003608223752) (lf 48934106603593) (lf 48934106603593)) (node (lf 9445854497302812229816) (lf 90162369658888) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 647175) (lf 1035951068658057312) (lf 101166210220070) (lf 647175)) (node (lf 1414162721943142426) (lf 1035927976699134006) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690018337) (lf 1130514567479771162) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211543) (lf 909834881834975240) (lf 3211543) (lf 3211543))) (node (node (lf 10671579283) (lf 128653061865544) (lf 972888582535184458) (lf 10671579283)) (node (lf 98531217821735768159698950) (lf 1035933474257272896) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870067985174806694) (lf 1130514568553513002) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260743) (lf 891817189219811340) (lf 3260743) (lf 3260743))) (node (node (lf 8412526040113556504708) (lf 1026926279700283456) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14966972615) (lf 1117018059967332436) (lf 14966972615) (lf 14966972615)) (node (lf 1657386792661942320) (lf 1103496271471706186) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 3506553) (lf 8191246162823429537812) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1597603) (lf 100064618414134) (lf 936839987327189024) (lf 1597603)) (node (lf 99517816152213) (lf 1116991671688134708) (lf 99517816152213) (lf 99517816152213)) (node (lf 136354006220952) (lf 1103489670241091596) (lf 136354006220952) (lf 136354006220952)) (node (lf 25636552798) (lf 882795691481792520) (lf 25636552798) (lf 25636552798))) (node (node (lf 1433759) (lf 11543969850) (lf 7453376409769309945894) (lf 1433759)) (node (lf 21475369008) (lf 8634112154473037873206) (lf 21475369008) (lf 21475369008)) (node (lf 6913040483) (lf 134704670638112) (lf 6913040483) (lf 6913040483)) (node (lf 3195173) (lf 5682263784414951669772) (lf 3195173) (lf 3195173))) (node (node (lf 2214846487) (lf 1026940572009267290) (lf 999913479236993104) (lf 2214846487)) (node (lf 48933703852041) (lf 8855491103254022799424) (lf 48933703852041) (lf 48933703852041)) (node (lf 1630361895557480490) (lf 138002668585008) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3260753) (lf 936830091722407956) (lf 3260753) (lf 3260753))) (node (node (lf 1515685) (lf 123156845822036) (lf 1515685) (lf 1515685)) (node (lf 132506252353681) (lf 8412724223781565628506) (lf 132506252353681) (lf 132506252353681)) (node (lf 1666396739890462770) (lf 76967961526280) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 9060384779) (lf 107756703186966) (lf 9060384779) (lf 9060384779)))) (node (node (node (lf 13221798021) (lf 123154362794056) (lf 972885277557686304) (lf 13221798021)) (node (lf 105015777091763) (lf 8855446060660679245876) (lf 105015777091763) (lf 105015777091763)) (node (lf 1126020317460381850) (lf 16441933846) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3285391) (lf 1071947978161569800) (lf 3285391) (lf 3285391))) (node (node (lf 14161191059) (lf 1026919681288339508) (lf 118759604551728) (lf 14161191059)) (node (lf 13356277955) (lf 117653516222522) (lf 13356277955) (lf 13356277955)) (node (lf 15772442787) (lf 1130514568150859812) (lf 15772442787) (lf 15772442787)) (node (lf 3211569) (lf 738667307118805004) (lf 3211569) (lf 3211569))) (node (node (lf 6644080675) (lf 98967589912628) (lf 8191327260602071187536) (lf 6644080675)) (node (lf 14027415749) (lf 1035947767908483144) (lf 14027415749) (lf 14027415749)) (node (lf 15906676909) (lf 134705074077790) (lf 15906676909) (lf 15906676909)) (node (lf 3440993) (lf 828753600833699860) (lf 3440993) (lf 3440993))) (node (node (lf 95119232770189) (lf 1026943871886327904) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704933445) (lf 9150666053121420951658) (lf 5704933445) (lf 5704933445)) (node (lf 2040053) (lf 738671705165299720) (lf 2040053) (lf 2040053)) (node (lf 119856969080922) (lf 999890383049900054) (lf 119856969080922) (lf 119856969080922)))) (node (node (node (lf 352267) (lf 981902375571374166) (lf 972867685371478052) (lf 352267)) (node (lf 136901614297241) (lf 1116992771199549494) (lf 136901614297241) (lf 136901614297241)) (node (lf 123710025195735) (lf 138002265882646) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178765) (lf 12752191496) (lf 3178765) (lf 3178765))) (node (node (lf 10256632915856606773254) (lf 123155503644730) (lf 111063426596938) (lf 10256632915856606773254)) (node (lf 11953868501719538221060) (lf 1117018059967332410) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 65428391780423) (lf 1130511269750145062) (lf 65428391780423) (lf 65428391780423)) (node (lf 3391803) (lf 6125057699778824273932) (lf 3391803) (lf 3391803))) (node (node (lf 1315106069256880132) (lf 1116992774689718326) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5436465223) (lf 1117021358502264904) (lf 5436465223) (lf 5436465223)) (node (lf 110620845065368920025317422) (lf 1103496271069052996) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3342703) (lf 104465953882132) (lf 3342703) (lf 3342703))) (node (node (lf 7449468967) (lf 8412535051706494795828) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151174) (lf 16844718088) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130743) (lf 93461307113480) (lf 16712130743) (lf 16712130743)) (node (lf 117659288002646) (lf 111063425695766) (lf 117659288002646) (lf 117659288002646))))) (node (node (node (node (lf 1138821) (lf 1008905281637974068) (lf 882790193923620890) (lf 1138821)) (node (lf 12282405043) (lf 1026919677798449204) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882121) (lf 1130484879725854732) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056429) (lf 12750946312) (lf 2056429) (lf 2056429))) (node (node (lf 9961593105864873558022) (lf 1080989262411497483) (lf 882806693175001126) (lf 9961593105864873558022)) (node (lf 12685058221) (lf 8486466144289054965814) (lf 12685058221) (lf 12685058221)) (node (lf 53332287299617) (lf 134701314785312) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326231) (lf 909835981346619400) (lf 3326231) (lf 3326231))) (node (node (lf 981871590588432522) (lf 119856968712276) (lf 999917876880851032) (lf 981871590588432522)) (node (lf 1035945575395639430) (lf 8043744292016778559552) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16712081639) (lf 1103503965905731626) (lf 16712081639) (lf 16712081639)) (node (lf 3424585) (lf 7969876222341210996748) (lf 3424585) (lf 3424585))) (node (node (lf 56628540203047) (lf 1116998272247857216) (lf 56628540203047) (lf 56628540203047)) (node (lf 53331750412361) (lf 1080992560946430036) (lf 53331750412361) (lf 53331750412361)) (node (lf 17248952559) (lf 1103503968053215306) (lf 17248952559) (lf 17248952559)) (node (lf 3416479) (lf 8781559987581718446100) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483101701) (lf 125351036928007) (lf 118753161773088) (lf 2483101701)) (node (lf 9002857885867424759972) (lf 8634040095779488186420) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376087579) (lf 1130514566540247052) (lf 6376087579) (lf 6376087579)) (node (lf 17249018049) (lf 972867685371379720) (lf 17249018049) (lf 17249018049))) (node (node (lf 14026940557) (lf 119858311397466) (lf 8781541983078813581350) (lf 14026940557)) (node (lf 1153027620231151800) (lf 1053947873035026490) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7181492323) (lf 1103473179177041956) (lf 7181492323) (lf 7181492323)) (node (lf 3162407) (lf 6272559594774731063308) (lf 3162407) (lf 3162407))) (node (node (lf 6375596055) (lf 1035953268822163556) (lf 7674737355146901635140) (lf 6375596055)) (node (lf 1663051) (lf 125351037141064) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234498250) (lf 134706147213360) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3391829) (lf 7674539170375017906196) (lf 3391829) (lf 3391829))) (node (node (lf 10994520702000933650442) (lf 131952938975316) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6107603027) (lf 8855491117547673960538) (lf 6107603027) (lf 6107603027)) (node (lf 2007219) (lf 101164465094664) (lf 2007219) (lf 2007219)) (node (lf 125353386082315) (lf 122052099178518) (lf 125353386082315) (lf 125353386082315)))) (node (node (node (lf 188423) (lf 131950455947336) (lf 936857579513495584) (lf 188423)) (node (lf 9076653869361651925158) (lf 8855464075059188760628) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 191321466421332) (lf 134701314785302) (lf 191321466421332) (lf 191321466421332)) (node (lf 3350935) (lf 891806189405683720) (lf 3350935) (lf 3350935))) (node (node (lf 1220629) (lf 1116991673835913268) (lf 972885277557686320) (lf 1220629)) (node (lf 13624729795) (lf 126450682986554) (lf 13624729795) (lf 13624729795)) (node (lf 195719848542244) (lf 1103503965503078436) (lf 195719848542244) (lf 195719848542244)) (node (lf 3326257) (lf 891789696731103244) (lf 3326257) (lf 3326257))) (node (node (lf 11476967587) (lf 1053941280394788916) (lf 11476967587) (lf 11476967587)) (node (lf 15906463885) (lf 1026943867054456904) (lf 15906463885) (lf 15906463885)) (node (lf 7584211051) (lf 134703329296452) (lf 7584211051) (lf 7584211051)) (node (lf 3391845) (lf 7674593213570546450452) (lf 3391845) (lf 3391845))) (node (node (lf 846771849111306380) (lf 1117015864433901664) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5973385237) (lf 137998641561608) (lf 5973385237) (lf 5973385237)) (node (lf 991351) (lf 104463536914440) (lf 991351) (lf 991351)) (node (lf 131951596986480) (lf 107756703318038) (lf 131951596986480) (lf 131951596986480)))) (node (node (node (lf 1400971) (lf 1080981567373705302) (lf 891817190830424100) (lf 1400971)) (node (lf 12416622745) (lf 963870381587365942) (lf 12416622745) (lf 12416622745)) (node (lf 122610245099727) (lf 134705073340438) (lf 122610245099727) (lf 122610245099727)) (node (lf 3293453) (lf 114361557975048) (lf 3293453) (lf 3293453))) (node (node (lf 84023517546408279781031942) (lf 131951596798010) (lf 130854635896942) (lf 84023517546408279781031942)) (node (lf 1630279) (lf 1080992560946430010) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219110) (lf 1103496269055787046) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3350935) (lf 828753600296828940) (lf 3350935) (lf 3350935))) (node (node (lf 15369281699) (lf 119858310889530) (lf 15369281699) (lf 15369281699)) (node (lf 6375989323) (lf 1035945568885194836) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994831) (lf 1130525565414785092) (lf 131407411994831) (lf 131407411994831)) (node (lf 3457393) (lf 936849887495585812) (lf 3457393) (lf 3457393))) (node (node (lf 12819226791) (lf 98961684119604) (lf 12819226791) (lf 12819226791)) (node (lf 122610110881991) (lf 16845881352) (lf 122610110881991) (lf 122610110881991)) (node (lf 1117028512710705334) (lf 107756703105032) (lf 1117028512710705334) (lf 1117028512710705334)) (node (lf 125355869397092) (lf 130854635290646) (lf 125355869397092) (lf 125355869397092)))))) (node (node (node (node (node (lf 548869) (lf 128654404313194) (lf 1071964470836232214) (lf 548869)) (node (lf 167130062790702) (lf 1116991671687921716) (lf 167130062790702) (lf 167130062790702)) (node (lf 999917878962176198) (lf 134703730999304) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 25233924184) (lf 122052099096584) (lf 25233924184) (lf 25233924184))) (node (node (lf 147335430619140) (lf 1080983766396960858) (lf 7674737337554715590692) (lf 147335430619140)) (node (lf 136902151184537) (lf 1053942375476953142) (lf 136902151184537) (lf 136902151184537)) (node (lf 1008928926708908190) (lf 1130494776270176282) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260687) (lf 108864402407432) (lf 3260687) (lf 3260687))) (node (node (lf 118759605084308) (lf 1026926278358106176) (lf 1071964475802632260) (lf 118759605084308)) (node (lf 56630687899719) (lf 981890277923422272) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911047) (lf 1130525563401519142) (lf 16040911047) (lf 16040911047)) (node (lf 3522881) (lf 999876089398820876) (lf 3522881) (lf 3522881))) (node (node (lf 15369347237) (lf 131952938975290) (lf 15369347237) (lf 15369347237)) (node (lf 14027448523) (lf 1080983764853276756) (lf 14027448523) (lf 14027448523)) (node (lf 1080995317913600174) (lf 1103496271203270726) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3539315) (lf 7674728321559367811092) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1335431) (lf 1053941275965161483) (lf 999903581216423962) (lf 1335431)) (node (lf 819754100241744018) (lf 963869282075836468) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 136904298930391) (lf 1103473177566429196) (lf 136904298930391) (lf 136904298930391)) (node (lf 2007277) (lf 118753161641992) (lf 2007277) (lf 2007277))) (node (node (lf 1695889) (lf 1117019159478976523) (lf 999900283486847014) (lf 1695889)) (node (lf 864796144030826654) (lf 8855419040162426601526) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 141302345441489) (lf 16443179040) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326235) (lf 972888576092618760) (lf 3326235) (lf 3326235))) (node (node (lf 10335977612) (lf 131951596798036) (lf 1071964476205285444) (lf 10335977612)) (node (lf 40136939708425) (lf 8855419045659984740416) (lf 40136939708425) (lf 40136939708425)) (node (lf 2040049) (lf 16443228208) (lf 2040049) (lf 2040049)) (node (lf 3244363) (lf 747678904554274836) (lf 3244363) (lf 3244363))) (node (node (lf 15503515811) (lf 125355869110344) (lf 15503515811) (lf 15503515811)) (node (lf 1513271053890756686) (lf 9150566962934502342742) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1153054011731837136) (lf 1130525566220091472) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3473791) (lf 104463939616790) (lf 3473791) (lf 3473791)))) (node (node (node (lf 2483200005) (lf 131948912001035) (lf 118759604551712) (lf 2483200005)) (node (lf 30239992635415) (lf 8486484157588052852788) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909840411) (lf 1103472078591655956) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162371) (lf 104464745021448) (lf 3162371) (lf 3162371))) (node (node (lf 5570207763) (lf 131952939303024) (lf 891806189405732906) (lf 5570207763)) (node (lf 4765294659) (lf 119852807815226) (lf 4765294659) (lf 4765294659)) (node (lf 15772459235) (lf 134702523777060) (lf 15772459235) (lf 15772459235)) (node (lf 3326247) (lf 7305577262904345001996) (lf 3326247) (lf 3326247))) (node (node (lf 158333969637406) (lf 1080990364607578214) (lf 8191327254005001420868) (lf 158333969637406)) (node (lf 14698537163) (lf 1026938369496236104) (lf 14698537163) (lf 14698537163)) (node (lf 16175177963) (lf 134703463465030) (lf 16175177963) (lf 16175177963)) (node (lf 3490135) (lf 936830091722489876) (lf 3490135) (lf 3490135))) (node (node (lf 129204361715875) (lf 1117010366875762774) (lf 129204361715875) (lf 129204361715875)) (node (lf 102157552558725185994768402) (lf 8855473106447699329120) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2056419) (lf 936825693675814920) (lf 2056419) (lf 2056419)) (node (lf 11543969927) (lf 972867685371379734) (lf 11543969927) (lf 11543969927)))) (node (node (node (lf 145136138895364) (lf 126452897726548) (lf 999913472794427424) (lf 145136138895364)) (node (lf 12416639157) (lf 8855491096656953032756) (lf 12416639157) (lf 12416639157)) (node (lf 6376087639) (lf 16443179030) (lf 6376087639) (lf 6376087639)) (node (lf 3383707) (lf 12751077384) (lf 3383707) (lf 3383707))) (node (node (lf 12147925139) (lf 1053942378564239414) (lf 999907975236206640) (lf 12147925139)) (node (lf 8338874188302428700867) (lf 1026940568519524410) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789637) (lf 134701314867238) (lf 15369789637) (lf 15369789637)) (node (lf 3522869) (lf 738667307118886924) (lf 3522869) (lf 3522869))) (node (node (lf 15235080355) (lf 963870387358842934) (lf 15235080355) (lf 15235080355)) (node (lf 129756332376260) (lf 1053967664244621384) (lf 129756332376260) (lf 129756332376260)) (node (lf 7584210991) (lf 134704134602832) (lf 7584210991) (lf 7584210991)) (node (lf 3424615) (lf 7231889370199221420052) (lf 3424615) (lf 3424615))) (node (node (lf 1062952877763625100) (lf 1117021361992040554) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 52232775721031) (lf 134701180551176) (lf 52232775721031) (lf 52232775721031)) (node (lf 974935) (lf 972858889278226440) (lf 974935) (lf 974935)) (node (lf 100067101958198) (lf 107764488110102) (lf 100067101958198) (lf 100067101958198))))) (node (node (node (node (lf 286731) (lf 136350985551883) (lf 999907975236206614) (lf 286731)) (node (lf 167133284139057) (lf 8412580087702768582708) (lf 167133284139057) (lf 167133284139057)) (node (lf 1108007568553951430) (lf 134704670638088) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249018041) (lf 104463939616776) (lf 17249018041) (lf 17249018041))) (node (node (lf 1155205) (lf 1026943867054456839) (lf 8191291207615796346916) (lf 1155205)) (node (lf 172627285393434) (lf 981884780365381686) (lf 172627285393434) (lf 172627285393434)) (node (lf 6510338137) (lf 138001461231642) (lf 6510338137) (lf 6510338137)) (node (lf 3227925) (lf 122058542137352) (lf 3227925) (lf 3227925))) (node (node (lf 50031738740763) (lf 123155503644744) (lf 999907981276201030) (lf 50031738740763)) (node (lf 98531217785703672605851654) (lf 963875879145603136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526567) (lf 138001058709546) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162439) (lf 936849886958714892) (lf 3162439) (lf 3162439))) (node (node (lf 125906229502117) (lf 963875884916981824) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893198023) (lf 1117015860944044116) (lf 13893198023) (lf 13893198023)) (node (lf 62129856716849) (lf 1130525565549002822) (lf 62129856716849) (lf 62129856716849)) (node (lf 3424633) (lf 7453376399873705295892) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1597579) (lf 1116991672695062580) (lf 101166210138144) (lf 1597579)) (node (lf 169328347856916) (lf 1035926877187506228) (lf 169328347856916) (lf 169328347856916)) (node (lf 136354476007638) (lf 134702523580428) (lf 136354476007638) (lf 136354476007638)) (node (lf 7986864223) (lf 90163174998024) (lf 7986864223) (lf 7986864223))) (node (node (lf 1302663) (lf 1117021358502264843) (lf 7674728331454972461094) (lf 1302663)) (node (lf 864796144030826654) (lf 9150593966940080570422) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 140752589668560) (lf 138001997414432) (lf 140752589668560) (lf 140752589668560)) (node (lf 3277089) (lf 999917870841004040) (lf 3277089) (lf 3277089))) (node (node (lf 12617678988) (lf 1026938372986011734) (lf 1071965575716913222) (lf 12617678988)) (node (lf 48933703852101) (lf 8634103152771341254720) (lf 48933703852101) (lf 48933703852101)) (node (lf 1630363545429098570) (lf 138001997414448) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3178833) (lf 882786895388655636) (lf 3178833) (lf 3178833))) (node (node (lf 12416508069) (lf 136350985551944) (lf 12416508069) (lf 12416508069)) (node (lf 16175079633) (lf 8486529212276024311894) (lf 16175079633) (lf 16175079633)) (node (lf 811091) (lf 1130534363252768862) (lf 811091) (lf 811091)) (node (lf 11543830539) (lf 3221487638) (lf 11543830539) (lf 11543830539)))) (node (node (node (lf 13221601413) (lf 117653516124167) (lf 891820483057057824) (lf 13221601413)) (node (lf 1396180759362289686) (lf 8412724202890844700724) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1126021967331868874) (lf 138001461182484) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227907) (lf 936839987327189000) (lf 3227907) (lf 3227907))) (node (node (lf 5570256915) (lf 963869286505037876) (lf 7969930282029413957674) (lf 5570256915)) (node (lf 5570617411) (lf 128649974579258) (lf 5570617411) (lf 5570617411)) (node (lf 15504007363) (lf 1130511269615927332) (lf 15504007363) (lf 15504007363)) (node (lf 3260715) (lf 8191020978444014092300) (lf 3260715) (lf 3260715))) (node (node (lf 2617548835) (lf 98967589699636) (lf 8781623065464292442182) (lf 2617548835)) (node (lf 15772377291) (lf 1117010363385823304) (lf 15772377291) (lf 15772377291)) (node (lf 1974509) (lf 134704134553680) (lf 1974509) (lf 1974509)) (node (lf 3277151) (lf 7674584206371291693076) (lf 3277151) (lf 3277151))) (node (node (lf 1053936882281627786) (lf 1053962171115716698) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14698569923) (lf 9150666047623862812768) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 81365337014280) (lf 1859763) (lf 1859763)) (node (lf 10201653320) (lf 891803990382395414) (lf 10201653320) (lf 10201653320)))) (node (node (node (lf 1138699) (lf 131948912214027) (lf 7969741127546529169444) (lf 1138699)) (node (lf 106115288719513) (lf 1008906378532044854) (lf 106115288719513) (lf 106115288719513)) (node (lf 6376054863) (lf 138001863180310) (lf 6376054863) (lf 6376054863)) (node (lf 3260681) (lf 114354578391048) (lf 3260681) (lf 3260681))) (node (node (lf 12147925125) (lf 10201235514) (lf 1071975465952673840) (lf 12147925125)) (node (lf 55531042021443) (lf 1026943867054456890) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892455) (lf 134702926446630) (lf 1892455) (lf 1892455)) (node (lf 3473719) (lf 909804095509102604) (lf 3473719) (lf 3473719))) (node (node (lf 1351717) (lf 1035927981396901942) (lf 1351717) (lf 1351717)) (node (lf 129756332327052) (lf 1080990361923141704) (lf 129756332327052) (lf 129756332327052)) (node (lf 7449960495) (lf 138003609010270) (lf 7449960495) (lf 7449960495)) (node (lf 3457387) (lf 909808493555744788) (lf 3457387) (lf 3457387))) (node (node (lf 7449485359) (lf 819754093865517108) (lf 7449485359) (lf 7449485359)) (node (lf 47834326425623) (lf 134701583253512) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 2147663880) (lf 7986667575) (lf 7986667575)) (node (lf 11543314439) (lf 118759604551702) (lf 11543314439) (lf 11543314439))))) (node (node (node (node (lf 548899) (lf 98961684070411) (lf 999913472794427414) (lf 548899)) (node (lf 3959873587) (lf 963869282075738164) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882133) (lf 134706147213320) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056427) (lf 91262015504392) (lf 2056427) (lf 2056427))) (node (node (lf 385055) (lf 1035951066443415563) (lf 891803990382477350) (lf 385055)) (node (lf 12953559221) (lf 1053942375477051446) (lf 12953559221) (lf 12953559221)) (node (lf 53332689952801) (lf 1130534358689366042) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227927) (lf 936856480001851400) (lf 3227927) (lf 3227927))) (node (node (lf 14698143899) (lf 131951596798024) (lf 972891881070067792) (lf 14698143899)) (node (lf 127008023044291) (lf 1053947873035190336) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175128805) (lf 1103496269324222506) (lf 16175128805) (lf 16175128805)) (node (lf 3293511) (lf 909831587729326092) (lf 3293511) (lf 3293511))) (node (node (lf 1368103) (lf 1035933478955040832) (lf 1368103) (lf 1368103)) (node (lf 16040714439) (lf 1053968763756265556) (lf 16040714439) (lf 16040714439)) (node (lf 202317723467824) (lf 1130517869235929162) (lf 202317723467824) (lf 202317723467824)) (node (lf 3539321) (lf 8781541973183208931348) (lf 3539321) (lf 3539321)))) (node (node (node (lf 7158066364012550996100) (lf 9060286522) (lf 972868784883023904) (lf 7158066364012550996100)) (node (lf 103916265447589) (lf 8265105214304626065460) (lf 103916265447589) (lf 103916265447589)) (node (lf 1117015867454570648) (lf 1103490769752735756) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 25636487262) (lf 891802890870751240) (lf 25636487262) (lf 25636487262))) (node (node (lf 1695903) (lf 11543969864) (lf 7674737338654227218470) (lf 1695903)) (node (lf 21475368992) (lf 8855473083357955145782) (lf 21475368992) (lf 21475368992)) (node (lf 7181475939) (lf 134705073340448) (lf 7181475939) (lf 7181475939)) (node (lf 3227941) (lf 666609712812425228) (lf 3227941) (lf 3227941))) (node (node (lf 6375612447) (lf 1035947771264024666) (lf 1071971073275052112) (lf 6375612447)) (node (lf 12101460473106039095364) (lf 117653516222536) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 130307900137643) (lf 134704670638128) (lf 130307900137643) (lf 130307900137643)) (node (lf 3342673) (lf 972858889278242836) (lf 3342673) (lf 3342673))) (node (node (lf 12349391012) (lf 125355869110356) (lf 12349391012) (lf 12349391012)) (node (lf 1080987069898670224) (lf 9150593986731289870426) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023669) (lf 747674506507681800) (lf 2023669) (lf 2023669)) (node (lf 117656804573195) (lf 108856349032470) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 882795696851353733) (lf 125353386082376) (lf 999906875724562464) (lf 882795696851353733)) (node (lf 105015777091751) (lf 9150593965840568942644) (lf 105015777091751) (lf 105015777091751)) (node (lf 794715) (lf 16844587030) (lf 794715) (lf 794715)) (node (lf 3293443) (lf 93461709930504) (lf 3293443) (lf 3293443))) (node (node (lf 12013756563) (lf 1035926880543096884) (lf 118760007204912) (lf 12013756563)) (node (lf 13624713411) (lf 119852807913530) (lf 13624713411) (lf 13624713411)) (node (lf 8634112179769926238370) (lf 1103496268921569316) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3244337) (lf 747674506507763724) (lf 3244337) (lf 3244337))) (node (node (lf 2886000675) (lf 981883686356729908) (lf 8781623070961850581072) (lf 2886000675)) (node (lf 15906513099) (lf 1053962166686400584) (lf 15906513099) (lf 15906513099)) (node (lf 1941677) (lf 138003608961118) (lf 1941677) (lf 1941677)) (node (lf 3490145) (lf 7231871355800711905300) (lf 3490145) (lf 3490145))) (node (node (lf 103915460059277) (lf 1035951071141085280) (lf 103915460059277) (lf 103915460059277)) (node (lf 5704933397) (lf 134699569741832) (lf 5704933397) (lf 5704933397)) (node (lf 2007269) (lf 747678904554258440) (lf 2007269) (lf 2007269)) (node (lf 123155503964256) (lf 104465013489686) (lf 123155503964256) (lf 123155503964256)))) (node (node (node (lf 614411) (lf 1008923973335646294) (lf 891813892295540772) (lf 614411)) (node (lf 12953526453) (lf 864791188845625398) (lf 12953526453) (lf 12953526453)) (node (lf 123710025195727) (lf 134704133701654) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195149) (lf 107764488110088) (lf 3195149) (lf 3195149))) (node (node (lf 10256777031044682629126) (lf 125354526933050) (lf 114361961480272) (lf 10256777031044682629126)) (node (lf 15369543875) (lf 1053968763756265530) (lf 15369543875) (lf 15369543875)) (node (lf 61029808136231) (lf 1103490771497566246) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440955) (lf 828752500785184780) (lf 3440955) (lf 3440955))) (node (node (lf 10773348927598900822020) (lf 105564659515450) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 6376005711) (lf 1117024657037197384) (lf 6376005711) (lf 6376005711)) (node (lf 132507192090855) (lf 1130517868833275972) (lf 132507192090855) (lf 132507192090855)) (node (lf 3375473) (lf 882806691967041556) (lf 3375473) (lf 3375473))) (node (node (lf 11745452199) (lf 8633895980591412068404) (lf 11745452199) (lf 11745452199)) (node (lf 103367511405016791359471638) (lf 16443179016) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577781975) (lf 3221405704) (lf 16577781975) (lf 16577781975)) (node (lf 117659287601163) (lf 114361960628246) (lf 117659287601163) (lf 117659287601163))))) (node (node (node (node (lf 1204357) (lf 1026919677798285319) (lf 828753601236353050) (lf 1204357)) (node (lf 12148170915) (lf 1035926877187407924) (lf 12148170915) (lf 12148170915)) (node (lf 53332287332425) (lf 134699569823756) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056381) (lf 107756703186952) (lf 2056381) (lf 2056381))) (node (node (lf 1187979) (lf 1117018060974129252) (lf 891813892429758502) (lf 1187979)) (node (lf 1548469) (lf 8634040096878999814198) (lf 1548469) (lf 1548469)) (node (lf 12986944728738332016672) (lf 137999849668640) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3195163) (lf 936857579513495560) (lf 3195163) (lf 3195163))) (node (node (lf 10403094669) (lf 123155503644756) (lf 1071975470918910040) (lf 10403094669)) (node (lf 1035945575865442438) (lf 8265123235300205346880) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1974503) (lf 1130525563669954602) (lf 1974503) (lf 1974503)) (node (lf 3457353) (lf 7969903243938975268876) (lf 3457353) (lf 3457353))) (node (node (lf 10846928735012479320070) (lf 11543412808) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 62127843434569) (lf 1117021358502264916) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194321) (lf 1130525565817438282) (lf 16175194321) (lf 16175194321)) (node (lf 3359103) (lf 8191291198819703324692) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4630585349) (lf 125351036928011) (lf 12752191520) (lf 4630585349)) (node (lf 9002857885867424759956) (lf 8855401024664405458996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6107586635) (lf 1103496267310956556) (lf 6107586635) (lf 6107586635)) (node (lf 17248952545) (lf 999889283538255880) (lf 17248952545) (lf 17248952545))) (node (node (lf 13959831692) (lf 123156846280800) (lf 7969903258232626429990) (lf 13959831692)) (node (lf 140750441922748) (lf 1080969471201902650) (lf 140750441922748) (lf 140750441922748)) (node (lf 6913024067) (lf 1130494776941264932) (lf 6913024067) (lf 6913024067)) (node (lf 3211559) (lf 666609713886167052) (lf 3211559) (lf 3211559))) (node (node (lf 12819095707) (lf 1053967667331678308) (lf 7969885260326791331908) (lf 12819095707)) (node (lf 12175256455500754599946) (lf 128649974677576) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9224444023324234498218) (lf 138004682096688) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3490133) (lf 8191048004439824875540) (lf 3490133) (lf 3490133))) (node (node (lf 10994736874783047434250) (lf 136350985551956) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5704933395) (lf 8486529217773582450784) (lf 5704933395) (lf 5704933395)) (node (lf 2056439) (lf 104462999977992) (lf 2056439) (lf 2056439)) (node (lf 126452897726475) (lf 747687700647411734) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 319495) (lf 136348502523976) (lf 972886377069330464) (lf 319495)) (node (lf 1107986675685277862) (lf 9150611980239078457396) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1826911) (lf 137999849668630) (lf 1826911) (lf 1826911)) (node (lf 3449251) (lf 909820588183601160) (lf 3449251) (lf 3449251))) (node (node (lf 46732801122323) (lf 100065759264822) (lf 999906875724562480) (lf 46732801122323)) (node (lf 14161600707) (lf 128649974677562) (lf 14161600707) (lf 14161600707)) (node (lf 1603336999258325028) (lf 1130525563267301412) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375413) (lf 936825693675896844) (lf 3375413) (lf 3375413))) (node (node (lf 12013838499) (lf 1080962878159061044) (lf 12013838499) (lf 12013838499)) (node (lf 15906513093) (lf 1053965465221333064) (lf 15906513093) (lf 15906513093)) (node (lf 7584211047) (lf 138001864179780) (lf 7584211047) (lf 7584211047)) (node (lf 3424613) (lf 8191102047635353419796) (lf 3424613) (lf 3424613))) (node (node (lf 1062952877763674276) (lf 1053967668673855588) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 48933972254741) (lf 16441851912) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147495) (lf 882786895388639240) (lf 8121147495) (lf 8121147495)) (node (lf 136349643497592) (lf 108856349163542) (lf 136349643497592) (lf 136349643497592)))) (node (node (node (lf 1663115) (lf 1117010364392734806) (lf 936853187104210980) (lf 1663115)) (node (lf 16711622837) (lf 981884780365283382) (lf 16711622837) (lf 16711622837)) (node (lf 122610245099679) (lf 138003608223766) (lf 122610245099679) (lf 122610245099679)) (node (lf 3326221) (lf 118759604551688) (lf 3326221) (lf 3326221))) (node (node (lf 119309428007061) (lf 136349643374650) (lf 891820490707484740) (lf 119309428007061)) (node (lf 47833655337027) (lf 1117021358502264890) (lf 47833655337027) (lf 47833655337027)) (node (lf 13208400238163494748198) (lf 1130517866820010022) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375425) (lf 7305658327697637818380) (lf 3375425) (lf 3375425))) (node (node (lf 125905692565667) (lf 123156845822010) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449731147) (lf 1053959967663112276) (lf 7449731147) (lf 7449731147)) (node (lf 131407411994799) (lf 1103512763743715396) (lf 131407411994799) (lf 131407411994799)) (node (lf 3482023) (lf 1071957876316946452) (lf 3482023) (lf 3482023))) (node (node (lf 16040452263) (lf 981883680853540916) (lf 16040452263) (lf 16040452263)) (node (lf 135804653084887) (lf 134703328296968) (lf 135804653084887) (lf 135804653084887)) (node (lf 2039929) (lf 108856348950536) (lf 2039929) (lf 2039929)) (node (lf 126455381024870) (lf 891820483057057814) (lf 126455381024870) (lf 126455381024870)))))))
set_option maxRecDepth 524288 in
private def p32020 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb0c15482ad048a050c09f8d2500ea3234634400983e601d490d91f703fa06bc12b82a905620acc0a18095001234fe6628bf524523192004c0750011025630c8617012a0dfc1c283831a7e46546c7521598b6486c8fb9214a48303040649209191148fe033800301e948f6105809ca477020c10392398cee48de3cd86d4a46b01fc1c380baa46748bc04e522da45a0272918c7890d2d48be34b91df8f121a12646c05d03de32348ef80c9245b1a1c8c780f498b706c462d420b8d12082c36dc6590db548ae09c813b18fd3536003830e801307bc30c8617040e4794369800900ba01843248c6118e61b248ca81bf0a5a31d266fc07300ea322262dc1fd0c3e186c62d82ad0562095c1614c9b991204e46304c858f321a4a62dc1fd00f234841558131028604fc90a807503e6353462d8c851936337c1c2920c9a9b0aac0fe80791a4248540f98075028604c46a68c651a760e149148bf4a41b0174906522980ba00f4913c067244b02748f0d1e10cd1353615581fd00f2348490a8151028604c40d98d4ca43f0fc407e4d4d83e601d46a686d30c921a048efcc691aae01741c2809c9a9b07cc104858f18d2354402e91df06b2353290ac1b31a1d47ae3b886a2a3bf07cc03a837f0a5a356e0df91df0d95333e6678be9064e334a69fc1f300ea34c46cf838523c9348630b8d208557187c30e86171ab6487c03c82ab19c607f40ef8d2182c60742671d1eb19c5342e8c9820699c734fc1558ce31a16053c90f80791ab6187c30e861703be07e40e880312412325c0398c1903f2185c90f807903a2009c90a837123b602ec0a18dae983307b402f809d23ca1a14159865105521b04122819e8557487c6ad81d51a4234fc03a81eb183204c40a18daf1902476c02e809d0d0a194436082ab1a164794903d1e70566091415442ab983204c490f8d5b03aa348403a8d3f03d6050c6d791db1902017404e86810c921b4c10382b305560aa28ffd1ff0d79306665d8c19243e356c0ea8d2123f207f468581571a7e07ac03a920705520acc6c05207a43e356c69f81d51a42055c0f58245240e3202911c2072326067a910c7990d7947e630f861b056247e4156521fa436356a90ec79b0d3d486e30f861d0c2e48660f181e700fa07e490b52159ab6187c30e8617013e029490a81e303ce485e0ae81d0a42b022c6ad4da98f321c3a394c37500c204ec04e86810d0a1924328872f0e260e8c230830c8cab1e6c341400b82261a7c351864d0caa1a0c394809d00160cfa6adcda91ab5484e35187710e5148463548148a41f1af43cc86a8a41702748f086a89b5336a469f51e98c9219a40334da9a3ee34846d48cbb1832016c8f481eb00ea482c0a1813f1b5e320464b91db241b032404e86810d061a14324864d0ca21aa434f86970292044c23080f6a41707ac03a82b1055a095c1598d0b02ae3602904c13f23a136a68fb8d2100ea07a40fe8d0b1a7e055c90482a9056632ec60c8d81a3d2017c0a386a90d5a1abc32486510caa1a0435e866d0db202740d0806d00ce08342778305073e00fc6c98da922f23602904d1f71a4207f4685815703d209146408c191976481e02f819f0d7a192433491e9240e000c033520780be03d40cf8699240b1dc4361520381ea019c900c69323ff1e6433451fd8d561a363cd868ca3f71e843c051f984da0b0a8fbc61723db01f48f651f580f201ec09551f38cb21b128f8c7a30ed71e743b551ef8d8a027432c8688a3db07e40e651eb997647a609a8c80a3cf055c0cf51e5840e478e04e86d323c31e6434051df8c9a4776341809ca3b7186430b838106fa47666c991951b45475e051877d814a0ac2330c6610ef947562ee86670c65474e4d18459133d474630c91b180f604728b2c5dd22c90aae12b8d5a85530aac05a82a88de3185c100858b016e0ab2332c6650de1059e8d886f282cb05940b385d2a35b46b44ea46638cc61e528e7d1b90ccf199c3cf51cd81120dba8e5c5df0c0147262ee8634a35346a437951c7842a471630291c3845e47063c686e18f3a1b8232fc78f0cbe1c0c15a46678cce1e2c30251bf853e18b28dec5eb060e0fd28ddc5dd0c09057e0af8036a37317a431a51b7856e093c8dac6ff0dd31e8437446e38dc60adc32f8702a3671e7c8d8c7a10dbd46be109822ea35b116c4db51ab8c7a175414286148f0b1e142da51a98f421e2a8d3c65f0dda093a3a0c7a10e8146963c886e28b33166431651a3806200cc26b51a18b8e16e48b8519f83f207228cec1f703951c2e17a80190e161e64323519b8a960d3c1b351998c6216443cf87a10eed465e2f4824c83a705740e981c8a32b01fc1c782dd06a5464e35e87990da5464638a918f8ee21a628c6c065071e0c6c8c5c5030a16174a0b0c0ad016600da0afc15f02c2174a203c5f7080e01941c7831aa31301941c78318a30f0e6405d518586e60e9a3a5c7990e95460e1c583b6a3031c3c8bfc7990e5d103620685c3080d45f6252862ca2f730242238c14a2f30e24242c06505aa0c6a240c485016e12028bbc389063106060c98181006d45d6150862ca2e717242dd9171853618b28b7c163039145b630184dd22d71e343aec79d0eb945a62e885c304e2459e0d5825ea2cb180c31991638f1645863d0879ea2bf178c302515d8b5a08b28adc217051945660b181f70359) (ReplayFast.packedGroup 6 0x1a0c6a1879b0d9606cc0df815719e12eae6548c6b0b7e186c30b85c924820e341cc83971ad235bc2578d63081e125c1f88baaa4cf34a468881eb00ea185c05c928103fe33c492c815709de06fc2c086cb0b1a499a940c20324ff06cc6a1526b812249aa93ec651191d201e30f861d0c2e01f403c81e3100d49ee04881e6a4f347041165277875e169a93ac58d0b0549ce2f384650c6949c610a822ca4df35941bf8d70a4d701ec30b926aa4db04fc158526b839e073401880b523a149962ee8602a4c700e401d8c33023e313a904c217051d45ee30b8201071a316e2cf85868f3f1e843cf91c88de7085414786f30f421e2c3014be3a2f62f8a328c6510c3e186c62d86512412172c92fc5bf04bd4936283858aa483185c687523d83d607b46725209812a187c30d82c32411487e02e8d1f1a26490409e921ea4130aa40d586f0a40f034490446518ca202528f4c2b104de0ab2328c2010c2e194405b8d0f8b16147c2c34cd98c2e160c2c5858d06e248f264dc2151935315e9368c530266315a66ac6190c2e34548ca8d12983301f40fc861703a2053460c4cd39872021601c8084999f477c8f34cc18f121b02646c6ad17d31e2433646c980be498a324c05d013a48bc07e40958c9200243648cfb055602546468be919ca01d430b8619232a33e41c18c5f03de497c64f4649801232340da8648993708b40b3828e984b1e843794be980fe186430b81f903a200d41a980b70ca30ab4326c26d0561192602f864d0d920aac04a81ef0c32185c324919519aa30240a7803d0ca208242ad8c9a8ca3017c36b86510cda019a324c6c9055602540f780090c3a186c2e385bf0a2a192466a8cd317d20e0c27b8c250b4e33642c7832b16dd30965f48cd300be0d641aa8c25199e4932324c2ab012a1b2402f81ef0012053c3248c091b0a00f464dc1a123d21af2324c2ab0c9a15a404a814f00be0aac0f786490341300616b836e8c931af432486d30cea326c660835906aa2f64600808780e201140434cc1855602540f78c0d0b1e082264dc6bd0c9219a45d9c03d00cd228e03880868c9b00242df80950d92330415485cb04be193415586171a1e228c68a8cfb00fa07e40e882ad029a04c40a1813f1b3e32541c280731831228e02e82a9048a0aac0f786190c2e171c2df807f232a14545d980b903f20d4c6728d1300660e0c27b92091146068c64d91ee9767185c30c919500fe17242df82ad016e050c1a9840f006a07445d98ce49a1f186430b8c7518c201fc0fc81d1055a00d405b835299831b2400486190c2e33046878c7518c201fc9324d0f99821b2404a80090556186430b85c70b7e481c03f91950a2a343c672926583f2074401a8c8d06a609b4930c0b70561343e2e585bf24ca097c6879260a4cb185c30c919524ca09b493081f91a2613dc4a252618c2e18648ca807f0b9216fc15880b702860d4c207803503a22ece6898d1f09ee0fc45d952078c2e345467d807d03f20744018814d191a32c4904826d026a32541588073028630641c28d9e998300243268c8c9873186430b91951871193603a86c9055602540f780090c32185c3268cfb18be327c8ca925f070633e2326c09500ea193415546c985563304296926100ee0254326c1ef02ae017c0df86c90d96192432686d30d7e481c1035265850609c4154521ba382180a660d26b24ca0aac1bf8077012a07bc90d91f719422fc409a9229036a330290dd2650c3e187490d81b503bd486e90d807924d64984155837f00ee025430b81f903a200c40a69209183249b609a8139190549ae93082ab06fe01dc04a861724d6318403e81f903a200c40a68c572412314c0998c18a4d701dc0f7852d02ae49640df855f24d31b2c933d237041149960048c8ca4c300249308ceca4c700ec03352618012498464f51c3a386180a930c2ab0012025462f837f00ee07bc92fc135036a2fb49148cbe9b0b33ec27b8d84a3c71e6c33b4d89a3c6082261ccd8906b230e292ed1610eb547ee2da91fb0eb5496e00b833ea4b301d402f81571a7e06fc35f92578f361b2a8efd1df0d81495602f8d3ea4a704cc928c09d010a1a043cc8674a49f185c2ae8af6a49b00e432c806b034219a400b86490e1e0c3a925c37f070636126a6c7190cbb027432e868a8cb31af436286490cb219a438b8d4ca4931a1404e4cdf83de186466f8c891a2634645f883830b1e2eec57c810f013a1a0434286490ca219a43898d4d9a9a01aa923c7890e25343e0fc8d0ea48b01d40f78619248a0de42c78bbb15f2082436986490d021af404e8d3f021e321a922c61919fe362469f83830d8a196438b830f06260b341f28d970722122a921c14d03a134fe0ab81a0991b187c30d85cb0b7e097c62dc2c3055130b616683f1062902561558c5b001233a40fa8095026204fc6458073191902566168079001233a41559243012a34fa921c61700e601d46458d0d23a207e490ac03103a134fe62d81f5191b34940da8d3e98d3017c30b819f23ce053468681f903a130b61558c5b001233a40fa805f243630b48fb80711a1a31a404a809c98d3055c03881f500be186430b86830d0a193432886cb0d82068427b8d2f232a34c429681be98b7186430b837f070634c48ca8d2e812b319409a8ca4801307f4004813123f10026155921518b607f430f861b0012)) (q (ReplayFast.packedGroup 6 0xab412282b3250a32e2639c58d04191ca6087807300b61ca41cd91d903d20804639869f1b2700e49284cb180fe0d4c1d9802901751ca603986190c3a185c658807f07260d4c16282d706de02048ec81e9040231cc3948d92a3b332c41c992409963111c088814523b2359410082b1055a091415992851961492e1d980baa47f01f430b81fb03a200d430c839306a5316e1c6861703f6316a394c32b0e511cfe04e803d0e7d4816286831e98e735bc6b48c33088e31ca901d1951aca14b41a151ef8d1602728eccc7f088e31d28c9d28f1a21368e30c861723b1364e30c86171ac635bc8ca84471ac9360668881f31ae1353602d80f69a4b0fc463a43458a5a0d12669cbe90e65314e30b9298828b314c0a281b31a49314e0a280b7016a185c62985871943002493f4c53828a4a3c629800918be3282657d24b1b260dec6d14ca18b1a32bc6504cbb810204aa657c05b007a019c33687890dae0822650cccb03620512640c681013931ce1ac8d6498bf4a746884c53a52e05123cec5071a5d1a7e30c861706fa0e046b291951ac519de6b881f519e1051665081450cee04c405a80a900b6185c6298c5f18fe01cc3ce8cd30d3e31840e88035195e32040fa8c6f016e02bc27784f7063631ca657c1450cee314c6508c7f016e185c05a8c5f19a61e74039813100b6162c2778c6f03da319234fc145194231fc6698c5f0f3a19dc6298073026202dc05a805b0c2e07c434f8c810b1632962778c6fa3de068234fc14518be07c46508c7f19a619dc62980730262016c6378c75088e14b404e86830f361a7c3928345002a044a637c67718a601cc09880b70152016c30c8617232a0d4c63982c505ae13dc63783271a9a0c3a650c145028631aa3cec0b50152185c0a6815703a231822b0c79d034505162b0814519511e768c9820c8ac305143ce8561195e02dc05a80a900b6185c6528c831976162c2c384ef0b1a083436b87890d82068469f92029907156404a479d828a19dc650879d190532860a18ca88f3b051465c82b3194232a23c1c79d0f0616d2650c561028a0aa41228ca1195f07b46524ca180b603246508cb1088e01cc098923f0d8a1d443528112994304c405b80b50152186430b919506a632bc01a83f103a203f4650869903e248148f34c9f810621e693e86c48ac3327c0a2c145028621e42b080b7016a185c04a858b1a0e16fc30d85c922f6141c67f84af19f2103c24b83f106562d122b0c14300b64a2c94986ad0d5e1e243b8866d0d2e1b0434386d900ce04c402d800301ee0f9405b80b5015e016c2b08cc51a7607c469f83f109de0c7c6974561800a000409880b7016a016c30b81ed041a02740d0858d0ac2161c6c052938262051a945c131191a476e02d8bb2828b21e433b8145191e03249424d1997d21b5a0a2c61f0c360afc0a248798566051443c406da44a01b20a2c677048a0aa464780c9028a04c405b80af00b6186468c81490d5a1e24336869719ea03dc1f28481251635a42508d6d07d60ccc8ed528b816e02bc195833123b7358c6af82d50631346630f8677025609141548c8f01920514098805b0c32123424083e501ee1a4c3cc866919ea34646b683fd1ac60c9c1958d5f06c235a268cc49d1ad20ccc1b08d5e99eb016c0364cd583da1a6a645c4ef0b1521e643c805b0262322c94586930f3219a409880b500b61a6c03381ed03e200f46624c8b8cee04c434d81ed191521e630f8677025604c402d86190c2e321c03980c925161a4c34b87990f1219a4350811310f233ec8ca835906b633e467f8cf5065600fc0344879888e341c0a18cf08cef04fc33b8cf125260504947929b10f2476c95048798c3216fc30d86170b9201d40388077194230a468a8cd5232a0d641f8840f095e346424b8878a5434a3c09f8d11027e498c09f929d02624a7e02d9226a53b07ac694529b828204fc6b752998a26162a8edc38523b64a5e05b80b50c2e490e284858aa47f02d4054861723ce067c901d24319411a6e02d869b0ea21b140cf8013000a480a34dc05b0ce21a6c91f51dfa3be068a94ac461029119de33b9293827e31aa669c6190c2e0df41c08c75232a31ca33bc13f00b6498c03386690cd61e643cd86810d2619dc66981ed1a51334e09f81411ade04c402d86190c2e334c62780c301ee0fc46b191951aca01dc1be809c99a704fc0a08d6f0262016c08f8c3300e202741be83770702334c6b25217a4621a8232ac019013a195432546d18ea21b42662c617198a343403e9216a5231bf438c517f874645fc340528f80fa499a646cc8d028d4a365f48678a517032407a528980ea06f2933c61724cd4a1e3d186f58f3a1bd2942c05b026a051c07a9283a4621ab2940c7710d9d49f63a8867ca4d71e3c381465d8cba1cda933c16303ee07428f0c7510cad1cfe8f080688cc7198c39f478f8f221e3a690c68901391ea63a387590f511cf63ce873c9757085411748078c32185c328880724fa34a4635805d195204d45d580b5016e05046b792671a220744690803502ba33c41a98ccb03da359403b837d24522ff2933c61700ea07ac9338d710b0e162c2c684ef1b1249641c08cf10a26358a933c38525012eae6358ca9026a017469488070c3e186430b811d00660344097926b1a22499c5d58d7125020dc41bf83531ac94a060f58075013a) (ReplayFast.packedGroup 6 0x488a035c39900e61cfc0358d071a7607b4639406b80d606e40de923d041f07c467441bd80d6051405c873f0562091415682b307260cac039805b013a1a143c487130d82083c2b081bd19f51586039805b013a1a143c48713196213bc66c420f80b634c41668cca80d702e40a2873f055a0acc1c980ad065601cc02d86170ac207440ae8c73198a07b467d8cbf007a01ac334866d0f321e2438786d71962083c2779274998b02e402d8d31198a0b3401e806b0cd21e643878ccb861a31961f88c6498e702e40a282ad0566016c04e86850f121b048f28c69828a02e41588245015a31a4674456180b6185c6868ce503da02742b08c730d011cfe05c80ad065601cc02d86171b0a34440e8815d19e234a466581ed0e7d36161c980b9065601cc02d86171aef4a7404e8681195e1e64277872f0b0616341d24443813a110c3414d49872e35221a2c2cd068931d61868015059a03f463a4d6d87e203da681cd63240635c267fc13b1add32be34287890e2632c46b24c83a3be027263fc1f123cd30e6086861f187232ba5d9c79b0e49158602d809d0d021e64334806b000a31ba221c79b0e4a0cfa188c48d0745044630b8443062204440fe924300110c465d98c831766156418886190c2e358c2b0919524dd2ece0888d710f3b08040a291f8822304442218619028a122c243848d07ca32a40998c6b0192353438cc6930f3248422b0c677022218640a2844309160f94039805b18d6032409c83a9813a48bc07b4313828a016c30b8201055a0ac42c3858b056609142c684ef0a0e1e742b08cf88623044430c81450886122c1f2848700e6016c189831124fa35c400483831a522ecc65481ef065a04cc34543118626110c088807300b60c446b883831a06337c38987890d0a0274099809519510c4618986190222051422184870c2e1c641d4837b06220cb41938d9b176601fc1a9820105ae161c63f8d768623110c189871907520dec0888619028a122c1f2810d0c3e0c441008d690dbb367c6b243118e32051402d86170b0e162c2c684ef0b3e35a469a8d6d055a0c4415986dc8e33185c0f485870b3e33fc0f68d3487530c4c0888619028a110c24583e5090e016c30b83a9065a2ecc10082ad0b0e162c159858d09de167c6b68d35062a1b7638c820d0dfa1b726b6c2c5059a46046cb4bb39ad212846b643a9822218640a2844309160f94039805b07521a2e04e86810d0a1e643c486690e26476418643a9826649041008ca88627186408881450886121c246848b07ca01cc02d837506562ecc9478d851ae200246888d2903e6163c1d487330e6e1e2437e87130d160c4c04e810f24cd36160ff8d8497670cac1ba8619022205142218487091a122c1f2807300b649146b88cdf1b5e043c5d9809c9b5f16fc17e85c70a2a4a4c6d7524586560dd402d8d8503d208040fd8d1119e2055c922830d058a0b348c08d64a48b185c38787170f321d4439786c5075206842c684ef0b0136161ba86170b0e162c2c68cbb89de32ea681c38305fa18640a2848b07ca121c02d8d03058a0b348c08d851b360c4a8c0c6190c2e45fe03f83529a070e0c30c814509160f94243805b061a0c5419684f71a0536be1c1924f19770c4c8c083a897670e0c8bf444382220e541cc8443012a358a221c11107320e2c22180951ad1110e088839907222ecc00484431ac92ece08883990716186c30e85a71ae22ecc0f9832b07220e541b88073021a016c2e385bf0c2e14546d7852d19760274087928b0abe2bf26d7c14500b634c46c2924499771a143c487130d021e64397832b00b618641668cb1061a13dc1f28ce90902163c6d74bb382220e645d9928f001234425d9c11107320e2c30d861d0b4e0cac6b88391072a0dc408685c70b7e145465d8bb3021e4a2c949c4f724ce33a2945d24f15f12ece66f807300b62ecc69892858b1e362266fc1ef03ea33a265dc05b1a1a339427b8cde9973185c1bc8cb91b4530e665d8c38a4ff0cc41d14c5383fe314a93ec6171971329602d8ca49b370cb41958d9b0942365a926c58f07494766003806a9b5f12341d44d9f86b204aa5d9c07300b6027434287890e26051430c82cd1b3e2ecc05c848b090e0f94186832d0656340e68184a119fd2ece03e86810f3219a402d861703a205745d98cbe9b3f0b3403e805b013a1a143c48713028a186430b84f7062a0f9424580b903a205346374cb983fe490a344c61703f64932088c6190c2e044421e8d9f232a363c3448d6f197236bc8ec81f3070601cc02d815709ee31ba933c61b0c3a185c1cd858f0b4e15a457e4689822210f46d786170c32367c8ca8d8f0706347c3448d6ea3b30024683468980e6051402d861700fa499c0fc8d0703a20ac40fa814d048a067c36287510d12027465cc133197135f612282b09ae30aac6b841bd80b6479a088c073028a016c30c8617022210f46cf807f232a0e4c91f83531b1e347c16282d71afa00fc19391d91b4e1ca40f481ff1a0e055c0de806b17d21b32394c07f0726186430b835300521ca42c351d9a3b20dd430b85870b16163427783a52302492a6cfc43d0886367a658c37300b60b34658524b80b632c6195830e8d7b479c35e865918e71e6427786d318e6160a63fc6190c2e32c2394c07f24950446088872918fe47661008d6e98ff31fc0a28d6f0562))) (q (q (ReplayFast.packedGroup 6 0xf1a39dc7710e9d1abe3b886ae8c971e6c325470d8f361c3235ac79b0d6916d63c385b48e731e042da445d8e9211721e3c73b078d196e39c83c68033196c00c46578cae0062329c6530031193e32780188c97192c00c46478c8e0062344c05b0d11201e02f8c7e8cef0e2433b479d80fa467239fc07d233d074e03e81d28e5f01948bb42418bb2090229fc6170a7d06b603181ac83a301f40e841c980fa07220e5c07d0395073603e81cc8e5b01f48b741cf80fa073a228c61908a1150e30b854288a7186422944558c321152227c619089d0c6e032831a89db175c27645418c2e15022a2c6170a8914f630b853c847f176411f42438bb2090a11ec5d9047918562ea8614863b019418e431f80ca0c7a18cc06506311ca616e91888e4b018c8ac471380123052387c00918211b760048c0c8d97002460446c580123012360c00917e91af60048bf08d4700245f6469f80122f8234cc00917b91a5e0048bd88d270d8c31646918aa618b2344cc8d00cd1a1e26980368d0b0a640ef46838aae077a340d2370d950c86032832085834a0435142bb8582189415d466d8dfa1cb22b0cd0b23cd110e0f68c9f23cd020e038804301050d4e00c91e10d890c4e06180f4841f00245fc420b85aa0bea0dec00917f9027604e858f0415068602f81a0828b1a1c04e406b8086494a004c00900d6025208ec7710d2101ae3ce80098012051402d86190c2e323c6948c6b00f6047401880330182083c6b2919506a6358c05c837107260e1c1c8806b03a236046b88d6f00ea04f40de809c841f00246358c8f24c6201c03b820f19e24a3c6888c5f0a5a35c4189929f027a35bc1cc927c86270dc41bd8c531ac5083e635820f026a32a2107cd29001231ac647861900f6051408e80d1189e1b2433487990d261a040f680770182016c04e80f706e20df41f2848b1add06f602d86810d0a1e643c4872f0d2e06f463c8d6d1b4d06f6195924c822336a4334406b8012051430c8617191e344403d921502390026004809500d6002430b83710402343a004c06b037a002430c8617022106f60358371028a083c0de8c5303fe1ca46b1837b1ac906f610781bd00d6026404d8371028a016c30c83130d3e33c46b78d6309160f9463580c91a9a1a4c34c87990ee219a436180671a7e00fc27785608627083c035810d0c3e0dec36e41bd80d6002430c8617062604466b8838306fe06f461c406b80d602543ce806b822201cc02d86190c2e110c035928f18be0274341879b0e4a19b43448d030d1219b4004844300e6016c035928f18be0274341879b0e4a1a043cc8675022235a46b883451aca0d640428c328d13464c035467780c64812336c00900d6185c0ff8d69071a490a2b0d1791abd01ae0358009088601cc02d85610cee0274341879b0e4a044430c86171ad2358c67891951aca19b48bc8d5f05920cfa336c09d0d061e6c39284ef24b631ba035c5bf0ac2171c17e85150cee110c035811100e6016c30c861719e235c427b8bb90aba36222b0c4430626083c94e807300b6027467886850f121b041c6805b0c2e34fc277859f0b010c4e1078c5b1a21083e0048d6880d734a404a8d29001245ec69a400980120dc404d837506f20dcc6d18cb906260dcc30c861700d606f68ca8d6480d70dd46b1400980d602541cd861b0c3a01ac2d38009022234a40de844300d619dc694807300b64a146b841bda51e186430b8d711ac634442c791950d7901ae004814500d6080415881bd24fa095c6a441bd837a083c189923d03da1a2467c420f828a0804158824500e6016c1cc839719f2363c0f6813b183202746678d12837b34bc1cb868918a60c4c1078d0c80d700240de806b24f906f60de8443827231aa0dec0091a5201ac039805b0c2e358c678868903da34440ab8ca50b0216346c4406b872e358a004c39b022218642e385bf0c36187430b82fd037a169c035800919c614542b0866d19d213dc2ae8bb880d70e6c30d861d037a169c035832b0222051402d86191a52110c67f8d710916121c2c7856107ca123465d4443837a1c3c94784428e1f0e6c30d861d037a169c17e81110b8e16fc28a8d711a5215862c7866c837b01ac19581110c32185c2ac81bd0402161c2c5851d22ca2d6a0dec06b24fa051430c81bd19fe122c24383e5091a49120dec32b00e6016c0de929d00d906f669481bd03da33c20dec06b00e6016c30b809d1a2248fc0fd8c8b195d01ae1cd81110c32186c30e861700d64a3c0de80090b4e34a42b08cff1ae234441c8858f0d7b35942968bbc8ac301ac94781bd0012110e6948d81065601cc02d809d0d021e64397924d1ae106f61cc922b07260e64035928f01720cac17e8111028a016c30c85bf0c2e17240de82ad05620acc1228257081e110c2b081eb0d7a2e940dd8ae28ac30cac039805b013a1a143c487130d2e31d435e8d570ac2349235ecc651a75110e17e8d1f1a2a3184166921f07e21a74948830c837b0e4c05c832b00e6016c30b8d77232601aa0a6c2cd088501ae19582fd073604442e385bf0c36187403585a70a2a05346b8866d0b1e06f4694466d8c32185c5de8569177506f602d8ce918d213dc32c414d8cee337c671406b81720cac0a2805b0c2e0e640358097027633fc6838d3b055a0ac41598245029a1af468f414d817202b430b81d1029a) (ReplayFast.packedGroup 6 0x1f465752c5a20e3a0c1939110a587424c850852d21511dee3ac877a9b2f12dc26e87639b2e1d8a960c07900fa15540c781e4a57f01fc03d8452a57b167c1db52bb86da4ae62d183b6a56f109c94252b5a2c218ca958c07f00fa320c03c802f003a152c95845458a8615142a38588a567156431952a78a9e4a9a958c2fb06d94abe3a986e4a55b01e403d812ca5570a6c8fa40a9815a02a403f807b252e122422952a98f1a1b8493852a780fe01e41d7836a8a0314042e952a58cc21642951c7650df14a6e127929b0c054a8625b84dca53b178c94e51a7a34e1e9294ec24f0c0a4a6e33287969adb17646b65299876e0daa94bc07f00f60f2422a5293853604aa945c62b025546fe2ec91bea50b17cc30a52838ece1e92940c299058549f62f9842b0c7a185293ac16902d6174a937c05f029e191a936c37f059a13dc18a526981920ea2933c07706fa1c8a931c14f02e5496e2f28632a4b30e5c18f479f8f3e1e2a927c45916b5492e2719245a2d6180a921c4b709c1490602a8c8ea47b3494298523b8b2648e63308792a46f220c8af45ad8aa614a2088c1110619094e032840c8497092c2d68252a46707b40f78f60a45f111c19f4efb83d607b477d522b8a5a0d02914d1eb0cf6228a911c58f233b010c8ce521f97c203da90bd0c506fe0ea262fc04918bd485603e81f9017548462a5853ea41b030c0648eb4a40b035c8d852038c9619aa8ffc66b23c602128fcc03b00cd0ea602e83a8a3cf015401b51e1899e17e42e951df85920b1c870468183d6081c3409288a3b3154c276519f83d605440df519d914648e4104519387fa46361ca831e9b4f0e3c6d34f379e6e3ce41fe8f30a31304d491980faa30f087414f823ea2f704fc0fc82a688d711ac2b68630a2ef0244097516f896a13728acc7510eb5409e21684ac914f03ac11f48978c7a18b2434c3c908a121062ae8632900321a442088a70baa18648138801112e18b2400c557100132e62ea86391971409e15088009f4f151c3164daf8732162244bc63b112d369e16e831a9b47136c3ac876c9b3718e43164d978dce08b26c7c5cf09d9361614486149b030d3c6714d498f1a4992420d2650f1a1bd46a488409aef18fc3164d6f8426093a6b6c2970c5935a61a784549acb1bdc8d28baa9ac7117c22845338aba14ca6abc08b06d53536263853c9a9301cc03a82909a7f0d3c2274d3b8c820b0a69ac1f9055934a617484da8993132c2648036912f34a444b4883a4d60ada434c88308b221a2698c215052534be03b80751a3d34a622d88689a4b1e3c3b64d1f896e14d268ac1f924d91c5e02f8717248e47cc007d249001e0682689c07706fe1c8a688c62b06cd343e16a8318980330048bf4d0d9a1e04e46864d0f9f4e04f48134d0d82763fea681cd031ccd342e6fd813d1d1d341e266853c9a0707bc7484cff861e0446088806899f733e4872833321b133e6193832d21b911f623e8cf18792113a674c55706d9339605380a518a613342c34ce3879211d42274c838a92320a1a9c3530341337e048812a8d0f135434342e185c20b7c2e94cd9853e08f266ac14f23b647fc0cf4ccf843a08f2665c54b0a8530b60f8815700ea017c9248cc11859331601c8c74997f00e40334cbb8c2610e265cc54f0c59322e0a18c8a977305440df8bb902e932c62c48587195f13342a14ca9858e0c322bcc579017532960a48c9f9146478c3554c8f97b20bea646c39918a5322e10091869907131c2a14c818d1e19e263fc5470a8531e6275820a98eb1e840334c73842a0a32637c49d029131ae2d285a30c5931a633786af02913196309843498c3052494180f698bf0f7c0704c5b8e464842629c2010b11313e07b9217022530e60708c33823a194a616c19f048a0a9a60ccbe900d130561cb8484982317642ea828a981b1ce436f41e18a9a077a0eec1e10c560772604c1eb24d206fa602c20105592ff62a5862c97f313ac17d4bf585660a9a5f8c00517db2fa40334be38a9a078a5f0d20100cd19f60218151037e1b4433e88a297bb1c1c15b4bd985b60b642e94bbd84020aba5ddc6e90dbd2ee635b86cc8f33010c3cc4ba584762b8e02880f08f4319ac130d1e31145096e12d85c504c1158602f85608f3704ec906400b80ee002a3ccc0712475110e03884428f2301c4928478980be31ba3c3c05f19051bce2f186f28cb3018432c4785826a48a2203c40708111e0616e918c868b01dc1a2477f86fa30b2189c13506251dd609a8d4c8ee704d466a477186ea492a042c07101091dbe0f892588ed300245f1406780b6019a034c05b00d1067e02f819e837f01d40df411380e6044a187c061061d0d0603b8340861b0184186431580c20c520d1c05f034503f602e80fc81ef017407b40f980ba03e207dc05d01f503d602e80f4867f01dc19f434380ee0d0a0e0c07503811d9e3c887848ebf1e443b347458f221d1238ec7910e391bb63c886ec8eb31e443af464f8f12193a35bc7890d6d1a3e3c4868e8cb71e6432d47238f323202323c7990c8d1c263cc87228e0f1c2438346fb8e121bea373c7090dcd1d5e3ac87568e8f1d643a347218eb21c823b2c77f0edd1d863bf87688e3f1dfc38f47538efe1d8239cc7a10e711d463d087648dfb1bf43ba474f8dfa1d4a39bc6fd0e6d1d263a887728d771d4435d43c78ee2)) (q (ReplayFast.packedGroup 6 0x14b40e88f669e67018c7ab8f8d03ea02c4013835918d63b1415081c91ece495443c80849e5316341aa836118d63ccc1508f289e670a840318f611eb602c401381c90a823d4c29688029e5301647948f3b1ee63d247ce8ed103da04d403b837b1b253ca602c83831e523d147998f6f1d9204d403880391ec93ca627b81f5070602c402c802700ee0b34395852b0a5a072c7948ebd1ec63d0401c81351ecb019c5f492e69def0e7405980b10142019403180271dee3df47bc8f55076e0c9c2c68f7706aa4af47bd8f7f06f60b340fa84f70e5614ac29681d11ec9447e3e6934a9def0e743e680b3014201940318ef702121f7c212910d1fde429488b9047064e04d41db91030c0e167c1aa878b223e435488a9161070613dc16692f524e60c5277bcef723f31f34217514d80ca018c02c8327007e427c7f4904303ea04d403386690cd6344c8f1910906b2228c7865107a216408e19391009def0e7499680630052009400d802707ca3cdc1938ef71a9e44648518fed208a44041ff83f9026a0bec5fc84d909ce41e48a685d29def0c9c99680b301420edc95c8ef720452fe6014801b17f1408e05980a1076e0c9c1f2802900364ccc0318059213a3f9c82092bd026a441c8698067070607d427b8be924923c2e97a801106293bde01c803d1dee351478585a5024a18b277bc02900360bec1b084eb1ded3cde1f2932d00ca442c7f490431e6e408c0648775231e19bc0338039007e3c341b090fe9e6f048405980a1076e01946a38c6a873b4cb43e6806500c600a4012801b004e0e7479b8d471cf2427c7f4910f066a4c7c886842f05f60f941ff83f92086136427384eb026a174c83b914d807a476c0a786690cd6321435a80fb02ee09141148226a09706d47a64f37a68a3cdc3e6842f066a02cc057848922993cde1f2934506620e74032802900364d4497d8f3705f6412a79bcf3707ca0cc4032904ba64e3ffc01d80c32096413a79bc33507ca4cb4032806302063cdc7e790331eb200ec061904b97c21dd279bc4eb09ce175c26c8065004a009c8258f37201e3f0c01d83ff07f2053c8ed85d30cd61ad40bb82291fe60954113504b8bae13641f28065209647e403286690cd6321435a80f70006004c06181751e9947e68ed91f91e99412e0328025004e025c09a904b205641841ff83f919aa174c12282a904f2089a9aac5dd0c614d4e1a7853ca6a34d141988335073a4bec0328029003603fc89f82fb00ca018c85c84d909d642249a7c03d269b476c0a7866b0d6a05d29a5c425083e21c29a4c3e5085d4d1e2258486a68b01941ce849b1c414cfe2ab809106dd0e761d0839d267d4d0e29481b509de39a471a9341829e4bca99fc45b10d94cf607f8438a67302c40578245055e3a3a0a6c07702990e76191832b073a1f3499a8e771d360c8c1958dfd06523a6421c842f01fe0f9470f9327026a030c07b869517664ce421d8c4f1c22112c74a933b859a0cfa99cc0b3015e121a934c13924d14cde057802523614cd6014801b2667148c17d5331816202bc997c2b9055d4cb605980af0c32121c3895329896a136a640c8a319020382985c07100ee36f41ad8e7aa5ff07b473247cd8f9a4c2c30992ff00ca00a400d93291cf24be498f53298052006c195832326514cae98f8e7899ff005c0028cfea6534be473b532780ca4c9c19583311f054c9e0328de10646377a992c52710f94c7e195833121fd13a6014801b09d20bea989c5550c594c2e98587cd263e4c4c8a6c0651d5e0cac8a6531f8f9e4c2c144931322394c568ed8669033a1c8a985c7cd263e01941449313081a4c549859317066a2132985c85106524c2a991c06500c60ca419a8e4aa62b4c54209841f10a14c5642a841510ed1f3698a82890f991d8e3b1916ea643019475884f71d41455e0578065229613dc8998bbd22ad1f363e69315016602840328063036a148429383b7263e3aac80a90c12296423483290eb0f9e07b43d687db060a1e1298fc7d70f9e107c3e8531d8fae1f3c20c87d2a63702cc050851d076d4c6638682f4a62f01947578e0707d63a8a98ac7cd26263a043e69313262946662f2855f23314c56032840d223a443c7f8832d07d62142989c0b3015e019424484870be60f242055311804a006c14f80f0a45348a408952b98166028495c530f98d60eda986c45b10cd4c2e032910ea61346e4983c2b5260b1c1c3d55301854245da3e6c61326011f2e3e592710f994c0e3ed87cf060e1f4a6c7cd8f04794c06014801b0a4e149417d80b301420edc032910b1cfa440419392ff909a116c42a52fd8fae4bee22d87d0a5f3149417d52bd8166028495e52f78cde1c54195830d000e01a297ac1ed0e2d4bce0f687888cb319640d051b7827246da978c14f25df07d40d04c1998321cca0b0c16106354bb61cb831aa5d740cc1959034a5d30b1c1ad8e96a5cf07bc9244449889246c2395c3410aea1d2439552e58272032407e52e380ba04f469052e187960b9617285d288fb0d1c23e4c4f8272032462752df80ee4b760ab8788a5b70a84095812f01a246c296cc3b1095d4b5e31f92d5875e12c2969c78d0eba136a968c5fb0ba54b3e17892cd896e136a134c269230d4b2e30b82ab0402160a964c34f06d9368e2ae84b71b4614ba963c55b097a14ba0f1c2a10aae02440f14caf80fe) (ReplayFast.packedGroup 6 0x18c02c933d085e39e484f8fe907ca410c09a8bf920ee476c33485230a36321444c889501f60e7c98a4d7d89e201ac014801b05f602cc05087cd1afa3cfe29183b69e7b1e3437091ae9afb226c032910b267a35f48a54f3980ca018c85c9323216d137e8448335210d01ae03580651bc2137c7c893271e6213c47a1813517f237a47a64f338fa211d4279c4590fa9137e032806b1bc23e5427984a11f26040c1998f8309be1f4c794c4150fa1137e23a84de89e713c4035839b016602843e6889b076e148c28f8891112a13cc6bec42310c913ce3e6889b0bbe18043c9871f066e0bc4432406b80d60c9c27884f31afa314434c872a9bbb13dc28f88949afb0cac7be87d71e760a0c7998f7089e701ac193832d065613c42798d7d1bba3cd47c38f47026a2fe47a78de998d2476a6eec4a11f12040c6ee93029bcf0d840974ddd8052006c6e8c51b05f535f67cf8f8b06c2331476744f380c601642798fa31f3e3d7c79c8f8b08522fe41aa8f5123b61eb46718f9b007a053c3359337059a3cfc064864a89e70f9423a84f31e6a3e1c5fc8f4f266e3d1c79e80c923b648043ba44f389423e2426fc36107df4cdc093406b9bd20fbc26f87cd084e379c1948325113e37940358dde89bf13c46f483ef09be37443dd83e51b9e02c40578059113e13cc6f283751ba646246be8ddc9ba310a408144f387ca2e946e944df89be0ca41928de51bbe227c3eb806b80b211d41aa8bf91ba6378c6ea8361266e01dc1bd8db100d6374226fc3e51b9e2f6c6ed86991bce137c23a84a10946374c6f28135264e0dd444f84e9266e18b46e88073019219246ee82452661137e21c8de687df37a427983ef0f9a4c7421b8de687df018c6eb8dcf1bb6374c09a856b1bce12846f2932706ea0c8c3098f29060e0fbc1f984df113e3d247a9c07100ee36c41ad8de2913f018c6eb81ed1bb1137e6f38ddb0c26018c6eb814f02b605646ea875b0f1613ac26f8601113d3d2609a878882b3056c0ac87389e53018c6eb8dcf00b21edc77bc87f05a34594167c4f703ea49249238315002a0b4416786490492091c606c601114b1ce43c5456b87d61f4a279c0631bae37a46e78bdb1bb61a6403280290036040c20891f90942128c2168de5264e0c8c17d84e909ce18b42b58deb09ee13cc28a85f9266237722b5c10309423794993802900360bec191842d0822373c2b583070a3613ca2b5c55922ca21fa279c8a510ce21ec1f783f307c6198c30044f1891a0e7427887cd0ad613cc6f38dd3085e379424683e5174b373c09a80631bae01946f08059257a37646f59233070613dc38a8315002200541d447158e2a491c8c79249001a03da279c56b091a1f34278806509e639e499e8ea08ad7123488f44f38f9a4d2c27884f30ad630343e68439004a2e9471e4c0d8ad61f3427884391cfd15ae1ce84f1016602840318c0d1cfa39141db92bd0ad63a0a606c0ff09e613c40da8e3c89e71f34279933d102b05bc03181b68e43009400d91bf01e113ce05980a109e213cc1db92bd0f9a4d2c0318eb11ca215ae27b851f261913e6303833b0e421e52279c39d0f9a13cc9a58eaa89e70e743aa8e7c819707b402c91dd25e6192c27c84f30196033439c878b0c021f7a278c7cd1dee15ac99e856b1dee0e747948327065a13c422d86070f1a1e543cb875d0dc21d5c383849f08ae06d49968c0d105e4af47a08f4919b608c4635823910293d260318059007a3d2485890c51fa60d540f7813500ce42fc68986689e9305dc801901b06aa0e0c27b901325e20b3419f8bb30d7d05de0a781ed007a1dcc03382470cd219ac11792210d6a05dc99481a09e83018c84c90dd21de3f8c83a8355070607d487480770f0920be03190152182423409a803d029e019c34486690566488441782b4981b02cc0508063076e4054860908d026a00f40a780670d1219a4159922121d620be03190c1202a07b43b981a1048a455a278cf29065a3bdc1ce87cd0166028403184f1076e43040da908d007a053c87581ed0fbe019c14182710cd2455c91081a089e33ca419683270ad63bdc1ce87cd0052006c28f88a509e24ccc27ad143257a4522278c3830ab21f343e2832d064e4cb4031830709ee13c427a8d01218242c495c85a506aa18b484c90bf047207bc41780631fa6016481b81352312485c10980cd181a08ba794c7cd26963bdc1ce87cd00ca4394794905f00ca018c85c900d016202bc3b987df048a0a0c153912a9e53019403190b921ca403405880af0c0e1e4c3ca871f0eae0cdc24f803f026a1dcc122868917ea44aa456c51f076d1d563e6933c8e3b1b84118456b9dee0e743e680b3014201947948f91076e4af47cb934b1e823d24291851f113e22942b587550e3a0cdc17888708ad71f1403180651eb207d4798849f0f0a115c1bf856b11163e3c1a788ac9e9300f403180651eb207d47988f9100b2181c3ca8757093e04d48ed86690cd6344c8f18f8f11463d161ac8ec69e8301948254f29873a3ca279dc1b51e9d3cce0318f5d03da053c79a80af1e8e1dcc8ed82450cd23e049108bbd034213dc7d04f29a65a0c9c628872b1f0e018c7ae802900360bec5fc84d9269e3d3a628c0290036175c17d8c508e5702cc05083b7257a4ae479480631eae3e3427b81f50706163405880271e663e14166872b0a56)))) (q (q (q (ReplayFast.packedGroup 6 0x1b52389c5510c5916ae27a806b01fa08e43d7806500c601642d581b510061c4c7508e051ca2389c71e8e99026a012c738880922fa0c140928dc8860b07b40a7879111460c1433c8cc1034120260318e5103da0194750805906ae0d8c7538dc906f61e42389c4f100d613d407e82390b56200c0da84a50f5e01944048e211c6e3a4c02588910c5a155c3e3827d0e2522460328dff026a04946528dc290130c946fe8e1f026a39a4404917d05421f1c13893311d0920260318e4903da38d402c835706c63a546e0837b00861e42401c065181e300c1928bfe8f5f02cc05780650b9216fc30c840b091516ae1fc835f06c20d5427a80fd047213c40da85ab0f5e1b048be82b91ccd1ebe15987af0fc70a640f347af8162019402c802703921ebc3f187e70f3238dc6f88e151c7204d4401837b2415200e09a814a8fcf018c0f681eb1c811f8e032806300b2370c6da8dc51b663bec09a837b23c91c4e3f1828904e220343f386dd8bc6194690d91ae8b570fe41af84f501fa08e41aa85ab22fa0ebc32846bd8052006c17d4651816602c4014801b004e0bec15081c91962320c05880af055a2024401855d1d2116ae05880af055a06f21fcc0290036175c17d423980ca3abc7408ea304a64c5c19483251d5a3a6c0da84ad0c4618940ecc36103ce1fd207ec4f500d616ac07e84a1094e3a047148e731c0e04d407f8713182608e426b8e9b03b245c211cc61301fe018c7298713182602c402c802709ae3a6c0ec862d04720a2c1508125048a372c0e480450886398a0ecc0631ca607b40328ea300b20d5c1b18ea91b960dec022879081fb16ac27a806b00c6016444c81d90e263ab47408e531c0e0c8c1ba80ff0c263a6c27481b5086a1c8471f83e50c86053c99c8e29026a39cc0f6819f0d8633048c79249001a03f20ecc06b09ea16ac44c806309460fe419181d901fe083c7228df917ee39dc70d84e90c5a048470680c925fe0c8c73b930b00c639145fc8e31029e37e409a837507520c1c3c441d98052006c32881d9041e22b473b465180c600a400d86a3115a392226bc4e90e4107660ec84d70e4214de32881bc89af00041ba84e91bfa387c30981350a6d076626b84e91bfa387c09a861306ea076472d80750a6f154c2a7934283b302c401381d90396151c2a48537268601dc74a41d98aaa15440ec934300e2370226bc0b1004e1c8430b81d10c26135c35e44e5804a006c2ec80f089af135c0ab807506ea104405980af00520094272869f23021b2c8e88c57059a032a272c4e50bb22242272c025003603c226bc6c117e60ffe988862c87f313d403585ab113239f47018e25026a184c07f8c0b0dba128c012801b262203c421a862d046611d41ff83f90ba613940318e4f016602c401480270aae152c8bf84d703963a942778e6106f607c496f48998b5622640354d8d8f3e180244cc0651cf203fc05880af004a006c74380f104ce09dc15745ab89ea01ac27885ab064e0cc4174800900ca226425084a7221e363407f93110fa218b41788f1291330194012801b220e402c07f80f120ba08ec09a8de9210d16ae00484f500d613c4032806300b200a400d85ab0942128c44c8ddd01fe3cdc17d84e90bae18b40908f4922163fb481290a300e603245fc9079007a053c8ed8669190a191c17f87749e9301941958fe9026a2fe46f490769bbb13d4278806b0b56128c250800900ca00a400d8ddd115a3cde98f91009bbb01ac27a84f10b5612842518ddd11313c4e2a987d89bbb0024032802500364c4407885d9047618b42748d7d06563ffc6bd90829afb40048428d7b826a37a244cc00900ca00a400d85b311320bec07f881c9133411419590428b67413c19590528b5700240328029003616cc2d59057113222b640e82fa913303fc82445ab894e16aa40ec5530e4116ce0328025003616cc887900f01fe04d4078823b1bd2422a2d9c32b0b66129c004881d1af6441407f93110c5a155c3e3481d801200a400d82fb0aa60d8439080ff198a3c4a2d9d145202e04d45fc8de9211d16ae833832b20c1145e88084a1220913d603584f10f9a226c6be84f50822145c44a85df0c021e34370873d0b560c9c21c841110ca0f8c2d9822f01d620722d5c7cd09ea01ac99e84f10f9a226c28b889509ea10442ef86010f1645846be80631c8a13dc318451789ea104427887cd1136019403180290036145c21782fb0bee139c28a855923a9145e0358d7d09ea145c05980a10b5639dc19188ad1cf9224611c862c8eab02cc05088ac8b5713d43e6933d00d5145e014801b1ba20cac05980a100ca147c1db8755220d13d66be84f10f9a226c05980a100c6219421184f51ca216ac74c832305e23aac28b88908b5713c43e6889b10ca108c17486070f1a1e2c39e916107c616ac31a4517876e4af428b9321112913d627887cd113621942118d7d065613d4014801b05f602cc05080630a460edc44c90c10c0e1e4c28d8661112a13dc2c844f5864e0cac05980a100c6450c85884f51bba0eda6bec4f10f9a226c03580b3014201946be886508463cdc750913f06620bc48a58f3f11213cde3e68065085e10e407f8e79263e3cda7a3c2a10ff535f6278806b1afa1f3444d80b301620194014801b10ca0bec2118f470a46146c44c90e50b1e16248a74f478052006c17d87bb00ca) (ReplayFast.packedGroup 6 0x10a477b42d1841e37e41f8813d2616018c72283810822016443b84df09ae10ac16844df9bf2018c722841100b21834168c2d11135124e03580652216410c24b80651cf23d2482144438ba21714207439f865a0c9473b41d98bc218120bbc06b08be094c03181d9073e110c249838109be39c47028e5103da0fc43db81b525c638f48f9814f033e0914746817710f612a226fc49308be094c19483e7095637a443b449380ca117c1298e9f1d4237fc24983e9095621da221c39f08be094c032844309be0cd480583e90fa60a2443f84ab084a21da26fc0651e72117c8a590e5201a0ddc0f681b509be12ac82f84970f761e12221c45f04a6018c196832b2182405445690ea83b301ac02c84f5088613c440c8327065a33ec0ec8ead1fc50766035881909ea110c2788327065a33ec1f8845f04a639cc0ec88ad19f133ee22f825300c63f4c8588e7307e2076240cc06b09ea110c278845f04a60194031881921723f3c19983e91ce60764856481980d613d4221806500b220648068fdf066607b47ff81b51f863edc1aa803d026e402403392670cd1206603584f5088613c422f825300ca206467d90e51ce60fa40ec481983da13d4035813d088613c422f82530d36091412482471d5e0fa43e9828904fa21fc8e188189d5f019489584ad10f702c40578643055d13c6004845f04a602cc05880af0142019403183b709e221ec8728d8b201a42e4635905f0ee60914997912a90f74af422f825309e221ec757838108be094c0318fd3218a40dc1f881b503de1edc3c2906e9d5f0c9c22f825300b222b4756cfbb200604dc0da83611f8e3b8401e8304915b0e0402c813d07e21edc2d5487b864e40f40da8f408b5707b439183a90cd2000c03344f1a63a390420c841d0512226a221c4f500ca01ac22184f12219110e032806b08be094c196844289eb01ac22f825300ca13d4035845f04a622b443d85ab07ce39022d5c0650b5521ee22f825300ca3a847028381027a0fc43db80631ca238140328ea100b24af4758932110f64c6c167887e915b01ac22f80651ce622b47508e05070204f41f88ead0c4612b2756c253181e1c3c3db80631ca238140328ea100b218b43078ef6915b01ac22f825300ca3ab46ff83e9095a02c405780650c8622b43e94ead88be094c1f384ad0c1e21fc211886083b30d7c0da81d89ce718942564e41816602841db88770b1a1094992887e9c7f190c2564de9892a38922d5cdff1c420fa424a887689eb39e46fc8e7f021215aa221cfe907d2110a278c45f04a60cb47f783f1088704243e9439f80ca16ac1cf832d0656445a1cfd10d04730cd4885417788be094c7138eab1c0a125c1f8887681fb13dc978406b847213d407e839f096213d407e823902ee38fc196832700c601ac82a9103200642c467c8773048a4cc4892406b80d613d407e823902ee0cb471f84f11fde3f8c0da8fc7007a0a840928ee100c63f4c05880af00b2009c0e48fdb088609147fc829b054d13c607e823902ee0cb42788e4121aa40f40da81351bd241d2720c0fd047205dc19684f100c639048529037036a04d46f4906e98d331a40334e41847205dc19680fd06aa0d847208cc500ee3c7a731d2af09c539060f6832d06aa33147888ef31e3e06d41bd87851df138fe193832d1cc60e7c7208e3e9cc70fe46bc4e41865a0c9c004806300b218b41af9003216233e41ab81ed20aa450409a836306f6390478e4e3f865a0c9c19580091b4a450c274862c82ef13d407e8239073e05dc258471b83e249520bbc23901fa019471f84f102ee44fc01f806700ca403482f813518d105de07e80651c7e403411c905f00c642e4886839b05d206d419b90890e361d74370817721c938fe27a806b01fa08e41cf800900ca0ccc71f90ff0212135a71fc239066613d407e839f09e2019471f904f19f601947ff81351ae6018c85680090ee609148908e6105660ae40a5862d0d5a0d8c5f48cbf1e35398605880af054d390601c87909c7f13d403580fd04720e7c00483f906be18b415084d70fe60a24211880c9c1b0194031906d1dfe129601c87a123b50e7e032839f0f5e383425290e69c1b0194871833521c91ebe195832d21da1294875439f80c601641cf832b064e0cb43d78ddd223a451c8aa9019036a42448348361007a04d41828f209bbb190c05880af094a419480a8773048a0abc89947afa1861294860439f80ca018c3d7839f2176129479c47afa21a443c19a84a522150e7e1cf80650f5e06d484447af866a18ec32180b1015e01943d782af0f3e09c43ef439f83da383431d8643016202bc032839f1c7e417c19a8ddc9c7f07b43b987850f8a49948b191b89c1b0194806900f066a1294805439f83da0e7c32180b1015e01946eec7af18af0abc401c24519a91ebe89484a522590e7e31d863f06f20e7c8b288b0847303f427a82390b56200c25886430c761ebc03280b1015e22b6743889984e20aba401c5ab10063aac1ba81b51c7a12c40318e51029e381405880af00b2190c31f863b1c4e39c409a81ed1d1a0abc122819f19824924448c7c50f8620262c791d4900716ac05880af065212c4321863b0f5e09c41578e8a8f5f1f7c3cfc79f24c916ae0328e791cfe0ca473e423989ea03f411c8065094a16ac73c8df91cfe04242b592b70fbe108c3e846d58d6a)) (q (ReplayFast.packedGroup 6 0x3e4407f861321c610e4032900b016202bc82e84af0ee6190c12282af2251110e1df8331059e01ac22684d70886055c0a780b100ca009c0da85570a96072c83844d780ca3cc47c8835709ea3e3c7a1807706fa06d43ff444d877e00fc19882cf001a01ac058806500b2009c8838fe906ae04f488485570a9601dc1be81cb219207c4913444382ee184c07f83bf007e0b3c208806b01620194013844d0b460d5c2ab85530a96072c294844309de135c7ef90c721c204f40f8837d0f11135e0f681a1244219a4033444d8c46117c257843888871f143de86070f1a152c3b58d2f0f810efe167800d02ee01ac03290ff1f060efc221806521fe184c89e8f8301fe104422f87df095e18fc3ee880921b1110e032913d01fe16cc24b87d6877f0034167806502ee0e6c87f8f8301fe104419b86130e3e1f7c1dec7930c0d0b3e195832700d60e04006817700ca018c02c84d7027a0fc41df9107213a0b3c95e92c521a613dc78585aa859f018c84e83f1027a0e042088059075e0ef4214842d10fa1edc456887f059e181c91c8594877f01ac0bb800d064e0cac26b8063077e03fc7ab844d085222b47b543bf82ee0034193832b077e32ec1d784431f0d11360048c510e563e1a1dfc06b02ee0034193832b09ae0fc41c080b301420ef41db8f87001a0c9c195806b02ee135c1f8845f0fa6183400484df08990ef63e9813d0822123421387df0fa2181c3c6873d07c60efc1de80f709cb11cc3a7869c89bf139420886130e96198c3ef44d78012104422f80b301423f9c63690011e5e184c07f87df09ae0edc30384a70f1a1cf426f874b81fe1044012801b01e210d43e882330c1a17dc1f183b90ba5137e40e852889af03fc0318fcd075e167c80384f70eaa1f6a226c6130a5206d48ec444386560c9c0069101004a006c24680f1047635f482942d183da13dc3df8788801b00340bb806b08be019422680ff0c2610d416885c90b7e103a168c00d02ee113407f806b0c2610d499e82d10702104426b86430c7e1af4221874b09bd1ed609b813d1bdd1d2e1f2848d08be02cc05880af00b210ec6c082ad0b0e342c681873b88e61cec0a246bd8c7e01d403b87c50f861ed430384590f1a1ee43b58d810a661f02221c2d1001a11340bb80ff00d6184c99e843507ca12341c08443026e137c0a4843b0d521d2c239444380d60b440bb844d001a03fc22f8613267a10d41f2844306560e0403280631f724bac81d813d10c11a6609e83048cbb04dc0a4444d80d60b440bb800d0cba1a641c082e90822184c35e8de51ea60cec1d7871f0f26181c458844d17f2375235ec00d00d60b4432e86bd07e204f41c08063198a20641b0835b10c63d7240cc06300b23b2c75d8ebf06aa3b2403b85aa8d7b3cd41b08eb31e4604dc7958dcf0072018c7938059060a06d479246998cba1a6416883f905d201ac35e83f11b9e1cac79a46bd8cba1a6403582d1070200341fc82e900c61af43958f351eba04f440c8ecb06b6218e7cc8f7100ee218602c85aa90331a641fc82e90e563dc401c80631eba01641828f3a8d7b0e046f28dcf1ea60d5409e8de300c6375c02c92bd1bd63764936924725cd197603582d107020cac35e865d092e374a32ecf5309d6375444f8dcf027a016422684938cba0e9a226c0631bae053c44f8dcf027a1e242c680b3016213bc2af85891bd50b46006817700d6019424982d11f22113424b8f42889b01946f084f50c263cc409e837700c63d6402c844d249247bc660873710320e9c2c6852909de06d40d0814f1e9920662758f4d0f0a3d0a3ffc7851e99176e0a7819e89eb018c0328f5903da3db2226c06500e201dc763835b1f1d0b4603286c5001a0ba40bb841100d6117c012801b09d203fc26b80f126220b44308863f047610d427a8ce310d23604226835b081e079c2ed85f70ffe181c40647ff8f1a1e4c39e87610ffe20642d784bd07c621aa40cc4fb102a15a445444f5801a05dc07f806b08be019436284d70c2210d4168863f05d2104427a88871116218c2ee86030f1a1e4c39e876107c60ee42d7840f0bee220440ac55f09f5198e33186068c1b01942e685c1081d13d60bb800d00ca1b1407f84d70c2213d422c887089eb05dc00680650d8a00a400d82d101fe135c31f82fb0bba180c22c878b10da458428d886709e3157c92d44df89e61f42249c0650d8a00340bb806b0926129c26f80ff09ad137e0328f4300ca3784798813d091a0d8476380391949124e03286c5001a05dc035835505a23cc47c7813d06fa019436282d106c23b1c30980651bc201c479880631eb2016421783e50b563db2168c0ff267a184426b400d80ca00341b082d11e1a01946628e7885a30b445fc88151c610b46168800d0052006c1aa82fb06be083c1fc817700d6117c24984a7088618b418383f102423fac7d28453088e146c44044938166028479f444386aa0d7c1fc84a70c5a135c090842908a6218422c887485a300341b0806b00c601647968f551d8204f401c8bf91e960c147b4400d80d6018c02c849307020b4473e8fed214604f41f88bf920f2411401e80670cd236a464280fb0eea003400a931506290b4603584930702006c0bb845f00ca018c012832b1bb639146fc930b17f204f41f88e1b092e0b4425786250c1a137c0788435088608f226fc41100b2) (ReplayFast.packedGroup 6 0x1d0e0328c710d8a1b0605980a1261d076e021800d0d82076c3a187470e951d56451928d0d911d2e06e812e8e8f02cc05083b700ca01641b083590e8e17546388d731b060ccc03b8d8b085e167c1f28d2d1b220dfc2d5474780ca1b146354743816602841db80650d8a018c67b8c6a83b702cc05086c1076e010c006806500c6076c3a1909f036a38323a1c58d007602c4057806500b2019c334866b0ce232148f186db11463b74782831303da08341228bf51e29076e05980a10d820edc021800d0076006c013836106b2019c33486710db61d0c0ed829f0a4606523a1c58d0076019403180590b3e1d0c3a390b5217a07bc689474783da08223a1c06521c201dc0328063212e3f7c86c90730186477c93746c18086003426fc03b09bd1a3e2468148808701940068dff0186010c710813501ee48c4356868f091a01946ff8693826a0522347c0651bfe00340218e21026a030c07b92310d5a1a543478e9f02920e7624b839c8d1f478c0328dff0186018c72580dd0162016401393010c1e370c1b083591d263a7402482c90cfe072472e467f80ea055c325460f8082228a0adc1030fa1032e432842510e1010e00680651cf2037402180cb02b63a8420e84b10c1e092608187de82b7056c03283e518ca39e20adc411008610b40ad800d00ca010c7108dff026a123402c81490d5a48c4189824510f63a1a0adc00d00ca39e4021848d1c42032c33f8c030d8a12bc316845f09d23a4c006804900ca37fc09a8043091a030c0318e4b00b20524356868f2462038418983bb05d6091c12483f50e861d1c3c1879502b6181c3e2864e8cff01946ff8135016202bc02c81490d5a48c41898245265e3a1a065c00d00ca010c71080dd01963a840818f2889eb010464040cb801a01941cd8e790822184c19c871f0f26181c3ef827100ca128475184a71bfe04d40318e4b18061b147439331089a18b46e1804101950b3e144842e8087019473c8043051201946ff817726923a820bbc3e900d7106420e87cd1135010e1f28065263a10c4750400d80ca01ac0bb82cf00861a4c006867f09ea378233fc4f51b9e374c1f88ba4801b02cc02180a10d260edc167800d00d601940318059041e2fdc6ed8e791c8a37e473b8381027a0fc416392bd258a399427b8315252219fc6de812518d51a4e167800d00ca1a4c73c8e77064639f2349c00d059e1d2c02184f502ed165603284d79c3e38941918e2087ff0c8c72740879cd20c8c7374043859e00340bb806b00ca0ffc02180871c42387c70c86931bde0fc430984a70d82135c22f85a30c5a06d42ca45a383da37bc3da838108be016431585a306ae13bc71187170efd1a4e1918e248cff01c40f691ee810f010c1678e1a80870ffc167800d02ee01ac0328043041e2fdc6ed8e791cee0c8c1638e7d0b5a021c6de81250899021e33f80868b5b019473c8df907e20e0405980b125220c5427784f70b5a3a0a021c3ff059e00340bb806b00ca135c0218de101fe4c440328e930d26370c02286c5026e117c3aa84a7019618b23aac4af0c460dba349c0650d8a117c05880af024a11342578643055a3a1a226c4a70d25032e058806500b2009c2ab854b06ae072c74e8e5d06fa07c43c8404380d6117c16780cb0c4612bc2268363008636c2226c17701fe0034167806b089a184c21a802508be032c31184af015e0d8c1ab812b19c646c2390c05923de07b4390472b8702117c948831509de168a065c06b0d8205dc00682cf089a135c31684a70d7a0fc406546bd9bfa18461918e0281971cac035845f0c1a0034167817709ae1b041ff844d0c5a129c3a5802501fe006c078823b09da18fc3088381026e10441b786bd06ce1d5474b92e91c7639bc0a7804b01951d5619193428e570034167817709ae01ac360844d0c5a129c395874ba64e3792395c0ff0fa51b0622f80b3015e019401480250b9216fc30c869f2302474420783f10ed221d226bc025003617645ed80ff01e1010e0bb861300e205dc00682cf07fe01ac09b83050702104426b8ddf01fe06d471a8e69029e010c97983010195135e0358177001a0b3c1ff81b5064601c409b844d060a0fc41c0845f0162009c26b8bf30d8239bc71784a7029e18b42d185570a9613bc0e587890e4307c472b44d7858e01c41c0813708be01640f691ef25220c5427785a303ce135a2d6c59f0b11168e30e86230c4e12bc63585ac860b01646fe8db3008a06d46f883051bed11362d1844d1b9d168e0da83f108be16542268dde8b2b18ac15084d78fea183427687f305e21ff21ffc2cf001a05dc035806500c6392c7228df31bae39241c0813d01fe0c8c72784a726220efe0318beb0d4602c402c80270c5a06d42ab854b06c638b472181cb1b6e012c3f38790859f05dc032806300120b3c1df833107fe427c7ac90b719ee03fc65d84a7089a18b40da83631c19113607f844385421f1a1ffc3bf007e0b3c0bb806b0886113426b848d094e0ffc09b8c6889bf123463443ff801201947a19043195a03fc1ff44d7859e05dc26b84df00ca3d0c27ac0ff1975137e16780652085135e2268443077e00fc167817700d6019426b92bd229a444226bc13700ca016426b84f5257a3e5c1c280670cd2499c3918f8f00e23d1226bc00901fe4cf43088720889b0efc19882cf02ee01ac22f80652216))) (q (q (ReplayFast.packedGroup 6 0x16436481ed0cd232143b4905709420edc95e835918d6416482881231a2604e480e42eb82a6003401d806305d631d477442eb82a609240cc8043001a10dc1aa803b01861b2433482eb1dde06d403b82cd24de3b9a175c6c905d619aa21bc15300860c9c006803b0332030c02c8eeb086e06d481441538492010c193800d02b601640a9800f088a00ec5f080c30ed21dd43e69348888b04d401d80c3091a12842228ca517c21da47834155826a030c38c8154888b0d845f081558ed2437a0a9c24900860c9c006803b02b6030c0cc80630a2e1284214842d02a62f843b483612165054e0ad84a1091a04d400680c30086018c0a990b30e321da20a9c15b0942123409a8411001a030c021806300b20d542b58bf9194a3c047818ef506f60b341f8876910fe1a5434e86071766192c948878d067e05540a9877f088a177c3c1456b80e201dc7804249808600340ad81990492145c24f400f826a030c36481ed0cd22fa464292210eea0c1c181800e8a2f184c01d80c300ce19a464293490ee910de0388436893f0c9c195803b0186019403180590b6640d424f8ef100e206d48168437829e10dc8ed82ff2405127e24f81b52059127e0319035007601640a7835b20c601dc16692030d9110de0a7807123b619a4642922124de03dc180809703410926246832b049200ec362903a84930a0c0da80c30076019c3348c8524421234032806304921b149754249865607b41248e61048a1dcc66a902c84930cac826907f0eea053c18381a082b7003406e81030492010c0ad832b065a10dc03190c1093e4554258804306560cb46ee87ae886f0924006815b0086030c06e8103093e10dc28b8f330fa5145e0218303060e0924006815b01ba040c3d6832d00c6016428b9037207a1b240f6866924421c8c07981a28a2f123401d86c4886f010c1968327228e0d541b08436893f117c1f882530fa510de021800d00760cb40cc806321863c848a98071059a1b24334926f036a4242124c043033210dc124845f07e2094c28b87d2849310dc00680dd0f9a092221bc00d02b6010c193832d0186018c21b90b10d9219a464287690f3d10de05980a1086e4cd41db443782b6010c1958327065a06640329143086e103422f8bf90ad6181c3ca87970eae1c1c24f456b8fae018c860802900360bec14182710a36455c44a44378086056c195832d064e450c014801b086e0c1c1f883f30c021e543cb87570e0e2fe417d849f0a36225224fc82f093d10de00680dd073f040c3e9415b80860e7c1928329086e3a5c006815b0ad600a400d92f88ad70374124415b873e003406e842302b510de006839f086e010a28bc28910fd032e032840d08be1f34065841f0846226a21bc3eb064a030c06e806502061f4c206845f0ad611d428b8e1f026a03dc91886ad086d145e1b093370a2d15ae3eb87cd084a1f7a28bc0dd024d10de3e8841f02910e7e00680c30086389c09a839f06ea0c0c1bd8eab01ee3a9c34a835523c63a6402488a306b237221cfc00d01ba040c3d68e27008604d40318e51018602cc05780591ce207b40a283a90d5e0f941f893170d1e12220ccc517033239f40218375001a37e406e80590202386c3d68135073a316c03192ff1c89066628b80631c8a010c00680dd03320e7c73b8e7f058e10dc34e918f0202386c3d6856b094216b4740456b9bf204d402180631c8a019402c92bd25fe4b141c18144886f145c0218199073e39fc0068df9018603740808e1b026a03dc1f283f10ad61f3421b4199801a145c6fc80631c8a010c02c83611b7a0d5473d837b059a386c07ac04100e2030c09a88a30cf219d4918864f0e46066407a456b8a2e37e4021800d01ba04042b587d31cfe0fc42508e808d1b1aec0ba4517801a00ec03385170cd23214335800d0076010c19680dd00c6016408087ad0f321ad48238fef214a0d541898135018644541bd82cd0d191e6600680dd02021eb43348c850cd6010c195803b00c601648228fed21460c4c09a80c301ee0bfc181868d8d1a192a35ac00d01ba040497e866f0d5e123425086b51f6219747f846b5801a037408087ad0cd2321402180c30d6a41243b4c13d07e203da35ac00d018619a4642866b0076010c03180590eea0c4c09a82ff07e20c0c32590a70d1b066439145178cd23214021832b064e0cb400691031fce030c346851720820fc43ba468d80860c9c19591010ce21b6c05980a100ca0edc95e858d258a434c0f7820885d700ec13041db887a044a0bbc14f03da1e6445182b30cf21adc6609263033e08a4122828a8087003403281772086010c0328fb70186018c81986c90cd219ac35a868d23c600ec07081db20ba1da482782eb11463bb40da902b24de01dc1ac905a8ed301941b088a31dd9076e0318065206600a400d839b066216cc5fc82fb0ed240aa0bbc00d008600ec032806303b605dc09a8fcf20160cc43648fff0cd61ad403280631f9e00a400d8bf905f63f0c3b4c4d9029e05d20bbc043001a00ec03280630ed2442c85b900b01861b243348c69190a12343ba83e502ee0b3c8a547698086003401d8c69073b12341ce4689826a1a22167c2cf08611d1e225836a8d8b04d463441db816202bc03281db026a3fa47f986c50e870ae415646c583b604d40328137201e31c400686c501ba1d0c8be8363025d) (ReplayFast.packedGroup 6 0xdd422c83e5091a1f5423a8e9b027a13943b4415382b6104400480190c0e1e4c38f878d0dc21e2c00687d10f5a030c021806300b20cec163804907b20bc43ec85d70aa617740ac86a31c9e0c4c250815282b345840ac8653231e1da431a41538c1a054c27640198012056c208819905d2006430987df09f20754006803b02b606643098009026a030c21a83e5243d0756014801b1ba2056c0cc861300320ba40048411008600343ef93030fb6177c30087930e3e0cec21c849f0fa20d5467184f282a705bc0cc82370f9503d622c84728137199c31840878082329200cc15b0332184c004800d00320e7409a80c3086a0f946304019810e010c004815b033200341958db506b6018c70b8613086a0f9400c4087808600240ad800d03320104040832b0736018c02c8cbb0c262fe421a8e171c2a021c2518e290d323862043c0dd095e11d41f74009808600340cc815b0012021c0ea809b0a2e018c07a8e17073a018c70b81350186318403183f9016602c405783e507e2394c7238489094613a43a1862c81eb0034021815b0012021c0ea809b0186016407a8e23003201dc1668bf9060e385470c8047029e07b41a940f5810e056c07a800d0086066400481d501360e6c274836b085a10a424683750a2e0fe420880c302a60fc413082cf00ee01cc7548e130946048c31642cf826a030c02c830284c3010c00680c302b61044004808703aa026c1ba80f5085210b40a983f3026a12340f681f504c21ac40a44261808612341ba800d0e6e0e9c13080dd26022032130d23b0c01054e09a848d0f6e21fc0a980f681eb010c006815b0012021c0ea809b06ea104406180f507ca10ac00c8135073a03dc3dd889b02a748c41d486ad03da052c32f860680330dd406180b3016201647118077059a2fe470a8047029e0064948866d24da0c541a08e2b09de14ac2c540f582b60b3c0cc409b80c6016407a81531c9e026c712415381ea0104061806302a6385c09a8ca508b632020a9c04100b2026c70c8e2303da054c09e8e2909421f3421783e504c21c4493692bd1c55054e02c804100e2030c13081528137010403880c3026a026c45140f5818602cc057806300b203d41b08dc51b6a36dc03b837b059a04d46dd81ed0ad6054c1f283f11766372c19f84a10876120a07ace251cde04d4752837b00ee018c72780c300b207b42b582eb07ca0fc434791f8813719e48f1923102a603dc04d82ff01e90756043835b02b60d5400480430052006c0ea80711b8e36d41ce87bb08520bec3db83070a361efa0eac08706b60d540048043001a07547128e191b6a0dd41df813d027238a4705844b266d0efe02080631c2e07b402c879083ab021c1ad835500120034061804300c6016409a81d51b8e36dc6dd839d03da0c0e175814883ab04d4004800d0186010c03180590082183c65291e3073a054c72781ed1cdd021e004815b03320034061804300c60164043843703aa0efc09a859506b20c0c7248e691b8207b430791e302a50c0e1ac81350186016416380490606117c3e683ff01360e0c0a991e311464af46e643ff86b204d403185ad1b6e36ec0f683fe8b5b04d4031805901ea0ffc72181ef257a3952181c049058e018c02c85ad07e20c0c6e580f51ca516b609a80c300c603dc34a91e3114636dc6dd8dcb03da0e042b545a3881e10ba2cac437077e030c24684a10b460b1c024813506b216541c08ca51b95165603180590b2a390c07a8dba8b2b04d40618063194a36dc2ca8dca8b4704d40318e491cd23a6c0f683f107020ea21dfc3bf17ca168c15c80b1015e0ab22d1c357005202cc8c080a106264c3a1dfce85058e0efc1c183811d223a3c25092bc83ab010c0ad8009010e10dc0cc800d03aa3a241bd82cd1d0a0efe70e8e670092018c7238135018601640f692490c9e053c0da8e3283ab010c0ad8009010e10dc00680c30162018c02c8027077e388c7268e951cda04d4163804903da054c8f1864b0cfe053c72f8e39039207544518dc4877f066405880af077e0ae444c456b826a0ea21dfc0430332145c0ad8009010e10dc006856b077e4ae41b643bf8a2e10dc25084a7085a0efc09a813d1c510efe2d6862d059a0dec0588063004e33a42a581cb0d2e0efc70b8e190b4638a21dfc37b077e0b341bd805901ea1c846e583f10e551a5e03180591c92387c07a8dc08b5b189c1b6456b86f6030c031856b094211346098beb17e6165609e83f103da0ea22b5c0b301420edc2ca81350ad6018c6358beb03da2fca2cacbe518d515ae1bd83a907ca0fc48fc4517816202bc8f481bc886f02cc0148077086e46043654437886e092403b80b301420d641b18c070c5a11342d283b6886f092403b8071016602845eb86971b8a31ac1ab83b70627129c316424980e201d40588027049236e415081c8849301cc03b812306b2384a0a9c69504924772043c0430012021c0cc800d0626054c0f68595050604d406180590f620bac0a343138012010c04381990b2a0acc0a981ed026a003421b8323073a3a140a481350186016435682eb246201d403983131cb63844222c24522f510de74582b3016202bc44c43ff81864d241d442eb8d5a1aa4918872304930c0c07b415380c60ffc724400982b6010c00683270492054c17583612072018c0048361206232ac06180b30142)) (q (ReplayFast.packedGroup 6 0x1cae5d5822f042629c2390c0b7055d1c4e136825a8d970a6427c46c98012217a360c0310066074405c917e8d3302d405b86988d7b04fc15646bb8066008c07846b78baa18ec31646b58bd218ca358c3af0c7e169a006c4bd0bbe0032351c39b095d059e0b38c728d3f49948d48c728d3b2eac8e092648d33074401a917e8d2f110c3d2468f8842108c5af468b8abe4752124c5dd04921db233fc76b0ccf1de42c846598bca157c3184655973a157c5cb464b8aba15a45b7460d8aba15a45e345ad8aba15a45cc45958836109459b43cd879a174a2c1c459176916062ea8d9a8a6718fc25745178b6e18b227cc5d5112d13ce18384fa82a7054c5b944e9a2c213c2272c55d23a9137e79e915e893f1d943d3863288930be40c884ec88871e3c93244378012204a209c41f08422daa1ffc2f124950fe6692853287ef002442643f3883e10842098b4e87df4824943863287cf15a453143d98abe45921dfc41f084228921cfc5e9239d0e762f2881482ab17840aa434586f60d1202cc14100b10d4e14f88a6860b050c5de426180e6185c30c8077192a4654649807519124a3c643923f192e171c2df8260860715246a640f5828203d2180c29d25810bfe31d92b684d303ac1344287850e49f20fbc1f70e590bae28f831a85a30b3c41f415b89ee056a167c07300ea34c215cc399054f07ec05d426189ee14544004253872a0ff468742498f1e180a11bc45f0f3d075640d8459102d074e3458001002204420ccc01f00660bea0b1c39303f614ec2c2415b99fe19620aac41707760fda0a9c55f0aba2db207ec5fb04bd03d606c84488197134401b409b8bba026a059c2d50e5d028632085a6812f141c976406b82c61e7202cc391268d010e2a584d3069a14f2020c2a10c7e1c4a014c5810172160a013c55f0c661e94376875f049a16c427e400f8bbe12d49698602801b2294301400b89ee4bba004c063001a010c0cc80090016003c196803b064e0cac7e99003202a0d847708027257a406c27b81b51f8e228c43c92f0804f002c0318009008600340cc800f065a3f4c34f832b202a0c9c8018fe306c23b841af8c7b00760374013901922fa040c0da8fc705363fe40bb82731cc1009e007832d064e400c195901506c2037422f84ad00331894097400f81ba381419483251c0637f41af800f0032094c70383e7073d00665ef869f01ba45f40818442801f032c72083e700d5002e00480430032002c0078def064e03d434f80b301424c3c1958fb8801f002c00c800900860034031802900760c9c19580f5001e009c7e887551dbd003e19380f50d3e02cc050930f065602cc057806300b2003c7e8835b20223f8403b837b059a07b436486690e121c8c19f81370876121c80b4029801a00a4005874a8053002400c800b0052380c1ce80910ff500a65ef80278d3e1b02005c0190012010c00680b3015e018c01382e9064e012435e8df31bde4af46fb8e0903da0e0c014812306b237b470080c50266002c223843b090e381a014c0631be637dc0f68def02a618ac02c8db306da494c0aa8ded0f6a4cdc2258e06804f066400c800900860034058806300b2009c0148df31bde054c6fe80971c060d841aa8db31c0201041bd82cd114619d4384833f068210ec29593371bda494c0f881d11be9025e1ce8f46805300ec1958029036a3f148ed86690cd6478c7f0922100c63f440a781ed03420c044518edf02463ea403980c524dd00a60148361036a4af404b803b00c6019c334866b2442478c4518ed701fa3b8a04bc03b00c63b543aa8fbe805302c40318fcd257a3f7480381ed0d9213dc334922124aa4bc47ec81d31f81006600481990086003400c8029064e025c07a803b0942129c246869f0c5a11341af8fb5200a3b6c09b8ca481eb0fe46364097894202c4057806301ea025c0ad81371ff63f540da82b9054e200c7e4415b812e02c405780631f5a06d47d58fb30572315a07ac32700761284031805909be3ed47d68fbd06c20e047698faf00e203d2014c0190942002434f8199008600345ef8e070f6a00a418981d50492056c6d941d587020d840918dfd06b237b41638e01018a111c19f92130225056e00480190086128470387b507020034020815580c637cc02c8df701eb07b492840298942381c3da80631be60d7c1b1830480330024021800f09d2002400c8043001e0fe434f8e030332184c0068df700c637cc0da8df1029e03d4316804703da0dd4014801b02aa36cc17d88a309b219e435b817482ab054c02c81231bda0d6c0628e011bde0b34099865482a702c4013807500e237d46d981d7039103d61ba80631be6104431f84a31c0e1ed407a84ef11224bca07ac0631be602cc058858905a2382200cc0430012003c00680630052006c01d832b1fa20bec5fc84d9269a3f12007c6bd064e0cac80040098086019400c8153064e00242d9804302a60c9c19580190012018c857800d00b2003c86d40098012056c0cc8cbb001200340a987ad00860c9c00c815b00c6016424684a103aa04d407a90b3001e055207ac48d001a010c00480c307020fc43b4869d0fa21d3c07a41d580c6016482b9031027a0e041f885ab207105662dd85b7081d054e004815b033232ec004815b0332054c30987de82a700240ad85ff086a002400c800d0186010c3e881530646) (q (ReplayFast.packedGroup 6 0x380e02e922c8ac304cc8db41bb837615823cdc0730f351c5602e87149c0304d46e44dfd866237e601f80689bef1b0c3378067000a0682088d2f70656463c3ba8015000604426fac07324d137ce14d82be971b0a743164b7f885a185259fc55722e9220e44186028d1f2dfc23a868f167e10945c64df1809e014c0934def816a02dc2c34ded8a7e07dc28a487b80f201fc1b6486b90f621aa6c6c0b11b19132e265817d034a088c0b64deb834a05b2288c5110ba52ede14d812e90f3117c256486590ca21e2571c12f0256034457147f580a603c2096c11901c604b2232c7f508ca2eda44fc3cb05cd064e2fd889e8303064c0c04dd9853e04bc09580e71bb137a610e91e09bcb15ec29f4c5198a2105c2118b049bc711d44344de188be18d26efc4291bbb11d42564ddb8ab2117c31b43cd8bee0f326ecc07b006d375e22d89dc9b9701fc6e54dd583720a424c9c98d08b6264a6e9c38b0911321e08c8c869b9f04fc8d84dcd825604bc90381bc9b970b5c01b4d9b9b362b242118ad89b3710846cd4dc9818603da6e3c42111dd219643284251b691b8e371822c972b028c5ca4181853e06026e2c11f0215162e100858a9b8717a46b74dc1843a4b426dec34b06cd36ee73790db064e438a5ddc2e5177635ba6dcc11708a136d653d8a8108422a2a0c0c1811a2636d26dbc5f90162174a6dac0e7047d36ce061856a903b0b54689481b903a206a6cdc425158536362fd83cc9afb150c2bd81c89a9b039c01b4d25934a10844cf4d13843e088401b40b18446344a057c063016202ba689c225006d2e9e4858421121d16ae02f85aa88cb11945d34d0b8c6a4a1c14843c18782119c8de4d0388be1a5a67fc09106d52cae0758242961b174412e487990f22a62438c871161a2c6c20f8b2a90e321c42118421161133ee2118ac499f3234423388ce83a701840e94cbb822e115264bc28d250e18da64acad508ce2b5a06ac6ed0f49034e06980d50ba5059e0b39270992708541098a6e99134aa493240af815e0ab412d4c8787a2114252bca3508b6295a34bc69726a924ce4998928972f2e5c1b548b191621e8a640c5dd18eb0f6c3eb4c699172108c45b4c65924a108c48a491b8846246a630cc570846105c4d04c57936210744cf4b7f96fe108c20b8b4a96ff2cfc20e8b7e98a32c0c20e8b0e981b0d5c3164c0187721e0a5fcc415119d24ce48c841512652f868008dfd06563ffa5e1c1b917852f1e2c7849297870cf429a4bbd85aa0c725dac4b70a5d2eb613b8d3a974b11644e84b9d88b2292a11ecb790479292622c8a4889e7156c27946678eba199a5cdc45913212e5e1c88c00972b029c2454b8fa3f645ba5c5c3b1075602ea5c4c5f70ba6032e26780ca89a3134401b48158d2e20525c2c5dd1b190ef61de84dc970711943cf4b7982f6062401b4b6f850634ea5b6c56917352d465e1845b172919d63848674877b1d4c1de4b45831209023e3c5e30f8d2c46300916b25412a8695a8776952b15743da49c9939211644da4a918362097a547c08f025d138617484e09367115c22d89b2948746e48d982e4893f127c514c4b70a6121ee22d887a915b116c45647058e0a0ad2496c45b146122c63ae92cc915b115c5c248a98722120a453c1290256013602680f08e0b198438248a584f20d4a44fc3cb0ba5200e2ae880291370cf417483669133157435a48978bca2d2244ac7510eed18c62ae85e90c6122463ff92392395222e0868128910f0bdc27648818842108c487487fa47a180a3eac45908b62a823e1c7c30fa921f62f185df152921ee22b8b38804f17a40134879955e107c54548778aba4592331c66307c521d610985e3049921c64388b10877f0efc5128a57083e28d21dfc875077e109450a48759436108c5154871884a2c0a432ca9108462a02431c93b1232107c49447cf89ee4bca3e0c07900fe027c05692988b2b21943e084571451106600487ce87e7218c1f98595083121b643183f3103a24a2431c87110da218a438cb79171e107459d486d882e108c5a2486b967611645a8486788b22332432c7c11455218e5b1841517592186109800c88332e0c20c8b4290ab132c0be84ec909b1d5422d83f6905f06d4080481d88361094486481b921e1074496481986da02f41db481781c247f40a448158aba4d52409d3070c6520362339354900748ec93247ff8abe16423fec39706311fee183839c8f7317743dc926489a317e426885d28feb119c2318bac8fe745ac30047df8bee174a247c7df0932123c3f3c2b7260a46e23efd15f246e1e2c248916123711f762b4879d23e2496a3edca8f08ae2a4232fc65f0c051f662ac85a68faf491496647d59712115c5c747d3970a115c5c54533875e14ca3e8c05505f51f2e2b485e50c611f1e1098c0c8f8b46948ae47c388b611645db47c188b2116c52147bd860e10743de86048f7f1d443c547bd8f261d8427d47bb842617b439c47b98f1a1b8411685b122d91ede95782308f6b4c1c35a47b18bf2097a3d7c45b17991b9625b82130bd20b9437286df0ea61ce41ea92428e9f1d3c8af47ad8846457a172c21304590b8e17182e48f3b12f42b4852e8f3305bc8b64795801220d23c8c3851b111e3e08688688eff15a492d475797ba1eaa3aac00910a91d3e10992788e8710743004387870e0eda396c5f10a29) (ReplayFast.packedGroup 6 0x1dc75e8ec903f63cea38bceb31e6e04f407b8ec707e203041d440178e2e005c18a40059a423b0c12280051ea1348675f88631d763acc6d887731d6d00160028ed100170804761400581ee3b1c1c188631d763acc09c807300ba3cdc69091f3001636c4002922681f30e2c250848281ef3d347a28eb31e823cdc07b8f4d09de3b0c7a480f9048a3d4608882b09e9307e47958ebc81ef36c404c83711e9a13bc7598f37018200cc18c83e51e9203da7a7cec3242a3af27a6c03306363acc79b80c106e20e541c78ecf1d9204f403b83a900660f9418e40f99d663cdc060803301f20dc41ca838f1d9e3b2409e80770c920f9418e80f9072a3b3c7598371027a3cdc1c78ec900ee017469091f309de14340d18eba81f336c4019831b09de0c6479b80f91e93463c6fb8f458a1a3aea07cceb301820f9407c4f439d663d0609a8eb69e7b06b4190824507ca4b9279dc53b03a13cde0f48f371da200c47a48f3b0a1206b279dcf3b1e913c9e2a58d068a230cac6d8450f8a1e144238ac5072325051638a830c822336c479381451d96044476388631d7602dc19a83311d9a3b142428d0f04a6141c1f28ecf1da23acc7a181f51bea3d02793cdb11d6e3cf47678ec3027e3acc75a920d19ea3c9c337411182223aca654c3231951044608883f11e7a3b3a088c1451d963adc1ba81111b613d0e1c08f431d8d05166d888631d76017c0988ec3027e050c75b8eb31d6a483476780731e8a3b1c7a18145231e1dd41f280b31d7e3b140f68f4b807e489a0a2cec302863b3c09f8f451d8e3d0c75a807310c63aec02f81311e9605127a1c38506fa3b447a18ec89e97218c7a4cebb1e8f07b475f4f459d8604fc75a807302863b3c75988631d7604c41c083f10b563afa7a1c2dd012d3d0675a813f1d853cfe93a81d09e7b050c7614f3b9e5a3b0a79cc1b31d753cde0f78ebe9a3307f474c8eba8d1f01d40ab92f2883f3b44052837907060e141bf8ecb1d8e3b3c76483fd1d9a107c28ec4cd2421107e8ca8475230614742b6868f16ea2f3420f8b9e97eb07ac5fa8d189e6b0fc47594f339d8206bc75c42c7a4da0b1c5d3cba71d91004e00981a09e630b743974f2f97b2479a796c2571d813cae03a92dc9d3336c46b2c1f50656056a5d3c3551d89220675f81ef0656056c75d8881123f06bc76048819d7e0cac1ba8eb9007a01a433987372499218e0d98ec0858f13dc1638383062914166b2828e8a0314142804405880a3a641959142880b0c8c1938eaa8803218c5d38881084a247a1fdc40107f6174a0b2c403080a0592794c3c91a7d30662fd84088d733064728411d823a1ae2775ceeb1b493c9e09c918f23d61abc07b929502253c960278ea49e470b5c17d4f2187521c5400ac01506191cb6266872c912f179c44b4021804200d417d4f1fa2be46a48ad4f1d996215023e0c5530f8135b63208d6c8a8b02b4055807f00fa151278dcbb3067d3c4e14c82bc9e1b00d401982269e17060c59545818aa21602783c7f325993c1615082be9b470dbc1b582e9067a368a23bc34708ee113a781c07d00fe320a780c621085212c277fc33d17693bee8b784fd02de3be60cb81b69def0cac6684ef58bae17540d585289de714542944eef818604f407b4eeb8656362a774c5e31dcf486c1724ea787ba3a9c06e862922ee22e2771d1fb09b53b8619983351ae93b7e0fa81ed1a793b760a78edb83da068276bd1e30c1d3b56027812e9da70dd41d14eb1836a2fda757c1ad036d390625a8e409bcb16e43138de49d5b18840a184ac9d533aa46b9832d17fd3aa6192833318053a9e20880dd0205220e2f188829d4b175c1054ea3899a14fa43fc4bd0ab621fa74ec28505793a6e1fe87289d2b0a7c6674d8d9b1a00da36ac3990722341a103c05b00ba01846ff417383d6054401e82070daa05ca68ccd1923b53a0e30c862c902f030c09a88169d034b3c21187f29cf7157429845878732161a739c6bf23c6020a737c267199d15de2bb8d06961b170c586415b8706056a736c389063d161e10085868db31abc36c4e67a43a044a732c0c90225398693a81c88d8b00e43624e5f89d6393239fd2750e7d346668c82069cbb0cf422746aba43a1aaa04ec1ef0139396e277814f0341395e150854d0d6d395631d84b08f130e3c16e8320802f004400b87889c4b1524712425180ba017c12846858aa21a12729d2310c9e0f0c6e44b6f85362dba728c3730749393602a81949c8f344c01b80e5047d390e94186349bd317442e28408917f22fc21088b88e9b17646f4447388e6044c90e874c8ef716443bd84da854b0a9415d4e4189b638e6274875a9c631d843d3435186a2113a717c4f124ba45ba706c26f0575137625b87530eca383426e467f8532190415f452f8cfe14ba5ddc5e9177538b6594845b162538ae2f491a7237138a6202840324e9389e1bd82cd061907360628133022505ae0e681c902d614f232ec4950cb93896263853e9c4717848e34e21821a0a3a70fd2090dea1c0415b428f842a0a3a2c2c52b0b0938761dd83f49c3704349044e198dea0a3270bc16f22dd38562e785c104bd384e10a87389c23085c1264e0d945205bc0dc81de99d302446744b2b853e2caa5d6c2971759382e32184ae8893155c2244e098a964b22703c63b204d09d62fa863b04ea2dfa702c05f2629)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f72087c5d9171903ee2aa84ec81b3156471240d7849e0fa48dc409da2b648240df82c102250266174833d19d1024e904810d1ac62e12015c54b0bee170c6b48d3f022e1b54244401782861222009c34f1995002e2ab8cfe800f0ddc22381130d4e47ac336867b067e001c4514005859248aa001c0290b120e4c2a140019e763d1c00b80031d923adc0158ec71d6636c40498ebb000219a464292210e52369c1f284ef00261dd2001ceb306fe0df400240019d6e024c75d8eb31b62000405f801700563b1c033800b00063b148bc80b309de0f946fb918f0ee9024e7998db11d7e024c00080a50222026475e8bf51d850266049801700563b1c28687248127005c12280931d760264759869b1b61024e122802b1d8e02647598db1123e3ae40498ecb23b619a464280fb07ca19da049c02b1d8e36c41bb83791d9e3b4428980d680573acc1c18381000b3b440028ece802f3cec75980930cde1abc00b82b31d6e04d40a340179b6204440158eb9029e00040528ec3012619a4910819f048a3afc5fa8ebd03423acc00b917b1c0a04e475a409380563ae48ed8db0805706d476040179d6636c403a807301263af475a84450d35002e6d8803f00ce36c2000cf4300163af400b8ec700ca044400092151d8500066d8805b1d7e218c75d81ed002e3b1c1c78ec9072a3b3c93386d300023b2c1cb8ed10b1e0834159800b1d7a044469a8ec280170004765802b002e3b1c75f88631d7607b46d8805b022201d4795924909de2fa46fe8ec505aa4bb418d8ed1017202741598c2d1d85000600580171d8e36c400084ef22f23b1401f80d917da1c9a06cc0171d8e0e2400084ef06360b140ad8ec91da204440328ec3242a3af4296802b068100060ad8ec91da2005c7638389022201940b18ec3242a3af429688631d76055c0158ebf03da000438d86bf24ae2ecc0e083430876043c06c4163802e3b1c1c4802b00ca3afc4318ebb03da04440b18f2b1e9d058e75f88631d7607b40ad8ec900ee36c402d802b002e3b1c27791791e963b120adcec3002e3b1c1c4802b00ca36c475f88631d76044490a8ebd1b4e13bc1aa871b0d1e3b14910803f0cd201a41998ecd1d363acc09e8ece8057005c763815b1d9600ac0b18ed106fe369c764415b82b63b3c76180171d8e01941bc83731da23b2403f8c8a82c7044400b8ec700ca00ac768837f1d9248d41b88ec3242a107c394402b82b63b3c76180171d8e01940158c8a82b73b0c00b8ec700ca04441bb838506fa3b2c7688ec9040248d2036c50724b1005e7a1806d1d96005c0058ed0802f36c475f88631d763acc0368ecb03da04440ad8383002e0cb41f283f11d9a3b3c2508dd280db0bf475f88631d7607b46d881111aca058c19583751da2068c75e807d03f602ec7598f410f6601b20d1cf4310c63aec03a83751b620cac75f81ed00db016c036416583d608220b1cec71d7607b403083711d323b441c983991d923b3c03b82cd0a22058c92492471e6a0c320b1c1371d6d035e8c98ecd066a0e540318111183a306c75f8163064205947598cf50cd2321406b8f3d1d6a01ec0d180ba82c70b54762803f05ba3b248c98ecd066a0e5403486b90b1e3b440ff816283473afc7608ec3014a06bc75c811104ae1c945fa8ebc82c719cc39b86690e120dcc2428ec5007e1ae4164924d068216342c28ed082c3131c27640c1a44219a48ed400b9d823ce475f8ec11d6e167c088805f03da06d46d88eb9029e33548ed82450cd248840d0800b09de3b0c6468bf51d9e3af406081631d91053616a809681ef15340f340d9a3623ad2060c13724cd00ae000802d003a00bc03f8ec906f63b1c2838160800b3afc7618eb71b62001475d811100163cb415840058ee609147618bb706090006088802b004a03dc76380051d6a00041c1838106f60dd47688ecf1d923b2c02c800b17150006000814d1da2348406c8eb31e6e03042b58eb6800303640008ebb01ee3b1c0058ed109ee3b0c0fc8ebd1a321c6c76586c725220b1a06cceb31e82000475d80f71d8e3b0c06c81f904023afc75e8ed100ea055c3e740d987ca068c75980d9048a3b0c07b8ec700ba3cdc9248be903a6000475d80051d6a3acc02e8f371e563af48bd82b323ca3afa0e9c30719ea36c206cceb307ca3cdc06080d903a63b446908e0283a703640008ebb01ee3b1c79b84f70f0e068e38b8ecf000a3ad4012802b022201dc764839108962e5405d40d98e2e3b3c0028eb5022202e406c80771d92112c24540d980023aec759805d1e6e492466080d91da207ec4038ebc81b303dc7638f3709ee068a000c00101af07f47614001800a3ad406c80d71d663cdc0608031183a306c000814d1da2143c69081ad048a3d04324414d829a36c407b88811d8d00066d880f71d8e3acc1f2814d1e6e030401880011e82074a000c0f71d8e0cac38b8ecf000a3ad4088807700023b240348391089619cc24187370621074e02e8e0323de4a7c1229291000e06b42778770829b1c5c76780051d6a03dc7638eb300ba3cdc0888ecb07163adc09a8db103a60f941f58ecd0942120c21d844b029a3b220e9c0f71d8e3acc79b80c10752074c03b8327174d1c5e38b8f3b90c63aea690c03100ea01dc75e8f3b1d91005e27b80168e2f3acc09e80f71d8e0fc479b8031002e13dc768871700ea) (ReplayFast.packedGroup 6 0x3fcc7eb83451fe927ae4f5870482b7056c0de487f8bbe21fa5d3cb7714461a7c56841f1808e2ee20abc15703e206fa5cac54d09aa071429f4b8d86ca04ba578c60d17952a8620b892681b70f4406d42b980fa0ae2534c0a3016e0eda533d2a90c01298621184211349296e4f189e91c5e2792529c267230d1d5e3ab84f09493071426a8dea82db07140b64a3d869e3c9a518c55907251a6e34d82b6945332147004a218bc6085c8e14a1388f630624fbc2b724d649924f5c57f1a0d257602a8c78926705e40c28036855b02ac156492d93f248244f5458fa1ee43442c790fc923f09cc942491b97921f2c5e644f5818613d246cc16f193522a60f58bb8912304cc0a4488b85323a720edc13b03b522061bd933a90c70dd4654482984fa3c2a413c6171cad15de01c806884bf151c2bb4225844a097a412c5471af9208e2f087bc8fff187c6e647f38c4a377235cc6b912650e5e32192d8854f1ca4059836a835f14f42a18397054d057e22581ae80a301440af47cd85120bfa3c3c4b10c460d9a202c13f2429067e0cf8405065a0ca41928e96833f067c3c38333065e3a7a3c3d13d066a3a4a0cfc19f227d1d1e995910a8b2f048c1b54581854216020cbc197125a294a0cbc59714d218ec0cb845f0f9a299c3a38a3d084e14842588a61073646623a3c59714d21484510859714d2065c22f87cd14ce298418387470a4a296a3a1c6430fe5186e91d86028be303744454597846e065e431874314b6065c51e88d90f9a17c431d8a690c86284c533848d1046209c412882924ca1e4c3c587970cc2458438387ff0b2e164453082050aca186c4fb91b9115204dc15b461b84e222020cbc8d90f9a17c431d8a69144217743218a1314ce209c20e860111221e4c3c58a610e3e19848b086e90b2e16441028565032e246c12282710c361e1c2388b848c371894310861b0c46428c18990a4923717c431d8a690bba107430087970e0e1e2c8b0864314261234411882713ee46e423888a98e461aa40a482b6832f10742ee8823104e065c0d589f72372093412584710b620fc4924916d06722fa48ed48818852041a431c7cd14ce17c431d8a690c86284c93287970e0e218c2c782b490c718ec8b28a688e8717c4312862312ba061c93d471383561c4a2f8c95d0be21d0c1508091103b2b8c0f347438aae2572351c55f0bca1b4a2f8c5f1147a10a425645f18bce1a8c3e68a670da6157c530874314d210b42f88d848e871f3453386a30bce1b4c2af8a610ace15945108823104e1d0c3cf879308e21c7c924851b17d2296c20e8a3107fe0bc48ed833a900f0a0c3f9c29b05851d0e2f3874314411f7e2eb93128f9b1f3429947cf9c221dbc8ad47cd8a4e29a43e68a31082e28f423a8a488f9b149c53491bb0f1a1d74291851f14b6288453084b509b60bc4518419f833e452a3dbc2fb009e0daa3d9c7b317a615a45ea47b38aba157c5e8477b8aa60d2c17b836c8ee301c402d8d928e9b04dc5c24747896a1964718839c8ccf157433392cc8e0b150c29e81fb0b111b4e5508590828f157c0a346b98d72107448d46b99216105c48644e980ea356a262c05305f50a0626287de845f1ae44b1828101ba14844d48527135a254c109822f09d21b7a35cc6b9116d1aee3db916e8d7309d435c89a484d709ac6674281916e0a0459546b988b6267a34dd1b5049905862a481608c9b085c3c1459b896a1e8c3d2875d0ebe3bea2ccc4b30b524acc29f441f802617346b44295a3762e143cb849117b9095695491ba81eb10ac942409b8d0e31fa00bc20102861b4c14d80170c9a34ea00bc09b0c42189c2ec86bb0d7208040a1869b0da60a6c09780d100f60e6400b80f500b232c41b68d150fea09bc16140f58bae189c2ec8b8b1e0219dc1b7401780f6050c00b8b9517161d1a04dc20102860ac435d86b90402050c34d86d3053604bc903839901ea026c00b8643083e18b42fc859b0ba60954161409b8402050c34d86d3053604bc903809b0c82166204dc5fb0402050c34d86d3053604bc0688dcf08ea03d435d86b9240e04342ac845f191a161c67285070a023704108840b08221c141438013037202fc1cd874d01361dc414a877595c2116c5784771a54a1be23a6c09b0e2f2e8422d8bce8e0b1fd470446bb8da61c142ac86ba8e0b0a6c22f85d50f9a148420f46d38402050c15646bba2ca1b2220fc399191a107c2c5459b99ca166c05f46b982860804645807b0d374a4c156468f80ca2072002c37f000919de02986bb05f5192617083188b2703bc07380ca8b0b014c6474579809e323a298c8b10c61144e2ae8a288a2331bc8fe8c5e8a1f0df491744f780b607b491344d1834a03f2264c53125460a32241c21d0e9a134207dc4c9031e03ea222c2e10639107e31f8310820f17dc0d5825f0ba2172c2de85cf08160c5c6db8107036d07962a1835b03c90ea623c8db88727152c9a9438f8fe6138a1bbc0350392073c0fd804286e30114914434384fa2caa190c54f1aed0c4630b8fa6861b0b948d986b4860b15ec2bc42c7853a344c12042c181ba4c02155c1b90519095e1508128820f014408341d38e0a164a087c557021d070614e81831cdd06be0a088a8834705048d8419f880a0cc47504163899a131c294415b8c2e161c1554147896a1dea089c1f11e5504460868455067a)) (q (ReplayFast.packedGroup 6 0x386c434427984f22cec5c1879b166e1e3c24c87e6934b03ac488478f88be12542318e1f0f1e2ce213cc79b0842100413c8a1b1a921b8437a927122b626940b781b9086f154421b42798f3603ac13c491184fa041213cc27d04f1242e06b82950aff18fc2bf885788a20e7a379c0d7158611cc61644078872103420383171b4d11ce31f84730aff104496a451d8542337a14ac0d714ee0a5446f863f14f615fc28e8ddf14f9147620b8473970a114622f8532852b36d414a8a80888718641904257821a095a209c6431be5035e06b8b7715a62a2c2f48b6b16860f4c2098b5a87a711645a143bf8c860b0a06bc44301ae0efc59e8a7b1682285493286f30f721a748b2879f0f1a04ec21e8171018a159c2ae86f501390efe22180d708e6215c28e821708a2105c2ee83dd07b60f4c77184b723860efc50b88599b02065a228c5dd23762e143c6878b08be1bd4374920922b604340dc84510772193425a84b710b21dbc43a4859883e065a28ec0d70886215c10b85dd0a3a11641ee91c31431215e06b8443151227b42bf885707ba1a7242bc4e50d1647542ac8a8488e7035c541444381ae29b44fd85e90426470c160897881af216406b8b6b16ee2a2c5698b430bd2104e22186fb0825110e3d5863309e221042ac8b71147a2dd2209c5e92412456c08681b908b62d8c6f1841f169e2dd41dd8841096e19343d1427987ba3dd2089c2170bba47548af92370f1a1e2c1cf81370dea1ba41c2915b0226093206bc8591216104406b8d350802042e07582790215035e485885710b210ec2ee841314f62c0c10b888322ca49943cf8499026e0e143c6878b0dea4584374920901ae11cc127441390b2242c20b89110842215c2098443241204345438ac924c92a1e14f8a8701d604a2221c4430ded2a1e35c8d8119023192488c411053e219446f8acf14f9104e208829f167a104c20b879f12222d1c22f84ab01d62d5c671490b90ae21645858b5512162a242ee91bb0f1a2e1437a845f2412456c08681b9191a1142485d1bb0f1a1e2c37a9161150e29ec90491b9021a117c22885d1114a242a543d1bb0f1645843c686f5053e176422d8a872412456c8dc84e5021a06e422f886908a2174445284350f2a107c5af4a878c322a04321887717fa2a1a5aacb690d1613948ea8b6516ce156451e4b0b90ae21645aa8a8916161e6e8dd91d5170a085c91b878d070a4a7437a920922b607cc3cd4b55a37613948ea868b0f1a1e2c2ac86f50dd217743e78a85950e28f45424857853e21645618ad116aa215a6a6c55d09b934d620887431c7e09e423a86b899631e8c4204b5786b204ba5aac411082e366c4768ac5159f03ac23a8ce3025e2b361ac84aa90af13948ea868b159e156451e8acc8a3b15fc42b85e30c021e3437a92090a3a2ce421e839e8a3b085c2f186010f1a1bd414681b90f1645848b2855908b22d641ec884116aa14745ab485790ae2b0a563c0eb02091e563ca879e88e703242394a7f83060fda42cca7f10b2051253fc183028a0fdc42cc57f133e116442c8ac68aff29ec22c8a7e8afb15f42bf80ba98ff03ac13e810098f332c46834ac98f1a1bd45648c7f15011a0e150868295072b2c5b58a8318f228725c7c3bb171d348633b812e857305bc1fb400980120ae25dbc009176d064e004819280a300240284933801224ca0d7c009035d101600484048137002404d42c780120b1a07dc00901f5032e00480ca971300245c445938012164a083c009020d120e0048482860b00241824d1980123cba689c0091c8d34460048dca99ff00246ec418180120602672c0091a252e2e0048b8a816300240584b7980122de266ac0092429322e0048c8a8177002405d4037801200da667c34d098932c63948514995305bc9504b8f896a17ac5c74b6188b62d8264dc1b903c5323620f83b916e612dc3264c7fa2b606e40f189a498f3178c10a91c30de603740868257134d31be0b787e2985b116c5644c1d885a39525aecb6f0801104e2098b5c983713346f64c19a40a04a24d1c5570d95216e1cd885a90bf05bc1a1485d842a1f5c1f091c290b70cf468848598bc6180c3c686f522b606e40f189a290af116456348518f6e466a1a8c009176e0d4401b468780121a1a11ec009047903660dc80d8909b0a0c15d48378a9a18b241ac00901de35323f8c327215d13ce25e84f28d1300f434444198c8612c2004c7f100120a0c20c47f1909a1d0c004479588be38fa3aac54f1ad9186e193905c803706d41fb40098832006c1388008886f0a840ef40638bbe186a004c01b0012018c144885e80c7002441a85e300c610dc10991c305821fc230dc55b0c351cb630186c98f1a1b842cdc2c1235d0fde15080f1812202be2ab81e680cb03fc980406384fa006a012c0eb0201006e00d841901d6019200dc06501ba018c3648009004a006c21b83f701e20424208845b0eaa10a44288e23106d0196080841880c702bc29385250f2a17a4004885d10ae018c35a85210b362162031c06500c615642af855d10b21cb442d4bf5896a0c1c26d915907392fb61c985cd1a7d2f760d88ef297ab14f42a181fb1cc12f4e31084a897a3188431482c2979f0de41c2837f22a12f2e5ac8459168105169278b4280233c840088144977301c403b8ee48327064c6c64bb787a20f3c01b43459ffa) (ReplayFast.packedGroup 6 0x91e1238abf01262b1c4b1896712de12f455e42479562091c25c809315ae22dc53084e5138929868af878b0e821e4c3b0815509ca251a0aac3bb0bc60552480c5ff0a5112e625c851b048e2ac456b8ae915fa457c530915f0f261d844804afda2be1e3437091af07ae13944304ae9a2be1e343708913097a254c3e383d7235d2b5e59e84b9848e2ac48af85e304f23a0425c42478a462b1c55f80931562457c3c587410f261d842f18b431d0224f412389c0958f29fc55fc5ff086a0a2c5454823897a16b44114abd8ad2208a558cab115791ef625e855b133e1ef44d84abd89ca249a558c5231242457c3c6876b0bc622e4540cb11096e16147834861928e218446d42478776055625e800d060e13fc123815489e72c5458c84f316050ece2ec83b2906b20d43004a638b0a4b32212c2e9084929863c591611712298a4edcc9b10fd25ce0ef8725036d240e2cd81969203236c27988ce91c70aa40de48bb8c322ff2445c63d111522ae0398bb8819b0334729489d851204120bbc03902ed120e2ec8482800f04ec003473fa3ee1cfa07dc30101f513ce2f584f2830306045ab48458c0e20d63c6876b0eba12dc40dd2cd0e9b4a842c2c2e902de109213cc5ff04f112e63c5916111262502212c683178633a2176c2ed0972136a1f1c4e514b90bce6928a61084a26d2177c9030846240210dc5570116079a049ca7f012508662fb85cf07c63392049c51b0a3e024a02bc08f00ad036e2ec8585168a323a049cc7f0e7a036c2778093043226f422d88ab13b508662ee88e30c021e343b5889d137a27844b9821915fa044c59a42198c021e5c383878b0fae1ce417982ef042e086410d8abf108a193c8ea9237056a15b43a692e68e7312dc3eb83d50e71024e06d85dd0c061e3437a85ff137a116440d89e113a20f2406b8e811572024c57e481b87b625243eb89409013276c22d89bc81b7036c39ec21d0bf2099c8b343e3862e145206dc4ef0bfe035c06d83e315020a5c1cf827d0bfe10bc563459399520d0a1f1c0db09de20242ff80d71156206c2728971103613942ee86010f1a1cf437a875d0b262b5c17883ff08b2136c0b788350b5e0f8c06e829f0482174404989849037107445d480981b6206c272892508b624e206dc5ff01ae13bc06d8809157a2a0654085dd162e139454b8ae915612c5e2ee859309ca2b5c574c85f07fd2a062118a80957b0a5c1cf4a8190ee26ea404c0db0bee17fc06b84ef18d222ac8dd878d0eba20244728971259e2592404d1bb0f2e1c1c3c9871f0f1a1bd42c984e515ae116417888351bc62d7408682fd24120cdc4048abc906b2c940898ae88b2746ec3c591610bba1bcc2728a8081b731fc14f85ff087217dc8fa89b30792036c10f8b5b062e20d45478ce481b7186414f91f50bb2174c26785930482036c5bc4adf8312014c1214ad9862e2d6a447c0eb111d2b5e56f8113162d1f6e56b845715b11f563ea87da9013202415a4c2d8bba1f5a5c1c27d19ca2e0a554c0d510812a1e5438a5c95272aa422d8a929127226449f488f8506040226fc45b149e223c4498bc10e9e137c02383d701be1f1c26184c1177f191c3598174971322640cb4b839a2600c411e4b5d88ea2d72455c2770e8522764558d2f11392a8608c8de287cf0f9c0cb48e3954224c2210c8e3084223825bdc9f3084227ba51bc421082e28da5bac299073d2dc6549841715352d8e93882e514e12d7e53b8a5894fb29f45494a9d8bbe2a725aacb57031205ec5aa4aad955a116c54b4b5d8792103a5adc5d108152d5e14f8cd9048603bc6724b55853e20d4672823e968717fc2918278953b17842f18a9c967b061c1fb4b3b83160d0a244c14109112ce670c87a2966f044c47b4b299652044c5774b2f81ba1caa585c5dd0c652c266f782b0960f117c1cd84aa95cb0d843ff8a7a959f1b7c3749196959310742118b7a95170aa487c4a878426178c16091c4950b457c3cb870723aa0e1491b82b5026e3622541c56d0e752a060898af294fb116455149c9a31e37224d9c9b3139129ee321917094ef15a48ea4a6d976e113a528c18b1cdd28be13687429437117c72e43b3853e35da09fc13f18090eb61d983ad017528668d180d293db294422d8a2e8f2b1e545df416b82d61502243c0a3014e121a3fec2d50ff9243e244814108a915e61b3857906d524365a384171679242e22c845b15c921ae21188ca8c930e24324478f8f1e293a42bc1430175041e13881068fb3116c519479b9466116c52a40db8232036a3cac45b17211e3e22d8a2c8de72104597467f8fb21ad2221c3af080f0fdc005933f00aa3c8a1e5c3cb17110f4e1418438877f0a0c3a1439f85060efa0a2c16f0619035e13c839f052a035c13c8b6b028a26bc30c8ad3175a289454582170cfe01042dd83a9056207e43428de502de365c5ba414584f2051214ac279052a0e7e5b1845b16850a5613c82950552035c1e98b5b0c320e7c6a08041135d0e7e14592d701fe4c044d742958bb2035c13c829f07a6110c5ad42798de6035c13c8b5d01ae09e4379829516de0e7c22f91bb0f1645843c7840710d51e3e48792731219101e1e4840719e11bce13c80d7052a215c24cc4110f290a5613c80d716de237a13cc2950bc60aa406b86f3121609e44388b09073e18145c1845f08c61e345828b070dea))) (q (q (ReplayFast.packedGroup 6 0x9e474089e081cb03ec02885e30c061e2c8b08899137901460c782a1022603942f186030f1a1b842cd809101c2063c2eb8557054203ec163861907924a5c3bd830115424c041f385f700a2079a180c2a10c321f7c2ff8644858f178c301878d0dc2166c3c5916109be22645ce418f81f6044c41485e30c061e34370859b0b0a1e2c8b0889914b903ee29182c7053e044c07580e1098203ec0c7830108b62752180c5e30c061e2c3c6875d254205bc12082110e710b1e08980e101f613040c7845b13aa178c63a83c6831f044c07084c101da03ec24789b481f7038407d8112823b04dc54140fb8bc6180c3c686e10982166c2c288290f1d03b6076886b023903b608e80e1022603ac0768429122103b6089811d0bc6180c3c6875d0b2638b2072c301031e03b407280fb05ee2e0a0c7c18f0aae090416385cf110d0b1e0c7830104820b1c2e78448823b15b426180e1022615fc21485e30c0604744cd457f932615b604882a10256043409780dd0bc6180c3c686f50ca6470c49644f3896e1d343eb44c38a46130c07085e30226130430186530f1638b439c898c8987148c07081130bc61304301878d1c5a1dac2ff88711501130621492d6883710a46718475159904763c591610f2619842ae8631160e1642070c11301c2047420889a4823b03840898b3b023a038408980eb10c24c044228650823b03840898b3b02260384414841b023a270220dc113108a03821e1c7d3115a160a08ec5e30c061e2c8b08a7709e503862f186030f164584070811d0786106a238c471084610745134471942e105c50a43c3882215fc20b92d7113228fa0aacac3083a2b5208ec5e30c061e3437091af01c2166c1ee8c5681c303841e18155023a148c272848d0bc6180c3c59161105628fc41691d5237215b42b7923708e2316a1f3c5e30c061e2c8b08b8907cd04761e184d90bc6180c3c686e1042646bc08e80df07ae1f1c00684c10986146c2f186030f1a1b848d78ee9008e1e2c374821304a220045df411d823a0f0c28d85e30c061e34370859b0de61ef44dc46f397022d044118b9881c304741e180e107b61e6c4ed851b13d903861e184d90bc6180c3c686e10b36038428d83e39372116c4eb40e18bc6180c3c686e1235e1e2c25e87bb07ae03821edc95508b6256208ec523078503864bd8ee90bc6180c3c686e1235e011c109878b0dd21bd49048f1f049e03240a88175023a03821e1c3c307c60f6c51c841714590f6e2f187d707b615fe513841d1429137e44c8a32883728dc513841b14550f8e3bf8ac912190f0e1e1857f09be178c301878b22c2224c1f1457f8786178c301878d0ed62a0413c8e8112a90f0e2f186030f1a1b841e1857f0b36194627289e08aff15fc26fc3c70f1e0f1c2f186030f1a1b842cd84df136d0f1e1e185e30c061e343b5878b15020f1410b873912a90f164fe845b14010f0e2f18b111e0e012c301878d0ed634bc25b878b0dd21bd43708213235e05c43e3893f04a20f1c1e183c5187103ce079824e89e749cc59441558226194459d865109e631440aa8523260225220aac5e30c021e2c3a087930ec21e3437080dd235e283450481550a362842279cb0f0bc6148c62886010f261d8428d84f28ca319442f18c510c021e343c5875d22c222cc13c92cf0de62cc2459c1130ca222cc6289301131e147c2f186010f161d043c9876104f23a040aa8b2c9167037407585e30c061e3437088b3235e263c50783bb096e194c3c148b38bc61b843b591af141e283420b8a808ca3044c45985e301ba03ac3288a0a91674c044c6486b9676044a422c5e30c021e343ae85928e5b065c06e86508227044c39688e10846237a396c72d18d2044a3bfc5e30c061e3437091af1dd21e2c374821304a21dfa396ca7f02261cb443588cc8eff011c301878d0ed612dc69787d702e21e0c06382cb1866317a2c2c6030f1a1dac25b87d70b0a45b2396c5e30e59194e10986528aab0c5c123c4390815061e99f8d110015044e08988e70226061c049824723761e2c8b084e50efe2ada123c18710c2044c2aa824711c1155653f81878226061c45944b992ca091e22d896a830f17fc14582a1048e061c2aa851b12e5091e089884511c9044e1238a7f022612e2430c29f0bb220d64718320848f2314089c4e5106a2494123809314ee044c57c4247906a091c28d85e30c021e2c8b0878d0dc213941f391af13f20f5c43049f994ee2e621f3c3e70d692526272899a924b20d42728908906b148c1234653842e27e2123c835048e194c4ca48938c7e153c1d7867e848f091c2f186010f1a1d749678278906b29fc41a915f0f16458415088930bfe0a2c28f89249127224c543493fa2be1e2c2f182130e71091e1238093127e29dc4dc493f848e024c41a8a771721109621292cc8ca729dc59b4247848e194c49085e30c021e2c374878d0ed61bd4370875d07ca4b3495083c712a9194e2f186010f1a1b8441a893e878f012c69784b70bc6084c8d781710f8e094416580c70cae194c36883c7087e11045da8d1f241207cc944493f8b3628b2492c90302de3ba45af48358bc620d2481c55112e5091e481892501262a7412386010f1645844a285231291249612389030126249448a8945127e0bc4007494989e22522481c247118a091c47382470973181c3c686e11205) (ReplayFast.packedGroup 6 0x5822cec07f05ba2d521a9c093055206f41a9854f0b3a46fa1a9c75506a61dec29080288ef714943968adf05f600d416d8a7f03f51cb62a5887b19d215565aa843389a60ddc2aa435381260aa43aa81bd0bb2191432991bf005237bc1a98365086603ac09744338eaa47d45aa812b00660b648d882470e990d4e219835301d617442e792ad05ce2d52219d1f516aa133c44f84330e591d563aa852700fe2d54049834d001a0d2c3e1475580fe2d541a6834b006600a46f787550a42024c1548645037a46fa3aad1b106ba4a2a3a6c44f091311541cc84888c63134c31847479d1e44b4195913488cb10bc1f9848108ca44e20fdc54b199607ec29e472d90da43e2379c0b51d5d1b4e0a990fc81970b9c06585288d9b18ec30a468ba2624334296913a8ca7185c5fe46518f6643f2325d1331d1a0cac895459b8b8a2b62218c4311d190c6e67283770b3505ae18d92ed1b4e02e40b546318a8e209429e46119d1a0c9c895459b8b9e155467245938abe2f122c2c4d30aa907260e480028adb116c494425d836209722aac34d199512e622d8bc888932c448b7894484ef2e944de41dd83ba079c2a68f3e812709dc3a180930b96229425c829788721122049d2ab04ee024c0c08297031611aa123c5f70aa9024e3aa829704ee091c11f80ef01ce4aac04984b90a07176429483cb16a9091e13b80250b8a1744955827701262d5425c8247062e14a226fc50d036d11b62fb80cb0a291126200870e886344cc198912487f7140c1fd441b880612aa0d7c4c70a9206ba161c2c3079b15b4193833122510b0e8918e850656448213dc3cd079600da0b9c33106564362085cc691191024e049810b111e10c413d87428217024c4478434812712e41618bad04ee1d0c04984eb05ee1f045ab4093821609dc3a1886d052e0b0c56f8bad0a5211249558b5504160b6416d82d702e6060c04983bd85b600cc01a837709bd05ce3a1810b02e6152c049c093083505ce3878cd90b8a035c3a1810b0566176411482bb036e0fdc23681f717aa0ef42c2809302e625341d0893a8b0b39c4875832b21c905ce7558173219d0b0e16182770aa60a5c0c58d8e85872eb413b85290586188c224858506ce1ca40cf80d68b0b14a413b84490c860fcc23690f88b072a6422d8aae8aff29a4019834b06b246c409542c384ee0a5c161456fa5e206840f690ee8adb3a1c1918e8a8a1314240db44c389863912163cbe1058e15b2224c1ab089115b63088dfe832339b40c841538c96054a26fcd1119950c4632083108987427c19590a28007000c29f41fb83f6072225cc29704f618f416143bd9c7a4234195908886870d0c1de446d822629a43be83b688d7154c17b8d8e812717fc0498528889308743d8441b9252116c49d43e79c6e38ec1918e34877b0ef472743c784022c221dece490646392a1a1c34306620cac85643438fe242da190c03b00720002180ce69064639aa163c331064e402a11ccef106563bb20dfc55d0da506461ab82e6823b1d1c08e90231cf9063e88d91130a5a432a0bfc17f1cfa0ca473c417f865a08e2096c14f1ce63b6a094c5cf05cd047698f83231ced044e05c926081db1efc30140e192fa11644bd40cd8eba1dac966889b176901463ce8a1b0f9500360068051019a044c0708a9701da2a7c430841715721a2c0498ab481c30034028819724ca25c43c693010dc203745d58a72819b0144556800d801a146c02880cd22ca15742b48ab6819b148c006c113001a038406680ed88522692066c051001a03842ec829f019a2a6c53e8b710bc2186430083210f162acc8b08840819b0334070c00d00a203844fa80ed24ca1e3437a8a7d1bc6388453840ed81c201444fa8a9b0bc2180c3c686e112da2cbc98040e180a203844b2827905e230b2070c5dd0b09033608980cd096e217c8b6400d81c2044c59d80510bfe219402880e1022603b4303878d0dc2259422d89f314de324c5d583d70a36003455540ed8faa148c15080910f821dec1fb819102fe04b401b40e181da014408e8a93190212dc089834301c21e6208ec11300a203b454984b710be0ef2076c0ed00a212e2076c05101da2a4c5bd80f185421ee40b780f081db181c3c6876b0eba2a4c25b8a63077903960b787b881c3024c43e40cd81262a72028c113019a2cec06680e100a2065c07684d901ca2612066c0cd0bc6180c3c686f500a2044c075829f025204349048af30bc6180c3c686f5019a044c075829f02520434904875d00a2024c1a18e1715ed03ee4ec845b1375033607680e100a2065c4ef85e30c061e3437a878b0dd2084c8e18ee9008e09440b88805130a48248ad8e110cbe093c2b081eb037e1dbc36684b5019a384a076c05101c22662072c5e30c061e5c383878d0dea3ba410991c3008e456c45482b481c301442f1811310521cb498040518226039459d80e100a2044c21480fb0bc603b4301878b22c21e3437a86e107ca04743f9841b1bc604bc08680dd241246bc44c8a04823b12342f186030f1645840c7889908b2178c301878b22c2222444289f70d6a46e42b7811c831f178c301878b22c222642f186030f2e1c1c3c586e922c221bc5198b8704263ba415a86b5237215a4235846d2682465a028c5e30c061e2c8b080fb00a2226440440e58bc6180c3c591611132014407d80e50bc6)) (q (ReplayFast.packedGroup 6 0xca06dc1b9021a107a019c02d0a3e151c30b8033053e024c003827f052a0aa4016827d0bb210e4635864a81b3135c2d983310c3500b6049802d0316001c13f80d904fa0fdc00688c881b3001c13f827d01b22534049800704fe00b428d85dd0316180c3c686f501b21d54263854901b6185c13e890922ca1e7c2ac83851c4a0c0c0dc894706b615cc4fb8137053e0aa48df83550c8a04ac246810d01d60a44103884709250366003827f01b200b40c5827d07ee232206cc02d0a3617740c586030f1645843c686f507ee042c06c9164821713c44c1915b12dd041622f855917d903de22c88ee81d741fc7458ff71af64132016c00704fe00b429440db9b4e305429e40cb817206b202bc29d01ed00b653f805701960a7c003827d04fe024c0da81b301d6090414a82a9053e036c6f385cf0b8a174414f92ad151e1a3c28a8def005a10d45ae8c18805b102c01640db853e4ab406d40eb8bb208cc07780e7098a00bc16c82d70a6e0f2c1de8501086a1ae400682a906ee1a2c4f3405794fe015a06bc4cd034e05b202bc0cb01ae024c082800d000e09f413f81b503660a5402b839b01d5015e14f8241052a0aa495682c30a0e015c672821905ba10d43c340d7800e024c082800d04fe032c13e810b073603ac06b410b846617641548295037a0b0c28582e1021610d418c83950955042e0c4918a820b041400381b5053e09049568057063504160c88007046608ec049827f052a185c14f80cb04fa17640d982a9020a10d4012850b0c910416154810502520092082c617099a17dc2e982a909de141c1fd8403095a188c683810b0209064600382330196024c13f827d0bb20a540c88435033e141c3948f2683230aa41618617099a17dc2e9818987f6106a094c4a70ca5041685590d7210207b40a781a11ce63c641ac835b086103ae4a5894d1286199c4a182f11251036e14f8ed50635032e003827f012609f40da81b3080210e4387864505520a548df90ab21ae420474681771e320d8c1b284308067369c0b580350c61001e14f8006804b00cc012861080674484742832d224900b635c864a804b0ccc1928e8680470e1c1b640078126091c2ec8835000e2d5401684b8800f009412385d903120bfc31d8007079e3a0c0198023047e0d2c5c68128804729fc01140338b3a46342274023812600940118189048e176431d80071d060f3c1d4843b006a0aa40e7834b08ee115408f82ff063e00bc014848d006633640d88203171602fc05d40338052173c11a80cb045e00cc83f907d065638ca019c4cf006639647448dbf03e614b433e4033807a019c334866b0e12478c1a288a31af608e2003c189048e001c075842d0209001e123818905fe14940198093055200940038243047e04bc0b785cb04221adc1ae836502520c7c8c680b72362408487a90fb088e24ac49a8937171e2472065c35f0321001e04982a9048e062417f863b004a001c0de85d9019646341708e6d0c1212a2065c5d9048e06240038093055218ec0128023037a1adc10f80cb0c2a170c2e082e706be3952065c525037a1adc246860901b608841b180ca844300a416186d2843f0b8c1ab86091ca9001e123818905fe00cc01a8025004600a404982a90b9608d435b8a7f0de646c475780b903d20c7c2458d0d043e0b5c1b2835f045e133c3a38465179e001c22c877112563c541f88ed8843f173c2e88191058608ba003ce891bf6383c7458dbf0192001a0c4c025004600a4049800d05521942011c2470c2e008c2a586b68047008c0128189043e17f430b85d917b20b8c39641898312087e9588b548313008c66c8189047e039c01786170316140a011c0250b9e15145aa8023043e00942e7854516aa008c1238221104e0c6a110c0250b9e15145aa846b004a14a210fc1830635032e73a903f1fca1b147844025804a14840658093055210d435c90f88197032c11f80e719b206240bd851b048e0bfc049821f005e11b210fc2a9037a140a065c2470442087c0658093048e0bfc28d82950ba20aa42fb83170b36010c006840f08be1284475894b129a250c1e685308197146c2fb82470a0e087c5ae80ca844303ac21481048197008c01782ff0442172c2e885f70816103c251847b237e46c4945836506ba032a10fc21f16aa12e600e846d80f233fa1a9c0b90e41091e3bd824706a6024c15485d90a4e147c29182950086003423682e905ae0b5416c8b51037a31ac267859309724ca43ad91610f86116c227845f123511b6123854f08da024c1a98043001a148c29382950a3e0aa42ec8b510afe164c1788d5f18d636f43e1459396da2e7a2bfd12705e226fa267d12f226e0cac748446d8a3e060c481424786a6010c1238093055243f4232845b15e218342c944658b5a1952123c51b01260d4c021800d0552148414a82470b3a0b5418b8ce907e610bc1bb8b510d1644941788b9e848f024c1a98043001a148428d82950c8a0aa42ec846505ae0b640de91bf167e0d7c1bb8717048e0fcc217868b22660e845e642478a42008c019802f08da091c0d88b2a88cb14842678023005e00d42bf889f05ce2edc232457f8afe0b0a094c5d102510d4e04982a906a616740de91f516aa0b54396874d0a9e46fc2d083668e9b024c00682df055200a418b85210e991dee8fa8b548e9b1d3423247558316) (q (ReplayFast.packedGroup 6 0x136421982fb01410366007800d038e086426c827904ee181c3c98661099a10a406c839b0b2215640218f2724221cbc1ac81f70372001c303878d0eba0bb43c9871f0dea177426c80e901fe081c093810d02ba11641ff82f109b60cec2d785b1097600f48ed8663052619a441d89ff01be191a0aec291192a1e7a074c007020206dc074815d032903660e3842909b209e4007800d043213bc2a581a10c4a12bc21986d50632122c0a080d91be20bea06cc1c7091a03620d0c4ef034205ac00784d9001a10cc17d41a1838e10a426c8279091a003c006854b06ce1ca406c40ef801e0aa42c740d981de036408e81b3036a0b1c1a1869303da1ab43578cc11bee06840a783e68433136448040eb81d614f20e3c007038d080e1a68036838f080c00781c70bfe003410c828b0c2e10e46a98645167d071e4d98203117e071a101c20304760866150800f0bfe003411a823d0c8a086211ac5ff046908f630187d50d92165211dc2f3040508d62f188648407003c00686170bfe19141018091167e08340328221985e33145fb420d9882331460742039366071e00781050019003e003800e8383321c0e0410f8122190c3ff810e837f02442a587e305362b8a06dc55d108206fc06d87a2833f0a6c097929301c6373a0c1c35f15c902860cf8278801f003c0489293014234540f140a1801e02442ab829b0fc60aec1418ae2801f003c0c180a101f621dc40441138b7e145a050c51f0c82153c0c1800f05360acc2ff8b6f1a760bcc21c82bf0226162c0508095036a31ac63d8c0f19b61a2465a416b81d22a3a007d2ab030605ac2a5800f0226475c0e385cd0b721704266873f18a608cc2a041c78472044c4d980318a960d3c1c981170afa1c12007cdf3001e028c044884d0419003e6f992ab001e21340c189b30b9a0d3c6b48cbb023208340478686801f003c0c1829b109a26cc1a78393002607ec00480310282229a007c84d0306071c00789b3022f0d3c08b8452838f173469f89b2801f37cc10692ab030605ac14d81c7001e229c01881fb030608ca007c00f0442080c210400f821a152c303878d0dea08d41a48367199614f417481b90afa08ec698800f130508ee00789ec846b152c05d89eb04670d3c4d941c78a960d6466581fb0a7a071c1c6857d0b11083600c929301a21fd470491b082d7060c0b5417792fe116c4bd416b85360c442c682b30bfe13645b7851f05e610e46a98d37036a06cc66d8d01181e00f40bb81ed1882083404786d717d201a42a5843302d60bec0d3c1a71b15060e0c1821d8122155c14d8b7515c61f8a0c1c49904660a6c15982350306181c3c686e10dea079410e8984830708d426c82330bba065c0c18e8104f108d611a86070f1a1bd437086430a96468411d8239082508ee321854b22e60a6c69f81e501c108d62ee86010f26198411b82348473050c15881f90402484211ac6430a9645cc8d082330536382c1cb8d3f07360eac0bd85910ab2104c908853d080a367a119c533075e153c95580a10826322c04480168443371c47a41e5975617c4147416d82f205b20abc64105320882082d1d5020a2e12019c03307261bec2ac81e4805b178c301878b0dd21e3437a8e1122b600b444181570d9e1abc349411b823611643c591610cfe27ba08dc78b22c219fc4f8409ba54e0ebc31f854b069e08848cd836b009e022c0eb85a7083e026c08d8304845f08bc33f8962845f08cc20e822e846719fc4b3422f8cfe25a44b783c112cd03362ac80cc8443155c1a788bb0b7616e42278455072605042bd8305075a355a10fc2150e710876932878d0eba4a8425b876b130e253c4018e7b02e21a0210cc8bb0b7616e41c98d3f0ab2340a101d2650f1a1bd48b2915b0ab206e490841e58f561ad20e7c1b90d3d072625a87fa835f3c0c0d741c1a57e0d420d6c13306e1069e1938d78834b15648b2419183de2f1a0aac155082e33ea0c5cd1114d9060e0c18196831309ec01b85d1062e103a0c1c877146505ee5ce8a3282e7190c741416d838a0792094cbb7090503f62668c78805b178c10b929a800f00b439e8006805b00b413f829f000e08742fa8a9104d503be6dd81730601039e17d887a805b001c13380e7053e00b400381c104ce294c5288e6f01de05bc0bd8a5b0a9e03f48fa8b550f862edc1a58455089e32ec08f8dd306d503f62a7829f1cde087413383b30362497a073c0fd1d29015e17c84ec80a306940d481c8805b29fc016818b02d900b6094851f005a04a4003805100ae17ec2a7821d012618fc1d78cd90766169c378825c80af001c02885fb0252153c10e802d0bfe17641348a53053e039c8fa823d052e46fc2d292e10af1014609485ff00a2104496b83f280a304a42ff8c7f086a4b5c63f8057000e08740168a53053e336407791f502f6087466c816f0bba18043c591610f1a1dac0c4879507862edc028818283131774300878d0eba11220c1cbb124e62f0207ec1b1043a03f2094c007043a00b4094890080af00b402b416d800e08740168cd8825306ac3d8410b8afa4842075c3990e09036e1cd80cc80af0a7c8fa85548067482406d915a805b099c003c02d0a46001c04982a9005a153c0de83b2800f024c003827f0066003413e893b0126001c13f827d006600342b640338066060c04880568067001c13f827d0802) (ReplayFast.packedGroup 6 0x88e111823502ce06e40f189e4846b0ae44f2423399be0fdc08688d8845f148c22141278bae049a112c26d2501088e0038a6483ff175c276861d0ba5000e01481ff0e4a000a10bc007032d08361c58856841710ec24040fd8c762dfa019c03316ee001c105403396822d842928b6915a2083454485e9042e088c07e89171c0e2d0422f83bb08b2390c5ac84b3096e00cc5b942238baa18ec2138bcb0443186467184750fe63034254421d8bd2093406a91b8841b09d448b420b8bba180c3c68a23135a082c0b782c10e39082e2ff868303722e9a07ec0fd041505b62eb816c81fb08741068b470a4a2d345a780fd07b22d22106c0fd1692225c562820d018e08745a640c7842a12d427887570d461e8c24d875d0dc21bd43c184db17560a3c06383d50596110432d845c843b213c42980fd1692225c562820d0432149c5a7421993ee1a7c8b2879f0cbe04dc0f9855f0f210836562821501fa225c5a48b05041a2d3c3018c890f1a05bc4d086f507b22d341558684841b03f45a4863d0a4e2d342af828513423c4c96589a281fb148407e420b800e285a07ec0fd0ab245945a740fd9342082c2a6851b0a422d3c10582790bf206ac07e420b8a422d3c5a5851b168e26842ee92650f1a1e4c3eb876b0cc20ba42ab851f169a15742c88d4d10b62ed2103c5e915520932033c32100cd07de030807706f649220e3c1ed0bb5068e205840d0792121a087c10f043906862d882ab0b3103361d7863f0a9e03342d341958bc605bc773418b86e649fa00acc851b520fc41c080150ed106262fa86cc82ff0e141c1910e81931afc09c80c91ccd05b614d869082d712240c5416385422072073c299054a0aec90c82a301cd05768c68789063a0b7c22741558f521962097c7891cda2ef41b34129967218ca093c6170a9229ea08dc3ad06d503be1a580ee820f131c1c9410385ee0be405840ef879e36f46e9844e81d31ebc5cf40998cce0264297408b811602fa073c08b0175038e306893881af088c06b40e18aba22c4319401783561ec42de85cb1c2a17ec1128713011e0a1c00b83f681bf1ca4153836c81b318ac29f40d782f22922050c54b1a7e0d3c0754097876a153c0448b96811f088c26840658c3204a2021c1c5038100be30b8836804b06ac214825b22d2284c1568106802f14a40c2893303120c5c5ee8c8b0116005a00ec01d005e039a00dc0250542006c007800d0c2e0fdc154804318d606d46a04043804a006c007800d07ee05bc26c933f00160ba41a4834d05d606d413c85dd02fe0e3a012c00f001a006c01292650f1a1d74021834f0c2e167c1c985cd096616e422a8c6b024634a47044043803600941d789b2804b019463484d9001e003401285ff0036001c032828b0866010c2a582a90bba18fc2c6852b0c021e3408d86f501c2299c639817118124342032c01b0a3e009400d92d70822003c006863f0bba18043c5874122c213042a584d90866010c117403185f61314547402d8dc21bd40f24025801e00342a584d9086600b417d808f004900b6007800d233626ca012c23306d5006e00d81c7091a003c006852b09b2009413c82ef0846238401688ee804b071c007800d2562009404882a1000e006c20884d902d64c0409580dd01c609e4211841d0062360496d81411bd210341058ce9069a369c49980d7006d00c62388a8d14420552012c1c7003610440128625046e12b2012c1c7001e006c26c8025001a10442ff852902c6177463086031b0208dc3c680310dea3c9c9088359037204ac086829101c100c6283840c804b071c00d8411046e12aa00fc1a30255006e012801f000e071c246800f001a17fc958801b051602441508ae3208e41ec73f8d7b1fdd006e012801f01220a840e3848d001e00342a5861709b205ac980812b01a21a1c032839b07560ec413c820d22fa181c018879323621c7c098801b1e22411c6528cc5008a0cea032c2a10a964cfc0b68186804b007c04882a1000e071c007800d0a96185c2ff84d9260204ac068802505161fd499f8e091b9e3504189402581220a842a5861700ca025c1108312803f003c2ff8007004a0a2c00f8a8a812f152c1b5836f199e04ba00fc00f000e17fc00681c7004a10d46c08277003e003c2ff800d038e009426c827901b210d400385dd0c0a1e4c330871f1b0209dc2fb828b0a960e6c2c8855918360bf419b82f109be05bc3dc88cc803f003c0068433038e17fc21a8d810a96136404b836f014219dc17d8625024e007c0d184ae812f003c00684330bfe136413c828b011e0bec08e809701dd036626c8528814334841b74025838e003c00684d9004a0d3c958843300860eac1d88219099a3c9c01884790af9010e1a7854b10a1009626c8279001e00340e382190c0e1e4c330871f099a001c2a5861704ee0364050839b0b221564793921106b200942fb80430c4a18a42568c1b080638a4081878101c6089a021c54b025645ec60d82fd06720cdc01f80670f423c62012c0a1001e003426c8279043209dc30387930cc20e6c2c8855900863c9c1aa80d90e5e0aa401240a181b2136413c800f001a071c10c84cd0a9612c425586250daa05ac050847b01be010c90882fb239a335421840df8a9632bc2be8089017d02860e380d9096218940b58219001e00342a584ab0daa10cc18c800f001a))))) (q (q (q (ReplayFast.packedGroup 6 0x3bbc7e5412180723d547008ed70d2903e601c8f5506aa0d64090909d1dfa19e433d92310d5e049480f80f902c63cc2092c0391eaa03144488457035903e601c8f55024a050422580f902c70f940abce011f95049684f80391eaa429c050c137014237247e5412180723d541ac81198c1e3bf2074c08500fa322c85380391eaa0e348178405026e407c22381490d560732051c0a305aa2ef418c839501d2037c31184ae81d30b540278dd08147427401c8f5507c212340518fca815337f4669818a814740bc01c8f55213a012440b40459f96030c81781350a2100e6022909d0146428c01c8efd205e047c80f8133002612340a486ad17d237f472240a3808a427401c8efd205e047c80f8133024a004c2468ceb19da391401f81490d5a2fa40348333089a4292022c0391dfa0d8401c8efd205e047c80f8133002612340a486ad17d2011472284c319e901160228e4480f70d6c05483a2808b00e477e902f023e407c0998013091a0524357895d01d100e60098081008a42747228157203e01ec06880392146028c08c84c3066a188c16a90a5098a06043fa8429054d00e60ab901f024240bc7228045213a004c6758ced007242941af8312807300e46758ced06be228c8be867b214e1abc32e4157a05e391401c8013091a327c4484119896212bc12984c281f742a40f79094808b004c7e58045091a40bc64f869281df084c56791ae81d319bc8ed906a81cf0f941f48319072a429a058d3190cd5022616482f4810b02140448efc81530dcc85040859c8a0214051d1ff0aed02861f88fca813f0e8c851405d80ba3f2a042c0852146027c85283351c89027e05080852146029c6758ced01ce429c054909d090a0b5468783fb07ca3f2c09e902f092e028c7aa8053013e426a051c7191c01027e05180a5013e02c415840a9810a02a485140e7810a428c0508253213a02a61988e44814302142614099a3ba024e09a8fca810b02f477e80851c890236199832d213a053484f4085997e19ac8f18e45017a01960428efc80ab12dc0488da307360262021c34f0a960e4c05080eb0e0a16ec229838d0b2e194a015c5ed0abe204a00bc55d051a132437d85a90f562102009c0070086004c3e180ef01f62cf41e180910aae165463787b88027004c01580ef01f6005c310826d0122155c14d92190579005e07780fb0aae0a6c7418641002e029c1a3800b19d2460c0f3401781de03ec2ab809100560154009801680ab09bc1328162802f02a42ab80e6802700ac077861901f602442ab8b3d05360d3c0468e09001602a40ab8177071a024c0ee80130e0a0fdc0e2805500ca2edc0b5826d002e06fa049c621044900ae07d80ef023203a401585bb0c4216e469f82391e0900ae1a7800b053602a40bb838d02ae0244704808d0c32155c0ee80130e0a071401583f71a32024c11341dd8b9e170426a85391a321a0a0bbc0911c1202341a786190aae0e4c5ca85410b9a173c2dc85c1038634640ee411981de03ec59e80430f86003c1e140e9808603bc0bb800f01d21dd407d8243008603bc00781190b05090e25b86f70df21d643b2881a82ef03ec59e81771525046614d8119241105de02180fb167a2d44003930101ba1b743c740fb81f6001c1ed40fb81de010c07d92650f1a1bd437081770536079204ac5210a4e222c014809481df010c12d80ef000e090a12dc0ef04b6097407880070789097607781e3854249943c686f503c6337a12dcb3d04b62bbc11a8007149d078e0868dd503c5096e59e845b15b6001c11a8a2c848f001c51642438542295c1198774847f2eac36f8c25042a0a8434181b9052604660868cde81df010c07d8993023203bc4fb411980861e7c07dcdd7137d03be08c800707b603bc404823f01f605dc3178491136a2774291885d235904664d98177000e0f6c0778809047e03ec088811907c5044610a85e50ad212f492d87a30dea1e0c14783b9022108fe2a789b302ee148c1a791ad04be0f8c2f284b5047e15641c98bed0a82173422f81b91ad20434685423f8bca05dc10a925b0f461b843c1916517560f5c4df40ef936605dc00383db042a03bc1f1824301f60d3c2668f27002615640dc9165047e325a121c00707b603bc1f1855d023304645858637047f12444ee4119800e0f6c4d981770f461e9437a876b051e31cc08681b902320f2411f823d8bce17744e34119847a046211fc177000e0f6c10a83b90ece12dc08cc51b235903be4d98177042a179427887a30dea0a3c639810d0372107c07d84bd1802044206dc02d0f45010e021823f0a42149c1f18809000e0f6c0bb85e509e21e8c37a802d051e31cc315810d0372149420f91ad01b603ea046c11907a235a2021c23f0a4e02442ab80a905421754021808d14d2374c64381e7004603bc499821a83cf02442ab8b3d054218641aa844f0b86174492081e6811b2cf42034043967a010c30c85d5079211f42f981e307ee49d479f8185014a0edc99f8199030d010e29285210486010c0c281790381010e2a682a103ce07840468042848715341508091069e382407584d3006109062ae83f703c605bc0dc8513093e1f143b6423f9366090411a823e8483242c3ed423f800e165211ec9b3083e115477f80fa84771a648e842378d0e0282111c22315f508d698080dd17561b7c6128c9b18e5) (ReplayFast.packedGroup 6 0x3b62f18d6e807717ac01d40e98c3208ea04ac6170129039e09c8e64811f09c404740b380d229aa058c14f0add02a62f780f28147026429280a3167a146c291897922ca15640a981cf1c49028e59e89ae81430a6c27c40999596028404c80a316d6322434f816f037210dc4d340a38a4e02660098099159502860038a1c8133269c019809916d6001c8b28a1d0ace1574644869f03e21a7204cc82716ce001c2908a1d16ca08542f284f1097a1f743d28767022210fc5a94089896a157c3d187a50f4e1d743af866126520e74191859080cb001c021405d8abe072444a85908087017404488db0132233c465804311aa23341788bf500c9010e04c88cd0026232c5fc863b119e022446d851911ae157c18380a302ba0284309914f008600a2051c8cf0112236c4688cf902aa0f02050c8cb119e02240ae80a10087131c02140a191ae0c1c04488db0abe00a4888409f8c76004a04cc05d0baa23340098459084e18ec11088d080bb017446e408980ba149c46e405d80ba234c433808911a1024e0078a2f0025023643b8196811345943cf845f0ab22fb429981970aba01a2043c5d7050102161d7801280ab15742ab805480f717ac1858e1c80d301a459e895e80d328cc52e8069147e105c2f081d90f1a1d743b5807b032e13cc4af407b82f601a451f8a33082e0412034ca5d0fb229540198a330846181c3c6875d259e21640bd40658a42235a02ec48d002501262ef80ed09f900ee18484bf09f500e631c92848023004481740158732162a008c05d002a00ec8518497002242841be813700ee316c7e5909500723d540618049213a005401d90a3092e0044850837d026e01dc0c890a900ca0e9c39992311c021da41f287fd213d019601c8f550186012484e80150076428c24b8137040a052c0a686ad213e48c43b44049807600548518497002242840548e448077005409b80391eaa00ec0248efd0c1e021c33c84612462055a024c049002a04dc00890a100723d54032909f03ee48c4050406580d201940248011214200e47aa801506fa01dc0428ceb19da024c044403b80d2019400890a10076427416480391eaa00541be808d1dfa026484f8f1b00f5026600890a106fa02146758ced0112049478d8694811b0b243078675067d02261c4836302460c4c31683b70c7210ba03dc0490022428400a837d026e01dc03091dc80d30044850803b213a0b2400a80391eaa407c22381cd0d4e19b4287406580920044850803b213a00541be813700ee42940328e44809342540248011214202140f581ef2136424c85480e9071a12341db40498b3e03ea01dcfcb002a00ec090807a80770f941f880b3213d005600890a100723d5400a90a500920dec1bf909f21520234722803b00d219a46428089213a0b547e580e71c01022600a8011214201241bf90a9011a429401c8f551c8a00ec034866b0e1a0f7c044408da14a023472240498092426a032c05b066648946fc4049802a429400890a100723d54032909d00920f7c1648e45066602c46fc406580ca391203dc3611df901968538143010a01ec1c58cd5212600548528011214201dc01c8f5500ca0cb4046909f215202cc0f9809387ca36cc7e5406580723d5401d807b00d219ac8f1836100c901ee00a90a50022428401c8f55214605ac24e8efd1c8a00ec054833500d24274339873700f5005685380150132130c85380112142005484f82cd06f6018403b80391eaa02146758ced071612841db80930b3e425485481ef23ba2ecc8f183410c1e14ac9618efd18d6075c8f6909a8133429c01c8f550132391401d80690cd6478c04f83610231027e01c8f55214e391401d80690ce61cdc3348015213e428c0b58efd1f9604d40af8079002242841bd82cd1b520c3c0308077010a1c8c0f480bb073242a42b183a48133026400890a1002a427c1bd82cd014606040a0806100ee021404991dd03d2027c03c820d2135027e0428099071600440c092ba813300448508015213e0dec16680a303020504398809f061e018403b90a31ca202642c684ef03d2158c6d790a8830300448508015213e0dec24684a121460e8c39a86af0d263f2a04fc0a30022428400a909f059a0dec38892470e66050424684a1013d05065d980112142082c19f40a3802a427c00890a100723d541f28e2703163f2a00ac085002a0ff405191930a42011207cc90f090101161fe842e802b0e5425083b70a3e464a008c0111dfa40bc0b580f9008900468178011214e04dc1ac90a3002a0046008909f1d36011200ad02f214e00540d64011a05e004480f813300e607140ee8359214601fc042814103d202ec0afc143213505061ba80610936316a008c1c503ba0d648518181213a0c8c1ba902f06ba011403f808519d633b40a080bb03d2048c31684a302be0f947e58135002107161ac90a3038a40ba0eec359214640bc1c881c5a14e005409b81ad892e05220c5d1911c010056354818b035a1aa40c581c5214e00547e541c58302427419181ad8e52427a0c5c3e5030242740228da9190a218c84f83fd024a429a0c0c35b03023bf2022c1ad214642940c58efd06b6427401c80451ea906b60c583591df9062e85280391eaa05ac1aa909d07be13d47e5418186aa05ae85180391eaa40bc7e581350936021a0b1c51f1b4d049601c8f5507ca)) (q (ReplayFast.packedGroup 6 0x284394842f1a9612841bf8d55194e04dc0c840a197ee348c6ac83fd1aaa319c1c2813d032102762eb85b90b6e17545ee409980ea2fdc6a38327004501d62eb85d500e902266a28361185d01fe7538c4680df353c1958d4680cb070c5f140238232008c032801300fe01ba011c06f002618ec01181e702260a844d4407f851203f2025c6eb0f46465c05491b90d6a07d423781ac80670a246a140238096008c0f3806f000e254c29380d90066026404481c71411012e0258023000e27ea025c0d9013203c425a85e50066157c2788e2f004e01cc3d1805f0336193472083d50596033c02581c8804701bc293807f0046084c2f284ef0066157c27880730f461e9437086f50ed61bb41728bab18e60944126824f008e03140a8819d0272004c050843b01ce027435084bd258e04fc169864c814302848e9402392f201fc07880330abe13bc0f380a100462cf404c40238542084c3b18e4102de0ba410d802281430a840f3806f0baa18ec01782030d6d01fe03f81d312f2028c4c581e700de036c05040a3838e028a06dc61f01b5074e2af858d09de079c03785d503a60a84017862d040700a46b841d3813e01ba0e3c4b50abe496c3ab81d30d461e943d381c709361d7c363839d0e6e3b4a0f3c55703ce001c4a941e78c3a01bc31581e7197200ca0f3c55700de14844d485570c5625e406dc0db09e1035644c80d51b850466290806e81e3149c03740d98a4a01ba03fc11900df01fc037800703ce0264932878d0eba1dac06c81970bba13cc4a940d980fe01bc0f380990bba1ee4932878b057226ac4cf821f12f101be009807f03ce09e4517807f000e01bc4fd81e312a501be03f81e724ca1e3437a86e101e225e4037869f22ca079426681b90ab20362078c0f1013101be003807f0fde254c4d489791316177403741e789b2028c2918033000e01fc932878b22c213c428d8a1e831b13c40eb402d8bd200b4658407f935e2b4c00382351449015e0c6805680fb01f403f8cca83bb2e6c0ea41418d1a05020afc0c302bd02be3e880ae83b307645d78b3d138507660038a3b03b2088c3dc816f07ee270a0eccb7d1386116c5d4845917460a8430c85570d6d075e35a91b9070a084c38386e70cca0ad415b82e5232e04dc0b541d5800e282c0e78b1b24ca1e34370898d07ee05bc9388aba839f073c2908b14839f073c58c855f22ca2c6c0ea8525162507560ea8b02838f17942af84b50ea61d848b781c709f907560e781231631073e009822f131900961388024839b16e42eb8ef280df01bc10c41c980de1c2a0e2c06f150906b60378c5a832301bc27b418b80de4b9a0c0c06f253d05ee037873a82d701bc9a0415f80de15aa0aec06f0b55055e03792e282ab01bc979415380de47ba0a5c06f249105060378656827f01bc327412f80de3622092c06f0f0903a67518222812b148452340778c4218a415f8c1080eb141c29440738bd20fba038c0951192001c11a804280df01bc6a4807701d20fdc0a5816f00e2001c039407180e20d3c37a86e10eba08a4116812f0b62138467440738dea01cc03a8291102103a659e80778dea001c0a0407180e201bc074807700dd01c6037807100ef499409f878c80e301bc124812500de01dc932878d0dea01c203bc06f00ee16a42d886030f1a1bd42918075051a20fa03bc07700ea14d20a5c0070dea07540a982cf0295054e37a8839059e07520a5c459107504fe00386f5027d05063f282cf0fd904fe0cb82cf108504be1688820824b01bc03b807507f24992074c2491a5d01c603980750522211a037c0e9101e03a4150814100de01dc038884b024a1be43b2812f111a024459e88a11a5e22bc1a781771e2e04fc455412f825e03a600985d50c76052c4138b3f00ee01c403a861904c2024461480e91879052e3e482751c0e117c3e6807300ea1fdc3f687e90bde342a0a0c0f7028103a636080e88283004c32188070fc104be22c8872824b0b3c0038830815b153c93b40ab80fa01fc05580ad1e39008e0488023267d048603f820281ef0a1407b40af85f6013c057411189d64902065c31d063e00d406540fb85e22fd207bc7430025033600380b2818f4a840cb409b8026026c29280948137001c02188f7012a149c02e88fc805f0a840174095818e1e2c8b0809b11fa23fc2ee8095108223ea04ac06511fe0254478841d01ee0414479409b8a46004c47b809b11f6031c066878c8137151c063878b22c2025447888ff116a026c479880d0ab21ac2063d26511fd025604a88fb018e23dc47f852311fa23bc032842309c9025600988ef1b020252063c00711fe010c07888b4812b1164479405d81f6155c293812100ba022604a86ca80bb04442ab8521025e0194154827300ba08d447c405d8bca017447880c71209017604486590abe0c1c5fa805d08ce444417482f1073600a48cd891c82470224278412181f618ec2ea81bd167d044631d85570be6109c15086b7123e46ac47140fb80ca149c4638521118638e445c82f126521484461406580ca03ec48c92650f1a1bd445b88ed0d3a037412b828e81f722dc15080fb122a153430b86b7002503ee07d8525000e010c04c81110066090445b41198a4e00ca088c52701f703ec0198523123202649328793116e0a842a8851f09ba15a448940fb90ee2462079c75109f5) (ReplayFast.packedGroup 6 0x351a00fc02300ce00f400085d500d634ac6b984a10b3e10bc21c8d7f07ca07bc1c18c6d1bea32446368d2b0002167c6bf81ef003e33340928caa803f00f400f8c35023e20ba00fc627010201641b6401d803e362c00e8361198a30da00ecd2d0bae189c00e85d51b0e00d421783e518e2014c6c1837300b633dc0ae81351959016e0d98d4680a7000431086270b4e014c01e40358002188431385a70bae007401e80351b06014e1ad80bf1916358201ac03d091a361c00086210c4e169c2eb801d0b1a0cf41b991850f6e1cc41628bb3067e0d046b0843b0a56025c645401f8bae189c00e802300021884195801f075e02b402d87b71b2a00d4162837b00a601bc66b4053806a00f42eb85d91c9a022c029406f9a6600f4000858d23b619a43388d670e121b6c645820106820594045852b0396345a02dc03d06b602fc029cc8b1acd007e2eb8023065601bc2ea842f003e31dc0298d9505ae0d6c3e88c3f094a335a029c02306560dec69983e500a633f40ae81351965007e011832b00de0d8401e85d7033218a400f836106aa175401e842f0bae189c00e8001087611fc08d81e900b6331461d405b80b60dec44087270cda2fa40a98cbf183e04d4610406f807a00042db85bb1b4a0e2c1d78355081603e2033cea9034d00f60008085007a000431086270b4e008c033806d00ea3bac31085d500dd01d6033803d0c421754607806f895e10ba035cd731aea0cac5ff40678c4e000428f81591b4e18842d3814d06cd00fe0f6808917d500f6208803c80030004011403d97a6004a000c067007a00042eb85b70baa00fc6058beb03da01ac5ff806f17ce14a40a784ef1db604b435f86c719822f5c5d992911e4a0d6c60181cd180e0dd416681f711020d0418a84690a56304c2c38bfa80df00fc758406b807e3ac4000803f18160c8c60185d70baa14a42838c1706f213bc033803d17d62f9c035816a807f019c01e80010bae175401f8cfd0a5213bc6a781b50182335a01fc067007a0cc4195803f19e633dc792895d029a309c65e8d0903de488a01fc32b066200fc0da8d4512ba351a01fc06703da0cd419880010bae1754294806f007e333466d8f25029a094c6118ce119ba31641bc813d0ee101be27780c080cf00f400085d70baa34cc5f98ce700ce19a4910802306620cac6958d2d12ba05342948cc31dbe396a033ccf51bfa34ac2eb832b1a5a0b5479284c500cd01ae5ef813517c9014e0d98d4e807b026404480010a1a06cc01e403f9dee335a01ec06f0045001629d806a800301dc01f85d70c421754011803d0a5213bc0008bf3181e2f9c0298bff064a300c283850d182e2fac76e8013025a1afc5eb8bb300f202f41ac8c07000a2fbc0fc820d0959014e5f38bf30bae189c1b0801d17ae004c04183ab076219e47568cc101763b740fe8bea8003175c2ea803f007a14a4277802300ea000466d8333199a3a94029807e8003175c2ea803f007a14a427780750a1a141c03b809d01423a9479280531d4e000462540a1804601dc01e85d70baa00fc29484ef00ea141c286809d066602840608cf2813b0e2402d8d371b5634040f780b1025a1afc6608c41176602f41ac8f251b3235e4002837f1a36052c0988cd480eb008c05180a901b100f62eb85d50a5201d405c845f013a00fc27780cf198e329c69184df1ab200f409b81ef02fe0602067c1b3019e330c6518d3d19ce318c1c28edf0249033e02d80cf1932338465e8137070a062c5f88154819f033c1c2837d1a12368409683591889033e0678c9d18aa04f40b540cf826e05ac6848c5d03de049203ac0b900ee00fc1c68c530a12117c2db85d50b7601d42d180cf0c52036c1cf82a8819f09c406d40b980ee027401f80df019e01dc01f85d70baa029405c820103f207f41db84a10a52337469c8d051b5a3474277812d0ede310c29683591b39037e01f85d5048a3bd40db82710872128469c8cb71a0a1dcc63e40cf8bae175406780df19ba34e429481b309de3414060c0c11db9037e2ea814309420f4c15740cf97a235540a182ae813b00fc5f2809d0942304c04481370bae175429484ef007e2f9c5f98beb025a05ac5eb837d06b2301a04ecbe50bae175429484ef17ce2fcc21c842f07ca2f7c09a8089036e2fac07f8edd17b62724361407780ee2fea044c1b317ed01de067809d013213bc01f80770112040426f80da811306cc69391db0cd2488476e8cee80ef03742db85bd01be143426f8263011201da06fc02301b603fc06f83271a8d037e6ae836123b619ac8f180831861036e2ea8439086a12840ac40cf807e332204ec09d013213bc01f80230146033c60780d99a6e362c1938d7906c231046a9812d03663402067cbfb0153008c199832d1ae60d842528c3681472f9c668832d19b5027601f85d7004602745f38cdb0666333416a84c500fd027604c850d0a0e02746b540a197e60ccc695409d80460264277809d17e634f4673833325e234ac91083610cd232fc615409d8132008c27785d70c4e027406f83171d4e000426280a106662fac0968bd6800331240968000814333cc0968c34813b008c792809d19e60ccc5f5409d89de053c76d92210cd2476c5fd40998bae1754294408981fe313201fc1b5007e2fdc6628088807f2fdc01f80991ab2348c2ea81b10022027401183331aa6))) (q (q (ReplayFast.packedGroup 6 0xdb45c58185024204540954067800e006c932878d0eba024c04883f702de031c27182e91c12019a04bc44f005d024e0498096813f032438d409d834a28f204bc09d03ba0274003895112ee49943c686e117561e2c0ea809707ba041204ec007012a49943c6878b0dea458404e894f00d245948e485dd07b221042ac895b032e28f4266802f242210f46ea409d8bba197c932878b22c2472404a8013091a49943c686e10dea1e2c8b087970e0e1ee404c8987040a1fac8b282b70aca04dc0d640998d3a1a7c14781e523920ad406281db0c4a117c35284ad0da21b6c208919f09ca059204bc97712a226640ea85dd043d02562398012811f023c0314089882a008a042c00714be2bd411a89e281030a84571407591820174463400180022862037c001022101ae00084448083000402040638002064a02dc001167d014e00080d2809300048be403d897a091443f855b00c6054402481bb0d01006600c800f007a004c000800d0536154c53d81730b9216fc2e385cb005e07fc0c184591c1610640de815b04a60f1c2328ca10a290066029802f001e2cf422c8965001e014c017845924ca1e2c8b0878d0dea1b84003801302c21ad48dc855908be389418181b906aa0d6c257915b003203748d789fc80a7003c26381a5072500f6291800f8036003c0118007001a00f40ea8423170a475422f855908b22fb4017403d807a207c4fa8a2d08461eb491b8b8523aa1e343c5879708be04dc1c286f522c21c1c15a81ef035a49cc2318a39005e21a470d8a02807b00f40298423136d014e8dd878d0f161e5c37086e90e0e2d8c395822b12da0adc15a85e301da21d4128813503da123c8ea8b85070a06b201ec00d0c2e14ac2a682a1007a46ec3c6878b0f2e1b8437a91610dd22d8c0b781df037231cc538883d03ae063443a8b85033a071201ec0010846004c56d8041003a2e4a007c03d00b6003c460403d821e004a019c459005f014c2928075006601ac000802300ea00cc5908053039e0bc401e806f14f217a41d08b1f0c760384592802f132100f603a8033007a01ae0358b26807b01d40198b2100a600f42908b22807b014c03a8033007901fe08e802280df01bc03ac0f700a501be0298023006602045918527164e01bc58e81cf0a4a03ec590403d807a073a037c0230066014c1398527164e0bfc58f83a101022c8c0e7803d0a4a2c8201ec02305e2051a019c007006600f403a8a44807b001c0198053012a00cc0298527010a292a019c06b00de00cc029808900fe004c60e803d07361a8c13b406f813e014a019c053011201fc019809f002600f6109848d085a381c01e845f05ca1f9c9848e2b043a1a4c9078edc8067014c03780890bd2084c122807f056612d404f8033002610b460e8e07007a0e6c22f91af2332390c1eb8b868067160415480328113014c03f8089011709d4009408980fe004c0298c1d1c0e149c290839b08be2a9c8cc8aa480df004c037807f00a618ec216803d235e037444e406f80ea01bc55140858246008a040c52100a501fe45e82a10466026a03ac52500a501be00980530a4a014c13a893480d7149c029c05324ca01ac3c59161002611448e4406b80de014c4e8806b24ca1e2c8b085dd1082273a035c06b00ea274203bc38502f501d6003806b1496014c932878d15d61b8410a822d00db05bc01f406b80a601ac03a852b00da05c403787f912fa49943c591610f1a1bd4147869f2392459409d81f3070a13a2037c06f07ed01d603b800700ea014a03bc00712ad01ae0358007148a14ac0298ae7003b007434f406d80a601ac036406f82de014c035800700de255c3dc89ca80df001c035805300de01d60f189fe80df014c036cc890f722b9a035cb3d13a2014c59e851b24ca1e2c8b084f11399019e00381bf0122067c706405b877e004a029c05313a501668b08dda80a72bb411a8007149901162ac855f01d100fe160823e807b1b7c8b08879237100d61788022803f1bf43a4815302ae017c125401da2ca1a74644856703e1005609b812e80130cbc01140058652008a000c015002600140118009065a0cd400083af1b0d005600280230012004c00083af0c42189c2d3814d1dc100260008085000a008c00086210c4e169c6058329065e300c0a68bfe800b00745fb801d181e00f42ea80351806008c0028bff0646302c250842f17be00042cf8c1707062fcc0f7843907ca03fc5f2815f17b500162eb801d181e00d4601806117e600043108627003e00141b0804f06b6169c60582fb1d6200fc603837317e600f42dc862700120ddc2a1801517f5002601e80010b1a18a4313821b03be04bc0988008800b00745f980010b1a2f5c0028c1703de46747588be6800b2f5c2eb8bf30002163431486270b3e0dac16b87d1015e2f9c8ce81ed03d62fac0028bee803f147c000401d8bae007400f80351af23c9416a8c410fa2129466d4035807a0004310862707fa00d4250806d0b4d007e00e8023007a1754198801f008a34dc1fe84a1085d011600e800102c600f400e80230662007c00083af006a167c6d58d9906fe31ec0f78d53036a336c0928cb4806b1754022401f807a000431086270b4e1c546d2401d804600042c6801d003e0cc41938d871a5a167c6c881ef18e200d4668919d186e0d646c1837f024a32b201ac327036a) (ReplayFast.packedGroup 6 0x132015c0071aa201fc012c7f50cee002c30484e700a50076139800a803714940054019a1e6031c87c40178a42002a007c5270015003600c80128017004c00c800700160074005802d0a9600ac0208215001a028422c80b5010e320c1818033037215642f38128801b002c00680a1008200ac10a802d0036116400780b9002e390408683e10a09003e00580a108b2004c016802b004a08f4046400b805a01042a580ab0c2e001c015800f00162cf410a800d007e05bc93887630dbe02e461285f9099a1474980810d00a634c40dc8066805b001c0158085005a002c59e8215001a01b46cb402d810a001c015801b0142007410a802d017212f42f284f10f461b843c183d7175500b600d802b0142001c00e8215005a0094009402d8a3600cc00683bb0bce12dc05f4025801e009405d402b800e023c05482a1167a0244006802b01721d2c15c86ba80572cf400680570036003c1fb801300560154042402b82f206140d580910aae0a8430b807d0a3a4c0404080d10d7a09c40c38121161a012422c809680370104066804100d208d404e400f80b2010405e804b001e006c0ea80a30026123405082a100a200bc0dc802b005a0212017c28d02ce1bdc37a80470dda1c046e18817056d00ae2a681e1008a0512007c04100c6003c04e4017816a152c01780c10b9a03aa007c04100b2012c031803d017a026c2f48459005601c410282b7016201dc05c808d010a003c06a8017040e027c039407788b611642f484f10abe1e8c3d280730dc21bb43a28561235e370c0d683dd00f6313a031c04b046a0162028c5e905422eac36f91610dd2309401684f10f9d012e02c804100ae01a4056806300a202f422c845b011e00ac10283f702de08b43718a4317760c343708135009601da015ca9500561ed404280b90ab2033a02cc00700b102362a580b5099a3c9c2a18559037204a2038c5e90e021bfc37a9161241246e4420810d08be025202cc00b003901060098007014a001c02084590a66117c05980af0776179c04486350f4a1d141fa80c50125010602080590dbd010606d808d042a12342c68bab00e2037c22c806500821eac04c85a91bc214ca06fc2150e0e1bec15b82b5051e0a3409981eb04121b640a4409987ae130411e85b4811b026404740598a66016404640db83aa004c22c80650082026a052c057014a08d40504099808211640324095805e0212043c4c70c2e02d404c8c8303f603ac0b48095010d036610985e90d35034e069911281af025404b401981ee0062069d119088e4092067c0b51e4d00be05a802e80470cb401140c98666008a063c325004503161838022805f114c01740c188aa00ba05ac34f005d02ce23a802e812b0f2401740658c3200ba005c00b0166019430c80948017025406080a90a9a02d42ac8b3d001a02441a78e0900160ba41cd85910ef21ddc3ae86f522c2068426d40b5816a03060428b3d00aa003205ac2a1012a02d40bb4095812a00ba05fc7670f4a210205ec2150426018a04ac4590149024e28f80b8810b025410b8235012500360068084808b00340224071801a01c205dc00d119102e60068222816b003441940b1801a202a057c00d148102b60068ac08153003450340a5801a28d2051c00d1531028600689be813b00344f4409b801a267204ac00d13cd024e0068afe811f00344c44069801a2c02031c00d14e9015e0068ae080a30034424403d801a25d2019c00d138d00760068960803700345d04019801a190c4038070801f00344f4855d13cd0036932878d0dc201a4007823101ba4c04006400f8572003600980190066006c22f800d001e148c028401b801e00342638a310d2d003600c800f003a006c006401d8032003c00d92650f1645842ee800f0a4600744c388411309007600c92650f1a1e5c383878b22c21bd437085dd001e148c03492711756024c1eb851b1c2600744cc803d132d007659984bd1669006e3218459005e18640b64019801e148c00c800f0a3611948b24019801e148c034801b0a56185c2a484c71e06015c04791bb0f161d0400c8023012a05bc28d81610136040c03181fb069e00bc04e801d15ba0f044d8409d97320f045c0409580d209544bd401980d200640b7874f12c9023e04a8023001e152426380571e06185c20e8965011e05bc0b081030136018c4d8409b801e01a426581b90d3e25ea047d2650f1a1b840078549098e015c781861700d249c411682111362023c04d409580d209140ca8018811b18fc056400f801e004c517801b132a0234034801324ca1e3437087970e0e1e2c8b086f50125023600d898080d3001c0468b3d12aa00cc009808d000e0254034809d08be20540cb84c71462023400980951a060276003806900a2065c27284230045014664392bf167a1524263812700ae07040be88550a360064081823700a2041c08b85c3180a098a046c01b048e001c04a8069011a0f6452c8459013a00ba046c007011a01a203dc46f00f501f6266807d014a02d40e1810a81333ca40174093813249c200dc01b01ca0fdc049401b800e49943c6875d0036031c0b7876b032e024c25b842480cf1614499401b8126185c03385ff00360334032c0410025006e049801b01ae49943c6875d0b1a024c30b805b0aae17fc055864505720244150855709c60ba4032933f07ee)) (q (ReplayFast.packedGroup 5 0x1d6c00280f2803b006c001800b002a007447440098032003c00483f71379002600d800b1242390400486a2803f000401384f100be053c3d187a50dc21bb43af91af1b86011c061817502821acc01d8a28803b25040128927003a037498088c6803b46bc07786df0dc2458437487010d6a46e46e182b500020e140f7813d02d6007c37285748003000c000855f0016003c47440018002001c00ac00b008500062b8855f0ae617941098029096a0044000802d003a017c00a8dc30056008422f87010f060ee41f68409004500b62af800b001e0092010c2b700420ad2014c55f001e00a2015c7e700424c22014c01b00162502011c55f001e002c4984021826a04ba00ac6650dda1eac3818635056e005415a401d896a084c2f280d9049a087409b86ef0dda1d8438184ff056a018409740018056000200cc1b5000100460118000801700440004003803a000600780130006006c000802f000e010c000802f0015000e009802d041e016a000c039000600dc0008017001e0064019802922f20082014c0190062188c0078037000200cc00b803f0712369c40c40218052068c8c1840c8033011401090f9006e000400b8e6d21e6006400d804907d63f92024c1d9028e24ba010c013001e005c010803303b22e64044800321f1008601680210b7e00cc0078049018a016c4e24049806600dc00080171cda000c8794037873600dc00940398072004a022c011021101060168012807f0064878400b80ea002a01ec05d001500e60c4800a806f3954005403385fe002a018d285001500be216800a805b18ec005402b8c16002a014c5f3001500360068906804b003448440238c26002a010c61500150046144800a8007003415440018016000c04580008007002c00880030002008c2158d51000e18242908525063e01fc0378f0d0fa1004600680248007002c2938ef90022002c83c80231cfa1824290852523b619a4335870923c600ac885807f033200840418f0f00f2013c1ad8365006e444c16282db06f60d0401480030e4a063a014c52b03520744014818e8057002c000802308563544065806b04b243da011c00b0a42445c00080231b4e39f40649101090a2ef41ca80d701a6002c07a86231b8a0daa011c023222d00961a990f68003000488b80250047442c0118e7c804b39f400580171b4e000488b80c9220212145de82d5029a029c05b839505fe00e4942911b223218948228031092a06bc07140018016004c012848d208a0004003852500424c047f68e5f20f235ec73e40258016004c00b863b095e464c03f40018016001c6a880250c1200ac29285211b4e0da41b3854b0002) (q (ReplayFast.packedGroup 2 0x446140058082016a000c0010032003c00583f7118d000600d80030016005400088e5007a004a000c0050002006c00580150012007c0064009806a3902002c011000a1c3c020800b00b622e2002c00f002a0074004801b0006002c0008005001a239400fc757003e0c32002c0010bca00d425a9329028e) (ReplayFast.packedGroup 1 0x1c00d80170002000c00589228007000c0058001127a0004004845900ca00144b74009806a00540048e6305c900260b7800b07ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32020 : (runProg 6 (evenMask 217) (s32020,get4 s32020 0) p32020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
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
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h8 h12 h22 h28 h30 h31 h46 h63 h64 h68 h75 h78 h80 h84 h88 h93 h100 h102 h106 h116 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s32020 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4235 u22 22),(R Z7267 u75 75),(R u1 Z4 1)⟩,⟨(R u71 Z1175 71),(R Z5333 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2223,(R Z6000 u68 68),Z2223,Z2223⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z6758 u68 68) u75 75),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z247,Z4630,(R Z7535 u31 31),Z247⟩,⟨Z1436,(R Z5447 u100 100),Z1436,Z1436⟩,⟨(R Z2448 u127 127),(R Z6232 u75 75),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3382,(R (R Z6845 u28 28) u68 68),Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z593 u68 68) u75 75) u80 80),(R (R Z4826 u12 12) u100 100),(R Z7743 u28 28),(R (R (R Z593 u68 68) u75 75) u80 80)⟩,⟨Z1768,(R Z5584 u93 93),Z1768,Z1768⟩,⟨(R u116 Z2640 116),Z6434,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3615,Z6965,Z3615,Z3615⟩⟩,⟨⟨Z899,(R (R Z5229 u22 22) u93 93),Z899,Z899⟩,⟨(R u7 Z1995 7),(R Z5758 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2872 u127 127),Z6628,(R Z2872 u127 127),(R Z2872 u127 127)⟩,⟨Z3833,(R Z7140 u31 31),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4291,(R (R Z7353 u28 28) u31 31),(R u65 Z22 65)⟩,⟨(R u121 Z1271 121),(R Z5359 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2254,(R Z6042 u80 80),Z2254,Z2254⟩,⟨(R u126 Z3200 126),(R (R Z6786 u68 68) u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4687,(R Z7591 u28 28),(R u71 Z319 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5481,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2485,(R Z6304 u80 80),Z2485,Z2485⟩,⟨Z3445,(R Z6865 u68 68),Z3445,Z3445⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4862 u12 12) u106 106),(R Z7769 u31 31),(R u78 Z684 78)⟩,⟨Z1817,Z5626,Z1817,Z1817⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6492,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3658,Z7031,Z3658,Z3658⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z5249 u22 22) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2047,(R Z5786 u106 106),Z2047,Z2047⟩,⟨Z2912,Z6670,Z2912,Z2912⟩,⟨Z3881,Z7166,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4403 u93 93),(R (R Z7445 u28 28) u80 80),(R u1 Z40 1)⟩,⟨Z1339,Z5388,Z1339,Z1339⟩,⟨(R u46 Z2302 46),Z6086,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u126 Z3305 126),(R Z6806 u68 68),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z387,(R (R Z4778 u12 12) u22 22),Z7623,Z387⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5519 u93 93),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u57 Z2524 57),Z6356,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3501,(R Z6891 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z746 71),(R Z4891 u12 12),Z7804,(R u71 Z746 71)⟩,⟨(R Z1894 u38 38),(R (R Z5669 u100 100) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2769,(R (R Z6534 u28 28) u31 31),Z2769,Z2769⟩,⟨Z3716,(R Z7070 u80 80),Z3716,Z3716⟩⟩,⟨⟨Z1049,(R Z5279 u22 22),Z1049,Z1049⟩,⟨(R u57 Z2095 57),Z5839,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2955 121),(R Z6723 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3959,(R Z7207 u75 75),Z3959,Z3959⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4554 u106 106),(R Z7471 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1392 u75 75),Z5408,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2402,(R Z6188 u75 75),Z2402,Z2402⟩,⟨Z3335,(R Z6824 u68 68),Z3335,Z3335⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R (R Z4803 u12 12) u106 106),(R Z7712 u88 88),(R (R Z462 u12 12) u14 14)⟩,⟨(R u65 Z1701 65),(R (R Z5549 u93 93) u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6398,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3564,(R Z6913 u75 75),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z847 65),(R Z5206 u22 22),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1963 102),(R Z5690 u100 100),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2831,(R Z6574 u31 31),Z2831,Z2831⟩,⟨Z3780,Z7106,Z3780,Z3780⟩⟩,⟨⟨(R Z1125 u88 88),(R Z5300 u22 22),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u46 Z2154 46),(R (R Z5964 u68 68) u75 75),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z3021 57),(R Z6741 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4043 u12 12),(R (R Z7243 u75 75) u88 88),(R Z4043 u12 12),(R Z4043 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4242 u22 22),(R Z7272 u75 75),(R u1 Z10 1)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u22 22),(R Z5340 u100 100),(R (R (R Z1205 u8 8) u20 20) u22 22),(R (R (R Z1205 u8 8) u20 20) u22 22)⟩,⟨(R Z2238 u75 75),(R Z6008 u68 68),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R u116 Z3105 116),(R (R Z6763 u68 68) u75 75),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z4639,Z7548,(R u102 (R u78 Z288 78) 102)⟩,⟨(R u84 Z1440 84),(R Z5451 u100 100),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2452 u127 127),Z6248,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3388,(R (R Z6850 u31 31) u68 68),Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z597 u68 68) u75 75) u80 80),(R Z4835 u12 12),(R Z7748 u28 28),(R (R (R Z597 u68 68) u75 75) u80 80)⟩,⟨Z1779,(R Z5591 u100 100),Z1779,Z1779⟩,⟨(R u116 Z2646 116),Z6446,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3620,(R (R Z6992 u28 28) u31 31),Z3620,Z3620⟩⟩,⟨⟨(R u84 Z904 84),(R (R Z5233 u22 22) u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u71 Z2010 71),(R Z5766 u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2876 u127 127),Z6636,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨Z3854,Z7148,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4300,(R Z7403 u80 80),(R u65 Z27 65)⟩,⟨Z1288,(R Z5374 u106 106),Z1288,Z1288⟩,⟨Z2275,Z6056,Z2275,Z2275⟩,⟨(R u126 Z3206 126),(R (R Z6790 u68 68) u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4710,(R Z7596 u28 28),(R u71 Z324 71)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5488,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2501 u110 110),(R (R Z6316 u31 31) u80 80),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3469,(R Z6871 u68 68),Z3469,Z3469⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),(R (R Z4866 u12 12) u106 106),(R Z7777 u31 31),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨Z1823,Z5632,Z1823,Z1823⟩,⟨(R u116 (R Z2713 u100 100) 116),(R (R Z6500 u31 31) u88 88),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z3666,(R Z7041 u75 75),Z3666,Z3666⟩⟩,⟨⟨(R u84 Z948 84),(R (R Z5253 u22 22) u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2055 u8 8),Z5797,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u57 Z2939 57),Z6688,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3885,(R Z7183 u75 75),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4413 u93 93),(R (R Z7450 u28 28) u80 80),(R u1 Z44 1)⟩,⟨Z1361,Z5393,Z1361,Z1361⟩,⟨Z2334,Z6118,Z2334,Z2334⟩,⟨Z3318,(R Z6810 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4782 u12 12) u22 22),(R Z7645 u28 28),(R u1 Z398 1)⟩,⟨(R u1 Z1666 1),(R (R Z5525 u93 93) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),(R Z6366 u31 31),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3517,Z6895,Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u14 14),(R Z4898 u12 12),Z7814,(R (R (R Z780 u8 8) u12 12) u14 14)⟩,⟨(R u102 Z1900 102),(R Z5675 u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u126 Z2803 126),(R Z6544 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3742,(R Z7081 u80 80),Z3742,Z3742⟩⟩,⟨⟨(R Z1070 u93 93),(R Z5285 u22 22),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2121 121),Z5845,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2959 121),(R Z6727 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z3983 u12 12) u22 22),(R Z7212 u75 75),(R (R Z3983 u12 12) u22 22),(R (R Z3983 u12 12) u22 22)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4571 u106 106),(R Z7483 u80 80),(R (R Z163 u8 8) u12 12)⟩,⟨Z1423,Z5413,Z1423,Z1423⟩,⟨Z2414,(R (R Z6196 u28 28) u75 75),Z2414,Z2414⟩,⟨Z3351,(R (R Z6831 u68 68) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z477 78),(R Z4810 u12 12),(R Z7719 u88 88),(R u78 Z477 78)⟩,⟨Z1712,(R Z5562 u93 93),Z1712,Z1712⟩,⟨(R u116 Z2598 116),(R Z6408 u88 88),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3572,(R Z6933 u80 80),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z854 65),(R Z5214 u22 22),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z5695 u100 100),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u63 Z2836 63),(R Z6584 u31 31),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3789,(R (R Z7118 u28 28) u88 88),Z3789,Z3789⟩⟩,⟨⟨Z1129,(R Z5310 u22 22),Z1129,Z1129⟩,⟨Z2196,(R Z5976 u68 68),Z2196,Z2196⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6745 u68 68),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,⟨(R Z4195 u22 22),(R (R Z7250 u28 28) u75 75),(R Z4195 u22 22),(R Z4195 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4259 u93 93),(R Z7278 u75 75),(R u1 Z14 1)⟩,⟨Z1235,Z5347,Z1235,Z1235⟩,⟨Z2242,(R Z6016 u68 68),Z2242,Z2242⟩,⟨Z3116,(R Z6771 u68 68),Z3116,Z3116⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z4650,Z7561,(R u102 (R u78 Z293 78) 102)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5466 u106 106),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u46 Z2458 46),Z6262,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3417,(R (R Z6855 u31 31) u68 68),Z3417,Z3417⟩⟩,⟨⟨Z618,(R (R Z4843 u12 12) u100 100),(R Z7753 u28 28),Z618⟩,⟨Z1789,(R Z5610 u106 106),Z1789,Z1789⟩,⟨Z2657,(R Z6460 u31 31),Z2657,Z2657⟩,⟨Z3644,(R Z6997 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z909,(R Z5239 u22 22),Z909,Z909⟩,⟨(R u71 Z2018 71),(R Z5774 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6650,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨Z3861,Z7153,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4307,(R Z7415 u80 80),(R u65 Z31 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5378 u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2290 u100 100) u106 106),(R Z6066 u31 31),(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z6796 u28 28) u68 68),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4722,Z7608,(R u71 Z328 71)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5495,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z6328 u80 80),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3475,(R Z6880 u68 68),Z3475,Z3475⟩⟩,⟨⟨Z705,(R Z4873 u12 12),(R Z7783 u31 31),Z705⟩,⟨Z1831,Z5640,Z1831,Z1831⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6512 u88 88),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3690,(R Z7046 u75 75),Z3690,Z3690⟩⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5268 u22 22) u106 106),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u102 Z2071 102),Z5803,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u57 Z2946 57),(R Z6713 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3923,(R (R (R Z7192 u28 28) u75 75) u80 80),Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4478 u100 100),(R Z7462 u80 80),(R u65 Z69 65)⟩,⟨(R Z1365 u28 28),Z5398,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2344 u110 110),Z6138,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3322,(R Z6814 u68 68),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z418 65),(R Z4791 u12 12),(R (R (R Z7688 u28 28) u31 31) u88 88),(R u65 Z418 65)⟩,⟨(R u1 Z1675 1),(R (R Z5529 u93 93) u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2548 121),Z6374,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3524,Z6900,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z817 1),(R Z5195 u22 22),Z7834,(R u1 Z817 1)⟩,⟨Z1914,(R Z5680 u100 100),Z1914,Z1914⟩,⟨(R u126 Z2813 126),(R Z6552 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3756,Z7092,Z3756,Z3756⟩⟩,⟨⟨(R Z1075 u93 93),(R Z5289 u22 22),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u121 Z2128 121),Z5864,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2963 121),(R Z6732 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4010 u12 12) u106 106),(R Z7222 u75 75),(R (R Z4010 u12 12) u106 106),(R (R Z4010 u12 12) u106 106)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4582 u106 106),Z7505,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1428 84),(R Z5425 u93 93),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u63 Z2420 63),(R Z6206 u75 75),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3357,(R (R Z6835 u68 68) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4817 u12 12) u93 93),(R (R Z7733 u28 28) u31 31),(R Z490 u106 106)⟩,⟨Z1726,(R Z5570 u93 93),Z1726,Z1726⟩,⟨Z2625,(R Z6416 u31 31),Z2625,Z2625⟩,⟨Z3579,(R Z6941 u80 80),Z3579,Z3579⟩⟩,⟨⟨Z873,(R Z5218 u22 22),Z873,Z873⟩,⟨Z1977,(R Z5700 u100 100),Z1977,Z1977⟩,⟨(R u63 Z2842 63),(R Z6600 u31 31),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3823,(R Z7123 u88 88),Z3823,Z3823⟩⟩,⟨⟨(R u7 Z1141 7),Z5319,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2207,(R Z5984 u68 68),Z2207,Z2207⟩,⟨(R u121 Z3046 121),(R (R Z6750 u68 68) u75 75),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R Z4206 u22 22) u100 100),(R (R Z7254 u28 28) u75 75),(R (R Z4206 u22 22) u100 100),(R (R Z4206 u22 22) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4278,(R Z7287 u75 75),(R u1 Z18 1)⟩,⟨(R u57 Z1250 57),(R Z5355 u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2247,(R Z6028 u68 68),Z2247,Z2247⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R (R Z6782 u68 68) u80 80) u88 88),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4662,(R Z7584 u88 88),(R u7 Z315 7)⟩,⟨(R u126 Z1541 126),(R Z5471 u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u46 Z2467 46),(R Z6294 u80 80),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3427,(R Z6859 u68 68),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4847 u12 12) u100 100),(R Z7760 u28 28),(R u78 Z632 78)⟩,⟨(R Z1813 u100 100),(R Z5614 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2694 116),Z6476,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3651,(R Z7005 u31 31),Z3651,Z3651⟩⟩,⟨⟨Z928,(R Z5243 u22 22),Z928,Z928⟩,⟨(R u71 Z2023 71),(R Z5780 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u116 Z2905 116),Z6658,(R u116 Z2905 116),(R u116 Z2905 116)⟩,⟨Z3866,Z7158,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4383 u93 93) u106 106),(R (R Z7436 u80 80) u88 88),(R u1 Z36 1)⟩,⟨Z1326,Z5384,Z1326,Z1326⟩,⟨(R (R Z2294 u100 100) u106 106),Z6076,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨(R u126 Z3301 126),(R Z6800 u68 68),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4774 u12 12) u22 22) u106 106),Z7614,(R u71 Z332 71)⟩,⟨Z1633,Z5503,Z1633,Z1633⟩,⟨(R u57 Z2515 57),(R Z6340 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3493,Z6887,Z3493,Z3493⟩⟩,⟨⟨(R u7 Z716 7),(R Z4885 u12 12),(R Z7791 u31 31),(R u7 Z716 7)⟩,⟨(R Z1843 u52 52),(R (R Z5664 u100 100) u106 106),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2758,(R Z6522 u88 88),Z2758,Z2758⟩,⟨Z3697,(R Z7050 u75 75),Z3697,Z3697⟩⟩,⟨⟨Z1023,(R (R Z5272 u22 22) u106 106),Z1023,Z1023⟩,⟨Z2083,Z5828,Z2083,Z2083⟩,⟨(R u121 Z2951 121),(R Z6719 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3943,(R (R Z7197 u75 75) u80 80),Z3943,Z3943⟩⟩⟩,⟨⟨⟨Z88,(R Z4494 u100 100),(R Z7467 u80 80),Z88⟩,⟨Z1378,Z5403,Z1378,Z1378⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6178 u75 75),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3326,(R (R Z6820 u31 31) u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z431 65),(R Z4795 u12 12),(R Z7705 u88 88),(R u65 Z431 65)⟩,⟨(R u65 Z1694 65),(R (R Z5544 u93 93) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,Z6384,Z2560,Z2560⟩,⟨Z3548,(R (R Z6908 u31 31) u75 75),Z3548,Z3548⟩⟩,⟨⟨(R u1 Z825 1),(R Z5201 u22 22),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1954 102),(R Z5684 u100 100),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2825,(R Z6566 u28 28),Z2825,Z2825⟩,⟨Z3763,Z7100,Z3763,Z3763⟩⟩,⟨⟨Z1112,(R Z5294 u22 22),Z1112,Z1112⟩,⟨Z2145,(R Z5956 u68 68),Z2145,Z2145⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6737 u68 68) u88 88),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨(R Z4026 u12 12),(R Z7230 u75 75),(R Z4026 u12 12),(R Z4026 u12 12)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4595,(R Z7526 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1432,Z5435,Z1432,Z1432⟩,⟨Z2431,(R Z6216 u75 75),Z2431,Z2431⟩,⟨Z3375,(R (R Z6841 u28 28) u68 68),Z3375,Z3375⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4821 u12 12) u93 93),(R (R Z7737 u28 28) u31 31),(R Z517 u12 12)⟩,⟨(R u102 Z1757 102),(R Z5578 u93 93),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2633,Z6424,Z2633,Z2633⟩,⟨Z3594,Z6955,Z3594,Z3594⟩⟩,⟨⟨(R u84 Z891 84),(R (R (R Z5223 u22 22) u93 93) u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u7 Z1987 7),(R Z5754 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2854,Z6614,Z2854,Z2854⟩,⟨Z3827,(R Z7130 u28 28),Z3827,Z3827⟩⟩,⟨⟨(R u71 Z1169 71),(R Z5327 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2216,(R (R Z5992 u28 28) u68 68),Z2216,Z2216⟩,⟨(R u121 Z3059 121),(R (R (R Z6754 u28 28) u68 68) u75 75),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4221 u22 22),(R (R Z7261 u31 31) u75 75),(R Z4221 u22 22),(R Z4221 u22 22)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4238 u22 22),(R Z7268 u75 75),(R u1 Z5 1)⟩,⟨(R Z1177 u88 88),(R Z5334 u93 93),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2226,(R Z6002 u68 68),Z2226,Z2226⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z6759 u68 68) u75 75),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z4631,Z7539,(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨(R u84 Z1437 84),(R Z5448 u100 100),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2449,(R Z6236 u80 80),Z2449,Z2449⟩,⟨Z3384,(R (R Z6847 u28 28) u68 68),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z594 u68 68) u75 75) u80 80),(R (R Z4828 u12 12) u106 106),(R Z7744 u28 28),(R (R (R Z594 u68 68) u75 75) u80 80)⟩,⟨Z1770,(R (R Z5588 u100 100) u106 106),Z1770,Z1770⟩,⟨(R u116 Z2642 116),Z6436,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3616,Z6968,Z3616,Z3616⟩⟩,⟨⟨(R u84 Z901 84),(R (R Z5230 u22 22) u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u7 Z1996 7),(R Z5759 u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2873 u127 127),Z6630,(R Z2873 u127 127),(R Z2873 u127 127)⟩,⟨Z3835,Z7145,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4297,(R Z7355 u28 28),(R u65 Z23 65)⟩,⟨(R u121 Z1276 121),(R Z5360 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2256,Z6046,Z2256,Z2256⟩,⟨(R u126 Z3201 126),(R (R Z6787 u68 68) u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4695,(R Z7592 u28 28),(R u71 Z320 71)⟩,⟨Z1584,Z5482,Z1584,Z1584⟩,⟨Z2486,(R (R Z6306 u80 80) u88 88),Z2486,Z2486⟩,⟨Z3446,(R Z6866 u68 68),Z3446,Z3446⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4863 u12 12) u106 106),(R Z7771 u31 31),(R u78 Z686 78)⟩,⟨Z1819,Z5627,Z1819,Z1819⟩,⟨(R u116 (R u84 Z2705 84) 116),(R (R Z6494 u28 28) u88 88),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3661,(R (R Z7038 u75 75) u80 80),Z3661,Z3661⟩⟩,⟨⟨(R Z942 u20 20),(R (R Z5250 u22 22) u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z2052 u8 8) u38 38),Z5791,(R (R Z2052 u8 8) u38 38),(R (R Z2052 u8 8) u38 38)⟩,⟨(R u116 Z2916 116),Z6672,(R u116 Z2916 116),(R u116 Z2916 116)⟩,⟨Z3882,Z7167,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4407 u93 93),(R (R Z7446 u28 28) u80 80),(R u1 Z41 1)⟩,⟨Z1340,Z5390,Z1340,Z1340⟩,⟨(R u46 Z2304 46),Z6090,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u126 Z3306 126),(R (R Z6807 u68 68) u88 88),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4779 u12 12) u22 22),Z7627,(R u1 Z389 1)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R Z5522 u93 93) u100 100) u106 106),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u57 Z2525 57),(R Z6358 u88 88),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3503,(R Z6892 u31 31),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z751 71),(R Z4892 u12 12),Z7808,(R u71 Z751 71)⟩,⟨(R Z1895 u38 38),(R (R Z5670 u100 100) u106 106),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2770,(R (R Z6536 u28 28) u31 31),Z2770,Z2770⟩,⟨Z3718,(R Z7075 u80 80),Z3718,Z3718⟩⟩,⟨⟨Z1053,(R Z5280 u22 22),Z1053,Z1053⟩,⟨(R u57 Z2097 57),Z5841,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2956 121),(R Z6724 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3963,(R Z7208 u75 75),Z3963,Z3963⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4558 u106 106),(R Z7474 u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1393 u75 75),Z5409,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u63 Z2404 63),(R (R Z6190 u75 75) u88 88),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3337,(R Z6826 u68 68),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z467 78),(R Z4806 u12 12),(R Z7713 u88 88),(R u78 Z467 78)⟩,⟨(R u65 Z1703 65),(R Z5551 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6400,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3566,(R Z6916 u75 75),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5210 u22 22) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1966 102),(R Z5691 u100 100),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2832,(R Z6576 u31 31),Z2832,Z2832⟩,⟨Z3783,(R Z7107 u88 88),Z3783,Z3783⟩⟩,⟨⟨(R Z1126 u88 88),(R Z5301 u22 22),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R Z2160 u58 58),(R Z5968 u68 68),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3022 57),(R Z6742 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4190 u22 22),(R (R Z7244 u75 75) u88 88),(R Z4190 u22 22),(R Z4190 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4245 u22 22),(R Z7273 u75 75),(R u1 Z11 1)⟩,⟨(R (R Z1206 u8 8) u22 22),(R Z5342 u106 106),(R (R Z1206 u8 8) u22 22),(R (R Z1206 u8 8) u22 22)⟩,⟨(R Z2239 u75 75),(R Z6010 u68 68),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R u116 Z3106 116),(R (R Z6764 u68 68) u80 80),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u102 Z289 102),Z4642,Z7549,(R u102 Z289 102)⟩,⟨Z1443,(R Z5452 u100 100),Z1443,Z1443⟩,⟨(R Z2453 u127 127),(R Z6252 u88 88),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3390,(R (R Z6851 u31 31) u68 68),Z3390,Z3390⟩⟩,⟨⟨(R (R Z598 u68 68) u80 80),(R (R (R Z4839 u12 12) u100 100) u106 106),(R Z7749 u28 28),(R (R Z598 u68 68) u80 80)⟩,⟨Z1782,(R Z5595 u100 100),Z1782,Z1782⟩,⟨(R u116 Z2647 116),Z6448,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3632,(R Z6993 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u84 Z905 84),(R (R Z5235 u22 22) u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u71 Z2012 71),(R Z5768 u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2877 u127 127),Z6638,(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨Z3858,Z7149,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4301,(R Z7404 u80 80),(R u65 Z28 65)⟩,⟨Z1296,(R Z5375 u106 106),Z1296,Z1296⟩,⟨Z2278,(R Z6058 u88 88),Z2278,Z2278⟩,⟨(R u126 Z3208 126),(R (R Z6792 u68 68) u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4711,(R Z7601 u31 31),(R u71 Z325 71)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5489,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z6318 u80 80),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3470,(R Z6874 u68 68),Z3470,Z3470⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),(R Z4868 u12 12),(R Z7778 u31 31),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨Z1825,Z5636,Z1825,Z1825⟩,⟨Z2719,(R Z6502 u88 88),Z2719,Z2719⟩,⟨Z3668,(R (R Z7042 u75 75) u88 88),Z3668,Z3668⟩⟩,⟨⟨(R u84 Z952 84),(R (R Z5254 u22 22) u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z2058 102),Z5798,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u57 Z2940 57),Z6698,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3886,(R (R Z7188 u75 75) u80 80),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4415 u93 93),(R (R Z7454 u31 31) u80 80),(R u1 Z45 1)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5394,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2336,(R Z6126 u88 88),Z2336,Z2336⟩,⟨Z3319,(R Z6811 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4787 u12 12) u100 100),(R Z7647 u28 28),(R u1 Z401 1)⟩,⟨(R u1 Z1668 1),(R (R Z5526 u93 93) u100 100),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2542 121),(R Z6368 u31 31),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3519,Z6896,Z3519,Z3519⟩⟩,⟨⟨(R (R Z783 u8 8) u12 12),(R Z4899 u12 12),Z7823,(R (R Z783 u8 8) u12 12)⟩,⟨(R u102 Z1902 102),(R Z5676 u100 100),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z6546 u28 28),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,⟨Z3750,(R Z7085 u28 28),Z3750,Z3750⟩⟩,⟨⟨Z1072,(R Z5286 u22 22),Z1072,Z1072⟩,⟨(R u121 Z2123 121),Z5847,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2960 121),(R Z6728 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z3986 u12 12),(R (R Z7217 u28 28) u75 75),(R Z3986 u12 12),(R Z3986 u12 12)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4574 u106 106),(R Z7491 u28 28),(R (R Z164 u8 8) u20 20)⟩,⟨Z1424,Z5415,Z1424,Z1424⟩,⟨(R u63 Z2415 63),(R (R Z6200 u31 31) u75 75),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3352,(R (R Z6832 u68 68) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z478 78),(R Z4811 u12 12),(R Z7723 u88 88),(R u78 Z478 78)⟩,⟨Z1714,(R Z5563 u93 93),Z1714,Z1714⟩,⟨(R u116 Z2602 116),(R Z6410 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3574,(R Z6938 u80 80),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z856 65),(R Z5215 u22 22),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5696 u100 100),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2837,(R Z6586 u31 31),Z2837,Z2837⟩,⟨Z3803,(R Z7120 u88 88),Z3803,Z3803⟩⟩,⟨⟨(R u7 Z1132 7),Z5314,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2198,(R Z5978 u68 68),Z2198,Z2198⟩,⟨(R u57 Z3032 57),(R Z6747 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4197 u22 22) u93 93),(R (R Z7251 u28 28) u75 75),(R (R Z4197 u22 22) u93 93),(R (R Z4197 u22 22) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4266 u100 100),(R Z7279 u75 75),(R u1 Z15 1)⟩,⟨(R u57 Z1239 57),Z5348,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2243,(R Z6018 u68 68),Z2243,Z2243⟩,⟨(R u116 Z3117 116),(R Z6773 u68 68),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z308 7),Z4651,(R Z7568 u28 28),(R u7 Z308 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5467 u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2459,Z6268,Z2459,Z2459⟩,⟨Z3422,(R Z6856 u68 68),Z3422,Z3422⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4844 u12 12) u100 100),(R Z7754 u28 28),(R Z621 u14 14)⟩,⟨Z1790,(R Z5611 u106 106),Z1790,Z1790⟩,⟨Z2658,Z6468,Z2658,Z2658⟩,⟨Z3645,(R Z6998 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z910,(R Z5240 u22 22),Z910,Z910⟩,⟨(R u71 Z2019 71),(R Z5776 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6652,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨Z3862,Z7154,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4308,(R Z7416 u80 80),(R u65 Z32 65)⟩,⟨Z1317,(R Z5379 u106 106),Z1317,Z1317⟩,⟨(R Z2291 u106 106),(R Z6068 u31 31),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z6797 u31 31) u68 68),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4769 u12 12) u22 22),Z7609,(R u71 Z329 71)⟩,⟨Z1606,Z5496,Z1606,Z1606⟩,⟨Z2507,(R Z6330 u80 80),Z2507,Z2507⟩,⟨Z3488,(R Z6884 u75 75),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z707 7),(R Z4874 u12 12),(R Z7787 u31 31),(R u7 Z707 7)⟩,⟨Z1833,Z5644,Z1833,Z1833⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6514 u88 88),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3691,(R Z7047 u75 75),Z3691,Z3691⟩⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5269 u22 22) u106 106),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u102 Z2072 102),Z5807,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u57 Z2947 57),(R (R Z6714 u68 68) u75 75),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z3927 u100 100),(R (R (R Z7193 u31 31) u75 75) u80 80),(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4479 u100 100),(R Z7463 u80 80),(R u65 Z70 65)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5399,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R Z2345 u110 110),(R Z6172 u75 75),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3323,(R Z6815 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z421 65),(R Z4792 u12 12),(R (R Z7689 u28 28) u88 88),(R u65 Z421 65)⟩,⟨(R u1 Z1677 1),(R (R Z5530 u93 93) u100 100),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2550 121),Z6376,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3545,(R (R Z6902 u75 75) u80 80),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z5196 u22 22) u100 100),Z7837,(R u1 Z819 1)⟩,⟨Z1923,(R Z5681 u100 100),Z1923,Z1923⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z6554 u28 28),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,⟨Z3757,Z7095,Z3757,Z3757⟩⟩,⟨⟨Z1107,(R Z5290 u22 22),Z1107,Z1107⟩,⟨(R u46 Z2137 46),Z5866,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u121 Z2964 121),(R (R Z6733 u68 68) u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4014 u12 12),(R Z7223 u75 75),(R Z4014 u12 12),(R Z4014 u12 12)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4583 u106 106),(R Z7515 u88 88),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1429 84),(R Z5427 u93 93),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2423,(R Z6208 u75 75),Z2423,Z2423⟩,⟨Z3359,(R (R Z6836 u68 68) u88 88),Z3359,Z3359⟩⟩,⟨⟨Z512,(R (R Z4818 u12 12) u93 93),(R (R Z7734 u28 28) u31 31),Z512⟩,⟨Z1732,(R Z5573 u93 93),Z1732,Z1732⟩,⟨Z2629,Z6418,Z2629,Z2629⟩,⟨Z3589,(R Z6942 u80 80),Z3589,Z3589⟩⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R Z5219 u22 22),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u7 Z1981 7),(R Z5702 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z2843 63),Z6602,(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3824,(R Z7127 u88 88),Z3824,Z3824⟩⟩,⟨⟨(R u7 Z1145 7),Z5320,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2209,(R (R Z5986 u68 68) u88 88),Z2209,Z2209⟩,⟨(R u121 Z3047 121),(R (R Z6751 u68 68) u75 75),(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨(R (R Z4214 u22 22) u106 106),(R (R Z7258 u31 31) u75 75),(R (R Z4214 u22 22) u106 106),(R (R Z4214 u22 22) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4283,(R Z7289 u75 75),(R u65 Z19 65)⟩,⟨(R u57 Z1251 57),(R Z5356 u100 100),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2248,Z6030,Z2248,Z2248⟩,⟨(R u126 Z3195 126),(R (R (R Z6783 u28 28) u68 68) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4666,(R (R Z7588 u28 28) u31 31),(R u7 Z316 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5475,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u46 Z2469 46),(R Z6296 u80 80),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3428,(R Z6860 u68 68),Z3428,Z3428⟩⟩,⟨⟨Z638,(R (R Z4859 u12 12) u106 106),(R Z7762 u28 28),Z638⟩,⟨(R Z1814 u100 100),(R Z5615 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6478,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3653,Z7009,Z3653,Z3653⟩⟩,⟨⟨Z932,(R Z5244 u22 22),Z932,Z932⟩,⟨Z2030,(R Z5781 u106 106),Z2030,Z2030⟩,⟨Z2907,Z6660,Z2907,Z2907⟩,⟨Z3868,Z7160,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4391 u93 93),(R (R Z7439 u80 80) u88 88),(R u1 Z37 1)⟩,⟨Z1328,Z5385,Z1328,Z1328⟩,⟨Z2295,Z6078,Z2295,Z2295⟩,⟨(R u126 Z3302 126),(R Z6801 u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4775 u12 12) u22 22),Z7615,(R u71 Z333 71)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5511 u93 93) u106 106),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u57 Z2516 57),(R Z6348 u80 80),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3495,Z6888,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z720 7),(R Z4887 u12 12),(R Z7793 u31 31),(R u7 Z720 7)⟩,⟨(R Z1844 u52 52),(R (R Z5665 u100 100) u106 106),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2761,(R Z6524 u88 88),Z2761,Z2761⟩,⟨Z3703,(R Z7052 u75 75),Z3703,Z3703⟩⟩,⟨⟨Z1038,(R (R Z5273 u22 22) u106 106),Z1038,Z1038⟩,⟨(R u57 Z2086 57),Z5829,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2952 121),(R (R Z6720 u68 68) u88 88),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3947,(R (R Z7198 u75 75) u80 80),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4498 u100 100),(R Z7468 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1388 u75 75),Z5404,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6180 u75 75),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3327,(R Z6821 u68 68),Z3327,Z3327⟩⟩,⟨⟨(R Z436 u75 75),(R Z4796 u12 12),(R Z7707 u88 88),(R Z436 u75 75)⟩,⟨(R u65 Z1695 65),(R (R Z5545 u93 93) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6386,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3550,(R Z6909 u75 75),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z827 1),(R Z5203 u22 22),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1957 102),(R Z5685 u100 100),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2826,(R Z6568 u28 28),Z2826,Z2826⟩,⟨Z3775,Z7101,Z3775,Z3775⟩⟩,⟨⟨Z1119,(R Z5295 u22 22),Z1119,Z1119⟩,⟨(R u46 Z2147 46),(R Z5958 u68 68),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3018,(R (R Z6738 u28 28) u68 68),Z3018,Z3018⟩,⟨(R Z4030 u12 12),(R Z7234 u75 75),(R Z4030 u12 12),(R Z4030 u12 12)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4602,(R Z7527 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1433,(R (R Z5444 u100 100) u106 106),Z1433,Z1433⟩,⟨Z2434,(R Z6218 u75 75),Z2434,Z2434⟩,⟨Z3376,(R (R Z6842 u28 28) u68 68),Z3376,Z3376⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4822 u12 12) u93 93),(R (R Z7738 u28 28) u31 31),(R Z518 u12 12)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5579 u93 93),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2634 u52 52),Z6428,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3596,Z6959,Z3596,Z3596⟩⟩,⟨⟨(R u84 Z892 84),(R (R (R Z5225 u22 22) u93 93) u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u7 Z1990 7),(R Z5755 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2855,Z6618,Z2855,Z2855⟩,⟨Z3828,(R Z7131 u28 28),Z3828,Z3828⟩⟩,⟨⟨(R u71 Z1171 71),(R (R Z5328 u93 93) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2217,(R (R Z5994 u31 31) u68 68),Z2217,Z2217⟩,⟨(R u121 Z3060 121),(R (R (R Z6755 u31 31) u68 68) u75 75),(R u121 Z3060 121),(R u121 Z3060 121)⟩,⟨(R Z4226 u22 22),(R (R Z7262 u31 31) u75 75),(R Z4226 u22 22),(R Z4226 u22 22)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4239 u22 22),(R Z7269 u75 75),(R u1 Z6 1)⟩,⟨Z1191,(R Z5337 u93 93),Z1191,Z1191⟩,⟨Z2232,(R Z6004 u68 68),Z2232,Z2232⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6760 u68 68) u75 75),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z4637,Z7541,(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨(R u84 Z1438 84),(R Z5449 u100 100),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2450 u127 127),Z6240,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3385,(R (R Z6848 u31 31) u68 68),Z3385,Z3385⟩⟩,⟨⟨(R (R Z595 u75 75) u80 80),(R Z4829 u12 12),(R Z7745 u28 28),(R (R Z595 u75 75) u80 80)⟩,⟨Z1771,(R Z5589 u100 100),Z1771,Z1771⟩,⟨(R u116 Z2644 116),Z6438,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3617,(R Z6985 u88 88),Z3617,Z3617⟩⟩,⟨⟨(R u84 Z902 84),(R (R Z5231 u22 22) u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u7 Z1997 7),(R Z5762 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2874,Z6632,Z2874,Z2874⟩,⟨Z3837,Z7146,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4298,(R Z7357 u28 28),(R u65 Z25 65)⟩,⟨(R u121 Z1277 121),(R Z5361 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2259,Z6048,Z2259,Z2259⟩,⟨(R u126 Z3203 126),(R (R Z6788 u68 68) u80 80),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4702,(R Z7593 u28 28),(R u71 Z321 71)⟩,⟨Z1585,Z5483,Z1585,Z1585⟩,⟨Z2488,(R (R Z6308 u80 80) u88 88),Z2488,Z2488⟩,⟨Z3447,(R Z6869 u68 68),Z3447,Z3447⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4864 u12 12) u106 106),(R Z7772 u31 31),(R u78 Z695 78)⟩,⟨Z1820,Z5628,Z1820,Z1820⟩,⟨(R u116 (R u84 Z2707 84) 116),(R (R Z6496 u28 28) u88 88),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3663,(R Z7039 u75 75),Z3663,Z3663⟩⟩,⟨⟨(R u84 Z945 84),(R (R Z5251 u22 22) u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z2053 u8 8) u38 38),Z5792,(R (R Z2053 u8 8) u38 38),(R (R Z2053 u8 8) u38 38)⟩,⟨(R u116 Z2921 116),Z6674,(R u116 Z2921 116),(R u116 Z2921 116)⟩,⟨Z3883,(R (R Z7178 u28 28) u75 75),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4409 u93 93),(R (R Z7448 u28 28) u80 80),(R u1 Z42 1)⟩,⟨Z1341,Z5391,Z1341,Z1341⟩,⟨Z2306,Z6098,Z2306,Z2306⟩,⟨(R Z3315 u127 127),(R (R Z6808 u28 28) u68 68),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4780 u12 12) u22 22),Z7629,(R u1 Z392 1)⟩,⟨Z1659,(R (R Z5523 u93 93) u100 100),Z1659,Z1659⟩,⟨(R u121 Z2535 121),(R Z6360 u88 88),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3505,Z6893,Z3505,Z3505⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R Z4894 u12 12),Z7809,(R (R Z754 u75 75) u80 80)⟩,⟨Z1897,(R Z5673 u100 100),Z1897,Z1897⟩,⟨Z2771,(R Z6538 u28 28),Z2771,Z2771⟩,⟨Z3719,(R Z7076 u80 80),Z3719,Z3719⟩⟩,⟨⟨Z1056,(R Z5282 u22 22),Z1056,Z1056⟩,⟨(R u57 Z2099 57),Z5843,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2957 121),(R Z6725 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3967,(R Z7210 u75 75),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4562 u106 106),(R Z7479 u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1421,Z5410,Z1421,Z1421⟩,⟨(R u63 Z2407 63),(R (R Z6192 u75 75) u88 88),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3339,(R (R (R Z6829 u28 28) u68 68) u88 88),Z3339,Z3339⟩⟩,⟨⟨Z469,(R Z4807 u12 12),(R Z7714 u88 88),Z469⟩,⟨(R u65 Z1704 65),(R Z5559 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2587 116),Z6404,(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3568,Z6926,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5212 u22 22) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1969 102),(R Z5693 u100 100),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2833 63),(R Z6580 u31 31),(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z3784,(R Z7108 u28 28),Z3784,Z3784⟩⟩,⟨⟨Z1127,(R Z5305 u22 22),Z1127,Z1127⟩,⟨Z2189,(R (R Z5970 u68 68) u80 80),Z2189,Z2189⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6743 u68 68),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,⟨(R Z4191 u22 22),(R (R (R Z7248 u28 28) u31 31) u75 75),(R Z4191 u22 22),(R Z4191 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4246 u22 22),(R Z7274 u75 75),(R u1 Z12 1)⟩,⟨(R (R Z1207 u8 8) u20 20),Z5343,(R (R Z1207 u8 8) u20 20),(R (R Z1207 u8 8) u20 20)⟩,⟨(R Z2240 u75 75),(R Z6012 u68 68),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R u116 Z3114 116),(R (R Z6769 u28 28) u68 68),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u78 Z290 78),Z4643,Z7557,(R u78 Z290 78)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5464 u106 106),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2454,(R Z6256 u28 28),Z2454,Z2454⟩,⟨Z3413,(R (R Z6852 u31 31) u68 68),Z3413,Z3413⟩⟩,⟨⟨Z599,(R (R Z4840 u12 12) u100 100),(R Z7750 u28 28),Z599⟩,⟨Z1787,(R Z5596 u100 100),Z1787,Z1787⟩,⟨(R u116 Z2649 116),(R Z6452 u88 88),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3633,(R Z6994 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u84 Z906 84),(R (R Z5237 u22 22) u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u71 Z2013 71),(R Z5770 u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2878,Z6642,Z2878,Z2878⟩,⟨Z3859,Z7151,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4303,(R Z7406 u80 80),(R u65 Z29 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5376 u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2287,(R Z6060 u88 88),Z2287,Z2287⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6793 u68 68),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4714,Z7605,(R u71 Z326 71)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5490,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z6322 u80 80),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3471,(R Z6875 u68 68),Z3471,Z3471⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4869 u12 12),(R Z7779 u31 31),(R (R u78 Z703 78) u110 110)⟩,⟨Z1827,Z5638,Z1827,Z1827⟩,⟨Z2735,(R Z6506 u88 88),Z2735,Z2735⟩,⟨Z3670,(R (R Z7043 u28 28) u75 75),Z3670,Z3670⟩⟩,⟨⟨Z969,(R (R Z5255 u22 22) u100 100),Z969,Z969⟩,⟨(R u102 Z2059 102),Z5800,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u57 Z2941 57),Z6706,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z3895 u12 12),(R (R Z7189 u75 75) u80 80),(R Z3895 u12 12),(R Z3895 u12 12)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4474 u100 100) u106 106),(R (R Z7456 u31 31) u80 80),(R u65 Z66 65)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5395,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2339,(R Z6134 u31 31),Z2339,Z2339⟩,⟨Z3320,(R Z6812 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4789 u12 12) u106 106),(R Z7656 u31 31),(R u1 Z402 1)⟩,⟨(R u1 Z1672 1),(R (R Z5527 u93 93) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2544 121),Z6370,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3521,Z6897,Z3521,Z3521⟩⟩,⟨⟨Z811,(R Z4901 u12 12),Z7827,Z811⟩,⟨(R u102 Z1903 102),(R Z5677 u100 100),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u126 Z2807 126),(R Z6548 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3752,Z7088,Z3752,Z3752⟩⟩,⟨⟨(R Z1073 u93 93),(R Z5287 u22 22),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u121 Z2125 121),Z5848,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2961 121),(R Z6730 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z3994 u12 12) u93 93),(R Z7219 u75 75),(R (R Z3994 u12 12) u93 93),(R (R Z3994 u12 12) u93 93)⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R Z4578 u106 106),Z7494,(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u84 Z1425 84),(R (R Z5419 u93 93) u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u63 Z2417 63),(R Z6202 u75 75),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3353,(R (R Z6833 u68 68) u88 88),Z3353,Z3353⟩⟩,⟨⟨Z480,(R (R (R Z4814 u12 12) u93 93) u100 100),(R Z7727 u88 88),Z480⟩,⟨Z1715,(R Z5564 u93 93),Z1715,Z1715⟩,⟨Z2611,(R Z6412 u28 28),Z2611,Z2611⟩,⟨Z3575,(R Z6939 u80 80),Z3575,Z3575⟩⟩,⟨⟨Z859,(R Z5216 u22 22),Z859,Z859⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5698 u100 100),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u63 Z2839 63),(R Z6588 u31 31),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3805,(R Z7121 u88 88),Z3805,Z3805⟩⟩,⟨⟨(R u7 Z1135 7),(R Z5315 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2202,(R Z5980 u68 68),Z2202,Z2202⟩,⟨(R u57 Z3033 57),(R (R Z6748 u68 68) u75 75),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R Z4199 u22 22) u93 93),(R (R Z7252 u28 28) u75 75),(R (R Z4199 u22 22) u93 93),(R (R Z4199 u22 22) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4274 u106 106),(R Z7283 u75 75),(R u1 Z16 1)⟩,⟨(R u57 Z1242 57),(R (R Z5353 u100 100) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2244,(R Z6020 u68 68),Z2244,Z2244⟩,⟨Z3120,(R (R Z6779 u68 68) u80 80),Z3120,Z3120⟩⟩,⟨⟨(R u7 Z313 7),Z4654,(R (R Z7578 u28 28) u88 88),(R u7 Z313 7)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5468 u106 106),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2461,Z6272,Z2461,Z2461⟩,⟨Z3424,(R Z6857 u68 68),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4845 u12 12) u100 100),(R Z7755 u28 28),(R u78 Z626 78)⟩,⟨Z1791,(R Z5612 u106 106),Z1791,Z1791⟩,⟨Z2665,Z6472,Z2665,Z2665⟩,⟨Z3647,(R Z7002 u31 31),Z3647,Z3647⟩⟩,⟨⟨Z915,(R Z5241 u22 22),Z915,Z915⟩,⟨(R u71 Z2021 71),(R Z5777 u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2903 u52 52) u64 64),Z6654,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,⟨Z3863,Z7155,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4322 u100 100),(R Z7418 u80 80),(R u65 Z33 65)⟩,⟨Z1322,(R Z5380 u106 106),Z1322,Z1322⟩,⟨(R (R Z2292 u100 100) u106 106),Z6070,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z6798 u68 68),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4770 u12 12) u22 22) u93 93),Z7612,(R u71 Z330 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5499,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u57 Z2509 57),(R Z6334 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3489,Z6885,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z710 7),(R Z4877 u12 12),(R Z7788 u31 31),(R u7 Z710 7)⟩,⟨Z1836,Z5647,Z1836,Z1836⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6516 u88 88),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3692,(R Z7048 u75 75),Z3692,Z3692⟩⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5270 u22 22) u106 106),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z2076,Z5817,Z2076,Z2076⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6716 u68 68) u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z3935 u106 106),(R (R Z7194 u75 75) u80 80),(R Z3935 u106 106),(R Z3935 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4486 u100 100),(R Z7464 u80 80),(R u65 Z71 65)⟩,⟨Z1368,Z5400,Z1368,Z1368⟩,⟨(R Z2346 u110 110),(R (R Z6174 u75 75) u80 80),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3324,(R Z6817 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z422 65),(R Z4793 u12 12),(R (R Z7693 u28 28) u88 88),(R u65 Z422 65)⟩,⟨(R u65 Z1689 65),(R (R Z5542 u93 93) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2551 121),Z6380,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3546,(R Z6903 u75 75),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z5198 u22 22) u106 106),Z7843,(R u1 Z821 1)⟩,⟨(R u102 Z1951 102),(R Z5682 u100 100),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u126 Z2816 126),(R Z6558 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3760,(R Z7097 u28 28),Z3760,Z3760⟩⟩,⟨⟨Z1108,(R Z5292 u22 22),Z1108,Z1108⟩,⟨(R u46 Z2141 46),Z5869,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6734 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4018 u12 12),(R Z7224 u75 75),(R Z4018 u12 12),(R Z4018 u12 12)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4590,(R Z7518 u88 88),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1430,(R Z5429 u93 93),Z1430,Z1430⟩,⟨Z2428,(R Z6212 u75 75),Z2428,Z2428⟩,⟨Z3372,(R (R (R Z6839 u28 28) u31 31) u68 68),Z3372,Z3372⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4819 u12 12) u93 93),(R (R Z7735 u28 28) u31 31),(R Z514 u12 12)⟩,⟨(R Z1734 u38 38),(R Z5575 u93 93),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2630,Z6420,Z2630,Z2630⟩,⟨Z3591,Z6946,Z3591,Z3591⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z5220 u22 22),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u7 Z1984 7),(R Z5703 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2848,Z6610,Z2848,Z2848⟩,⟨Z3825,(R (R Z7128 u28 28) u31 31),Z3825,Z3825⟩⟩,⟨⟨(R u7 Z1148 7),Z5321,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2210,(R (R Z5988 u68 68) u88 88),Z2210,Z2210⟩,⟨(R u121 Z3048 121),(R (R Z6752 u68 68) u75 75),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R Z4218 u22 22),(R (R Z7259 u31 31) u75 75),(R Z4218 u22 22),(R Z4218 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4286,(R Z7299 u80 80),(R u65 Z20 65)⟩,⟨(R u121 Z1265 121),(R Z5357 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2250,Z6032,Z2250,Z2250⟩,⟨(R u126 Z3197 126),(R (R (R Z6784 u31 31) u68 68) u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z4683,(R Z7589 u28 28),(R (R u7 Z317 7) u8 8)⟩,⟨(R u126 Z1544 126),Z5476,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2472,(R Z6298 u80 80),Z2472,Z2472⟩,⟨Z3430,(R Z6863 u68 68),Z3430,Z3430⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4860 u12 12) u106 106),(R Z7763 u28 28),(R Z651 u93 93)⟩,⟨(R Z1815 u100 100),Z5617,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 Z2697 116),Z6482,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3654,Z7012,Z3654,Z3654⟩⟩,⟨⟨Z935,(R Z5245 u22 22),Z935,Z935⟩,⟨Z2035,(R Z5783 u106 106),Z2035,Z2035⟩,⟨(R u116 Z2909 116),Z6662,(R u116 Z2909 116),(R u116 Z2909 116)⟩,⟨Z3875,Z7162,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4397 u93 93),(R (R Z7440 u80 80) u88 88),(R u1 Z38 1)⟩,⟨Z1336,Z5386,Z1336,Z1336⟩,⟨(R u46 Z2299 46),Z6080,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u126 Z3303 126),(R Z6802 u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4776 u12 12) u22 22),Z7617,(R u71 Z364 71)⟩,⟨(R Z1654 u88 88),(R Z5517 u93 93),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u57 Z2518 57),Z6350,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3498,Z6889,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z723 7),(R Z4889 u12 12),Z7798,(R u7 Z723 7)⟩,⟨Z1871,(R (R Z5666 u100 100) u106 106),Z1871,Z1871⟩,⟨Z2766,(R Z6530 u88 88),Z2766,Z2766⟩,⟨Z3708,Z7063,Z3708,Z3708⟩⟩,⟨⟨(R Z1044 u22 22),(R (R Z5274 u22 22) u106 106),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u57 Z2089 57),Z5832,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2953 121),(R (R Z6721 u28 28) u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3951,(R (R Z7199 u75 75) u80 80),Z3951,Z3951⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4502 u100 100),(R Z7469 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1389,Z5405,Z1389,Z1389⟩,⟨(R u46 (R (R Z2370 u14 14) u38 38) 46),(R Z6182 u75 75),(R u46 (R (R Z2370 u14 14) u38 38) 46),(R u46 (R (R Z2370 u14 14) u38 38) 46)⟩,⟨Z3328,(R Z6822 u68 68),Z3328,Z3328⟩⟩,⟨⟨Z440,(R Z4797 u12 12),(R Z7708 u88 88),Z440⟩,⟨(R u65 Z1698 65),(R (R Z5546 u93 93) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6390,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3551,(R Z6910 u75 75),Z3551,Z3551⟩⟩,⟨⟨(R u65 Z843 65),(R Z5204 u22 22),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1960 102),(R Z5687 u100 100),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z2827 63),(R Z6570 u31 31),(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3776,Z7102,Z3776,Z3776⟩⟩,⟨⟨(R Z1123 u88 88),(R Z5296 u22 22),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u46 Z2149 46),(R Z5960 u68 68),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z6739 u31 31) u68 68),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,⟨(R Z4038 u12 12),(R (R Z7240 u75 75) u88 88),(R Z4038 u12 12),(R Z4038 u12 12)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4610,(R Z7532 u31 31),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1434 84),(R Z5445 u100 100),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2438,(R Z6222 u75 75),Z2438,Z2438⟩,⟨Z3378,(R (R Z6843 u28 28) u68 68),Z3378,Z3378⟩⟩,⟨⟨Z519,(R (R Z4823 u12 12) u93 93),(R (R Z7740 u28 28) u31 31),Z519⟩,⟨Z1765,(R Z5581 u93 93),Z1765,Z1765⟩,⟨(R Z2635 u52 52),Z6430,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3613,(R Z6961 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u84 Z894 84),(R (R Z5227 u22 22) u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u7 Z1992 7),(R Z5756 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2863,Z6620,Z2863,Z2863⟩,⟨Z3829,(R Z7132 u28 28),Z3829,Z3829⟩⟩,⟨⟨(R u71 Z1172 71),(R (R Z5330 u93 93) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2220,(R (R Z5996 u31 31) u68 68),Z2220,Z2220⟩,⟨(R Z3069 u127 127),(R (R Z6756 u68 68) u75 75),(R Z3069 u127 127),(R Z3069 u127 127)⟩,⟨(R Z4230 u22 22),(R (R Z7264 u31 31) u75 75),(R Z4230 u22 22),(R Z4230 u22 22)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4240 u22 22),(R Z7271 u75 75),(R u1 Z7 1)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u22 22),(R Z5338 u93 93),(R (R (R Z1203 u8 8) u20 20) u22 22),(R (R (R Z1203 u8 8) u20 20) u22 22)⟩,⟨(R Z2237 u75 75),(R Z6006 u68 68),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z6761 u68 68) u75 75),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z4638,Z7547,(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨Z1439,(R Z5450 u100 100),Z1439,Z1439⟩,⟨(R Z2451 u127 127),Z6244,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3386,(R (R Z6849 u31 31) u68 68),Z3386,Z3386⟩⟩,⟨⟨(R (R Z596 u68 68) u75 75),(R Z4832 u12 12),(R Z7747 u28 28),(R (R Z596 u68 68) u75 75)⟩,⟨Z1773,(R Z5590 u100 100),Z1773,Z1773⟩,⟨(R u116 Z2645 116),Z6440,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3619,(R Z6989 u88 88),Z3619,Z3619⟩⟩,⟨⟨(R u84 Z903 84),(R (R Z5232 u22 22) u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u71 Z2007 71),(R Z5765 u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2875 u127 127),Z6634,(R Z2875 u127 127),(R Z2875 u127 127)⟩,⟨Z3841,Z7147,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4299,(R Z7367 u31 31),(R u65 Z26 65)⟩,⟨(R Z1282 u93 93),(R Z5373 u106 106),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2274,Z6050,Z2274,Z2274⟩,⟨(R u126 Z3204 126),(R (R Z6789 u68 68) u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4703,(R Z7594 u28 28),(R u71 Z322 71)⟩,⟨(R Z1600 u93 93),Z5485,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2497,(R (R Z6310 u28 28) u80 80),Z2497,Z2497⟩,⟨Z3449,(R Z6870 u68 68),Z3449,Z3449⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R (R Z4865 u12 12) u106 106),(R Z7775 u31 31),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1822,Z5629,Z1822,Z1822⟩,⟨(R u116 (R u84 Z2710 84) 116),(R (R Z6498 u31 31) u88 88),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3665,(R Z7040 u75 75),Z3665,Z3665⟩⟩,⟨⟨(R u84 Z947 84),(R (R Z5252 u22 22) u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z2054 u8 8) u38 38),Z5794,(R (R Z2054 u8 8) u38 38),(R (R Z2054 u8 8) u38 38)⟩,⟨(R Z2928 u88 88),Z6680,(R Z2928 u88 88),(R Z2928 u88 88)⟩,⟨Z3884,(R (R Z7179 u31 31) u75 75),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4411 u93 93),(R (R Z7449 u28 28) u80 80),(R u1 Z43 1)⟩,⟨Z1355,Z5392,Z1355,Z1355⟩,⟨Z2310,Z6114,Z2310,Z2310⟩,⟨Z3317,(R (R Z6809 u31 31) u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4781 u12 12) u22 22),(R Z7636 u88 88),(R u1 Z396 1)⟩,⟨(R u1 Z1663 1),(R (R Z5524 u93 93) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2538 121),(R Z6362 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3506,Z6894,Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u14 14),(R Z4895 u12 12),Z7812,(R (R (R Z779 u8 8) u12 12) u14 14)⟩,⟨(R u102 Z1899 102),(R Z5674 u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u126 Z2800 126),(R Z6542 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3722,(R Z7077 u80 80),Z3722,Z3722⟩⟩,⟨⟨Z1062,(R Z5283 u22 22),Z1062,Z1062⟩,⟨Z2105,Z5844,Z2105,Z2105⟩,⟨(R u121 Z2958 121),(R Z6726 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z3982 u12 12) u22 22),(R Z7211 u75 75),(R (R Z3982 u12 12) u22 22),(R (R Z3982 u12 12) u22 22)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R Z4570 u106 106),(R Z7480 u80 80),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u84 Z1422 84),Z5412,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u63 Z2413 63),(R (R Z6194 u28 28) u75 75),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3341,(R (R (R Z6830 u31 31) u68 68) u88 88),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z472 78),(R Z4809 u12 12),(R Z7715 u88 88),(R u78 Z472 78)⟩,⟨Z1706,(R Z5560 u93 93),Z1706,Z1706⟩,⟨(R u116 Z2589 116),(R Z6406 u88 88),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3570,(R Z6932 u80 80),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z853 65),(R Z5213 u22 22),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5694 u100 100),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u63 Z2834 63),(R Z6582 u31 31),(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨Z3787,Z7110,Z3787,Z3787⟩⟩,⟨⟨(R Z1128 u88 88),(R Z5308 u22 22),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2194,(R Z5974 u68 68),Z2194,Z2194⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6744 u68 68),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,⟨(R Z4194 u22 22),(R (R Z7249 u28 28) u75 75),(R Z4194 u22 22),(R Z4194 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4247 u22 22),(R Z7275 u75 75),(R u1 Z13 1)⟩,⟨(R (R (R Z1208 u8 8) u20 20) u22 22),Z5346,(R (R (R Z1208 u8 8) u20 20) u22 22),(R (R (R Z1208 u8 8) u20 20) u22 22)⟩,⟨(R Z2241 u75 75),(R Z6014 u68 68),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u116 Z3115 116),(R (R Z6770 u31 31) u68 68),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z4649,Z7558,(R u102 (R u78 Z291 78) 102)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5465 u106 106),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u46 Z2455 46),(R Z6260 u31 31),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3415,(R (R Z6853 u31 31) u68 68),Z3415,Z3415⟩⟩,⟨⟨Z615,(R (R Z4842 u12 12) u100 100),(R Z7751 u28 28),Z615⟩,⟨Z1788,(R Z5608 u106 106),Z1788,Z1788⟩,⟨Z2652,(R Z6456 u28 28),Z2652,Z2652⟩,⟨Z3642,(R Z6996 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z908,(R Z5238 u22 22),Z908,Z908⟩,⟨(R u71 Z2016 71),(R Z5772 u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2888,Z6644,Z2888,Z2888⟩,⟨Z3860,Z7152,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4306,(R (R Z7413 u28 28) u80 80),(R u65 Z30 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5377 u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z6062 u28 28),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u63 Z3228 63),(R (R Z6795 u68 68) u88 88),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u71 Z327 71),Z4715,Z7607,(R u71 Z327 71)⟩,⟨(R Z1604 u127 127),Z5492,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z6324 u80 80),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3472,(R Z6878 u68 68),Z3472,Z3472⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R Z4870 u12 12),(R Z7781 u31 31),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨Z1829,Z5639,Z1829,Z1829⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6508 u88 88),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3689,(R Z7045 u75 75),Z3689,Z3689⟩⟩,⟨⟨(R u84 Z998 84),(R (R Z5256 u22 22) u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u102 Z2070 102),Z5802,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u57 Z2945 57),Z6708,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z3907 u22 22),(R (R (R Z7191 u75 75) u80 80) u88 88),(R Z3907 u22 22),(R Z3907 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4477 u100 100),(R Z7461 u80 80),(R u65 Z68 65)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5397,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R Z2342 u110 110),(R Z6136 u31 31),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3321,(R Z6813 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z405 1),(R Z4790 u12 12),Z7678,(R u1 Z405 1)⟩,⟨(R u1 Z1674 1),(R (R Z5528 u93 93) u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2547 121),Z6372,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3522,Z6898,Z3522,Z3522⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5194 u22 22) u93 93),Z7829,(R u1 Z814 1)⟩,⟨(R u102 Z1905 102),(R Z5678 u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z6550 u28 28),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,⟨Z3754,Z7090,Z3754,Z3754⟩⟩,⟨⟨(R Z1074 u93 93),(R Z5288 u22 22),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u121 Z2126 121),Z5850,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2962 121),(R (R Z6731 u68 68) u75 75),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4002 u12 12) u100 100),(R Z7220 u75 75),(R (R Z4002 u12 12) u100 100),(R (R Z4002 u12 12) u100 100)⟩⟩⟩,⟨⟨⟨Z194,(R Z4579 u106 106),Z7497,Z194⟩,⟨Z1426,(R Z5424 u93 93),Z1426,Z1426⟩,⟨(R u63 Z2418 63),(R Z6204 u75 75),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3355,(R (R Z6834 u68 68) u88 88),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z483 78),(R (R (R Z4816 u12 12) u93 93) u106 106),(R Z7729 u88 88),(R u78 Z483 78)⟩,⟨Z1720,(R Z5566 u93 93),Z1720,Z1720⟩,⟨Z2613,(R Z6414 u31 31),Z2613,Z2613⟩,⟨Z3577,(R Z6940 u80 80),Z3577,Z3577⟩⟩,⟨⟨Z864,(R Z5217 u22 22),Z864,Z864⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z5699 u100 100),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u63 Z2840 63),(R Z6592 u31 31),(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3806,(R Z7122 u88 88),Z3806,Z3806⟩⟩,⟨⟨(R u7 Z1139 7),(R Z5317 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2204,(R Z5982 u68 68),Z2204,Z2204⟩,⟨(R u57 Z3034 57),(R (R (R Z6749 u68 68) u75 75) u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R (R Z4205 u22 22) u100 100),(R (R Z7253 u28 28) u75 75),(R (R Z4205 u22 22) u100 100),(R (R Z4205 u22 22) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4275 u106 106),(R Z7284 u75 75),(R u1 Z17 1)⟩,⟨(R u57 Z1248 57),(R Z5354 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2245,(R Z6026 u68 68),Z2245,Z2245⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z6780 u68 68) u80 80),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4655,(R Z7581 u88 88),(R u7 Z314 7)⟩,⟨(R u126 Z1539 126),(R Z5469 u106 106),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2463,Z6292,Z2463,Z2463⟩,⟨Z3425,(R Z6858 u68 68),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4846 u12 12) u100 100),(R Z7759 u28 28),(R u78 Z629 78)⟩,⟨Z1805,(R Z5613 u106 106),Z1805,Z1805⟩,⟨(R u116 Z2693 116),Z6474,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3649,(R Z7003 u31 31),Z3649,Z3649⟩⟩,⟨⟨Z917,(R Z5242 u22 22),Z917,Z917⟩,⟨(R u71 Z2022 71),(R Z5779 u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6656,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨Z3864,Z7157,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4374 u93 93) u100 100),(R Z7419 u80 80),(R u65 Z34 65)⟩,⟨Z1325,Z5383,Z1325,Z1325⟩,⟨(R Z2293 u100 100),Z6074,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z6799 u68 68),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4772 u12 12) u22 22) u100 100),Z7613,(R u71 Z331 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5500,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u57 Z2512 57),(R Z6338 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3491,(R Z6886 u80 80),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z714 7),(R Z4878 u12 12),(R Z7790 u31 31),(R u7 Z714 7)⟩,⟨(R Z1839 u52 52),(R (R Z5663 u100 100) u106 106),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2755,(R Z6518 u88 88),Z2755,Z2755⟩,⟨Z3696,(R Z7049 u75 75),Z3696,Z3696⟩⟩,⟨⟨(R (R u84 (R Z1017 u68 68) 84) u88 88),(R (R Z5271 u22 22) u106 106),(R (R u84 (R Z1017 u68 68) 84) u88 88),(R (R u84 (R Z1017 u68 68) 84) u88 88)⟩,⟨(R Z2081 u100 100),Z5821,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2949 121),(R Z6718 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3939,(R (R Z7195 u75 75) u80 80),Z3939,Z3939⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4490 u100 100),(R Z7465 u80 80),(R Z87 u68 68)⟩,⟨Z1372,Z5401,Z1372,Z1372⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z6176 u75 75) u80 80),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3325,(R (R Z6818 u68 68) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z430 65),(R Z4794 u12 12),(R (R Z7701 u31 31) u88 88),(R u65 Z430 65)⟩,⟨(R u65 Z1692 65),(R (R Z5543 u93 93) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2556,Z6382,Z2556,Z2556⟩,⟨Z3547,(R Z6904 u75 75),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z823 1),(R Z5200 u22 22),Z7845,(R u1 Z823 1)⟩,⟨(R u102 Z1953 102),(R Z5683 u100 100),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z6560 u28 28),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,⟨Z3762,Z7099,Z3762,Z3762⟩⟩,⟨⟨Z1110,(R Z5293 u22 22),Z1110,Z1110⟩,⟨(R u46 Z2143 46),(R Z5954 u68 68),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6735 u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4022 u12 12),(R (R Z7229 u31 31) u75 75),(R Z4022 u12 12),(R Z4022 u12 12)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4594,(R Z7524 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1431 84),(R Z5431 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2429,(R Z6214 u75 75),Z2429,Z2429⟩,⟨Z3373,(R (R Z6840 u28 28) u68 68),Z3373,Z3373⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4820 u12 12) u93 93),(R (R Z7736 u28 28) u31 31),(R Z515 u12 12)⟩,⟨(R u102 Z1744 102),(R Z5577 u93 93),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2632,Z6422,Z2632,Z2632⟩,⟨Z3593,(R Z6949 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R Z888 u20 20),(R (R Z5222 u22 22) u93 93),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u7 Z1986 7),(R Z5705 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2852,Z6612,Z2852,Z2852⟩,⟨Z3826,(R Z7129 u28 28),Z3826,Z3826⟩⟩,⟨⟨(R u71 Z1167 71),Z5323,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2213,(R (R Z5990 u28 28) u68 68),Z2213,Z2213⟩,⟨(R u121 Z3058 121),(R (R (R Z6753 u68 68) u75 75) u88 88),(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨(R Z4219 u22 22),(R (R Z7260 u31 31) u75 75),(R Z4219 u22 22),(R Z4219 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4289,(R Z7322 u28 28),(R u65 Z21 65)⟩,⟨(R u121 Z1270 121),(R Z5358 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2253,(R Z6034 u75 75),Z2253,Z2253⟩,⟨(R u126 Z3199 126),(R (R Z6785 u68 68) u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4686,(R Z7590 u28 28),(R u71 Z318 71)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5477,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R Z2479 u64 64),(R Z6300 u80 80),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3443,(R Z6864 u68 68),Z3443,Z3443⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4861 u12 12) u106 106),(R Z7765 u28 28),(R u78 Z683 78)⟩,⟨(R Z1816 u100 100),Z5625,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6484,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3656,Z7023,Z3656,Z3656⟩⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5248 u22 22) u100 100) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2036,(R Z5784 u106 106),Z2036,Z2036⟩,⟨(R u116 Z2910 116),Z6664,(R u116 Z2910 116),(R u116 Z2910 116)⟩,⟨Z3880,Z7164,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4399 u93 93),(R (R (R Z7444 u28 28) u31 31) u80 80),(R u1 Z39 1)⟩,⟨Z1337,Z5387,Z1337,Z1337⟩,⟨(R u46 Z2300 46),Z6082,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R u126 Z3304 126),(R Z6803 u68 68),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R (R Z386 u68 68) u80 80) u88 88),(R (R Z4777 u12 12) u22 22),Z7619,(R (R (R Z386 u68 68) u80 80) u88 88)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5518 u93 93),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u57 Z2521 57),Z6352,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3500,(R Z6890 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z745 71),(R Z4890 u12 12),Z7799,(R u71 Z745 71)⟩,⟨(R Z1893 u38 38),(R (R Z5668 u100 100) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2767,(R Z6532 u88 88),Z2767,Z2767⟩,⟨Z3713,Z7065,Z3713,Z3713⟩⟩,⟨⟨(R Z1046 u22 22),(R (R Z5275 u22 22) u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u57 Z2093 57),Z5838,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2954 121),(R (R Z6722 u31 31) u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3955,(R Z7202 u75 75),Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4506 u100 100),(R Z7470 u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1391 u75 75),Z5406,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2401,(R Z6184 u75 75),Z2401,Z2401⟩,⟨Z3333,(R Z6823 u68 68),Z3333,Z3333⟩⟩,⟨⟨Z450,(R (R Z4801 u12 12) u100 100),(R Z7709 u88 88),Z450⟩,⟨(R u65 Z1700 65),(R (R Z5547 u93 93) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6392,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3563,(R Z6912 u75 75),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z845 65),(R Z5205 u22 22),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1962 102),(R Z5689 u100 100),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u63 Z2830 63),(R Z6572 u31 31),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3778,Z7104,Z3778,Z3778⟩⟩,⟨⟨(R Z1124 u88 88),(R Z5299 u22 22),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2151,(R (R Z5962 u68 68) u75 75),Z2151,Z2151⟩,⟨(R u57 Z3020 57),(R Z6740 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4042 u12 12),(R (R Z7241 u75 75) u88 88),(R Z4042 u12 12),(R Z4042 u12 12)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4614,(R Z7534 u31 31),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1435 84),(R Z5446 u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2440,(R Z6224 u75 75),Z2440,Z2440⟩,⟨Z3380,(R (R Z6844 u28 28) u68 68),Z3380,Z3380⟩⟩,⟨⟨Z588,(R (R Z4824 u12 12) u93 93),(R Z7741 u28 28),Z588⟩,⟨Z1767,(R Z5582 u93 93),Z1767,Z1767⟩,⟨(R Z2637 u52 52),Z6432,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3614,Z6964,Z3614,Z3614⟩⟩,⟨⟨Z897,(R (R Z5228 u22 22) u93 93),Z897,Z897⟩,⟨(R u7 Z1993 7),(R Z5757 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2864,Z6626,Z2864,Z2864⟩,⟨Z3830,(R Z7136 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R u71 Z1174 71),(R Z5332 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2221,(R Z5998 u68 68),Z2221,Z2221⟩,⟨Z3071,(R (R Z6757 u68 68) u75 75),Z3071,Z3071⟩,⟨(R Z4234 u22 22),(R Z7265 u75 75),(R Z4234 u22 22),(R Z4234 u22 22)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32020 ok32020)
