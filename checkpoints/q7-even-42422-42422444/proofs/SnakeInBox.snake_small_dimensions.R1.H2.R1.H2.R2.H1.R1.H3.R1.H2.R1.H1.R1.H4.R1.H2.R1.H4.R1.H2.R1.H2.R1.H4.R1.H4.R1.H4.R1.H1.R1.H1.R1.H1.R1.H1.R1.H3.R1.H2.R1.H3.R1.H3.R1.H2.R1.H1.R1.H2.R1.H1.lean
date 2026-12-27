import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s38469 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100064618266664) (lf 7969786150348663422988) (lf 57349)) (node (lf 368645) (lf 9150620974244193681436) (lf 1071975465952673862) (lf 368645)) (node (lf 113263322349706) (lf 954868682575216704) (lf 113263322349706) (lf 113263322349706)) (node (lf 206716307161176) (lf 1130534358689366042) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1155211) (lf 100064887128118) (lf 7674593214670058078230) (lf 1155211)) (node (lf 4228259887) (lf 1117009263874179112) (lf 4228259887) (lf 4228259887)) (node (lf 119311307415701) (lf 1008922873220038740) (lf 119311307415701) (lf 119311307415701)) (node (lf 3277077) (lf 1130514568956166192) (lf 3277077) (lf 3277077))) (node (node (lf 3422773267) (lf 6040502283) (lf 111063023042592) (lf 3422773267)) (node (lf 105015642841239) (lf 1116987273641639980) (lf 105015642841239) (lf 105015642841239)) (node (lf 1859683) (lf 1103463281693196296) (lf 1859683) (lf 1859683)) (node (lf 3506497) (lf 138004683014254) (lf 3506497) (lf 3506497))) (node (node (lf 86871888846986) (lf 7084324429206577840156) (lf 7231979457584931782704) (lf 86871888846986)) (node (lf 5033746499) (lf 8412724203990356328502) (lf 5033746499) (lf 5033746499)) (node (lf 15906676909) (lf 1130500273425743892) (lf 15906676909) (lf 15906676909)) (node (lf 3342703) (lf 882780298453483528) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1597573) (lf 125351036780555) (lf 5682272796012252938260) (lf 1597573)) (node (lf 127005875298467) (lf 1116987273641295912) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465227) (lf 1026926276613275712) (lf 5436465227) (lf 5436465227)) (node (lf 2056413) (lf 134704133701664) (lf 2056413) (lf 2056413))) (node (node (lf 385041) (lf 125353654517818) (lf 882787995034877974) (lf 385041)) (node (lf 16040452263) (lf 123152416636968) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882133) (lf 1117015860944044118) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178785) (lf 16443490488) (lf 3178785) (lf 3178785))) (node (node (lf 10537312403) (lf 9060565082) (lf 828755801064947750) (lf 10537312403)) (node (lf 11585104751532957909034) (lf 1035922480751755308) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1099008066820260036) (lf 1103486371437723656) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3178833) (lf 7674512142180183867400) (lf 3178833) (lf 3178833))) (node (node (lf 846763051944411276) (lf 819740901202378780) (lf 122058542874686) (lf 846763051944411276)) (node (lf 117111478853765) (lf 1026926274868150330) (lf 117111478853765) (lf 117111478853765)) (node (lf 1712305) (lf 1130534358286712852) (lf 1712305) (lf 1712305)) (node (lf 3375485) (lf 5682263784414951669772) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1409392645) (lf 900814492534374444) (lf 747678906701889556) (lf 1409392645)) (node (lf 90068884532267570048622602) (lf 6040272936) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6510223433) (lf 109958277021768) (lf 6510223433) (lf 6510223433)) (node (lf 3195139) (lf 134701315047462) (lf 3195139) (lf 3195139))) (node (node (lf 1302663) (lf 1026926274868150283) (lf 6272640667264605274138) (lf 1302663)) (node (lf 12953460881) (lf 819749697295401004) (lf 12953460881) (lf 12953460881)) (node (lf 16711885001) (lf 1035953265466703962) (lf 16711885001) (lf 16711885001)) (node (lf 3195179) (lf 1103496271069052996) (lf 3195179) (lf 3195179))) (node (node (lf 12282224791) (lf 1117018060974129252) (lf 7231979452087373643814) (lf 12282224791)) (node (lf 34638576148527) (lf 864791190053584950) (lf 34638576148527) (lf 34638576148527)) (node (lf 16577781927) (lf 1103463281961631756) (lf 16577781927) (lf 16577781927)) (node (lf 3391835) (lf 792708304429383688) (lf 3391835) (lf 3391835))) (node (node (lf 12819095703) (lf 8265042150715703230492) (lf 1071971072872398928) (lf 12819095703)) (node (lf 98531217785703672605851654) (lf 7114244154) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007251) (lf 1130511268676403222) (lf 2007251) (lf 2007251)) (node (lf 105562176487435) (lf 675616914617319436) (lf 105562176487435) (lf 105562176487435)))) (node (node (node (lf 581639) (lf 100064618299446) (lf 693636808134836246) (lf 581639)) (node (lf 59926672416781) (lf 105561572507688) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295916739) (lf 109959619362888) (lf 14295916739) (lf 14295916739)) (node (lf 3260681) (lf 1130511270018580522) (lf 3260681) (lf 3260681))) (node (node (lf 5436088337) (lf 109960223342664) (lf 999917874867535898) (lf 5436088337)) (node (lf 34638307680295) (lf 900814489246040108) (lf 34638307680295) (lf 34638307680295)) (node (lf 1843297) (lf 1035951068054077536) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 1103500669518282826) (lf 3359031) (lf 3359031))) (node (node (lf 118759605059720) (lf 136348771008632) (lf 7453277332776530870314) (lf 118759605059720)) (node (lf 1581121) (lf 8412670160794827784246) (lf 1581121) (lf 1581121)) (node (lf 61030076604459) (lf 137998105100300) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539301) (lf 792708305905909768) (lf 3539301) (lf 3539301))) (node (node (lf 2886000675) (lf 85769021210652) (lf 936856480001867844) (lf 2886000675)) (node (lf 14027399365) (lf 1117019159478976570) (lf 14027399365) (lf 14027399365)) (node (lf 2023543) (lf 1103475377529241626) (lf 2023543) (lf 2023543)) (node (lf 85770967367708) (lf 882782497342226444) (lf 85770967367708) (lf 85770967367708))))) (node (node (node (node (lf 548869) (lf 9328607272) (lf 1071957875780075532) (lf 548869)) (node (lf 1368103) (lf 1116978477951549468) (lf 999917878491414608) (lf 1368103)) (node (lf 5436432453) (lf 1116998268757917760) (lf 5436432453) (lf 5436432453)) (node (lf 16712130777) (lf 138000118136864) (lf 16712130777) (lf 16712130777))) (node (node (lf 1155085) (lf 105557411708939) (lf 765694404723032086) (lf 1155085)) (node (lf 7449468971) (lf 125351037157416) (lf 7449468971) (lf 7449468971)) (node (lf 9002984002601856041108) (lf 1026937271729553492) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227927) (lf 1130534360165761072) (lf 3227927) (lf 3227927))) (node (node (lf 10403111059) (lf 126452897726550) (lf 107756837699616) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 1035922479141044268) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7181492323) (lf 1103466580228128776) (lf 7181492323) (lf 7181492323)) (node (lf 3211591) (lf 630578716770140168) (lf 3211591) (lf 3211591))) (node (node (lf 18143888236565) (lf 8412490002516081475612) (lf 7969876242132420296752) (lf 18143888236565)) (node (lf 14161633475) (lf 8486529194683838267446) (lf 14161633475) (lf 14161633475)) (node (lf 69826438324303) (lf 1130507970007253012) (lf 69826438324303) (lf 69826438324303)) (node (lf 3424627) (lf 8781532959386884407304) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1597575) (lf 9060565032) (lf 7010456383720266088468) (lf 1597575)) (node (lf 1035927981531652230) (lf 900819985864507432) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731147) (lf 1116998268758081600) (lf 7449731147) (lf 7449731147)) (node (lf 2007229) (lf 16846143520) (lf 2007229) (lf 2007229))) (node (node (lf 385055) (lf 9060565050) (lf 972859988790263830) (lf 385055)) (node (lf 35737416622121) (lf 125351439925288) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332287332425) (lf 1117018059967332438) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293473) (lf 1130511271360757822) (lf 3293473) (lf 3293473))) (node (node (lf 954848892909928580) (lf 136347495645195) (lf 792724798580326438) (lf 954848892909928580)) (node (lf 12953559213) (lf 864791188308705334) (lf 12953559213) (lf 12953559213)) (node (lf 56631493189671) (lf 134699301781512) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375445) (lf 675614713043927048) (lf 3375445) (lf 3375445))) (node (node (lf 8117414155484147122316) (lf 85767678803996) (lf 936856486981271620) (lf 8117414155484147122316)) (node (lf 1026930679425286276) (lf 105561572507706) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 974931) (lf 137998775877654) (lf 974931) (lf 974931)) (node (lf 3473789) (lf 6493920523659648335884) (lf 3473789) (lf 3473789)))) (node (node (node (lf 565253) (lf 94563771711499) (lf 792714902975676436) (lf 565253)) (node (lf 783720904639398026) (lf 7114014760) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027448521) (lf 1117002666804461640) (lf 14027448521) (lf 14027448521)) (node (lf 3260675) (lf 1103496269055787046) (lf 3260675) (lf 3260675))) (node (node (lf 1695903) (lf 105560230330379) (lf 828755800259641370) (lf 1695903)) (node (lf 483379) (lf 94564040261676) (lf 483379) (lf 483379)) (node (lf 1558312547387064346) (lf 126450951569498) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3326251) (lf 1103512763743715396) (lf 3326251) (lf 3326251))) (node (node (lf 14563860629) (lf 125353386295396) (lf 7674728331454972461094) (lf 14563860629)) (node (lf 69823216672799) (lf 864791192469504054) (lf 69823216672799) (lf 69823216672799)) (node (lf 15504023753) (lf 1103466580496564236) (lf 15504023753) (lf 15504023753)) (node (lf 3539291) (lf 828753600028393480) (lf 3539291) (lf 3539291))) (node (node (lf 53328528793629) (lf 9150485866255372320796) (lf 882809985267433534) (lf 53328528793629)) (node (lf 48933166964805) (lf 126450683035706) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023635) (lf 1103496267982045206) (lf 2023635) (lf 2023635)) (node (lf 123154362793995) (lf 6493947545257412608012) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 1122313) (lf 864791188308672523) (lf 693636810684973078) (lf 1122313)) (node (lf 97318390292621) (lf 1008916274136809512) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972369429) (lf 1035944469373567060) (lf 48933972369429) (lf 48933972369429)) (node (lf 3195149) (lf 1103496269324222506) (lf 3195149) (lf 3195149))) (node (node (lf 14026940557) (lf 116557292945492) (lf 882796790993436704) (lf 14026940557)) (node (lf 65425170161703) (lf 9150485875051465343020) (lf 65425170161703) (lf 65425170161703)) (node (lf 193520556703776) (lf 1035953265735155812) (lf 193520556703776) (lf 193520556703776)) (node (lf 3359035) (lf 1130534361910591562) (lf 3359035) (lf 3359035))) (node (node (lf 32437539397651) (lf 864776894657396764) (lf 936849888971980842) (lf 32437539397651)) (node (lf 175926222913568) (lf 954863185017077814) (lf 175926222913568) (lf 175926222913568)) (node (lf 109412288176133265261412394) (lf 1103500665357533196) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3457383) (lf 855785093397463048) (lf 3457383) (lf 3457383))) (node (node (lf 11476983971) (lf 1026906483659063324) (lf 7969903274725300846660) (lf 11476983971)) (node (lf 13490495625) (lf 136347898544186) (lf 13490495625) (lf 13490495625)) (node (lf 8121147447) (lf 138001058578458) (lf 8121147447) (lf 8121147447)) (node (lf 1008892087498440732) (lf 828753600296828940) (lf 1008892087498440732) (lf 1008892087498440732))))) (node (node (node (node (lf 286739) (lf 116557292929064) (lf 882782497476739084) (lf 286739)) (node (lf 56628540153895) (lf 900814488306286632) (lf 56628540153895) (lf 56628540153895)) (node (lf 5033730061) (lf 105560230543424) (lf 5033730061) (lf 5033730061)) (node (lf 2056315) (lf 134702925594656) (lf 2056315) (lf 2056315))) (node (node (lf 95118293082253) (lf 116557292929082) (lf 7969786155846221561878) (lf 95118293082253)) (node (lf 11879702699) (lf 8456421416) (lf 11879702699) (lf 11879702699)) (node (lf 48934106488855) (lf 1117009263874359380) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162395) (lf 16443179078) (lf 3162395) (lf 3162395))) (node (node (lf 14161240211) (lf 136348502523990) (lf 111055641034784) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 1008900881645305900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789635) (lf 1103473177297993736) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 5534689829625983565832) (lf 3342663) (lf 3342663))) (node (node (lf 1279039888305635340) (lf 819740897981153308) (lf 122057602416688) (lf 1279039888305635340)) (node (lf 4899512387) (lf 9150620988537844842550) (lf 4899512387) (lf 4899512387)) (node (lf 13503584176538449985582) (lf 137998641971220) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3408249) (lf 122054918062088) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1597587) (lf 136348770959400) (lf 7969687075554907602964) (lf 1597587)) (node (lf 3288670217) (lf 1008906378532012072) (lf 3288670217) (lf 3288670217)) (node (lf 16040730831) (lf 8265096218100487585864) (lf 16040730831) (lf 16040730831)) (node (lf 1126034063100707004) (lf 1130496976098770982) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1187979) (lf 136348770959418) (lf 999917874599100438) (lf 1187979)) (node (lf 11215908654132681342992) (lf 1117019159478976552) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12691792317210438565960) (lf 126452293746774) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3309861) (lf 1130517868430622782) (lf 3309861) (lf 3309861))) (node (node (lf 47832447049751) (lf 9329164378) (lf 855785095410728998) (lf 47832447049751)) (node (lf 1564735) (lf 100061598400566) (lf 1564735) (lf 1564735)) (node (lf 65427854647335) (lf 1103496267042521096) (lf 65427854647335) (lf 65427854647335)) (node (lf 3490133) (lf 7231799291609604079624) (lf 3490133) (lf 3490133))) (node (node (lf 2214846487) (lf 85770363158556) (lf 114361557975110) (lf 2214846487)) (node (lf 47833655337027) (lf 1035937872303685690) (lf 47833655337027) (lf 47833655337027)) (node (lf 1007667) (lf 1130496975025029142) (lf 1007667) (lf 1007667)) (node (lf 3383707) (lf 666609715362562060) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000375941) (lf 1008900883859898412) (lf 7674728321559367811092) (lf 10000375941)) (node (lf 1417261) (lf 954868679756480552) (lf 1417261) (lf 1417261)) (node (lf 15101206673) (lf 1008916276150272072) (lf 15101206673) (lf 15101206673)) (node (lf 3350935) (lf 134705073930278) (lf 3350935) (lf 3350935))) (node (node (lf 1140957193) (lf 954873081225707592) (lf 855785094605422618) (lf 1140957193)) (node (lf 3691405347) (lf 1116987273641410604) (lf 3691405347) (lf 3691405347)) (node (lf 15101304989) (lf 8456585306) (lf 15101304989) (lf 15101304989)) (node (lf 3244337) (lf 138002668585030) (lf 3244337) (lf 3244337))) (node (node (lf 12416360585) (lf 126452897923174) (lf 936839987327451174) (lf 12416360585)) (node (lf 106115691372719) (lf 8412616117599299239990) (lf 106115691372719) (lf 106115691372719)) (node (lf 1876169) (lf 1130494775330652172) (lf 1876169) (lf 1876169)) (node (lf 3490145) (lf 7674593206973476683784) (lf 3490145) (lf 3490145))) (node (node (lf 10625756950164884652048) (lf 8265096193911231774748) (lf 936853181466984510) (lf 10625756950164884652048)) (node (lf 48933166964745) (lf 1026943867054456890) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056371) (lf 134705073799190) (lf 2056371) (lf 2056371)) (node (lf 85770966990876) (lf 693631313126834188) (lf 85770966990876) (lf 85770966990876)))) (node (node (node (lf 9740205152083120300038) (lf 100064618528822) (lf 855766396733489174) (lf 9740205152083120300038)) (node (lf 1062952877965025450) (lf 1117002666804314152) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 12544182333624451366932) (lf 1026937269984641108) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3162383) (lf 138003608846378) (lf 3162383) (lf 3162383))) (node (node (lf 936845489248239752) (lf 1026937272333533268) (lf 122056931065888) (lf 936845489248239752)) (node (lf 11437512784544503578646) (lf 8265096202707324796972) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025212113) (lf 125352782151780) (lf 123710025212113) (lf 123710025212113)) (node (lf 3506491) (lf 138003609157712) (lf 3506491) (lf 3506491))) (node (node (lf 50031738740763) (lf 85767947091996) (lf 855785096081817648) (lf 50031738740763)) (node (lf 869299194305118384) (lf 1116992771199778870) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315742821) (lf 1130485979774369812) (lf 7315742821) (lf 7315742821)) (node (lf 3441003) (lf 972878683709308936) (lf 3441003) (lf 3441003))) (node (node (lf 15235113123) (lf 8412724189696705167388) (lf 936859778536783942) (lf 15235113123)) (node (lf 972891882211803272) (lf 900825485704495168) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7986798679) (lf 1130511268944838682) (lf 7986798679) (lf 7986798679)) (node (lf 1116978478823964700) (lf 828755799320117260) (lf 1116978478823964700) (lf 1116978478823964700))))) (node (node (node (node (lf 1106053) (lf 9328869416) (lf 972854491232124940) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 1008900880973791272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1495254455284219972) (lf 1008911876761583680) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 1007675) (lf 16442245152) (lf 1007675) (lf 1007675))) (node (node (lf 774698310208405636) (lf 9060433978) (lf 101165136658454) (lf 774698310208405636)) (node (lf 11745452199) (lf 136347495645224) (lf 11745452199) (lf 11745452199)) (node (lf 12618104419557713788950) (lf 125351037190230) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3391773) (lf 134704134553680) (lf 3391773) (lf 3391773))) (node (node (lf 5704425491) (lf 125351037190155) (lf 130849266253856) (lf 5704425491)) (node (lf 16711688377) (lf 9150611975841031946284) (lf 16711688377) (lf 16711688377)) (node (lf 7315693637) (lf 1103478674856214536) (lf 7315693637) (lf 7315693637)) (node (lf 3195211) (lf 828743704423596040) (lf 3195211) (lf 3195211))) (node (node (lf 103914386186389) (lf 819740899860201500) (lf 882809992917844030) (lf 103914386186389)) (node (lf 55531042054213) (lf 900825483422728250) (lf 55531042054213) (lf 55531042054213)) (node (lf 1958065) (lf 1130517865612050452) (lf 1958065) (lf 1958065)) (node (lf 3506553) (lf 999917873659576328) (lf 3506553) (lf 3506553)))) (node (node (node (lf 872488965) (lf 819749699509993516) (lf 81368558338068) (lf 872488965)) (node (lf 58827831894059) (lf 100064014286888) (lf 58827831894059) (lf 58827831894059)) (node (lf 1071978771065200842) (lf 954873080621727816) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1720444884832141374) (lf 101166210834470) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1695889) (lf 105562176667712) (lf 882790193923620890) (lf 1695889)) (node (lf 12953460911) (lf 136347898544168) (lf 12953460911) (lf 12953460911)) (node (lf 14564368585) (lf 1026943867054456922) (lf 14564368585) (lf 14564368585)) (node (lf 3260711) (lf 1130534361105285182) (lf 3260711) (lf 3260711))) (node (node (lf 10256777044239291965446) (lf 1117015861950873696) (lf 936849888703545382) (lf 10256777044239291965446)) (node (lf 69823350956091) (lf 100062672142390) (lf 69823350956091) (lf 69823350956091)) (node (lf 16040911075) (lf 134705073684488) (lf 16040911075) (lf 16040911075)) (node (lf 3424599) (lf 693629111553441800) (lf 3424599) (lf 3424599))) (node (node (lf 4228112407) (lf 864776897476165660) (lf 936859785516154954) (lf 4228112407)) (node (lf 56630687899719) (lf 1026937269984591930) (lf 56630687899719) (lf 56630687899719)) (node (lf 13651140118577370775602) (lf 138001058545686) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 3506559) (lf 999880490532110348) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1105927) (lf 1116987274916986924) (lf 972858889278636052) (lf 1105927)) (node (lf 3020251149) (lf 1026926274868150312) (lf 3020251149) (lf 3020251149)) (node (lf 6107603027) (lf 1026930674659786824) (lf 6107603027) (lf 6107603027)) (node (lf 3383707) (lf 1130500274902138922) (lf 3383707) (lf 3383707))) (node (node (lf 2214731785) (lf 109960491647048) (lf 7453340374375221149722) (lf 2214731785)) (node (lf 100067571941522) (lf 8486367059599694495788) (lf 100067571941522) (lf 100067571941522)) (node (lf 15034212510) (lf 9150612004428334268512) (lf 15034212510) (lf 15034212510)) (node (lf 3391797) (lf 134706147213382) (lf 3391797) (lf 3391797))) (node (node (lf 101165137297544) (lf 9060728938) (lf 7969930279830390702118) (lf 101165137297544)) (node (lf 105565935550622) (lf 900819989488533558) (lf 105565935550622) (lf 105565935550622)) (node (lf 61030211084331) (lf 1130507969470382092) (lf 61030211084331) (lf 61030211084331)) (node (lf 3391845) (lf 7674611221371986198536) (lf 3391845) (lf 3391845))) (node (node (lf 10625756967207516209168) (lf 954848891365916700) (lf 7969930293024530235454) (lf 10625756967207516209168)) (node (lf 48933703852041) (lf 123153758814266) (lf 48933703852041) (lf 48933703852041)) (node (lf 9224480056518695862450) (lf 134700509429786) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 900805696441352220) (lf 999883789067042828) (lf 900805696441352220) (lf 900805696441352220)))) (node (node (node (lf 106507) (lf 1008906381418037302) (lf 122055857274902) (lf 106507)) (node (lf 1062952877965025420) (lf 1008922871206674472) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 121510330785989) (lf 116556688998484) (lf 121510330785989) (lf 121510330785989)) (node (lf 3293455) (lf 138001058758704) (lf 3293455) (lf 3293455))) (node (node (lf 3422724115) (lf 1117009264881107028) (lf 936845484885409824) (lf 3422724115)) (node (lf 105015777091735) (lf 9150539918246993887276) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709958095064) (lf 136347898544234) (lf 123709958095064) (lf 123709958095064)) (node (lf 3350935) (lf 138003609223256) (lf 3350935) (lf 3350935))) (node (node (lf 85232590957989897477251082) (lf 85769020833820) (lf 936849889374634032) (lf 85232590957989897477251082)) (node (lf 106115490054320) (lf 1035927976699183158) (lf 106115490054320) (lf 106115490054320)) (node (lf 7315693613) (lf 1103473178103300116) (lf 7315693613) (lf 7315693613)) (node (lf 3162479) (lf 855758700689211400) (lf 3162479) (lf 3162479))) (node (node (lf 368681) (lf 1026906484061798428) (lf 972891874627551302) (lf 368681)) (node (lf 7181393995) (lf 8412670166292385923136) (lf 7181393995) (lf 7181393995)) (node (lf 16712130743) (lf 1130517866014703642) (lf 16712130743) (lf 16712130743)) (node (lf 94560953106439) (lf 999892585160196108) (lf 94560953106439) (lf 94560953106439)))))) (node (node (node (node (node (lf 90117) (lf 100059182333963) (lf 882806691430170636) (lf 90117)) (node (lf 827437) (lf 1035913684658733084) (lf 130856782774342) (lf 827437)) (node (lf 13826089098) (lf 1008911876090413120) (lf 13826089098) (lf 13826089098)) (node (lf 25233924214) (lf 134701314785312) (lf 25233924214) (lf 25233924214))) (node (node (lf 1269899) (lf 1116992772206690358) (lf 7969741119849947774998) (lf 1269899)) (node (lf 7449485359) (lf 116556688949288) (lf 7449485359) (lf 7449485359)) (node (lf 121510330671253) (lf 8486529211176512684116) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293461) (lf 1130517867491098672) (lf 3293461) (lf 3293461))) (node (node (lf 5570256915) (lf 123154362794070) (lf 114361557975072) (lf 5570256915)) (node (lf 105015642742935) (lf 94566456410156) (lf 105015642742935) (lf 105015642742935)) (node (lf 6913040483) (lf 1130484879457419272) (lf 6913040483) (lf 6913040483)) (node (lf 3522881) (lf 5460866824533992112136) (lf 3522881) (lf 3522881))) (node (node (lf 85772310036618) (lf 7379472334386467536924) (lf 855780690921766960) (lf 85772310036618)) (node (lf 13624713411) (lf 8486511180285328752694) (lf 13624713411) (lf 13624713411)) (node (lf 1957999) (lf 134702523645972) (lf 1957999) (lf 1957999)) (node (lf 3482023) (lf 7674728314962298044424) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1138823) (lf 126450682626055) (lf 7674521155976508391444) (lf 1138823)) (node (lf 819750800901554310) (lf 94566456066088) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436465223) (lf 1035933474525855808) (lf 5436465223) (lf 5436465223)) (node (lf 2056381) (lf 138002668584992) (lf 2056381) (lf 2056381))) (node (node (lf 647185) (lf 126452897726522) (lf 7674728322658879438870) (lf 647185)) (node (lf 16040583343) (lf 1117015860944044072) (lf 16040583343) (lf 16040583343)) (node (lf 53332287348809) (lf 123153758814294) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211553) (lf 16846143672) (lf 3211553) (lf 3211553))) (node (node (lf 14295408787) (lf 7114276875) (lf 7969759143044550311974) (lf 14295408787)) (node (lf 11585104751532957909018) (lf 1116987273641803820) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1892455) (lf 1130507969201946632) (lf 1892455) (lf 1892455)) (node (lf 3211601) (lf 999880490263674888) (lf 3211601) (lf 3211601))) (node (node (lf 990878240020267148) (lf 9150404801462079504412) (lf 1071961177267748926) (lf 990878240020267148)) (node (lf 125908377182341) (lf 1035933474257109050) (lf 125908377182341) (lf 125908377182341)) (node (lf 130857723101360) (lf 1103466581167652886) (lf 130857723101360) (lf 130857723101360)) (node (lf 3391869) (lf 666609712812425228) (lf 3391869) (lf 3391869)))) (node (node (node (lf 106501) (lf 900814492802809900) (lf 7674593213570546450452) (lf 106501)) (node (lf 90068884532267569981440010) (lf 123151745237032) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6510223377) (lf 1117002666804428872) (lf 6510223377) (lf 6510223377)) (node (lf 3219847) (lf 137999849930790) (lf 3219847) (lf 3219847))) (node (node (lf 1433735) (lf 1035933476472012864) (lf 828753601236353050) (lf 1433735)) (node (lf 864788446912544912) (lf 9150404810258172526636) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1117015867454554312) (lf 125351439925338) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3244331) (lf 1103500669115629636) (lf 3244331) (lf 3244331))) (node (node (lf 819742003734659206) (lf 1117018059967332363) (lf 7969849215037097885734) (lf 819742003734659206)) (node (lf 34638576148511) (lf 8412580088802280210486) (lf 34638576148511) (lf 34638576148511)) (node (lf 1108016365720846502) (lf 1130484879725854732) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440987) (lf 882780298318970888) (lf 3440987) (lf 3440987))) (node (node (lf 14966579351) (lf 8412616103305648078876) (lf 122060287705176) (lf 14966579351)) (node (lf 98531217821735768159698950) (lf 136347495612474) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2007219) (lf 134700241305622) (lf 2007219) (lf 2007219)) (node (lf 109960223064075) (lf 7674521151578461880332) (lf 109960223064075) (lf 109960223064075)))) (node (node (node (lf 1122439) (lf 100059450884107) (lf 6272586621870053474326) (lf 1122439)) (node (lf 7315234829) (lf 954873077803057192) (lf 7315234829) (lf 7315234829)) (node (lf 14295916691) (lf 1117002667207360584) (lf 14295916691) (lf 14295916691)) (node (lf 3293449) (lf 134701583482922) (lf 3293449) (lf 3293449))) (node (node (lf 5436219409) (lf 109960491778120) (lf 792724797103849504) (lf 5436219409)) (node (lf 34638307680279) (lf 8265042159511796252716) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332287299617) (lf 1117015860944126048) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408183) (lf 1130522267282505802) (lf 3408183) (lf 3408183))) (node (node (lf 118759605043336) (lf 774704900767809564) (lf 7969786166841337839658) (lf 118759605043336)) (node (lf 35738356162593) (lf 8486457137089800208438) (lf 35738356162593) (lf 35738356162593)) (node (lf 58830516477995) (lf 1130514566540247052) (lf 58830516477995) (lf 58830516477995)) (node (lf 3359079) (lf 7453277314084833198088) (lf 3359079) (lf 3359079))) (node (node (lf 6644097059) (lf 1116978477548617756) (lf 972885277557702724) (lf 6644097059)) (node (lf 114912455598217) (lf 126452293746746) (lf 114912455598217) (lf 114912455598217)) (node (lf 8523817079) (lf 1130496975293464602) (lf 8523817079) (lf 8523817079)) (node (lf 85771235803164) (lf 76970511826956) (lf 85771235803164) (lf 85771235803164))))) (node (node (node (node (lf 155659) (lf 105562176487464) (lf 7231979437793722482700) (lf 155659)) (node (lf 30239321546787) (lf 819749693805658152) (lf 8781623070961850581072) (lf 30239321546787)) (node (lf 7315529803) (lf 105561572687936) (lf 7315529803) (lf 7315529803)) (node (lf 16712130745) (lf 138000520839200) (lf 16712130745) (lf 16712130745))) (node (node (lf 24740957921293) (lf 109960223064122) (lf 7231916392896497319958) (lf 24740957921293)) (node (lf 4228243495) (lf 126450683002920) (lf 4228243495) (lf 4228243495)) (node (lf 9003002017000365523092) (lf 1035944469642133588) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3277079) (lf 134702926594110) (lf 3277079) (lf 3277079))) (node (node (lf 12013723795) (lf 9060565078) (lf 936856480001851424) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 94565114265644) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6913024067) (lf 1130488177992351752) (lf 6913024067) (lf 6913024067)) (node (lf 3227975) (lf 7231754255613330292744) (lf 3227975) (lf 3227975))) (node (node (lf 18143888236557) (lf 774704904928591900) (lf 999906881227489328) (lf 18143888236557)) (node (lf 15235375299) (lf 1026920777712959542) (lf 15235375299) (lf 15235375299)) (node (lf 69826438291535) (lf 1103489670777962516) (lf 69826438291535) (lf 69826438291535)) (node (lf 3506547) (lf 909801896486158344) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1204363) (lf 9329000488) (lf 7231817312605183361044) (lf 1204363)) (node (lf 3288670247) (lf 954863182198259752) (lf 3288670247) (lf 3288670247)) (node (lf 7449731143) (lf 105561572851776) (lf 7449731143) (lf 7449731143)) (node (lf 1941725) (lf 134706147213344) (lf 1941725) (lf 1941725))) (node (node (lf 647199) (lf 7114014731) (lf 122055857586198) (lf 647199)) (node (lf 35737416605737) (lf 1117018059967332392) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526963769429) (lf 125352782102614) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326241) (lf 138001460543550) (lf 3326241) (lf 3326241))) (node (node (lf 1237015) (lf 136348770959450) (lf 7453277330577507614758) (lf 1237015)) (node (lf 12953559197) (lf 900819985864540214) (lf 12953559197) (lf 12953559197)) (node (lf 65428391780423) (lf 137997836664840) (lf 65428391780423) (lf 65428391780423)) (node (lf 3391829) (lf 6124994647185017716744) (lf 3391829) (lf 3391829))) (node (node (lf 990895282651824268) (lf 85767947239452) (lf 972885284000301124) (lf 990895282651824268)) (node (lf 8412670170696942895236) (lf 954873077803057210) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 974899) (lf 1103473178237517846) (lf 974899) (lf 974899)) (node (lf 3506557) (lf 828743704692031500) (lf 3506557) (lf 3506557)))) (node (node (node (lf 9463472261) (lf 94564040146955) (lf 882806691967041556) (lf 9463472261)) (node (lf 95669055742090) (lf 136347495383080) (lf 95669055742090) (lf 95669055742090)) (node (lf 15101206735) (lf 109959619231816) (lf 15101206735) (lf 15101206735)) (node (lf 3285391) (lf 1130517866820010022) (lf 3285391) (lf 3285391))) (node (node (lf 1695919) (lf 1116998269764829248) (lf 7010528444612839030810) (lf 1695919)) (node (lf 417827) (lf 1026915279751823404) (lf 417827) (lf 417827)) (node (lf 1558312547386998810) (lf 1117019159478976602) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3391789) (lf 1130534361507938372) (lf 3391789) (lf 3391789))) (node (node (lf 12416376969) (lf 125352782102539) (lf 7969876236634862157862) (lf 12416376969)) (node (lf 96111964126363120197550110) (lf 7822320307239519846454) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 2040039) (lf 1130488178260787212) (lf 2040039) (lf 2040039)) (node (lf 3318163) (lf 7231871349203642138632) (lf 3318163) (lf 3318163))) (node (node (lf 53330676293661) (lf 900805695837372444) (lf 7674728344649111994430) (lf 53330676293661)) (node (lf 40136939708425) (lf 7114276922) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023603) (lf 1130517865746268182) (lf 2023603) (lf 2023603)) (node (lf 126452897726475) (lf 828747003226963980) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 9740061023700435124228) (lf 900819990092513334) (lf 7674539171474529533974) (lf 9740061023700435124228)) (node (lf 103915728511117) (lf 1026930672914726952) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933972254741) (lf 116555346788436) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244301) (lf 1130517867088445482) (lf 3244301) (lf 3244301))) (node (node (lf 11879456905) (lf 116554004594699) (lf 91264163037216) (lf 11879456905)) (node (lf 65425170161687) (lf 900814491930394668) (lf 65425170161687) (lf 65425170161687)) (node (lf 1585320401054597152) (lf 9150621013826612281444) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3391803) (lf 1103500669920936016) (lf 3391803) (lf 3391803))) (node (node (lf 50029725442067) (lf 900805692213231644) (lf 122058140106794) (lf 50029725442067)) (node (lf 106115691421881) (lf 1008906378532274230) (lf 106115691421881) (lf 106115691421881)) (node (lf 109412288167125515646877738) (lf 138003608600588) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3539303) (lf 882806691161735176) (lf 3539303) (lf 3539303))) (node (node (lf 12013854883) (lf 1035913683048022044) (lf 7969930296323065118788) (lf 12013854883)) (node (lf 14564335817) (lf 7822320312737077985344) (lf 14564335817) (lf 14564335817)) (node (lf 8523800679) (lf 1103486372645683226) (lf 8523800679) (lf 8523800679)) (node (lf 85769020735499) (lf 7010510422517748121612) (lf 85769020735499) (lf 85769020735499))))) (node (node (node (node (lf 548883) (lf 116553870016523) (lf 7674728317161321299980) (lf 548883)) (node (lf 56628540137507) (lf 954857684640038952) (lf 56628540137507) (lf 56628540137507)) (node (lf 7315480589) (lf 1116998268757950528) (lf 7315480589) (lf 7315480589)) (node (lf 1040507) (lf 138001460477984) (lf 1040507) (lf 1040507))) (node (node (lf 95118293049477) (lf 116553870163979) (lf 999895884366217238) (lf 95118293049477)) (node (lf 11879702695) (lf 125351037190184) (lf 11879702695) (lf 11879702695)) (node (lf 47834326425623) (lf 116556689129556) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195163) (lf 16845832262) (lf 3195163) (lf 3195163))) (node (node (lf 7748434236364146507923) (lf 9060728918) (lf 114354578571296) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 9150593961442522431532) (lf 12953526455) (lf 12953526455)) (node (lf 15369789603) (lf 1130494775062216712) (lf 15369789603) (lf 15369789603)) (node (lf 3408201) (lf 5682263782215928414216) (lf 3408201) (lf 3408201))) (node (node (lf 1279038238836817932) (lf 7084369465202851627036) (lf 1071953475719970864) (lf 1279038238836817932)) (node (lf 6778560579) (lf 1035927978309894198) (lf 6778560579) (lf 6778560579)) (node (lf 13503584176538181550126) (lf 1103492969312894996) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3424633) (lf 7969930263337716285448) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1597603) (lf 9060728872) (lf 101165002129428) (lf 1597603)) (node (lf 1400875) (lf 1026920777309929512) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 8412670170690432434248) (lf 14966972619) (lf 14966972619)) (node (lf 69826975227967) (lf 1103478676869480486) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1187975) (lf 8456192011) (lf 747682203089240090) (lf 1187975)) (node (lf 11215908654132681310224) (lf 126452293746728) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 123709622493385) (lf 136347495776342) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162407) (lf 1103500668712976446) (lf 3162407) (lf 3162407))) (node (node (lf 10256632915856606773254) (lf 1026943869403299936) (lf 882806693175001126) (lf 10256632915856606773254)) (node (lf 35738356244535) (lf 1008906378532044854) (lf 35738356244535) (lf 35738356244535)) (node (lf 13208400242012121219142) (lf 1130517864806744072) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3539285) (lf 675614715594063880) (lf 3539285) (lf 3539285))) (node (node (lf 4228128799) (lf 864776896402423836) (lf 118759604551750) (lf 4228128799)) (node (lf 56629748359235) (lf 109958276907066) (lf 56629748359235) (lf 56629748359235)) (node (lf 811091) (lf 1103478675795738646) (lf 811091) (lf 811091)) (node (lf 3408255) (lf 7453151215494289850380) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13221601413) (lf 1035922481624170540) (lf 7969876226739257507860) (lf 13221601413)) (node (lf 3288703019) (lf 105558888153128) (lf 3288703019) (lf 3288703019)) (node (lf 1008921229322158224) (lf 8486529204579442917448) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3449251) (lf 138003608813606) (lf 3449251) (lf 3449251))) (node (node (lf 2214731789) (lf 109960223178824) (lf 909828290133966874) (lf 2214731789)) (node (lf 3959840787) (lf 94566456180780) (lf 3959840787) (lf 3959840787)) (node (lf 14832803997) (lf 136347898544218) (lf 14832803997) (lf 14832803997)) (node (lf 3260721) (lf 134704670638150) (lf 3260721) (lf 3260721))) (node (node (lf 14563844233) (lf 136348502524010) (lf 972868784883286054) (lf 14563844233)) (node (lf 106115691372703) (lf 8486403093894271664182) (lf 106115691372703) (lf 106115691372703)) (node (lf 2040009) (lf 1130496974353940492) (lf 2040009) (lf 2040009)) (node (lf 3514795) (lf 7969741112153366380552) (lf 3514795) (lf 3514795))) (node (node (lf 10625756967207516225564) (lf 8486457122796149047324) (lf 972881979022819390) (lf 10625756967207516225564)) (node (lf 48933703852101) (lf 1035951066443415610) (lf 48933703852101) (lf 48933703852101)) (node (lf 1859795) (lf 138003608682518) (lf 1859795) (lf 1859795)) (node (lf 85771235426332) (lf 7453178237092054122508) (lf 85771235426332) (lf 85771235426332)))) (node (node (node (lf 13490069641) (lf 100064886964278) (lf 82468069965846) (lf 13490069641)) (node (lf 1062946280693907596) (lf 109959619084328) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1531270608053633044) (lf 1035944469373599828) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211535) (lf 1103512761998884906) (lf 3211535) (lf 3211535))) (node (node (lf 1204243) (lf 1026937269984591883) (lf 972870983906312224) (lf 1204243)) (node (lf 11437512780695877238806) (lf 8412670155297269645356) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123710025179345) (lf 1117019159479009382) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522875) (lf 1103512764549021776) (lf 3522875) (lf 3522875))) (node (node (lf 50031738707987) (lf 1008892084880736284) (lf 882806693846089776) (lf 50031738707987)) (node (lf 106115624304824) (lf 100064014549046) (lf 106115624304824) (lf 106115624304824)) (node (lf 893035) (lf 1130488178797658132) (lf 893035) (lf 893035)) (node (lf 3457387) (lf 122058139828232) (lf 3457387) (lf 3457387))) (node (node (lf 1017911383730471075) (lf 1008892085552283676) (lf 972888576092618822) (lf 1017911383730471075)) (node (lf 1663051) (lf 9150485886046581620800) (lf 1663051) (lf 1663051)) (node (lf 7986798647) (lf 137999044624410) (lf 7986798647) (lf 7986798647)) (node (lf 85770967695388) (lf 765688907164893196) (lf 85770967695388) (lf 85770967695388))))) (node (node (node (node (lf 1138821) (lf 123154362794024) (lf 999910177346502668) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 1026915279751708712) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1495254454881517580) (lf 9150593972437638709312) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 1007725) (lf 16844898336) (lf 1007725) (lf 1007725))) (node (node (lf 774704907479523466) (lf 6040272907) (lf 936849887629803542) (lf 774704907479523466)) (node (lf 12819226795) (lf 8456454184) (lf 12819226795) (lf 12819226795)) (node (lf 1777753) (lf 7114276950) (lf 1777753) (lf 1777753)) (node (lf 3440925) (lf 114361558327376) (lf 3440925) (lf 3440925))) (node (node (lf 5704491029) (lf 126452897726554) (lf 122059749982240) (lf 5704491029)) (node (lf 136352328261814) (lf 1026915281496997932) (lf 136352328261814) (lf 136352328261814)) (node (lf 1603340847750594628) (lf 1130500272620437512) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3342667) (lf 7010429355525432049672) (lf 3342667) (lf 3342667))) (node (node (lf 103914386186381) (lf 819740900128636956) (lf 104465953243198) (lf 103914386186381)) (node (lf 6778691653) (lf 954868679756480570) (lf 6778691653) (lf 6778691653)) (node (lf 16040730801) (lf 1103500665894404116) (lf 16040730801) (lf 16040730801)) (node (lf 3539321) (lf 8781623031379431981064) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1409359877) (lf 94561892663307) (lf 936830091722489876) (lf 1409359877)) (node (lf 58827831861283) (lf 105557411708968) (lf 58827831861283) (lf 58827831861283)) (node (lf 1712209) (lf 1008916274136924232) (lf 1712209) (lf 1712209)) (node (lf 1720444884832075838) (lf 138001058676774) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1302667) (lf 105558888153099) (lf 84667093221402) (lf 1302667)) (node (lf 106114751766673) (lf 7379517379178834346028) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711885013) (lf 123152416637018) (lf 16711885013) (lf 16711885013)) (node (lf 3309863) (lf 134703328313412) (lf 3309863) (lf 3309863))) (node (node (lf 84023517546408279781031942) (lf 123153758814219) (lf 972878685722574886) (lf 84023517546408279781031942)) (node (lf 69823350956087) (lf 7379562420672666271798) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007335) (lf 138003608567816) (lf 15504007335) (lf 15504007335)) (node (lf 3490135) (lf 7231817306008113594376) (lf 3490135) (lf 3490135))) (node (node (lf 10671579287) (lf 864776898818342940) (lf 972888582535184458) (lf 10671579287)) (node (lf 56630687883331) (lf 116555346772026) (lf 56630687883331) (lf 56630687883331)) (node (lf 2023669) (lf 1103486372377247766) (lf 2023669) (lf 2023669)) (node (lf 3539327) (lf 8781316788803793485836) (lf 3539327) (lf 3539327)))) (node (node (node (lf 73735) (lf 94567060717612) (lf 122055723368468) (lf 73735)) (node (lf 7315234859) (lf 1035933474257109032) (lf 7315234859) (lf 7315234859)) (node (lf 6107619411) (lf 9150620998433449492552) (lf 6107619411) (lf 6107619411)) (node (lf 3178761) (lf 134702523826218) (lf 3178761) (lf 3178761))) (node (node (lf 3288473609) (lf 1008916276754251848) (lf 999903581216161818) (lf 3288473609)) (node (lf 417813) (lf 864785693569187884) (lf 417813) (lf 417813)) (node (lf 123160269275294) (lf 1026943868799320160) (lf 123160269275294) (lf 123160269275294)) (node (lf 3424565) (lf 138004682096710) (lf 3424565) (lf 3424565))) (node (node (lf 118757323341960) (lf 8456585227) (lf 999917875672842278) (lf 118757323341960)) (node (lf 105565935485086) (lf 954863182332723254) (lf 105565935485086) (lf 105565935485086)) (node (lf 59930564976683) (lf 1103489670241091596) (lf 59930564976683) (lf 59930564976683)) (node (lf 3424613) (lf 7969759126551875895304) (lf 3424613) (lf 3424613))) (node (node (lf 1335331) (lf 85767947468828) (lf 999913479236878398) (lf 1335331)) (node (lf 12101460473106039095364) (lf 125351439925306) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2040053) (lf 137999044313114) (lf 2040053) (lf 2040053)) (node (lf 900805696709787676) (lf 8781343810401557757964) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 221195) (lf 1026920777309929483) (lf 6494001593950499291158) (lf 221195)) (node (lf 1433647) (lf 1026937269984591912) (lf 1433647) (lf 1433647)) (node (lf 121510330785941) (lf 8412724220483030745172) (lf 121510330785941) (lf 121510330785941)) (node (lf 3326223) (lf 1130507971886301232) (lf 3326223) (lf 3326223))) (node (node (lf 5570207763) (lf 1117009265149542484) (lf 972874282441244704) (lf 5570207763)) (node (lf 135802505339063) (lf 1008900880974135340) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709958095056) (lf 16443179131) (lf 123709958095056) (lf 123709958095056)) (node (lf 3375425) (lf 1103512765085892696) (lf 3375425) (lf 3375425))) (node (node (lf 85232590957989897410068490) (lf 1116978477548240924) (lf 972878686393663536) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 100062672404534) (lf 1597507) (lf 1597507)) (node (lf 892973) (lf 1130494775867523092) (lf 892973) (lf 892973)) (node (lf 3211631) (lf 7674701293364533772296) (lf 3211631) (lf 3211631))) (node (node (lf 6778363945) (lf 9150611967044938924060) (lf 122059749982278) (lf 6778363945)) (node (lf 58829979639883) (lf 8486457142587358347328) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781943) (lf 1103500666297057306) (lf 16577781943) (lf 16577781943)) (node (lf 94567060045864) (lf 828759097855049740) (lf 94567060045864) (lf 94567060045864)))))) (node (node (node (node (node (lf 155653) (lf 9060171816) (lf 909828289194442764) (lf 155653)) (node (lf 827397) (lf 1116978477548781596) (lf 999913480042184778) (lf 827397)) (node (lf 13624688778) (lf 1026926274868330560) (lf 13624688778) (lf 13624688778)) (node (lf 206716307161176) (lf 137999849668640) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1400971) (lf 100064618856502) (lf 999890386807996438) (lf 1400971)) (node (lf 3154468903) (lf 6040502312) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834406084) (lf 1026937270387376212) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3162391) (lf 1103500667773452336) (lf 3162391) (lf 3162391))) (node (node (lf 10134659219) (lf 123151745466379) (lf 14899675168) (lf 10134659219)) (node (lf 135802505322647) (lf 1008900880974168108) (lf 135802505322647) (lf 135802505322647)) (node (lf 7181475939) (lf 1103464381204840456) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 5534653800828964536328) (lf 3547567) (lf 3547567))) (node (node (lf 86871821664394) (lf 7822194192156302082076) (lf 882802288686039088) (lf 86871821664394)) (node (lf 14161584323) (lf 1008906379203444790) (lf 14161584323) (lf 14161584323)) (node (lf 69826438324327) (lf 138001058529300) (lf 69826438324327) (lf 69826438324327)) (node (lf 3359091) (lf 7969876220142187741192) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1204359) (lf 126452897726504) (lf 6125012668180596998164) (lf 1204359)) (node (lf 1035923583015338118) (lf 100059450884136) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449747535) (lf 9150620994035402981440) (lf 7449747535) (lf 7449747535)) (node (lf 2007277) (lf 134704670638112) (lf 2007277) (lf 2007277))) (node (node (lf 253963) (lf 126453166161978) (lf 7969876227838769135638) (lf 253963)) (node (lf 8781505959783715651750) (lf 123153758814248) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526963769431) (lf 1035953265466703958) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244321) (lf 134706147819630) (lf 3244321) (lf 3244321))) (node (node (lf 14295474325) (lf 9329000538) (lf 828759099599880230) (lf 14295474325)) (node (lf 11585104751532957843482) (lf 94566456573996) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 61029808365639) (lf 1103489669972656136) (lf 61029808365639) (lf 61029808365639)) (node (lf 3244369) (lf 8781316786604770230280) (lf 3244369) (lf 3244369))) (node (node (lf 990895282651873428) (lf 819740902544556060) (lf 107764488126532) (lf 990895282651873428)) (node (lf 1026937276696404162) (lf 105560230330426) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1007735) (lf 1130488178931875862) (lf 1007735) (lf 1007735)) (node (lf 3416479) (lf 6124985642184786214924) (lf 3416479) (lf 3416479)))) (node (node (node (lf 172037) (lf 954857684640038923) (lf 999890386673778708) (lf 172037)) (node (lf 96218878664867) (lf 125351036928040) (lf 96218878664867) (lf 96218878664867)) (node (lf 12396644407632502259728) (lf 109959619199048) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3227907) (lf 1103492970520854566) (lf 3227907) (lf 3227907))) (node (node (lf 1695879) (lf 105560230330375) (lf 7969741122048971030554) (lf 1695879)) (node (lf 1466419) (lf 864785690750566444) (lf 1466419) (lf 1466419)) (node (lf 50033349713947) (lf 1117018059967332442) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260715) (lf 134705074176068) (lf 3260715) (lf 3260715))) (node (node (lf 10134659209) (lf 1117018061242564708) (lf 999903582021468198) (lf 10134659209)) (node (lf 69823216705591) (lf 8486367065097252634678) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892581) (lf 1103464381473275916) (lf 1892581) (lf 1892581)) (node (lf 3473755) (lf 74771488571400) (lf 3473755) (lf 3473755))) (node (node (lf 14966841503) (lf 8486403079600620503068) (lf 1071975470918910040) (lf 14966841503)) (node (lf 1646665) (lf 8456421434) (lf 1646665) (lf 1646665)) (node (lf 2056439) (lf 137998776188950) (lf 2056439) (lf 2056439)) (node (lf 116557292929035) (lf 6125012663782550487052) (lf 116557292929035) (lf 116557292929035)))) (node (node (node (lf 1237127) (lf 100064886734902) (lf 828747003898052630) (lf 1237127)) (node (lf 11068532859376786292748) (lf 109956934729768) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 116562394103954) (lf 1008922871206690900) (lf 116562394103954) (lf 116562394103954)) (node (lf 3326217) (lf 138000118366250) (lf 3326217) (lf 3326217))) (node (node (lf 9731940489) (lf 1117002667811340360) (lf 101166210138144) (lf 9731940489)) (node (lf 30239992635415) (lf 8412616112101741101100) (lf 30239992635415) (lf 30239992635415)) (node (lf 193520556769360) (lf 123153758896224) (lf 193520556769360) (lf 193520556769360)) (node (lf 3424567) (lf 138003609108554) (lf 3424567) (lf 3424567))) (node (node (lf 1269787) (lf 819740897712603164) (lf 855785095679164458) (lf 1269787)) (node (lf 175926223028272) (lf 954863183674900534) (lf 175926223028272) (lf 175926223028272)) (node (lf 109412288176133265261609034) (lf 1103496267310956556) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3408231) (lf 7674638242969750470664) (lf 3408231) (lf 3408231))) (node (node (lf 3422904355) (lf 85770363387932) (lf 122058944593988) (lf 3422904355)) (node (lf 14564270277) (lf 136347495776314) (lf 14564270277) (lf 14564270277)) (node (lf 8121147495) (lf 1130500273828397082) (lf 8121147495) (lf 8121147495)) (node (lf 85767946993675) (lf 936825693675978764) (lf 85767946993675) (lf 85767946993675))))) (node (node (node (node (lf 286731) (lf 105557411561483) (lf 855760899712466956) (lf 286731)) (node (lf 30239724216359) (lf 94561892663336) (lf 1071978771601277016) (lf 30239724216359)) (node (lf 5436432397) (lf 1026926274868363328) (lf 5436432397) (lf 5436432397)) (node (lf 16711884985) (lf 16443179040) (lf 16711884985) (lf 16711884985))) (node (node (lf 3020136461) (lf 109955995090955) (lf 792716002487304214) (lf 3020136461)) (node (lf 7449468967) (lf 7114244136) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834291348) (lf 9150621005030519259220) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3293463) (lf 138001461477438) (lf 3293463) (lf 3293463))) (node (node (lf 14161207443) (lf 7114244107) (lf 972885277557686304) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 1116987273641672748) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6913024035) (lf 134699301470216) (lf 6913024035) (lf 6913024035)) (node (lf 3260743) (lf 630578719320277000) (lf 3260743) (lf 3260743))) (node (node (lf 15944730714125) (lf 9150359765465805717532) (lf 936845484885590064) (lf 15944730714125)) (node (lf 1017928978064244931) (lf 1026920779055136822) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 69826438291503) (lf 1130511268542185492) (lf 69826438291503) (lf 69826438291503)) (node (lf 3252619) (lf 936823494653034504) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335435) (lf 136348502523944) (lf 693635711173345300) (lf 1335435)) (node (lf 2751782921) (lf 100061329932328) (lf 2751782921) (lf 2751782921)) (node (lf 14027448523) (lf 1116998269160849472) (lf 14027448523) (lf 14027448523)) (node (lf 1941693) (lf 138004682096672) (lf 1941693) (lf 1941693))) (node (node (lf 647215) (lf 9329000506) (lf 1071939182068809750) (lf 647215)) (node (lf 91880723694654925561987088) (lf 125352782102568) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526426865737) (lf 126450951569494) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178789) (lf 1130514569895690302) (lf 3178789) (lf 3178789))) (node (node (lf 47830836371475) (lf 9060728922) (lf 7674638259462424887334) (lf 47830836371475)) (node (lf 12684992669) (lf 954863182198292534) (lf 12684992669) (lf 12684992669)) (node (lf 65428391780391) (lf 1103492968507588616) (lf 65428391780391) (lf 65428391780391)) (node (lf 3424597) (lf 6493929528659879837704) (lf 3424597) (lf 3424597))) (node (node (lf 1302559) (lf 85769020981276) (lf 122058945527876) (lf 1302559)) (node (lf 1026937276495052932) (lf 109957203165242) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1007715) (lf 1130494776001740822) (lf 1007715) (lf 1007715)) (node (lf 3539325) (lf 7010429357724455305228) (lf 3539325) (lf 3539325)))) (node (node (node (lf 10000343173) (lf 94567328858156) (lf 936849887495585812) (lf 10000343173)) (node (lf 94569476931722) (lf 8456192040) (lf 94569476931722) (lf 94569476931722)) (node (lf 15101206729) (lf 8412724213885960978504) (lf 15101206729) (lf 15101206729)) (node (lf 3293443) (lf 1103500667102363686) (lf 3293443) (lf 3293443))) (node (node (lf 7600842271574581133446) (lf 105562176995392) (lf 7969759136447480545306) (lf 7600842271574581133446)) (node (lf 417811) (lf 1035922479140782124) (lf 417811) (lf 417811)) (node (lf 12765696388194831515674) (lf 126452293746778) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178801) (lf 138002265882694) (lf 3178801) (lf 3178801))) (node (node (lf 14563860617) (lf 126450951569419) (lf 999906880556400678) (lf 14563860617)) (node (lf 96114251527134608856825886) (lf 900819986804178998) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1892553) (lf 134699569905676) (lf 1892553) (lf 1892553)) (node (lf 3408225) (lf 747672309632122888) (lf 3408225) (lf 3408225))) (node (node (lf 53330676293649) (lf 954848888681562140) (lf 7969876249829001691198) (lf 53330676293649)) (node (lf 48933703852103) (lf 136347495645242) (lf 48933703852103) (lf 48933703852103)) (node (lf 2056419) (lf 1103500666028621846) (lf 2056419) (lf 2056419)) (node (lf 136348502523915) (lf 7010456379322219577356) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 9740205138888510980100) (lf 954863185621057590) (lf 7969687076654419230742) (lf 9740205138888510980100)) (node (lf 130304007577741) (lf 1035937872303685672) (lf 130304007577741) (lf 130304007577741)) (node (lf 1531272257522516036) (lf 1117009263874195540) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3260685) (lf 1103500667370799146) (lf 3260685) (lf 3260685))) (node (node (lf 14026940553) (lf 116554273030155) (lf 936839987327189024) (lf 14026940553)) (node (lf 65424633159703) (lf 954857684774584364) (lf 65424633159703) (lf 65424633159703)) (node (lf 1585320401054597152) (lf 1035953267077333092) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3440955) (lf 1130522267685158992) (lf 3440955) (lf 3440955))) (node (node (lf 50031738724379) (lf 954848888546983964) (lf 999903582289903658) (lf 50031738724379)) (node (lf 106115691389105) (lf 1026920777310191670) (lf 106115691389105) (lf 106115691389105)) (node (lf 109412288176132714901618730) (lf 1130534357749841932) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3359083) (lf 101164197134344) (lf 3359083) (lf 3359083))) (node (node (lf 15235080355) (lf 85769021243420) (lf 999913479639531588) (lf 15235080355)) (node (lf 14027399305) (lf 8265042170506912530496) (lf 14027399305) (lf 14027399305)) (node (lf 8523800663) (lf 1130507970409906202) (lf 8523800663) (lf 8523800663)) (node (lf 85771235967004) (lf 747674508655378444) (lf 85771235967004) (lf 85771235967004))))) (node (node (node (node (lf 548899) (lf 9060401192) (lf 7969876222341210996748) (lf 548899)) (node (lf 56628540203047) (lf 94563771711528) (lf 56628540203047) (lf 56628540203047)) (node (lf 7315529797) (lf 105561572720704) (lf 7315529797) (lf 7315529797)) (node (lf 1007723) (lf 134703328296992) (lf 1007723) (lf 1007723))) (node (node (lf 6346382602072256233604) (lf 9060401210) (lf 8781442895090918227990) (lf 6346382602072256233604)) (node (lf 12819243183) (lf 126450683035688) (lf 12819243183) (lf 12819243183)) (node (lf 65426780905495) (lf 1117009264277127252) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244315) (lf 134703731900490) (lf 3244315) (lf 3244315))) (node (node (lf 1220629) (lf 8456421387) (lf 118753161953312) (lf 1220629)) (node (lf 136902151184567) (lf 8486529189186280128556) (lf 136902151184567) (lf 136902151184567)) (node (lf 1876069) (lf 1103475376321282056) (lf 1876069) (lf 1876069)) (node (lf 3457353) (lf 666607513789169672) (lf 3457353) (lf 3457353))) (node (node (lf 1279039888305586188) (lf 7379517370382741323804) (lf 999917876343930928) (lf 1279039888305586188)) (node (lf 5704851525) (lf 1116992771199942710) (lf 5704851525) (lf 5704851525)) (node (lf 131407076245678) (lf 1130514567077117972) (lf 131407076245678) (lf 131407076245678)) (node (lf 3449251) (lf 999913475612999688) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7158066364012550996100) (lf 8456044555) (lf 855765297221861396) (lf 7158066364012550996100)) (node (lf 58827026571307) (lf 1035927976698888232) (lf 58827026571307) (lf 58827026571307)) (node (lf 16040714443) (lf 954873079279550536) (lf 16040714443) (lf 16040714443)) (node (lf 1720444884832141422) (lf 1130500274633703462) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1302673) (lf 900825487650652224) (lf 101165404782618) (lf 1302673)) (node (lf 106114751783085) (lf 136347495776296) (lf 106114751783085) (lf 106114751783085)) (node (lf 136904298930389) (lf 8456585302) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211559) (lf 1130522266477199422) (lf 3211559) (lf 3211559))) (node (node (lf 10256777031044682629126) (lf 1035951068658057312) (lf 101166210400294) (lf 10256777031044682629126)) (node (lf 35738356244527) (lf 1026920777309962294) (lf 35738356244527) (lf 35738356244527)) (node (lf 13208400242012121219110) (lf 1103500665089097736) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359063) (lf 7674521149379438624776) (lf 3359063) (lf 3359063))) (node (node (lf 2080595991) (lf 8412580074508629049372) (lf 14899675206) (lf 2080595991)) (node (lf 47834058006599) (lf 1117002666804314170) (lf 47834058006599) (lf 47834058006599)) (node (lf 811059) (lf 1130500273559961622) (lf 811059) (lf 811059)) (node (lf 3441023) (lf 7674512144379207122956) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13221666949) (lf 94567328989228) (lf 999906879348441108) (lf 13221666949)) (node (lf 26941055131661) (lf 105559156588584) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 1026930673317609544) (lf 1728595) (lf 1728595)) (node (lf 3482023) (lf 1103512761730449446) (lf 3482023) (lf 3482023))) (node (node (lf 3288473613) (lf 109960223211592) (lf 972878684917268506) (lf 3288473613)) (node (lf 12282388643) (lf 8265006130714777223212) (lf 12282388643) (lf 12282388643)) (node (lf 15034212558) (lf 8486529217773582450784) (lf 15034212558) (lf 15034212558)) (node (lf 3309873) (lf 16443490374) (lf 3309873) (lf 3309873))) (node (node (lf 14564139157) (lf 136347495776267) (lf 122056931328038) (lf 14564139157)) (node (lf 864796144030826654) (lf 900819988146356278) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 136354878750920) (lf 1130500272888872972) (lf 136354878750920) (lf 136354878750920)) (node (lf 3539297) (lf 999890385868472328) (lf 3539297) (lf 3539297))) (node (node (lf 87046201075363972919820304) (lf 954848890023739420) (lf 122058541940798) (lf 87046201075363972919820304)) (node (lf 44535120437257) (lf 123152416636986) (lf 44535120437257) (lf 44535120437257)) (node (lf 1859763) (lf 1103512760656707606) (lf 1859763) (lf 1859763)) (node (lf 774704907143184412) (lf 7674539165976971395084) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 900799099506311300) (lf 100064886997046) (lf 936831191234117654) (lf 900799099506311300)) (node (lf 8707709976289488486540) (lf 116554004594728) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1531272257522401300) (lf 116555346821204) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3244303) (lf 1130534359763107882) (lf 3244303) (lf 3244303))) (node (node (lf 1543675923) (lf 1035944471588290644) (lf 882802288551657504) (lf 1543675923)) (node (lf 101717107957927) (lf 8486457131592242069548) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709890961617) (lf 126452293779558) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244351) (lf 1130534362313244752) (lf 3244351) (lf 3244351))) (node (node (lf 85231410240267290920763402) (lf 1026906483658653724) (lf 101166881488944) (lf 85231410240267290920763402)) (node (lf 106115624304816) (lf 1008906378532306998) (lf 106115624304816) (lf 106115624304816)) (node (lf 7315742765) (lf 134700106776596) (lf 7315742765) (lf 7315742765)) (node (lf 3506539) (lf 1071957875511640072) (lf 3506539) (lf 3506539))) (node (node (lf 335907) (lf 9150593952646429409308) (lf 122059347279942) (lf 335907)) (node (lf 6107553867) (lf 900825487046672448) (lf 6107553867) (lf 6107553867)) (node (lf 7986667575) (lf 1130514567479771162) (lf 7986667575) (lf 7986667575)) (node (lf 85770362912779) (lf 7453250294686092181516) (lf 85770362912779) (lf 85770362912779))))) (node (node (node (node (lf 1204357) (lf 125351036780551) (lf 999913475881435148) (lf 1204357)) (node (lf 88859811120685952419553286) (lf 1035922479140667432) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1495254455284170764) (lf 8486529200181396406336) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 25502367852) (lf 134703730999328) (lf 25502367852) (lf 25502367852))) (node (node (lf 774704907278172292) (lf 9328869434) (lf 122058139942934) (lf 774704907278172292)) (node (lf 16040452267) (lf 1026943867054456872) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348821) (lf 136347495645270) (lf 53332287348821) (lf 53332287348821)) (node (lf 3490077) (lf 138002669437008) (lf 3490077) (lf 3490077))) (node (node (lf 5704425477) (lf 126450683035659) (lf 122060286918688) (lf 5704425477)) (node (lf 34638576115739) (lf 1035922479409578028) (lf 34638576115739) (lf 34638576115739)) (node (lf 15369789637) (lf 134702523547656) (lf 15369789637) (lf 15369789637)) (node (lf 3457357) (lf 7231790284410349322248) (lf 3457357) (lf 3457357))) (node (node (lf 121506572230797) (lf 8412535038512355262492) (lf 909831590682116158) (lf 121506572230797)) (node (lf 125908377182403) (lf 105558888153146) (lf 125908377182403) (lf 125908377182403)) (node (lf 1941713) (lf 138003608666132) (lf 1941713) (lf 1941713)) (node (lf 3187075) (lf 1071978766232567816) (lf 3187075) (lf 3187075)))) (node (node (node (lf 73733) (lf 94567328596012) (lf 972858889278324756) (lf 73733)) (node (lf 90067113590792198824411146) (lf 109955995090984) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465225) (lf 1026930672914841672) (lf 5436465225) (lf 5436465225)) (node (lf 3162371) (lf 1130507971215212582) (lf 3162371) (lf 3162371))) (node (node (lf 1433739) (lf 105559156588555) (lf 936833390257373210) (lf 1433739)) (node (lf 12953460909) (lf 8264961094718503436332) (lf 12953460909) (lf 12953460909)) (node (lf 15101272265) (lf 1117015860944044122) (lf 15101272265) (lf 15101272265)) (node (lf 3326247) (lf 138001863196740) (lf 3326247) (lf 3326247))) (node (node (lf 10671546515) (lf 1035953267681312868) (lf 122058140074022) (lf 10671546515)) (node (lf 69823350956079) (lf 7822284278442500816950) (lf 69823350956079) (lf 69823350956079)) (node (lf 16577847527) (lf 1103512759717183496) (lf 16577847527) (lf 16577847527)) (node (lf 3277145) (lf 7674539163777948139528) (lf 3277145) (lf 3277145))) (node (node (lf 12819095707) (lf 7822320292945868685340) (lf 972891881070067792) (lf 12819095707)) (node (lf 56630687948871) (lf 1117009263874179130) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056437) (lf 1130507970141470742) (lf 2056437) (lf 2056437)) (node (lf 9060024331) (lf 5682272791614206427148) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 188423) (lf 94566456066059) (lf 7969930269934786052116) (lf 188423)) (node (lf 3288702989) (lf 105560230330408) (lf 3288702989) (lf 3288702989)) (node (lf 5839151171) (lf 1035937873914544200) (lf 5839151171) (lf 5839151171)) (node (lf 3211529) (lf 138001058709546) (lf 3211529) (lf 3211529))) (node (node (lf 5435957257) (lf 1026930675263766600) (lf 936833390257684506) (lf 5435957257)) (node (lf 20669939732) (lf 9150449846254446313516) (lf 20669939732) (lf 20669939732)) (node (lf 123160269275294) (lf 1035951066711900256) (lf 123160269275294) (lf 123160269275294)) (node (lf 3506485) (lf 1103496271471706186) (lf 3506485) (lf 3506485))) (node (node (lf 118759605059732) (lf 136347898544135) (lf 8781623047872106397734) (lf 118759605059732)) (node (lf 864796144030826654) (lf 954863182601158710) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61030076801099) (lf 1130511268005314572) (lf 61030076801099) (lf 61030076801099)) (node (lf 3457381) (lf 828759097586614280) (lf 3457381) (lf 3457381))) (node (node (lf 319523) (lf 1008892084881113116) (lf 999917877283455038) (lf 319523)) (node (lf 12101460473106039078920) (lf 125352782102586) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2007269) (lf 1103473178505953306) (lf 2007269) (lf 2007269)) (node (lf 954848891969896476) (lf 101164465258508) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 352267) (lf 1035927978913873974) (lf 828753600967917590) (lf 352267)) (node (lf 3288719403) (lf 1035944469373550632) (lf 3288719403) (lf 3288719403)) (node (lf 117112149942421) (lf 1008922871877861460) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195157) (lf 134701986136112) (lf 3195157) (lf 3195157))) (node (node (lf 1812127763) (lf 116557293273172) (lf 107764488110112) (lf 1812127763)) (node (lf 101717107859607) (lf 1026915279752052780) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709958062288) (lf 1103458883646619656) (lf 123709958062288) (lf 123709958062288)) (node (lf 3408193) (lf 1130534362850115672) (lf 3408193) (lf 3408193))) (node (node (lf 711654513434574986) (lf 85770363011100) (lf 122058140155952) (lf 711654513434574986)) (node (lf 4765294659) (lf 1116992771199811638) (lf 4765294659) (lf 4765294659)) (node (lf 1941733) (lf 1103475377126588436) (lf 1941733) (lf 1941733)) (node (lf 3244399) (lf 7969849198544423469064) (lf 3244399) (lf 3244399))) (node (node (lf 335877) (lf 1026906485403975708) (lf 1071971067906097222) (lf 335877)) (node (lf 58829979607107) (lf 954868681233039424) (lf 58829979607107) (lf 58829979607107)) (node (lf 136356019617974) (lf 1130522264061280282) (lf 136356019617974) (lf 136356019617974)) (node (lf 94560953106443) (lf 792710504929165324) (lf 94560953106443) (lf 94560953106443)))))) (node (node (node (node (node (lf 286725) (lf 3892641803) (lf 936849886958714892) (lf 286725)) (node (lf 10773348923201055637508) (lf 85770363551772) (lf 999917878088761418) (lf 10773348923201055637508)) (node (lf 113263322349706) (lf 105560230510656) (lf 113263322349706) (lf 113263322349706)) (node (lf 25233924184) (lf 134701583253536) (lf 25233924184) (lf 25233924184))) (node (node (lf 1663115) (lf 100064014286859) (lf 828755799991205910) (lf 1663115)) (node (lf 4228243499) (lf 123151745466408) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406036) (lf 9150611997831264501844) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3211543) (lf 138003608895536) (lf 3211543) (lf 3211543))) (node (node (lf 10403094675) (lf 125353386082390) (lf 122058541875232) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 1026915279752085548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6778806339) (lf 1130485978969063432) (lf 6778806339) (lf 6778806339)) (node (lf 3162439) (lf 5682227753418909384712) (lf 3162439) (lf 3162439))) (node (node (lf 1286173) (lf 774704903586414620) (lf 7674728336952530599984) (lf 1286173)) (node (lf 15235326147) (lf 9150593966940080570422) (lf 15235326147) (lf 15235326147)) (node (lf 61030076833871) (lf 1103486372243030036) (lf 61030076833871) (lf 61030076833871)) (node (lf 3391859) (lf 999906878543134728) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1335431) (lf 126450682626059) (lf 828747003763834900) (lf 1335431)) (node (lf 1035927981061849222) (lf 864791188308672552) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302214727) (lf 1035933475868033088) (lf 5302214727) (lf 5302214727)) (node (lf 2007261) (lf 16443490336) (lf 2007261) (lf 2007261))) (node (node (lf 385035) (lf 7114014727) (lf 936831191234428950) (lf 385035)) (node (lf 1450033) (lf 1035953265466703912) (lf 1450033) (lf 1450033)) (node (lf 66526426882121) (lf 125351439925334) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277089) (lf 138004682702958) (lf 3277089) (lf 3277089))) (node (node (lf 14295408773) (lf 136348502523994) (lf 7231916401692590342182) (lf 14295408773)) (node (lf 11585104749883086422042) (lf 1116987274044571692) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 61029808365607) (lf 1130511267736879112) (lf 61029808365607) (lf 61029808365607)) (node (lf 3342673) (lf 5682272789415183171592) (lf 3342673) (lf 3342673))) (node (node (lf 990895282651873420) (lf 864776894657544220) (lf 909834889216999492) (lf 990895282651873420)) (node (lf 954873085387358340) (lf 1116998268757737530) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 974947) (lf 134700240994326) (lf 974947) (lf 974947)) (node (lf 3441021) (lf 6272559594774731063308) (lf 3441021) (lf 3441021)))) (node (node (node (lf 4630683653) (lf 954857688331354156) (lf 7969759133148945661972) (lf 4630683653)) (node (lf 783720904639398026) (lf 126450682773544) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123709085573321) (lf 109958277054536) (lf 123709085573321) (lf 123709085573321)) (node (lf 3252619) (lf 1130514568285077542) (lf 3252619) (lf 3252619))) (node (node (lf 1433759) (lf 105562176831552) (lf 999890387076431898) (lf 1433759)) (node (lf 450611) (lf 94563771826220) (lf 450611) (lf 450611)) (node (lf 1558312547387064394) (lf 125352782102618) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3309867) (lf 138003609059396) (lf 3309867) (lf 3309867))) (node (node (lf 12416376981) (lf 125352782102535) (lf 882796791127900198) (lf 12416376981)) (node (lf 69823216672815) (lf 864791191127326774) (lf 69823216672815) (lf 69823216672815)) (node (lf 16711999717) (lf 1130485979237498892) (lf 16711999717) (lf 16711999717)) (node (lf 3490139) (lf 936823494652723208) (lf 3490139) (lf 3490139))) (node (node (lf 999903581552459926) (lf 900805694495195164) (lf 130856783380590) (lf 999903581552459926)) (node (lf 44535120453701) (lf 125351037190202) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023651) (lf 1130514567211335702) (lf 2023651) (lf 2023651)) (node (lf 9060401163) (lf 6272586616372495335436) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 1368199) (lf 864791193073483830) (lf 7010456384819777716246) (lf 1368199)) (node (lf 103915728511147) (lf 109957203165224) (lf 103915728511147) (lf 103915728511147)) (node (lf 1744981) (lf 1026937269984608340) (lf 1744981) (lf 1744981)) (node (lf 3178765) (lf 1130514568553513002) (lf 3178765) (lf 3178765))) (node (node (lf 11879456909) (lf 109960223506504) (lf 855775192826560544) (lf 11879456909)) (node (lf 34638307581975) (lf 900814490588217388) (lf 34638307581975) (lf 34638307581975)) (node (lf 193520556769312) (lf 1117015861346893920) (lf 193520556769312) (lf 193520556769312)) (node (lf 3522871) (lf 1103512764146368586) (lf 3522871) (lf 3522871))) (node (node (lf 50029859676187) (lf 85765799608348) (lf 909828291207708714) (lf 50029859676187)) (node (lf 175926223028256) (lf 9150539923744552026166) (lf 175926223028256) (lf 175926223028256)) (node (lf 109412288176133265261609002) (lf 1130517865075179532) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3424615) (lf 7969786148149640167432) (lf 3424615) (lf 3424615))) (node (node (lf 6644129827) (lf 1008892084881145884) (lf 1071964470836248644) (lf 6644129827)) (node (lf 119310502109321) (lf 8456585274) (lf 119310502109321) (lf 119310502109321)) (node (lf 8121147479) (lf 134702523695130) (lf 8121147479) (lf 8121147479)) (node (lf 85771235835932) (lf 972854491231813644) (lf 85771235835932) (lf 85771235835932))))) (node (node (node (node (lf 548875) (lf 109960223064104) (lf 7453340366678639755276) (lf 548875)) (node (lf 56628003282983) (lf 864785690750451752) (lf 56628003282983) (lf 56628003282983)) (node (lf 7315480645) (lf 1035933474257322048) (lf 7315480645) (lf 7315480645)) (node (lf 1121531563521802424) (lf 16845832224) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 80999653353768227677749252) (lf 109960491499578) (lf 7674638250666331865110) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 136347495612456) (lf 7449600047) (lf 7449600047)) (node (lf 48934106587159) (lf 1035944470984310868) (lf 48934106587159) (lf 48934106587159)) (node (lf 3326231) (lf 134703329247300) (lf 3326231) (lf 3326231))) (node (node (lf 12013756563) (lf 9329000534) (lf 122058944577568) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 8412724198492798189612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15504023779) (lf 137997836353544) (lf 15504023779) (lf 15504023779)) (node (lf 3293511) (lf 7674476113383164837896) (lf 3293511) (lf 3293511))) (node (node (lf 18143888187405) (lf 774704906270769180) (lf 972874282441424944) (lf 18143888187405)) (node (lf 1613893) (lf 1035927976967716918) (lf 1613893) (lf 1613893)) (node (lf 13503516619794991923246) (lf 134700107087892) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3375481) (lf 972852292208869384) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1335443) (lf 136347495235595) (lf 7674539170375017906196) (lf 1335443)) (node (lf 26940786663433) (lf 100061598367784) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966989007) (lf 954873077937373256) (lf 14966989007) (lf 14966989007)) (node (lf 1810621) (lf 1103475378334548006) (lf 1810621) (lf 1810621))) (node (node (lf 81605370723245044590002182) (lf 136347495383051) (lf 7969930271034297679894) (lf 81605370723245044590002182)) (node (lf 11215841098488869093392) (lf 126450951569448) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526963769417) (lf 1117019159478976598) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195173) (lf 1103496270666399806) (lf 3195173) (lf 3195173))) (node (node (lf 47832446984211) (lf 8456454155) (lf 7969786164642314584102) (lf 47832446984211)) (node (lf 105565801250972) (lf 100061329965110) (lf 105565801250972) (lf 105565801250972)) (node (lf 61029808136231) (lf 1130514566271811592) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473749) (lf 828744803935240200) (lf 3473749) (lf 3473749))) (node (node (lf 2214846491) (lf 1116978477548388380) (lf 1071964475802632260) (lf 2214846491)) (node (lf 1026937276696404100) (lf 1026930672914726970) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1007699) (lf 1103475377260806166) (lf 1007699) (lf 1007699)) (node (lf 3359103) (lf 7231790286609372577804) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221568645) (lf 1008900883591462956) (lf 882786895523250196) (lf 13221568645)) (node (lf 95668988559498) (lf 900825483422728232) (lf 95668988559498) (lf 95668988559498)) (node (lf 123709085524113) (lf 9150593976835685220424) (lf 123709085524113) (lf 123709085524113)) (node (lf 3318163) (lf 1130522264866586662) (lf 3318163) (lf 3318163))) (node (node (lf 1187857) (lf 105561572507659) (lf 999892586099720218) (lf 1187857)) (node (lf 3959873587) (lf 94565114003500) (lf 3959873587) (lf 3959873587)) (node (lf 15101305045) (lf 136347495776346) (lf 15101305045) (lf 15101305045)) (node (lf 3211569) (lf 134704133701702) (lf 3211569) (lf 3211569))) (node (node (lf 14564139159) (lf 1117019160485757030) (lf 909818389160575014) (lf 14564139159)) (node (lf 96114251522628260181950494) (lf 8265042165009354391606) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 2040037) (lf 137998104789004) (lf 2040037) (lf 2040037)) (node (lf 3440993) (lf 7453232278088559411208) (lf 3440993) (lf 3440993))) (node (node (lf 10625612834976808796176) (lf 954848888949997596) (lf 8781532989073698357310) (lf 10625612834976808796176)) (node (lf 44535120453641) (lf 8456454202) (lf 44535120453641) (lf 44535120453641)) (node (lf 2056403) (lf 1130522263792844822) (lf 2056403) (lf 2056403)) (node (lf 9060728843) (lf 7231817308207136849932) (lf 9060728843) (lf 9060728843)))) (node (node (node (lf 79791760605864921497911300) (lf 954863185889493046) (lf 747680004065984534) (lf 79791760605864921497911300)) (node (lf 846773498580123788) (lf 109958276907048) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1531272257522515988) (lf 116556688965716) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3293453) (lf 1130522265135022122) (lf 3293453) (lf 3293453))) (node (node (lf 14027202705) (lf 1008922873824018516) (lf 972868784883023904) (lf 14027202705)) (node (lf 11437512784544503578662) (lf 954857685043019820) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025212121) (lf 1117018059967381604) (lf 123710025212121) (lf 123710025212121)) (node (lf 3473723) (lf 134705074274384) (lf 3473723) (lf 3473723))) (node (node (lf 50029859659795) (lf 85767678656540) (lf 936842186350706730) (lf 50029859659795)) (node (lf 106115557171377) (lf 100062672371766) (lf 106115557171377) (lf 106115557171377)) (node (lf 1941613) (lf 1103464382010146836) (lf 1941613) (lf 1941613)) (node (lf 3391851) (lf 936849886690279432) (lf 3391851) (lf 3391851))) (node (node (lf 12013887651) (lf 1116978477548650524) (lf 999917877686108228) (lf 12013887651)) (node (lf 14564270217) (lf 8412616123096857378880) (lf 14564270217) (lf 14564270217)) (node (lf 8523800631) (lf 1103489671180615706) (lf 8523800631) (lf 8523800631)) (node (lf 1116978478555529244) (lf 7674593209172499939340) (lf 1116978478555529244) (lf 1116978478555529244))))) (node (node (node (node (lf 77978150488493595035746308) (lf 5771689995) (lf 936825693676290060) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 94564040146984) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436383245) (lf 8412724209487914467392) (lf 5436383245) (lf 5436383245)) (node (lf 1007707) (lf 138001863180320) (lf 1007707) (lf 1007707))) (node (node (lf 702640716170477700) (lf 5771837451) (lf 882806692101259286) (lf 702640716170477700)) (node (lf 16040468655) (lf 7114276904) (lf 16040468655) (lf 16040468655)) (node (lf 12618104419557713788998) (lf 123151745499222) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3375389) (lf 138002266783818) (lf 3375389) (lf 3375389))) (node (node (lf 1946329107) (lf 123151745499147) (lf 14898741280) (lf 1946329107)) (node (lf 16711622839) (lf 1026915280154820652) (lf 16711622839) (lf 16711622839)) (node (lf 7315693667) (lf 1130496974085505032) (lf 7315693667) (lf 7315693667)) (node (lf 3490121) (lf 6124985639985762959368) (lf 3490121) (lf 3490121))) (node (node (lf 86322065875085) (lf 7822239228152575868956) (lf 8781623053369664536624) (lf 86322065875085)) (node (lf 6778593349) (lf 100064014712886) (lf 6778593349) (lf 6778593349)) (node (lf 1958097) (lf 1103496267847827476) (lf 1958097) (lf 1958097)) (node (lf 3473785) (lf 8781587002582412951560) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1089541) (lf 819749693805658123) (lf 882786895388737556) (lf 1089541)) (node (lf 58827831877675) (lf 100062672109608) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040845519) (lf 9150539933640156676168) (lf 16040845519) (lf 16040845519)) (node (lf 14093884496544902529086) (lf 134702523793446) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1433745) (lf 954868683179196480) (lf 855768595756744730) (lf 1433745)) (node (lf 11879702701) (lf 8456585256) (lf 11879702701) (lf 11879702701)) (node (lf 15101272277) (lf 136347898544214) (lf 15101272277) (lf 15101272277)) (node (lf 3227943) (lf 138003609010238) (lf 3227943) (lf 3227943))) (node (node (lf 10256777044238822162438) (lf 123152416636939) (lf 909828290939273254) (lf 10256777044238822162438)) (node (lf 35738356244511) (lf 1035927976698921014) (lf 35738356244511) (lf 35738356244511)) (node (lf 13208400242012120989734) (lf 1130522262853320712) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3408215) (lf 999881589775319048) (lf 3408215) (lf 3408215))) (node (node (lf 4228112411) (lf 8486367050803601473564) (lf 130854232637510) (lf 4228112411)) (node (lf 56630151028807) (lf 109959619084346) (lf 56630151028807) (lf 56630151028807)) (node (lf 679987) (lf 134702523662358) (lf 679987) (lf 679987)) (node (lf 3473791) (lf 7969660049559096819724) (lf 3473791) (lf 3473791)))) (node (node (node (lf 882786900221427845) (lf 1116987274648551468) (lf 936830091722801172) (lf 882786900221427845)) (node (lf 59926672416811) (lf 1008911876090232872) (lf 59926672416811) (lf 59926672416811)) (node (lf 5839167571) (lf 9150611991234194735176) (lf 5839167571) (lf 5839167571)) (node (lf 3547567) (lf 1130534359494672422) (lf 3547567) (lf 3547567))) (node (node (lf 5435957261) (lf 109957203165195) (lf 122058139975706) (lf 5435957261)) (node (lf 12282388627) (lf 8412580083304722071596) (lf 12282388627) (lf 12282388627)) (node (lf 123160269275294) (lf 1026943867457142880) (lf 123160269275294) (lf 123160269275294)) (node (lf 3375413) (lf 16846143558) (lf 3375413) (lf 3375413))) (node (node (lf 14564139145) (lf 136348770959466) (lf 1071947978161831974) (lf 14564139145)) (node (lf 105565935550638) (lf 9150485880549023481910) (lf 105565935550638) (lf 105565935550638)) (node (lf 61030211084363) (lf 134702523580428) (lf 61030211084363) (lf 61030211084363)) (node (lf 3375461) (lf 7231889363602151653384) (lf 3375461) (lf 3375461))) (node (node (lf 10625756967207516225552) (lf 9150539909450900865052) (lf 1071961172301365310) (lf 10625756967207516225552)) (node (lf 48933166948361) (lf 1117015860944044090) (lf 48933166948361) (lf 48933166948361)) (node (lf 1728691) (lf 1130534358420930582) (lf 1728691) (lf 1728691)) (node (lf 819740903416971292) (lf 7969687071156861091852) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 1138699) (lf 1008906381149601846) (lf 972859988789952534) (lf 1138699)) (node (lf 1062952877763674252) (lf 116554273030184) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119311307530437) (lf 1117009263874228308) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260687) (lf 134702523875376) (lf 3260687) (lf 3260687))) (node (node (lf 1812111379) (lf 116555346771979) (lf 96761721258016) (lf 1812111379)) (node (lf 105015777091751) (lf 954857686116761644) (lf 105015777091751) (lf 105015777091751)) (node (lf 1013431976714764496) (lf 1117019159881777254) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3277119) (lf 134705074339928) (lf 3277119) (lf 3277119))) (node (node (lf 85232590831888008332066826) (lf 1035913683047612444) (lf 909828291610361904) (lf 85232590831888008332066826)) (node (lf 106115624272048) (lf 1026920777310224438) (lf 106115624272048) (lf 106115624272048)) (node (lf 893029) (lf 137998641659924) (lf 893029) (lf 893029)) (node (lf 3539307) (lf 7231979435594699227144) (lf 3539307) (lf 3539307))) (node (node (lf 827427) (lf 8486529180390187106332) (lf 1071967769371164742) (lf 827427)) (node (lf 6107521091) (lf 8265096213702441074752) (lf 6107521091) (lf 6107521091)) (node (lf 16712130791) (lf 1103496268250480666) (lf 16712130791) (lf 16712130791)) (node (lf 85771236130844) (lf 7969759128750899150860) (lf 85771236130844) (lf 85771236130844))))) (node (node (node (node (lf 1335429) (lf 125353386082344) (lf 999917873928011788) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 94565113888808) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695823) (lf 1026926275271098432) (lf 1695823) (lf 1695823)) (node (lf 2056429) (lf 138002265882656) (lf 2056429) (lf 2056429))) (node (node (lf 253969) (lf 125351036928011) (lf 999903580947726358) (lf 253969)) (node (lf 12819226791) (lf 1035951066443415592) (lf 12819226791) (lf 12819226791)) (node (lf 48934106603593) (lf 1026943867054456918) (lf 48934106603593) (lf 48934106603593)) (node (lf 3522845) (lf 134704671424600) (lf 3522845) (lf 3522845))) (node (node (lf 10182981046450943836164) (lf 126453166162010) (lf 1071975465952673824) (lf 10182981046450943836164)) (node (lf 34638576050203) (lf 9150620983040286703660) (lf 34638576050203) (lf 34638576050203)) (node (lf 15906676933) (lf 138001058430984) (lf 15906676933) (lf 15906676933)) (node (lf 3490125) (lf 666607516339306504) (lf 3490125) (lf 3490125))) (node (node (lf 121506572181645) (lf 8486322014807327686684) (lf 972881985465417790) (lf 121506572181645)) (node (lf 125908377215173) (lf 105559156588602) (lf 125908377215173) (lf 125908377215173)) (node (lf 1941681) (lf 1103512760522489876) (lf 1941681) (lf 1941681)) (node (lf 3219847) (lf 5534689831825006821388) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 864785690750451723) (lf 828753600833699860) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 5771837480) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750412361) (lf 1035937872303800392) (lf 53331750412361) (lf 53331750412361)) (node (lf 3187075) (lf 1103489671985922086) (lf 3187075) (lf 3187075))) (node (node (lf 1695883) (lf 1026926277217255488) (lf 972862187813208090) (lf 1695883)) (node (lf 11879686289) (lf 8412535047308448284716) (lf 11879686289) (lf 11879686289)) (node (lf 16711950553) (lf 123153758814298) (lf 16711950553) (lf 16711950553)) (node (lf 3162411) (lf 1130514570298343492) (lf 3162411) (lf 3162411))) (node (node (lf 12282159251) (lf 125351439925259) (lf 1071957877524906022) (lf 12282159251)) (node (lf 69823350956063) (lf 864791189785149494) (lf 69823350956063) (lf 69823350956063)) (node (lf 16040911015) (lf 1130534357481406472) (lf 16040911015) (lf 16040911015)) (node (lf 3359067) (lf 747672307484590088) (lf 3359067) (lf 3359067))) (node (node (lf 14966579355) (lf 900805693153017884) (lf 122059750834256) (lf 14966579355)) (node (lf 98530627489893313900199942) (lf 116556688949306) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007267) (lf 1103489670912180246) (lf 2007267) (lf 2007267)) (node (lf 100064618266635) (lf 7231799293808627335180) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 319495) (lf 94567329153068) (lf 999917874464882708) (lf 319495)) (node (lf 7315267629) (lf 1116998268757737512) (lf 7315267629) (lf 7315267629)) (node (lf 5839151123) (lf 1117002666804592712) (lf 5839151123) (lf 5839151123)) (node (lf 3227913) (lf 1130507971483648042) (lf 3227913) (lf 3227913))) (node (node (lf 3288604689) (lf 1035937874518523976) (lf 1071941381092065306) (lf 3288604689)) (node (lf 1499191) (lf 7822320301741961707564) (lf 1499191) (lf 1499191)) (node (lf 14966964382) (lf 9150621011627589025888) (lf 14966964382) (lf 14966964382)) (node (lf 3522869) (lf 1130517869235929162) (lf 3522869) (lf 3522869))) (node (node (lf 972878684649324680) (lf 136348502573176) (lf 828759099868315690) (lf 972878684649324680)) (node (lf 105015575691422) (lf 8265096208204882935862) (lf 105015575691422) (lf 105015575691422)) (node (lf 61030076801067) (lf 134699570216972) (lf 61030076801067) (lf 61030076801067)) (node (lf 3506533) (lf 7231916385199915925512) (lf 3506533) (lf 3506533))) (node (node (lf 352291) (lf 1026906483659030556) (lf 909834881834991684) (lf 352291)) (node (lf 119311039013061) (lf 126450951569466) (lf 119311039013061) (lf 119311039013061)) (node (lf 2007253) (lf 1130494776270176282) (lf 2007253) (lf 2007253)) (node (lf 954848892238331932) (lf 855760899175350284) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 614411) (lf 100062672109579) (lf 747680006213517334) (lf 614411)) (node (lf 3288719399) (lf 116555346772008) (lf 3288719399) (lf 3288719399)) (node (lf 121510599237829) (lf 9150593983432754987092) (lf 121510599237829) (lf 121510599237829)) (node (lf 3227925) (lf 138000521019440) (lf 3227925) (lf 3227925))) (node (node (lf 5570224147) (lf 116556688949259) (lf 12348604448) (lf 5570224147)) (node (lf 135802102669479) (lf 94565114232876) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709823844560) (lf 1130480481410842632) (lf 123709823844560) (lf 123709823844560)) (node (lf 3440961) (lf 134706148130926) (lf 3440961) (lf 3440961))) (node (node (lf 711654513434574986) (lf 6715389547731715719196) (lf 1071957878195994672) (lf 711654513434574986)) (node (lf 5033730115) (lf 100064014581814) (lf 5033730115) (lf 5033730115)) (node (lf 1941677) (lf 1130496974890811412) (lf 1941677) (lf 1941677)) (node (lf 3285391) (lf 999903580008202248) (lf 3285391) (lf 3285391))) (node (node (lf 827433) (lf 1035913683316555804) (lf 122060286918726) (lf 827433)) (node (lf 99740291233317385788735498) (lf 9150539929242110165056) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2039929) (lf 138003608715290) (lf 2039929) (lf 2039929)) (node (lf 94567328481320) (lf 7674638245168773726220) (lf 94567328481320) (lf 94567328481320)))))))
set_option maxRecDepth 524288 in
private def p38469 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x774980808104760944311861f054e09c414d824f005e4bb4700807b262e4b6c98a531785364c04040824f004e4b0420f8b0301994c5613f805f015e4b1c33a83610c8e0d5c35b82df042d4c4e1b082df06ad4c460408096a5bf4b7c359530f836a04ca986c2ad24aa085a985c79d0d654c26311835f06b64c1e1898378a60b0a5458192d306b54c0e3cf8692a60308ec965829526022c0c1ad530184764b4c965c6230c3e09e2960c23b0c46187c05a80b706b60aec13c823b016a02dc1ad82bb1d120d8442b80b90162094431180e901ca100c77a8e2d06f234fc77492cb05ee016c03f8e5704fe08bc96052ff8866137a97ec79d0e0d4bee3cf8672847708ec75352f98c7e4bde35081d095d7188c57552f586b603341b0841f25e7073c05792c30d414bc60418180a57f4afc0c580811ad94bae311835706be0a541bc46598ba217140328067061a196211dd2eb04763a241b6835b25df02d4161423ba59e39d4129823aa5d3078497452ed837a4ad2975c23b259e39d414a82531d114ba602f822f25cf04cc10b92e58d161dfc35c52e3826601ac970c68525bf1e7432d52dd8d464b663cf867c84774b74753836d1d122c0c11d822b1cae4b6417b835ea5bb2c0c1ad92d984760a7c14a8e5704563a22969c36d1d4d4b3e04292cea523038477a5245810e49121acc64f0d7508ee5818a1f141a1ffc9678e75047208ec1ac92910ae214143fc87fd142e288c966833125a60d5c1ad82df053e0a5472b8e89042e1adc323867525b202bc96dc0df1c594b6630883fb0c76159496bc7b325ab1e943b752d39d4e0d8450f8a0d0ffe4b3c73a82390ff21ff450b92cd06da38b474480df258e107c1fd84031dd14b4635d80af0c9e19e2967c29b04954b3671692cb835a06bc0d88e011bae4b2604192c88ca7078410b43598ca619641ac52c982120612963c2ad258b02bc36692c38f3a19c2960c0e3055a1b3431f8671015e108c76d52bf830e06240c58da11ada4ace02880948cb30304061835e86b30d6432988570c220cc4959829f052a395c74486591442487c5114659845e34fc32c855100e94ace329835f160707147804857816a02dc1af43598ca60d6232ac0631605194e32992b30c1a3a9a329c5510caa2c9c59192b30c220cc457488571a7e28842a28b1f0a1217ac95f87670ca61ed431b52bf8a664afc29a485790ae1964581c62325811956959849b0c220cc495d86550bce2c0a960c07502ae02d4575c0b701d6216e1bc835a8cb3187c2e685bd009e148232ac3310c224acc24d92bb0aa22bac592885b0c3e18043c787970cb219543b187150a8a288c59085090a6614d495f8d3f258210ec1e385a31d9603ac0278074a583187c2e685bd07ba0e3c29052bf879e08bc77a85a11d114aee2f1929b0c6d4ace959854f16464acc2a88efd15d22c9c2a28b1f0bd6142495d87b50ca61d9c29983d1079a0f2469f8ef51d964af60279236a5772c9c30883310c6d4ae631b92b78f5e19643d0c7a10c394ace95c92b2a56b020c0c252b38662375c77e8611243e2c949598aeb0a922c8428485e50c061e3c32c87630a66124458152b39dfa129c581521f8bc6487a948c61106622c6c9488b190bc618dc3d786590f1e4ad495b92b325730be475352b79bae3bf476d849115f94ad658d85e309361812948d2b5097e4acc2e285bd25214ace959835916314ad626a8f0086b30d5c18c8ea686af0d640638356a5672afc58d83310c2217bc90f46e781920d6a32bc6570dcd4ac619192af8dd219643c7860283d707ac0f685d8a55b12ec2ed83190c1d4a6e94d87aea55704540ad52a98bc649e2938d2710dd14a9e3c892a58f4a1b62951c7910c094a863a7929f8ca61e4c300529d8f26194c37f8364a53719643c78604a53317c41dc8496a52f10ec2d152958bf24a4e2ed9291862e183a947c1c506b6032c26e527f8c3a13a493f87a2a51b17e42ed83150c1d1bee32c86faa517139c22b874f25131cb423752878bde18e2942c6fb25071ec4370528189ca1cac93fc7a50e9949f60e58366a4f704940d252798c2618e293bc6db06ce194c37f524785ba187492386daa4eb110427247898f1216e2396c7950e591cfe39f87b10d2d49ce3d8873ea4e31ec43c7526f8ca61b94178526d892e1ca439ac7b10e6949ae3ca86daa4d30b0415c80cc848f0a6c12352678c02499627292638f261e543a752618bde0cec177525f893e497622b846ca4b7007401883a6a4b3405412e9188a4af0abc92ac6b30f3a1b32929c0b50172135a928c1c309ad493e194863080030024002800108460f3424883bf026a4936386924b8efe1a2a924c0bf018a00d2923c7950f4d49162198406a48710dc066524180c648fe1f68074a47b018c0758074a477018c1f48074a473188427f44d989e218c2200c0870706100226ac4d90192135291bc06301da48d61f18074880310b420052338c3a0d943d187a50df948c630b83f90ae648be263922d8c3a1cfc915c7b10f4148a614e824aa44f07a412352258f221d663d28758a447185c1fc84cca443111c22780cca43f180c31b878f243b1ec43d7417f822205fa90dc4af0c0d48662f4860488c711842318034a42f186416783330641485630b845b098d484e2518441241d48469088b4d095e2daa908c4a5094e2d3a907c3b907b5) (ReplayFast.packedGroup 6 0x1fe61988611262a216c11d8283266a288c5068a17143e1ff43fc92392726162451085e30a9a151450d85710a0a2bac9e182c925614f0e0b8937b25894f066f185611be92bae50b8a0d0cb218842de86110b9e2bac03a804d009e122c1648a1308b248aa99ac2a710b6190c98a822b1c752bae05a8aea90b74c54153862305464cd442d53bf82e237fa99ad31526694ef613e827f1c614eee1c08016a773070417c835ea763041c9765315854e4c549a182a30662188c31093b5275e03240de81c50b2a4ec40d2812502aa13e49dc8a13144228642558ef8a7730544153934305464ebc0648595046214fc68953b78a7e16529d8c5830c224edc05a80bb27624ecc9dc93bb031614fc70253bb8a7e377a9dcc53f1aa14ece05a80bb25654ec604d93a5a74a4ec46a181891a954ec60c7818b1ae54e966bb8ddb031a353a98ac3310c4618842de85cf274a160c15193b12766055c0a88487276a4ebc05a81bd034a4d749dc931501aa037c6a7531584564b3c3fe8a13262a046c6bf53b98c224ede4c7921f13194ed618c831706ad4ece96793a527620a8c9d992ed263e4ebc9bd81c5276a08bc69d53b5838a4b3c98a8e70a66f4cdc2ca5315854609fc02f81e1262a107c2ca852324ae4d229d9d3a505464dec9d8827f0412017c967802b00624ecc06481c50b2a101c29181bd263e08ac7388a17143e4b141fd9360a76700c401593a505464dec9d8827f0412017c967835b06c208ac50b8a1f0ffa4b1c20f83fb0b2a101c29193611ccd4ec69d282a3035a4ebe1af831306b54eb621685a2a757387c0d88dc6a6ef4ddc6d281af1b514e9e0d68e09035e06c46f192c91b614e9611593a48c97192c9d353a9826603f407a8d72a74f017c33b86b9015e162c10f53a5847608242e685c50a8648e29d1c23f274302bc97d86c08d7f1e7435f538d84ba094c6a952978c3e4a5a323c1c509bd18fe02f8283015e19d432386b70ce218fc366938ca73f021414d824b049e09440ed9314a71b4e34329539d83c214bc10f539b815e4e669968652a72f1e3435b5395826636c29c9c54b24714e4635293818f1a197a9bac05f045e4dd29a1c23b0506190c9c5939126864e040e092c905f2377c1ab8e0506c206bc0a581471a2635ec02d818925e54e063219343272236b49c081b11c094d0e03b807b00fa377c71881bd26854e4606f8e04a703190c6d6805d04764e2c14180af0ce219d431f86470d421a24702938100ba04cc16f835706c2075c27084d51ca54e3e2b08e46a71b0b7c1ab836105654b3632392cca71710ac721538980ba02bc997813aa70303cc07e9380a70f137c729538581c602ba9c1c7b10dd14e069768ddea6ff03241af537d810e100a9bdc0df01b6343a953d2a70c054de60408098a6ef06c40da8ddaa6eb00ec03553739c8e14bc76646698f3e19a2962d2c5055d4dc616f8652a6df377c2978df2a45716e430e922b0f094db633886bf015e05c4121536ba56e18e29b4d2b725514d9e9ad935ca6cb1e7c360532da65a1ada9b1c05f26914d867238d2f2692036c92b535f80a602629aec081009602529adc6230c424d660a281a4a6af188c310804b009a06a2383c0390c9e01bc10c865b002a18fc38383c0a68f10b49a35321885210ac76646518e2202bc328867a8c9f1acc35d863f0c9e196c3879320a6ab19d40575353815e19c433a863f0c8e196c3859321a64201ba9a8c78d0e154d3e35d874b0e1d4d3602f80611c854d2e0ed824ea693078410c53478102100a9a2c6230ba21714186837906ad4d0e95a829b268300bc127533f80be085c32981db1cb24cf614d824ea65310ac73f52cd8d1204ca321c23b259a190c994533b81fa4caa99cc06b000a04ca99bc41f264d4b6e043842d0199190e96592cf053e019c17b835f044602ec06481ad038a00cc0ed840725b63a1c02e8e711dca094c3215329a6524cd60e28ea2a6674cbc057532ba65602ba998c78d0d114cbe344932d8f1a19d2995c64b0ced4ca614f862310b54c9e057867905621b5632786d4a64b37fc991c1b51ba54c8600483c0a63f01ec03e8de2a59b0a7c31192cd06b60d7c17b8378a63b1e74342531b80964c662a68074a60b017401e80d9260301ac973c0af25874b0c32d52cd853e4b340e280671d460bdc1114643851201f42148561047e1b043218673015e037c71452db838a07046e952cd8c46187c14f80811dfa09c496652d38c4602d442d52cd803e020430f85a301d20262960c2031551291e11b8a4d0b0a291a91cca1f1446161450e423b8c46187c11d9301010207cc14f930504e23bf60f4824e9d9707fc64f4ea7a5fa1a82581c36d05ee0d5a0f9d301258218842e785bd1cae07cc1168d3f1d4e018c025807507d20fbc0a5815107da38b47658edb1dfa12146eb8da11dea48e424884e308d631920f9d2cd03e50e3616f8361261907ce72b81dd00be4c0404092c104764b6c744829504d239d403e828503e62c0c1af835b05be0db410b86b70f1a196433a80cd083e02ba0f9ce5704764c0496d8e8904d239d414285cd0ba207cc71681dd01024b0406c80e11a7e3bd4025838d038206f46eb8e0101fa4b9c9698356a5cf017c16f92e6a62f1ae4325c64b0d1604ca1c6c063052a17442e785cd0b8a0d7c1ad80cd06da10b491b830d071a04fc92452db9cae)) (q (ReplayFast.packedGroup 6 0x2bc0eb843f09c9082636292c905a60b7c3088da906d203d44648ba5064e0c8c957828727d507f616986c500d24f2418b83132592216c5f38c2b19f20b240fe820905ba0454118815b06d2126c38186070e0a1e6a104c1fd0c22216c16986c500d24f245f3831318560c5c67c86fb05924b24311861f0dbe1b5c36d87050f621e543cd86e90dfe0c9c1b48233054e0aac30393d3093609d491c815a83fb184442d82d30d8a01a49e48be7062630ac18b8cf90df606cc06c8335259217442e293f706220824164895912b6016c04186230c3e07f40fa81f903fe4f4c67893f90f621ba43b18327046608fc13886c30d820a4c3c6879f0cbe19cc2a2806d015e089467a841f00660edc2f28407264214da9fcc6d70f1e0b7430381150936056a37dc2c9064608c437d53f785ee06f49d78231045a0a5471a53c9a59217442e2815927620c2a957c1b925520c8c77ec7b31bfb1e943754d7380b603640d881cf02664cc435246c58d8a35cc6fe8efd1a1537f642d82d30d8a35cc6fe8ddb1bca08bc6f48ddf062605540a382f71b4a37b49e48363180d3bf60a88de89bfb1b146b982d30ba217146fe8063009a03ac03a815102a6051418592af06a637fc223c62109aa137c22384fe9bfb342c6fe86c51ae605546f44dfd9bfa3bf41e88df2a55f0a54957835a9dfb3bf46fe53cf8d8e1d2c3374efd80b600f477e806d0cbe1e3439285a10b3237e47008425088a138c6ed53c99bfa12446f94efd81ba16846fc46c59bd20b4c6ed86c503664ddc17c8dec8d8b4fdc6f286230c4204540d28de905a60c4c9e493a501ce020416f93f91bda4f3c17e82931b4a3bf4161805d2752378c98f82510d160a1c0ef877f0d894f3e1698de90626216c6ef93cf045a052c68553f9a7ee37943118621022a06946f482d306264f249d280e705be0bdc17c82951bbe3694161805f03ba4ea412882690d16378c98f877f050a1b16362823ea79318444dc8a07135a0b2419c93c8a7ef188c3108115034a376c1698de90626216c9fb89b906c637b411582f71bbd4fde6ed86230c4204540d282d31bd20c4c2de85cf274a02049fc848727ee0d8c6f682f902b6012c0728096a7f337a442d81570462342a9fbc11b17f94fb60f48299049d181627084d485a7216c169860527da188c9e293d106620dd40fc82bd15814fd636380170e9619329f6c623278a4f4419893eca7e70a4c11153f18c064fbe30e87910f4a1e8a9f6c34506ea07e415e8b24a58702bc961806ca7bb007402581ab030548d63bf86769b9f4a9c16e4b958c4605441b9460585a64f149e88331172a18146d28dcf0c46051c1b94dcf8c0a35cc6ff84d50c4216f42e78dcf177612dc2434dcf8c4618840d2811b135918169648b950c0a041c95a86e1837e374a302cb9525922ce45f385ef0c4216f42e78605090e1b849f88be48dc312d426a8dd28c0b4b245ca8d7105a64f149e8885b0c422eec30293dd06322f94370849b095612b4235815b17aa2ecc6e083e309fd1b866e78157045a341a302cbbb172a2ce45f385ef05a64f149e882c705e64f7437083190f622f943c792350c092e5659c8be70bde2f2c16993c527a20cc43088b9527da0c645f293f11776116491a93ef0c094fc65e586210b7a18442e7848709362f04302845b27df1e4431c84c8a7db188c1b94b9585a64f149e883310c462e545f2934386320dca5cac2d316720b8c5f38b950dbe1c143cd8e78a46b12845e04b95822a0b72454d26309cd0b4e1698b9527c637b4456812b27da36249e38185003a060445486230c4216f42e793431d6a121c5dd846b1d524fbc5ea81ab02b613fc0729234a7df12745e053439d1a4d0c26a8eb6a68712fc9a1831aa7db041c9f4d2b5278f06fc75b4b95972a0b4c1ab934397ce0c649588be4a5d70db41ab52b19cf21ff63fe878ea55f07146ff42d385a6184416483230de61c143dd8b970c224f0c5b74e798bc6180a5cad2eb037a37a243fd3431c691d063d986398f4a1d02169c2d30bde0b3c30883230de61c143dd863885a70b3c30882d319f217a495842d385a630ac42d83191d1a37a40de835f053e0a5471d822b1cf10b4e42d861105a60b3c19186e90de61ec4382878f0f7621fc5ca92af03fe153c67852af8c220b3c19186ed0f2a1b9442d93c7045649825cac611250e33e243fc5e90c050b4e5cb887f10b60d841ab93e30c224fa45ca92af06460c940f282d327da1c0c38287bb25514fb602e836506ce0aac15481b127d708fc09993310d854abe5cb85e3255d4fa642d81ff0a9e2e2a9f3c7950f254f9633c80aea7c737b49648dbc90b7292455b862310b60cc419c834514ba28dc9f0c31306e54f7e22684fea7bb36e49edd2c91bd14f6639d87530f71216e5248ab70c222a342f686390f661e94375885a8e571e9439553d785920b729eac4071d594f2e1278e5ea78b0d849e593c517cd4f4e5678b2506722b6a9e8d3cb17494f3e6ef8ded0ba217146d2831105ce4f2c59c53cd86da37a29e5d3cb06660d1461553cb972e0ce45a353c98df60c8a9e3caeb0df70d9437d86e8a78b0cec59c53c38bda18e29c9cead08523ae298ac08326294cd60de835ea62b0934125802f018e4ad2964c1bb259148e60418107032e060a575c2cf068a0c8a42dc2c906451ff63d887af255119f633e879f0cb9) (q (ReplayFast.packedGroup 6 0x3f437d8d730d0a061c3ce943d0cb650da6bdc1ad1c9e35ec06c828b045a4b8aa1fc2bd06e935ee727812b0dc2071c9fc80d9035a031c02d8ddf1c7a03f437d943f1ae61a246a8818703121e346bd86f5276651147188287285b0c7c1a54e4f82561b840e393f901b206b4063805b285a377c71e807b01fa38eca1f8d512882061c0c48d7b27660944a228e31050e0c7c0aa803d03be393c11e86c30d821e343cf865f0d121a8c03681350946075aa22c25100b64ff471a8281046200f4156806b28874e043685441a87e35443708ddf27f203640d680c70176073ca1d86a706820c7c3bf8e310da6092c9fe82511c6a08c4156543f8dc2377c03d93f901b206b406380bb0316073ca1d86a7063e1dfc718866d0496094401c808ea87703f403d943502e950b637080d9035a031c02d86230c420b9c6f6807b01fa50b40c381a72876073c1ba86a50d4e4ff43c6877f1cbe197c3448677050a04d4057803d00da0ed4755542d85ce50fa9fcc36127f20b7c1ab942d05ce50eca1fd43d0dc204ac0e3944109aa1384a1f5441816a02ec01b8039012e3562a1fc6e11bda03640d6805b00da197c3c686a5288207429e5c0c70176076c0f093caa87b0f14a1f8eb10dc237b407e812b038e03640d680c9016a016ca1e81350d0a1e74350944103a213842295441816a02ec0c4818b1b1250a46ac543da8821352a1dc6e105be0d5c1738ded01fa04ac0e380d9035a016c0c3943d03a21a943c6865f0d1250ec09a84d5287e3ac4a20c4f31d6a1244755543f879e3aaaa1ec6e105be0d5c0958605038d50ee06c943980b650de01e806ca86b1a4c3cf86a3286718140e8542d86c24fe416f835701b21b840d6805b0c4618846ef8e3d00f603f4199833b1c7650b40c381a502ea04940aa86950d262efc727878d0f3e1a243518135093a0742a16c6e11bbe02d405d89b10312062c6bd8d512853014404b53f986c2036437081ad016a031c02d821b1bbe01ec37d86850d161e743bf86670cb619dc99c80af007a01ac1188e3505864fe4128942d1aa14fee01c942ca673394c0e28e3d06c64fec71a421ba852036437081ad0192031c02d822d03ba4b8c99c828d0e96380435d821aa8630364117827f25c550a602d81ad285148e611692388437086ca17c5230b2950b60c5808ea8531bec342879d0cb6506e11680d900b648e601e806a8dc306fc37092391ca55036143827d1cf548e69579429283606fc0de81ad016a031c05d805b1d6e38a473880d900fa0a1ca1680af0ce219d43ce878d0cce1a84344940d02660d841b180f3000a03d474381831b3a0b0c0c3923904a2023c6b5542da55e06fc738807d019202eca158ee5080e3b5c0188383084610ac0c18ec71de23c040c3803f07964d1c6b5859b0f260954743542b884e3b5aa14c1bf05be1b8472992af1ce205940fe80c9018e030405d82230066506420394279e0215847725425807200ec6a892391af5508e1478e74a8430d8c159541f87960f02a0ec5230449506e96486e11b5a4abc6d8816503fa032405d94191bae15842018dc6a833032406393b68dc306fc96486e11ba54c5e06380bb0ca6085c9a58db08dc301a498b86e101b24dec70546e1a62e06fc370940b845e3a1a370c6e1035a502c14592e2a81f031c05d8653042e4d2c70452e380b64ce43a586bb042e004400392e2a62f1b840df81ad018e02ec02d822d28160a2c98b93390e961aec3298217269639c299cc05b0cc61a3499c5317845a502c14586e1035a031c02d80d901a2353c91c93fd1aee382407a93170ca54cb6996821c96ff2dfc19c8b30a81b06b405d805b0266073c079940c8dc3503c3705417815e19c43ce86cd056550566e5859b1bad504e1b0941184a20b0a370d2c90dc1503e173940aa81b061c0c1540b837a4f1aa04ce7b05ce36d2a03c28503c201f433b86b9015e087c29185870b2a3c02a02c2952669500e9e28ba4a5f7005c05792fb0c81500617c92eaa7ff380418f8e748e231be438853f984f64ff4718828927f14ff6040826904954fee9c593f98b32395a9fbc79f27d719cc05753a9a75204cc04180f303054f4e72c831f1cf54abe04293eca46b039c1614959a722073a42dc31f02e91e4e02d80d1011e01b43b1d3810cd51bee07e81328dd70c7c11e46e988b6132236dc1bd052a0d6a36cd235015d060604186230c420a4c16180b501ce060495a810703550826155836883fb08240fe453786720d9221fc291049d07f60fe82d30d8a01a49e483170626216c3088c2917ca0ce437d420990b607fc0fc81f504620b4c362806927920c4c0fe805b2592020c31185d10b8a187c2f18e7904121e3c3c982c905b61ec43ca8ba5159e2f6c3d786ff06d20d9406c833103660cf418893ed0a6e09dc91c8d7e8413216c16986c500d24f240fe8e790f261e543a786ff0f1e1ec43d787970f061c543c887a50dd61b642f181ff03f207d4118831300b64b2404182df0b7a17442e685c50c22187c16e811502b6126c10480d9087e0d9419881b3067a0ce418888ab17b614841c783e5176614dc36d80af0cea1e3434493ed1b6203d49ca46db8c6a109421583da8a6f22ac308823f0d821e7c3398545015e2f7c2c58634887f126c2de85cd0c22187c4648ba5183e0c9c1918521050e08fc0d983e50d822fc43cf86730d46) (ReplayFast.packedGroup 6 0x357670481891afd157e2ac818728ea1b8410d92af263e51540d6805b282a508c05786730f3e1b0434980b50176157c18f817b28f2004c0088d5d047a094404a9473079e359a2afc18704364abc05a80bb1c12062ca148d528ab300f4a3a86e104364abc98f9455035a016ca0a9423015e19c43ce865b0c42367427084fb0386157c2ac8e2328fb0f3c036455982d61b8410d92af263e51540d6805b282a508c05786750f1a1a240c494811ae2116c2ac455fa8ea18846ce84fb0386138410d92af0dc24c7ca0a942328aa06b402d80af0ce61e7c360816d0cea1e34a3c816b030e1a2405a80bb1aba51f4a3f84930ab2025c6a74559a8ea1b8410d92af263e51540d6805b282a508c05786750f1a1a24338879d0d42196c30886fb00da075c16f83cf278a3bd473585590abe0b8a6cec4d51b3952060c4947b1ae151fe370821b255e4c7c0d6947b28fb36c46a39437a766077ca1b547b80b604d2a3cc18b1c12077c12c823c9b3b05b40c38e290312062c6ce8d5d28ef02d405d80971ad5357610d92af282a508ca2a82eb0dc24c7c0d680b5018e030402a80511aa6504c6ae54758b420baaa39c6e104364abc98f9455035a016ca0a9423015e19dc3bf86f70cea1e3438582eb016a031c06083c128e3148ca37c22905860b7c1b0834aa827016c05786770efe1bdc33a878d0e1619cc3cf86c107960df41e08523044a08a40ed82df047a504c1a5546d803e0892a35c21b255e1b84a34c1fd28cf4f0470043ff8ac20ffaa32c0b50176025aa31c31d24555186370821b255e378c0d6805b038636c437d943b0666073aa11c2872845517e33a878d0e160dec019805b079650741e0545d85be088aa2ad41504364abc37081ad0856108c9908e011cea08ec7808ef5268e3ae40e18d6d063e38b46eb818b2875506630284449b732c0c7514d55960636e2175c21b05d6355473d94190c8551260f381e50af648aa1fec287063e004c00a817b07fa090a6aac6e105d6379410d92af1cb20c7c0d686230c3e382c74381c31b6a50ec0c38189031636046aa827127650bae10d941905d54d4e9be8ecc9c2f016c9a942eba8aa086c3218e1305d6086c9578643069a5154370931f035a016c3118e2d289202bc33a8ddb1c120dd43c6831f17522e9438585611c2d516e01e9459846201aa175d4551c5a016c370821b28aa190c957834d1c264c7c0d694591c121584a2480af0cea1e343858e1705d6376a70bd449019202ec02d85851c3e101c70d837b07060f041e58e1685d70c7c10d92af0c46187c138825315a50b8e17582e32455516698f86c51c1206b418f94590d821e7c3399449015d516612082ab14914f5610d92af1cbe1b8498f80c90176016c01e81df002e08fc1bd856127a9515610d92af282a190c1a69454a6434c8476d84271dd1515e75b81c31b79515610d92af00b600f4118806b0cbe1e3436882af2842094c72f54538ce202ba562c363063e2b12a0ad41904350d36a0682811cbd086e1a68e53018e50541a680bb00b6086c71480d928aa16647438363288a076c0f09452a8ab50541a6822f0b323a1aa29c24f1ce1514698f8de303c24c5aa27c5991bc9512e1e784448437086c0e0834d1d6d505610d81c1282a507ea0f828d051e38f2a0fce5705163ae2a0ac34d1e02505410d81c1069a1b847298eb71bfe512c738831f283e51362158ed6a83f512c73881e10dc237fc03d81ad019202ec02d80af0ce619d43cf878d0d821c2c12185611dca101c76b837b070614bca0f8ec6a8971b846ff807b035a032406380bb00b6093c01981db080e3b941168429262e14bc76b42e985d20b849155415869a4fee06c8e2884370d3410d8dd2a62f4b4410c434d8436070c6d6822d06991bd62e685c50a862f7a1a6c21b038636b40e28dbd1b5217442e28311069a4f145bf86f50dc2369403d828b01b206b4064805b262e1aec3a58679015e0fec9be8dc6a62f0a2c10b8333067629321a6c21b038636b437a81c51b7a0a2c06480c700b60d3410c85230b2a375c2978dc48deb031c05d81db03c2093c6d8434d80b6086c0e181c51b7a1b846d28dad1b52036498b828b0d661e74366834d056650221a6c1c3043636a406c86e11b4a01ec6d681c51b7a0a2c0d6805b0d761d2c33c80af0d6e1e3437a86c30cde4fec6d881e1063e0d3412185890b32375a9fdc6e10386369403d8da901b2031c05d824b27fa09449fd8d46a62f01ec14581ad0192031c05d93170d761acc35b874b0f3a1e3433c86cd0dea02bc1a5831f1b62093c125803304a2101c1568dc71b6a10a42109414a89310ac70d544784a2092a10ed2550439511613f80c9018e1654291821924ab495415952eba88238a235cc2bd259d086e10d86b925d651060e28e12a5d7086c71447878f4a1e1c2dc46b9a5d6086c37086b91bb5503e51c8a258672289235cc2e7051606b402d86fb0d161dfc35c822d281d50f60f0831f286f094411e53f989c21112975c21b1c092dfe5bf8d7b86660cec5e74c15968230541a28b9e843735ec0e293f91ca6086c06c86e1035a031c05d822d1c9e197c3c686a50da2073c9758de504fe0ab412882530496378a975c187038a06240c58e871ad6367413f82ad04a24eca10dc21b05be48e60e292eb1d45393e02d92389af74fe406c86e1035a016c7278d7b1bda)))) (q (q (ReplayFast.packedGroup 6 0x35ac12881db07ef00e404783f702d705ac00b5475a776388aa39c42d080521fe43f8e3aa8d73aaca30c35b06da3a4aa2fc0a1287738f4a1d835aa8ab0b7c1af53bb810e4eeaa24c42d26f94eee21680ef2776101aa20c37b080950ee1b68e3a9d7308ec75c5437810e032c20153b38c3e168a9afc0870142033c06d80d101ba39c41278027019a10b474193fd1acd0ba606c8e1e82cf3ba42e685c502cd095e117863e82cf150c9b98be280471b842cb8ee5098a008c03d805b0c223bc406e842102ce09ec14b82a105460a747438e531d6e39c411781e1036e02bc33986750f3e1e3436086b7258a090c32982570ac60ba20b3cee51de210849af81671ce24ecca19c1af1c5150a61179254a76716542918ee501420ff475b835f28663b5c4b3c42100b60e044b343fd8b2a148c21080dd00f6016c14380af0ce619d43cf878d0d261b0438583fd1dae4e6e02d8967879e0f020b3cef101ba008c03d80a100b6188c30f808527da092c1278e5304a2009c06682bf045a3a1c13c827f258a02440b38966a6bf3b9477880bf01723b5c1c083cf28523adc9cd8e7126be4ecc9915255a4aa194a9afc0a106b63b9406e802300f6016c9af827d1d0e50d61b68ea2a6bf10849af543385be3b9421080dd00f6016c385870d0f1a1dfc33a868b015e0a1472983030df6374a9cdc0a106be0b7c77880dd00f6016c9f6824f1ca6076c116803d00de196c3ce863d002e05bc9cd54299dae0f3c05c80bf08420374011807b00b606dc0b48e71050e4d7e05786730f3e1b041fc8409081a09047638d6b04a24d7a0b4c05b27da05a4729541d83c250561179316a5d302841af82df1d0214fc13e92e91c8d504e934836d0cb14fd66b18275158b095456253b9800a01b2959c05b03b600540f083c1283a391a6aac187017202fc0c4818b1b2a4acc6b1402382e205b40b993b90046030c1518d551d6d008e6e980a100463adc1af835b05be0d849eacd731c51008e18f8d551ce2009c011824ea77700a406647f984a61fe29dcc17302e201946aa8eb705464ece9dc8ea2a7373bc403d8421276639c4142939aa7673bc4210807b273e3a1c9fe9313881a35aa6aac07b0142188c30f831f1ce202149f6829d0496216c1278e531dca076c145803d26263bc42188d54a627016c06e8421015e19cc3cf864127763b5a6aac0cd0b3603a413c485b810a0a741278033086a101a175c05b1cce3b7c04293ed01ba0baa370c087086a100a175c3cf1c8e05a614580af045a00f433a938100dd0286370816901b6034406e80a11bca352c6fc93470b3651aa10dce7f0b363b420e3cd6b268e3bc2050c16901b6036410d8e0b01422c0c70740a182d203640688d4f01ba388c9a38e1f04364abc70494151c5a158470980a1063e0fdc5e540a182d203640688d4f01ba388c9a38e1f04364abc70494151c5a158405086e1263e384c18f8e29038636a407e805b007a077c9fa824282d31b840b48df3038e216ca0a80c905d615669be932085d70bac10d8169038e07146aa86e1255e4c7c0d6805b015e19cc3cf86c10ab10026004806c8ab315647554e5d96063972776d2af1cb9156618f85589b3b38b475c92bf063e09440bd80110479364618f8d8d8c2215842628be70482090c319944890b7070c0e281690dc2086c957931f035a386ca1a885a9aab35541438eaa9aab4abc732485b9b8a399475580fd10b5157ea1194288ab3061c70d818903163644a1b8d6085d7086c95781691cc9071e76b81698dc2086c957931f035a016ca0a945502d238046f1855f051202ba0b4c559282a086c957816926262f2c0e381c51cbe3ae46ce85611d59071e0b4931317962f3c9d99455282a0bac370821b255e4c7c0d6805b038e3bb411d80af0b0a35545e48d8d0a9a03f42d08bad079e372a989c169276615640d693d526260714a20943b1b794c4e9d99455282a1b8410d92af263e06b402d9313282602ba989d31327ab05ac6c64d55a766156417586e104364abc98f81ad0ce61e7c349817701fa35546de416982d24ecc2ac9455282a1b8410d92af263e06b402d93d5015e504c0e294299cbe0a2475c541384364abc3708eed838e3bb411d53d58ab206b4338879d0d424c4ca199440a62719d43c686890ce21e7435093b305d6086c37081ad00b6071c5818e0f27aa073c98986faa7ab374c9d9c55902560704a2b4d9d8dc2086c957931f28aa06b402d8559282a3ae472f8289015e032406380c10176101ca2f83831d5105a60b48d8d9b1a07146ce4eed851239c26cecd8d05d636e410d4d8d830e1564a2a94150dc2086c957931f035a016c72f8eb91c260a240c4818b015e36246ac867327661e7c12886410d824f522acd455282a1b8410d92af263e06b402d9423015e15642af4d5d81fa374a2afd455282a086c37080c9018e030405d946b080e517c1c18df08ab31b8410d92af263e51540d6805b282a508c05786750f1a1a24338879d0d4215642af855928ea1b8410d92af263e51540d6805b282a508c05786730f3e1b04349831f02ea004c00880fd047a0944a3983d1079e3bb46e5814901ee36622afce0928c239c22acc6e104364abc98f9455035a016ca0a9423015e19cc3cf86c10d260bac05a80c7018202ec0c385590abe4e946ae831f282605ec00880f7047a363412880530129) (q (ReplayFast.packedGroup 6 0x14bca1d52b382ce008c21b8eb902d60a24219841f019601ec050805b02e202bc33a878d0e161adca2f81e10a5e259c10f94551d5905ae0118437085e187c0b585a29cbb0a0c1468e3482d7059c0b592af1cba397a0b5c167004610dc75c8433083e032c05f807b0142016c959840d02d618fc718828d29064e9c328416b82d606bc6a752b39cce3ab412582bd06b505ae0b38023086e3ae4219841f1aa63544146816a82cf059c06c92b31c3551fe2b08b38a8e310bc76852b382ce03640688d4f0102036c7059471063e033c05092b3292e100ca3f549780ce0a4c066547f8b9a17142cc85431c3e38b47028561277d4a5e76f8ef50ac24a5aa38ce090c7e353a9fecd670c7e39aa97fce750c7e35b2959c16701ba0364011842f1c45079e36081e6a52f17342e293fd1c95059e01180a125fe008c0508167083e137a6c6c3631749059ea3f8287036e01ec02d80af0ce61e7c36081671b1a079c7664d8d82ce008c6aac0a10a62137a3b7c05b0a464c5c1178e7e838f06dc03d81c68a6310dc76d4167804602840b384de84830f441e78ee309e63b7a0b3d47f050e01ec0db805b015e19cc3cf86c10a62079c0b380670b0619d43c6870b063e008c065842f1dbe0f3c959823d04a24a5c1e780b90196019c03d81b700b602bc33b877f0dee19d43c6870b0ce21e7432d800928e24e6a004c05b0011079e18f828700f636320f2c6332455059e298858328fe0a1c03d81b700b602bc33a878d0d6e1c2c339879f0d821a4c18f80a10b9a17142a181e51c8e059c9b981e1262e087c45188a5047a08bc19d82511d022e8c2d092691dbe387c9cd8d55002605d20f2c5830b8a17342a1831f050e01ec30884c50ac2090c5ef82410af6079c0f2852b245514c601185310ede3ba4a4ac43728970a849db476f80460284a4494948a63512ca3f828700f606dc02d80af0cea1e3435b86730f3e1b0418f8611292e391c74081e1045e090c11e93490aea14242b285310ede1e943d986351499512ea3f828700f606dc02d80af0ce21e7439080230142526414994951dd210dc2cb84db1dbe1384a25549580ce51fc143807b036e016c05786750f1a1c2c339879f0d820c7c01180a1292a259c29183f9081a51b4456824109be094405c8437013235b2a4cd4970b323ba2a4bd47f050e01ec0db805b015e19cc3cf86c1063e008c05083f90486137c0f084371cad525605084df291710bc21b8ef4a8ff008ca45947ea927021c2198402a917028497f547f80461aec990947f051e06dc011807b00b602bc338879d0e42522c9578e65291f4abca4794918142137aa47c42f1cd652361e79418a91751fc14781b7004652140b5948b004606dc03d8e43051e016c05780a12912021412582510ce21e74366828f1cfe08bc157548b851e01ec0db805b015e19d43c686b70ce21e7432d948b1c8e4dcc740822f0432001c035548b80f6016c05783f7290e38d2a44c0cb09bd521e338879d0cb6516e02d945a87ef021402d80af0cea1e3438580a10a5e259c26f80cb085e093c74181db282905ae042807b00b602bc148863f0496093c12881db02d63b34339879f0c8219c43ce866700f6016c1fb8d6082d701ec02d80af0ce61e7c32086710f3a199c01e94871c8e35441c0816aa90f016c297822d262d05ae0b5808ea90b0a3c03d81b700b602bc33a878d0e16399c7188e652907028429789671cd6520621784dea8ff008c35d93211cea02149f68331283e06dc03d805b286602baa3cc42f28e713cc26d544180b600f403754338ce21e7432d8e75010a4fb47278e56a8170b9c97153fba7f63b3421085971da14fee21384230b2e3b7a9afc281051638d2763c05b1c86399473f8085053a093c11781db04311aee05082e085d7165c17542e1886e137a0e3c0fd05ce4e22011c02305c23b5c35d81c7069e3adca198db99e0236e4144842b00f6016c0f08d910a5e502c98b434f838e01ec0db831f069d071e06880dd038d0d3e043834f252e51cc778434f9d8e3c0476b842b0512016c05786710f3a196c33a878d0e164d7c03386770efe1bdc339879f0d82028414993bb1de24fec9cd8523044a08a40ed82df048616141a753fb810e51029afcf011dae10ac02d8e530a5e00241e046bb80463c041708ed70856021c03d8e7127da394c146852f26be1aec75b81b727f54d7e73882e101b64d7c1488e86a7f7021c9f68e531d8e3b5c9fd940b1c2d3b1e76b83cb079e3b1c2008ef0a7f73b5c04380a1052205a49dd83cf1de10b869fd82e0a86b394c78085cd0b8a3b5c9fec543277f14bc5ef463f85224ff2170c0231e023b9421482e11d6e1aec73885610c7e36e67298db90c8518fe0118f010d7639c403d81651b223a1c117863f277e29226c8c0a1052a50d41ad46bb80f6028402d808527da0a6c729824f06be0a340ed82df045a085c35d874b0cf250cc05742e180463c04214807b00b606dc14780af0ce61e7c36082e1255e364473842e180463c04214807b036e016c14780af0ce61e7c3608e5305c239c42b0831f03c2090a170ce5300463c04214807b036e016c14780af098a51e4743822f05c114b62ae922a85c3021414780af0cea1e3435b8611258a094412681db262e085c296852705c2097c9155479810a19cc3cf86410ce21e74333807b00b60a449fe824b049e) (ReplayFast.packedGroup 6 0x39c21fec0cb017e093c12581db04a24c320b4c4370196086c03d80a100b605a41af82df1ca63a1c117827f015e4e641fe4d91a77a0a1471a43fd819602fc050835b06c20ff41258251086a016c05786750f1a1c2c35b8d91266e4b1c291822f12ce391a6c8c0a101960d7c16f80bf1c6a08b499f43fd80b63964718827f045e505a0b4c437017e0f3c10d802300f6394c7438eb7045e05a473882eb863e290210dc0a1054e0bac1fe889d1b22086c2ac4d91913a107c149842716064eec2cd932096074df476f489d883e108c210935287fb0bac14980a1265a22741fe8e0f28e23b5a44ec3fd05d64abc050889d16064d2c6c884df1b714d2e44e82eb07fa4abc011807b00b651d411d8db9085e10cc7358edf051202bc1ff8ebd0ce522761fe82eb05264abc011807b0142016c9a585990abe02bc339879f0e322274a30534b87fa0bac957807b00b651d42af80af26963ac42178eb6a69719cc3cf871907fa51d417592af004601ec9a5834f085e10cca4583ff1dbd51d621b84311de1518672f8eb11d724eec1ff8eaca8bf0c749b6c55d0aae48aa1fec2eb052602841fe932d836e4db2776c4df16110ff61fe82eb1dda2c0ca488ea287fb3bb41fe8e0f8142383a1feceed05d64abc011807b00b60ff42af80af0ce61e7c38c889d1cbe3ae41ff937d1d592276339879f0e320bac95780a10807137c1a7c02300f63c04738834f07fe3b921fec2eb05264abca488eb7004639c41fe831f1dca22742014eed85d64cb45818e93265a0bac050829306b60d84198936d255e008c03d805b28be08ec6dc84331dda0a2405786710ce61e743cf86a10e32135427083ff03ae387a1ffc38107fd3bb61758b031dd936e66dc8e70a8bf4cb41758b03086e3a8aa26c2bd01314cb69968eab05d64abc2cc932d00463b6c732831f1796158476b84331d994cb617580a1289a06dc0da932d1b79513617592af0b32157c011807b00b602bc339879f0e32513475b8eb908663ab41c09474a89b0bac95785990abe01ec02d80af0cee1dfc37b86750f1a1c2c339879f0d821a4c05c829300ce008c9a5831f02f6004c008939b047a148c128946ea6974abc73886710f3a1c84a47532d9d1a019c17e93f3005e050a584c1b71d6d059e33a878d0e1619cc3cf869312ce4e6c0b38eac85d702841758b09265a166414a823b08563b449dd9320a65b107c2118e0f89be3b5a6c8c59b1d392c2658482eb0142137c6c84b0996120bac14a80a128c13336050829506b60db47074b0985d6028414a835b06da2c240d78e0e96132c24175823b052a02841ad836d1c760284175829506be0b7c03d805b051a14bc116932d015d2c2621b8d9105d5247e75c8e3d0b9a171429785431236247c6648bc9019a0a4472f82b7046e2c22175c2eb199a16847584ccd8142333420f84df2695156620f8558a6971664a268f00999b4d2c1759491004617342e280bf019610bc21b8433291651c47258edf0a8614bc6648bc9199a158419c9485181e50ce15e824aa697394c9a58599004602842e685c50a863b5c780852f12362f2418f94991ce14d2e2cc941f1dae17342e285431ca606dc03d805b015e19d43c686b7019602fc0118f010a5e2f24666831f068a39c49a5821e85d7517c175841f29210bae1758e3d28be0284a1984dea9371c842225433804601ec21b84331d563ae4756852f0702259ca3a87091d7b1e7c38c42eb85d6108c21285991db50baea2f80a105d6137a70bc08505220332175c1b728be008c03d805b086e10cca0f80af0ce61e7c38c8e171c86391c72b838105d5385e03d81b700b602bc339879f0d8210cc70b83cf1d79385e03d81b700b602bc339879f0d8210dc2198e171d7b3af47664e1780f606dc02d80af0ce61e7c34986710f3a196c011949b00f606dc02d80af286614bc1168e16a9370c7c9dcd3b902f5526614880850496523615f80cca90710346ac547587fe397c206863f1ab1517ea2f8ed6a87b18fc9894ebd851602e405f807b0812103475e8d610c7e014c732943d0131517e75b8599283e108c03d805b036e517c05742eb87fe0baaa35ce310c7e3542a2fc5990cea1e3438586710f3a196c78083cf084600249cd852f1ca551566ac863f1cbd14ae018840485d738c431f816b881a35420b3c1b7004601ec009838102f60c7c17540238142008c0b3816b019e036406d80d101ba384c7058d4f052a0d6c0408e2306da10bc29553099d720a8c0509308a87702bc9978134843b028402d82a306b60d7c2ca836105be148c73f8e43045e08720b5c023014205ac26f536d82ca06bc9bb8e1325670c0c1af47af852a51d232cc087080d14ae32c80cc82d7008c30f842f086e168c05080cb02ce51ac0118437085e187c2d180a10196059c011842f02d63ac41ad836d1d3905ae0118437085e187c2d18167004610cc959816b1d5a2c0c74b416ba8764acc0b38023086e3ae40b58289079e107c06580c500f6016c1c0856117ce2ecca2a8bdf0a56154c1128be503b64aa4121936d0f5e1b0c3ce87b10f1a1c843c7870b088a180425283bea8ab0f3c2a68bb2a877107c03d8167004610dc75c816b0512016c0b880af0ce21e74390948ca567059c011816b0866032c05092b328763ab41ad836d1d2d50ee01184370b8a17342a181671d72032c050856117be))) (q (ReplayFast.packedGroup 6 0x8c0fe80a1085e522c2198df91dbe06142b0802f049e39aa383d3bb1de114c620f80c5017e166401180a100b6037438385310ca222649579423199a4b240c2802f01e639946e2807d015e4fcc33a82df2599226601187070a6219442cc941f1d2514c606580bf004607f42988433113215847664e9381ba107c06580bf0142016c66692c9030a00bc079824f1cca390c6e2807d05ce4caa43fc41f004607f402d887f00fa02bc33a878d0d123a4c2b08e471aaa371a749c05b1bae355472b487f883e032c05f805b10fe38c46d8807f05ce02bc9979394999b008c6f947078196031405f8599004607f40508707259206140178107049e508c32582250a4633342198e0f079e037420f80cb017e016c038887f1b2a01f401d92c2999b166466687068c97032c05f80a1030a00bc12780f32592008c0fe85d10b8a0c4466684330c96383e0dc8dd71b8e1d962b08db08c97508c06e841f004607f402d864b199201f405786750f1a1a243b2805b0a5e375c6aac2e70265192e2e285cd0a86037420f80cb017e016c0388ee91c8e21fc6e381e100fa192a666c0bf01420614018843b080a10e2325c2e70c962e4a664ce750a5e38c2383c02303fa380438392af278210cc6ff47078046380414783cf01ba107c0fe8ddf0a5e1c1c9e0843318291c1e011805b0c7e352c1168706982b008c6ff4b7f851638c254bc08325e206140128107152e0332581c0d901ba388a38cc437086a1c647724a9781ce06aa54ad2fd0cb51dbe01180a11bda397c041876e9133008c0508df30ede399243fc023014237d4733876fa682061238cc02307f207f2328c1b91ba64b246ff407180b601fc3288966804701c406c80db1c16008c03880d91999040e71e8eb90b9a17142a18eab0a5e3322011c07101b60364705802300e2036c06880dd020616847418eb11dea4ff418f8bcb1de2158476f84331605040e081859b00e2156606d80d91c15040e03880dd01a2036c067802301423a0c7588d6727fa0a5c18f8081113251d40664071820615642cb80708d77137c75b407180e23b440818071084e3b7ca498ef088072dfc60a43fd86c6305210dc6231d7239d404293ed1cae0dd4716822f06c629520bdd3291d1105a642d93fa8207086c01186bb020605ec11d864302d217342e28a9b152e16142a18a94869f016c11783fc82f701c40bd85971c9651d4a25417b8d7605ec13e80a102060bae151835f05be0d6c1b0805b285105ee08182a30d7601c42cb80a106be0b7c1ad836100b639ac04293ed259e093c725825103b608bc13f930c82071aec10d802300f6016c1758103255e0d3405786730f3e1a4c360887f069e3aac1a682eb02f50d3e43f876f00e20bac03d805b0d76086c08192af069a02bc339879f0e32008c1a78eb11d720ffca248eac869f1dbc175807b00b61aec10d8103255e0d3405786730f3e1c6405093b3069e100a43fc103255e399443f8103014235526bdcb7f06ea30526aad2af1793137c738487f82064abc0388e6b1cbe1dbc175807b00b61aec10d834d015e19cc3cf8719069f10bc1a7476f80e20bac03d805b0d76086c08192af069a02bc339879f0d821a4c150887f17921dbc7584bc9804605ee03d831f02f60044129823c90ff0a849578e6b0edf10c49db4765a71e395a081c10305d601ec02d941f015e521c35d42eb836e06bc70941038206165c35d80710046392c1758eb08207165c35d80711c9639ac758828b010a0a74127824b036e076c12881028d77086c0388e831d0e10bca48407180e2108c2128d551dad0bae11782ea80e310ec10d861f00e2168a0b4c22f10fd059e1258e5e820701ec02d80af0cea1e3435b8023045e4b1c6bd821680e301c4050810305460d7c0b382f71d25059e10d8e7f02ce087413f8e42820701c4081944b02cf10dc76b410380e2059c05081691dda01c4755807102ce160c10d802300f6016c3088281015e19cc3cf86930d760c7c5e58bcf02f6004408181010ede2f2428485eb0a661e1c3b2476f8ede390a35dc21b00f6016c0388167050202bc33a878d0d6e05a4732829d0b2a148c7634169804601ec02d80bf019610dc5848e431d560a2c11780af0ce219d43ce878d0d9a1adc96282b304a22dfc12582df0ca639920b3c21b1cfd01c621d821b0c3e168c0b483cf004618442c1807106620a8c2ca854d0a96312c90f8c4880e305a4a2580a11dda0f3c10d807b00b6059ca0680af0ce219cc3ce879f0cb61a4c35d8e0f063e38f411780709c1f008c03d805b27711aee03d805b0436503405786730f3e1a4c338879d0cb608cc01193d32771059e10d86bb02ce4d7c13f8e3c82cf1aec0b483cf00f6016c0578e0f10b60a74a1781669c1f01ec02d80af0cea1e3435b86730f3e1a4c338879d0d9a196c0118e311cbe08bc0378005000e05ec10b833305651aee10d86bb1d0d05a621d821b0c3e168c0b480cb014210dc7078b0925664c8a707c43702d2032c0508e0f06be0bdc75152558e220efa707c435086e05a405c80cb018a02fc10d802300f6016c707940d015e19cc0b3879f0a461a4ca368ee51d6e103418f8d6b02f239760c380969c1f10dc0b492af1ce105a621d821b0c3e05a42d14db9a83e39740f941698196086c050805b086e05a40548b091ca63a1c1ad835f045e0d8416f83fd24aa) (q (ReplayFast.packedGroup 6 0x28410e821b04721adc11a42398436028406c80dd0f5e156211ac21d010e02842988235030a00c420380cb083e10d46dc887e846b0874298821b0046016c2e685c51bbe37cc6f2822f04fe090411d8543085614bca288827273d087610d802303fa028410e92af053e0d6c1af836105be0c0c11a8b0305d2095c04192f1030a15640c380f30b3635cc2b0823a846b086c10e80a1053e0d7c17b92af113208d4050821b06be01a49e44235843602841ad802303fa1c1c6f1827d047208d46f2876f28260af441e489984360874050829f06be0bdc1ad862311320de435dc08301420614079802f25e2061c10d829f06be0c0c16f835b06c24abc033805b152e35cc05c841f00fa4bd405786bb1b51226610d821d01421ade14f835f05ee008c6f4421d843617442e2821d04ae4b242ac85878db650141b6830c84af03640118dda843b086c05085d10b8a087413d835b06be0d8416f825701064b249788185061a061c01780f306da093c6c88d7284af086c050827b06b6008c6ef827f279a379210ec21b01421adc0418185005e4cf412b85310436008c0fe805b00d2087411d864b085610a49c585870b1239941178a4d046e4d8210ec257083e1adc04180a1030a03cc978818704364b2429882a30b2a0d6c1af836105be35cc10e842725d2371a12bc6b7043621fc14d825700fa01fc7334257804607f4298821b0d6e21fc14d82a30c9608ec02d80af0ce21e7432d8d7f0ac2095c723487f810602840c280f3005e4bc40c392c90436016c1ad835f049e0d8416f8d7300fa02bc33886750f3a1e343508689039e04cc6d446b78a62086c19880231bca37d46ef86b708524c2235bc22f004637d403f821b0142016c057939f0cea1c1c6f1878d05461adc9b8835e8a63086c01180a10ba2171414a835b06be0db49ed830c8437008c050821b1bda020c0c28031259a008c10d81fd0a6238f49578e5f0ac23ae43b2d4951d6d1aee02d86750f1a1a24a2e81328a63008c10d93e30a6206c470945318a62086c73d80231bda020c0508185020e36242ac93750cb61e74338827f00fe016c057841f0d75086e298821b0a571b8404380a10eca14ac0c24765804602843b284df1bfd1d9630f93ac8483008c050805b086a216c32c803107064ad46f88de51be6377c98f803f0796036c117806f0cb61e7433880af0846165c6fc421b8482086c766471989be3b9210dc7190436090401181fd255e3b6c2b08e648437090466692c9043606e46e2421b8a621c64120941f199a1564964821b265a39fa10dc719283e14c41208ccd01064b242ac80a1030a00bc079887f004607f43b28233113205ec21483fb0435226698a807f010602840c280f30ab24b2402d80af0ce219d43ce878d0cb61a2444c8c15284a516260ac07f1829226602d8db51aaa38d23b2d2c329223c021fbc251055d090638c8531004607f41fb92af0e0e4b242ac864b1c1e1c1c04180a1030a041ca11932100b61d946bd8e671b2a01f401d80af0ce21e7432d806d079e090444c84da9af7028426f942300b601fc05786710f3a1a8432d802303fa020c0508185020e4bc40c3842f1af615847168d7186c6073a3b2c0231dda07f2329ce710ac23c02328c7651bad192e7408e590ac23a221fbc7190a62008ca0f83f70ca619446b8864b1131194e2988719283e0fdc04180a1030a03cc01792c90ab221fc26f8719283e14c41fb8083259215640508185005e03cc43f93870e3214c4a0f83f71b02156499086531d0e4c5460ac2511829360603f8ee4982b08bc02d92c48ca70fdc04192c90ab202840c2802f01e621fc990805b0ca639c47808e8100fa07849b9941490ff032c127887e87ef4c840118e010e0e37d46ef83f70366376a1fbc07f0046379406d83f71bfd1c6638c944b0a621c649868c15259215649af8e7f1c8635c46c08dc4982b028426f8c14a61b1c64a258719261a4b246b885310ab24d7c994829d0ca63a04996ce471b8e3606117940a9ae3008c05084df0ca1194e1c0842700fe4d7c050805b015e19c433986750f3a1e7c3c6865b0c821adc6bf9387010602840c2810701e64b2402d81e1002e00ec6c08d71045e0b9c3294d7f810602840c281071cb235fc9ba8e30a653020c0508185004a00bc2ca80cd049e148c067859709be4d7c01186511dca016c03f842700e239ac725941d1d054c3638c80231bea512c29880231bca028426f80231bbe08bc986829d1bc60784213807f0502036c0fe805b0ca202bc33886750f3a1e3436686b7055e0acc10b823706760fe45e7530d804607f42ca854d0b2e37e41e783f914cd1c6606580bf01424c340c2802f018a1c64991c53f04490d36a06834d1cb135ee581805b1afe39ac01d947c8e3314c498692c90ba2171418886230e3235ea986c0230edf10dc6ff4531804607f405085990a6237b475c8083030a00c43b78561259b3ab420384331d6d1dbe298876f0522397a961c0830142061407992c9004607f402d807f085215847188db105ce04cc345877f0cee02bc06c8e088a6314c405084df0a62008c05092c3010e101c01892b51bfd4b0e2cc8531004607f40508c15152e0a44776d4271ce12a5e3118621152d1c1e01194688a6314c40658599014222643838e929d8f01f49c44e938b4210e26b9cdb11ae6382244cc0cb017e) (ReplayFast.packedGroup 6 0x61c6ae817490ff3bc43b7c421015e038c0708e0a8e0f03949b346bb85c21c1a0bcc2e10e31040e0bc80bb018e040c6fa86bb080e18fc1278d4b003e1bd60118d0b082210346f892371bf11aee153944e8d6f012ca324643816a030401186211a2e012c2acc4d500ea0e3625e84fe82d70d3c18f86b70dea0b9c0b5434f9cd610346a9410380f605e40d6934d0b324c84a0f834f1d5a38f475c8eab27960e041c68dbd01fa040c2b094550086005c320879f0ce602bc06992ea8207171471e85991d723aac29780231a4617342a186230c42040c5ef816d13fe3a34298c15103490e360959456869f16842e281790b3217342a180c7017617441a78e471dd24dcc1c683111b8e0b9c59b8b93063e0ce4733943316890e360e18ee4869f05e42cc941f0b8a17342a19321269a01ec0d685d10a620c4432180890c7e1aec2ac838d28d6392c702831f0ac203841a78bca871b0b9c1c6831f1b6115662ac86e1863e51fa35dce571bae4ffc17386b796720fe459846438b8a17342a186430d6e05ae0b58e4a8d6f264443f876e8c873bd42068d6c8a6305e42cc81c30a6239c4a1e8ef082f305e42cc8e011bbe37d46f685d10b9a17142a18df30a5e1adc1888da505ce1dba0bcc1790466190ca2a80431c7a017c2cc93931d5a01eca0f80850522093c0ed8eab07021aec6de80fd036a005c320879f0ce602bc0698e128d77008c6918179010a0a4435d824e8c871664a0f8179010a0a4412780270c7e17442e685c52642150c35b83110c86209c3708e471b8e3ba49b98edf1ac60b9c5bc8b8f01ae071c44cc45b24611b8631f85c50b9a150c11986e1123e22644c8c2e70de9247e31f82330ede21fc44cd46b081a392a3b7c76f16f121fe2978ed1081a35823b7c3f9171d1b8677a840d25fd190e0bc80850522093c013863f0b32190c0758e930199079618e81e48c87008c6978643104e1c6235bc5c502f20214148824f005e009c31f85d10ede209c35b86e0904f03bc3d7c42f01991dbe0bc80850522093c35d8719804634ea383d3131de11bd66e5840d1a8d1b8601186431a5d1aee01780270ba2171435bc14b0612050a321c0231a66103467f41798b9a17140bc8599080e06dc7568e3d1cbe3ae42b085431d56040c297817117bd086e6e982e71ca505e63218599080e171401185cd0a8605e46918ead1c7a3aac75c806301d614bc2b0810317be05b475b8e8d13fe4d5c03a8157088d05e62e285990b9a150c32184070ba205e4188831f0436391c6e38ee926e60b9c59b421b8c86166420385d10b8a05e418881fd263e14c426f842f04351a064c8833b134d0e361738dc51bae19449df421b863e086c5e58b310ac21a0472b421b863e4c849a6821b0d02395c725838d1c091a061738dc51bae194429786f48c87166420385d10b8a05e41888e5f1cce38c46d882e70ab339d42e685c50c2239942a18cc9166e2de45c98b8f063a1314319936c85d73ab4a418eb084370fe459c41798436166420381790b8a17342a182eb01d6188c31085591d5a38f47558eb9123e14bc2b08bdf02da4d644ff45598e32137c298c31f1e021584a1a4407a8ce1b120bcc21b0b320bac0bc814b1d2d05e62e285990b9a4c7c10d82eb1d26150c21781fd02f238f47558eb90a5e15840818bdf02da4d6c4ff4179a69a107c05c831f0a56101c5e585611c5a038405786730f3e1a4c3608d9d02f114ae94b8ed0880f0c7c2e285cd0a864d3420f84070ac2079c5ef879f0ce602bc0708e050a5e386a203c41f0172395c71681e101c202bc339879f0d261b0411e8251257e05d407b81451b410e36070834fa7ee079a175c0230b9a17146898d231a5e34fc18f85610a864efc695425782963a8a120cedf01c2387a11cceb101c2384a11ac0231a1e0384699421b8b324c7c10d8bc8843b4d6404b421b9c12399c73a84291c62017c0fe821b015e0384735842f1ce1086e73a84291c62017c0118d170cea1e343858e711cca10bc1c08cc91cd60f041e6814d1cdd07f60fe8287050a38f20fecb7f1cbd02861fc84028047028410d821d00460a7c1ad835f06c20b7c18181fd046a4ddc11c8433152d08d629581fd8436008c050829f06be0bdc1ad862306f207f410d802301420a7c1af830305be0d6c1b092af152e095c11c8437047507f610d802301420a7c1af8303255e087499294950e0d008e10d80a1046a021c01181850062101c065843306b60d7c1b082df0471008e11a80870a62087404f80a90436008c0508ddf1bca07f46f1829b06b60d7c127836105be00cc1a7840683fb14c40118de51bbe08bc11a8df3043a02ac04f80a9043607f402d85cd0b8a090411d854326de291c50e93492596193c9a383cf1bf1090610e809f0152086c05082ea846b086c050823501060614017933d046a4b2410d824104ae08ea174c77f0d01095e10e802303fa4e9c2b093aa8483086c05082a306b60d7c1b082df05c208e604180a1030a03cc978818725924f546e942358a62087404f80a90436008c050805b1bbe37941178235010a4b3c14d824f04a20d6c1af81db071908d6011821d013e02a410d80a10e0e0bac6f1421d8436087411c823504821b8432142418436087411c823501420a7c1af830305be0d6c1b092af010e090497881850d762a5c0c380f3086a35cc144823a8483))))) (q (q (q (ReplayFast.packedGroup 6 0x19c310831d0ac22f2c0f3879f0ef6163c2918225003e156218ed2911c5905a607592af00ce382407080d31cd605a46a942a58b42040c957931f02ce166410d81b70abe0a9418f831d264202bc03088a70ac23b6a18ec0eb052619cc33b879f0efe1b0437b82e3058609440ef86ea85c70c7c07581b70526019c1b082bd285a51bc16f9319003e4fca152d2af0abe39d473584291cca03ac03080af0ce21e743909419255e019c1e283c700ea013c730421b836e4abc2af80231a7e345c2148561063e2f2c45381e70f3e19cc05785a1046907960e38e2301ae353a0e3c0e101a6359a0b3ceb71dca040c2cc8b09255e4c7c2d0816682d3012c91f41679de238a4070842128463c04738831f0ac2077c45393a10485040e0b38ddf00be37d403f81031bda4d7c6f2862306ea376c0d980df02d2380421480af0ce21e74366864282d337b46ef8169084e37ca0b4c07f01be06cc02f80af0cee1dfc37b86710f3a1b341b19421264e09440b48de3010a48a20b4c0231a16018c362823704aa0d2c6a5821101ca4c6c5d1416782d2040c756807b1c2606bc0b393931d1a39ec70980df1c7a017c13f80af0ce61e7c3608eb90046348c03193b301da0fb40f280751cbe006c0e341e584fe008c69186230c4207842b0823f04a209546ac853126b9071e07680630c46187c1f68075003e012c13c824c82cf39ec70980df1c7a09fc02f8eb7086e08ac0ee84df0176031c2ca852304321acc3ce86cd055e0944129816682f70a742ca416b818e137a0b4c16902064d7c0db807b0c4617442e2837502d602ec063817b1c8e3a047748e1f00be0d8c06f8ee503860c446e393d105ce2ca45a4831f0b12399ca23932682f705ac06380bb0c46040c1ba81690ba217140bd81c30622071c125821b1c0a382c7168da905ce08aca0781e4843709442e885c50622100c262935f036e01ec308821b06c6037c9e883fb063a15742ab82a51b5a0b8c0f2431d9cae0a9602f83fc843717442e283110806131471a8e892812079491893c483cb100c262861103ca4f420e3c5d10b8a0c44311837526be086c0e38e051c1238b46d482e70dc1071e20184c5036e01ec308836301be4f441fd865100ba02bc33b877f0dee0a942b0855d0aae38c417381c716522d242f69462854b06dc72b8e7505ce50b210dc64b27a6500a0bdc10304363a1a0b5c10302d24d7c0db807b02d6391c7408e1f06c6037c0bd8ee509be107c296417b9c3e008c69780630c460dd430f82a5148e0204072852b1dc905ae081816902d605ec18e821a83cb15742ab8b2903ca2d2218ec4df0c3e0c72296c05f010a032c125825107fb08ac963423d89c203940258e5d03a9086e08181690e3238a4729862306ea17442e28f0107fa06dc03d80df00be4d7c21480af0cea1e34385862306ea0d8c262842900be17342e286110a863b5c1c0852f07862e8c6138c230bda517a0bdd35f036e01ec0118d1b1c6a05ec7448e870436012c07284df00be008c68d8063085e3a0c73f876f070214bc33a878d0e1601d41e283c0843752240bcc0850c46187c13c824a82d7188c081837502d2187c152816b043605e4031823d01020394295c0cd063b10bc2d1423d820605a4311837502d6188430f8275034e0c74562821b2902040c0b4862306ea05ac31081a7063a0c7c30f82750e0e078402f831f26be06dc03d823d0f3e19cc3b7852a847b0c7c03d86c103ce08f412a8d6c863b188c30f82750c2239d47048d5306c6062c4d98981134e26ec4dc84c50aea0c74319852c82f3008c69f8d171a1e158418f8d8c82d74d7c3258e351cb24f4c74488a717ce2f2c5d2833b03ce1e7c35a939d1cfd05a60b5829d010a092c128810326be06dc03d81791c8e3a0470f805f04560d8c06f8169258d05e6081816b010a0a7412781db004e007c0bc80b50192165443f93190046344c687937b0456017c1b1944490ff009c00f80232632346a0bcc61f0c46021414e824b049e09e4013825126be06dc03d802302d221fc21b80cd01ca05e468d487fa6be06dc03d8e8702f203940668431269a394c03d81b726be21fc338879d0d9a38a406f8643845650820bcc0231a26343c9bd822b00be0d8c963416b820605e40b580231a5e03240638595016a030431183751c3e4c6c523416b82f203240638595016a030408186230ba217141ba8a9703860c440b58643063e4c6c0118d131a36343c683836305ce2ca2321c5970c8505ae2e885c502f2030405a80c9018e165454b81c30622165c0b54ac59c0a2b146a84a978c46040c1ba87192636247a10dc21b1ca505e60bc82e11dc9291e7338e810c46187c9fa41798206188c1ba81791c6238d470289ff863e0d8c5d283f9173d05e60bc843109be086a36cc27101311a4e0db807b1cb2354c704818b01aa0d8c0ea89b913661a9c1fd86d884af19dc057421b80be188c081837526be06dc03d87191ce20c7c74386931c520d8c06f8ba507f602bc33b877f0dee50b412b821a8d27188c1ba85d10b8a1a4c4c8840287fb0ff4349899182960c4248fc6230c3e09d47388e871c522b146b54707973e2b241b182551a9d05e60bc82e11ca51aee21093848d27188c2e885c506120dc42014179820605e49af86bb05c2039402f81b700f639c418f81e110fe19cc3cf86930d8208f4128935d0e0e) (ReplayFast.packedGroup 6 0x2ba0c0c0230309059e050829506da0d6c0e294011ba5040e968821e8143059c74b81030302059c0b285d10b8a4b2418582d30c460dc40508e8c82cf040c01182e302ce348c0a881571d6a4f1c081816527c6384c0c08e7b01be3ab403f80231a4613140d8805d255e0d3403380830c461884978818703560bac0728eb100ea48dc1e2831d1d523aac057837f0922495433d416785c6019c081802302ce34bc0a88157048206fc7724241804634bc26286230c424bc40d580e500ea111c772416783020b8c957834d0206059c0a8815704820bb406381bf285638a40dc8e8701be0d8c02e807f01060d2c0c1818725e50d2e02e807f00ce00bc079822305be04cc345877f0cee02bc06f8e8685db040c0c08623255e0d340b384c500ce020c31092f10356039403a831d05da111c714431d80ce107c06682a126410bb608192f1030e0604957834d02ce09040dc805d00fe0bb406f836325e50bb60338103098a188c31092f10356039403a8181088e3a1a120c07f03024abc1a6810325920bb412084271b890bb60308dc482cf4b240118d1b26f6341c68781b906c6059c01192c91a0e017403f92f1030e073c353877f0cee02bc20f84df1a750b8e0c081032592059401182e327c6348c7568e7b098a05440ab82ed278e4bc2176c6211d6a384c71e827f0046348c03181b10436188c0c381ab01ca01d417583ed1d610bae06f807f0d76138c97c867085c7040c964821b0ba21714188862303020dd401186210b7a173c1718d2f1c8e3a049d58e1f1b8e13140a882e701be0d8c6ca81e502ae1a142438ee30f3a2cf4350846b03ae3afc27192371dbd0b8e0818181259217442e283110c460dd4201816507f20b4a120d2c91b5236d40d980df06c602bc338879d0d42073c0c38dd3047306fc97841e581ea04ca0c0c1e5020606047568e8d00ce0a4c11c81fd1d6d08e60b293e30046348c262806701d605446c480f502ae3ad403a83c51c2606c475882390842138c12093f3005e4fa2120c05d05be04cc342879d293506060f2806702064b242e885c503020c2c9f9802f256a06fc751418182060794033818127e600bc95a81bf02ca0b4c77292af0b32194a0c2cd170b32158469f418183ca4abc033810325920b7c0c280eb098a01d40a881812756399c6e38d95050e017407a81330d161dfc33b83ed2592371c02e92af1cce01f49d582411dbe2274057418183ca06140758103098a019c03a83ed00fe0794149818501d6040c262806706260604128815102ae01d416f92af2592188427f85990abe0bac98c83e9044a0c740ed84d500ba06e41fe874b0d8e194c11f8e70846b00c41d6418583ca0a4c0338103004634bc2cc8d3f030a34ec0fec083037e209a0c2c023255e345c21482872592341c02e8d0f036601fc11a80af0ce61e7c32080232592341c02e807f010634ec0df81851a5603cc08383811a06077c022801683cf008c68f41e58206079475680231a46020c311862103ce18fc148824f005e060c0d581511d19079e03f8e1302ca4f8c0d88e3d2592086c2e885c506220b4c0fe8e5f0ac2156c2b18eb90b363ac411c8421015e19d43c686891d1a06c40118d230c2205440ab8d891d6a03d4099813505ca0bb4247922a83cb040c96485d10b8a0c440f3816505a6020c311862103ca18fc148834a83cb040c96485d10b8a0c442cc941f0c4607941b982e2898b013426242e382ca0b8c16941e583ce03ac031815103ca48fc262c0830c4618849ee41e583ce0544075806303ca012c03a823d01d6012c041944c83cb188c31081ab25e206fc0d6816505a64b2404186230c4207940d5818301e63b9410d807f0ca20bac05786750f1a1a2409982e71c62158472b43fd8cf21a34057813301ea35dc0708d988697093c017818303562e540a882e2863b372c2048dc085c7028474b423d8aa60c6a10dc05d00be36b20f3c16505a6020c0118d2f0b3234fc2b08d170522093c01792b502cf06fc69d410382064abc0b3840703ce4abc6f68ddb0366378c1438de501be0d8c6f28df300c20a849578de3263e094c29f933683cf059c08192af0b32101a0b4c0672645059e08192af00ce008c311861f02ce05a46918ead1cf6397c3b28eb90ac2079c076821b00ea0134025935704e24e349d2898a8437008c1f68d2283cf05a408181670eca4eca0b4c62302ce0dd408192af00ce008c0b48d2f1d02387c7338a4706c60c7c02580e517522e9477294951dd2161498c8ba282d3040c0b3862306ea05a40f382e3047a05a418f821b01da019c91f423d8c460dd4957834d1cea4abc72c8e0906c639c406f8429036e4c7c7328061015e19c43ce86a1063a020411e84d4863b018473886230c42069c302869285d710842148ef485c7059c0f393b2854b02d405c84de843701340259357274a26ac1fc89ac83cf040c0b3862306ea05a4957861f289602fc05c8437123e012c36c4169a55e008c68b8d1b13fe343a0b3c5a102ce3ab408180231a4603ac0338eb105d6012c03a83e908123aa20b3c5a102ce086c0118d2f0206166477492af1cce06dc2af931f1dbe090421280af02d2079a10dc0611d99079e07582930ce619dc3cf877f0d821bdc37582e3282105a695781df1ccd059e2cc816702064abc98f821b054a05a42d0831f014603ac957855f0526)) (q (ReplayFast.packedGroup 6 0x10a43454b0980a64c42581c1b5036e427a54ac3c1152a01ba575c04100ba034c56281e5263a199a562c18f011d2a5e26881aa948f00fc1e583c113ff2a5403649b39356463c1eb918493570f2c1e89188934f06ec084817c930312f427e476f811e1dbc0e8491f81d6229e027923a913b06e4173813290ff0fbc03a47b180a64de23d6c42f09b91eae902842323e91ea613586308f4f134c31847a585ce05dc97282168f471164263479f83ba393c96f82168f3b01940e080cc8f2b0dbc318479387b201b43c6c6650c6611123c5c59f0c611e2698e92f68f0b0a249aa47838196114a3c0c01926211dfe02893108ef70a540e288268ef307143b44773820a050a3b7c6690d451db618283010bb11da615192428ecf4e440e846fba70219fc99886fb00d91c0e06f818f00821c0a3b2c2c906411d7607692408e070954381475b89c607423a9d24b0ab11d462ce86308e970b7c18d474780660ea239ec5db0c611cee02580e524811ce634592f68e6311ac08f4727838a135a38fc55b0dad1c76025931084e71a142de426f84e618b4137471b85460d7238bc6710abd1c5693984c68e1703a4988466b811e19ac9c0806a8e0f06bc0c4803b04751c1607493788e07023c9e7823e8df7047c24f8134870f16f43428366870b0e1c1c285d88df3094404a46f780d61bd6970852a8b974adc31a430f8b7219d42724307860e172c18746f3a69e0f02375c05f262d1ba6309936a80e3109c038464f80c2193a372c1b126091b8603e86ea8dbf0a04a1043ff80fe0ffa36cc06127391b3603c87928d97184c90f41e583620792363c06326351b1603193188d8306c4a3d46bb836250c235cc42327351ade30c8aea8d6b184c95d46b38c264a1a358c0b725a501be02d806e80d7016c035406d80b601b22b6c6150ad915a630a85688ad718542b545678c2a159a2b2c6150ac9132e30b84ca898f185c263417580f605d210bc05f042d08fe03e823e878301841e0408f80f2023a1dfc061077d0f0e03083c2843f017c10f421980be086209dc05d027504d602e8134826f017409b413980ba04e2099c05d0265090e03e82428c6b184c31a43218c320c82266c6170999132630b84c8864f186419343258c320c92191c619064518de30986368c77184c31d46af8f2a1e22353c7950ecd1a7e3ca87388d3b1e5437246998f2a1d6a2c4c7a50b111a4e3d286ca8d231e9434c45578f1a155a33fc78d0cfd1a2e3ce94528a5b1e7429646898f3a1de2342c7050e0519ee38286f28cf31c1436f46778e0a1a7a33ac7530ea119ce3a987468ce31d4c39d465f8ea61cc2329c7530e3d19463a987168c9b1d4c34e464b8f061dca324c7830ed119163c1871c8c871e0c38a46418f061d722adc7b10ab518fe3d8876c8c7b1be43c046338df21c9a30ec74b0d6118463bf873c8c1f1dfc35345318f3e14c2302c79f0d5d16f63d6861c8b731eac30e45898f4618722c3c7a90c39158e3d3861c8abf1e2c2dc455b8f0a16e200bc64d002d156632480168aaf191400b45318c82005a296c63d002d08ee06c805b047514ae07e805d261d08760d7821c8a43019c9f944c58c2e1ba2247c6132785091e0428246813b020404e422380ce088a202c0870809089e0338226844b019c112422980ce08a2127c085049d0926042824884970214125448d810a489a126c0850499121e2ef8486828701940a140958102025204dc0810135122e2ee85208913177c24644858bbe1222223c5df090910fe2ef848a80eb018c03a43f38bb6183a0bfc08302fd05f6041817c8307020c0c1409787e6025a209c0231a7d101e0118d368807008c69943fd804634ba1a7c0231a550d360118d268697008c68d431d8046345a176c0231a250bae0118d0e85c7008c68342d38046340a156c0231a1509060118d2284772564035421d80f603dc0c481748437197c3c686d1284107ce06d937483470ca413841a1834618bc0d041c78502037c1b182ac830b08ac1574177836e017c17386fa815f0d8c15840998102094404c4097814217442e280972592161a04bc09701420a5491c835e812f028414a85d10b8a025c18681c106b61ae405780a1052a17142e88097061a07041ad8331030a05dc3118621034e18440a293a5140e0af44c5857b26d228140a6928c830b17142e8830d01d6020402586230c4208720bbc0a10b8a188c31085cd034e16642a1823b080e15847188e091aa639940c5852f07f227aa0b3c6f90e3502be0f3809785be028414a83310c461884308836d06b602ec0e280af012e18fc21f81a7003e1c649da8151274a281c502947708264da204bc0a1052a0db41ad80b50176188c310816702ee012c0a881a5012d05de050829506da0d6c05a82c30c46187c13b416781420a541b6835b038a1c62057c16701420a541b6835b038a02eca0093770436188c31080af0c7e10fc0d3801f0e3205449d493a50d121e3434a81770dea352a0bbc07f01fa0fe40bb41818f3a1a42057c0a1052a0db41ad81c5030202bc0c282851ca506160508e31051a07cc2cd8185069d02be050829506da0d6ca00818102ce071403f8e710ac207cc2cd8185015e388c2068d4e830b028414a836d06b6188c31085310d6d02be06493770436188c31081a7038e05449d493a50d0a1a2c3ce877f0d4219dca0381cf2672) (q (ReplayFast.packedGroup 6 0x44fa3f6c4bb07e51f4e0408083034101de3e98077107a219405e802d044620243f68211114a151440c47ed907a0204042912104b23fa23ebc40922651f5639a849880ef1f4c3ea87d700ee1fb425f83f310aa02fc05e80bb0bee214c2ca835f10be16141a291a28fdb1f4c6a980bd0176021442387ed046e0d7c3fb834522c9211e3e980bf0176020c423816d09be435a423c7d31262249405e80bb010a0d7c8b240778fae354c03b87d310b21fc40468847046e255a423c081010a3fc241cc5f30a1248aa418c11b0fe11f7e12e8ff08faf1f5c19587d3017a02ec1af83728faf1f543e980bf017a02ec04184d706be435c8d08345126205b43fb47d590ea020404187d50fae0cac73287de8fc736d427347df90de116491888808fab05b441c8e4b0c3221cc91684c4868712fc1f940778fa61f5403b83430fbe1f8c3eb47e78ea607923f1c87502da0204041808d1f951f7e73d87d30faa17a42bd86190b7a162433c879127ae180408a849b02b90d0e6a9834310f1096e2af808b8cbe11b203bc7d50102020c03b808b04b60cac732425b8faa01dc3f3861904b61e8493987ed0fc613a61fc921484b715d43f6408b81160d0c3e9808b0bd2186404080850fbe12ac30087910b12098c12d8ff086870b3c30c80810106068408a82dd0cf23a22045c4e10c3202040418e4b0fae022c721886f0b72197c0d081151d05022e1958e7480ef1f5430c80771c961e84939887502da131443940779cf61f4c3ea85e90c32021c0408077010a020c2bd85b90b1219d43c88601094a243c16782371cbe43248438ff122ce0d0c1a0808b0316379421084e88fab1f4c41c8831108e21343ea80810056006c041812902362146819902703163eaa426c5e91aa6214425586010f221cac751483190721f4c73d80bd010200b4041884d0446386c41888391cf602f405d808302da419486182e706be434270dc84d059e186404184d30faa05b47499065218616f41738e5290631f541958e1a8fa70c6441887d31d1a39bc41c85e90c323a4c9f84ead85ba3aae33c879b0c013a8e040808303420454743884c9d2715cc42a4e8d8fa620f4737c3290102021415e8e6e91430b1c16e47d38fa6228273ac081010639962698e1b824a06a26a9c32b1c6922860fc8808903307ec45047d3810202140418e8d1aa607e43e9881902da02347e34d539cf63a3405e802d044608dc749836d0c3222043f68e651c3604542bd808d1aa616f270dc081010639d470d4e939d263a347514ea98af62f9a751c2371cc93a4e040808304b2094c7e44925846e2492732ce650fd93a360408083034204549eb86790c323a262bd85bc9d0f11642374e8388de116443a4e8188de39fe16e89458cf21cca418c94503f220c24a2c94510b139d673a82e7204241840c78fbc928b0ca40408085106207fc13b8581128939ee05d802b028514e629c85d89ceb020404190b3204a063c7e24e6f8afe09d2320c5870c82146a735c64b0acd24c6498834510e925364a685669ccb05b44924e618c32162272fc6191bf1386e04080831c27384c70d4e578bd2395a709ce13206a06347ef4e5d9bfa1b8a72cd26f0f69386e70d90b69caf0bc430086570f35394e33d83229c9715d44404e478592491a721c86f095621e271ac081010613440d34e31831e06247ea4e2d8d5e1ed2714d2890ac5388e69f846c9c3f18bc1bc4e1ba052063c7e64e138312062c7d64e0f831a3f9a705c29903d20892704d2e10265381653d839714c537fe13185889bf315d411b87a127060c820f8c1ef03e217626f8c705065a4c426f6c05f03ba14b26f4c429070214bc1e14de581fa36726edd1ef09c6443a6ebc0e704d24de26e9c1bd02f9372e91286029b8f0e6c1ca88dc9b8b10342048fae9b834fbc90c49ff93fe0efa3a0c741099136f60da80fd02e91d8e12a81f30ec6023a6dac6750b711cc602387308b2315842c84db1810a0a6c0664dad853e088a33ec3d708d619f40364da981ea03f47d0467d8cfa047a6d2c57f26f13686298865c9b3b0174a1d4d9984fa077c129823e9b2b032c05c8225003e01d20ddc1bb0212050a6c8c1b1266604e26c6c1bd05360d526c4c0e726f135ee6bd83789b03149424b4d7f86620dca6bdc77b09fd35de10891309ae7115c24e846e9acf115c6b34d6d891e139c6b5c6750f71359e24e848f08de1cb43da4d63897e358626884f89abb133c3184d59899e111a6aac10702f9354e33b81929aa315f43184d4f8bb6352e196857f0c610ebe3098586874b0e9401083ae9a8f014c1c183a69a7f197c2dc4d3b823611d25cac571172934de39587590a3616cc236463f86720c922b4c5750f4218fc2b44d33858e0cec1784d2f8b0e192c2b54d2b9a3e11ba60ac07b00fa3052693c74d09c9348e2f18d1f8cbe346e3cc86009a2f4a243a14d138bc61802687c29b06b5342e28985110069341e15b948c9a0704942434cff8236064a4a6c64b0b0d247648e8573129924764a6861500f601fc03e85b90f4219cc31f856b0b66133448e43278f420b249c18326999b19143a24cc9857a168a60ac2c9064d2e5603f807d17292f9e9f78600832301ec03c81cb03212f26262929f0e852ea6217845101992e56282856a971f11642664b7f85364cd25bcc05f0e1e4d441ac8b49a6aa003410c4b2980fe) (ReplayFast.packedGroup 6 0x3c7c771810305a6415c0318f1f07b2416478e83c50f7d0b4e031810320b6019478a82d29e2337c43a842d39e72040c0318f1f00ce41042d08f172091040e0818f39078a0b4c7408f109e2f08bc40d4f11879e019c8218ee3845a206a169c3c502060f2c81483d1079e018c1698f3900ce019401480191e223c5c811904320a24174277903b01b206c425b8ee3075618c428a803d03ba08b4727865d0cc21814307820703a2075c128818706c20cba78bc06500c63c56279815a9e23417c82a87bf8052006424ac4b7074d11c6300855b0f1d040e0318f1500c6019c78b8f2300ca3c446808f1905a60f1402c8029003206c40ad849b204e13bc27984bf096e3c8478e8423078e03841d58ee30a3a18c40ee84951e4a14bc14684710a8617ec7808f1b05ce1efc081449580c601940ad84f31e423c7425b83c5005200641d580e1078e108c25f849b1e2212541dc854508e112562c1806300ce3c5c0328f1100b21f1c4888f9b0d96244a238c94f11ea242424984951a3e11c2813c0631dbe3c8a79cc3c5018a02cc03184e10882409c79c84531e411c36386935124964d5400581349e7313841e280c50166409c2298f38a15f1fbc0e588ca9e7311041688063215e3ce47c950af80c61104837c1551edd413e1db8218a04f413c8378155204d41be220906f07a240cc85742e58d760b9416e50afa0de0f4422082d100ce20b4843c22d046245642d0912ea0df0b4479c844105a2019c8fc91530b42463c1179034a0cb114c8fc504f88820f1406280b3209e114c82b504f88820f141e88e8100ce410c168822d206b20b4819d2650c0d40a601480190bbe17741d58d8aa04f11041e280c50166409c229904ca04f01940318161078a0b442618481078a11047409025a36240861e591a89fe308bc8b94e8980ce44d42d08e889fcf12042614fd5823e119c261478181661e027e8cfd1217606347f14fd1831e06247e84d518bba35427e6c5e30c693f2613582c29f370b9c1458d909e7312bc25189109e270b442614f0986724aa2780c0c301823c02783c36b06353c061b5835c927b207c78a8f0303163c4a40fc81f1e12063479c481f831e0624783451f8a3e0ea2168c81f127a183416884bb078a018c01480191e023e6c7b64f01878a018c0148019079e0f1c78047c3878a18340318029003212ec481854b0a9e24d41d583b90abf3bd47b642d1927a3f547e6855311a617d425d88d108ae236c3068fe70f86207c033806500c601640148019101e152c2a78fc911ba0eac1088503226a3d2483e8e3922660eec06e812f0abe00fc1688da100d93f562a98065127a18343048067061a0b1446d84bb11a2234c7f386dd00ca018c7ea82dc952b00540038a949fcf0194031865f1fbf35cc7eac11502b13f36260886a9f93130446f4fc588ae4a627dec329057a0de27cdc3cf07aa153c1d591a49ecf019403181589e033c047b54f1d9e3a0f3c1ea904e9e3b018c78f83c71e393bd61e783d523493b8e01480190a3e0eaa751c5810c6124f676f893d103e019c0318f9922b647fc1e7822d1de924f649e92950aa63b8c40f8063005200642a78ea3079a0f641e983a91f013c062a783aa948f0df45234ee38aa63b8a774c06700c63d34772c23122513b8e40f887700ce236c27190eb00ce0194469849120dd21de0338063079a0f647a6481f9dca0c5c40f893d10ee0314059855308a6019c03280631ea2420477491509d63019c0318f51046244b249ec81b1dea128c40a4877927a152c43b84a31dc524f62a585531d61207e7728317127a3c042a9881e9d1b08ac1168f66903f019c031854f1d1a3d4c8ac85a10b2e00f440f912f22ba08c406d82831f9201aa746c54f0a96018c746822d1f7a3e4a746c801104a08547e285971f3616847468fcd231d3e6e0318f9b0a5e3e3a7e6c0db103e393c7e4d443055d3f160608065215e47e4173852f23b21c6c9054fbd80ce018c7a985a11f7921de43b821112693ef61158f669d4721ac2a58ea29e030c647724ef58aa6203a778c06500c63e6479b84911f213bb619d91449dcb018c76f8f73127a3b7c7724ee987a212444694ee580ca470c8da909d07a212442a988d29dc72424438821110293b7e06280c109b93b6e10f92e5027524f630680c50182019c26e913d127a030406284dd0c1a46fc2cb91b50a5e471a49ec60d018a030426084bb09ba00a400c854b0a9e237c47a893d07560e648d64ed786761acc768c3651d9b1a143dd4ebf8c623ade26983a69d6b25149eb4eb190d63a8e10888de9d1b20541dc880e9d13018c7b6822f22e93a0e2f8871725313a0606280b308a539ee06280290cb139d625384a5101e113440d4e6f8c5209da004c6610e1a0f3c00483be9ccb09fc375464f8c9e0862729c37d07920efa725c28d0431390e26984469c370a7c9594de5817202dc2ca4db583d6088a6aac1b501fa04ea498c285043d24960868142921f039403a458f847e1b2431e858e914b0e8c24548818332355243cc64b0e8921d6014801927be0ea2439c06500c6056a40fc20303f2207a437c067044a00b406648658ce61322423c577108d217e1cc88558a0a146a429c5a90b563a02426c4d109f5211e1cb851a907b159496b8634883b161c322841c846b007411a481986760d9a04ec0530139202689091370ac2)))) (q (q (ReplayFast.packedGroup 6 0x36401d87629e2306c406c80c301661dbc3f4876704a20cac774c2c30df5213e0818065214e3f04220884e9d130304012819b02f9213e0618065004e063c3f4832d0492213c12c90888d471a8c0d880652156040c03181151e2a0eda351c3c5018a02cc351845284174cc407a81e50416155a3a5c74b15d52a5e06180b31f911bee1168ee88d4710f40818f5f0d4a1a8c799938101b200ec031834f00ce0194a0d907f1c8203d437d915309ea3c42351c1030876045403280630d462a5c7a3815b093612dc25f87dd0fc21fbc2f386010f2e190c1ca83da8d4710f408180d900761a949c0806b0d4619a4031834f0c5a18a43178f65158a09447448ff11c9e3ba27f8c0c301661e541614f6580ce3fb40f985a11ff93d7e270843d01b207447a3c0c1030e00940818f331e8b05f47e84f33830e1e0221ec063078a3d1c7af8f8d087a3e3c1e98f8109fe1f160148019099e0e9a21ec1031e8e3d7c25b80631e8a018c7c680e100ca3ccc0d880f500ce3d341e2802900320e9c7c088f10a8a016421e83950f8a23d4408820f04224caa7afcf4700c634a41a78103022a0f140628029003221cc27a84b7074e3c447c08f0d0cb210447c54f5180ca056a7a3c063018a030426b8f909e87128c25382d112713ce60318f431e8e0f1c7a24f31878e3d4278fcf0f078e3c2a78dcf5f078e3d92783c06500c63cc41e38f3491e30f144784f0185ce1aea3b3c76700d51ea606180b30f2a1ea41614e7d878a1efc1db4e758182009495a4dc7805200644d9c47f074d26ae2f386009103072c276482981b608bc13f868b1b3a196c002806a876f0f1474042e59d9e0b4e1ea8eba82070f1408182d31b8e3fc417283cf07960f4441483b70b4213fa414cf1b23de13c48f543b785a6371c27f8dc71fe20b9441483d10796019c03283b7221a46ac852914b135603640d886bb045e09fca0582df1e02473243ac1e10dd50ede0818dc71fe20b941e8882900ce01941db90772122420c117827f00ca0f44033908303ba03640608059110241b403d81af1c9e196c985904f0d150ede6e38ff105ca0f4479c83c500ce00a400c83b7225e43ec06c81b1007a08b40ee8e4f0cba1984302860f03a2075c1b0887504a2081c28a83a890eb061c19743b78206371c7f882e507a23ce403380db076e43bc0d8803d046201ac330860f03ae0d841b1914301860304033888106aa431416f86f6876f371c7f882e5045e09fc1e883c5005200641d485970a8a20943de83b70a5e1b9488f4829878a0f2c1e889b310ea20a24d9d0231d8521d6011875090530f441e583cf00460f1401480191dd647ac28fc51f0c610b9608182d31b8e3fc41e282e510520f5c1ec902723c120a61e291f907aa409c8f147fb850a4d8a172cff11b8e1fec88a80d900ce454c79c82e523c600fc414806b045e16844d9482980ca42a488a81b101b2019c8a980c501820164014865b0cc2183c0eb83610b42463c13f86bb06c60b7c8e9871b24022ca432c91f285cb371c03287fb21523fc488a806722a610ec1c783db0e264a942d082e5231d1fee6e3806500c61fec0b04805845a1e7a3fdcff107ae0b4c0818dc71e3e13c41e28e7d0ff6201443a90290a9e20b473a8814900b030c060806700ca442485091470d760b9c16f835523911fee011806700ca1fec88490a1228e3aec35d82e70ea20dac8e447fb8b3a008c061802720463c443a8924f20520cac12488050ff61f440468829046e3fca73ec5970b42008c03380651cfa26cc894908d21ee464c3a8887501b206c4146854f045a1e7ca0582df1e0e460a814c2a7045e3ba278fc3c523fe0f5c78f91e4a04f3c6c27f4ff185a6040c6e390271fe13c4605980191e2139961158e64a04f031406084dea04b4a9c45043dd8c860f72811c0290032177c2ee83aa9fe30f140318f991f220f247c38f1f89f23c6e014801909060e9a6e3c2d30206018c78d8dc709e605547b94dc782060b4c78d8f1f1b8e055425b83c700c63dac3fcc3c51e2d0c763fc831c9f37031403380630052196404bc09707f9371e0818f1b00c641ba478cdc7072e23c278fcf1b1e3e040a78dc2d302063c6c1e583d5071e3fc42798f9a9fe305548124f1b85a6040c1e28f1b09e6055425b8f171dea46a2755ceab27ad21de06c806700ca428c8a481b110ed3f9e88483cf22153e6e0aa91b49e370f1425b8f1a9e3b16848c54f1b9e2e05548d64f17805200641d348778ece393a169cf3905a621dc78b893490ef21dc1688103078a3f9c79c810305a621dc78d806700c63c747a48f6b078e3dbc2d08f5d1e4308ac40d4f1d90ee05540814f1b878a00a400c8f1b090215141d54f1b87960f3c033881b02aa409489985a11fe121de1698f3910ee0f3c1e88f1a90ef0314060806310ee13747cc4f178772240a169cf2102063c7424d82d31e720b4449c806700ca055477a9025226a426487f89030b42179c8ba86011e2e1aea792c32d109d3c860818f1d1e3f018c0aa8f6c9e3b018c78e88771f1d3c7616983c5018a02cc43b91e307aa4192169cf3905a224e416981029e37019c843881a9e3316ac16e48779e720b4443b89389e2f1e4495288a085a70b4c43bc4a712050b4e1e280c50166114c0148019074e120416980631dc63e3a169c06722a621dc8a841039e72019c03181032082) (q (ReplayFast.packedGroup 6 0x643c041f382620ba41e581030d063c5407a90f50c1a07cc117865b263a20b444e92b1106504c601182e90796040c34183c5018a02cc02c81310f8a114c014801909e612dc1d38f1c8263008c17483cb0d060f1474084b70d0613cc03387f92299008e17483cf0796040c01d80230d063c541e28e1902621be421e80d90ece1f443b1806b0d463ac23b1c3cf0796019c3b191488fa303641e283cb079e386401180590f8a393c3b186a3230d1d8e1e2803b01ea1d8a3e2c1b101b203d40f9822f04fe196c9c0931d26161b041dc83b516911d9e3b383cf018a030426e901c8ecf183406c83c507960f3c70c803b004603d40c787670f8a01ac32e92d91fa91f163e28eb08ecf036401d80f500b21d9a3e2c78b0b3e0dbc7f8874b84a21d2a3b3c0790ecd10f61e283cb079e00ec07a806700b23f9c876843d1fca01e4068876783ba1d9c72783b11b4110f603390ed007608b40ee843c8ecf0774116807901a2393c32d931d261637b409a83b30152086237cc10305d23c54341813107960f1401480190df226cc7f346f98d060f146e386831e2a18341e286f909a6130a37cc6831e2a0ba41e583cf0c1a126c08180b300324c44809818f0fd240cc3f74131879e0f2c1e281310f8a13bc8f64131896e13841e283cb079e386401187e102621be43fc910b0f162a5c809818f10ed1be601d80b300ce00a400c90f9230e44b406c81b1075614541168e4f03ba1d9c32e8187031e18147ff86f9040d04c670c802300ce0c4c09887d1045a44b270cd0231d811f461b7878a82630d8401d80231002204440a813102361f4411d832b1c421e2c87c47e1879e1f84153822f1d611f8625b80db007601ac32d930b263a03d403387f9079e0f2c8a4910b04fe1b040ee83b904311f2623285d88f87063c0c48fd68d07040c08a8872887b02cc014801907524de421e851504a21a0c30ec61d040d1e0624a84528ec7197496c843d816600a400c9311074e061c3b143f784ba023a1c8c399093e478a174c43d0206019c17490ff21d60fdc87b83910df609b411680b300324c4470c8063069e0f1406287a909a2114c40d844122251bee059801926f11a8e2cf87a88723019483980f500ce43ac01d83c500b200a400c8fe300f203443518e4f03ba197429892d90722047c8848467074d1a8e0c38fd1004a03040be43f782060ba421e80c1004a1a8c0c38f45020610f417486a3030e019c87581f30cc61b5413f822f01b602cc00c83f701291a8e032907301ea019c87581f30cba4b6401d83c5023e119c78b839522110ba6081843d00760f1403380650d461e0417486fb015206c40d9909920fe429c84683d507b211040f9822f214242a432d865d0c1a4c2c96c8f1708ce047c00880f9042e395c25b89388df710f408180d900760f1403380650df64544853918d01ea07cc117865b0ece4c7427086c11e863b8c8fc46fb887a040c06c803b0882074435293810df601aa3b1c467023d0ba678a8ee9088210f41ec83d50fc21e043b1810301b200ec1e280590052006478980f503620ba41b681d10d4a19fc998811f03ca119c16f83a70636478c25f87c285d31d8c3f0843d1dd20f5475b8103078a3c4c07a878101b200ec3e48467023e0ba43308e4e8f930f14081843d0f023ba41ea86a30ec61f8475b8f1301ea3c441b081b101b2018c1a780c3016601640148019058615fc2cc83a705ca47248f3863105160b9c21284d1265611043e44eb780c60d3c1e28067005200647208eb7228d3c4e031834f00ca00a400c8dc321423ade75b878a9e2300ec0d8822d04753ba63f087810ec61a8c21e81031e220f147744f119d9e018c1a783c5005200648fc859f07ae18c475b91e08fc31e04351843d020604541e2806500c6056c77487e11e8d3ba603290a700ce454406c8e4f1dc706c407a80d90076197433092d90c1e047c0e8846709c23c4a3c0c6a302060304012818703121e040be90dc8f03040c0c781870166019400c878126223f023c0c1870206063c059806700321e049888fec8f0306c40818187004a10f41ea8ee307b2063c3b180d900c60d3c1e287812022357c80c8dc70f163ff4774822f2816374c8064ee9804a09fc1458dd323053b8e0c380b300323d7a3b1c6a3087a040c1e280b3003218bc3b184ff1dc63ba40c381891e660f547888f5fa6223f42799d0171d124372774c6a30c5e1d8c27f84e1087a040c06c803b00ca1f8479990a71dd206c43b34f33887a040c3b186a30c5e13fc3f08ee309c2036401d83c500ca0f547888ee900d6198430781d1036206bc8344ee986560cb406180b31dd13c4601480191d1212548084ee38d4618bc3b184ff0206045406080250112063c3f08d1ba56a0682427c33925611f8624d84b7097e1f743f087ef08ae179c24b86711a351d8e351843d020600ec3b18f330112063c4278f1108823b8a799c6a31e2a1d8c08181151e6606847e890171e8f11043f44f338ec618bc314862d087a018c1a781031dc6110440d86fb0f2a2a5a771c0d90076030c060806700ca454485390dd03620624116823b0dee0d8416f82e706aa47423b1c43d1d121d8c80b844100ce3b8c7f64f15820604547b347638206063c744884f087a00ec06080251e2211040be806722a2030c0598027065a0cac124916f0ec60b0c8c64763831e) (ReplayFast.packedGroup 6 0x39ba004c0dd00112b1606c81d08f4b0a2c3d2470384fa1c0a038c0dd00e11da6040876890bf15c442f4a9781d2369254ac041158926ce22d84cc8dc30a1c37046df81be1b7a1ffc42707fd1b6614486d88d9b00e436646fb837e1bea4b1c1bf02f924d60e08e1a90b70cec359471b838a1c6a3fcc0e91be11b1e07286c683cb01740f246b181ce1ac22e2c07b00fe37d46f9807d1bc64abc6ef885b1c0217342e287f89263060c01892f1019219640de80a0921f030403180c509be1c623c0c1bf0f0113be29d84ee921b15ec74949038096243a478c1bf02fd123614c848c91df032c32c489d8a5e193a2d9c5b3099921de0198658904b10dc14e80cc903f08ac1168f628ff314bc2a1891c8fd3184c30b892e8fc301fc486921512451a4e2f6863484cb1a4c13247dd852608a23e8c5d706191f2e970806c8f8b1dcc0b147c381d2026a0e3c253038d193e54a864e8f8310dc39347bf83c224c23d4c7c31c1e42fa3cfc4cf090d1e2e2f885e70bda33da3c4c0ef09f919ae01c866a8f03044495a476980c603943b4477d87b2138c222476783ba0a2c10b471d81ca1c723b1c98907362612123c5e3048d19ae068866a8ea308b4772474b836a1e2429546fb8866136a351c6a303f207fc4c446a392c6080c4ba468389a2352a28fc1c106b913d6195837289df171c2df85cd0ba607ac21ec29304490ede0298094876701ec07e81b525f50dae2bb851a85d30ba447784a511d10ba625584a11205040e163922a813314bc72540238d060194031802305d20dac1d980991e52019403182e3078a0314059802900320f2c3a5845309de10f41d3409987660dac01182e902060edc1e283cb0e9603641e7803b00ca018c17180c50166019c014801908a613bc84083a7075211fc28a878b211e08b40ee8e4f0cba19a430283f7040e02647e143b780c6008c0328d0507660dac17182e9078a0edc2778f351b8e11043c58f2d00c601940338f211e550ece78a836b00ca018c01182e902060f1406280b307663ca427a84531e6913d6031802300ca3c54081844109ea3cb428f8f051d121bec793832d03121fa228fc4410206063c12e8f251e8d13d631786290c5a019403182e30f523fc4782832d031e1fa21d9c62f0c5218b4032806305c6019c01d83cf076e4204116907501b2393c32d865d0cd20ecc84787a91fe23f0c1288ac487674c2c03280672102077413f821907660fdc7e18e8920d601ec07b8dec87ef063c1fb436b80463c541748103078a147c35183cb09ea18b41b544f58e9613d4032806305c61d423a5c065204636fa1b5c4f30186030403380650e9602a404f87630366427c84285a106d60d5484982df045e1e7a3b1c06520f11d2e279806520f20f2c1e2874b0166019400c8df10f7e3efa3a5c0d90c5200ec27a84e100ca018c171818f03a21dbc3528251270201ac7f8823107960f1403287bf21151a8e03280630046147c2798f368a3f0f1417480230f7e13be0328f0707960f3c8514495878e3e5221ec47f0a3d0dbe22c846c848f4a6c31a404783ba3992011c683008e0f140148019092a008a098d29d0c0d008e17486830046011c09883c5005200642208903077224d42a283a883e70d6410c4131878a10f41e280631f2a1efc76f40479cf61a0c0118047020602cc00c81311be20f1406280b300c6114c27984b71f0e39d408a8063103e06841ca87dc82633c543418023008e0f1406280b308a604c427a84b70ea2018c2ee88f11a4904c606180c1275e0282023c02305d2018c277804700f201ec78f8e891e7a0f1c79d404785d2008c098806303e63c6c13f8f3901be06c408180f500b20dbc123806300b23e0c1be80470e9513be17480230262018c0f98f1b04fe3c5479c80df0362040c07a8059048e3e0c1be804709de1a8c1b7874b83ba14c2351c06300fa01ec3e08f591e7a0c4c5bf837489df04c413f80df0186018c01383631ef613bc03e824f1eb113be0318f83008e06c407a805906de4b643518395023d0dbe343836f27d5091e17480230262018c0f98f1b04fe3ce406f81b1020603d40598019078e1104123836106c63ddc3a581d1030e063c9888f1e848f09fc06f81b100c6016401381d70d4a1aa427793310daa01f444e82b11eae3ddc12882468e9706c407a806300b21a94277933100fa01ec0f28f571e761be616f8d8c8d47018c01281870312374c79e44ef8d4a1a84998868b06df0ed409a41f380461a0c78a82e90206168479c860d03e6167c7cd80630c5218bc1b78a971fe21d2c78f41f385d2018c01181031e2a16842cc86a3085604c479c81b101ea00640f98f8301c213bc03e80791eae375c78544ef851a030c060806300b24cac16f82e71eee082e1b6835c83e70ba403180231e2a1a0c2d085990d4604c43068f391f360f1c698878b0416151437c82e9078e008c341849b00c63e5427781f3206a206a37cc063003201f403c8f591bae3c3a0f9c10305d201640f9839712811a8e7cb83c71f11082e174802302063c5434185a10262183479c806300b214bc3e58825129e07cc7c18441126a13bc7c341f3851a14bc21580f506fa011c105877d0b2607742ac924b113a4ac2098c06700c63cc47a540238262008c17483cb0d060f1403381f3087a43a20f9c0230b42008c3418e7d03e510f606280b30052))) (q (ReplayFast.packedGroup 6 0x11648375297a4d20de294ac4250512095a8a1c61522854a469ec84988ffb178c3fe47d58faa1e3a5e4c4a5179149be16385ef0d5d3cce2bc85711645333622c84708eaf3ccc93744718bd211c220ccccd08311c5638a8756a51717b422d874124f140d61019034a14307fc850528789a64a1a944c16503491946328875ea50f4ab42e49270a4ef11046255271824a12ec2434ad98b0a2b62937c5050acd499630b86151615495630b8615198539ae2c385051cd521e610885348acb21e42b2524f88e63c6442a5249a5060bc2623c617188d490e1fc8418a48307e45354b178ae62c5a8f4c39523d647a420690149793179c5e4523f8192114a264d273099148ee254928124bd48e61ca8441095248de940836e88cb00bc0198464a45b0aac76b522b872a497a914cb2303f22ad2913c41509c948962d48be6a43f17a49f852198af615cc5604f118a023c42905c57b0ae62bda8c3cc7f1902461c785518ba45a462a902c395209d480600f8033074d479e30b86151975468e2d48e22a1d31854874518d8c72462c87bc57321ed462e22c84c8962315cc2bd8b10a30f15cc63e51838c2e185463a516f8bd217945b1501d990212bc61c4c6d970e12a45ab4bf7858e17a41774beb97d62fda578ca7903f22bc2618c2ab06c930be65e845918fd2fae2578bea96bf2d7c2568b4e97b330c45ec8c2f18d930c6618901d22dd30c66328c7f094e30c28b7cc4f093e3282636cc6d094630da8b2c5e30bd217945c9515d811210728acd1db09c6441a0d4c083010206a28a6c6170c2a333a8a4c6170c2a30425bdc6170c2a2dea8a1c7a124e6488a896c57d09152c962b9857b164942fe26990bea23f12942578c449a4f349c90a511580ba4cea887c5730af62c8a885c4d3024a12e424450f9824a06aa87bc57b161543d62f384a717cd43be2be873c9da33b4431b50ed9e3a0cec76850eb894a091a85fc4bb217d43a6309861719a1413e30b904e8d371bf41b4419583961a6c0ca50dd893a4a2a86bc383080943462bb85b8a18b47b48fd83cb1f2942fe09284888d371a6c33b926b0b7a16c416e50bb894a12bc62050b38676123a50cc20303fe2862854c0e70b45429e10181ff144142962b993f0a14707fc50e50a18406285a84cc5e50bce32c2847d2250c012bee02a83a895c72b8c2538afaa11707e454e50898972121a843c1cb1031420e1559232a10317a483fc573203133262bf8cc8a0ef4a7430150758afa0e2a839d2651a25372e2b88dcb10a941be22d8c6ca0db3ff496b9050a0d70e6442f808b81161d7a834c4571939283e10181ff141d41961118542a0bf144c245505d89520e642365059893613f282bc5e517cd41462c285eb0c69413e22c8e2288e30b1c2385049873634da216c42d26f9410e2508ca287170e2c2024f0f83963c3a725c5731c9541060fc8a7a930311344c04e7f9cfe11d281ac1ff14453c4e24f84571e2540a610883b9225114ce28485850a653c867908c7a9dc719d4338865f0bda3b8a4e0c4ad09562702771c4571dc539ee73d8d72a04f115c811cf131141407625084ad1875406630a93f0a02f15cc30a8e4aa027115c237500d8b0e192c7fe4fff894212ac64f4ffd8a1216142b24ff38a0a18543204b178aee15ec58b4ff1822a214a7f6c57b1bbd0e2e1c5838309153f9e2458551074d3f8e08d88529faf008c4354fd5894a27327e4c1cb070d3f0e2828df387360daa429c8531be53f0611583649e1f0cec7874fbf8ae6371a4e2c50913893ac61c192490cb110b62168eb09f37184c7cbc5e31f1315dc9f84f7b823640927b2c42d0cb13d8e36e86790cbe16f42d784729ebf37c42394d3f9a7e11d27acc4571c513c7e78f8cd89eaf0e6c92e4f4b873615dc7114389871219627a3c6150ae616227a2c4a113b93d0e18d81589e7b0a8c2d14f3b894a326a79cc5ed0dd13cde064835c9e6b4a8427346ed8dda178c94f4f338ee21a6442a4f318046239a794c02311c922d601188b49b43179c6d048ef805e00c4477824e9e2f031c0648f169e4f0a6c0de835a9a4f18e46934f2581da01d2790c4a518cd3c7e24e8ca89e3b17bc19d86369c8f18647234e6f8c2a14242f58e6e9e370ce473c92710ec93c6632f875e8b671e8469792730b653c5e43b824e9ceb39d43da4f15894212b4620471f858e1c7c4504df38c021e44952872b1be53c4e4a2846e9e230e3c2454f0fa4ee2282785c6131c953c1e198927c9e0b16242b1879124d63c643014ee983960652772cd3f08e530be25284af185d3b8e2368497078e139276fc11b13d93ade19892b09d6310d42d147c58f8a0582749c0270186093a15dc2bb04f120e630a82c710713a2693186069cdf39bc2b647fd8ffa1802299c3b90a6515b628485850ad93a0608d8d729cfb0e6492f4e7b8e6619e44504e75a7ce39e2737c6af0ee1393e2b1926b1141392e2c487911cf1364602e8d909a5f18546974e2786260c1a70dc4a90956315a70cc4ab093a24423ecc0230fb1383e01188d09c0301d40ac4bd9895212ac24e8c4297a72f4c2c28bd89beb3bdc2718e269bc718542b88de29be711bc6f8c5b705b90c9e30c83269bc714146974ddf8c26178c5f34dc7a7de181a6d2c31b1d3d36862528be68edf034c3b74d4b8386050a3bec0dd0ef91d2e06c874a87ef037c1fb4b498c4a) (q (ReplayFast.packedGroup 6 0x32c382470796ae0a8c382c0c906260d7a132c50106ea16842778265257d136e58684db15f11aa658981f91545101e5888dde84cb0c4c15383610256053c3548f5d080e1c148878b6715b217bc16382f1241a099437147059eba459473c87050f1e0b1c9244407880e2c445788f0b18da0d145eb46a98d5243347ad912321e6411c11687068d5343a43548bab221e48349638af9240a2ba25d5d0e925c2482c87b8ccd24311aa658892e1241a2c4a203c40716ce0d145c344078e0a12ac2578345175507562be854506560d844818081030e177431885cd121e079c2458d4701420db41a582eb26f62f4c0d282ad035e101c27081d50d521b5438c831d04a2024413882b10ef2382c6dc431da59e0c725e9cd470142496c9764b5f8ac208fa203c15517b2101a5a5c033005e4ad497680c9048b196405040938126134c122857d024a10fe21f85d309152b365e9831a8e0b2d7c2578b4a89b748e457440938126136c2688acd0936240c27f87051ac20144225849b09be070c0ad4acd812609142a2857d09162b345f68bffa62e2c9a5f6cb2521d2371a566d0e90a022b348878c1b17da304c5f98ba7184a2ffc604845905923a0a5f6cbed0dd1306e3c592ac959b3fb45664beda62a0ce483492f71c452fae1848bd3829e0c425d2c29f04492d5e1518594964336245934ad38bde34ca31dc0e7261d136e049854515a6136c5f590e91836178c7548b2089b715140498ad309b615f42a280930c762b4a26dc0e705860a545ec80cb018e136c2618bd316ad18ee31d85a301d2114c8dd80cb01920d6c5ec84c3174918ee2c18bd921d22f4c88787a1243a18ea569c0930a8a3d748748ad3164a371c98b4bd586720d9a5d2d11d23ba0d8c8ca4b57970e0ce48ee4093848a15f42ee832d01264b0c2e6848a81272f645ab906f080a144c2ea85d3012602441968545120602042be85dd174a09c415b85a10b322fb4277819f033a130c26a84391ea200d4066811325fe07045ea4ba581220cb4134824f053a2e92837c57d048a122a834d06f20d14c7e837906918ed2d5e122857d169f14442454b4b96962d3c2558b56a6370c140ac42458a8a09128e2c5fb238a176298cc573192528ee19c8b2a944f28e4526833314c1289651d8a25144d4c5e0fc8ab8a62b2ffc19c8bbca62702dc05a835aa61f37942d1520d83f22ad411b8a4a9b1333e411b8be8848b014c1228d8924194c262618162a60b12dc27f4acd959a091a970d16517cd471616a91c4a5af019c06192d6a41b091486a857d241a168a86ac0530e092b665748b1309522be2566cad9109e2b3282bc1c302c12b365668585159d2c865698b2115b22f4c5918585163d2b6656c8ada9643184c1238b23163e18ec589910f0a1217ac86a883c95a72b4c5938b21164a186482b520d848a014c6f2937897374b845cd51c585ae00d28ddc42f08a528ee19d8345147545f6011880ea20b0a84112463b8c6a18ec2f58be106723092414c05f105143563dc8675243a139420587a09d7f16a42364245a1ae0912687d13d1ee645f484e86bb220913b622084ec97db0adc11280970c612f568de91bb2276467c8d98f71238a4354146852f036e01c25d2c2710b461e0c1274245865a15f42ee824504e22e9426981250c62028436d81a4974b0cb42be824504e20adc15380531d7e240c2ee83a7006608942d080972586014c1d38033044a240c1c78bed174a0b7c2618bd909aa456c7cc9209241a0a346874ba597aa2fac5d28c1a97ab2f5476b8b7c97db3d745f64d0f81ba2012122c053065a15f42ee824501960324687824e9d270ce493c8efd06490916749809100a6240c040930f09a604941228487096e014c04882691d7e15f49864bd39cf2091c9588799067219d45e9930909c90916092846308ee091498280cca61f09a40298ebf01220cb42be85dd074e00cc127829b01424b0c986c4530b452e9612392b1261a0d145d2530d968e16145a24ba5974a16145d14bd59cf24ac43c783390676487459c9051166d2f4e5e98bd4a613184c2f192b106722f9c220857317654bd65f2858517c14b86118822b1e913afe196857d1d7e16641384ebf8afa177414e817b049e032421a8d0f8066343c0508ebea53323f424e8912a03b116c94c4c1ba5c2306a7aed2f51eba4072982c16325ff0c6c97cc14102b54bde5de8395176949de0a981a097db2fb43038cbf98c6334c64a923919cd2fb63c887990e5619d45f6836f187249d46404bed997e49dc2724b2f86720cec5974b6798da2d9a5f5cbeb17e62ffc2548c1a97d72fac25684ab17d94bd66318c950952339a7aec4ad09563142190c33906412e6e892822d1eb90b6616c8384967b2e6c1a28b3c970f2ef45e68bd724722ed25becb7d16ce2d5c91c8b86a5e31a743da52eb89a21cf2974c21124c14b866098bff24722fca963cc771892110496352d780ca03041ad8306a5a7179c54850998c0639e484c52cd8bca32c2963c395095247aa961c4d10c6139d673a8fcca57f130c0ad52bb803200a403183ad07e13c5663084a719692b7e56f84ad09422b8256fcaed094e2b7a61acf15186a129c63552b387323fca16dc2db08e54ab62f58caea5430a541ae529f897a4f7a94ec7b51e394a6e22584fe899313243d052918bda4a4431a47418bda116c3a08634a0df) (ReplayFast.packedGroup 6 0x17f436088850ffa0ce443046c18bc217fc00c806500c61b02275c79b0d0a1e6433a81cd09d6038c1b4445f81ea117c24c45fd8166206c00c85e100ca018c43388b5058e17f445b84b925563ab22fec5ff0c021e44395806500c617f46b940b3803202cc2f085ff00ca018c43886c1858e3ab42fec1151e8502ce2fd89131212091c2c2890a805310ac0ee86c08033426406280c109ba206c4a085ff06c217840318059004a006401480b309860f1446a85fd10da148c30087990cea078c3fe8247068a0f9444887c71e4623a2448c3610bc23a9c44841e38c021e6433a878f0e6a1e4431c872b00b2244c47e892d106635cc22b8ea90c2e485426284e5023a11c424c849701c206c41c0842702ca25640f1820d0765235601485e10626389c19887fd1226347c7ef40b380ca018c059886d06260582436c88510da3f3443840b380c63e64033915b20de470c3fe91dd06da2d9c4194029818a030426e85c90166019c032806300b200a40128019218e23541e284b922b642c47cc91ff1a061964988817d240e407c870807f0702109c01c80d1036a01b432d92fd263a1a2c1e082150a55235606280c109ba206c2ff85e100ce01940318f310046180412387fd11aa1e443c78799051e0cc422d8bc90c721cd433a8e271606485424c849709ca17f4435852305ce01c47aa50c79226431c25c90cd8046234a863c06722b647fc7ad89090bf621c483787fca133250440d9089894a3fc2681c4d31a0541be033806522b60b9c8584fcd8bfe17f429183610bc21804753c4570f221e3c3cc872b243a1cd433a8ee31ae649749548fcd092e1394273811b06fa06cc21580e1039e3a9c1e04e2780ce0194713506982da13127cec0631f2214bc7ce495980ce018c7aa90c700da06244ac505582362282823c4d3024a42227fbc0ff01ea11ba7f8c02311a6154440a81ff120d3fb61648322929315dc6d0454983fe15244a44fe789723f7e40d806500c63f7c47e4fc1859e0bba7aec583048d3d6e29782468fab1ff417387d513553d4603282e721393cf622b806700ca018c8ad90b123fe3cd43d987b90e5619d4771846d09ca23941c7843b07e13cd62f092790c6a0b9c29788830bf6253a791c28f09ca139c21280e10366095c345860f0cb6073c0c3811b02523c8c004905492830b44416c82d004623942a881ff12813aa62558f349bff3c74978926092731864164855a91b73d242978f6c9037236c40d4933859e0ccc17748db8046236c2a881ff12650ba617488f9093a24e21fbc04107ed2a56269927090ab15c442a4769838a1da24ffc0d315290d0e2fc831706851c3602e932a8de7017438646c18a5e1bcc04c400987aa00fc036400580120f3c92586c1002600144ff469b9d52098630d82611bfe1a6a754c5890dfa09741b44d6b89ca35ac93c4e838f221cac9154e6f82364f5a72fd269252e18b42d143a780aa0e9a6ded3031b7937e625b879e9b730a5479e42bb8396139a15ac27904ee0ad4127409181220aea6a3c13f0619306e0729378964b178c60d447388b211ca0eac1c506b5024e04981d5065a2c9426990f8964b07541968093164a15f40ea8093065a14743d885689a674df40504ba78a261ec2592c57d04ee09e424582b70a26093a3c5c78b259915a613b8279056e093a139c125096e13e40d08781090d07562a281d50ad2443c1398bfe8ad315a4568cb25179e4fbc84c456983aa15a4568884f1a8d15a65688d328a6b12dc27c42738a6a09cc3098c29184a2e9c60982370b0a0fe42b44d89a5ba047a6a3d017159d34ce80b8ada97db0b245f64cdf877232da65fc25306c92f3e30b8619179d09ce309827303f2292a139c273067230c41648cbe999b094c3b24ad18af63c2a510c2330ec914d65688add14422c7c59183390bd614242c286370f6a1eec35386851f8214d265fca4b156a0ce472f4c6d867230c23d8c57d0f611f7e3ef915e985f30bc8b18259200130be129825d1fed2fb619c8322863b0d2c18e80a0817b02c405e82c2880f032c2034bd3852209225d5c0b5247d2e1e06392ee880f02e416141d5812615f40ea84d1080d075604981d50afa134c203c5dd065618c42e6840709152df605b80cb26192d9e117919495b332741fc8cb2880f243c0d381ab01062d2c08393b100aa02841c1803484cb43dc78541d58afa024c19584db0a8a101c1b9833121d207547ae8ad916fa09920eacb67170e2c446ef8ce317ae07545894b87a1d24ac4132440797b2101a56ccb111e162b646718bd703ab30bc66f8cbd046e0b240ea4b7d8956482c78544078126101c2be832b09b62d9e8748b251b8e32fa203c313080d2bc65ab82a326fd1ec600f80331fcd101e2be80930656136c2a284070f622bc46ef816524163fc40d04407880e1aa2578c7b11cf2377c3c8918d24151ec63098265170e0d145be46b181ea04d226dc2bd04f107561fc8e6e8127024c19589030afa17740ea84d30c621734245805320ea028426d84d306560db41a5831d15e22d2c93d44db9f7a1ac49bc4265a21e136c5c386e90b5617ac6fc8cf283ab024c195857d0a8a0754268819f033a099402983a700662bc42be90d50c761ec2132c57d0a8a240c245851315e209949844af1857a1c1e13883750e0b0a6c127426592060224126826506da1c1c2d180e908a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b4415748f98c52189c0d248f5831e225246acc2717460d145a2489d88562272466c29d049d232e2f98211126516ce30a85b290333b3440c48c7918e37640c78d48918f06340c48d4c9187230c0c681891fc1230e7e7818f2171228e4518fb091733edc818818b207922de815818b206d228e81c818b205922567ee81891f9522460c690b4910b07fc0fc8abe8da7158447142ff8c1e1b4a047c229044a0bfc0f540398072023a3e6c7cd090211f4681488381fa04d243ed2a727ad07c60f8824890db07a40b448678a761762430c1b320cd20ce49882ac8963124425847ff807201b23f9c5e90bce2d323e6c7cd0fdf133c25b816309f2056c24383130fcf070c49247d5899e4c123e7c01d0f9d0c8e167832286070c0c17e83768f9f00c41d442d9806600c416c47cd899e12dc3e5d2bd09fd1d6e070875a8f8f45648ee47b783d20a6411147af96f20f0400ac00f002a1baa3a9c4ef09151cde1c192448e27109427246b1992612dc67242f380ba017c17941a38afe068a324c2f30c9201743a9445da662155c22e86b08d830a84114467d88ae1284691846e8c930bbc17981b9026917f671692788bc30d4c1bb45598c921eda2a4c31306ed14a6194943e8a1f17bc72c86b286ff15dc677404986fe01242ac4493810a020413787fe8777108c2488e5285a303b403181c50f5d0b2e042829901990b16084896283c700ec33e40c589e646ea059c72b0e2501669eb89451ae5006600c80b312820b14165881b00b2031441989510046152447340c5893626ac3c7921d004617fc033848f048e0cc42c182d106c20ce456685d50a86228a02cc1e30166250416282cb0936031406084dd02aa01647ae849280b3126c40d802300b21f3c4738833097223f44d587910e5635cc08e811908ae1e3c39a85e71d52126424b81e507761a1c0fa85308927008c033806500c6091c287908521e23d5424990448a1f01942978f9d222e42ac82d849381b2079401d87ca83c700640598941058a126c40d89ab0f1e487401185e7018a030426e8065058e078c309848f2166091c2c182d109260b9c29790aa8927019c0329155210a1494249855a85a3179c24d80671d4e0b4440788df0a86143c1dec1ff11b90b4625c854d11e9078e16f80b312820b14165849b004617fc47384b90636008c2f38361018a030426e81e310350b2e24d89ab0f1e48743c8872b0046031406084dd05a20b2c1de42d1893626ac3c8872b0046031406084dd05a20ef67f388e685a326ac3c7921d0046019c032848f236a44f41988f5b060e21f42a6886a8597019c1de848e858b02cc4a0802311a6244c24d8ddf0aee154448340b390e6006405982d109d6244c16581151036019c03281250fe614a44af85e71d5a26ac16282c70f362214342831306223c1c46645298046154c47342cb9036129416542d18166244c08a881b253223f46b9865f0f32244c4d582cb85a2257a059c115018a030426e881b00ce02cc1658ef105a20ba48ad911d01b214a4837855d85162012294c7fd1ace23e2165c0b3022a0b2c47444eb80ca018c0b042cb90360b4470c8853122102ce16880b3059624421decf5122790b2e16588710bc60cf608a902485970b2c958889506720c4c45c42cb80ce019475b830681670b4406280c109ba02cc49380c501821374165845b0bda0b443098115024a0cf444182c711421b5c90e92730ab618d490a855d12a50b2e03282cb21390cf616880c50182137440d8313215e0cf488e42cba38612448da40b39de217b440d80c100ce019401284a523fe456c85884930faa02cc0c3817d21c214ac34683590ffa08b43b340b38bda206c252806722b6019485891ff09261f5408a80c1004a04940be90e1036a03f4295868726063aac0ba4019803202cc24d806500c6182c0b04019903602cc84480b30032172440d83bd059642ba1dec0b3067b244406280c100ca137483c8491222d0b2e165891085f73b345ea42cb8936340c17440b38bfa02cc168881b0bc2257c30982cb0f8e23e422b84970e6e1a7c39585890e9e489c92e42cb803202cc2fe86c105a23ca425c85fd05a202cc00c84eb018a030426e82cb0a5217ec4a783bd05be019c03290850d82257c3e6881b00c623e417d8331067a0cfc183815521e241140e681190e190bee6b39145022a0bec0ac452992be030c060806711060d7477642cb818a17f406084dd05a202cc4af801909d61f3440d85e10186019403187c711f20b2c441835d06763b5c7bf909f1ada35ac117827f08461b92165c4570c261f342f0805905be17ec4a783bb0a5e14a431a92910f661ee439587870cea35cc7fb82cb09ce04743f347c7803202cc16885fd1e5212e4360c0c501821374168895f103613ac2e4806700ca3cf48ff915b216223e479a87b90cea0aec68187ee8bfb02cc168891089d70b4446540b3903600642f080c5018218043c7921d016617f42fd84dd09d6230c4669051118d13ae16f85e10c021e6c342806700ca018c3e384eb06ce0d941538d0f05f645147bf86bb213d13ae2f086010f3219d415d84eb05be1e3c39a892d08b62f2424c81b50a561b0434383351b791f1e2f0860109d617ec16f878f243a1ff419f833d0d82246c82889208d8318043cc86750f1e1cd43c8863908b62f2490a84e5093201ec21091148bfb) (ReplayFast.packedGroup 6 0x6fc089439380aa04a211ac383075904f61f283a4826f104476e41219ade27fc6a241138c520afc2bf8d071c2e020413b40a98bba177c11a8831057a176c089831b05be02a40908107020a007415f813d072604dc6f78dbf0a56492c33085a113ea50e209ec0d901a24c446a64137857a176c089831b05be02a40aa8107020a20c4079862707260f5ca1c865b0cca4c74319813d27be2afc09b8da702bf0a9c2cc8bc91baa10943be413d82be04f21c9c2bd0bb6044c18d82df015205540838105106237ec7838dcd0dea50e20afc62707ae168427f81ff11f504f601e813d0b42189c2ef84ff13ea391453184ab14d104f66fd86f71b99044e418811301b23832089c0a9020a20c42ee8113004a00ac683841f00d200c400e85db0bbe05842248e9907260eac747813d07aa164a089c0a9020a041c6f38831005e0adc08981c51d4104f600485a11d31044e6db85bb0b860c2c74582231c6e08b40ee87a48153168405485c30b8204f408985db037e057c31385df09f6130c15b802f0152170c2e0813d022606f42dd82bd0bb620c4034815906360c442a682248153057c76588310bba00bc2ed85df056e02a409f814f0212088c70688f91bce33ec6c18e37031208b44ba896d12de25ec4b284570bea2f9c28b8470815303cc2ee883102be0adc012802b1a0e11247788ecb0062007401785df1dde0e4c1d580a88b27199431993f9098502a620f85dd0bb60a9c2cc8555102602a432d943905a700241e78eba8153176c2ee8555083e4c743448c1b0a4616fc2dd906505be04cc05481b90b261ff472283cf05a539162ee85db1c7f315c0ff8a709837148c7648a471db1204e2918c1a872720c401e80f30062007401785dd0bbe0adc12883c500da196c32e930b075a16642a68225072638fc2048e51086639121c9c605007a016c2ef822d03ba081c7738ebb07360e4c40985309dcf02647648eff081210cc7734eef906200f4079815f056e00940158d0708923bc4018801d005e3c8c32d8f351d9e3bbc219854d1dba089403f83811bda392279ac41f0bba176c2ef83ab1d8215542918a471d9d3c8e4188031003a17742ef9439078a0eac76083cb1d9d3bc606e80d91c4111262ed85df0892112c261415f9d9620c403480f3057a00f46d282df027e057c6e68ef10266492c3308f0700da03742d08eea9e0f20c4018801d0bba177c1e283ab0b423b0c1ea8eea9de30b7c054809f0372201475982f71c9936962ed8da49d97126c4188069004a00ac15f82b71d963bb4066813d02b53bb62ed85df0892112c5ec4ecb89363aa631384ff16891e4e06e879299b3360c498cabf159920c600e8025005600bc31382bf056e0af44188075078a16842cc854d07de247c1128ea91a0e107c66c8ead028a042494f8e0d11f23a6474f8d8309c62afc4984cd981e6189c2ed831b02a2052c16f929f168a3bac7698dcd1df63934712852f051a03840d8891d0e192d167658abf8bba176c5a28abf094233640ff8aa2968b17742ed85df093a12945a24ecb8bba2b346cb8d7516cf138c5b34ea98b76170c2ed85c1027a3ab418d81511d520c42756c5dd1d1e3a9474f8db71d2238dc1be84910a5e00a40ff8ca49d5306f40894831906239662d08d3090630afc72c88309d4f176c18d8d1c9cb30484018801d0bba177c1d693111a4a105c67e48318bba0afc00e8031004a00ac2ef82b71a720eb46928409082e34b467e843310624c42729cd411b2e10346c94e1d881a063c70e4e2d9c1609da713c3a51d81386e1d28d5a9a2f17742ef83a48b230a242c84bc59b3a1bcc00983be977f116468b84c6821f043c0be4a3b867628ea5b4cb69177e0ccc6004b73978a2dcc1998c0a9c33283c52c474182da1d026fac317060d36f60758db3809e01d26b6c01f00660eaa6a4c573228534de268929e9a47046c92348b9846e021c0408085010602347fa8fc707f205b445647a98f5222e2259c4b327bd347e259879e9033206442d456587f215cc2b284c69a1f0a1c38648a39fa2228a63fc18b03a131969a883c0989b02ec26e4c338afe1cf2166c27701ce4c4208bc2cd022e0b7213ac6290c4a0214040827500ed309e08d896498372f246e18dbf01ba291a159d44305652f266e485a11b652d1664381ff15012c3e4fe81ff12f9286650c908b161d2b3656685dd0bb62d142558a8f174707fc6544b458c4e126c56685dd0bb62d9c5a28acd08d607fc2bb8ff315192d9e7658a86968b32a425693df18791dae32b876a9607063c3514acd8bba177c53a81ff18cd2afe2ee85df18f627ee0ff8a7893eb0f5c1ec8ec092e709fc10c495f893637d471084e31ddd2566281864092a7037400447158bba176c2ef8a0513f627bc38a89d692a315c47f9494f93ea046c63f48fb8bba176c2ef8c4d1c3630ca418c0cd037e23e20d4c1150c4e18a42ed85df035220c447d4941823625ca499c3a51a49113e313844f09fd24c62ef89dd0236319243cc5f310f124b608389628f4f177c19687a6924f34dc9514747803e1d1a490c2111f81246e311861f04e20c72489c5e724cd244625b8488921713440be49098096306a483cacb03fe2832122c2450706028238ac4590a0a0e6c1b583f90e29217e42f84ad211d23d602a8446912b497422b926c912323d4448889491fb097406a92568da3)) (q (ReplayFast.packedGroup 6 0x7540a28cd91d3d075631384ff0442040400080a90b76170c2ef82b7057a05740268129047609a40cb81d50616369474c8e5b1bce3a2c271831f166507560ea8ea0847718a415f857f0d8a38b2080c10102c1088600486270bba088469a85a109fe34c455f8b66844316840a882211d52366a110c1510bb60af4000831b05ee0bf40338251024237341108eb300ba06c407a81e504d21a1c736936500fa077c143823f0dc201142988dfb06f608ec77580e102ea0f9477b423b8b363d9477d85611dc104860a885a11d51000600480011a2204847268e3702a2052c6bc8dab159a1244720412182ae38da000c00900020484080813d829e3472080c0091a6a040468e814712623402090c001028a052c6c18001029a04040a589311d3d0406032862709fe13e422581c30225000612881010476000409081571b6e2bac0a981571b0504860ab8d56800308ec08080a9057a094416985a1000204f40908d5f1b862bac6c7412181c208d43928723266219a409081398362124409c40018bbe05440268129030e355c6db8e911d3206c427180010edd0b4e2dd85c31b4a08840a8830c8477040400485bb0b860af41288ea71a0a34a467e830d0362034c5758d0102aa34d424881390d1e18cc72c82358846138c1e68444844335a46e68aeb1b3504f66b28d9715d6372209bc4171d1d04060808599001216ec2e182bd061a3a9c48186c707de247c1e28eac82030404134859904421684004813d123e04da09ec6271a0a3454698823500fa038421281551b221bd469a41378442189c2ee85bf0b76176c2a18555253e04dc11a83ef168a04f211acd051a2a34c468081b100fa0384212815f81ea1c3209ec05f1cda3b4c7758dcd00fa1b6421180e103624b4209bc15102aa0fc2080c5990b4200243138d3d12061b1c1f7891f078a4a7c77d8ead02a22d12004c0a90bb60af409b826902020c6c16f800905ee0be409e80d90b4216640af880504430a141468e7282bf036402d8e2f1b56057c7248e5500fa06c4925929482bf177c6d581e50a5635e46ee8197089104f608082bd0bb60c6c00482f705be04dc1348e071c060a1440280dd0a2d002608085db057a04f40a780091b4e05546ba80f51c2206e40af831b05be16842cc8e211de238ac21281748013057c03e8101027a053c01e805b054e03640048dbb03660a1c2cc8bc91baa10949aa938100da0f3c6e1400981b2057c0ef8101027a055409b8251036208846c3828700fa016c2d085991b2e367c21293eb26aa4d949c0823f001215846c582351b2508860d880d902be077c03e85c30b760af42ed8101063604f40a7831100ce0b7c09b8081007a016c05485dd01ea0794343924b0a6219841bd806d078a15542d08599044200d402982d31d5e3bcc767842b02e9057e15e85db02020c6c09e814f02aa0b7c09b8269007a36bc6be8e0703ca0364925866100da168473483cf1cc504f615e85db02020c6c16f813704d201a405485df047617040ad8449030e065c09e8de11b5e39b4703874b09c61684734413d826e01a42ed82bd020209a418d823b0b82056c2ef80a90892065c16f825103be057c7088da7027a37620afc13700d2176c15e810104d20c6c11d85c102b6177c0548449032e061c16f815f1b7637ac759874b09c61684757415f83be04dc03485db057a04040ad85df015211240cb831b05be09440af8dcd1bf604f609e852a82bf077c09b806902b6177c0548449032e09443028da30dc21b24319815e8c0b06cc09b80690bb60af4080815b0bbe02a42248197030e0c6c16f86270c0a2b1435293310272168437a46058366077c15e85db02020c6c16f825109c2138c55f81390d0e4d9437085a11bed170616f814705fa35d46be8d871af20364143880484770af42ed810106360b7c09b826900d2189c08a815b25f2019417e8113047624c477684fe847738947368e4d01b20a14402417580fa343a09ec68726ca1b82080ce0d01b204dc1348e5b03be016c080822d1c6e16842cc80671d323a94212813d0cb650e41e78e90827b0a2403e82510d7e1a2c11f81ad0ac2044c75084331d29040670680d9026e09a472d81df007a0afc153825100d6196c32e86bf0302181410385c1030e04f408a81971bce1b840d7823b06ca1bf495293d705ba04040ba413d99f601a42ed85df02c6126c09e8e8f0a320e6c6e38a80827b17742ef813c8b832c249888e8f0042168474c840508123a5228bc5a11c4104de01e82bd0b8204dc21d80dd00da196c98e85171aae176c18d86cd05be35043be814f1a9a07946a2477d8d9a35043138d69159a1bd627f8abe8d9b176c18d82df0c4e05540a38d691a8a13fc3d28d4c8a2f04dc20b840d0a2e0af42e082510d9a061c09b80dd007a01b420b865b263a10ec05486270bb6177c18d82df0dea1df40948155028e015427f8e151d8636fc3d2cabf036204e23bec137081a105c6c590d71b251bd60c78e1d21ae385228bce8f21ae3a5209bc5c10152177c12886f50efa04a401080550a2e168420281368efb061c36685168deb1bd42d08d968deb170412885a11aca1b340c78e208b8317742ef83c50b421704344cecf0796389a2e0c3cf07aa0f142ee85df074a3aea2c9c4350cb104de09b8ec08a2f16846b2444980a204a211ac0530bba177c11a43e5883e) (q (ReplayFast.packedGroup 6 0x10ac7dd82a1053a3e947d3826f04561b12379c6f3077d1b967d88faf079219b47d180df00fe109c7d5814b1f3e06c42488bc48d8b094c508468f801609ec14186cf1f510f961ac87be87771a3c7d4417781c23e8a005cfb113ea05dc7da842300163e940d68fa301c23ee40e281bf1f5a3e846d4828b05ce1b12168c1971e0505de7dc817703863e7a0bbc1bf1f4207147d6800b1f4a0b9c0bb92e51f5a002c7d286f50ecd07a632d9440838f037c7d1413981b6516a005c8fb001503c62e08fac8017002c1f282d080173e8c7cf8f03027203640058fbb11aa07a47d3803d00d6196c331931d0daa03c47d681c70f6103c60d681bd01e236a409a400b9e06231c01e81390dca03640d683bb00d6002c70443bb80b604e40d680d90dca1bdc9808fa1051e06f47d642d182ba3edc7cf8fb109223ee41dd82f70272031c16881e9049d0b460df8fa11f5a0b447d343bb82721edc7d38fb111f63e7c7d581571f6e12447dc81c5037e3eb47d082d1863e28fa09cc1391f3e065c43f413985a204e443f42d1818e08a429f8fb1018e088c00f80b510fe01d43db8fa700fa06b47dd842b05120f147d183ef07da3edc7da849101c22f1209cc1390a7e3eec7d882df1f460eec7da82d11f5a21d4370c0df0dc10eee07088751f5a07147dc4139816a031c1128229003e0b7c03a8fa307de229c1f68fb71f5e3ec47da8139249a0eea43fc87f13eb3e7c47dc1c31f7121fe7dc81c510fe3e8a46ac0c702d11b9616f87b71f4e0a2403e80c70446007c0d680b51f561b9403a8157078a3ec47db842b09222f1407083ed1f691b9678186e5118f10ac7d8487f9e0603647d681ad018e016c43f82df0f6e08a47d3853f04623ec47dd8fa908561b1c9c09439079e22462d08fb490ff3c0c06c8fad04623ea42cc8fbb1f6221d60d6828f08563ee40df8fa11b521b1603d870c825b1edc03e8fa6805b166c7d4402783d23e9c03e8875053e3ee40e28523054a3e7c2488fb71f72076c0168027019a10bc2198fb51f6604b4298c3e51e0504b61c08061007a259c0388709025a14c2078c02d004e3ec42488fb91f6e1de40e286330d8a03c243ac1e91f4e00b401382891f7621b43bc8fb890db09f43198fa8838307040a1485185020a3c7d48fbb01de10c4a4b48318f6e3e9a409c2351f450b4614f8fa30db20b447dc47b18b323ea210fc1b900ba0b9c006935527124e5c008821e801b002c0068eda8f4b0a7c2248fa48efb09ec14982951f4a3eb40f082e7043e4b946aa474b84de094c1188a108e4709f412982ae8ccb13840eb463381de3ed43918fb101d63c0c0778fb5019e02e405a83cf28723ee4332863327f21372391c4231f611c561b6871a8deb08ac370c5a11f511b6600d808701623ecc03a83ed1f6a1a1c7d846cf80c603ac06646cd830e05f2363c07d050e4d52362c43128e5085e10b92df28811aae1168fab05fa3e92343c6ab0d0e3ea2355c91f1b891a3e2cc8fba8d0f1a1c0d881971f3d1a1e336806100fe1084070868b0e420f9407082351f6d19b613d827d04fe0a0c7d38fa510da3eea31ec14d1f6d18167d4823101c60a0c70582af04a63e9a2c8c0dd00dd0cfe17e8faa8443088435c42b18ac209f403e8d9904a61b249b2863d0d9e4fac2c8833f0561163e144858e8b830bdc7d5453d80fa21d229ccfa71b1a3e8228bd4791f711126297842b01c60eb47818fab02ae3edc7d18235079a1c949a88221078111167db83e582ae3eaa1d6c0e3051a08bc1bdc3cf11390b4e7d0823b835e3e8a110c3811f660df47d787371f7107b67058fa683cb3eac0eac14b029e3c0c1e88fb6839f3e8c0d781bb1f41065e0a58faa82eb14bc1be842b0785055629e8538827b04f47c283cf23d504f61e383cb1f2504de448885082432fe419c8bb8822723545f18333172504065c68c2106662f7207ec0fd16860d145d040fd86760ce459a40a991aa0cec19c8b36808303640e74009806607b43d883ac800300240008d0d000201040ab81211c4901067068001801202a42ed85df057a000416f831b1d4e010402681450252054c6db81871b4a06c42d08e9901c21d6c3558633046a3a42020c5a1057a176c00082df0636360c12880fd1aae002475386271d3201046db814d1b4a13fc66c404193fe19b4307818f0082176c18d85df03621dbc3ad84e11b4a130c1f3813681fb0af42ed800105be0c6c6c180091d4e189c15f890300964a7c498887f1b49000600482bd04a2000403385a1027a08847538d311a0a03840d880fd02b2340417b8aeb01ea07946908cfd0d0e09a49b28d1503be05d4370841f1a12044c0df8d3881fb16ec2e1813d057a00241108ea7020205541858d050b4234c4000806701520afc694842301fa000400482210afe18a47168cfd0b4234c408080670a9a07540e281130866103469640fd836203842ef808104d211240cb8d151a1201f407e870d051234f43bc8d38844304040a980010202055c09e86290afe08843db85211b6e360c13b8e5b03b6017407a81e5008a240c03e868707ce14c4748837d1d1d0886000810102ae04f42d0849b00ce02a431385dd0b76170c31482bf06160cc443f804b0356374c1f781d5038a044c2198e53118e1c543fe8b0e83ab189c2ed85df09f6130a09ec1010012053409e41018b42189c27f82210202) (ReplayFast.packedGroup 6 0x3e9422488d4808f3eac016c2df05fa0bdc7cf81ed1f5900ae150853f10dd00967d18f03004a00ac0164025808e002c0128297104d011e0438fb3084e3ec2015c0a30156002c0338fa50d763c04117802305be3eb4a20871b0cc20d8430781d709c200aa012cfa31e063ea4012800b175200ae20f84dc804b0a841518fa51e023eb200ac0311f62005420f8b44802b3e8c09d80151f7607947dc820b021a02647cf80f101e606c46ce40159f7204ec105810d008e3e847d880991f3e03c407980250056002c00a8fa903fa3ed47d181b1000a3c0c36784331f6601fc6ce40159f6204447d2852f1f7204ec105810d01323e7c078822b02aa005209dc10d02223e947d880991f3e03c409d81d51f7614bc10f8fad052a0a6c7d48fa704561e943fd8fb50d7a1c446f481751f6610047d7413b819604340888fa51f723ec404c8f9f01e6027c0bb81c71f6a3ea40b48297052204ec7dd8fa70d1a14bc1f241d5821a04447d280991f3e03c407982a3053a3eb47d381b905ce3b1a086cfb91f6202647cf800b09223edc086817704163ed40659472821b02647cf815502223e947d882431f5a043414a829b05463ea47d38fbb00fa07842978e64821b086c04c8f9f02223e9411d8fab05be090c7d68fb109223edc02e80f100164d549c0824905a20754117810c85a304447d280f103ba1baa124c21107725104298424381323e7c0888fa505ce08ee04c8f9f01e203cc10d870c82233ee408882991f4e01f407882931f52071c04c8f9f00ba0a7c7d681b90d161a84065800b1f460d8c0dc866509ad04460238fa1022200c400e8025005600bc6a18d410446089429d91c484373ee4018807f1665082e012802b0016033c0bb80cd085e3ed20f2c03100fe164c7d9401596f200541e140479f7200ac0238fa903ca0094005820b048504360ab8f02808f011c7dd810d1f4a02647cf81b500f63ec407880f3004a00ac00582970862082c06680ef1f6a108c7d5870d1f720b7c17387151f59082e02388d483cb071c0238fbb021a3e9404c8f9f1f6200c406582a31f5a0b9c5a2821a808f04347d280991f3e06d403d8fb10856011c0f280cb1f6204347d2852f01323e7c0058291052a3e9c7d6877d05ce124411d8fb91f6e05dca398fb483cb07947d8842b021a3e9404c8f9f036a01ec1058047808e3ea2105c0991f3e04347d2823b1f560b9c7d682490016082a11dc23b1f6109267d8842b01323e7c0da807b01e203cc16f870d03cb0094015800b13e9043601781e5021a071c21e8fa8821b0794124802f021a086a124cfb1004a00ac005841f08563eec7dc82a104870a9406641e58dc214fc0f28fb11f7608ee215821b81323e7c03d81b501e603c438641e5805e002c16f82230196137c7dc41d584163ea20b4c0991f3e0094015800b0ef603bc7d6949705ce3e920aac1b11f45043616f822681333ec40aa80991f760a5c7d482a11f4a04341518fad038e03c47d5814b1e060754a20821b1f45043611782d0813304340aa80991f520a4c7d2805f02123e840b4807b01e2231c9f581971e0603647d1410d82123e840aa80991f520a547d682911f4e0c7c1498fa503c2032c078803126ca090c2b08b36813302647d2802f021604346a18d411f560bf4113854110cd02661158098808f071c29780468133231c02f81c702d205540848fa100f603c49f286d506b202647d686df1f45026614d8fa703c202647d8416982120b4a0aacfb102aa3eec35c802b004a002c12480cd019e05a47d281091f4203c4297842b047607943d746b99f6200ac012800b049203340b48fa502123e84078803102aa3eec297822b1f521b3c0778f031f463ed40d78071166d0556124810d0216350c6a081550b2918f617c8faa849309247d681691f4a18f41158fa928023eaa31ecfb111f63ed40b48fa50d723e9c46a81e1013214bc35e87110c7a3ee41c0887f88663eca370c1771f6a1b847d146b9805e093a31ec41f07821ae41e6863d1e050926124887f049204340858d431a8205545624b45884e2cde32c8fb2966749147d94ac58b2a0922218c0250056002c0678177019a10c47da4249804a00ac005824913eb033c0bb80cd1f6a23ee2178fb884933eec0b48fa5049214f62978fb0849304247d081b702d23e9402f80f1005e093c7d381e1063e09241218fab0ac2052c7d98f0311f608b429e48fb8062107c32c424980f603c49b288c727d505a619f802f044503c6124827b005e088c12481691f760a3c0784169849209ec0178168849309ec012802b005e002c7d2827f050a3ea47d388fb1a0e092247dcfa5051a23567dd887f886e3ee20f6c1b900ba05dc01e88750cb64e0497e931d0266004c7d884230d721b1c29181ec90eb05dc03687b1879e3ec23b3cfad03663e8a319cfaf1f620df42118061010e0f140bb800b086616647dd8fa30c66018c07586cf292e385c14a8fa51f4e3eb429781b318ca1b1a319c087086616647dd8fb11f5e002c78187670a5e3e9431994968ecf108c0bb8a468deb036403646e59c1608947d381db0d8b0a245af4029888a03b42178fb11f46018c00586c51f52247c36c8faf019a525c1be83c9052e3e947dd86f500511b1695e80ed085e3ec4031800b1f5e0df41e486e51f66021c0668fab0cda3e8c06f82a702963e7c0d884910de6)))) (q (q (ReplayFast.packedGroup 6 0xa62c0848a804f12847ab40158c2e462a005c5d50b8e0c22003c0df013100160de81a08007001416f80071f4a000c015886d10610016002802d1f3e00a4781802b019e005400592b51f4200f437b4025863618340ad4007800e000a002c003000a3e94003c27f051a0eea002c003015a00ac05880291e06002c0028fad050221447d48fb5008e01c2002c003015a0012001c0031f6200b47cf8029084610ac7da8fbb004a3ee2001c04100063e9400380058b8200b47cf802b019e02dc0148f03044608a41188fa901de3ed47d18fb1004e0012003c02d1f3e05540018fa5000e00ac06780291e06016c01e9300800f01f49578fa6800701bc01580cf010e3ea40478361056601bc01580cf00523c0c03580ab0006001a047c06f008200b47cf808f02aa001a055c02d02aa3e7a003c0871f5201bc0168f9f0056033c0148f0300b61a2c9aa93011052196c9cb8007288208641dc8fb0811f00b47cf802b019e00a4781807d00f602947d38fa10df24b8a043c06f008200b47cf802b019e00a47818fa303624b8c7d582df06da021c03e807b0a71021e0168f9f00563e8c0d880ef1f6a033c0148f0300b61a2c32d87b1288101be014822d1e0501060168f9f0056033c0148f031f5a01047d282e7100901060378fa900823eb4038c0291e0600f4015802d1f3e03bc7da81b9019e016c3db8fa70d8e4e0443a406f80523c0c11880291e0600f40168f9f1f5a06e40148f0300b600ac0679301008200b47cf8fad00523c0c118806f1f4a0b9c401406f825a01067d6806f1f4a010403f8fb300fa3e9c01580b91a8635047058fab0a7617ec17a83890bb1010616f802d1f3e06e401580cf00523c0c02d868b26aa1a849988071005a3e7c0dc802b00523c0c00a800b1f6a03bc7d18fa90a560d8c7d086cd008101c601480471e0501be16f802b019e00a44028f02805b00540058143005a18f47d6402d802a002c0a182df005a3e9401580cf00521574781402d802a002c19f814280573ec40378fb50056165c7dd402b80523c0c015802d1f4a01bc7da827f045e071c005889d07a2145c7db406f805600b47d2827f00523c0c11781c700160eb404383cf08463eec0378fa7010a0a7406680651f3e05543de807080df00b47d280291e0600ac117827f0846071c1e7864f0a460eb47dd808700de2d5c7d6407180b601c2037c02d1f4a078403e842300523c0c1e7802b04fe08bc0e3805b00de01c634581e880df00a478183cf005600b47d2827f045e071c10b81b9027500b601581c700523c0c01682991f4e01c47da8fb1079e01ba038c02d05323e9c01581c700523c0c03883c500df00f4118806f0cc61b5439140719f6201c404784011f65023e01682991f4e0a847dd842b053e3eb401581c700523c0c02d82b080e300a47818faf079600b414c8fa700560a9c3a5402d80ce00ac0148f03001601c47da92db1f6608c40388fb500ce002c7dc842f059603347d38597005901c601580291e063ec40388523011e08c40148f03007a02aa047c0291e06196c97e822080e33ec401582a700523c0c005803d046202ac33186d50c0a2354437402b80563ea2016cfbb0ac220aa015c5a1005a3ec40148f0300163ed40158fa7010a525c7d28599021a3eea015cfb1011e00a47818fb501e23ecc4b3870f06b204440158fa5050a1efc079807102770b7c0e78f9e80573ec404780291e063ed40788fb312ce1c2475e802d001600aca4b8fbb01060a242b083ff1f4201c40b888ac822303c47d98fb100523c0c7da83cf005a002c0888fa5052621bc01594970a9a1b4c7dd4111811e00a478189670e124d940f0828500e216647dd87670d8a0a54a0840f3884600a4781817700b63eac1b68fad0ece0b9c36393970f7d03c67d88fb500523c0c7dc842302ee023c39b8a471f5d00b67d8808f01e218ac317802d0b3216847dd8fb502223e94716854d0a8a03cc0148f0302ee259c9a8872508123ebc1d2847f10263eda088c0291e060436146822d00523c0c0bb837a805b023c2cc8fbb00523c0c2d08fb5079e05dc203841f00b604347d28fab06da3e8c7d6802d03661edc7d3943927021b1a086c0291e060a347d5836d1f463eb40d9807101e73ecc2198fb881e3350c6a080f3080e167c07840f38b3e0944047841f1a8635042cc8fbb0c62099c7d381df0b1e3ee42b0887e81e31e547d540ab879e1642047c5991f76023c29e8fa4811f22442918e0b1f4e002c2cc8fbb051201f4149886f1f6200a4781803d044a076c20f805b002a05dc1e78fb90866167c7d983810ac2023c20382511c5a1b9419686c30d924d940be855702ce4fac7d0816f07fd023e0148f03007a0a4c11281db0fba016c6a18d41057a02ac3558f9f1f560ecc04787811f4102ae5378a1f0aa24b02051c1eb04490266141935480533ec40518fa90cda065c7cf80291f6a3e8c0bb8445001f108c0d883cd092202640078bc481330f3404c40a39f461b640518fbb01563eaa051c0291f6a3e8c00580a31f621a1c7d940ab9f461b64055891f00523ed47d18fb10d0e3ee43198fb28157247c7d781971f3e055c7db80ab09223ec2055c0291f6a3edc1e98fa309c610940bb81971f3e06c461d84fd1f621a1c1be86f31f6610cc347402987da00a47dc40a3886a0a5c36740998362124437940879f62) (q (ReplayFast.packedGroup 6 0x469c20b90048de7401c8dc841123510ea62698487091211841d4805303551bb61c7818c8dd70b641d443bd84062842139cae3094a2b82117c4d304e608bc09284b7031a13fc27c80530f020ef2372c9c9094226fa370c5e727e1136e073809a8033006426d45d9803217621e1c01907850bd600c82f48477006411d46df8032342a36cc0191cbd1b4e00c8db08d8f00645d446bb80321de2336c0190ef5033600c80cc89d700649104035803200d2231c01908c50eee2b98c5486d71f0c854809a85a34894711408b87360b442d385a901160daa1aec3bb25450ba625f84fe85130ca41bc423d894231120e7cc370736315a060cdf31e323d5a033c615188d01960ff8a3c8047185c917401980ce008c18c80230d760062011c019004620b403284eb09360a241ae88151022203c2f38e830c010196033831322fa19b4400833d0d8d018e2d285af1a55008e11e80231e51009e194821e8047018c369823d0182008c70788d313561e44395802300ce243c7f181f90fb2210419584d1043e009c46e40638da608f4032806310363fc417484c3039e383c3c884570e564aac23746d3847a433411e85e70032019c031835d0fde0c4c08a8023204a21aa367c4a512251b367cc822d22b51b2e08d8e7a8d9308ac68846c7897a21ca0ecd12b04623d3a0e9c1d9013e074a361c45704b51aee25f84ea8d031a0c9bc4517845a41ea259c333197e485a1dec1a50ff20682033c067047b006425986ba82eb0cb413840678046203c0ff88dd0a8a008c340806711ce0ce4445406780ce08f418b802311be239c0ba858511c108f611e80230a2e2394011880f0a9e0ef235ec6170ac517862f0909e8d7712f422686ba85a315dc16846bb8aa24aea11ec23d00cd145e28b80668d7315dc4ac4289897a13aa033c06709d612f400c40679ece04540338f2900ca018c1448e0f02c2126c42942898d02019c794835d10363d9c011806500c60584092849b0fb2234c0e5828886bb019403184b702c1030e25b8d588183030425684a711d1030646984a111a1019e96b8681018603042a9835d0d72152c033833b1e61019e011806711be35dc40746b98aa63f5a355c5f707e51a9e84a91930922465a347c4cf09ed1a3630a8fbe8d0f08c47a944b3899e12ca340c8b50aa2202c0ff88be8cdb179c2f488708ccb17942f48a3485bb3d8c16e85b10b6e3b920c6c4d30911035e06b818d031640ea06bc00303123f9206ac0d5200e038c7fd40d581aa035c8bc46518c520de2327cddb23d918f603c807f1fa518ce03d91148c0b133c24445fb892246422f0d1d5092247722ecc3c30909175e25084ab150d170602e8061211916b62118425084247da2c9c3170bf21fb20dcc4510b4506de0db81b5036206e485b41b78b2606bc0db90708b27218483044db810a2092087c1bd021d131e26d84c7136116460df8433256a00c432c43db9e662c642ba8cee8167127c92f80b307b5163e19689af0c3227bc4f18a050ae61e8493984e883c7078c1b3455f928a3a1a264c4c91cba232a2aeca3b176d15062b989d48a7b45ec115913a83d709f406f81ea8a770c6c0ae4539895a29ca29ac08104dd14c66dc835a8a570894705829304dd135e26b86a48a2f17fc18d44f582362efa26dc4c70d01135e9988254898f131c26b89ba8727496c1c944d7868a264a264c3330645131e19c83331349113e0e587e288930e64015444597f616145fe44358dda2fb2218ca450ae2292220cc9ad02362eea143c28b050e4482080c18917a903f607e8100880f0fb42d1410b821607021ffc3450d650f9666281ff15310f0e091812700690bde0d782f6877715dc82443b3893e3b8a007c0e1001d08d6070823481230cac04843ad8c2649ba1c4c0d10ffd068e15e81a286f712f422743598626178219fc5ff067d0c7e2bf831e81d303a458442b586520ad2139c4d104e50cfe2f1878a863f0ca426d42fd8ae21d5a17bc0d318fd09560da88828073095401c42f5837a36c209ec5c90fa10106020813d07a20f341e48f828083010417a83d707a63e3217ad1e107b23e02020c04123c50b6e2af91b085a70a7c11442d1873612ac493413b8b72413c339813b098d0b2e1c792128567194490942b18afe1e9a151c69d05dd0a762f9892085330cc42944289915226aa142c503108d0a0e19593e084cf072c40c42498bda0ce429b8ecd24f1090e4928773090d08ee268832b1af613d2117c4b71a05088e0b684c884430454944421f8bba3a8a10dc4cf0a6908662ef8d5c808301048fc40478652011a105c4ff257a056a0fec22b11f907b62bd858883d701f49d141e98cf237c20f2c30b061a0a7c05141e3a50a0bba0f0c6a710f1075e89483c9224d075639582db0f0d073e25289aa838f0ce4247419787ce0e920bbc4570bce34aa0bac0231e521b2c473416f836207420b4c5712565059e7028167072a29aa0b3c39b1c090556199834517e904ee204840f061d03de07b81e2825b069c02881a48223158c2d6851a821b0e6c92740f392421dac43c40f18aee15cc67840cf80a21c2a056cb2f167d02ae2bd8b0c813302647a0822d21c50266118822b1e7d023e2b88e6a810f0cb40d24071899e13fa037c62f06e501ae2e485d70615011e15e8370808304f41ea8f8e805b15cc1fc841909d100ae08d8eb508e9) (ReplayFast.packedGroup 6 0x24f41e588c300061f640c5902a8fb340dc1e590388f970e6491d47a784560bb23a0c74118911d667a49135079e44e224acf87092a3e42343c5211b5a0dd233ece8d0d0e44ba255c8e3111e210c3ed88b911b1100e61a8cb31922127c62f434f88060d341e3834e85b70b6c25590211edd146e1fc8a98846f08dc41344ab9dea0f1c7b542d181964dfa0b4cb6514fe084464540b3872a02ca045c2d102d22d1c04589a1172e39e43c892a51bfa1e6c3428b3902032fb408093d6834312bc27692632435022e0b482d101162e5c2ff8b6f045e2d94250867d1a2604543c8872b245606845aa408b82d20b445b7808b16aa2e141a3c4410d9d022e1688169170a022c5b287bd17162dec4a4408b85a205a45c2808b0aa22e2a0b4c1690c2a15cc1a3439f8a361e3a1a3d3f10a8a45920b4c2d1068e0e7c2b9861502d220a49f885e70b5620546918b5a82d315cc30a81690bfe12ac0d041698ae618549f88dc70fb2179c3f9816916b50e7e1a384b70ae6133c30a8f05022a0e7c244451b8a1224e2255c1151e090e7e1c7851a868f0b442b986150ac64f9c3018dc722ca153490842d1a1020b442f486030f221e6c342878f250637f44128adb03f22972088c6030f224f9c3ac811085a317a43e586030f1e4a0c3c892a5068e420416382d1073e12ac82a854514fe322c9748c92895742041a382d1073e17a430187910e5627542a889c7245627821cfc5e90c061e4495288a10eb24f9c1cf905510810e7e40d89f913aa11ac2bb811085a30b442f486030f224a94450811510d50b463e590810bd2180c3c892a511421e6c3428347073e0b4482a8c7d24fa0ccc20c4471920609e2168c2d121020d1c2f486030f220e7c30d88730b021cac4f989d5095611c44f0439f90e616042f487cb0c061e449529081114204541a3839f058e17a4301878f25061e9c43a8545154233749748ce490eb17a430187990cea072c85d84e68f4f17a430187990cea27844f989c7094a49d2168c873068e42043e58879243e17a43018791254a1e6433a82d120aa31f42a8887485a31e9c16889d490f31f2c84085e90c061e4495288a1022a21cc2c0839f068e1e6433a93e70d7a27b490f8cbb10eb072c43a439f89720e7c24585d3090921d685d84ed00cd21ce84083470f9621d42f486030f3219d42bb89f919ae21cc65348758bd2180c9f386bd13da17a4301921f27ce1af43cc86751936479c439c4a505751f2e4398347210226e42f485ff058e373c08a811b0f962ff2439d0810bd2180c3cc8675183221cc60384a50aa249d45f84873a102307c2bb85e922924fc2238c45708e24972168c5e90c061e443958dc105a20e542a88066868f0d1c389c5ff10550d1e1a390810bd2180c3c7921d27ce1c4c35e8f0b19a11c4e2bb80f12166329a1a4c4a106b90d1e84085ff180e0d1c4388d37045e307c5fe8c350bd20d721a3d081183223244628187185617a425286010f3219d43c7921d091e1a4c83984e706920d1c389844325e511c6788847090e334dc049486fa37a16848bd486d99121284655443f8c5e18b421f486b8bfe1f2a433c55117b121864e689d3077226f2428c903123e09e23e5c31b0f951fe61fc841a8f97133c25b87cb0911159e30a85668343134425e853b037606940d084f909fe070c3fc801d0285211e2f4901890633d1c3c84825908e20c40fc8824908f287c2598a48908332140ff8a7e906317a483b822b17ed1b063ee86c10b4520b63ee82290d822df2415c551012520a630a8dc69037206c4fc45758af60e5416845678aea1622053c5850acd022e255808a8073034401c400d814e0032174c4d105d118f603d863c82170c0408545698c46187c2b4445d8c461884025804d035503fe07f845c83fb09fc0fe42238c32088a413c615129903ce2f980f28bfb016c980410d8c2617f2052c5770219023e30a808e801b02940064009803e0022024c07f009120961998ace8f4f1e9c2558fd490370d744ea46998afe0862031cdc700c6460a11ec23d094e12b4637451b8ac64fc434c85a70bce17a428d8b6c89eb0fe427a4815932e12844cc47bf8c261efa409d1031fba105c87e47af8f5e12ac82141138ae6335a054c0a9022520467ff8f20901f15cc4bc480b823639fa402c57b0ae62b9a401c7a11003487442d47ff831e491a3fdc33b14e50b462d782d08fdb1b5c94192608b5f16bc23647d996a212b45b047d1a56e1a4a3e5c7cb02c51efe30a8ab68ecf02dc58445d78bae1d9a3cec45108961e723dec39f22151ec62b98c7482830c4c1a98141060d1ebe64084a518dd1e9e7a289d08f4b3f8c5034795839613b23c5c57307f240323c3ce0b04e101ae03580a28f0303242ca477d82ba05843bdc04d1e491de64a08a788ee705b46a4476b93220c223b3ca75094a29e23abc001170d121e47a84868e97071406644eb89d613fa16bc2d71a8d1c6e18984bd04751c5630992b88e1f0d4c066470da4822b92372ce3f00cb1b94387870d00c91c462bb85bc8e1f1b9462c85e900ce3e2211ec23d187101960328bae8e1b0d1495846e58dca2d42385c06717cd1b960ff8a288477354c11d8d608abb1b944de41558aba2cec2ae8155173115762ae833314762d62384c1ff14d90eee2bb83ba8df3118c24346f789a606aa379c6f30dee103420490028def))) (q (ReplayFast.packedGroup 6 0x174c2e685d50b8e07944d3887f06ee24d433e81450f5102762ff8ba7049a049c261809d185e49941c7833f014e180209fd2bd06d5049e2ff88710afa049c2458513027e0ca4383413f8bba00a4093848b0baa171c2e685d30092079409f8127091617342e385dd0ba600a42ea804903ca269c1c58513049a14441ac854906f20c0c1a8862f013621cc0b480570292124c27c416980ea053400d879d09fd015e02b8035095624346ef818b0fed049e2ff88710afa48040938329056a09c2093c3930afa00a44398db320ea0c74189925b0bba0ddc0ac8301060a14743e441178bc6344c053c7910e56231204cc4a71945012618980298e2600a42a2804922de026483f8b648133029c0248029022e029c0458099063e1c7415e80490a8a00a45d382271e1615146478c93042231e483a83f903b1029e2a28029009245bc301878f2506022c04c8573014d026602480292416026408bc84714fd02662a88099005207e456f4099811602642a28029009245bc300878f25061a34053c16905322fda04cc545005201248b786010f2202640fc856714fd02667a38af68093026425084ad009215445a64099809215140458099034608cc7f189a1133e14242b985e50c021e4496a80a713490266024854501321544429811b072a265204cc0990f2218042d585e51016267a04cc72b1a7625940fc897e809315140148ba7044e022c08b80490bd20b1c6e7811b0bfe203c0fc81a1057a0c7c38e85511382049a024c4e10bd20b1c08b86030f1e4a0c17987910e56373c08c811b0c3615140148ba7044e022c1b0880f03f207d40bc855103420ca415e831f120641d41ba8099113a0cc40e9846d17ee183c024881e834315cc4c54179823617a42a284ad08d211ac2a881d5138a271a093c4c30cf9048e785823c822f1514014808b022e377c2f486010f224a9482a878f250625f4501821103f22fdc14c898e822f17fc25681170aa2157208bc5e91ef500b608d8f0480531544016808b065200a418f82bd1206045c1ba83312422126c2f482c70c061e3c94182f102560cf40ad4117811600b418f8903022e0af42c083290052181c3c8838b06ea048c0938f4716de0d1c5aa41279e8e2e12091c3310c0e1e3c9418bf7103e181c3c7928306622fdc108854522ca1e6433a87910246049c93a870a824f15cc20586cf1959048e7a387f2822f048c2a286650c061e4409384af022e11043678a2c824f3d1c5374117824e1514332860327ce045c35e8970822f049c045802d0246045c4634127811600b4091857314de203c08bc5450cca180c3c892a5022e228402282c70f3219d43c7928304a2145422084ed039214a41988bf71cae077410386ad263a1b3c09a4123805228c42f486030f223d1c550402d824600a40168179095e20140934179824600b40148b11024d00b610f802d0c0e1e447a38ac0805b087c0169265243d00b610f802d02f200a458888050a8a1f742f486010f224a9445084db088206842b98b1d131608440c781ec843f07e4016c5450cca18043c8802d1e8e287a016c0290af61efc01641ed8b423fba0bcc029024605e40f6812783f2049a0f6c17903da49946e341ed83f2048a0bcc02902f215ec1398029095e2c420bcc8050af615cc560860702461e5c321808b0af605e42b9878f250615142f49025022a2c741088bf706620dd457f82cb087d05e60148b10824f049c2578067243e2aea093cabd243e185c58241238a8a199409187bf27e1048e2a286650c061e440918573143d048e30d81ec805b371c90f8a31095e28a2014c551099e022c01683290b02087c2e6838b114a00a405082cd10a2215c3db829b1612025c0bc402d805a01de2d087d4805b151426787d5096e11440168db300ea049c244402d811601dc3f7812702461b7c896838f0faa045425b87c30876459446c888f10fa00b40fc8ac6805b129c5d9802d1759223e755888f159e2b1c0168ac891b321f45248a3f005a290246acf71046245ea469c4f90c8e0dda0aac137134e0562054c0ad02aa0ee405448d18c5e09e2463c0671b8d1d9e898822b22e116be2d78588856b0ad43b3824e86d7247c9878db28137026c6f2836a918b2f9c2bd920b06de15cc58548c3900a12b490548bf9c162e6a45cc5e30c262c5c9f848b78bc6184c9f888b58aee15ec50d46c7872a2252249c67d185e124c5098a110d8e47a23a8c7511e9a08ac7b048b1930a261c915898286ff15cc1bf489d913a273422d89ce915b2be4580849d162522a678f8c86913b116422b89da8d730e6c35c4891811a2c02447c67d0f6e30ba445c5d715462a3c24e8a809107050c0ad487f942e28548348a0c90b3337c63141cf9052073a3f8c9570fe222c442c88b9125521e646188b700051f261c287c890eb15e437448739bca06e2430cc5f07f2312240ac87510e62052171d19b05c6218243ad1c91eee0f448e647c5a0ae1f12439c3d707923de2435c0cb1e6d210e6488c8d0b0a3252420d2f517d118de48481aa815b02b45b942a38bde18dc15187b4815b02b41a28b2f1739172e30985ca859b0b341384829872e0e54643482596d22cf419c833b1659206e4868be6902b3df41e591d28fe73374550821117091f6e1ca8c7a85c70e648cc42ad835e06c415692c905c51f661498db48a37146c55a418b9146) (q (ReplayFast.packedGroup 6 0x7fc61e44778ae63ff2080c6850cf219ec080446994be292c19c8ab888cb15f424592bd123e168a21fcc5b18c6161462f41fd83ba07f411589728873283c70c81f915ad04468208af2812304440488dc6886b0d5c050442b824a244220cd1950bf6424a1d4c3a9046208ac3a884911e550ece115915287531d4424885171e590e865128a26873f1edc3ee826e872702dc3c1436b885646d2181cab1156a142418142f38b960bca06bc0d7217a035c718902e86b321e43d483c911450d4e8628495079e0f548f243478b02417a19ecc5b093e323218ec61724fd0c1e1dc86c686072a3c54c80a5156900262be875300120892180c5090ac90bce67c8b2119ee142441342f18bda41442ac8532859b0ecc3dc40a3844a119405142cb87f2406a15cc11b15010ad657c811b13190ace24e84a914c90a6e2f68d7f0dd101ae2fc85db00d60c1a14cc6130fc50a26195835306e50a161cb82b3050909ce22b849f20d508f6309830e846f12a42f582218772225210fc441247508660b68bb4840f216467b41f5818e1e020f6c0850a6907a6268838c81c7013c1d540db81c6036c7b741e583fe175a09fc13f1da507669eb82211fd9074e9458189103106860d081d30dc207620d0c1a1001649520ecc1d31e1606840058caa83a7002c07885e30ae607640d0800b0c0627e40e98bda83b30684016800b183d074e3c8879b254a37f4342810083930e8424441b5823614647af41a18aee07fc87493f10b52179c5468a3f12de1dcc542408b805a022a088c1110b4e1694320418b9e0a16942d88dce82ef184c40140ff8c2a1e2a02ec05d01fd05a619683a882ab06d431941418bda35aa09fc3cb1d85045e28480a588b61592048c49b0dd900b60168141001602443df8aa501e205da048c00b03fe495466d80f102d100b6052822f014a00b40a0811702aa2a0c55b8fc30ebe197c0488539027d05560ff802c814b00b40a090e9014a15dc96993f0814b045c0aa802d028207fc4be804995062adc08d8fc3014a07a43b0402d8282045c0058aad005a08bc08b814100162ab401680f124aa322490f8049171a1c6c62c402d801603c44fe815524aa00b464441779b422a420b4cda1195505060a0811682ab0ca42bf82bd03460c7c10c92af0e3a1e9c1a5414986520af4983409189a2354c2bf844d0a5213ec04886bb1991050675b8528827f0e6c75f835c8247049c55641178246002c45b8116824707fc091800b024f07e458d4123801622e208bca2304062ab2061d2bd02a2122204cc3970fb501de1528788809312b41ca8116801715142a880490015018e30b86151e76479a005c0630aa20cfc00586030f223d1c78a400b801639e43c8878f243a1e6c3428dfd254a15440318f0b0ae601dc2538bb31e122fc203bc09900ed018e2a8800b067e18043cc8675024e018c06190e927e215cc20a8c2b140e220467240c3867e18043cc867502461e5c321907f19ea31849098ce480c7049c0318551018643a46e3838f09c20cfc30087970c86119c2b98cb519ea318490783b90876102c358868f0e6e47ca061c57d0916174c0614127867e3c2c2a8800b024d02664f081010131049e300878f0e6a48742b981271e122f045ef8bb3203a2f2a093c07718462fc480e8c108247328c6058c450f2a279208bc1170f2218042d291a2822f1cac2d740998ae62f02031c0630bfe154404c8573080501de2b98c0680c7045c19f85810016018c09187b100ee05040b685408247018c30087910e5604fc093838f09161404300878f1fc6227449c407780ee048c0a084352631049e09381770ae610620a0c573177504fe1b7925d1fc6276a093cfe31351048e2b989b91fc62ff208bc5510bfe045c46184030c2a4fc42f385e5187e12b46344117822e018e0318dc70c2e185476f9182822f482c40286071fc61e440d0872b0ae9026687493f10bc61794501802d191d01de5f38ddf0c2a1e948c1405781961b9a014c5850a1208da005c55100520af4005809900ae01dc01440578016230c091800a805300a40b4800b0052015c09f80998132045c7854099a23e02646284117962212bc402409d86564c1a02bc5ff00162f64014800b09360c4c983862f09fe13e421788d28017002c024c5ff0125002e2a2809d057a00a404e800b00ee0c4c2be90e90092122c27785a10b32050419f907509aa10e440d86d880930c4c16084db054e36cc87480490902371c0aa857b034101268d98f71024e0f3c437400b813a0af40248117013a136c014857d174e0ae424582250b4217542e385110282002c16b830d02fa0cc4202818b0292053402b418b8ffa062c3d48145008230e462584f518c1062e4e591e913b1045e0248393071e027426d82c11b6643a408b833f02aa1804501889d13620e7c503409d8a8a02720b4c313051104fe1ac8168813b0274014857d00920de40c5862303920ddc0ec813f03a5076631185dd225a10fc2e985d5029207920e9c5dd090211dc0ac851d0ed9072604e80290afa01240c585c7225a120409f931b06ed062e014809d00920d640b4817989aa470a0b4c21b29021f52093c805118d029e0a98636813b17fc0498029013a1604194827106262e9c3828046813b17fc0148049174e09342be812709860cfc04d8601185e1e4439586391162027461785dd225a) (ReplayFast.packedGroup 6 0x1a842088fe900961c74484818704a2058439891250022375c3629120807f016c1eb80d925ce00fa01cc0350026058c01c9133227a0bdc89b806d227e1da42ae406d807244cc89e81c5054a01b421786d305ee44dc062866d01021572062c2f7226e44842b08013207e0a9471b8e3b224a0fb40ef87031fd20e0c229403980da04d401a913b0a66004c81f803b227a0714152806d085e1b4c89086f50cba19a40628fe9031e00e417a40c58cb61afc0e282a5085e1b4c89082f701021aec33688091b324492036c0352276004c81f913909c601b42098f4880db44e417b91370fae0fa4068806c810744ec1e69134806b066401a854901a21d64036c9031fd100d689e8199054a0314009903f227a04147a4803b01b201b432d8181263a4e0404182f7226e44d4213806100fe03447f48053006a41f407a81b102661a2c0b781bf038a430c8988341043900d689e808301a23fa402980810332122c89a82f7226e109c1c08013207e04147a4803b01b201b432d92fd078217c49c08061093601fc1528e371c7238ec0e1816f035e042c0d990c3226204240dd86bb060a44fc1c28525006a076c29680f901f61c5c22f416f81020bdc89b842700c201fc152868b04f6169c0669125086e44fc10c8dd7224104160b78083854a0414217819908a644cc17b913709e6020a082d13305ee04121c1c71d0d06242217bd49322790b1612e91250b42034212ac453046b133c1d2416f854a0f9c6d940d1a272105c068913282c3037c6b84129802640fc0e181bf20fa4394861818902dd041e1ea895301ba1e32082c5352271004e00991348107102489c403f807e1bd2009c2a501061dfc7f4816122761594270801320fa124489e90e5020a24b4861410589ae0bda009c1612276004c8998083028a3d2489e82c50b55004e0099139226a058489d92bd1e920f440b0801322724af47a4808301d23fa489a805522760e2432d8661263a183c308823508ce04a4082810720fa430c2488254846b058489d80830aca1384258907d020a44f44b18382802744d40b0913b01060a9421183cd046a1c9439093810efe3fa41c48f49028a41f487284910362004a1c1c3bf218508d689a8161227608d487242f58b4244920b0c1990a9244e40b09133090205848998083054a2c241d383831fd1066625e856482c314e4041ce3b1c6e15940418fe9054a01443404135a57a3d22041c1352266020c89c80d18a8244f2041c5af2186066487281611e9204d4899856509a238ec041913b09020f7c2d84083810603440c384e1054a44d41e883890cba1984334860f03a206cc89e9131085e0bd43369121007244922d7d0e502c23d242b284e105ee1a949c083890eb21524299913a8a931594279913c82c343940b091390aca16bc0a9913b030e138489a83cd084615240d8816f0922004c3504161826a44cc152815307c605140b045b19aa20e922d7c0d321c916ae861856509c20f5c1c486610c1e0efe17b90e4826b105c2089139289244da009d2fd263a0efc00981348b4f0a940038281227e1aec8984539854a14e22d2c2c70fda22822bac1c30ef9159e2a783a482c336cc0b0456589aa44f229cc77f0a7115762088fe88ab3166c8924383881a0e0c89b410b836606c4898810b20f90a96152913c8a93051483e4541881a1cdc89b4539882e3fa229ac409226d14ce1e891348a4307fc52142eb893e3f12156c2ad05d5140622c811b0e3d0cf619e85008a27133c488441d97c2107467b45118c3216f433d92330eca0a9c1198174883b144461283390a261d9433d841c8a27144c153823304a62c7c0ba85208a271444612833906ca1a1430c8512883b144461287bb038e32ba19ec33d0a2230945f0833919ed0cf620e833d191a2f8450085330dae4f5c08a8df9199611540b68fed10ca1bc2299d3831fda05b4665433d8a6610745008be10236119c73786dd0cbe32bc19e90128a67154467581ff15611076438841d0b2e07a42aa441d8afe14745f085a30c3210ec2268c5b0a6633ac2bb8397083a0cb48ae82788a6715fc28e85a3089a024c67b8be10a4328042888c250c320404289c5130b7910761648511184a186450083870ffe107228ecbe10a22309467b8339054e14dc37e92a51bfa14742c78a0109a2076228ecbe10a22309467b82a70a6e1bf46658dfd02da2fb228bcd330c61144628985170a222e4467b85ef06621ba228bc5290a01144e2b98cf28a230524280cb1f03f22ac227ac7fb145113be40293ee89db31dc1ca8c4889b70ea433e441380761e4a1a7c42f0e9505d62bf8174843301f43c24097a2fe09748044065a14e2aac0fc8b1880630084019846500ca086401880a1012e1c1448d4031804200c40198eb128920d3a10cc61f1b5a148421680a080cb0194010846500660864372854b044e0bb426d8a2916aa2d645a9858508261664115834a89b700842328033044e0bb426d870918a5136e26d821114de29cc2c283451d722bc412044db965628f41088bb088cb01d405c88571a6508662a78c490126272410c846480cb002c03244658b9a20cc23280750a8a3792255c4bb14c5125666690768927071c24542ef8bde0bbc97886b285f70bec0e341b58e564a940da8588891731042498c3d091630fc033854f18861794852449383fe2992245ca650a8a))))) (q (q (q (ReplayFast.packedGroup 6 0xc7c0d18903117d041e62b81a118ae041c0168bee820f316462b85e30c061e6c34287911bfa0ce478d8537092a03ee11982a702ea2b9206ecb09063d02fe108804705a6004a05dc47f0749029605280bb00162f5a05dc54f014b14845e8409f9122278a01fc2d915f500f63db8270807704042de400980160022013c54f1055002605285450a9e009c004833d013e20ac01d8a051392275c4f7803f072a11dc3b887750e5a194c01e403b804e153c2a280a50076027c19e80bb18be0ee465940bb8ae60cf407f84ed18ee046c16e409f8a9e00ec2a28027040d00f62b9924306de10ec82c403b801200ec20f937d017e165c3d5842123f500ee2a785450016029401d8027001200f42cc8597013e218428d8353240244143a8409f807a16642be842d001247d201ec00b014a15142a780090afa138407d85a30252042408580dd007a027c8fa91fb21ae02ec8f240dda2a2453c06e80bb21ae451a01ec12d020e435c888822d007a036441785fc820f13840919113020e4422096c28d071647da091c0d909c2048c05d838b23e1048e1c591de821704242be803b07163e2a084c57d01f6168c004884d007604247c6840d08123c347c080e7161104262a7800b0a3602942a2857d01f6168c0948009045a455207dc0090b42464407d94490016153c00491f50462146a07dc03b00123e4205fd1f50852480a05dc95307aa1e32052c009043500fe50283f913dd00ee2a7803f0b2e0024415857d0a8a009c95e875d009a144c00e85a10876002c19e8903014a055c27c862f04f2060c082835900750296005833d0afa002405282790b1e060c09b40a58246471a01fc54f0016009c48180090afa13ec3ea84fd109a18bc0a98157007e229c428925b016a242c09b897b03f2263201fc00909fa055c2be838b004e240c3794027930200262be80a50a9e15442a2803f038a07d4294800909e6168c005810a8013153c01f9493038a028405285290a8a07d40e18551004e15f42ee80090b461364005833d0b1e02fc07d86a70176081c1dc8741021102ee88c836323ad00262a7803f014a15140fa81c3037e031c2a8802729261684005851d09fe0c0c07d84cf00124c7c09683b9223247f48ab90df215a16b4070820f0422055201fc2e1014a520466485450afa02ec005854f0a3a154401f412d867a317c1808c48817f30a46098117181102ee17094810b4502962a780bf0a8a0cf401383030afa20ac04d812d047202ec28481f916020294586412d85c215140fa40bf8a8a009c73a8ad08177333c5f28a05164602340b68fda8167165c27f4027804e02fc05d84de804f009c2a2800b0a9e1f5419e85510166210a094c293001102ce21f80b301f60ee424f86c6821700fc19e40278b42160ca49857d0b46112c085800b004d042e32380a0804f15f42c185a30a8a042c27880270a9e0cf4091cbff0b0a48a2085c5830afa153c085831b0b46112c2a884df09e615d2085c5830afa153c2d184f3089615142a89493012604a426f80c7038a070c050810b02464be4067826e824717741c1826e82174abc127801f00161d7419e843f0216048c33e41298b0615f42d1844b02d6160c2be81b90a9e15442d1809309e2112c2ee834f065e145a091c3a901f703ec659410b956a2ae41788a8e82132f941788bb4820b2ba40fc8a7080b717ac768403f854e00fc02d80fb05e2226466940fb8a1202cc65b8ad90ae6161441e40b38bd617c465b405b80b632ca01fc48b007e318a01dc9d713c600ec05940f9910a282c1018a3281ef40d409140d18d4628640e58438818b34044988d34815f17b422b849d0c261f8c7ac823d0b72172c37481b301c219c4212828f02be126204ac1a7025a2a5a041c2cd216501b6108801280b733e4614824917c900fe5f98249176900ee4f183b9139100e62a98075003a01340e0815c806b236c7ba401993f631ec2a791868027439417b91370026109c89a4013806a004c00c80832271006601a913b002614cc7a48019257a44ca00cc0352276004c1e49134802700fc89f8039226206cc01a913b227a0bdc89b807f002640fc152806d1e9200ec06c86f500b6198414082870c1e449400c80c5025206fc7f484e3218609a489c818901ee4354899406d807e44fc01c9131006a44f400982a5015e01b404a82870032070c0ae40af81c2037c0684095a27a00fc89f8437007244c40d9803522760bdc89b807f002640fc15293e50d161b5435080c51fd2020402580f9030e062404a90c304a206fc0668297015e449207cc1b305ee44dc03f868b0d4205843ad80d1a24a166c89c40c58366004c81f818f01a205842ac405b80b603ea01fc03f1fd2004c81f80d3007244c414781b305ee44dc03f913500c24fac33482c513fd00fe01f9133006a44f41528e371c7603141e28083227210bc86a80f901d1031601c9131051e06cc17b913700fe004c81f80c51e92016c01d80d901f74b9c37a40c5807e44cc01c9131051e00d489d913d054a38dc71d913500c2031489c842f21aa03a41f180f9865a15fc26c8452818b06cc17b913700fe0a9407084e30e72061c584403f807e01b60309134807f0bdc89b807f006a44ec01c913103660a3c01f8f4900da038406991390e763fa2036c2f7226e01fc0d9828f007e3d24009903f26aa4fac594867f26ca) (ReplayFast.packedGroup 6 0x17ac2f785ed21960d5c0e2835b053e432486082f9001a418a10fc07d0492087c03c8ff9033a39c400a824b00fa092414b8889054a0d5c431833b22d90a9618b916a852f005403e828f00f60a5c2f68e93053b07e44064297917601f403d8e930bd60a1a147c07b00fa20fc41d885d1d2617b442442878a962472125c19b0495093642e81f91069092e42e820321de252a124c249043f005410f824b049a032c43b421f80f601f486740a1862e432200ac01500f201fc05084d5203502860508079002a01f426a8ff88143092426a801500f601e47ec401581421714158821f0a9e00542b98577127d005600a807f00f20a1c476839b083619141d7428780f601fc03c84cb0e8a1914325841b172a0e6c47b401580f6246400a88f2843f1fa403d807f125e23fc5c79273043e1e82142c573124509ee2b985b281430674050422189a20884050c0a11a9d092678b88ef256902862e28b4b04921c141279437014109262e2807f00fa399c2c88e70844308bc110807b00fe211441d8c150de219cc5c7884a848b20dc2f78e928483222443188b3245a201a110c20303f200244104135826a088411ec4bf007108ee5c7873f19fd08864aa822112862e543bb867b182a22ba110c009026b08ec09a821b9252185c03d807f099649cc10d87a0826b088401c84bb11da130446b81351201088601c84c1097608f43a4867b182a08f43a1869f0e5a224c44b888d08b241741758221113d08f603d807f171e4854475423b922e241422d807b00fe133411cc7490cf6305405242218a8e247210fc57312b5086e2b98954843314bc0fe420f86a21c3a103c33b0f8d07d68ba919b06c643fa0f2cd831b0a18c20efc489009e1be20e9c7b70fba09c20dac1f903fe2864483805915e5044e0ff811280730c6401c40bf85da1174232406f80ee01b201cc54f0aa606d4355928d007203ec0e981df017e01ba0efcaad03be2a22037c54f036a4a3403780f8807300e42a981b5008e07fc0f28a91050a2a920f2c1ff036a154c02382031f7a28541788a1e808f07fc02341df85e22aa20e9cb6d171a0bc45c541c3865230ca0e0c32b268506d62a786ab036a080c0fc8aa6836b1aac0da8fbd143906d60ff80390d5605e46528cd50946154c07d418d99622e4c6478c5d08ae127c8114039a51a06343e2810b251a00e20c6c4f909fa168470f418b9406046c647407785a61f741b8406f8d564a34108801305a61f741bb403980de387c03b8038824b046c4ce40918d760dd2044c5cf048a3562031c063011208bc0d04089812212848c180890aee1b82044c0910942460c0448c850ae61b82048c5ff012202240318125194e100c65a8c6b1cf21e4469b81b513c1049680b886d18de15c44a8846b0315024630b861503810226004806380c60224005881081130794031c063024a0682031c1a100c6002c0448b170dc20244544811383f22bf2044c00b093606341c78063065a1bdc04481130b0e1b840488645194e1fe464c4113838612942bb8112838715cc2bb8ca68383326c2508c7483734f5c05241a7845a3dba0ccc3dd0e5d060e163833b1dae08ac17741819fda06249eb416f862a079a0b5d2330b7a0a9c33d8a2104e105a60568815091505960b28a7b0032152c2a98a7d050a011a0b2c5f92526059454e84c1008e39f42a58729153e1cd417541658a9e126c2a584c1008e05940b48a8315660e642f8822082d3153c55681658982011c2a581650982011c09a84c1008e152c1428a7c82cb2a9c53d8167046d058630b850082bb157c45041558366058209ac395043d04ce2f3885e825b0fa442841298c261f42061c1570185048e2b99242822f13443e6842a821712fc1a184ff09f21f141f6875d0efa00746a54095863212fc11d408784ba097c0ca404794e6122c023810b012a049408b854714da17c45339287149e134c51e83390dd24a2c2bd8165010e284208bc10b012a12ec0238125250e293c51e848b01f605a45398a110bda0ce443a4095812a29a4245806714c6115c15981231e9603ea04aca73147a011c085834305d212fc5148345025202541968a110406045a04ac2e91ac612fc1a184d1034e025448192eb0f8a4ed41204129945228f4085816503761adc3be867b06321eec42d8a4e808f04a4085812d145217e45348047149e25ac0338133089e126c9494133821604cc2a780fa826715c4537412d92d604a45348a73008e099c5274129808e293c085834309ea28a4539812911421b5c90e86b28253042c1a18a29008e293c27a8a7312d6299c0e9848a808f042c02384bf091629cc534896b0252298c08d80470936042c0338f591ace0cc418c83730652153c45a4129808e042c23384aa808f042c18c854f01f629cc9468a290bde15dc3748331008e0ef2091c54f0215045e00480fa821729c4033800b01f63e5c539410798be107408b8c4881f72ebc08380fb16a2048c0858bee824729ac0918c59067207e457283bb0a2103ee62c834501f62fbc09486e31bfa1d9411981a30e1904a662c8129020d03ee0968c5902461ecc3dd8dfd0d0a485c29b84b301f504b642d8c58824731644e1812317de04043dd849318b1048e091810682530d142a58c53053a29aa091c70d02160af418f81a314d6240c3db83191735042e18a8a6b0a9607e45728109857a)) (q (ReplayFast.packedGroup 6 0x2141288081008e189c2ee86290bb6177c2d080e7123e240c6ad8d65039e0f4c0d080a71ad1039e12880850b42031404085dd0bb616642aa85bf0b7633f40328543052600b491a40c58102011c2ee85df018a35941ea8e1a818b02042ee85db0b3215540628081008e17742ef8688818b039c04080470bba16fc2dd86290bbe0f3c1728543076e014c14983ab246a00cc748836d05061a1a042c5dd04a2021413440bd83420192042c2631e1603da040c0c5010a02045a48137017903160628001026f00b413441319b9a38947758e4d1d663b4c6cd82e701c20a2c211800c81b3204445440c58c4e1d5c062829301b212f427540d98bb60a9c2ee8001020a10e4032813101ee43a46e38339086207fc10b40c5800203642ed83c5054e177409b82c301d60dec0628331020a10e40988064818b0b7c2dd85c306122fac062831081b30f1431385bb0b860a54000813705be0c245f5876b06224a7c062c147018a0364082c5dd0bb6177c4458abf03fe204465440d99c4a393475980d905160412134c5dd0bb6019210bc5dd159607e452241378eae176c18d85dd087203e495080f706763a2a082c1dd045a085a080c153120604da037c1010e21019e291806e808f011c2a7806681f70d14167821105dd019e08280fb00ce13bc03c40fb84d2024c07d4269820a01e43c8851500ce0eec2c441d986720762082c105008f011c07d41058126041212cc54f18cd057e256815e84af49542c4424f8a1a142c30e8016843b087426241038a06040a126d23119dd030620e8503018101ee3ef807b04a63fea0c8ce8909cd04a62b98b8a812715442a780930aa2153c00580dd001204a45048ce7185a318c65b84a30f2a1d347a38cf8825300242a7800b0aa2151420e81291942313c1788ce28253153c00585510a8a0644126843f18be15cc09441918016153c0c8424d8a9e1514005841d09460bc493a874f0d3e4074667414189460502125c271119a041e00f931104f1037606e8cc9020e0d1c0d180090aa20e4c1274107804e03a418f40dd820e0c7c2cb80270a8a160431d80dc820f154412481070b2e002429487c106a50926481831e820f153c2a285510b06122c0058106831b063420e80790f223d1c656418d831a153c652418d83fe2a2a0c5c18b031909161228bfb17fa300422285eb0ae6172a122c54517f207fc528421ba48e16dc71441b392de07e44c3415583660a040aa860f043509061ce8b4e847701e43c885891e162f3a0afc4af00310036006815e815f00340574007801a001a11cc00d0c910176006805c8443003497d421f801a37b210dc00d04ad07be00693ea802f003400b41c7801a155a0e2c00d258906760069326833709a470f4191951e32dc5d18cb303222b6483681938a8a10720c8c573196504d625d80388143415408d8f1280ff08ac8ba406d96ee33040368a9280fb2a6c03e807f0016334a03fca9b0a9e01f60ff8cc680f709643ef401599aa2a741088b80801b0054006807b0c0e1e4431c87e0802b0054006807d172901ee031800c802b003400a807b12b639e43c88691127e002449b8191004e1faa03dc00d00f601f63b893e700f101ee006807b123a18542a28e4b129501ee03f807d0a1215cc2b54015802a00b4006401580f60054460407b8016003203cc0630c0d00560ff880c801b003403d807f00f2028449787f5002a08ec47f4015826a028449d800d0fea24bc03d807f00f2245422d84cd0e9219dc0c981150029028609a80a100f6245c03f819b136624120cdc135047202863f4807b00fe01f405087750ce61f84004827b00fe01f46f189188143086c0cd87e100fe01f4050419b843601fc03e867300120284868893e826b1fa4006807b00fe04d43f284cb0ce616e42b987ea826b1fa403d807f026a064434b867724e6132c14285bc826b04d403d807f117a132c33985b90ae62322050c56d050d005626787d5096e144c6fc80e9080213e4478863c801b086c09a82210142066c0068015038a0c5c03d807f00f201f474b900521a6459c0ce8f27233a0ce412541c5833617e4006801500fe01f441d81c506620c5c8b3848d22020c241b181ef17a645da0e2c07b00fe071418b90d2838b01fc03e81c50db63c9c8b082ab100d071603f83172339066e006801500f601fc03c843506ae07140e388b310c60cec86c900f0336067403f807d1aa2227c58b88ab0a0a34ba0e3c00d038a0d5c21a807b00fe01e40e3888706660c8c86c900f0dde066c0ce864b1aa2252c5ca895a838f00340e28357086a01ec03f807906724364807819b033a01ec03e863f0cf618642de856f0e79071603d8889043e233a006c07b038a00340e38889043f21a435b8efd07fd071e00a81c5001a071c120807b00fa3a4c2f585ef040624742a3887a838f01ec03e82451075003600a80a1001a0a3a050c015014100360e28015001a123410f843304921bf43d9824d18da071c40b424d900e0934618424980f601fc03e8dfd0c7218fc265889a838b0054006848d043e10cc467885d116609240e2824d866249446fa41c580f601f40e28324849322cc42e88cf00f6221c1998323038b37f437e8c311069003600a824d002a0034050c29d107d003610f86fb00f601f400680a106ae218c19d90ca814301ec03e80a0801b01ec03e8e930672) (q (ReplayFast.packedGroup 6 0xa61f2809303262c345e680ab00fa00a4667406390021b5a02cc07d00c6002404880c5198a0d0c042854b198217cc02c80a106761ba2062c06300b2028404881ff15320d0c517807d0f7e200a02cc06300b2002404040c184221692050c05901422e7c02c80630122304c1a18b4100fa152c52a80fb181d028604880c100c615dc05040c18a9e03042a585771981030603e80c10aee2a4a060c063068603140608183133503160c18b308183018c1a180c10aee0212060c5eb06720b2426482110b4a06240f140bd8732011a048c07d0122019c80b8cc28143002466240918012018e04880630a9e02844f48cb9017a2ddc133807c817b153c65c81cb0b2631c403980b382364372050c0630142029e2c981ff0a9e059454240a18aee02840ff89708143024403e86130b7a1a14050880316e9028603e9087013307fc517409180b2018c2a78081981a07fc52a406380b2018c609805901023042031c063197a32ec040c83100f1018e03180811799018e031809304ca01f2031d0e900f21e442c480910ae227b40e580630321024603c87990cea27a40e5806309cd02060d089ef00fa072c17d8c9c80b301640d0809080cf15dc11d4059826a016403381ff14ed019e01c849b026a154c023805900fa019c0538399013200ac0ff8a4080b300e424d8067026a154c02380a7014201cc059805902360202059c54f178d029e4f38019014a153c2248cb880cf0d0c033409181220524033c1a1014e019c1f240a78342019c06e8091961a07e454c4067807212fc2a7809100ce028464c8b770d9627a2050c1350a9e31c2033c135063202845ae854b18e6080c577832900ce29da050c09100fa154c023803909360e6404c880b03fe0b1c517409993b608dc2a589ea812304d42a9804713ce2dd400c80a1192d02162a78b768103153c4f440738a9e3262007c3a502ce4602000c085001e02043148073010a054400086251206189c0d582790bba176c05e4073808e01cc04280911d323a441e492bd1d1d02460238073079a3a42040c0010c4a101a039c08500e603b41f680850002189c2ee86290c4a240c03a8279009a02440ab80991ad2020471240918c4a000431482790c4e17740f28d571c1a02060d58b0280e7003c00086250b45003e040808507de024400780a71599003e039809103520454040800f010a00042ee86290bb618941f6806504f203940a58e251b9a06c477b86bb026214fc3c340a78102189c94f8abe8123003c0488099810a055c0534091810202141f680c50209020604280010c521894238826900e7026421b807301023132039c099016604540608091001e0214039814b086e16ec2e186bb06220a8406681bf11f20682048c08500e6003c0a58157000218a42ed853b04ea0242060c0b3008e03040078085000217742ed81571d0a155448185230a7e35a40fe8e4c8183129c56640b3801e021431385df0182011c0ab81511b3602cc0af40c18182003c0998d9b0bbe160c04286271cea0fb427f87ae81830fbc04240a782a2366a04cc08501820fb4007808502ae003c09980c10132029c06c8ef70bbe11ac4af801881b304cc2ef85dd0bb6366c2eb81ff01b1029e2ef812512be006409580a71b1504ce0a8808482570fa40424125810a0fa476140c18132177c007804702be3bdc0ab80848133003c042862702ae13e2007c099018202141f48e8f07de3a7c74883ed1d32000473b86270c52176c2ef86251c1a1944271801908d607940a28db71116003c24882a9180503062cb8e911d32011c68b83c71d1d02662cb8e91010a02641f780471d3217742ef83c7032e3a3a04cc62709fd022e1e98046810b189c042808b253e1352045c099008e03041eb808a8183026402385dd0bb6177c68b8d2500c620a204cc0991a6a02142ef85db1a52011c68b8d25078e04946984099808e02142ee85db0bbe0e94060808b07aa0f2c4148ecf09e640cc04c408b808e17742ef83a5018202142ed808b024b13cc26140c1827e0f5c1e88eba810b021469c80471a2e3b141e58ed4810b02141f58085089a041477b4085810a3744060814f1d4103060928ef681173aec76083cf1a49021609280010c4a168c2c185dd0c52176c09b808b010a14fc705827100ca091c07b408b8256000431285a30b0617742ed85df0116155409981e901822a020f4c0010c4a168c2c185df03d2091c54141e980021774095808b067e18942d185830bb615541a481338bba176c2ef8aab14f62ab47f190eb12ea07a454e408b800218942d185830bba176c2ef854d0a7e011c0458aab14f62ab48758fe3153a21344ba408b8bb6177c0458a8104e62ad2045c5bb0b86177c045831106621ad45418133156d04de00086250b4617742ed85df026e153429f8047010a2a245478a75151a2a441cc85e31b9504de2ed81250bba177c09b8a89151e29d419f835c826f00043128629010a382c13885dd02250496313849b09ee0412073c12516c10316313838c814f12845664085810a08c43644085800234641168e32810318a400081ed0bb638d40d087f08003166404085dd0bb615542df85bb0a8600042d08293010a03ac09b82c2810b17740428081008e177c6988d29078e24ca042c5a10102021402385dd0bb600040628b1700ca068407b81870c2619ac87a8112810b) (ReplayFast.packedGroup 6 0x1fe023854f093e01fa04ac0390772025c1d9849f048a0aac04a4097a052221204ac1ff15e5020e02380830772025c24f8a1302ce025204bc16723c5020e5538a1d14fa0e6424f9258803b003c2a5854f003a03742a78083151201f454840838a9e284c1018a7a803b153c007801d010501fe57a81fb190500762a7804b001e152c2cb85a108764af41f6875d003e01a401c82271206011c0548107110a084404b807f0039041e1ca914a8153153c025800f0a96165c2d0843b257a0fb43ae801f00d200e411381ff012e2bf402392bd16da08440eb82ab0871025e5c48b1519da48b460e408398ce07ec576407f87324962034c2271206011c2a780690936183425d84bf012e004c03f818d042208ac5ad8b6d073245ca03fc01301060ee403f40838a9e02a45c48137190633b40a0808306620ddc60e40a9815207ec57a40a99cfa0e640cc4097844e011c2a78013012e02a45538a7d0f962a7a054c0470772059c8d24097831a285453a8a89012e0e6429791a4810328541018a88803b07fc58a400f84a2012c2a7854b0b2e16841f6875d1206092400f801b003a00dc02680cd0a5615a46a7808103be4af404e83571206011c076800f23762eac0be81431c26178401489dd2472273204ec047015a02a4412839101f9003e481800f09c2240c3b3814b09f2258c0db8e13013a3fac3b790e6813b07fc06c400f82ce003c8e791412392086480540818eba00741f684bf0c1a12ec95e8013013a04044b18080813b0d5c02384c705c60362040c357175605f408084c72341012e2fc854b0b420fb43ae804b1206007c18b826f0a560fcc0a687051be9012e2a785f90a9616841f6831707e60204063804d0096007468d817d020d020618b85f907e6053424d8593008e012c00e801f044a37d409e9345010201ec08b835b013a05f4080889d130a262c8358988822f013402581bd000a041e08086a281bb28741018aa681b326744ba821113ed029e2a98746812b03648c2403d807a0062047c1ff02a900f61228fc9027500c629482bd0afe00f42d1858301ba023c01881cf02620ca4138823305fa044201ec03d012a0ca415e857f08a209c40838704807b023c01e843b006203740e780290262044442a875f0ca6048a01ec08f01ba00c41d2824909860102018c1490652029c34c8111011e14a4018802906520af41b0857f04a24b2c168803d120619641a582ed07fa09fc02f83fb26f60ab40ce40a7822e023c19482bd01ba15fc29482730b461f041258077014e4b2a125c7c1065211c413a80b5049509d6023835308fe09d2139c08f04e614a213ac4830f9e220a139c2d110ae114a053c9030e31023e08882bd065215fc13882330a9a0374098808f049a16141394091822e044404981310ae215fc053809084e707fc0e240a7913200a2048c32d022218540d080a7012207a2134c0f1012607f2043c1cb010d099e0048265840604c2005c00b129d04c6005813080e7002c0394263801622b2130c00b0571097600582f2813f002c04f425780161aa2129c00b05690936005841c80cb002c0324247801611a20e7c00b039d08ee0058840846f002c8a6423580160f6a116c00b0b1d085e005931483fb002c88741f3801625820f8c00b12b907b60058b7083d3002c5e141e5801625ea0f1c00b131907160058ab88387002c57c41bf80162c4a0d4c00b15b906960058b268347002c5f441a1801632da0cdc00b19cd06560058c948327002c5de419180162b0a0c4c00b135d05be0058a4a82cb002c504415f80162c020abc00b151d05560058a5e829f002c4f141458016268a09fc00b150104ee00589d68223002c0888ab5012607fc0984111801648a2078c00b06fd01e60058009073604c2033c0df02a900b6088811b0d45002e0058067005a01e43c880f102762f6a078c0790f22019c0788c1f027715cc12b40f180f21e4403392550b12213c0784117822e0ac209bc54f19a9045e04a832b0c3e188415e8271013a0dd41bc82d116fe1c9c0d281510e31025604a81171a6e037409b802d039d04de06e8d37022e0e94042831f12060d32099c49f008d04c60988028810f021c34d8194826332a422d824c82571104023408784c23ba43268701010e0da2092c459027504161ca80468207116c2f8810281f70e5c02340d984ba4042020c04107e2011a066c62b11a1031611a84fe815702ac60281ff14a502ae2a780a7981201e43c88f47180d000600086ea807f000401f40a38002028a050c0010fb102160008682810300040f84077800218c2039c2c917d101b629b82530641005e0f9801680b3037c0e240298052153c02c80730101016601480590656021418c837901420af42a58077214201b204cc2db008d0216014854f01322a4c0428029014e0164055831503f203145834099813200a2062c1a3063e066c0e140ab862a00e4195816f08ba19541b940a780e6295405081ff181902162a9802880fb184c35c407380fa02140bb857700e502160148073010a02661a180a6810b0264039c0290a9e01cc03e8183152501ce03980850051024619c816a80e701cc1a1802880e701f404880a1015600a403985ed0946152c2c98cc1060e31c2055c0290aa6011a050c54f00510246014854f197100a603e8091202e00a2048c09100b220ac66140919f36)))) (q (q (ReplayFast.packedGroup 6 0x22000c0090b26009c011854f0c42182c2a980008047111c2428e4300460132027c97514b22a745198f0f1559008e0678022809b00f4223862f0c56009c020923d08e100f62a98008804f00242a98487007a12140268026807b121c02980cd0b4200242438053019a013c26784d30746120c01e83f30c5618bc13b82910072164c028802480ab47ec90480d31f29014600484d50072147c0dd80d7037900f6004860b02c5009e02a80510082008e2d080cc803b153c004401188f22eac020400b92d207fc4da40098012024c00540098012004404381a8802300a40fe80110016068c0d0802708b6088c0b24011801605f400e400b80ca002c078801100463ce403781e8804703c40088613011e1e849398029015e0442005c0910015004609885770022059411b81a303421e84939906900510046005803d0022066c0398237026215dc92381150136347c19685cf0d31004604680790346023c19a8337046e04c42bb87a124e6002c0f8803d208e00a40118011063a0fd422181ee811b01e40d1808f066a0cdc11b81310aee1e84939800b03e200f40e690470052008c00883f503dd01e611b808f0262068c2bb87a124e616f433d800b09a606840f981f1007a411c014802300f213a426283f503b648cc1c38765040605c40f540318aee00c2037c237011e04c403781650aee027a037c237011e04c4037808d0afe08b42bb816a811f0024047411183420ce40f440af89d2044204fc5bd0cf6158c9358181070d026e13281a4811b023411a800901363ce4055409b8c2608d48418f3902ad023611a8f3902bd01e625c846108c60f0c0e4406d9ee246ac08391b2807b04c407d8144801304dc2a28008806303ec4ac40098062002200dc5950b450026014800b026e154400484d50afa0904013824d080a026c00d803d0626027c04a91b4807b0b2c088401b822207f426a82cb013e023422d88388017006c005803d00f20c4c005803104d201b408f80af025d047e0f181ce815f12747ac861302920692036c06d001600c412b4079801600c412981f9028101b60048137001500f6036803d001600c413481f9025e06940df86130036094c72781ec8037002c018801a80db00f40048122807b002c018814b027e055c22b800b038a184c134888b1c520a6c19581408077184c22b85ed0ab5002e057803b00f200f400582690c321e849c18e610dfa0b2408f819500da070a08fc2690c3216e432f87a12706398437e82c9023e497424e826300da066a08fc1a100da057a03cc0af007609a411b8079032500f6057803b04d200f408f823700f316243d981a300f2029208fc269015e08dc2bf811f065a05ac12380930245047e01e8207015d00f611b803b015e09a40ca8193042e047c01e403b815e09a409d81950c26099c0e18193023e00ea09dc009026207fc0e280af001204c40b781ff0c321384005826902aa16243d085b90b7a1bf49c1865f02fe046c0a7813a82ff11cc0144155801204c40ff861909c2061c10185bd02770b24342867b17aa14dc5f6832101be06bc13e82af05fe0742057c0af011f023c09840af82aa07e404981a88017002c09d81a9015e091209dc00b010f07e40aa400b8016021c0c9812f023f065419c82690a21021e04380af8736024c09840878036002a03cc0af03d1006e0138064801705fc09d80790016006c08f8189010e07e40f241898c2605260fc81c4823f09a40a486130b121ecc08f401b84a6006c86e815e829f05940c482c900d9047e08f814f02ca02be85980ae80f301e409d41e38c260682005c19b0c2606fc134800b0406086c4338130827705fc0e1813b03f6006409f800903c604c20fdc269032a184c2c486fd0396082409f417f84d208dc0bf8195032600ee01d813a82ff08dc13481fb0ac61cb4103817f1ae607a2103c2691c8e08dc2bf8269040d07ee11b857f04d207ec72382078292046c19c822d02d507ee052816f801204c40ff816e83db0694057815e83c707ec0e141d788de25140dc411f8236021a008d2d926ca391c02284b908ce061c68187bd023e1154098801102e6488c101823f064d073e72781ec829305240ca414582622544088408d811a05120decb0f037a26744f88207136906f60ff8965024225a20dbc9fd133a3b5c4da41b3887203dc07c80d11031067604b8f6c81af1ea449e809701ad066608391b0804711540118028832304cc361417f8312046c0c9417d86721ba42d492310221052e0048064811b02340c84149823605920a0c26103c904f6004823d026f00c4032412f838607e409f412383fe04c2090c57702ed011e1e38046822f0f3402341078796011a06ec3cf008d034e1e8804681530f5c02340a78792011a04bc3d9008d02561dc80468107128c023407f8952011a034c121191100862a780a6803b068c2a2823b164a097200dc1e3039606a2007c0ed08764af4025800f0a96165c2d083ed0eba011c481801f0036008402680690072007428990bf0bb2114c8dd8bab124a05fc4358359098e17840d9401d88764af4025800f0a96165c2d083ed0eba007c0348227006e240c023854f003a020c04a807f0a7a052c04b85c121f6463c89790012122077407c80d3076a0ec410681b1025e088204bc039012e02a4155925907323072054d0a31629025e12282ab15e9) (q (ReplayFast.packedGroup 6 0x165c2ce802f105a2eac3e787ad028600d406991b480c300f42d08043006636f48d58047236501068cc917306c643f2019c033033a46ca019c11701ba3dc2017c02f1eda02a48d2402f814e034c7b54021806600bc07680eb01ca0074020885700ce054401080e300c10086017806702a20004010848880cf007405585c900ce00043a3844680cf00bc01380ed0082215c019801d01c6027405c4061817204d40828061026602b2030d1eb20a6478c8c4910d202a0184211818f00cd02e605c91d323b2011c8e640b98172474405391ca8173022c08b91c8812f03d408d80fa805f00bc020c111023e02aa017c01d005e11440628040805f02d405c84dd00aa00bc05a8143004e02dc11480d501de008409f804d09b604f202ac055012e3e4408b8f98812f025c06e91fe806304f40184105826a02f407e4051820a03d2027c0270fb90016002805080970014027400b800a002a004c04b001100860108008813b001404e4057800a015a0a0c0050869042e0858008827f00140b44025800a009209ec005074101ae0358008815b0014056413b9a9e002209cc0050a6103f600280fc826f001421c4135800a2092098cdf5001104be0029312825b358c0044123a76a0022090c005251d047e18b80088227182c00441118bf20022084c5f70011040e0028c1e81f700144db40f7800a296207ac005048903c600289b481b700141ab40d7800a305a06ac00506a903460028a5c819f001460e40cd800a2d0a05dc00514b502be306800881570fcc004409f800a2b5a04dc00515a9024e0028c20812312d4004408f89820022046c0690749021e015896c80ef00ac4cb4073800a1274055406f800a02aa021c0090aa600242a78009010e12fc0218a1900de3dbc03980810012021c25d849b1d361394187874d011a1cac0cc925c80e70024002804300de3dbc04384bf034e08c4009917905260b0c92991be80df00240028087097e12ec481910301a201cc0cb86f30df646fa021c08704a2010c8bc8077200e0354137806f1ede05340a9909b209a440c57583f705be19bc3db86d5002609fc0c2406f846201ba03bc251120600247b781390cc61b5411880db0a961c8c157916904fe382c0094043810e3a740219007120609b4135807701760262021c00904a2021c021854b057e0adc047814d02a636f403a909b209a440c8d4801f01ea27fc1128667002646c41be821e811f002404384bb00de069c00982251ada0262037c009010e12ec0374087a36200248de80d31ede029c8d4854f114e02d405c80c509ba46fa034c4bb0011012600480490a9e03da024c00900d22a0c024897d0562173c54a4049800a002455b854f155a15c43df8069150601245528a611f92164c1d04069952201245528457093a00743df8f4b155901263df801d155a15dc0248d37003a2ab42bb804900d208bc54140698012007455680fb156e14141a18a39058e2a442fa819080cb12fc004404992fa0124004859314722a4401480650a962aca016c0090a9e336c0ff8aa4805700ac0168a8280cb185c081402d801200ac2a781ff191100ae015802d007200140c18244805b0014122812100570024015854f16c215dc016402b800a0024015824500ca153c5418a7b0686154c00c808303960a642b88a7e80cb00240328343003101960028009005600f404182450396153c15d87550d0a0d9c00281ff00d100ae0158259001100e6004854f14f500b6002824502ee07fc515402b83fe29d2002c009063200240168065047a00e424d802b000a024400c845703ad001601580090a9e002404d802d0aa6009c00280390936024c22b808f0e521cd40578087013e125c1018095154d02be4be8e6f1499027e0048735243a00b4013803909363ef40438693141a28746c08938812700b4032809281370024002802d00ca154c36e865f003a023c049ca7b1f7a080c509408f801200e424d808e8057002401680650aa6001401c849b12de29d451f802b017a0074544402d8012153c00481ff0aa600140498009047a019408981b500ca00b2049c0270211024609e800500ca1de2047d25d1d0202f44ba408d942615e453d400f801e0022043c5eb0bda063203cc0bd1cfd01be1d2816723510016004832b06f216842a780390c12019401e83a50a960014144806f00f20b5c95a8073013101e66ca809880e7240c93b406f80120cac1bc82c1038200f401c820f0132054c3e9400580120cac1bc85a103820a542a78065007a0e9401c835f0132240c0a9800480cb04d40044053a35e470402391b6802300448d640359e5e3db401a84910319013602680531ef202a48e94053814e041c7be404da39a3ddc06991c880633da48cf80d32335008e2b3800880233dcc08391b4800300242a980090c5e18ac026800107e617240118483025a058a000c031009a00040048593099e11ec032801100a5019600484790052133c26a859309a618bc3158039001e11c4153806f00ca02aa037c0830c9e47fc023920880cb002426a854f0072193c03281b70396446c023911680cb07fc28c8617074248ca018c009099e164c018802880a724940ad4031801200e42a5854f00a2014c0188b81153a060c66d40318c2e00c2029cce1153e060c5c14051982e07fc52b404d8012133c26980390b26153c0d940278a96) (ReplayFast.packedGroup 6 0x542f580230036007407b8a1b001a28cc00590ed04be1c5200dc01d00360034442401f803a0034066401b8046005416382111bfe00740fc809e802f000401c801583fe000400a8017005203fc53f4017802a07fc0008a82802b07fc03e80488027008c1d6929c8023084419d8f1d05461ed42da81e0801703dc19d8a32800f018c450400383ba005a000c00d007a01a4000800309c2036c00584d50f8e001c00f815b1756090a003c0070006138400580db09aa1f1c2008141002600ca005c003000e000427084d5001600446d980b10042077a008c00309c21354003800b0002056c12180b50192114c02a400b800602b40418ef90026006c00a847d1f3204f436680a104621062003c0010006138406d8489002a135402680ad01063e648f7810723fd000e001801d01fa07fc09e4003803a009c012803d0022036c0c680070122000c01a802c8007024426784f909121e7c3f392bd0005001e03780a516d6328c64f80070a06016c079800a804b00443ea80a516d6328c00e8027193e0634281800701e62a1a008c03d004a00c4008800101b6007c26a8f7f23ba034c8ea4031899e024427c8031006a1e7c3f3820a806b024406d84cf2536022400983e10067007401f40318122133c06d8605253e00b63bd804c804b1f5405280db08ce13540348029004a436c0b6817102e600b424791dd220e476c3d992a5037201146c4875a804b06ec2f04009804e0094011800919d2008c067857302ed0026012802303fe02ec0048aae804b008c012802f804e2e22012c023004e07fc51a40238b0a001c0068a37003a0034003858503fe2e2a003c58b0b1a17ac01780070676008c02f82110049001e003858503fe0342017c203000f16140188ed7005e17ac2c58035006e49ac100805f0a4e084c0198ad30c260b1c35788a1103206c402e8006806f1ed442d40338676184c019403586760b1c309926100671b8c34e86ff06ca097c2c4402f8b0a00bc0c18031803a040a017c02f003a03da017c33b0b1616342f5801d103a00960128ad310323b5c0d88058804b195c3dd927880470b1c19d82ee80070094001401f8186000a00dc147000500660918002802b054400140138226000a008c0af0005003e24e800e801b047c001400b8a060cec16385ef10b60bbc287810d103207dc10182050f6608540d880df254a228402e86d0801315c40bb40058006002c08f81ff133a0b1c19d802701b227dc151858513f1000e0178065004e0074017808f00d2008c017808f00d2000c002925300190016017808f00120014229400380060024017808f0b42004c00a800508a6494c7b94005800a00bc00180090b42079c0348111019600440518b9a802b041c118917480273dac1189172802300bc04780690012008c217800d82ce46b2004c02f011e000c03480230131000e002802f029a023c4818111000604c41858e0b0ba20b54035843d0a5602dc03d8db30012010c00a812b0135000e008812f005e023c02b84530086240c002814d1b6601d400f8ba5002604840a982df0272031c0d680031026038400d859900a60dac146800d21390046017808f120600140a6812f1b6601d400f801d02222e94186812102a601a4315862d0356043c2bf859f020246b4967807b0ec50016017808f005e019426a8005029a01a40118010802b07d40238040801f4a0492e4005804e00bc04780050066007400780490c26005445a85890f6603e409b90b30101005600e81e7030e0944158813b074a059c7b58159033e19ac801400f803a00bc0468031000a00740078b9b0b420262007c229044e0e4c3a38098800b00bc0348031011e00741d2800f003200d405b80eb10ae08a40098015073601040024035805e01a40188033011e240c00e83a5001e00640c38075003e00dc1138013002a0e6c84b90fd200606c4101876e801f003c09580428007000c20b904a806700bc034801d0062009c0278061009600cc01a80f50056060c4ec4035805e126c163806d1cf601e401a406d80ce07fc655406780de03040c64033809600bc24d807703fe00cc01a8b6d019a072c059404b805e126c04380490096184c05e8d3f08ea15c43998679114228da030c04f004e00bc24d811500c2019c0438c27023625bc4bb89750bea025405e889480cf004c03381ff01cd019e108818b0306025a030c229044e02dc00f8e00809f023c01740359702409c64f403393be267473d89f080630194017c03d006a00cc018801d001e112c228802f04aa13e2019c03109e2042a018c01d008600f401a803100e2059c1d291ab022e4692018c0310152022c00e80f9030604da018c0a9007a009c018800f008600cc0308dbd00cd00ce01a800f0afe168c27e8437120605ec1374031809e00cc02185a101b62e6c018404f80da02a402787b7007a009c2bf89030d8205d4074802e80db02a4055839e805f00bc036408b807a022c030809c8117027404585a10085022e04e808b022e00cc6de91a4813b0274055c1090155027600e809d014f01240ff8cec813b012404e80a7016e012400e803d015604441138747003e01d401788d4814f029c11480a9822202aa053c049013b004c1088049003a02ac08881ff1719019e08b808b234900d626a8179006a003c0218117236900d60bc801d004e02ac01981110086))) (q (ReplayFast.packedGroup 4 0x2c007832d000a004c00a8523019a0844008861f003203f40e98e3c8023000400a800b000a003c00e80f50022021403980d68023002c0078013000a005400e80cd0422148c008808f065a15fc69b81d309aa456a008c001065a03d42bf802903a602fc04280d700a201fc0959236801f0074000800f0026001407a801501e2046c82a86d700020b1c07a85230126019c00d803a801f001400a801e800b007400b8013001600540078011000a008c2f5800d065a134431a81830f664a946fe81d916690046007800d002e002c00a89fd025a0214a498140801f00340098015004217ac0118011000200a45b08b810c6a172c3d986390f46102c207800f16d9008600a8cdb000200546448021093a32aa010c001002a322400680130052251c5c6861702ba0b1c08e8119004a00840924025842217cc22c861708da096c394872b0a16143493992830e9a071c11c88cb0d2a08742734021882a103c6938caa802f00040158015003a005c0068b8d0be600a40b0850919e1005e000802b002a184c00b92a50b124154006801d0251005e011801d002a1ecc78e800d0d262db2009c00b002a005c024801d002600345194013803a207407b802304a23c743d992a51142011408c8029049e1164009401b8a12040a005c00b0092005400e81268017) (q (ReplayFast.packedGroup 2 0x14053800d001600140048003154e003c16390ed045637fa001c00d0012002c05e81ff0c2600340028a3510460b1c00385ef21da3c746ff811d023209fc3d980290006116428381d4800300045b14013800229f2008c001191d003e002802e8017002c002802703fe02ea005c005004e033a002c00d003a) (ReplayFast.packedGroup 0 0xf400e8027001600140018011001a004c0c180008007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38469 : (runProg 6 (evenMask 217) (s38469,get4 s38469 0) p38469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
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
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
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
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h18 h26 h28 h30 h38 h46 h47 h64 h76 h80 h84 h90 h93 h99 h102 h107 h109 h116 h117 h120 h127 h128
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u82 := (R u18 Z864 18)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s38469 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4130 u84 84),Z6988,(R u1 Z3 1)⟩,⟨(R u26 (R u18 Z881 18) 26),Z5049,(R Z7829 u99 99),(R u26 (R u18 Z881 18) 26)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5616 u127 127),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6292,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4356 u117 117),Z7222,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5155 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2177,(R Z5773 u127 127),Z2177,Z2177⟩,⟨Z3417,Z6512,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4591 u107 107) u109 109),(R (R Z7447 u28 28) u80 80),(R u1 Z404 1)⟩,⟨Z1379,(R Z5283 u107 107),Z1379,Z1379⟩,⟨Z2507,Z5958,Z2507,Z2507⟩,⟨Z3618,(R Z6708 u47 47),Z3618,Z3618⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4924,Z7697,(R (R Z649 u93 93) u109 109)⟩,⟨(R u1 Z1672 1),Z5488,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2816 126),Z6128,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3825,(R Z6856 u99 99),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4167 u84 84),Z7037,(R u65 Z23 65)⟩,⟨Z958,(R Z5071 u84 84),Z958,Z958⟩,⟨(R u7 Z1981 7),(R Z5642 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3198 126),(R Z6330 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4400 u93 93),(R Z7265 u99 99),(R u7 Z305 7)⟩,⟨(R u71 Z1174 71),(R (R Z5174 u84 84) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2245,(R Z5800 u107 107),Z2245,Z2245⟩,⟨Z3469,(R (R Z6558 u28 28) u47 47),Z3469,Z3469⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4634 u109 109) u117 117),(R Z7568 u28 28),(R u76 Z467 76)⟩,⟨(R Z1469 u30 30),(R Z5306 u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2611 u82 82),Z5994,(R Z2611 u82 82),(R Z2611 u82 82)⟩,⟨Z3689,Z6743,Z3689,Z3689⟩⟩,⟨⟨(R Z699 u80 80),(R Z4962 u117 117),(R (R Z7738 u28 28) u47 47),(R Z699 u80 80)⟩,⟨Z1753,(R Z5515 u93 93),Z1753,Z1753⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6168,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,⟨Z3873,Z6885,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4206,(R Z7100 u99 99),(R u1 Z40 1)⟩,⟨Z1047,(R (R (R Z5107 u84 84) u93 93) u109 109),Z1047,Z1047⟩,⟨(R u38 Z2041 38),(R (R Z5676 u107 107) u117 117),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3319,(R Z6422 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z327 71),Z4447,Z7320,(R u71 Z327 71)⟩,⟨(R u120 Z1228 120),(R Z5218 u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u76 Z2288 76),(R Z5823 u109 109),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3519,Z6610,Z3519,Z3519⟩⟩,⟨⟨(R u76 Z525 76),Z4686,Z7597,(R u76 Z525 76)⟩,⟨Z1564,(R Z5435 u109 109),Z1564,Z1564⟩,⟨(R u116 Z2648 116),Z6030,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3735,(R Z6782 u80 80),Z3735,Z3735⟩⟩,⟨⟨(R u71 Z748 71),Z4995,(R Z7762 u28 28),(R u71 Z748 71)⟩,⟨Z1788,(R (R (R Z5555 u93 93) u107 107) u117 117),Z1788,Z1788⟩,⟨(R u121 Z2952 121),Z6204,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3923,(R Z6910 u99 99),Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4314 u93 93),(R Z7173 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1092,(R (R Z5126 u84 84) u127 127),Z1092,Z1092⟩,⟨(R u121 Z2117 121),(R (R Z5704 u117 117) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3355,Z6464,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z343 7),(R Z4498 u117 117),(R Z7392 u47 47),(R u7 Z343 7)⟩,⟨Z1352,(R Z5249 u107 107),Z1352,Z1352⟩,⟨Z2454,(R Z5846 u127 127),Z2454,Z2454⟩,⟨Z3572,Z6658,Z3572,Z3572⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z4732 u127 127),Z7637,(R (R u76 Z597 76) u80 80)⟩,⟨Z1606,Z5467,Z1606,Z1606⟩,⟨Z2735,(R Z6076 u99 99),Z2735,Z2735⟩,⟨Z3783,(R Z6832 u99 99),Z3783,Z3783⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5025 u107 107) u117 117),(R Z7798 u99 99),(R u1 Z823 1)⟩,⟨(R u116 Z1856 116),(R Z5579 u93 93),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z3018,Z6246,Z3018,Z3018⟩,⟨(R Z4086 u107 107),(R Z6938 u80 80),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4136 u84 84) u93 93),(R Z7000 u28 28),(R u1 Z7 1)⟩,⟨Z917,(R Z5056 u127 127),(R Z7843 u47 47),Z917⟩,⟨(R u38 Z1925 38),(R Z5623 u107 107),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u116 Z3105 116),(R Z6304 u80 80),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z247,(R Z4371 u93 93),(R Z7231 u99 99),Z247⟩,⟨(R u7 Z1145 7),(R (R Z5159 u84 84) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2186,(R Z5778 u127 127),Z2186,Z2186⟩,⟨Z3425,Z6532,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z424 65),(R Z4602 u107 107),(R (R Z7461 u80 80) u99 99),(R u65 Z424 65)⟩,⟨Z1389,(R Z5287 u109 109),Z1389,Z1389⟩,⟨(R u57 Z2518 57),Z5966,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3644,(R Z6716 u80 80),Z3644,Z3644⟩⟩,⟨⟨Z653,Z4931,Z7708,Z653⟩,⟨(R u65 Z1703 65),Z5494,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2839,Z6136,Z2839,Z2839⟩,⟨Z3837,Z6862,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4174 u84 84) u117 117),Z7059,(R u65 Z27 65)⟩,⟨(R Z968 u84 84),(R Z5090 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1993 7),(R Z5648 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3206 126),(R (R Z6340 u47 47) u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4406 u93 93) u117 117),(R Z7274 u99 99),(R u7 Z314 7)⟩,⟨Z1187,(R (R Z5179 u84 84) u117 117),Z1187,Z1187⟩,⟨Z2253,(R Z5805 u107 107),Z2253,Z2253⟩,⟨Z3473,Z6572,Z3473,Z3473⟩⟩,⟨⟨(R Z491 u90 90),(R Z4643 u109 109),(R Z7581 u99 99),(R Z491 u90 90)⟩,⟨(R u126 Z1541 126),(R Z5418 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2629,(R Z6002 u99 99),Z2629,Z2629⟩,⟨Z3707,(R Z6749 u80 80),Z3707,Z3707⟩⟩,⟨⟨Z703,(R (R Z4970 u93 93) u107 107),(R Z7743 u28 28),Z703⟩,⟨(R Z1761 u102 102),(R (R Z5520 u93 93) u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z2940 57),(R Z6176 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3877,Z6890,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4219 u107 107),(R Z7121 u99 99),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1072 u117 117),(R (R (R Z5111 u84 84) u93 93) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u120 Z2062 120),(R Z5685 u109 109),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3323,Z6430,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z331 71),(R Z4455 u117 117),(R Z7333 u28 28),(R u71 Z331 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5227 u93 93) u109 109),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z5828 u109 109) u117 117),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3525,Z6626,Z3525,Z3525⟩⟩,⟨⟨(R u76 Z576 76),(R Z4690 u127 127),Z7607,(R u76 Z576 76)⟩,⟨Z1572,(R Z5442 u127 127),Z1572,Z1572⟩,⟨(R u116 Z2695 116),Z6038,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3741,(R Z6808 u28 28),Z3741,Z3741⟩⟩,⟨⟨Z762,Z5000,(R Z7769 u99 99),Z762⟩,⟨Z1820,(R (R Z5561 u93 93) u109 109),Z1820,Z1820⟩,⟨(R u121 Z2956 121),Z6214,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3947,Z6921,Z3947,Z3947⟩⟩⟩,⟨⟨⟨Z141,Z4319,(R Z7181 u99 99),Z141⟩,⟨Z1105,(R Z5131 u84 84),Z1105,Z1105⟩,⟨Z2140,(R Z5756 u107 107),Z2140,Z2140⟩,⟨Z3373,Z6474,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z364 71),(R Z4554 u107 107),(R Z7415 u80 80),(R u71 Z364 71)⟩,⟨Z1359,Z5256,Z1359,Z1359⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z5853 u117 117),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3589,Z6672,Z3589,Z3589⟩⟩,⟨⟨Z605,(R Z4908 u84 84),(R Z7647 u28 28),Z605⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5472 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2743,Z6086,Z2743,Z2743⟩,⟨Z3789,(R Z6839 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R u65 Z849 65),(R Z5030 u109 109),Z7804,(R u65 Z849 65)⟩,⟨(R u116 Z1860 116),(R (R Z5586 u93 93) u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z3022 57),(R Z6256 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4094,(R Z6961 u28 28),Z4094,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4150 u84 84),(R Z7009 u99 99),(R u1 Z15 1)⟩,⟨Z926,(R Z5061 u84 84),Z926,Z926⟩,⟨(R u38 Z1931 38),(R (R Z5628 u109 109) u117 117),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3124,(R Z6314 u80 80),Z3124,Z3124⟩⟩,⟨⟨Z287,(R Z4382 u93 93),Z7244,Z287⟩,⟨(R u71 Z1158 71),(R (R (R Z5164 u84 84) u107 107) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2198,(R Z5784 u117 117),Z2198,Z2198⟩,⟨Z3441,(R (R Z6542 u28 28) u99 99),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z431 65),(R Z4614 u107 107),(R (R Z7468 u80 80) u99 99),(R u65 Z431 65)⟩,⟨Z1393,(R Z5294 u117 117),Z1393,Z1393⟩,⟨(R u121 Z2541 121),Z5978,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,Z6731,Z3651,Z3651⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4952 u93 93),(R (R Z7715 u47 47) u99 99),(R (R Z676 u30 30) u46 46)⟩,⟨(R u38 Z1713 38),Z5501,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R Z2849 u56 56),(R Z6144 u99 99),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3859,(R (R Z6866 u47 47) u99 99),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4184 u84 84),Z7064,(R u65 Z32 65)⟩,⟨(R u18 Z982 18),(R Z5095 u84 84),(R u18 Z982 18),(R u18 Z982 18)⟩,⟨(R u71 Z2013 71),Z5665,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6404,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4416 u93 93),(R Z7287 u47 47),(R u71 Z318 71)⟩,⟨(R Z1206 u56 56),(R Z5185 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2264 u12 12),(R (R Z5810 u107 107) u127 127),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3495,Z6584,Z3495,Z3495⟩⟩,⟨⟨Z512,(R (R Z4648 u109 109) u127 127),(R Z7588 u28 28),Z512⟩,⟨Z1553,(R (R Z5423 u93 93) u109 109),Z1553,Z1553⟩,⟨Z2633,Z6010,Z2633,Z2633⟩,⟨Z3713,Z6756,Z3713,Z3713⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4978 u93 93) u127 127),(R (R Z7749 u28 28) u99 99),(R u7 Z710 7)⟩,⟨Z1767,(R Z5527 u93 93),Z1767,Z1767⟩,⟨(R u57 Z2944 57),Z6188,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3881,(R Z6894 u99 99),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4228,Z7147,(R u65 Z66 65)⟩,⟨Z1076,(R Z5117 u84 84),Z1076,Z1076⟩,⟨(R u120 Z2076 120),(R Z5692 u127 127),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3328,(R Z6438 u47 47),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z335 7),Z4474,(R Z7353 u28 28),(R u7 Z335 7)⟩,⟨(R u57 Z1250 57),(R Z5233 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u126 Z2390 126),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3547,(R Z6636 u99 99),Z3547,Z3547⟩⟩,⟨⟨(R u76 Z586 76),(R Z4706 u127 127),(R Z7613 u99 99),(R u76 Z586 76)⟩,⟨Z1584,Z5448,Z1584,Z1584⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6052,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3762,Z6813,Z3762,Z3762⟩⟩,⟨⟨(R Z780 u12 12),Z5014,(R Z7777 u99 99),(R Z780 u12 12)⟩,⟨Z1827,(R Z5566 u93 93),Z1827,Z1827⟩,⟨(R u121 Z2960 121),(R Z6222 u47 47),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4050 u84 84),(R Z6925 u99 99),(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4334 u107 107),(R Z7193 u80 80),(R Z166 u12 12)⟩,⟨(R Z1124 u82 82),(R Z5136 u84 84),(R Z1124 u82 82),(R Z1124 u82 82)⟩,⟨(R Z2160 u58 58),(R Z5762 u109 109),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3382,(R Z6484 u47 47),Z3382,Z3382⟩⟩,⟨⟨(R Z386 u80 80),Z4566,(R (R Z7420 u47 47) u80 80),(R Z386 u80 80)⟩,⟨(R Z1364 u28 28),Z5270,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2482,(R (R Z5859 u117 117) u127 127),Z2482,Z2482⟩,⟨Z3595,(R Z6680 u47 47),Z3595,Z3595⟩⟩,⟨⟨Z615,(R (R Z4913 u84 84) u109 109),(R Z7688 u28 28),Z615⟩,⟨(R Z1654 u128 128),(R Z5479 u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u62 Z2777 62),Z6104,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3805,(R Z6844 u28 28),Z3805,Z3805⟩⟩,⟨⟨(R u65 Z856 65),Z5036,(R Z7818 u99 99),(R u65 Z856 65)⟩,⟨(R Z1866 u99 99),(R Z5594 u117 117),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u57 Z3032 57),Z6264,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨Z4116,(R Z6972 u28 28),Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4160 u84 84) u109 109),(R Z7018 u99 99),(R u65 Z19 65)⟩,⟨Z940,(R Z5066 u84 84),Z940,Z940⟩,⟨(R (R u38 Z1945 38) u46 46),(R Z5634 u117 117),(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6322 u80 80) u99 99),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4390 u93 93) u109 109),(R (R Z7250 u28 28) u99 99),(R Z296 u102 102)⟩,⟨(R u71 Z1167 71),(R (R Z5170 u84 84) u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2212 u47 47),(R (R Z5790 u107 107) u109 109),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3452,(R Z6550 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u26 Z450 26),(R Z4627 u109 109),(R (R Z7473 u80 80) u99 99),(R u26 Z450 26)⟩,⟨(R u76 Z1439 76),Z5301,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u18 Z2579 18),Z5986,(R u18 Z2579 18),(R u18 Z2579 18)⟩,⟨Z3663,(R Z6738 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z684,(R Z4957 u107 107),(R Z7733 u28 28),Z684⟩,⟨Z1726,(R Z5509 u93 93),Z1726,Z1726⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6152,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z3863,(R Z6878 u47 47),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4196,(R (R Z7075 u80 80) u99 99),(R u1 Z36 1)⟩,⟨Z1038,(R (R Z5101 u84 84) u127 127),Z1038,Z1038⟩,⟨(R Z2024 u99 99),(R Z5671 u127 127),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6411 u28 28),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4434 u107 107),(R Z7299 u80 80),(R u71 Z322 71)⟩,⟨(R u120 Z1217 120),(R (R Z5192 u84 84) u127 127),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u76 Z2283 76),(R Z5817 u109 109),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3503,Z6600,Z3503,Z3503⟩⟩,⟨⟨(R Z518 u12 12),Z4666,(R Z7592 u28 28),(R Z518 u12 12)⟩,⟨Z1557,(R (R Z5427 u93 93) u117 117),Z1557,Z1557⟩,⟨(R u116 Z2640 116),(R Z6018 u47 47),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3719,(R Z6764 u80 80),Z3719,Z3719⟩⟩,⟨⟨(R u7 Z722 7),(R Z4987 u117 117),(R Z7754 u28 28),(R u7 Z722 7)⟩,⟨Z1773,(R Z5545 u93 93),Z1773,Z1773⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6196 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨Z3885,(R Z6898 u47 47),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z88,Z4248,(R Z7154 u99 99),Z88⟩,⟨(R u18 Z1082 18),(R Z5121 u84 84),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u57 Z2089 57),(R Z5697 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3341,Z6452,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z339 7),(R Z4484 u109 109),Z7364,(R u7 Z339 7)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5242,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z5841,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3564,(R Z6650 u99 99),Z3564,Z3564⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z4718 u117 117) u127 127),Z7623,(R (R u76 Z593 76) u80 80)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5453 u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2723,Z6068,Z2723,Z2723⟩,⟨Z3776,Z6824,Z3776,Z3776⟩⟩,⟨⟨(R Z784 u12 12),(R Z5020 u127 127),Z7787,(R Z784 u12 12)⟩,⟨Z1836,(R (R Z5571 u93 93) u127 127),Z1836,Z1836⟩,⟨(R u121 Z2964 121),(R Z6234 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4074,(R Z6929 u47 47),Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4344,(R (R Z7199 u47 47) u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1128 u82 82),(R Z5150 u84 84),(R Z1128 u82 82),(R Z1128 u82 82)⟩,⟨Z2167,(R (R Z5767 u109 109) u127 127),Z2167,Z2167⟩,⟨Z3388,(R Z6496 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z395 1),Z4582,(R Z7439 u80 80),(R u1 Z395 1)⟩,⟨Z1373,Z5275,Z1373,Z1373⟩,⟨(R (R Z2503 u80 80) u128 128),(R (R Z5871 u117 117) u127 127),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3613,(R Z6692 u47 47),Z3613,Z3613⟩⟩,⟨⟨Z623,(R (R Z4917 u84 84) u117 117),(R Z7692 u28 28),Z623⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5483 u109 109),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u62 Z2790 62),Z6118,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3818,(R Z6849 u99 99),Z3818,Z3818⟩⟩,⟨⟨(R u26 (R u18 Z875 18) 26),(R Z5043 u117 117),(R Z7823 u99 99),(R u26 (R u18 Z875 18) 26)⟩,⟨(R u38 Z1879 38),Z5611,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u121 Z3048 121),Z6276,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R Z4121 u84 84),(R Z6979 u47 47),(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4131 u84 84),(R Z6993 u28 28),(R u1 Z4 1)⟩,⟨(R u26 (R u18 Z882 18) 26),(R Z5050 u127 127),(R (R Z7831 u47 47) u99 99),(R u26 (R u18 Z882 18) 26)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z5618 u107 107),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6298 u80 80),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4362,Z7223,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5156 u84 84) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2180,Z5774,Z2180,Z2180⟩,⟨Z3418,Z6516,Z3418,Z3418⟩⟩,⟨⟨(R u1 Z405 1),(R Z4594 u107 107),(R (R Z7448 u28 28) u80 80),(R u1 Z405 1)⟩,⟨Z1384,(R (R Z5284 u107 107) u127 127),Z1384,Z1384⟩,⟨(R u57 Z2509 57),Z5960,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3619,Z6713,Z3619,Z3619⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4925,(R Z7698 u99 99),(R (R Z650 u93 93) u109 109)⟩,⟨(R u65 Z1692 65),Z5489,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2825,(R Z6130 u28 28),Z2825,Z2825⟩,⟨Z3830,Z6858,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4169 u84 84),Z7048,(R u65 Z24 65)⟩,⟨(R Z964 u84 84),(R (R Z5072 u84 84) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1984 7),(R Z5643 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3199 126),(R Z6332 u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4402 u93 93),Z7267,(R u7 Z306 7)⟩,⟨(R u71 Z1175 71),(R Z5176 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2247,(R (R Z5801 u107 107) u127 127),Z2247,Z2247⟩,⟨Z3470,(R (R Z6560 u28 28) u47 47),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4635 u109 109) u117 117),Z7574,(R u76 Z470 76)⟩,⟨(R Z1470 u30 30),(R Z5308 u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2613,Z5996,Z2613,Z2613⟩,⟨Z3690,(R Z6745 u47 47),Z3690,Z3690⟩⟩,⟨⟨(R Z700 u80 80),Z4964,(R Z7740 u28 28),(R Z700 u80 80)⟩,⟨Z1758,(R Z5516 u93 93),Z1758,Z1758⟩,⟨(R (R u120 Z2928 120) u128 128),Z6170,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,⟨Z3874,(R Z6886 u80 80),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4208,Z7102,(R u18 (R u1 Z41 1) 18)⟩,⟨Z1049,(R (R Z5108 u84 84) u93 93),Z1049,Z1049⟩,⟨(R u38 Z2045 38),(R Z5678 u107 107),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3320,(R Z6424 u99 99),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z328 71),Z4450,(R Z7322 u28 28),(R u71 Z328 71)⟩,⟨(R Z1229 u84 84),Z5220,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2289 u107 107),(R (R Z5824 u109 109) u117 117),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3521,Z6614,Z3521,Z3521⟩⟩,⟨⟨(R Z545 u107 107),Z4687,Z7601,(R Z545 u107 107)⟩,⟨Z1565,Z5437,Z1565,Z1565⟩,⟨(R Z2665 u99 99),Z6032,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3737,(R Z6785 u80 80),Z3737,Z3737⟩⟩,⟨⟨(R u71 Z749 71),Z4996,(R (R Z7763 u28 28) u47 47),(R u71 Z749 71)⟩,⟨Z1791,(R (R Z5557 u93 93) u107 107),Z1791,Z1791⟩,⟨(R u121 Z2953 121),(R Z6206 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3927,Z6912,Z3927,Z3927⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4315 u93 93),Z7176,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u18 Z1095 18),(R Z5128 u84 84),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u121 Z2119 121),(R Z5707 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3357,(R Z6466 u99 99),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z344 7),(R Z4500 u117 117),(R Z7412 u80 80),(R u7 Z344 7)⟩,⟨Z1353,Z5251,Z1353,Z1353⟩,⟨Z2472,(R Z5848 u117 117),Z2472,Z2472⟩,⟨Z3574,Z6660,Z3574,Z3574⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z4904 u84 84),Z7639,(R (R u76 Z598 76) u80 80)⟩,⟨Z1614,Z5468,Z1614,Z1614⟩,⟨Z2738,Z6080,Z2738,Z2738⟩,⟨Z3784,Z6833,Z3784,Z3784⟩⟩,⟨⟨(R u1 Z827 1),(R Z5027 u107 107),(R Z7799 u99 99),(R u1 Z827 1)⟩,⟨Z1857,(R (R Z5580 u93 93) u127 127),Z1857,Z1857⟩,⟨(R u57 Z3019 57),Z6248,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4088 u107 107),(R (R Z6939 u80 80) u99 99),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4138 u84 84),Z7001,(R u1 Z12 1)⟩,⟨Z919,(R Z5058 u84 84),Z7845,Z919⟩,⟨(R u38 Z1927 38),(R (R Z5624 u107 107) u127 127),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u116 Z3106 116),(R Z6308 u80 80),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z261,(R Z4374 u93 93),Z7240,Z261⟩,⟨(R u7 Z1146 7),(R (R Z5160 u84 84) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2187,(R Z5779 u117 117),Z2187,Z2187⟩,⟨Z3427,(R Z6534 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4606 u107 107) u117 117),(R Z7463 u80 80),(R u65 Z427 65)⟩,⟨Z1390,(R (R Z5288 u109 109) u117 117),Z1390,Z1390⟩,⟨(R u57 Z2521 57),Z5968,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3645,Z6723,Z3645,Z3645⟩⟩,⟨⟨Z654,(R Z4933 u117 117),(R Z7709 u47 47),Z654⟩,⟨(R u65 Z1704 65),(R Z5495 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2842,Z6138,Z2842,Z2842⟩,⟨Z3840,(R Z6863 u99 99),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4176 u84 84) u117 117),Z7060,(R u65 Z28 65)⟩,⟨(R u18 Z971 18),(R Z5092 u84 84),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R u7 Z1996 7),(R (R Z5649 u117 117) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3207 126),(R Z6346 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4407 u93 93) u117 117),(R (R Z7275 u47 47) u99 99),(R u7 Z315 7)⟩,⟨Z1193,(R Z5181 u84 84),Z1193,Z1193⟩,⟨Z2254,(R (R Z5806 u107 107) u127 127),Z2254,Z2254⟩,⟨Z3475,(R Z6576 u99 99),Z3475,Z3475⟩⟩,⟨⟨Z493,(R Z4644 u109 109),Z7582,Z493⟩,⟨(R u126 Z1542 126),(R Z5419 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2630,(R Z6004 u99 99),Z2630,Z2630⟩,⟨Z3708,Z6751,Z3708,Z3708⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z4971 u93 93) u109 109),(R Z7744 u28 28),(R Z704 u80 80)⟩,⟨Z1762,(R Z5522 u93 93),Z1762,Z1762⟩,⟨(R u57 Z2941 57),Z6182,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3878,(R Z6891 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4223 u109 109),(R Z7129 u28 28),(R u65 Z62 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5113 u84 84) u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u120 Z2064 120),(R (R Z5686 u109 109) u127 127),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3324,Z6432,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z332 71),Z4462,Z7334,(R u71 Z332 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5229 u93 93),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z5830 u109 109),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3528,Z6628,Z3528,Z3528⟩⟩,⟨⟨(R u76 Z580 76),(R Z4691 u127 127),Z7608,(R u76 Z580 76)⟩,⟨Z1574,Z5444,Z1574,Z1574⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6040,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3756,Z6810,Z3756,Z3756⟩⟩,⟨⟨Z774,(R Z5001 u127 127),Z7771,Z774⟩,⟨Z1822,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1822,Z1822⟩,⟨(R u121 Z2957 121),Z6216,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3955,(R Z6922 u28 28),Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4322,Z7183,(R Z162 u12 12)⟩,⟨Z1116,(R Z5132 u84 84),Z1116,Z1116⟩,⟨Z2151,(R (R Z5757 u107 107) u117 117),Z2151,Z2151⟩,⟨Z3375,Z6476,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z366 71),(R Z4555 u107 107),(R (R Z7416 u80 80) u99 99),(R u71 Z366 71)⟩,⟨Z1360,(R Z5257 u127 127),Z1360,Z1360⟩,⟨(R (R Z2479 u47 47) u64 64),Z5855,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3591,Z6674,Z3591,Z3591⟩⟩,⟨⟨Z606,(R Z4909 u84 84),(R (R Z7649 u28 28) u47 47),Z606⟩,⟨Z1633,(R Z5474 u107 107),Z1633,Z1633⟩,⟨Z2744,(R Z6092 u47 47),Z2744,Z2744⟩,⟨Z3792,(R Z6840 u28 28),Z3792,Z3792⟩⟩,⟨⟨(R u65 Z851 65),(R Z5031 u109 109),Z7808,(R u65 Z851 65)⟩,⟨(R u116 Z1861 116),Z5588,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u57 Z3029 57),Z6258,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4107 u117 117),Z6962,(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4151 u84 84),Z7011,(R u1 Z16 1)⟩,⟨Z932,(R Z5063 u84 84),Z932,Z932⟩,⟨(R u38 Z1934 38),(R Z5630 u109 109),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6316 u80 80),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z290,(R Z4383 u93 93),(R Z7245 u47 47),Z290⟩,⟨(R u71 Z1161 71),(R (R Z5166 u84 84) u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2204,(R (R Z5785 u117 117) u127 127),Z2204,Z2204⟩,⟨Z3443,(R (R Z6544 u28 28) u99 99),Z3443,Z3443⟩⟩,⟨⟨Z436,(R (R Z4618 u107 107) u127 127),(R (R Z7469 u80 80) u99 99),Z436⟩,⟨(R u76 Z1426 76),Z5296,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u121 Z2542 121),Z5980,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3653,Z6732,Z3653,Z3653⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4953,(R Z7717 u99 99),(R (R Z677 u30 30) u46 46)⟩,⟨(R u38 Z1718 38),(R Z5502 u127 127),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R Z2850 u56 56),Z6146,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3860,Z6874,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4186 u84 84) u127 127),(R (R Z7072 u28 28) u80 80),(R u65 Z33 65)⟩,⟨Z1023,(R Z5096 u84 84),Z1023,Z1023⟩,⟨(R u71 Z2018 71),Z5666,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3229,Z6406,Z3229,Z3229⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4419 u93 93) u127 127),(R Z7294 u80 80),(R u71 Z319 71)⟩,⟨(R Z1207 u56 56),(R (R Z5186 u84 84) u127 127),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2279,(R (R Z5812 u107 107) u117 117),Z2279,Z2279⟩,⟨Z3498,Z6586,Z3498,Z3498⟩⟩,⟨⟨(R Z514 u12 12),Z4650,(R Z7589 u28 28),(R Z514 u12 12)⟩,⟨Z1554,(R Z5424 u93 93),Z1554,Z1554⟩,⟨(R Z2634 u52 52),Z6012,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3715,(R Z6757 u99 99),Z3715,Z3715⟩⟩,⟨⟨(R u7 Z713 7),(R Z4983 u109 109),(R (R Z7750 u28 28) u99 99),(R u7 Z713 7)⟩,⟨Z1768,(R (R Z5528 u93 93) u117 117),Z1768,Z1768⟩,⟨(R u57 Z2945 57),Z6190,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3882,Z6895,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4236,Z7148,(R u65 Z68 65)⟩,⟨(R u18 Z1077 18),(R (R Z5118 u84 84) u107 107),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R Z2078 u102 102),Z5693,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3333,(R Z6440 u47 47),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z336 7),(R Z4478 u107 107),(R Z7356 u28 28),(R u7 Z336 7)⟩,⟨(R u57 Z1254 57),(R (R Z5234 u93 93) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u126 Z2393 126),(R (R Z5837 u109 109) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3548,(R Z6638 u99 99),Z3548,Z3548⟩⟩,⟨⟨(R u76 Z587 76),(R Z4714 u117 117),(R Z7614 u99 99),(R u76 Z587 76)⟩,⟨Z1585,Z5449,Z1585,Z1585⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6056,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3763,Z6814,Z3763,Z3763⟩⟩,⟨⟨(R Z781 u12 12),Z5016,(R Z7778 u99 99),(R Z781 u12 12)⟩,⟨Z1829,(R Z5567 u93 93),Z1829,Z1829⟩,⟨(R u121 Z2961 121),(R Z6224 u47 47),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4052 u84 84),Z6926,(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4336 u107 107),(R (R Z7195 u80 80) u99 99),(R u76 Z185 76)⟩,⟨(R Z1125 u82 82),(R (R Z5137 u84 84) u127 127),(R Z1125 u82 82),(R Z1125 u82 82)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5763 u109 109),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3384,Z6490,Z3384,Z3384⟩⟩,⟨⟨Z387,Z4567,(R Z7430 u80 80),Z387⟩,⟨(R Z1365 u28 28),Z5271,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2485,(R Z5864 u117 117),Z2485,Z2485⟩,⟨Z3596,Z6686,Z3596,Z3596⟩⟩,⟨⟨Z618,(R Z4914 u84 84),(R Z7689 u28 28),Z618⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5480 u107 107) u127 127),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6108,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3806,(R (R Z6845 u28 28) u47 47),Z3806,Z3806⟩⟩,⟨⟨(R Z859 u82 82),(R Z5038 u117 117),(R Z7819 u99 99),(R Z859 u82 82)⟩,⟨Z1871,Z5596,Z1871,Z1871⟩,⟨(R u57 Z3033 57),(R Z6268 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4118 u127 127),(R Z6975 u99 99),(R Z4118 u127 127),(R Z4118 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4162 u84 84),(R Z7024 u47 47),(R u65 Z20 65)⟩,⟨Z941,(R Z5067 u84 84),Z941,Z941⟩,⟨(R (R u38 Z1949 38) u46 46),Z5636,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u62 Z3181 62),(R (R Z6324 u80 80) u99 99),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4391 u93 93) u109 109),(R Z7252 u28 28),(R Z297 u102 102)⟩,⟨(R u71 Z1169 71),(R (R (R Z5171 u84 84) u109 109) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2242,(R (R (R Z5792 u107 107) u109 109) u117 117),Z2242,Z2242⟩,⟨Z3454,(R Z6551 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u26 Z459 26),(R Z4630 u109 109),(R (R Z7480 u47 47) u80 80),(R u26 Z459 26)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5302 u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2581 u52 52) u58 58),Z5988,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3670,Z6739,Z3670,Z3670⟩⟩,⟨⟨Z686,(R Z4958 u109 109),(R (R Z7734 u28 28) u99 99),Z686⟩,⟨(R u38 Z1729 38),(R Z5511 u93 93),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u120 Z2914 120),Z6154,(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3864,Z6880,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4199 u93 93),(R Z7077 u80 80),(R u1 Z37 1)⟩,⟨Z1041,(R (R Z5102 u84 84) u93 93),Z1041,Z1041⟩,⟨Z2030,(R Z5673 u107 107),Z2030,Z2030⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6412 u28 28),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4435 u107 107),(R (R Z7300 u80 80) u99 99),(R u71 Z324 71)⟩,⟨Z1222,Z5210,Z1222,Z1222⟩,⟨(R u76 Z2284 76),(R (R Z5819 u109 109) u117 117),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3505,(R Z6602 u99 99),Z3505,Z3505⟩⟩,⟨⟨Z519,(R Z4671 u127 127),(R Z7593 u28 28),Z519⟩,⟨Z1560,Z5431,Z1560,Z1560⟩,⟨(R u116 Z2643 116),(R Z6020 u47 47),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3722,Z6771,Z3722,Z3722⟩⟩,⟨⟨(R u71 Z742 71),(R Z4990 u127 127),(R Z7755 u28 28),(R u71 Z742 71)⟩,⟨Z1779,(R (R Z5547 u93 93) u117 117),Z1779,Z1779⟩,⟨(R u121 Z2949 121),Z6198,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3886,Z6900,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4250 u127 127),(R (R Z7155 u47 47) u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u18 Z1083 18),(R Z5122 u84 84),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u57 Z2095 57),Z5700,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3351,(R Z6454 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z340 7),Z4486,(R Z7367 u47 47),(R u7 Z340 7)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R Z5243 u117 117),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5842 u127 127),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3566,(R Z6652 u99 99),Z3566,Z3566⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z4719 u117 117) u127 127),(R Z7627 u47 47),(R (R u76 Z594 76) u80 80)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5464 u107 107),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2729,Z6070,Z2729,Z2729⟩,⟨Z3778,Z6825,Z3778,Z3778⟩⟩,⟨⟨Z811,(R (R Z5021 u107 107) u109 109),(R Z7788 u47 47),Z811⟩,⟨(R Z1839 u52 52),(R (R Z5573 u93 93) u117 117),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6236 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4076,Z6931,Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4347,Z7216,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,(R Z5151 u84 84),Z1129,Z1129⟩,⟨Z2169,Z5768,Z2169,Z2169⟩,⟨Z3390,Z6500,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z396 1),Z4584,(R Z7440 u80 80),(R u1 Z396 1)⟩,⟨Z1374,(R Z5278 u107 107),Z1374,Z1374⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z5915 u28 28),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3614,Z6698,Z3614,Z3614⟩⟩,⟨⟨Z625,(R Z4919 u84 84),(R Z7693 u28 28),Z625⟩,⟨Z1659,(R (R Z5484 u109 109) u117 117),Z1659,Z1659⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6120,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3820,Z6851,Z3820,Z3820⟩⟩,⟨⟨(R u18 Z877 18),Z5045,(R (R Z7824 u47 47) u99 99),(R u18 Z877 18)⟩,⟨Z1885,Z5612,Z1885,Z1885⟩,⟨(R u121 Z3059 121),Z6278,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4122 u84 84),(R Z6982 u28 28),(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4134 u84 84) u93 93),(R Z6995 u28 28),(R u1 Z5 1)⟩,⟨(R u26 (R u18 Z884 18) 26),(R Z5052 u117 117),(R Z7834 u47 47),(R u26 (R u18 Z884 18) 26)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z5619 u107 107),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6300 u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4366 u127 127),(R Z7224 u47 47),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5157 u84 84) u107 107) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2183,(R Z5775 u117 117),Z2183,Z2183⟩,⟨Z3422,Z6518,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z415 65),(R Z4595 u107 107),(R (R (R Z7450 u28 28) u47 47) u80 80),(R u65 Z415 65)⟩,⟨Z1386,(R Z5285 u109 109),Z1386,Z1386⟩,⟨(R u57 Z2512 57),Z5962,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3620,Z6714,Z3620,Z3620⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4927,(R Z7705 u99 99),(R (R Z651 u93 93) u109 109)⟩,⟨(R u65 Z1694 65),(R Z5490 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2836,(R Z6132 u28 28),Z2836,Z2836⟩,⟨Z3833,Z6859,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4170 u84 84),Z7055,(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R (R Z5088 u84 84) u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1987 7),Z5645,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3204 126),(R Z6334 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4404 u93 93),Z7268,(R u7 Z308 7)⟩,⟨Z1177,(R (R Z5177 u84 84) u127 127),Z1177,Z1177⟩,⟨Z2248,(R Z5802 u107 107),Z2248,Z2248⟩,⟨Z3471,(R Z6566 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4636 u109 109) u117 117),(R Z7578 u28 28),(R u76 Z479 76)⟩,⟨(R Z1471 u30 30),(R (R Z5309 u117 117) u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2625,Z5998,Z2625,Z2625⟩,⟨Z3691,Z6747,Z3691,Z3691⟩⟩,⟨⟨(R Z701 u80 80),(R Z4965 u127 127),(R (R Z7741 u28 28) u99 99),(R Z701 u80 80)⟩,⟨(R Z1759 u102 102),(R (R Z5517 u93 93) u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u57 Z2938 57),Z6172,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3875,Z6888,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4215,(R Z7104 u47 47),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1050,(R (R Z5109 u84 84) u93 93),Z1050,Z1050⟩,⟨(R Z2055 u56 56),(R (R Z5679 u107 107) u127 127),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3321,Z6426,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z329 71),(R Z4453 u117 117),Z7328,(R u71 Z329 71)⟩,⟨Z1235,(R Z5222 u93 93),Z1235,Z1235⟩,⟨Z2313,(R Z5826 u109 109),Z2313,Z2313⟩,⟨Z3522,(R Z6618 u47 47),Z3522,Z3522⟩⟩,⟨⟨(R u76 Z574 76),Z4688,(R Z7602 u47 47),(R u76 Z574 76)⟩,⟨Z1566,Z5438,Z1566,Z1566⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6034,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3738,(R (R Z6786 u80 80) u99 99),Z3738,Z3738⟩⟩,⟨⟨(R u71 Z751 71),Z4997,(R Z7765 u28 28),(R u71 Z751 71)⟩,⟨Z1818,(R (R (R Z5558 u93 93) u107 107) u127 127),Z1818,Z1818⟩,⟨(R u121 Z2954 121),(R Z6208 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3935,Z6919,Z3935,Z3935⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4316 u93 93),(R Z7178 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1100 u30 30),(R (R Z5129 u84 84) u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z5754 u107 107),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3359,(R Z6468 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z361 71),Z4506,(R (R Z7413 u28 28) u80 80),(R u71 Z361 71)⟩,⟨Z1355,Z5252,Z1355,Z1355⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z5849 u117 117) u127 127),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3575,(R Z6664 u47 47),Z3575,Z3575⟩⟩,⟨⟨Z599,(R Z4906 u84 84),(R Z7643 u28 28),Z599⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5469 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2740,Z6082,Z2740,Z2740⟩,⟨Z3786,Z6834,Z3786,Z3786⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5028 u107 107) u127 127),(R (R Z7800 u47 47) u99 99),(R u1 Z828 1)⟩,⟨(R u116 Z1858 116),(R (R Z5582 u93 93) u117 117),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u57 Z3020 57),Z6252,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4091 u109 109),(R Z6941 u80 80),(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4139 u84 84),(R Z7002 u99 99),(R u1 Z13 1)⟩,⟨Z922,(R (R Z5059 u84 84) u93 93),(R Z7850 u47 47),Z922⟩,⟨(R u38 Z1928 38),(R Z5626 u109 109),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u116 Z3117 116),(R (R Z6310 u28 28) u80 80),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4375 u93 93),(R Z7241 u99 99),(R u38 Z267 38)⟩,⟨(R u7 Z1148 7),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2188,Z5781,Z2188,Z2188⟩,⟨Z3428,(R Z6536 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4607 u107 107) u117 117),(R Z7464 u80 80),(R u65 Z428 65)⟩,⟨Z1391,(R Z5290 u109 109),Z1391,Z1391⟩,⟨(R u57 Z2522 57),(R Z5970 u80 80),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3647,(R Z6724 u99 99),Z3647,Z3647⟩⟩,⟨⟨Z657,Z4935,(R Z7713 u99 99),Z657⟩,⟨(R Z1706 u99 99),(R Z5498 u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2843,Z6140,Z2843,Z2843⟩,⟨Z3854,(R Z6864 u99 99),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4182 u84 84),(R Z7061 u99 99),(R u65 Z29 65)⟩,⟨(R u18 Z973 18),(R (R Z5093 u84 84) u107 107),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u71 Z2007 71),(R Z5652 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3208 126),(R Z6348 u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4408 u93 93) u117 117),(R Z7277 u99 99),(R u7 Z316 7)⟩,⟨Z1203,(R (R Z5182 u84 84) u127 127),Z1203,Z1203⟩,⟨Z2256,(R (R Z5807 u107 107) u117 117),Z2256,Z2256⟩,⟨Z3488,Z6580,Z3488,Z3488⟩⟩,⟨⟨Z506,(R (R Z4646 u109 109) u127 127),Z7583,Z506⟩,⟨(R u126 Z1546 126),(R Z5421 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2631,Z6006,Z2631,Z2631⟩,⟨Z3710,Z6753,Z3710,Z3710⟩⟩,⟨⟨Z705,(R (R Z4975 u93 93) u117 117),(R (R Z7745 u28 28) u47 47),Z705⟩,⟨(R Z1763 u102 102),(R (R Z5524 u93 93) u109 109),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 Z2942 57),Z6184,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3879,Z6892,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4224 u109 109),(R Z7132 u28 28),(R u65 Z63 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5114 u84 84) u93 93) u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u120 Z2073 120),Z5687,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3325,Z6434,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z333 71),(R Z4466 u127 127),Z7339,(R u71 Z333 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5230 u93 93),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R Z2320 u46 46),(R (R Z5831 u109 109) u127 127),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3545,(R Z6632 u99 99),Z3545,Z3545⟩⟩,⟨⟨(R u76 Z581 76),(R Z4695 u117 117),(R Z7609 u47 47),(R u76 Z581 76)⟩,⟨Z1577,(R Z5445 u107 107),Z1577,Z1577⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6042 u80 80),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3759,(R Z6811 u99 99),Z3759,Z3759⟩⟩,⟨⟨Z778,(R Z5012 u107 107),Z7772,Z778⟩,⟨Z1823,(R (R Z5564 u93 93) u109 109),Z1823,Z1823⟩,⟨(R u121 Z2958 121),Z6218,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z3967,Z6923,Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4330,Z7184,(R Z163 u12 12)⟩,⟨Z1118,(R Z5133 u84 84),Z1118,Z1118⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5759 u107 107),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3376,Z6478,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z367 71),(R Z4559 u109 109),(R Z7418 u80 80),(R u71 Z367 71)⟩,⟨Z1361,(R Z5268 u107 107),Z1361,Z1361⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5856 u127 127),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3593,Z6676,Z3593,Z3593⟩⟩,⟨⟨Z609,(R Z4911 u84 84),(R Z7657 u47 47),Z609⟩,⟨Z1637,(R Z5475 u107 107),Z1637,Z1637⟩,⟨Z2745,Z6100,Z2745,Z2745⟩,⟨Z3801,(R (R Z6841 u28 28) u99 99),Z3801,Z3801⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5032 u109 109) u117 117),(R Z7809 u47 47),(R u65 Z853 65)⟩,⟨(R u116 Z1863 116),Z5591,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u57 Z3030 57),Z6260,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4108 u117 117),(R Z6964 u99 99),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4154 u84 84) u107 107),Z7012,(R u1 Z17 1)⟩,⟨Z935,(R (R Z5064 u84 84) u107 107),Z935,Z935⟩,⟨(R u38 Z1936 38),(R (R Z5631 u109 109) u127 127),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6318 u80 80),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z294,(R (R Z4386 u93 93) u107 107),Z7247,Z294⟩,⟨(R u71 Z1163 71),(R (R Z5167 u84 84) u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2209,(R Z5788 u127 127),Z2209,Z2209⟩,⟨Z3445,(R Z6546 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z440,(R (R Z4619 u107 107) u127 127),(R (R Z7470 u80 80) u99 99),Z440⟩,⟨Z1427,Z5298,Z1427,Z1427⟩,⟨Z2560,Z5982,Z2560,Z2560⟩,⟨Z3656,(R Z6733 u80 80),Z3656,Z3656⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4954,(R Z7727 u47 47),(R (R Z678 u30 30) u46 46)⟩,⟨(R u38 Z1723 38),(R Z5504 u117 117),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6148,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3861,(R Z6875 u47 47),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4187 u84 84) u127 127),(R Z7073 u80 80),(R u65 Z34 65)⟩,⟨Z1027,(R Z5097 u84 84),Z1027,Z1027⟩,⟨(R u71 Z2019 71),(R Z5668 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6408,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4422,(R (R Z7297 u28 28) u80 80),(R u71 Z320 71)⟩,⟨Z1210,(R (R Z5188 u84 84) u117 117),Z1210,Z1210⟩,⟨Z2280,(R (R (R Z5813 u107 107) u117 117) u127 127),Z2280,Z2280⟩,⟨Z3500,Z6588,Z3500,Z3500⟩⟩,⟨⟨(R Z515 u12 12),Z4654,(R (R Z7590 u28 28) u99 99),(R Z515 u12 12)⟩,⟨Z1555,(R Z5425 u93 93),Z1555,Z1555⟩,⟨(R Z2635 u52 52),Z6014,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3716,Z6759,Z3716,Z3716⟩⟩,⟨⟨(R u7 Z716 7),Z4985,(R (R (R Z7751 u28 28) u47 47) u99 99),(R u7 Z716 7)⟩,⟨Z1770,(R Z5530 u93 93),Z1770,Z1770⟩,⟨(R u57 Z2946 57),Z6192,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3883,Z6896,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4240 u117 117),(R Z7149 u47 47),(R u65 Z70 65)⟩,⟨Z1079,(R (R Z5119 u84 84) u109 109),Z1079,Z1079⟩,⟨Z2083,(R Z5694 u117 117),Z2083,Z2083⟩,⟨Z3335,Z6446,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z337 7),(R Z4482 u109 109),(R Z7358 u28 28),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),Z5240,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z5838,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3550,(R (R Z6642 u47 47) u99 99),Z3550,Z3550⟩⟩,⟨⟨(R u76 Z588 76),(R Z4715 u117 117),(R (R Z7615 u47 47) u99 99),(R u76 Z588 76)⟩,⟨(R Z1600 u93 93),(R Z5450 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6060,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3764,(R Z6815 u47 47),Z3764,Z3764⟩⟩,⟨⟨Z782,(R Z5017 u117 117),(R (R Z7779 u47 47) u99 99),Z782⟩,⟨Z1831,(R (R Z5568 u93 93) u117 117),Z1831,Z1831⟩,⟨(R u121 Z2962 121),Z6230,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4056,Z6927,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4340 u109 109),(R Z7197 u80 80),(R Z190 u84 84)⟩,⟨Z1126,(R (R Z5148 u84 84) u107 107),Z1126,Z1126⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5764 u109 109) u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3385,Z6492,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z389 1),Z4570,(R Z7436 u80 80),(R u1 Z389 1)⟩,⟨Z1369,Z5272,Z1369,Z1369⟩,⟨Z2491,(R (R Z5865 u117 117) u127 127),Z2491,Z2491⟩,⟨Z3609,Z6688,Z3609,Z3609⟩⟩,⟨⟨Z620,(R Z4915 u84 84),(R (R Z7690 u28 28) u99 99),Z620⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5481 u109 109),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u62 Z2781 62),(R Z6110 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3808,(R Z6847 u28 28),Z3808,Z3808⟩⟩,⟨⟨(R u26 (R u18 Z866 18) 26),Z5040,(R (R Z7820 u47 47) u99 99),(R u26 (R u18 Z866 18) 26)⟩,⟨(R u38 Z1873 38),(R Z5597 u127 127),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u57 Z3034 57),Z6272,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4119 u127 127),Z6976,(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4165 u84 84),(R Z7028 u47 47),(R u65 Z21 65)⟩,⟨Z942,(R Z5068 u84 84),Z942,Z942⟩,⟨(R (R u38 Z1950 38) u46 46),Z5638,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R Z6326 u80 80),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4392 u93 93) u109 109),(R (R Z7254 u28 28) u47 47),(R Z298 u102 102)⟩,⟨(R u71 Z1171 71),(R Z5172 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2243,(R (R Z5794 u107 107) u109 109),Z2243,Z2243⟩,⟨Z3456,(R Z6552 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u26 Z460 26),(R Z4631 u109 109),(R (R Z7483 u47 47) u80 80),(R u26 Z460 26)⟩,⟨Z1459,(R Z5303 u117 117),Z1459,Z1459⟩,⟨(R u116 Z2589 116),(R Z5990 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3675,Z6740,Z3675,Z3675⟩⟩,⟨⟨Z687,Z4960,(R Z7735 u28 28),Z687⟩,⟨Z1746,(R (R Z5512 u93 93) u107 107),Z1746,Z1746⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z6160 u47 47),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,⟨Z3866,(R Z6882 u47 47),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4200 u93 93),(R Z7078 u80 80),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1044,(R (R Z5103 u84 84) u93 93),Z1044,Z1044⟩,⟨(R u38 Z2031 38),(R Z5674 u107 107),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z3317,Z6416,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z325 71),(R Z4439 u109 109),(R Z7302 u80 80),(R u71 Z325 71)⟩,⟨(R u120 Z1223 120),Z5215,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u76 Z2286 76),(R Z5821 u109 109),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3506,(R Z6604 u99 99),Z3506,Z3506⟩⟩,⟨⟨(R u76 Z520 76),Z4674,(R (R Z7594 u28 28) u47 47),(R u76 Z520 76)⟩,⟨Z1562,Z5433,Z1562,Z1562⟩,⟨(R u116 Z2644 116),Z6026,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3729,Z6774,Z3729,Z3729⟩⟩,⟨⟨(R u71 Z745 71),Z4992,(R Z7759 u28 28),(R u71 Z745 71)⟩,⟨Z1782,(R Z5549 u93 93),Z1782,Z1782⟩,⟨(R u121 Z2950 121),Z6200,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z3903 u84 84),Z6901,(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4251 u127 127),Z7163,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u18 Z1088 18),(R (R Z5123 u84 84) u117 117),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨(R u57 Z2097 57),(R Z5701 u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3352,(R Z6456 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z341 7),Z4490,(R Z7378 u99 99),(R u7 Z341 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5245,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z5843 u117 117),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3569,Z6654,Z3569,Z3569⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4729 u127 127),Z7629,(R (R u76 Z595 76) u80 80)⟩,⟨(R Z1604 u127 127),(R Z5465 u109 109),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2731,Z6072,Z2731,Z2731⟩,⟨Z3780,(R Z6829 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u18 (R u1 Z814 1) 18),(R Z5022 u107 107),(R Z7791 u47 47),(R u18 (R u1 Z814 1) 18)⟩,⟨(R Z1844 u52 52),(R (R Z5576 u93 93) u127 127),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6242,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4082,(R (R Z6936 u28 28) u80 80),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4350,(R Z7217 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5152 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2171,(R Z5770 u117 117),Z2171,Z2171⟩,⟨Z3413,(R Z6506 u99 99),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z398 1),(R Z4586 u127 127),(R (R Z7445 u28 28) u80 80),(R u1 Z398 1)⟩,⟨Z1375,(R Z5279 u107 107),Z1375,Z1375⟩,⟨(R (R Z2505 u80 80) u128 128),Z5954,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3615,Z6700,Z3615,Z3615⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4920 u84 84) u127 127),(R (R Z7694 u28 28) u47 47),(R Z646 u93 93)⟩,⟨(R u1 Z1663 1),(R Z5486 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6122,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3821,Z6852,Z3821,Z3821⟩⟩,⟨⟨(R u26 (R u18 Z878 18) 26),(R Z5046 u127 127),(R Z7826 u99 99),(R u26 (R u18 Z878 18) 26)⟩,⟨Z1888,(R Z5613 u117 117),Z1888,Z1888⟩,⟨(R (R Z3069 u107 107) u127 127),Z6280,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,⟨(R Z4123 u84 84),(R Z6985 u99 99),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4135 u84 84) u93 93),(R Z6996 u28 28),(R u1 Z6 1)⟩,⟨(R u18 Z887 18),(R (R Z5053 u117 117) u127 127),(R Z7837 u47 47),(R u18 Z887 18)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5621 u107 107) u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6302 u80 80),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4367 u127 127),(R Z7228 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5158 u84 84) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2185,Z5777,Z2185,Z2185⟩,⟨Z3424,(R Z6524 u47 47),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z418 65),(R Z4598 u107 107),(R (R Z7458 u47 47) u80 80),(R u65 Z418 65)⟩,⟨Z1388,(R Z5286 u109 109),Z1388,Z1388⟩,⟨(R u57 Z2515 57),Z5964,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3642,Z6715,Z3642,Z3642⟩⟩,⟨⟨Z652,(R Z4928 u107 107),Z7707,Z652⟩,⟨(R u65 Z1695 65),Z5492,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2837,Z6134,Z2837,Z2837⟩,⟨Z3835,(R Z6860 u47 47),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4171 u84 84),(R Z7058 u28 28),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),(R Z5089 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1990 7),(R Z5646 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3205 126),(R (R Z6338 u47 47) u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4405 u93 93) u117 117),(R Z7273 u99 99),(R u7 Z309 7)⟩,⟨Z1182,(R Z5178 u84 84),Z1182,Z1182⟩,⟨Z2250,(R (R Z5803 u107 107) u117 117),Z2250,Z2250⟩,⟨Z3472,(R Z6568 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z481 76),(R Z4642 u109 109),Z7580,(R u76 Z481 76)⟩,⟨(R Z1472 u30 30),(R Z5312 u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2626,Z6000,Z2626,Z2626⟩,⟨Z3696,Z6748,Z3696,Z3696⟩⟩,⟨⟨(R Z702 u80 80),(R Z4966 u93 93),(R Z7742 u28 28),(R Z702 u80 80)⟩,⟨(R Z1760 u102 102),(R Z5519 u93 93),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 Z2939 57),(R Z6174 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3876,Z6889,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4216,Z7114,(R u1 Z44 1)⟩,⟨(R Z1070 u93 93),(R (R Z5110 u84 84) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2061,(R (R Z5683 u109 109) u117 117),Z2061,Z2061⟩,⟨Z3322,Z6428,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z330 71),(R Z4454 u117 117),(R Z7329 u47 47),(R u71 Z330 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5226 u93 93) u107 107),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z5827 u109 109) u127 127),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3524,(R Z6620 u47 47),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z575 76),(R Z4689 u127 127),(R Z7605 u99 99),(R u76 Z575 76)⟩,⟨Z1571,(R Z5439 u117 117),Z1571,Z1571⟩,⟨(R u116 Z2694 116),Z6036,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3739,(R Z6788 u80 80),Z3739,Z3739⟩⟩,⟨⟨(R Z754 u80 80),(R Z4998 u117 117),(R (R Z7767 u28 28) u47 47),(R Z754 u80 80)⟩,⟨Z1819,(R (R Z5560 u93 93) u109 109),Z1819,Z1819⟩,⟨(R u121 Z2955 121),Z6212,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z3939 u107 107),Z6920,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4318,Z7179,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1104,(R (R Z5130 u84 84) u109 109),Z1104,Z1104⟩,⟨Z2136,(R Z5755 u107 107),Z2136,Z2136⟩,⟨Z3372,Z6472,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z363 71),(R Z4510 u127 127),(R Z7414 u80 80),(R u71 Z363 71)⟩,⟨Z1358,(R Z5254 u117 117),Z1358,Z1358⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z5852 u127 127),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3579,Z6670,Z3579,Z3579⟩⟩,⟨⟨Z603,(R (R Z4907 u84 84) u93 93),(R Z7646 u28 28),Z603⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5471,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2741,Z6084,Z2741,Z2741⟩,⟨Z3787,Z6835,Z3787,Z3787⟩⟩,⟨⟨(R u1 Z830 1),(R Z5029 u109 109),(R Z7802 u99 99),(R u1 Z830 1)⟩,⟨Z1859,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1859,Z1859⟩,⟨(R u57 Z3021 57),(R Z6254 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4092 u109 109),(R Z6942 u80 80),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4142 u84 84),Z7003,(R u1 Z14 1)⟩,⟨Z924,(R Z5060 u84 84),Z924,Z924⟩,⟨(R u38 Z1930 38),(R Z5627 u109 109),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z3120 u128 128),(R (R Z6312 u28 28) u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z268,(R Z4376 u93 93),Z7243,Z268⟩,⟨(R u7 Z1149 7),(R (R Z5163 u84 84) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2193,(R Z5782 u127 127),Z2193,Z2193⟩,⟨Z3430,(R Z6538 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4608 u107 107) u117 117),(R (R Z7465 u47 47) u80 80),(R u65 Z430 65)⟩,⟨Z1392,Z5292,Z1392,Z1392⟩,⟨(R u121 Z2535 121),(R Z5972 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3649,Z6726,Z3649,Z3649⟩⟩,⟨⟨Z663,(R Z4936 u127 127),(R Z7714 u99 99),Z663⟩,⟨Z1712,(R Z5499 u117 117),Z1712,Z1712⟩,⟨(R Z2848 u56 56),(R Z6142 u99 99),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3858,(R Z6865 u99 99),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4183 u84 84),Z7063,(R u65 Z31 65)⟩,⟨Z976,(R (R Z5094 u84 84) u109 109),Z976,Z976⟩,⟨(R u71 Z2012 71),(R Z5663 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3209 126),Z6402,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4415 u93 93),Z7283,(R u7 Z317 7)⟩,⟨(R Z1205 u56 56),(R (R Z5183 u84 84) u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2259,(R Z5809 u107 107),Z2259,Z2259⟩,⟨Z3489,Z6582,Z3489,Z3489⟩⟩,⟨⟨Z509,(R (R Z4647 u109 109) u127 127),Z7584,Z509⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5422 u93 93) u107 107),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2632,Z6008,Z2632,Z2632⟩,⟨Z3712,(R Z6754 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u7 Z707 7),(R Z4977 u93 93),(R Z7747 u28 28),(R u7 Z707 7)⟩,⟨(R Z1764 u102 102),(R Z5526 u93 93),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u57 Z2943 57),Z6186,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3880,Z6893,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4226,(R Z7145 u99 99),(R u65 Z65 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5115 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2074,Z5691,Z2074,Z2074⟩,⟨Z3326,Z6436,Z3326,Z3326⟩⟩,⟨⟨Z334,(R Z4467 u127 127),(R Z7340 u47 47),Z334⟩,⟨(R u57 Z1248 57),(R (R Z5231 u93 93) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2386 126),(R (R Z5833 u109 109) u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3546,(R Z6634 u99 99),Z3546,Z3546⟩⟩,⟨⟨(R u76 Z582 76),Z4702,(R Z7612 u99 99),(R u76 Z582 76)⟩,⟨Z1579,Z5447,Z1579,Z1579⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6044 u80 80),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3760,Z6812,Z3760,Z3760⟩⟩,⟨⟨(R Z779 u12 12),(R Z5013 u109 109),Z7775,(R Z779 u12 12)⟩,⟨Z1825,(R (R (R Z5565 u93 93) u109 109) u127 127),Z1825,Z1825⟩,⟨(R u121 Z2959 121),Z6220,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z3971 u127 127),Z6924,(R Z3971 u127 127),(R Z3971 u127 127)⟩⟩⟩,⟨⟨⟨Z164,Z4332,(R Z7189 u80 80),Z164⟩,⟨(R Z1123 u82 82),(R (R Z5134 u84 84) u117 117),(R Z1123 u82 82),(R Z1123 u82 82)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5760 u107 107) u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3378,Z6480,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z370 71),Z4562,(R Z7419 u80 80),(R u71 Z370 71)⟩,⟨(R Z1363 u28 28),(R Z5269 u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2481,(R Z5858 u117 117),Z2481,Z2481⟩,⟨Z3594,(R Z6678 u47 47),Z3594,Z3594⟩⟩,⟨⟨Z612,(R (R Z4912 u84 84) u107 107),(R Z7668 u99 99),Z612⟩,⟨Z1643,(R (R Z5477 u107 107) u117 117),Z1643,Z1643⟩,⟨Z2772,Z6102,Z2772,Z2772⟩,⟨Z3803,(R Z6843 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R u65 Z854 65),(R Z5034 u109 109),(R Z7812 u47 47),(R u65 Z854 65)⟩,⟨(R u116 Z1864 116),Z5592,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u57 Z3031 57),Z6262,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4114,Z6966,Z4114,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4155 u84 84) u107 107),(R Z7017 u99 99),(R u1 Z18 1)⟩,⟨Z938,(R (R Z5065 u84 84) u109 109),Z938,Z938⟩,⟨(R u38 Z1937 38),Z5632,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6320 u80 80),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4387 u93 93) u107 107),(R Z7249 u28 28),(R Z295 u102 102)⟩,⟨(R u71 Z1165 71),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2210 u47 47),(R (R Z5789 u107 107) u109 109),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3451,(R Z6548 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u26 Z446 26),(R Z4623 u109 109),(R (R (R Z7471 u47 47) u80 80) u99 99),(R u26 Z446 26)⟩,⟨(R u76 Z1430 76),(R Z5299 u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u18 Z2567 18),Z5984,(R u18 Z2567 18),(R u18 Z2567 18)⟩,⟨Z3658,Z6735,Z3658,Z3658⟩⟩,⟨⟨Z683,Z4956,Z7729,Z683⟩,⟨(R u38 Z1724 38),(R (R Z5505 u117 117) u127 127),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6150,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨Z3862,Z6877,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z35,Z4195,(R Z7074 u80 80),Z35⟩,⟨Z1032,(R (R Z5098 u84 84) u117 117),Z1032,Z1032⟩,⟨(R u71 Z2023 71),Z5670,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3233 u64 64),(R Z6410 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4430,(R Z7298 u80 80),(R u71 Z321 71)⟩,⟨(R u120 Z1212 120),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u76 Z2281 76),(R (R Z5816 u107 107) u127 127),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3501,(R Z6592 u47 47),Z3501,Z3501⟩⟩,⟨⟨(R Z517 u12 12),(R Z4659 u117 117),(R Z7591 u28 28),(R Z517 u12 12)⟩,⟨Z1556,(R Z5426 u93 93),Z1556,Z1556⟩,⟨(R Z2638 u52 52),Z6016,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3718,(R Z6761 u47 47),Z3718,Z3718⟩⟩,⟨⟨(R u7 Z719 7),Z4986,(R (R Z7753 u28 28) u99 99),(R u7 Z719 7)⟩,⟨Z1771,(R (R Z5531 u93 93) u127 127),Z1771,Z1771⟩,⟨(R u57 Z2947 57),(R Z6194 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3884,Z6897,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4246,(R Z7153 u99 99),(R Z87 u82 82)⟩,⟨Z1080,(R Z5120 u84 84),Z1080,Z1080⟩,⟨(R u57 Z2086 57),Z5696,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3339,Z6448,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z338 7),(R Z4483 u109 109),(R (R Z7359 u28 28) u47 47),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),Z5241,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z5839 u117 117),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3563,(R (R Z6644 u47 47) u99 99),Z3563,Z3563⟩⟩,⟨⟨(R u76 Z592 76),(R Z4716 u117 117),(R Z7617 u99 99),(R u76 Z592 76)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5452,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2722,(R Z6062 u28 28),Z2722,Z2722⟩,⟨Z3775,Z6821,Z3775,Z3775⟩⟩,⟨⟨(R Z783 u12 12),Z5019,(R Z7781 u99 99),(R Z783 u12 12)⟩,⟨Z1833,(R Z5570 u93 93),Z1833,Z1833⟩,⟨(R u121 Z2963 121),Z6232,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4064,Z6928,Z4064,Z4064⟩⟩⟩,⟨⟨⟨Z194,Z4342,(R Z7198 u80 80),Z194⟩,⟨(R Z1127 u82 82),(R (R Z5149 u84 84) u109 109),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2164,(R Z5766 u109 109),Z2164,Z2164⟩,⟨Z3386,(R Z6494 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z392 1),(R Z4575 u117 117),(R (R Z7437 u80 80) u99 99),(R u1 Z392 1)⟩,⟨Z1372,(R Z5273 u117 117),Z1372,Z1372⟩,⟨(R Z2501 u128 128),(R Z5868 u127 127),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3610,(R Z6690 u47 47),Z3610,Z3610⟩⟩,⟨⟨Z621,(R Z4916 u84 84),(R Z7691 u28 28),Z621⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5482 u109 109),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z6112 u80 80),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3809,Z6848,Z3809,Z3809⟩⟩,⟨⟨(R u26 (R u18 Z873 18) 26),Z5042,(R Z7822 u99 99),(R u26 (R u18 Z873 18) 26)⟩,⟨(R u38 Z1876 38),Z5610,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u121 Z3046 121),Z6274,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4120 u127 127),Z6978,(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4166 u84 84),(R Z7031 u47 47),(R u65 Z22 65)⟩,⟨Z943,(R (R Z5069 u84 84) u117 117),Z943,Z943⟩,⟨Z1977,(R Z5639 u117 117),Z1977,Z1977⟩,⟨(R u126 Z3197 126),(R Z6328 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4399 u93 93),(R Z7262 u47 47),(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),(R Z5173 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2244,(R Z5796 u107 107),Z2244,Z2244⟩,⟨Z3458,(R Z6554 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R Z462 u12 12),(R Z4632 u109 109),(R Z7485 u80 80),(R Z462 u12 12)⟩,⟨Z1461,Z5305,Z1461,Z1461⟩,⟨(R u116 Z2598 116),(R Z5992 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3677,(R Z6741 u99 99),Z3677,Z3677⟩⟩,⟨⟨Z696,Z4961,(R Z7737 u28 28),Z696⟩,⟨Z1752,(R (R Z5513 u93 93) u109 109),Z1752,Z1752⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6166,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨Z3868,Z6884,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4203,(R Z7097 u28 28),(R u1 Z39 1)⟩,⟨Z1046,(R (R (R Z5106 u84 84) u93 93) u107 107),Z1046,Z1046⟩,⟨Z2035,(R Z5675 u107 107),Z2035,Z2035⟩,⟨Z3318,Z6418,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z326 71),Z4446,(R Z7303 u80 80),(R u71 Z326 71)⟩,⟨(R u120 Z1224 120),Z5216,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u76 Z2287 76),(R (R Z5822 u109 109) u127 127),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3517,Z6608,Z3517,Z3517⟩⟩,⟨⟨(R u76 Z522 76),(R Z4679 u117 117),(R Z7596 u28 28),(R u76 Z522 76)⟩,⟨Z1563,(R Z5434 u107 107),Z1563,Z1563⟩,⟨(R u116 Z2646 116),Z6028,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3733,(R Z6780 u80 80),Z3733,Z3733⟩⟩,⟨⟨(R u71 Z746 71),(R Z4993 u107 107),(R (R Z7760 u28 28) u47 47),(R u71 Z746 71)⟩,⟨Z1787,(R (R Z5550 u93 93) u127 127),Z1787,Z1787⟩,⟨(R u121 Z2951 121),Z6202,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3915,Z6909,Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4252 u127 127),(R Z7167 u47 47),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u18 Z1089 18),(R Z5125 u84 84),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R u57 Z2099 57),(R Z5703 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3353,Z6460,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z342 7),Z4494,(R Z7382 u99 99),(R u7 Z342 7)⟩,⟨Z1341,Z5248,Z1341,Z1341⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z5845,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3570,Z6656,Z3570,Z3570⟩⟩,⟨⟨(R u76 Z596 76),(R Z4730 u127 127),(R Z7633 u28 28),(R u76 Z596 76)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5466,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2732,(R Z6074 u99 99),Z2732,Z2732⟩,⟨Z3782,Z6831,Z3782,Z3782⟩⟩,⟨⟨(R u18 (R u1 Z817 1) 18),(R Z5023 u107 107),(R Z7797 u99 99),(R u18 (R u1 Z817 1) 18)⟩,⟨Z1855,(R (R Z5577 u93 93) u117 117),Z1855,Z1855⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6244,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨Z4084,(R Z6937 u80 80),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4355 u117 117),(R Z7220 u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5153 u84 84) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2173,Z5772,Z2173,Z2173⟩,⟨Z3415,(R Z6508 u99 99),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z402 1),(R Z4587 u127 127),(R (R (R Z7446 u28 28) u80 80) u99 99),(R u1 Z402 1)⟩,⟨Z1376,(R (R Z5281 u107 107) u117 117),Z1376,Z1376⟩,⟨(R (R Z2506 u80 80) u128 128),Z5956,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3616,(R Z6706 u47 47),Z3616,Z3616⟩⟩,⟨⟨(R Z647 u109 109),Z4922,(R Z7696 u28 28),(R Z647 u109 109)⟩,⟨(R u1 Z1666 1),(R (R Z5487 u109 109) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6124,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3823,(R Z6853 u47 47),Z3823,Z3823⟩⟩,⟨⟨(R u26 (R u18 Z879 18) 26),(R Z5047 u117 117),(R (R Z7827 u47 47) u99 99),(R u26 (R u18 Z879 18) 26)⟩,⟨Z1897,Z5615,Z1897,Z1897⟩,⟨Z3071,(R Z6284 u47 47),Z3071,Z3071⟩,⟨(R Z4124 u84 84),Z6987,(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38469 ok38469)
