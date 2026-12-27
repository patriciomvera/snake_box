import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s24762 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150422815860589019164) (lf 57349) (lf 57349)) (node (lf 30239724199971) (lf 1008926169741606998) (lf 30239724199971) (lf 30239724199971)) (node (lf 13893198023) (lf 122058139828232) (lf 13893198023) (lf 13893198023)) (lf 3285391)) (node (node (lf 352267) (lf 1035951066443415592) (lf 352267) (lf 352267)) (node (lf 1450033) (lf 76973666336780) (lf 1450033) (lf 1450033)) (node (lf 190221619183690) (lf 122058139942934) (lf 190221619183690) (lf 190221619183690)) (lf 3440955)) (node (node (lf 954848892909928580) (lf 123159530176596) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362592287) (lf 134700912476192) (lf 4362592287) (lf 4362592287)) (node (lf 61029808365639) (lf 999917875672842278) (lf 61029808365639) (lf 61029808365639)) (lf 3342703)) (node (node (lf 1302559) (lf 8412580091001303466042) (lf 1302559) (lf 1302559)) (node (lf 47834058006599) (lf 1103490773510832196) (lf 47834058006599) (lf 47834058006599)) (node (lf 2023651) (lf 972886377069412422) (lf 2023651) (lf 2023651)) (lf 16643981323))) (node (node (node (lf 1204359) (lf 704552) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 1117015860944126048) (lf 57727112241161) (lf 57727112241161)) (node (lf 14295916739) (lf 122054918144008) (lf 14295916739) (lf 14295916739)) (lf 3326221)) (node (node (lf 81605370723245044590002182) (lf 126455380754476) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 1130507970007253012) (lf 1499191) (lf 1499191)) (node (lf 1008927827197329564) (lf 7305703374689027883040) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3293511)) (node (node (lf 14563942551) (lf 125359358771296) (lf 14563942551) (lf 14563942551)) (node (lf 1441187619047604256) (lf 1130496976098770982) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9076870067985174806694) (lf 122058140155952) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3416479)) (node (node (lf 10625612834976808796176) (lf 8486403099391829803072) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933166964805) (lf 1103500669518282826) (lf 48933166964805) (lf 48933166964805)) (lf 2007253) (lf 954873081225707592))) (node (node (node (lf 4630814725) (lf 864793387331960872) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 1130500272620437512) (lf 26941055131661) (lf 26941055131661)) (node (lf 9002984002601856041108) (lf 855785093665898508) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3326231)) (node (node (lf 3288604689) (lf 125356540198966) (lf 3288604689) (lf 3288604689)) (node (lf 105015642841239) (lf 1130494776001740822) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025179297) (lf 828759099465662500) (lf 123710025179297) (lf 123710025179297)) (lf 3490135)) (node (node (lf 972878685320429716) (lf 8486340043499488362550) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 13356277955) (lf 1103490771766001706) (lf 13356277955) (lf 13356277955)) (node (lf 1630363545429098570) (lf 122058945527876) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 85767678558219)) (node (node (lf 123708011454609) (lf 8486529200181396406336) (lf 123708011454609) (lf 123708011454609)) (node (lf 48933703852041) (lf 6051162634893771505672) (lf 48933703852041) (lf 48933703852041)) (lf 2039929) (lf 125353386082390))) (node (node (node (lf 581639) (lf 1035937872303685672) (lf 581639) (lf 581639)) (node (lf 6936768500368374268044) (lf 134699302060040) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53332287332425) (lf 828753600833699860) (lf 53332287332425) (lf 53332287332425)) (lf 3227943)) (node (node (lf 14161191059) (lf 119859653066816) (lf 14161191059) (lf 14161191059)) (node (lf 172627486793778) (lf 138003608682518) (lf 172627486793778) (lf 172627486793778)) (node (lf 57731139018789) (lf 828759099599880230) (lf 57731139018789) (lf 57731139018789)) (lf 3457381)) (node (node (lf 119859250970770) (lf 9150539923744552026166) (lf 119859250970770) (lf 119859250970770)) (node (lf 117111478853827) (lf 138002266783818) (lf 117111478853827) (lf 117111478853827)) (node (lf 1949872) (lf 130856783380590) (lf 1949872) (lf 1949872)) (lf 12886007872)) (node (node (lf 15235113123) (lf 9150593976835685220424) (lf 15235113123) (lf 15235113123)) (node (lf 14631395522) (lf 828752500516749320) (lf 14631395522) (lf 14631395522)) (lf 2056413) (lf 1116978477548240924)))) (node (node (node (node (lf 548869) (lf 9150539909450900865052) (lf 548869) (lf 548869)) (node (lf 88859811120685952352403462) (lf 1035951066443415638) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040714439) (lf 999903580008202248) (lf 16040714439) (lf 16040714439)) (lf 3383707)) (node (node (lf 3020136461) (lf 125351439925288) (lf 3020136461) (lf 3020136461)) (node (lf 11215908654132681310224) (lf 122055186882572) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14967087323) (lf 999907978994302998) (lf 14967087323) (lf 14967087323)) (lf 3309887)) (node (node (lf 10256777031044682629126) (lf 136353669906516) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115691405471) (lf 138003608764448) (lf 106115691405471) (lf 106115691405471)) (node (lf 131407143526599) (lf 828759099868315690) (lf 131407143526599) (lf 131407143526599)) (lf 3506547)) (node (node (lf 1319071) (lf 8265042167208377647162) (lf 1319071) (lf 1319071)) (node (lf 98531217821732469624815622) (lf 138003609059396) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056403) (lf 972886378143219782) (lf 2056403) (lf 2056403)) (lf 864791188308672523))) (node (node (node (lf 1597587) (lf 15435874344) (lf 1597587) (lf 1597587)) (node (lf 57727649128457) (lf 1103463281693196296) (lf 57727649128457) (lf 57727649128457)) (node (lf 981901281160872082) (lf 122054918340616) (lf 981901281160872082) (lf 981901281160872082)) (lf 3260687)) (node (node (lf 1302663) (lf 8043600165833586163756) (lf 1302663) (lf 1302663)) (node (lf 11437260579116744491030) (lf 1103492969312894996) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1008928926708908190) (lf 7305766425083811184672) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3178833)) (node (node (lf 10805747849) (lf 126459138850916) (lf 10805747849) (lf 10805747849)) (node (lf 106115691323553) (lf 1130507971215212582) (lf 106115691323553) (lf 106115691323553)) (node (lf 66527500755017) (lf 96764003221552) (lf 66527500755017) (lf 66527500755017)) (lf 3539325)) (node (node (lf 123705863954589) (lf 8043735284817523802176) (lf 123705863954589) (lf 123705863954589)) (node (lf 57729796874311) (lf 134703731245130) (lf 57729796874311) (lf 57729796874311)) (lf 8121147479) (lf 1035937874518523976))) (node (node (node (lf 13221568645) (lf 102261695397928) (lf 13221568645) (lf 13221568645)) (node (lf 1351106279510458404) (lf 1130507969201946632) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 48934106488855) (lf 101164465848332) (lf 48934106488855) (lf 48934106488855)) (lf 3490077)) (node (node (lf 10805715085) (lf 105565599039546) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925158) (lf 134702523662358) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709958095008) (lf 101166076264484) (lf 123709958095008) (lf 123709958095008)) (lf 3473755)) (node (node (lf 10671595667) (lf 864791189785149494) (lf 10671595667) (lf 10671595667)) (node (lf 13624729795) (lf 1103500667370799146) (lf 13624729795) (lf 13624729795)) (node (lf 1941733) (lf 122059079745606) (lf 1941733) (lf 1941733)) (lf 327691)) (node (node (lf 2885984291) (lf 8265096218100487585864) (lf 2885984291) (lf 2885984291)) (node (lf 110514274869385) (lf 7305577260705321746440) (lf 110514274869385) (lf 110514274869385)) (lf 1693419988264583256) (lf 1026940568519524363))) (node (node (node (lf 1630343) (lf 1026937269984591912) (lf 1630343) (lf 1630343)) (node (lf 8707709974640019669132) (lf 1103464381473275916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709622493385) (lf 101165002719252) (lf 123709622493385) (lf 123709622493385)) (lf 3195179)) (node (node (lf 1466515) (lf 12885770304) (lf 1466515) (lf 1466515)) (node (lf 12819325099) (lf 1103472079396962336) (lf 12819325099) (lf 12819325099)) (node (lf 13134604255219358924836) (lf 909828290939273254) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3408231)) (node (node (lf 156132798865420) (lf 8265123229802647207990) (lf 156132798865420) (lf 156132798865420)) (node (lf 117111478853765) (lf 134704671424600) (lf 117111478853765) (lf 117111478853765)) (node (lf 958547) (lf 891817186803892286) (lf 958547) (lf 958547)) (lf 14228185172)) (node (node (lf 10773096719422698307588) (lf 981901273039814740) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5033730061) (lf 828753600028393480) (lf 5033730061) (lf 5033730061)) (lf 2007229) (lf 109961632350236)))) (node (node (node (node (lf 286739) (lf 11543085096) (lf 286739) (lf 286739)) (node (lf 1035927981061849222) (lf 125351439925334) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6510223433) (lf 7969876220142187741192) (lf 6510223433) (lf 6510223433)) (lf 3260681)) (node (node (lf 95118293049477) (lf 100067101294636) (lf 95118293049477) (lf 95118293049477)) (node (lf 105564995944592) (lf 1103464382010146836) (lf 105564995944592) (lf 105564995944592)) (node (lf 14698569931) (lf 122055857864726) (lf 14698569931) (lf 14698569931)) (lf 3440961)) (node (node (lf 12282224791) (lf 15435874390) (lf 12282224791) (lf 12282224791)) (node (lf 105565935583390) (lf 1103489671851704356) (lf 105565935583390) (lf 105565935583390)) (node (lf 135805726941351) (lf 122058140106794) (lf 135805726941351) (lf 135805726941351)) (lf 3424633)) (node (node (lf 1302679) (lf 8265096210403906191418) (lf 1302679) (lf 1302679)) (node (lf 127007486173379) (lf 138001997496390) (lf 127007486173379) (lf 127007486173379)) (node (lf 1728691) (lf 972888577166475338) (lf 1728691) (lf 1728691)) (lf 1008906381149601846))) (node (node (node (lf 872488965) (lf 864791188308672552) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 1103469878763061256) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12544308434414017740820) (lf 7231862344203410636812) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3195157)) (node (node (lf 1187857) (lf 8486529189186280128556) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 134705073782804) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610177917086) (lf 891800694129475616) (lf 122610177917086) (lf 122610177917086)) (lf 3375445)) (node (node (lf 14563844233) (lf 136354877866086) (lf 14563844233) (lf 14563844233)) (node (lf 869299194305118384) (lf 1103500667102363686) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 66527500738601) (lf 909831590682116158) (lf 66527500738601) (lf 66527500738601)) (lf 3441023)) (node (node (lf 12953329821) (lf 1008911876090413120) (lf 12953329821) (lf 12953329821)) (node (lf 57729259986953) (lf 16846143568) (lf 57729259986953) (lf 57729259986953)) (lf 974903) (lf 116554004594699))) (node (node (node (lf 11074183301) (lf 1026926274868150312) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 1103492968507588616) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511405016791359471638) (lf 999910177346502668) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3244321)) (node (node (lf 11879587985) (lf 119859250413626) (lf 11879587985) (lf 11879587985)) (node (lf 9076653868811560468630) (lf 1103489670912180246) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181475939) (lf 7969876235535350530084) (lf 7181475939) (lf 7181475939)) (lf 3375457)) (node (node (lf 12550660243) (lf 8486367065097252634678) (lf 12550660243) (lf 12550660243)) (node (lf 15235375299) (lf 1130507971886301232) (lf 15235375299) (lf 15235375299)) (node (lf 7449960551) (lf 122059348181066) (lf 7449960551) (lf 7449960551)) (lf 9060401192)) (node (node (lf 11208532131) (lf 1008916274136924232) (lf 11208532131) (lf 11208532131)) (node (lf 110514207752328) (lf 7305586267904576503816) (lf 110514207752328) (lf 110514207752328)) (lf 136905708437688) (lf 123154362876000))) (node (node (node (lf 79791760605864921497911300) (lf 123151745466408) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228259887) (lf 1103473177566429196) (lf 4228259887) (lf 4228259887)) (node (lf 14564368585) (lf 81370840432660) (lf 14564368585) (lf 14564368585)) (lf 3457325)) (node (node (lf 10182981046450943836164) (lf 119860189937736) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12685107357) (lf 1130500274231050272) (lf 12685107357) (lf 12685107357)) (node (lf 1099008066820260004) (lf 101166210678822) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3309929)) (node (node (lf 10805813389) (lf 8486529194683838267446) (lf 10805813389) (lf 10805813389)) (node (lf 954873085387358340) (lf 16845832296) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 811059) (lf 122058542219326) (lf 811059) (lf 811059)) (lf 14630469643)) (node (node (lf 94569074278532) (lf 116555346788436) (lf 94569074278532) (lf 94569074278532)) (node (lf 182524299477004) (lf 747672311913824264) (lf 182524299477004) (lf 182524299477004)) (lf 1126034063100707004) (lf 123155772080156)))) (node (node (node (node (lf 1106053) (lf 12214255656) (lf 1106053) (lf 1106053)) (node (lf 22542605918217) (lf 1117012562409242714) (lf 22542605918217) (lf 22542605918217)) (node (lf 6107603027) (lf 999907978054778888) (lf 6107603027) (lf 6107603027)) (lf 3195149)) (node (node (lf 94568470151309) (lf 11543429164) (lf 94568470151309) (lf 94568470151309)) (node (lf 12282388643) (lf 1103473178103300116) (lf 12282388643) (lf 12282388643)) (node (lf 14832853149) (lf 828753601639006240) (lf 14832853149) (lf 14832853149)) (lf 3547567)) (node (node (lf 10134659209) (lf 125358956118106) (lf 10134659209) (lf 10134659209)) (node (lf 35738356162593) (lf 1103500666968145956) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108016365720846502) (lf 891806190077001770) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3187075)) (node (node (lf 14966579351) (lf 8486529196882861523002) (lf 14966579351) (lf 14966579351)) (node (lf 1035941177416278150) (lf 134703462809670) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 958565) (lf 14899019856) (lf 958565) (lf 958565)) (lf 102261695397899))) (node (node (node (lf 1409392645) (lf 1026920777309929512) (lf 1409392645) (lf 1409392645)) (node (lf 102266125508770) (lf 1103473177297993736) (lf 102266125508770) (lf 102266125508770)) (node (lf 119311307415701) (lf 747674510937079820) (lf 119311307415701) (lf 119311307415701)) (lf 3211543)) (node (node (lf 5435957261) (lf 116560447045686) (lf 5435957261) (lf 5435957261)) (node (lf 101717107859607) (lf 1130491477466808342) (lf 101717107859607) (lf 101717107859607)) (node (lf 193520556769312) (lf 828753601907441700) (lf 193520556769312) (lf 193520556769312)) (lf 3490133)) (node (node (lf 14564139169) (lf 837769592020877366) (lf 14564139169) (lf 14564139169)) (node (lf 1597507) (lf 1130500274902138922) (lf 1597507) (lf 1597507)) (node (lf 13282196222757367775272) (lf 1071961177267748926) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 1105931)) (node (node (lf 123708011454621) (lf 8412697187890150195264) (lf 123708011454621) (lf 123708011454621)) (node (lf 57730333745221) (lf 134704670769240) (lf 57730333745221) (lf 57730333745221)) (lf 16712130791) (lf 1035944471588290644))) (node (node (node (lf 1105927) (lf 954873077803057192) (lf 1105927) (lf 1105927)) (node (lf 97318390243469) (lf 1103500665089097736) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526426882133) (lf 972854492306014220) (lf 66526426882133) (lf 66526426882133)) (lf 3227941)) (node (node (lf 3422724115) (lf 136351925076026) (lf 3422724115) (lf 3422724115)) (node (lf 16711688377) (lf 134700241387542) (lf 16711688377) (lf 16711688377)) (node (lf 15369789603) (lf 90166933454884) (lf 15369789603) (lf 15369789603)) (lf 3514795)) (node (node (lf 102265185861778) (lf 9150485880549023481910) (lf 102265185861778) (lf 102265185861778)) (node (lf 5704851525) (lf 138001461477438) (lf 5704851525) (lf 5704851525)) (node (lf 16040960177) (lf 12348883024) (lf 16040960177) (lf 16040960177)) (lf 11543085067)) (node (node (lf 11476983971) (lf 9150566955237920948296) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 6051252706886319079432) (lf 1663051) (lf 1663051)) (lf 2056411) (lf 10469310492))) (node (node (node (lf 13490004101) (lf 136347495612456) (lf 13490004101) (lf 13490004101)) (node (lf 7449468971) (lf 891789699885613068) (lf 7449468971) (lf 7449468971)) (node (lf 16711950553) (lf 7305631311597431685142) (lf 16711950553) (lf 16711950553)) (lf 3424567)) (node (node (lf 10537312389) (lf 13422641224) (lf 10537312389) (lf 10537312389)) (node (lf 1564735) (lf 1103489671583268896) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 891803991053746214) (lf 1892455) (lf 1892455)) (lf 3441003)) (node (node (lf 12684861581) (lf 7822284280641524072506) (lf 12684861581) (lf 12684861581)) (node (lf 1026937276696404100) (lf 1103500668712976446) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2007267) (lf 891820485338775620) (lf 2007267) (lf 2007267)) (lf 15435874315)) (node (node (lf 125355869642884) (lf 8486511196778003169364) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449747535) (lf 882806691161735176) (lf 7449747535) (lf 7449747535)) (lf 3162371) (lf 136349911810076))))) (node (node (node (node (node (lf 90117) (lf 8412616103305648078876) (lf 90117) (lf 90117)) (node (lf 88858040197222780681601030) (lf 1026940568519524438) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14966972619) (lf 101164197412872) (lf 14966972619) (lf 14966972619)) (lf 3318163)) (node (node (lf 614411) (lf 123152416636968) (lf 614411) (lf 614411)) (node (lf 35737416622121) (lf 134699570298892) (lf 35737416622121) (lf 35737416622121)) (node (lf 23220412498) (lf 101165136936982) (lf 23220412498) (lf 23220412498)) (lf 3473723)) (node (node (lf 1237015) (lf 125358553464916) (lf 1237015) (lf 1237015)) (node (lf 4228341815) (lf 137999447359520) (lf 4228341815) (lf 4228341815)) (node (lf 61029808136231) (lf 972868785957175334) (lf 61029808136231) (lf 61029808136231)) (lf 3482023)) (node (node (lf 2214846487) (lf 8486367067296275890234) (lf 2214846487) (lf 2214846487)) (node (lf 56630687899719) (lf 1103492972534120516) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023635) (lf 122059078893638) (lf 2023635) (lf 2023635)) (lf 837769595309211702))) (node (node (node (lf 1335431) (lf 14630469672) (lf 1335431) (lf 1335431)) (node (lf 26940786647049) (lf 138001460928574) (lf 26940786647049) (lf 26940786647049)) (node (lf 14295916691) (lf 74773770665992) (lf 14295916691) (lf 14295916691)) (lf 3162383)) (node (node (lf 1187975) (lf 11543593004) (lf 1187975) (lf 1187975)) (node (lf 30239992635415) (lf 1103489670777962516) (lf 30239992635415) (lf 30239992635415)) (node (lf 123710025195727) (lf 891813892027105312) (lf 123710025195727) (lf 123710025195727)) (lf 3342663)) (node (node (lf 12416376969) (lf 126458870415456) (lf 12416376969) (lf 12416376969)) (node (lf 175926222913568) (lf 101166210785318) (lf 175926222913568) (lf 175926222913568)) (node (lf 66527500755045) (lf 101166881767472) (lf 66527500755045) (lf 66527500755045)) (lf 3441021)) (node (node (lf 10625756950164884652048) (lf 900825485704495168) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57729259987013) (lf 1130522267282505802) (lf 57729259987013) (lf 57729259987013)) (lf 2023543) (lf 109960223178824))) (node (node (node (lf 9463472261) (lf 900822184887795752) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 134702523547656) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002017000365523092) (lf 101164465651724) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3375389)) (node (node (lf 5436088337) (lf 126456051843126) (lf 5436088337) (lf 5436088337)) (node (lf 100617327796375) (lf 1103475377260806166) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709890961569) (lf 855785095276511268) (lf 123709890961569) (lf 123709890961569)) (lf 3359067)) (node (node (lf 972878684649324680) (lf 9150422830154240180278) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 13624713411) (lf 1130512369530224682) (lf 13624713411) (lf 13624713411)) (node (lf 1630363545429098538) (lf 107764488405060) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1026906483658555403)) (node (node (lf 8265006124671624773776) (lf 1026926275271098432) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 57729796874249) (lf 6124949611188743929864) (lf 57729796874249) (lf 57729796874249)) (lf 66528440295513) (lf 126452897726550))) (node (node (node (lf 1122439) (lf 1117002666804314152) (lf 1122439) (lf 1122439)) (node (lf 8707709976289488486564) (lf 137997836943368) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526963769429) (lf 7305658332095684329492) (lf 66526963769429) (lf 66526963769429)) (lf 3260711)) (node (node (lf 1237139) (lf 123158187999296) (lf 1237139) (lf 1237139)) (node (lf 172627486793770) (lf 134700241584150) (lf 172627486793770) (lf 172627486793770)) (node (lf 13134604255219359170628) (lf 855785095410728998) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3506533)) (node (node (lf 1286173) (lf 1026920777310191670) (lf 1286173) (lf 1286173)) (node (lf 125907571876035) (lf 12348989520) (lf 125907571876035) (lf 125907571876035)) (node (lf 1933488) (lf 7453367415764194721854) (lf 1933488) (lf 1933488)) (lf 12885426187)) (node (node (lf 8338730055520019054755) (lf 8486529204579442917448) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119860593516738) (lf 7231862342004387381256) (lf 119860593516738) (lf 119860593516738)) (lf 2056381) (lf 94568469331996)))) (node (node (node (node (lf 155659) (lf 1116978477548617756) (lf 155659) (lf 155659)) (node (lf 127005875298467) (lf 123152416637014) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040845519) (lf 855758702970912776) (lf 16040845519) (lf 16040845519)) (lf 3178761)) (node (node (lf 80999653353768227677749252) (lf 1117018059967332392) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12953460909) (lf 134705073717260) (lf 12953460909) (lf 12953460909)) (node (lf 14832853195) (lf 891795196571336726) (lf 14832853195) (lf 14832853195)) (lf 3350935)) (node (node (lf 10256777044239291965446) (lf 14630469718) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106115691372703) (lf 134700912672800) (lf 106115691372703) (lf 106115691372703)) (node (lf 131407143526567) (lf 7305703380186586021930) (lf 131407143526567) (lf 131407143526567)) (lf 3252619)) (node (node (lf 10805829783) (lf 900822187169611834) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821735768226848774) (lf 134703328591940) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2056371) (lf 122059079090246) (lf 2056371) (lf 2056371)) (lf 900819990092513334))) (node (node (node (lf 1597603) (lf 868392) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 1130484879457419272) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 7305631306099873546252) (lf 1744981) (lf 1744981)) (lf 3293455)) (node (node (lf 1695879) (lf 8043618180232095678508) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503578662) (lf 1130514567077117972) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123160269373598) (lf 999903581618815008) (lf 123160269373598) (lf 123160269373598)) (lf 3211601)) (node (node (lf 12416458901) (lf 15301689444) (lf 12416458901) (lf 12416458901)) (node (lf 106115557171377) (lf 1103490771497566246) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500754985) (lf 999917876343930928) (lf 66527500754985) (lf 66527500754985)) (lf 3359103)) (node (node (lf 12953329823) (lf 8265096213702441074752) (lf 12953329823) (lf 12953329823)) (node (lf 44535120453641) (lf 1130534361910591562) (lf 44535120453641) (lf 44535120453641)) (lf 8121147447) (lf 109960223342664))) (node (node (node (lf 10000375941) (lf 1116994970222805032) (lf 10000375941) (lf 10000375941)) (node (lf 1351106279510458380) (lf 1103489669972656136) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 47834326425623) (lf 7453340366678639755276) (lf 47834326425623) (lf 47834326425623)) (lf 3522845)) (node (node (lf 11879456909) (lf 109963645616186) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925142) (lf 138001058545686) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709958062240) (lf 122058140057636) (lf 123709958062240) (lf 123709958062240)) (lf 3490139)) (node (node (lf 12550660253) (lf 8043645207327418089526) (lf 12550660253) (lf 12550660253)) (node (lf 14161600707) (lf 138003608846378) (lf 14161600707) (lf 14161600707)) (node (lf 1941677) (lf 108864000032838) (lf 1941677) (lf 1941677)) (lf 100064618266664)) (node (node (lf 2886000675) (lf 8412670170690432434248) (lf 2886000675) (lf 2886000675)) (node (lf 119310502125705) (lf 666607517010395144) (lf 119310502125705) (lf 119310502125705)) (lf 1693419988130267224) (lf 119853881704459))) (node (node (node (lf 1122313) (lf 1035944469373550632) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488437388) (lf 1103469879031496716) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 136904298930389) (lf 891794095449096212) (lf 136904298930389) (lf 136904298930389)) (lf 3244331)) (node (node (lf 1728659) (lf 136352327729216) (lf 1728659) (lf 1728659)) (node (lf 9224227824150620029098) (lf 1103473178908606496) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 125909316706469) (lf 101166210482214) (lf 125909316706469) (lf 125909316706469)) (lf 3424615)) (node (node (lf 156132597465100) (lf 9150566945342316298294) (lf 156132597465100) (lf 156132597465100)) (node (lf 125907571875973) (lf 16443490488) (lf 125907571875973) (lf 125907571875973)) (node (lf 974931) (lf 122058542022718) (lf 974931) (lf 974931)) (lf 14227767307)) (node (node (lf 88255274378863047984037892) (lf 1008922871206690900) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436383245) (lf 7305658325498614562824) (lf 5436383245) (lf 5436383245)) (lf 1941725) (lf 116558702215196)))) (node (node (node (node (lf 548883) (lf 94563771711528) (lf 548883) (lf 548883)) (node (lf 126456052375686) (lf 1117019159478976598) (lf 126456052375686) (lf 126456052375686)) (node (lf 12396644407632502259728) (lf 882780300735184904) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3293449)) (node (node (lf 774704907479523460) (lf 105564659515436) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1466419) (lf 1103469879568367636) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675210) (lf 6125057710773940551712) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3473729)) (node (node (lf 100615985488019) (lf 868438) (lf 100615985488019) (lf 100615985488019)) (node (lf 105565935550622) (lf 1103490771363348516) (lf 105565935550622) (lf 105565935550622)) (node (lf 131407143297191) (lf 101166479114282) (lf 131407143297191) (lf 131407143297191)) (lf 3449251)) (node (node (lf 1564831) (lf 9150539925943575281722) (lf 1564831) (lf 1564831)) (node (lf 927851487757353094) (lf 1103500669249847366) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9224480056518695862450) (lf 122059347525706) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1035927978913873974))) (node (node (node (lf 1409359877) (lf 954863182198259752) (lf 1409359877) (lf 1409359877)) (node (lf 102815948431523) (lf 1130491476527284232) (lf 102815948431523) (lf 102815948431523)) (node (lf 12544308436063486509076) (lf 738667311682322444) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3227925)) (node (node (lf 1140957193) (lf 102266795671606) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091751) (lf 138003608666132) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843297) (lf 87967910199328) (lf 1843297) (lf 1843297)) (lf 3391829)) (node (node (lf 14564139157) (lf 16643981418) (lf 14564139157) (lf 14564139157)) (node (lf 869299194305118368) (lf 134705073930278) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 57731139051561) (lf 104465953325118) (lf 57731139051561) (lf 57731139051561)) (lf 3473791)) (node (node (lf 15100813469) (lf 105560230510656) (lf 15100813469) (lf 15100813469)) (node (lf 48933703852101) (lf 16442523728) (lf 48933703852101) (lf 48933703852101)) (lf 7986798679) (lf 981901273039798283))) (node (node (node (lf 13221666949) (lf 1035933474257109032) (lf 13221666949) (lf 13221666949)) (node (lf 103915728511147) (lf 1130514566271811592) (lf 103915728511147) (lf 103915728511147)) (node (lf 1777753) (lf 122055186579468) (lf 1777753) (lf 1777753)) (lf 3277089)) (node (node (lf 792721505079361672) (lf 123157785346106) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12953526455) (lf 1103490770423824406) (lf 12953526455) (lf 12953526455)) (node (lf 7181492323) (lf 882795693897973796) (lf 7181492323) (lf 7181492323)) (lf 3408225)) (node (node (lf 14698143891) (lf 9150449851752004452406) (lf 14698143891) (lf 14698143891)) (node (lf 8338874188302428700867) (lf 1130514568956166192) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13503516619794991923246) (lf 111063023288394) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 123154362794024)) (node (node (lf 11476967587) (lf 1026930672914841672) (lf 11476967587) (lf 11476967587)) (node (lf 972888033719779464) (lf 675614716265152520) (lf 972888033719779464) (lf 972888033719779464)) (lf 1121531563521802424) (lf 123152416636939))) (node (node (node (lf 9740205152082650513412) (lf 125351037157416) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7449485359) (lf 134702523580428) (lf 7449485359) (lf 7449485359)) (node (lf 16711885013) (lf 999917874464882708) (lf 16711885013) (lf 16711885013)) (lf 3522861)) (node (node (lf 10537312403) (lf 123158724870216) (lf 10537312403) (lf 10537312403)) (node (lf 12953559213) (lf 134702523744288) (lf 12953559213) (lf 12953559213)) (node (lf 1099004218327990436) (lf 1071957877524906022) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3342697)) (node (node (lf 14832378013) (lf 1026920777712959542) (lf 14832378013) (lf 14832378013)) (node (lf 1026930679425286276) (lf 909831586185822270) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13651122103079349665842) (lf 7453376426261984362564) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 15033491552)) (node (node (lf 125355869642914) (lf 1117009263874195540) (lf 125355869642914) (lf 125355869642914)) (node (lf 1695823) (lf 7231889363602151653384) (lf 1695823) (lf 1695823)) (lf 25636552814) (lf 125354795368476)))) (node (node (node (node (lf 1204357) (lf 12885426216) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 8486529217773582450784) (lf 57727112241189) (lf 57727112241189)) (node (lf 6107619411) (lf 891787499989942280) (lf 6107619411) (lf 6107619411)) (lf 3244301)) (node (node (lf 94568470126724) (lf 119858310889516) (lf 94568470126724) (lf 94568470126724)) (node (lf 12282388627) (lf 1103475377126588436) (lf 12282388627) (lf 12282388627)) (node (lf 15101305045) (lf 7305658338692754096160) (lf 15101305045) (lf 15101305045)) (lf 3162439)) (node (node (lf 12416376981) (lf 126458467762266) (lf 12416376981) (lf 12416376981)) (node (lf 175926223028272) (lf 134705073913892) (lf 175926223028272) (lf 175926223028272)) (node (lf 1071983720075411622) (lf 891806191687614506) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3219847)) (node (node (lf 14966841503) (lf 7822320312737077985344) (lf 14966841503) (lf 14966841503)) (node (lf 1035941177349128326) (lf 1130534361642156102) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 958549) (lf 130856782774352) (lf 958549) (lf 958549)) (lf 900825487650652224))) (node (node (node (lf 2483134469) (lf 1035927976698888232) (lf 2483134469) (lf 2483134469)) (node (lf 12483649698) (lf 1130494775062216712) (lf 12483649698) (lf 12483649698)) (node (lf 121510330671253) (lf 828755799320117260) (lf 121510330671253) (lf 121510330671253)) (lf 3227927)) (node (node (lf 2214731785) (lf 12214517814) (lf 2214731785) (lf 2214731785)) (node (lf 135802102669479) (lf 1103472078725873686) (lf 135802102669479) (lf 135802102669479)) (node (lf 193520556703776) (lf 747687703466000420) (lf 193520556703776) (lf 193520556703776)) (lf 3359063)) (node (node (lf 14564139145) (lf 8043618185729653817398) (lf 14564139145) (lf 14564139145)) (node (lf 4765294659) (lf 134702523826218) (lf 4765294659) (lf 4765294659)) (node (lf 13282196222757233557544) (lf 891820490707484740) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 10470088732)) (node (node (lf 12953329809) (lf 9150566950839874437184) (lf 12953329809) (lf 12953329809)) (node (lf 48933166948361) (lf 14899126376) (lf 48933166948361) (lf 48933166948361)) (lf 16712130743) (lf 1117009264881107028))) (node (node (node (lf 73735) (lf 109956934729768) (lf 73735) (lf 73735)) (node (lf 103915728511117) (lf 1130522262853320712) (lf 103915728511117) (lf 103915728511117)) (node (lf 53332287348809) (lf 122055186776076) (lf 53332287348809) (lf 53332287348809)) (lf 3309861)) (node (node (lf 5570207763) (lf 109964048269376) (lf 5570207763) (lf 5570207763)) (node (lf 136352328261814) (lf 137998776270870) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504007363) (lf 999917875538624548) (lf 15504007363) (lf 15504007363)) (lf 3375461)) (node (node (lf 119857371906194) (lf 8043735279319965663286) (lf 119857371906194) (lf 119857371906194)) (node (lf 6778593349) (lf 134703329247300) (lf 6778593349) (lf 6778593349)) (node (lf 1949932) (lf 122060287705176) (lf 1949932) (lf 1949932)) (lf 12214919222)) (node (node (lf 12013854883) (lf 8412724213885960978504) (lf 12013854883) (lf 12013854883)) (node (lf 7181393995) (lf 6125039683181291503624) (lf 7181393995) (lf 7181393995)) (lf 2056379) (lf 900805692213231644))) (node (node (node (lf 13490069641) (lf 1035947767908483112) (lf 13490069641) (lf 13490069641)) (node (lf 4228243495) (lf 1103490769752735756) (lf 4228243495) (lf 4228243495)) (node (lf 16711885001) (lf 828753600967917590) (lf 16711885001) (lf 16711885001)) (lf 3522871)) (node (node (lf 14295474325) (lf 136352864600136) (lf 14295474325) (lf 14295474325)) (node (lf 4362592315) (lf 1103490771094913056) (lf 4362592315) (lf 4362592315)) (node (lf 61029942616135) (lf 999907980068044838) (lf 61029942616135) (lf 61029942616135)) (lf 3457387)) (node (node (lf 14832345229) (lf 864793388808405050) (lf 14832345229) (lf 14832345229)) (node (lf 1630279) (lf 1130522266477199422) (lf 1630279) (lf 1630279)) (node (lf 2007251) (lf 972885277557784644) (lf 2007251) (lf 2007251)) (lf 1106026)) (node (node (lf 30239321546787) (lf 9150593983432754987092) (lf 30239321546787) (lf 30239321546787)) (node (lf 5302214727) (lf 891813890416492552) (lf 5302214727) (lf 5302214727)) (lf 3187075) (lf 7379517370382741323804))))) (node (node (node (node (node (lf 155653) (lf 8486403079600620503068) (lf 155653) (lf 155653)) (node (lf 88859811084653856798556166) (lf 119853881704534) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040714443) (lf 7305766411889671651336) (lf 16040714443) (lf 16040714443)) (lf 3350935)) (node (node (lf 1155085) (lf 1117015860944044072) (lf 1155085) (lf 1155085)) (node (lf 35737416605737) (lf 137998105182220) (lf 35737416605737) (lf 35737416605737)) (node (lf 23220412490) (lf 999903580947726358) (lf 23220412490) (lf 23220412490)) (lf 3506491)) (node (node (lf 47832446984211) (lf 126458065109076) (lf 47832446984211) (lf 47832446984211)) (node (lf 96111964126363120197550110) (lf 1103500666699710496) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 108203214782563847118798886) (lf 122056931606566) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359091)) (node (node (lf 4228128799) (lf 9150449853951027707962) (lf 4228128799) (lf 4228128799)) (node (lf 98530627489893313900199942) (lf 134703328395332) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023603) (lf 108858631127110) (lf 2023603) (lf 2023603)) (lf 837769590141796363))) (node (node (node (lf 1597575) (lf 15033172008) (lf 1597575) (lf 1597575)) (node (lf 57727649128485) (lf 1103458883646619656) (lf 57727649128485) (lf 57727649128485)) (node (lf 14698569923) (lf 999917873659576328) (lf 14698569923) (lf 14698569923)) (lf 3211535)) (node (node (lf 1302673) (lf 136350985551916) (lf 1302673) (lf 1302673)) (node (lf 34638307581975) (lf 1103490770289606676) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025195679) (lf 101165807829024) (lf 123710025195679) (lf 123710025195679)) (lf 3457357)) (node (node (lf 14563860617) (lf 15033253984) (lf 14563860617) (lf 14563860617)) (node (lf 106115691421873) (lf 134702523793446) (lf 106115691421873) (lf 106115691421873)) (node (lf 57731273498697) (lf 7305766433879904206896) (lf 57731273498697) (lf 57731273498697)) (lf 3473789)) (node (node (lf 10625756967207516225552) (lf 9150485886046581620800) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 40136939708425) (lf 122059347632202) (lf 40136939708425) (lf 40136939708425)) (lf 991351) (lf 981894675969933323))) (node (node (node (lf 10000343173) (lf 1026922976333217832) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 138001058430984) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002018649834291348) (lf 972878683977744396) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3391773)) (node (node (lf 5436219409) (lf 12214681654) (lf 5436219409) (lf 5436219409)) (node (lf 135802505322647) (lf 1130496975025029142) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709958095064) (lf 891813892295540772) (lf 123709958095064) (lf 123709958095064)) (lf 3391835)) (node (node (lf 972878685320429704) (lf 7379562420672666271798) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 14161584323) (lf 1130514568553513002) (lf 14161584323) (lf 14161584323)) (node (lf 1630363545428901930) (lf 108863999836230) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 85769020735499)) (node (node (lf 1335331) (lf 1116998268758081600) (lf 1335331) (lf 1335331)) (node (lf 57730333745161) (lf 630578719991365640) (lf 57730333745161) (lf 57730333745161)) (lf 13872496543863466164312) (lf 7114244107))) (node (node (node (lf 1237127) (lf 116554004594728) (lf 1237127) (lf 1237127)) (node (lf 8707655931444491223180) (lf 1130534357481406472) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 66526426865737) (lf 999890386673778708) (lf 66526426865737) (lf 66526426865737)) (lf 3309863)) (node (node (lf 12013723795) (lf 125357211287616) (lf 12013723795) (lf 12013723795)) (node (lf 12819341499) (lf 137998776467478) (lf 12819341499) (lf 12819341499)) (node (lf 13134604255219359170596) (lf 882806693175001126) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3539301)) (node (node (lf 18143888187405) (lf 1035927976699150390) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377182403) (lf 16443179088) (lf 125908377182403) (lf 125908377182403)) (node (lf 974965) (lf 891817185193279550) (lf 974965) (lf 974965)) (lf 13422878792)) (node (node (lf 1351717) (lf 9150611991234194735176) (lf 1351717) (lf 1351717)) (node (lf 5436432453) (lf 738665111048454152) (lf 5436432453) (lf 5436432453)) (lf 2007277) (lf 100066027552796)))) (node (node (node (node (lf 286731) (lf 8486529180390187106332) (lf 286731) (lf 286731)) (node (lf 100066766635142) (lf 1117015860944044118) (lf 100066766635142) (lf 100066766635142)) (node (lf 1071978770998051014) (lf 7305793433487435923464) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3211529)) (node (node (lf 86321394720901) (lf 1117019159478976552) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879686289) (lf 138003608600588) (lf 11879686289) (lf 11879686289)) (node (lf 14967070931) (lf 82470352060438) (lf 14967070931) (lf 14967070931)) (lf 3375425)) (node (node (lf 10671546515) (lf 15033172054) (lf 10671546515) (lf 10671546515)) (node (lf 105015911309471) (lf 1103473179177041956) (lf 105015911309471) (lf 105015911309471)) (node (lf 127008828350631) (lf 855785095679164458) (lf 127008828350631) (lf 127008828350631)) (lf 3375481)) (node (node (lf 12819112095) (lf 9150485882748046737466) (lf 12819112095) (lf 12819112095)) (node (lf 127007083520195) (lf 1130514570432561222) (lf 127007083520195) (lf 127007083520195)) (node (lf 1859795) (lf 1071978770393317446) (lf 1859795) (lf 1859795)) (lf 954863185621057590))) (node (node (node (lf 873787397950718084) (lf 16643981352) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 58827831877675) (lf 1103464381204840456) (lf 58827831877675) (lf 58827831877675)) (node (lf 12544308436063486623812) (lf 6125057699778824273932) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3326223)) (node (node (lf 1695903) (lf 9150539918246993887276) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503480342) (lf 134700107169812) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1008928926708908190) (lf 7305793446681575456800) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244369)) (node (node (lf 14563942549) (lf 136354743648356) (lf 14563942549) (lf 14563942549)) (node (lf 106115557105825) (lf 1130512369261789222) (lf 106115557105825) (lf 106115557105825)) (node (lf 57731273269289) (lf 882809992917844030) (lf 57731273269289) (lf 57731273269289)) (lf 3383707)) (node (node (lf 15100813471) (lf 9150539929242110165056) (lf 15100813471) (lf 15100813471)) (node (lf 57730333745223) (lf 134704670638160) (lf 57730333745223) (lf 57730333745223)) (lf 974951) (lf 1117002667811340360))) (node (node (node (lf 11074117765) (lf 900825483422728232) (lf 11074117765) (lf 11074117765)) (node (lf 1351104630041640972) (lf 1103490769484300296) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12618104419557713788998) (lf 891789697402585100) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3178785)) (node (node (lf 10805715081) (lf 116560715481146) (lf 10805715081) (lf 10805715081)) (node (lf 9076626847213796245654) (lf 1103486372377247766) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709823844512) (lf 101166076461092) (lf 123709823844512) (lf 123709823844512)) (lf 3539291)) (node (node (lf 12550643859) (lf 8265006136212335362102) (lf 12550643859) (lf 12550643859)) (node (lf 15235342531) (lf 134701583761450) (lf 15235342531) (lf 15235342531)) (node (lf 15906676909) (lf 1071965575314260038) (lf 15906676909) (lf 15906676909)) (lf 109960223064104)) (node (node (lf 3422871587) (lf 8486457146985404858440) (lf 3422871587) (lf 3422871587)) (node (lf 119310502109321) (lf 999880490263674888) (lf 119310502109321) (lf 119310502109321)) (lf 136905775325369) (lf 1026943869403299936))) (node (node (node (lf 9740061023700435124228) (lf 1117009263874179112) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3288719403) (lf 1130491476795719692) (lf 3288719403) (lf 3288719403)) (node (lf 15101272277) (lf 999907978860085268) (lf 15101272277) (lf 15101272277)) (lf 3326251)) (node (node (lf 1220629) (lf 116561655005256) (lf 1220629) (lf 1220629)) (node (lf 12953559227) (lf 1103475377931894816) (lf 12953559227) (lf 12953559227)) (node (lf 130307497435301) (lf 972878685722574886) (lf 130307497435301) (lf 130307497435301)) (lf 3457383)) (node (node (lf 1279039888305586188) (lf 8412724203990356328502) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125908377182341) (lf 16846143672) (lf 125908377182341) (lf 125908377182341)) (node (lf 974899) (lf 104460584615998) (lf 974899) (lf 974899)) (lf 1106006)) (node (node (lf 125905692565667) (lf 1026937269984608340) (lf 125905692565667) (lf 125905692565667)) (node (lf 182524299526212) (lf 747672310303211528) (lf 182524299526212) (lf 182524299526212)) (lf 1941693) (lf 10469687324)))) (node (node (node (node (lf 548899) (lf 1026915279751708712) (lf 548899) (lf 548899)) (node (lf 1035927981061849222) (lf 1008926170412744794) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728595) (lf 891787498379329544) (lf 1728595) (lf 1728595)) (lf 3326217)) (node (node (lf 85771571798148) (lf 109962706092076) (lf 85771571798148) (lf 85771571798148)) (node (lf 3959873587) (lf 1130491477332590612) (lf 3959873587) (lf 3959873587)) (node (lf 15101305051) (lf 7305649331493499338784) (lf 15101305051) (lf 15101305051)) (lf 3506497)) (node (node (lf 819742003734659206) (lf 16643981398) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015844192414) (lf 1103492970386636836) (lf 105015844192414) (lf 105015844192414)) (node (lf 135805189808295) (lf 999903582289903658) (lf 135805189808295) (lf 135805189808295)) (lf 3506553)) (node (node (lf 1826975) (lf 9150566947541339553850) (lf 1826975) (lf 1826975)) (node (lf 8486430125394151096454) (lf 134705074192454) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2007157) (lf 122060286918736) (lf 2007157) (lf 2007157)) (lf 864793387331960843))) (node (node (node (lf 2483101701) (lf 100061329932328) (lf 2483101701) (lf 2483101701)) (node (lf 11544125602) (lf 1103472077786349576) (lf 11544125602) (lf 11544125602)) (node (lf 119311307530437) (lf 828753600296828940) (lf 119311307530437) (lf 119311307530437)) (lf 3293461)) (node (node (lf 2214731789) (lf 105565330604086) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091735) (lf 134700107366420) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287299617) (lf 999917875270189088) (lf 53332287299617) (lf 53332287299617)) (lf 3424597)) (node (node (lf 12416458889) (lf 7379535399074901999670) (lf 12416458889) (lf 12416458889)) (node (lf 869299194305052832) (lf 138003608813606) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 66527500509225) (lf 122058542874686) (lf 66527500509225) (lf 66527500509225)) (lf 3506559)) (node (node (lf 106113677893777) (lf 1116998268757917760) (lf 106113677893777) (lf 106113677893777)) (node (lf 57729796874309) (lf 138004682096720) (lf 57729796874309) (lf 57729796874309)) (lf 7986798647) (lf 1008922873824018516))) (node (node (node (lf 13221798021) (lf 105560230330408) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292621) (lf 134699301863432) (lf 97318390292621) (lf 97318390292621)) (node (lf 53332287348821) (lf 76972793921548) (lf 53332287348821) (lf 53332287348821)) (lf 3326241)) (node (node (lf 1204243) (lf 125356808634426) (lf 1204243) (lf 1204243)) (node (lf 136902151184567) (lf 1130512368188047382) (lf 136902151184567) (lf 136902151184567)) (node (lf 15504023779) (lf 891802891542118436) (lf 15504023779) (lf 15504023779)) (lf 3440993)) (node (node (lf 14698373279) (lf 8265042165009354391606) (lf 14698373279) (lf 14698373279)) (node (lf 1613893) (lf 138003608895536) (lf 1613893) (lf 1613893)) (node (lf 16040911055) (lf 118759604551760) (lf 16040911055) (lf 16040911055)) (lf 125353386082344)) (node (node (lf 12013838499) (lf 1035937872303800392) (lf 12013838499) (lf 12013838499)) (node (lf 118760746303624) (lf 999881589775319048) (lf 118760746303624) (lf 118760746303624)) (lf 1121531563521802424) (lf 1117015861950873696))) (node (node (node (lf 9740205152083120300038) (lf 126450683002920) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3154468903) (lf 1103486371706159116) (lf 3154468903) (lf 3154468903)) (node (lf 136904298930377) (lf 122055723646996) (lf 136904298930377) (lf 136904298930377)) (lf 3178801)) (node (node (lf 14295408787) (lf 125357748158536) (lf 14295408787) (lf 14295408787)) (node (lf 12953559197) (lf 1103486373048336416) (lf 12953559197) (lf 12953559197)) (node (lf 9003074083391570215076) (lf 7969849215037097885734) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359083)) (node (node (lf 10537312397) (lf 9150620988537844842550) (lf 10537312397) (lf 10537312397)) (node (lf 8412670170696942895236) (lf 1130514569895690302) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2023669) (lf 891820483728162884) (lf 2023669) (lf 2023669)) (lf 15301640203)) (node (node (lf 125355399856260) (lf 981901274113589332) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436465227) (lf 828759097586614280) (lf 5436465227) (lf 5436465227)) (lf 210014640652350) (lf 126454307012636)))) (node (node (node (node (lf 1335429) (lf 13422362664) (lf 1335429) (lf 1335429)) (node (lf 26940786663433) (lf 1026943867457142880) (lf 26940786663433) (lf 26940786663433)) (node (lf 5839151123) (lf 909801896888844296) (lf 5839151123) (lf 5839151123)) (lf 3260685)) (node (node (lf 253969) (lf 123156845821996) (lf 253969) (lf 253969)) (node (lf 12550824099) (lf 134702523645972) (lf 12550824099) (lf 12550824099)) (node (lf 15101304989) (lf 747685506053357600) (lf 15101304989) (lf 15101304989)) (lf 3227975)) (node (node (lf 10805764233) (lf 14630600794) (lf 10805764233) (lf 10805764233)) (node (lf 175926223028256) (lf 138003608797220) (lf 175926223028256) (lf 175926223028256)) (node (lf 1108012517094375590) (lf 855785096081817648) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3375485)) (node (node (lf 1318945) (lf 8265042170506912530496) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 134703731048522) (lf 1646665) (lf 1646665)) (node (lf 2040053) (lf 122060287049816) (lf 2040053) (lf 2040053)) (lf 105558888153099))) (node (node (node (lf 2483200005) (lf 100062672109608) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 1103475376321282056) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834406084) (lf 999892585160196108) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3277079)) (node (node (lf 3288473609) (lf 119858981978166) (lf 3288473609) (lf 3288473609)) (node (lf 135802102669463) (lf 1130493676490096662) (lf 135802102669463) (lf 135802102669463)) (node (lf 1585320401054597152) (lf 999890387747520548) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3408215)) (node (node (lf 828750302433935496) (lf 8264979114614571089974) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 5033730115) (lf 1130507971483648042) (lf 5033730115) (lf 5033730115)) (node (lf 61030076604459) (lf 107764488208452) (lf 61030076604459) (lf 61030076604459)) (lf 10469212171)) (node (node (lf 15100813457) (lf 8412724209487914467392) (lf 15100813457) (lf 15100813457)) (node (lf 57729259970569) (lf 16846143592) (lf 57729259970569) (lf 57729259970569)) (lf 16577781943) (lf 119852807929867))) (node (node (node (lf 188423) (lf 1008916274136809512) (lf 188423) (lf 188423)) (node (lf 130304007577741) (lf 134705073684488) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526963769431) (lf 999881590580625428) (lf 66526963769431) (lf 66526963769431)) (lf 3162407)) (node (node (lf 1220755) (lf 116561118134336) (lf 1220755) (lf 1220755)) (node (lf 1531963) (lf 1103500666028621846) (lf 1531963) (lf 1531963)) (node (lf 15504007331) (lf 122056797388836) (lf 15504007331) (lf 15504007331)) (lf 3391845)) (node (node (lf 119859250970780) (lf 8265096208204882935862) (lf 119859250970780) (lf 119859250970780)) (node (lf 55531042054213) (lf 134703463465030) (lf 55531042054213) (lf 55531042054213)) (node (lf 15973843120) (lf 118759604682840) (lf 15973843120) (lf 15973843120)) (lf 12214255627)) (node (node (lf 15235080355) (lf 8486511190180933402696) (lf 15235080355) (lf 15235080355)) (node (lf 13826089154) (lf 720650712538939400) (lf 13826089154) (lf 13826089154)) (lf 3113076) (lf 85767678656540))) (node (node (node (lf 900799099506311300) (lf 1117012562409111592) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449468967) (lf 1103492968776024076) (lf 7449468967) (lf 7449468967)) (node (lf 1117015867454554312) (lf 999890386807996438) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3359035)) (node (node (lf 14295408773) (lf 14227783764) (lf 14295408773) (lf 14295408773)) (node (lf 4362592311) (lf 1103492970118201376) (lf 4362592311) (lf 4362592311)) (node (lf 61029942616103) (lf 891803992664358950) (lf 61029942616103) (lf 61029942616103)) (lf 3506539)) (node (node (lf 88521223348365) (lf 8043645209526441345082) (lf 88521223348365) (lf 88521223348365)) (node (lf 47833655337027) (lf 138003609010238) (lf 47833655337027) (lf 47833655337027)) (node (lf 2007219) (lf 107759119499332) (lf 2007219) (lf 2007219)) (lf 868363)) (node (node (lf 30239724216359) (lf 8486529211176512684116) (lf 30239724216359) (lf 30239724216359)) (node (lf 7449731147) (lf 101164197216264) (lf 7449731147) (lf 7449731147)) (lf 3195139) (lf 7822239228152575868956))))) (node (node (node (node (node (lf 286725) (lf 9150485866255372320796) (lf 286725) (lf 286725)) (node (lf 88859811120682653817520134) (lf 1026943867054456918) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14966972615) (lf 855758701360300040) (lf 14966972615) (lf 14966972615)) (lf 3547567)) (node (node (lf 1946263557) (lf 1035953265466703912) (lf 1946263557) (lf 1946263557)) (node (lf 11215841098488869093392) (lf 1103500665357533196) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 190221619183690) (lf 891795194960723990) (lf 190221619183690) (lf 190221619183690)) (lf 3522875)) (node (node (lf 10256632915856606773254) (lf 14227947604) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691405495) (lf 134705073881120) (lf 106115691405495) (lf 106115691405495)) (node (lf 108203214782563297027211302) (lf 1071978768245833766) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3424627)) (node (node (lf 4228112407) (lf 900822185827434554) (lf 4228112407) (lf 4228112407)) (node (lf 98531217785703672605851654) (lf 1103500669115629636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056419) (lf 999917877820325958) (lf 2056419) (lf 2056419)) (lf 864791193073483830))) (node (node (node (lf 1335443) (lf 15301640232) (lf 1335443) (lf 1335443)) (node (lf 57727112224777) (lf 1130480481410842632) (lf 57727112224777) (lf 57727112224777)) (node (lf 14698569875) (lf 972852293282758664) (lf 14698569875) (lf 14698569875)) (lf 3244303)) (node (node (lf 1695889) (lf 7379517379178834346028) (lf 1695889) (lf 1695889)) (node (lf 65424633159703) (lf 1130512368053829652) (lf 65424633159703) (lf 65424633159703)) (node (lf 123160269373646) (lf 101165808025632) (lf 123160269373646) (lf 123160269373646)) (lf 3490125)) (node (node (lf 14564139159) (lf 136354475212896) (lf 14564139159) (lf 14564139159)) (node (lf 106115691389105) (lf 138001058676774) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731273498665) (lf 891809488611885104) (lf 57731273498665) (lf 57731273498665)) (lf 3506557)) (node (node (lf 10805829789) (lf 954868679890862144) (lf 10805829789) (lf 10805829789)) (node (lf 48933703852103) (lf 138003609108554) (lf 48933703852103) (lf 48933703852103)) (lf 8121147495) (lf 1008916276754251848))) (node (node (node (lf 11074084997) (lf 1035930175722176552) (lf 11074084997) (lf 11074084997)) (node (lf 11068262641749675245580) (lf 1103486371437723656) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 48934106587159) (lf 122058139861004) (lf 48934106587159) (lf 48934106587159)) (lf 3473693)) (node (node (lf 9731940489) (lf 136351656640566) (lf 9731940489) (lf 9731940489)) (node (lf 7010591510958326464662) (lf 1130500273559961622) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1013431976714764448) (lf 909828290805055524) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3440987)) (node (node (lf 972878685320413320) (lf 7822284278442500816950) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 15235326147) (lf 138000118448170) (lf 15235326147) (lf 15235326147)) (node (lf 1630361895557480490) (lf 972886383511928902) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1105960)) (node (node (lf 2617548835) (lf 954873077937373256) (lf 2617548835) (lf 2617548835)) (node (lf 119310502125765) (lf 630578721601978376) (lf 119310502125765) (lf 119310502125765)) (lf 1693419988264583272) (lf 136348502523990))) (node (node (node (lf 1368199) (lf 1008922871206674472) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488486540) (lf 1103463281961631756) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 66526963769417) (lf 101165002522644) (lf 66526963769417) (lf 66526963769417)) (lf 3162411)) (node (node (lf 14161207443) (lf 126456722931776) (lf 14161207443) (lf 14161207443)) (node (lf 12819325107) (lf 1130534358420930582) (lf 12819325107) (lf 12819325107)) (node (lf 13134604253569890156580) (lf 891813892429758502) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3359079)) (node (node (lf 156132798865428) (lf 1116992771199778870) (lf 156132798865428) (lf 156132798865428)) (node (lf 125908377215173) (lf 16845832272) (lf 125908377215173) (lf 125908377215173)) (node (lf 958563) (lf 999907981678657598) (lf 958563) (lf 958563)) (lf 13422362635)) (node (node (lf 55528357437477) (lf 9150620998433449492552) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436432397) (lf 999889286356828168) (lf 5436432397) (lf 5436432397)) (lf 2007261) (lf 102265050841116)))) (node (node (node (node (lf 548875) (lf 9150620974244193681436) (lf 548875) (lf 548875)) (node (lf 126455045701766) (lf 1035953265466703958) (lf 126455045701766) (lf 126455045701766)) (node (lf 5436465225) (lf 882780299124572168) (lf 5436465225) (lf 5436465225)) (lf 3227913)) (node (node (lf 95118293082253) (lf 136347495776296) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953460881) (lf 134699570495500) (lf 12953460881) (lf 12953460881)) (node (lf 14967070923) (lf 999917874599100438) (lf 14967070923) (lf 14967070923)) (lf 3408193)) (node (node (lf 12282159251) (lf 15301640278) (lf 12282159251) (lf 12282159251)) (node (lf 105565935583414) (lf 134702523777060) (lf 105565935583414) (lf 105565935583414)) (node (lf 135805726941383) (lf 101166478917674) (lf 135805726941383) (lf 135805726941383)) (lf 3408249)) (node (node (lf 14966595743) (lf 954865381355978810) (lf 14966595743) (lf 14966595743)) (node (lf 127007486189767) (lf 134703462613062) (lf 127007486189767) (lf 127007486189767)) (node (lf 1859763) (lf 999917878088761418) (lf 1859763) (lf 1859763)) (lf 100064618528822))) (node (node (node (lf 1089541) (lf 837769590141796392) (lf 1089541) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 1130485978969063432) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12544308436063486623764) (lf 828752500785184780) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3178773)) (node (node (lf 113260302041222) (lf 1026915279752052780) (lf 113260302041222) (lf 113260302041222)) (node (lf 105015777091763) (lf 1103500665894404116) (lf 105015777091763) (lf 105015777091763)) (node (lf 123160269275294) (lf 891800692518862880) (lf 123160269275294) (lf 123160269275294)) (lf 3342673)) (node (node (lf 12416360585) (lf 15435907174) (lf 12416360585) (lf 12416360585)) (node (lf 106115288670369) (lf 1130514568285077542) (lf 106115288670369) (lf 106115288670369)) (node (lf 66527500738633) (lf 891817192172601406) (lf 66527500738633) (lf 66527500738633)) (lf 3408255)) (node (node (lf 10805813393) (lf 981890277923536960) (lf 10805813393) (lf 10805813393)) (node (lf 48933166964745) (lf 16443490384) (lf 48933166964745) (lf 48933166964745)) (lf 974935) (lf 116557292945492))) (node (node (node (lf 13221601413) (lf 105558888153128) (lf 13221601413) (lf 13221601413)) (node (lf 1351106279510409228) (lf 1130512367248523272) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12618104419557713788950) (lf 891789699013197836) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3211553)) (node (node (lf 11879456905) (lf 12482953274) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651826838) (lf 1130507970141470742) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6913040483) (lf 1071957877390688292) (lf 6913040483) (lf 6913040483)) (lf 3318163)) (node (node (lf 14698373277) (lf 8412580088802280210486) (lf 14698373277) (lf 14698373277)) (node (lf 14161633475) (lf 1103512761998884906) (lf 14161633475) (lf 14161633475)) (node (lf 1957999) (lf 972888582535184458) (lf 1957999) (lf 1957999)) (lf 116557292929064)) (node (node (lf 6644097059) (lf 9150539933640156676168) (lf 6644097059) (lf 6644097059)) (node (lf 118760746303684) (lf 666607518621007880) (lf 118760746303684) (lf 118760746303684)) (lf 136905708437720) (lf 1035951068658057312))) (node (node (node (lf 9740205138888510980100) (lf 119852807929896) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288719399) (lf 1103472078054785036) (lf 3288719399) (lf 3288719399)) (node (lf 136903762026697) (lf 891794097059708948) (lf 136903762026697) (lf 136903762026697)) (lf 3391789)) (node (node (lf 46731190509573) (lf 13422477384) (lf 46731190509573) (lf 46731190509573)) (node (lf 12685107373) (lf 1130496975696117792) (lf 12685107373) (lf 12685107373)) (node (lf 1099008066820260036) (lf 122058140074022) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3178857)) (node (node (lf 10805813397) (lf 9150593966940080570422) (lf 10805813397) (lf 10805813397)) (node (lf 1026937276696404162) (lf 16443179112) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 811091) (lf 999917877283455038) (lf 811091) (lf 811091)) (lf 704523)) (node (node (lf 125905692565637) (lf 1035944469373567060) (lf 125905692565637) (lf 125905692565637)) (node (lf 182523896823820) (lf 999890385868472328) (lf 182523896823820) (lf 182523896823820)) (lf 1810621) (lf 119857237147676)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035922479140667432) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 9150621008329054142554) (lf 26940786663461) (lf 26940786663461)) (node (lf 5839167571) (lf 7969885227341442498568) (lf 5839167571) (lf 5839167571)) (lf 3178765)) (node (node (lf 94567664820356) (lf 116559775957036) (lf 94567664820356) (lf 94567664820356)) (node (lf 12550856883) (lf 1103472078591655956) (lf 12550856883) (lf 12550856883)) (node (lf 14832853205) (lf 738678306798600224) (lf 14832853205) (lf 14832853205)) (lf 3522881)) (node (node (lf 10805764245) (lf 123159932829786) (lf 10805764245) (lf 10805764245)) (node (lf 1581121) (lf 134701180911652) (lf 1581121) (lf 1581121)) (node (lf 1108016365720846534) (lf 8781505956480817807402) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3539321)) (node (node (lf 12819095703) (lf 9150593969139103825978) (lf 12819095703) (lf 12819095703)) (node (lf 1035937878814244998) (lf 138003609075782) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 991349) (lf 118754235842640) (lf 991349) (lf 991349)) (lf 1026922976333217803))) (node (node (node (lf 4630585349) (lf 1008906378532012072) (lf 4630585349) (lf 4630585349)) (node (lf 12483657899) (lf 1130493675550572552) (lf 12483657899) (lf 12483657899)) (node (lf 121510599237829) (lf 7305658327697637818380) (lf 121510599237829) (lf 121510599237829)) (lf 3162391)) (node (node (lf 3288473613) (lf 109963377180726) (lf 3288473613) (lf 3288473613)) (node (lf 135802505339063) (lf 1103469879702585366) (lf 135802505339063) (lf 135802505339063)) (node (lf 193520556769360) (lf 122056528953376) (lf 193520556769360) (lf 193520556769360)) (lf 3473749)) (node (node (lf 14563942537) (lf 7822257256844736544822) (lf 14563942537) (lf 14563942537)) (node (lf 869298094524989600) (lf 1130534359494672422) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 13282196222757368004680) (lf 104465953521726) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3539327)) (node (node (lf 123705863938193) (lf 8265123235300205346880) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535120437257) (lf 134705074339928) (lf 44535120437257) (lf 44535120437257)) (lf 7986667575) (lf 1026937269984591883))) (node (node (node (lf 7231862348606289805445) (lf 1116998268757737512) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915728511141) (lf 137997836746760) (lf 103915728511141) (lf 103915728511141)) (node (lf 48934106603593) (lf 999917873928011788) (lf 48934106603593) (lf 48934106603593)) (lf 3195173)) (node (node (lf 1543675923) (lf 12483117114) (lf 1543675923) (lf 1543675923)) (node (lf 16711622839) (lf 1130514567211335702) (lf 16711622839) (lf 16711622839)) (node (lf 15369789635) (lf 999910178957115428) (lf 15369789635) (lf 15369789635)) (lf 3490145)) (node (node (lf 14698373267) (lf 8412616117599299239990) (lf 14698373267) (lf 14698373267)) (node (lf 4899512387) (lf 134702926594110) (lf 4899512387) (lf 4899512387)) (node (lf 16040902862) (lf 14899675216) (lf 16040902862) (lf 16040902862)) (lf 126452897726504)) (node (node (lf 15235063971) (lf 8412697192288196706376) (lf 15235063971) (lf 15235063971)) (node (lf 118760746287240) (lf 675614717875765256) (lf 118760746287240) (lf 118760746287240)) (lf 136905573990584) (lf 125351439925259))) (node (node (node (lf 9731907717) (lf 7114244136) (lf 9731907717) (lf 9731907717)) (node (lf 4228243499) (lf 1103489670241091596) (lf 4228243499) (lf 4228243499)) (node (lf 15101272265) (lf 6125039690877872898070) (lf 15101272265) (lf 15101272265)) (lf 3309873)) (node (node (lf 117108525670547) (lf 126457259802696) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992669) (lf 1130507970812559392) (lf 12684992669) (lf 12684992669)) (node (lf 1099008066820014244) (lf 999903582021468198) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3391851)) (node (node (lf 14832345237) (lf 7379562422871689527354) (lf 14832345237) (lf 14832345237)) (node (lf 1026937276495052932) (lf 138001460625470) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2056437) (lf 7969885260326791331908) (lf 2056437) (lf 2056437)) (lf 15436144742)) (node (node (lf 1026915284114751620) (lf 8412724220483030745172) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465223) (lf 855785093397463048) (lf 5436465223) (lf 5436465223)) (lf 25636552766) (lf 10469851164)))) (node (node (node (node (lf 1597573) (lf 14227767336) (lf 1597573) (lf 1597573)) (node (lf 57727649128487) (lf 9150621011627589025888) (lf 57727649128487) (lf 57727649128487)) (node (lf 14698586323) (lf 972852292208951304) (lf 14698586323) (lf 14698586323)) (lf 3293453)) (node (node (lf 385055) (lf 125355869110316) (lf 385055) (lf 385055)) (node (lf 12550824083) (lf 1103486372243030036) (lf 12550824083) (lf 12550824083)) (node (lf 14832803997) (lf 7305676353091263610912) (lf 14832803997) (lf 14832803997)) (lf 3260743)) (node (node (lf 12416458903) (lf 136354072559706) (lf 12416458903) (lf 12416458903)) (node (lf 1441187619047604256) (lf 134701181108260) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1108016365720617126) (lf 101166881570864) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3391869)) (node (node (lf 53330676293661) (lf 8412616123096857378880) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535120453701) (lf 138002265931850) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007269) (lf 130856782774376) (lf 2007269) (lf 2007269)) (lf 105560230330375))) (node (node (node (lf 4630683653) (lf 1116992771199516712) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 1130496974085505032) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002018649834406036) (lf 828759097855049740) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3293463)) (node (node (lf 5435957257) (lf 123157516910646) (lf 5435957257) (lf 5435957257)) (node (lf 105015642841255) (lf 1103473178237517846) (lf 105015642841255) (lf 105015642841255)) (node (lf 123710025212065) (lf 828755800930730020) (lf 123710025212065) (lf 123710025212065)) (lf 3424599)) (node (node (lf 972865490509791368) (lf 8412553067204515938358) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 5033746499) (lf 1103489672254357546) (lf 5033746499) (lf 5033746499)) (node (lf 58830516477995) (lf 972885284000301124) (lf 58830516477995) (lf 58830516477995)) (lf 954848888546885643)) (node (node (lf 15101075617) (lf 9150593972437638709312) (lf 15101075617) (lf 15101075617)) (node (lf 57730333810761) (lf 138004683014254) (lf 57730333810761) (lf 57730333810761)) (lf 136356019617974) (lf 123154362794070))) (node (node (node (lf 319495) (lf 1026930672914726952) (lf 319495) (lf 319495)) (node (lf 130303739076749) (lf 138003608567816) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526426882121) (lf 999889287162134548) (lf 66526426882121) (lf 66526426882121)) (lf 3211559)) (node (node (lf 12013707411) (lf 12885606464) (lf 12013707411) (lf 12013707411)) (node (lf 1414164371814629418) (lf 134705073799190) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1876069) (lf 828755801064947750) (lf 1876069) (lf 1876069)) (lf 3424613)) (node (node (lf 119859250954386) (lf 8412670160794827784246) (lf 119859250954386) (lf 119859250954386)) (node (lf 6778691653) (lf 134703731900490) (lf 6778691653) (lf 6778691653)) (node (lf 15973843120) (lf 14899675240) (lf 15973843120) (lf 15973843120)) (lf 12482723851)) (node (node (lf 12013887651) (lf 1008916274808094792) (lf 12013887651) (lf 12013887651)) (node (lf 14631420107) (lf 720650714149552136) (lf 14631420107) (lf 14631420107)) (lf 2056429) (lf 1035913683047612444))) (node (node (node (lf 106507) (lf 1026943867054456872) (lf 106507) (lf 106507)) (node (lf 7449600047) (lf 1130514566540247052) (lf 7449600047) (lf 7449600047)) (node (lf 1794139) (lf 101165136740374) (lf 1794139) (lf 1794139)) (lf 3391803)) (node (node (lf 117108525670533) (lf 119860995244116) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362592303) (lf 1130514567882424352) (lf 4362592303) (lf 4362592303)) (node (lf 57731273252903) (lf 91266445082662) (lf 57731273252903) (lf 57731273252903)) (lf 3285391)) (node (node (lf 8117414157133615890572) (lf 8265006138411358617658) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 56629748359235) (lf 1130534361105285182) (lf 56629748359235) (lf 56629748359235)) (node (lf 2056439) (lf 972885278631592004) (lf 2056439) (lf 2056439)) (lf 16644104312)) (node (node (lf 56628540153895) (lf 9150611997831264501844) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731143) (lf 972878683709308936) (lf 7449731143) (lf 7449731143)) (lf 3260675) (lf 8412535038512355262492))))))
set_option maxRecDepth 524288 in
private def p24762 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1406b8b5502be2acc14881631d1e08f40458a8c842b06542ec8bbf174e37745cb83f7176104167548663031206540c98181015a02a402d85d905422cd45be8b091ca602ec5a5808104ee2a5458e803503922bc472b806d0c161c6434d85f9177e2e9c6ee83e3172e00ac19c8343042a005c5c484f9020a0e941c44bbf815a0fec1fe8b97177e38e6289855695e306541508663166a2a5458e822717790a2618c8288952b02a47144663832a07e4570818900d6198c54a80bb1cf22bc254ac663032a2a5410e8b54952b3b6c0c08ed704f6199602d8a950d9e19941018011000e38e2331cedb032a060402d85db1dc23b5c13d8663152a1b3c3328e33040639a45a54a9580b6184c31f8e608cc73b8476b827b1db606240c0805b017602cc5368e8f1da62a5457780d70cc638ca770c221032a2ef276fc5d90bb60bec49d4ed98302016c2ec85db020e068406a8ed89db73b6c7544edd847a0a42754c1f91d513b6e1528ed69db3058c0af4ed783263a7276ac5db1d21392600b80a11c9217f2351c68b0d453b4e2ed8255046d3b460e981f09d9f17642ed810701aa057a348c69106453b3602d80b3011601bc307861a9d97106c2414ec581a23b12764c5db1d8f064c1884ec583123864010802703f2162c2bf8e471d8a0b42117c081045d3b160578ec3041d3a7e2cb8e9e9d8715547124ec19c3203740bf4ebf850a0c8a75ec161031205fa75dc2fb06353ae611d82689d6f15b42fb467f8e5e1c8433f4eb580b602ec0c181a1020e3ace72e86509d6317842ec84cd094d3abe0658259052119a606582590cd11a4638886909d5b177438787210e3d3a8e00d804302fe057a74bc8c51d460c0c74b4eab8bc604a409783329d5306545704ea7894e2b826f4cde909713a960d984cc9d47176c46b4ea19d3a386274bc5db1d2e235a395c72b0e193a5e74b88c49d3f16942e34e9d832a2df274dc5d90bb605840ae85e30bc2009c00d80dd03e209640bf4e998e5e1b1639086c49d2f380c39787210cfe3a32388c7130e212b3e0fc8ace8d671c843594e958b5e17da749c5db046d3a460c9831483f306440fc4e8f8bb2176c06e817502bd3a3614a830305c11cae396872b1c1d3a2e1408e898bbe158a316c0c70c593a1e06e8e3c9d0b176c18a82d306213a0e57f818315ad3a060c08aef030607e456246678e32199a73fc0bd016e289a307c70b0c1d39de02f821d1ced39f606280a08cfb1cb433e4e7b8bb20f7a73cc0c1017a28ca73bc03300d939d638d86189b7315cc2ee8db90e0939ce30485f69ce3165c733c6091c1d19a602680928cbf020402f81cb1cce08c432f871b0cd139962038e648c5b010c04946058d460284302862c9cdf189c0504e6d81420e1c3138e6b8e161a72734c1c50475399e0e582049ccb17642584e63804e08ea730c06d000a041a72fc6770141180630080a09cbb1c2c31d46778c761c2c31346018c0218a2301c6030ced396e2a888a09cb31c6431b4e5780ba00d405d806d1c5f0284717860a9cab019c159820c9ca7176c71bc1d90475198e33186018c0218f4083465d9c6e1972728c1711c81393e38c865c9c9b178c2ef85db04ce09ac0e9823a9c971c6434d4e498e361892723c18d0bb60ca418845fb8bf6391632681a29c8706840508e2f0c9939062ed85d902b938fe05282909c7b064c70c4e3b8c7a1bfc3314e39820e01b431b8e378e32182a318c71b0c6138d630186649c631cbc37bc7210ded18ae33280a10c0618aa0fcc5db0bb238c20f9c1f3003a07e2719c1cb040538c607181609c5f1c643114b9b973637745d54e2d814a0c52715c0671c5307441064e279b521712712c5df0ab5388e0348341072d388600f8e1f805607c270ec5ad1c3717d4304c72b0c121c7638e85dc9c33176c2ec81609b5b16946d64e178bb6155c33dc0ad0621181e303867a83bb076c0ee85929c2b167416c85d09c2711cc2ce82d90ba538462ce846f0b9d383e2d285f69c1b0a0418d4e0b8b7638262ce82d70ba1381e2d98383089937ee2dd859d05ae174a25dc5dd097637ec38f4e059ba200b2701c5b10bed380623d8df29bff17ac2ad4dfd896e1acc6fdc7210da517262cb85c88e0f1c1c2b946b58e261ad26fcc3270ac137de35886c38e5a1b0a6fac0d1052137ce2ce85ce9be306e42664def889a1ac435dc72d0d7537b614780ae9bd712dc6f4c7110e261b526f3c59f09de17ac21e4de58b620bf41554de38b36115c20b842c9bc3006c01483709bbf074c11a4ddd88020d241f14ddb9bb6307c1d48c169bb70e4c61183ad182919d6143865d0e3219d21c9c3bf074e306a004c06907250006004800500020fdc1d38449070a042434f8dd98dfe18f26ebc0ab005937562cc84e91ba7177436f87130e4537460ea81d70b25373e0348401072537362ad8dcb881602ba62ecc7318ba112463645d58b7217526e4c0290201371e05180a90385175e23a85d69b8b16742eb4dc380c6033c03e44ab8bc21332253c4ab015a129a6e0c5dd06361c7c390868e9b7f0bdc2f84dbd87b612046ddc5dd0d8636e6396871c9b6f165c2e384e51b6b1c3c36ec7210db936ce1248db18bba19c438187249b5f0f6c2434dad8b8e36ae2fa8da98e1a369e396872a9b4b03ac0ad45ab8b2e16ac2e44da38842108c0164da1883612022e2c5970b89) (q (ReplayFast.packedGroup 6 0x17404185d90bb6297c0ca8e6502c23a6c52780d501ba28dc19f8a2b039200f400b4215800a28cc0c280831ca6019c2ec85db1c7239b427c8557041e02b40138160802317642ed80110312058401382150bb608ea10ac01103f2162c2bf82d1000a2d0c75a85d90bb606240b080d51c8203447288e9703f208540d882a706a619845598b4517562b5c5cf8a7f0102061c08383f90172397a1a9c5d90bb605840108e97015e102c5598ba6854f22a456542a3800a291210ac32f026a252c00283db14a500460088b75000a29242f185e10bb2176c10a8ed30476009c0af817f025e2d6210ac08315ee2b3c0c18b2903f219842c5857f05a23a5c5a18b3d0a7e2ddc5da83f50142189c385863b16b2060c0028a49144604bc09d8aa116f6035c083810905460a9c2238db8802307e42c5857f05a228ec74b85e30bc217642ed821503f2162c2bf82d100222a542f18353066622aa49dc0dd0059173e02285ce91572bbc74b45cf8bc617842ec85db1d450d4e51d813b025e15fc1a98ac5019e24ea1a9c5e30bc205fc720819503023a5c0fc85e30bc217642ed8a6d02fe057c06a8ba70cc2020c5738b390142189c385863b020e0a94590853d166d00460fc858b0afe0b4451d8e970bc617842ec85db00220856769823b004e057c0bf8eab025e2bba008c1f90b1615fc1688a3b019e018c3308e970bc6161c2ef858916860044040821503c6173c1998291129609a47478043028201f41e68a8507960d4c4be8e611bae0fcc06a88ab1152041c31e86ff0c5202841ed8bbc91530a9459345cf947615dc2bf813b1152173c16d48a9947604ec09781f90cc20c5c4548b2f1d062bfc5de8ad7173e2aac5d182a501ae12d47598106915328ec06788a91277010c77348ab810219845608adb15722af45728ad50396030c10d84ff0c5522a62f08a3b025e00440fc8e970bc6177c134817f1c820654454822d07b624ea454c5d90bb60f6c4558303115108560fc858b0afe0b4474b85e3042a0ccc577cab316c1085651d857f02760854562cdf305b5198602e805f158108560238dc30aee161c2ef8e9b015a39841e4828b09de07ca008c1f9168a2c845778e81158a2d1c041805f054a0fd406180a10c4e1c2c31d8661020e017c06a80111c320824056821494773a5c0fc80050bb628ec5298a33145e09ec0c282a51dda299429e8a3f0476009c70c8eef832a297a776c08300be00142ed8a5716fa0fd405086270e1619847768209038a072c11d8a3e9ddb001427c85570812298c27f8a4e9dd7062c0574ee980560dda76cc1d103e92c0e05280a709612a162ec8477094d29b65428b03017229b2542c0c3016a2a125c8c3fb172139b60028a3f16fa295c5278a6304ee0fd4030833f075239b271cc4091c713b56031804700f93b2620385209cfb0fd473e4eb5949204d45ac4e8b88ee133259ac41b1b7924ee2ec85db12762cd41528ae09cc7001452f4bbd973e030c57f4bb596ee030c57b4b7d800a28cc0618a5696872d0c13b827516512d0e7318b3c95670f6c4a540059d162d0c5598b7d1c4a00140338e410bb60c442f1831505660cdc0da80af08162d525becab3000a176c18a82a106220c5c7238b7d1db217642ed800502c20354720816303f22b8475a8b0896ff3b2476a832705992d0e7448ab3000a162c2bf85db06220c5419381f905992ce61fe83f517692cb611e828695cf2d0c5734ab3965a3a22082c10515662ce25bec5e30bc217642ed8eec965b2cb47124b438a7a2b12596c0050bc617842ec85db16fa00142f185e10bb2176c7768b2d177a3ba2596c40b12fa10241f980ab1dd6001402d85d90bb62d0c040827703f205840508ad501aa189c385863b020e2dfc1528b2c977b102c2028ba7177a394c205897d07e602ac77580050bb2176c0b08027041e13e47728604977b102c2028ba7081625f41f980050bb2176c0b0802704762ef413b8e6384f62c825deceeb177a18125bece4102c2008406e8e6308162df2776ce4102c2008406e8e639cc602ba775c005017602cc05f8b031ca22a125bfc00500b617642ed81f902c22b5401380d516fe041a731c0cb01a205fa5a1c0050bb2176c5a18b8d9cc605824bec18703f22b82302c05b01061814734494b92fa252a58ec3f307ee0fe41fa8b8d1c722c72774c40b17613ace75981a49dcf0a2c04b4ee584ee2d2a6d6c5971b5938ce13a8e329dc71aa4209400780b6028431187190c1601c4003862a9dc30a340574bbd977a13fc59a4677814219dc0844edf81963b5a76dc5d907c53b662058e249daf019c0574e618b0e15fc7304665854a19925c8c3f517213aa620584b09cf7183c3354e6987ea016c19f83ab070d2e6e5cd80a09cc314742ab4b9b8c4e183c0384b9795ce0ff456b4b8d8bb22e6a5c4c05b02112dfe150820c963b39ec5c64af18c460282559c10504e22cf254aca9504fa09fc5944a95966e09ec5bf462b8c560812417c2fb105d2a36259841292730bf449c497d85fa3b7a4a5c5d90bb6252c181897c8d37016c10c803500d9198e1458334871302ec10e826f0cc9085627c8556800b065433180051669041613b826d16a1001672981051d5206240ca81930302029402d85d90bb62df45848b4b0176020413b82150142188c31387190e16185c326863b1db2041c18b831901aa) (ReplayFast.packedGroup 6 0xe62511c63101e125f61a0894b880e0022455c6290d4a0fba454c4b503451e7e71d82088e5b0d04004472986820dc2393c59d0be11c962f685628ceb19d410247238d323912390c34102dd1c7e01181f08e37013404a471988120d041ca426580860252130c2650bda0982389cdd309cd1c2e36085728e13022c30d860f00d91c1e1a083748e0b012c04d47038bba1a5c18e4347868e0d142c9425f809a097c04b465983d2196433547018c1217ca37fc63b0df71b5c25b42cf823a0b1e1638585059d18ae02f862a8deb014c6e4460587f61812379c1831cad0a2613882888de301fc766421583060852376c18317110e260c183888cbf09d432f46eb80a207c21c9c3c10725175e2ce85d680e3016c038406d80b601b2039c05b00e501be02d806e80eb016c03a44e78b32139a101c05f040508c60408230870f01841c3408b80fe022a1c2c06107090e2e030838a840f017c103420980be0822102c05f0409042602e810882170174085410780ba041a219c59b086510c62cd8430885f166c21745c78b2e171a2e5c5970b9510b62cd842c89d3166427444e38b32138a272c59909c91b9e38987068dbf1c4c37546bf8e261afa33cc7130cf11b6638986de8c6f1c8431b466f8e4219ba322c7210c89196638586588c671c2c31946998e322bc22fcc7190bf11a5e34c86968d0f1a6434346738d3219ca325c6990c951b5e36c86d68d971b6436546c18db21b0235cc6d90d711a9e36c86a68c931b6432446e18e061bea367c7030dd91a9638186a48d5f1c0c37045ff8e5a17fa34ec72d0de91a2e39686e68d131a2c38046718d161bca330c68b0d5d196e36786f08caf1b3c32d46538dfe194a2fec71b0bf918f638d86568bbb1ca42ee463b8e4e177231bc71f0bb918a639285dc8c4f1c8c2ee45738e1215ca2ffc7050ae5005e2ff80168bfb17f400b45f98bf2005a312c05f1c65188e2dc8e108bab16742ea44f18b3e13c2106c067041908460338210841f019c107421380ce084a21fc5a1087d124e2ec8492872b01a41ca411580ca0452277c59f09dd13de2cf84f689e7167c27944f58b3e13d2222c5a1088911062d08440887b168421e44438b42110a03ec06300f917462ce85d08ba716742e942eb8bb60baa1cbc069072d0e66034839881430f6405046198b7237ca2fdc3491b9d173e0238dc28b13001452d4577800a294a29fc005149d0ff60028a48873700145314353847a07c219cc7030ce10a9e05e8e7683f3085c143416f80d20e6a082c6cf0d110286008858b0afe07e45bf401181422d8400880a10b1615fc0fc82cb1d2e178c1988ab316b102860088005014204d45298a4901060624720816f02c639440fc8005148228bc73f8a27145609c402e81870072041404586190e36189473e8a56820b001411e82411d2628fa050c00506720284524813b16f63a745678af700222d445ba818300ba394c08283531c81028600280a114a604ec7588ba68143004419c8e53020a0ff4097813b054e14fc0ca8bbf1612061c5aa80c10632017404185d90bb602840af81631c85028602e808300ce009c06a820d0542041c31e86ff0c5202840608b548a7f00442f18e53020a0ff42f08e4102fe031c2bb853f1d622c222bbc06707e602ba29fce4102c600447298105054e061c02e80830a7e030418c8e428a7f00447588b54854f020c0088e53020a178c19a81f915722b1c18c853f054e0fec5cb8e3915a914fe72980610f3e2b5471c8ae687fb07e40028a411cf228bc519818706323bbc00281f9145e017404185d91c82058c0d086530dfe18a405083f30962297a19cc01103f2001419c8acf14922dd45a8813b07fa3a7472043fd96f62bdc594826f030619841a9c16316ee03040418e7d096a17ec311433983f2198400880050672294c5978b531d062bfc56b812f054a030418c8aab042a04ec31b8ba30e3219340d284b5173d0ce600881f90b1615fc16885e3066a252c1ed8e96854f07e455c8ac7030a030418c80a10c461c6432681a102c62b840ca8e40842b035c08340118022019c2ec85db042a06240b080271d8a083210ac011042a2dd45ac8acf000a29242e78067019e04bc55080d702762dec03e839d15ee060c5bb8bb507ea12d4153820d004e3a82153c05d0542041c31b87191dc50856008806703f2162c2bf8215059608340138e19032a2db210ac01100ce0a9c10680271c323a5c10a801d014a04ec097802b1c5238942f085890aee10fc033807d0b0e177c71c83cf09e20dda10ac0111ca600145298a3f042a14f453242a78022394c0fc82a1054e04bc19c8e83168a2b5c555827700ba035c083863d0dfe18a40fc8ad700ba394c5a280811d062ef45cf8b1d01410ce62ef855b054e173c0088067019e04ec2f084cd05a604bc03e839d0542176471c83cf094e25f419c85d90022129c7298ee4867317642f084cd03f2162471c84a71722020c2bb843f0b0e177c1fe8eaf09e214fc056855709f20d4c02e8377067218ec385862701422c242ec84a701862ec231dc05d0d3a18ec1c3810701ae2a9a29fc5d90bb60584223c02906ed0ff60fc85e30bc205fc536835300ba397c76743538bb217842668ea6854f00440028a53042a29940028e53147e0ff413b81f9145e0174519818501062df405086250e3617f400281f9145e))) (q (ReplayFast.packedGroup 6 0x19c3d387a1096a1e446738cfb0952326a3c8c0ab0152019c03287a3089231ec63e8c77095312a40958b7c8ee701a40338063074e0f045f547578eae1e9c22b87be8eaf115423087a28da31d3c368474b85f20b42368c77305b21b443ab80671a020194647876d0eee1dcc05482d70f1a1d2c15283131add1e361108d9c8eaf1b443b6878d0ead1e3e3c586190f711d5e03280691912019c63e8777192213fc11086190ead1e363b982d900ce01a43b6844919f61b443bb877301520b5c3c6874b054a0c4c6b3478d80ce01a467d82211b151dde034806500c630945ea844918311dce368874f00ca01a40338d5b1a92320467784491be616e42dd87c30f1e07fc3a8474f815602a425746d58daa341467d84fb1a0d1b5636a8d8b09fa363236ac4ff0a06367a368c45300d2019c23d84731e6a173416b874f0daa1b443bb851f0ee6153c3df85b10f191dce2db806900ce147c2a787730f1b1bec2f946d180d2019c3c8878f0f2616bc28f84b70a9e379c36846d589f21b540ff878c9e6b02a405584af1e6a114c2e885a30b723cdc79c83830eed3ce623d87649e6f02a405584af00ce1efc3e184b70da2369c2f9850309f6341279ac0691a913cce2fb86fb8df61cd2798c2fd1c063cbe18d8f2d8d2e1cda795c5f1093e0dc2793c06900ce0ec41108cf8997709441484be580ce018c7938f2b197608845f24f2b80ce018c10d822717d93c9e0338063184633fc10c8cd897e3087410c8cc08f7307fc3d446d580ce018c79387a90f9e1ee43e18793082e16dc25b86d30daa1acc35f842d089a0e8c1d28bf09e4f1db479587a70f423c9c25b4f2b80d2019c296838319f93c9e20b86d50d7e381c3b2478d8f161e443c78f270f191d5603480671e511d3e03480670ea61d443a6874f082e12dc36986d50d661afc6f18e0706ba1d5c3aa8f2989aa1472793c4171c0e12dc35d86d09da717a47694f25803e00940158da308810e5620483949e47029c2ab4f2186860f8a246c48d02c11a260ee820c841309d4104466d83b208d22a9c0c700f908c6118866d0d12154a78fc40506a20f7278ec6290dc2150278dc6e10d9138ce1768e329e3306fc09f4f178bb60bb42f84f1589a2138a789c49d09913c461ad852f09c53c3e2a08e310be53c3626a84ee87db149426784e307da1a9c3714b9189e213bc02a8b909e17022431486a507e13c261b1836b0059111e00d84469e0f079c142824e9e0b0bf418e4f0388da2df2780c04f01353bfe23985d294b7296c0384efd9a2631241208d229df733ac1f28ce49df31aec2274c3b848a30ea77bc1e709d13bd62dc85d09cf339e425c4ef388f2174a778c1bf028115ce2b98eef8d7210b2776c3db1b413bae2318ae69dcf17743438e8c9dcb11a421e4ee387b6151a769cab904d13b3e31486af09c5150e370854295ef2bdc2a14ecd860639c2762c1b106652dfe5bf842c9d6b07641074eb390d20d6c42c4e1d8aa23872758c22d0e3a19f416f41df83be07842c94eab83a2083a753c05f038e17e2751c0cb04aa025a750c19305d2056274ec5ad0be93a6e0688e97831a02ba749c0d1031e02ba747c40907313a0e12881d304713a06624803918d139fe6da85c69cfb13442734e7b8b2e3ab42d542ad9d32120a154c2a90ada0ab273cc6d70c7539de05f83f50ced03a607481609cdb17f4306467780ba19da732ce7b045d39861208e5f839608ba72bc0550059394e0e48243045d394626d8e458b7a164a721c3ff09f60e1a720c19101c6045271dc5431c6b0be411582ea9c670c1c14b82ea9c530c0c2d58da90bed379e6d385f29b9f11e46e24dc9837e126c266442f882e1154217468b8d161b6a35ac41708aa3a5421786b50e61370e29885c49b73126c2f84bbf893610f25dec0dd02b12ed62c684ee9763166c5bf842e97571b6437c4ba78a92158a5d1c5490be12e7e2ce837985ee152c2f8436f86de007c1bc4b9780aa0de25c8c34306e12e266f9858109e12dfe35c863a96fb125c20f843e96f7107c2214b7785f60b8a2a2c71d0d3a15125bac5a516412db606884c5031e37325b0c55b0a9e17ca5aac6b508592d4e31486e10a8d2d462c684f109de01541a28370968f0d9c6f34b438d721c542e44b3d8b4a172259cc4d909ae00b259bc41f09252cbe17785f0835306dc0d480ae965311b42624b2188a6172258ec19d09912c2607d843e95ff11645734af78dc218a2578c28b0abd2bbe0418081159d2b9e75685c895cb01fc570c19f02d12b6e7658ad78d8e2b5638885c8959f13442a346a180be1a847358e35159739bc0068204958f006c0f8464f86820f1c00441a18342193c0454ac5809e0252560c03900ba02d455e82151cb2185a55ec16501152ae62cf81f4956700dc05e8229077a01c2555c49d02fd2a9e0c880e302b12a8623b84ca952b022c32781a2950b061c152810694ff013c04b45598ab217c2536c02901be03840b7850f8a12143c2c94a658bda156a531c25b0be1297e24f85f0869b0d341a5859294b719741024a57868e0dc2196c32d0be1294e20c84808407071c34d865d04050cae19585f0949f0f0403786150cc2104a524c0651dd5291613c8e6e9483006404a4a3f8096025251dc0cb009a096404b4a378336372a519c05506e1193e73a864e945f0b1416085929457101c0b74a27880e) (q (ReplayFast.packedGroup 6 0x24c1828c1686af028c0128019012a0dc40b18650860b01a43e3422f848a022a049c1390125041608283b7077a3612082cd75078635e2049cc17075e01a403386331946326c0498ca1020a08bc12e8259192a08640518019012a01a457d80630a7e298c24e8753082232ba117c0a30032025a082c06900ca31e406b8067193600cc1ce8059004a0064615807f01660414117861b011608f438f8c950d36071c30685fd0c620d5c0788cad08560dc2117c069185602cc0338c9b0066199a082c069185602cc0328c7901ae019c64d80330152028c010816302b20b743358ca9030e09ec1528a850cca18fc10c8105192a0c1418b8291047a09441178c9e8cd70084054815905ba028c03483271d42327c76e822f80ce01a464d81cb04ea02cc117866b0ccf183c03682211961024e1d7806900ca18cc63c80d700ce326c60b80a900420a9c137860b0cce39645428ca91446058c0498c2b1d42056464f82dd1cc1024e1d78c170c6601a4511816300ce326c15386130c0609bc10e80bd014600645968092944701a40328c7901ae019c64d82a70c1a18c4019839d01e210ac5e483591959194621580f08c67288c2088c1707860edc52083af017600cc1ce8069004a006463b80d70306068c328863301e210ac1b88d7898ef01a40328c8a9447290460b83af00ca01a464380d7017600cc1ce8025003236141de8f271aea01b41b8860d0856288a626c18301ae02ec019860d0c2218c432980f1034610ac2598c769483305c1d780bb0152028c034806700ca008400c816302ca290467c8c87189a060c0498159047a0b74685866904aa335468c869b038e09d47324d0b804202a40ac82dd00ca01a4643806719f2349c68582a7043a19943058d650cce3a8472f8d1894830ebc0b18c17078605940348a41189d342e034802104de09ec13a8d251d42342a635c0a90146008400c817918d6024a38fc0190e3d3cde051832b0521305e0318069182a3cdc1c98c169e6f3cdc236839d004a00641b88d9e9e73160c21f4f3780d2018c05580a9095e30626fdc4a90fa9367e03480631b3e303460a83b51835367e67d8c13073e308a67dc3a91e6d0e26152838898df15247864a6381460cac531829098db05c404a4bcb85e2056a2ffc025003210dc1b845778b52172228fc06900c634ec6ed851f074e308a28fc06900c6376c61343af873a17fc2bb8c6d19f60eac1d283af0a3e2f2c6bd451f98da33ec1d783ab0bfe147c2bb8c6f1aa936360e5862a9a770ebc1d883ab1b2d33ee2ff851f0aee31b41ce80691a760eec1e08d7519f6351269dc069073a351c6c083b719f635da101c219040531b62bb851f0bfe0e74034806318da34ec60b8c15076633ec6064d3b98da018c1ce8d3b183e0e7c67d8c109a7731b4031839d074e0e846078cfb979631be09584cc98db01a40318bfb17fe0e9c5fe4c6b85de05625e7c025003216842cf83749797009400c843b06e115de2ff851f17962f3c635813308da0e7c0318bf9073a2f22050c0a10aed31ae2ff8bcb00c6367a5e7cbcb179e17fa5e5c5ff17960edc1aa8069026636325e5c51f0bfe0e74034813308da34ec5e4c02500320dc228fc5ff1792147c5e584a900c631ac0998c0307462fe2635c39d19f52f2e254839d00d204cc67d8dfa8e9f0864664451f9792147c1d8874e8a3f147c05580a90f7e12bc3bb4bc998d617fc5e58bc900d204cc6fd4c6b8bfe2f2c5e7c06900c604cc5fd4bcb80d2018c5e78bcb182d2f3e5e48069179635dc1db8d809793147c25487d5179217fa5e5c51f09522f2c3ea4bc997922f2e22f87be97930e74012801906e210e40348063182e1f1e3e383c1078636223e3cd81078a36122ffc06900c617fc5e48c6b078631ba219c70f0d6610ca2ffc7c7075631b20e7c46d06e107360e781cd0bfd1f1e0318bcf1795147e03184b30822147c3e38bca80171a7c7358dd91cde002c08447c789661f1a79bc3a3181d3cd626a84f08f8f147c20884a900c63cd43e38c1e9e6b018c2088d9f82662ff2638c4cf09c51d3e1d7874f1b39147e28f8d9f082201a46388f35078a04cc6c04f3589521f1c03481331b1131c61d783b10a3e367c20881331b2d147e208851f18db0ec4638451f815602a403484af18d9146e28f85810a35367e2088c671b3e04b42088d5509521f1a6cfc06500c605141ce84a908fa10e46cf4dfb9a760ef41d28d4a9a7734ec1d88d429b3f01a42088d8d9a8a341e1d28d3c99f710e423e4c8981e210ac23e4a4181462902640c59f174531f62d285f28f8f119c22d87c698ef12a423e4bd7815600941ee4bd58f262fea5e8c06900c62fec1d48c02979f01a40318bcf07522f223e1c06900ca018c5eb83a917a11b46148856289531b44254878d8e9e1e32254cf3909511ee62a484ee8f43105c703479387560edc69d47918c16392c1c2478f8b760b542e8478d80d2018c3b98d8b078630623b9c3ab075230a23abc54d0be112a63a784a88ea3105c21644a989521b44034806700c630946808d8707561e3403480630ead12a6034806309521d4c3a8845b0eaf0f543a644a99bf601a403183d509521b440348063004a00643ab878f074e0f041d9837318191d5e034806307261e2c0ff87a90b721d52254c4a900d2018c1ea8756895301a403183d50da21dcc05580a900d2) (ReplayFast.packedGroup 6 0x3bae2cd8bec9da70794042826883fb3b4c0fe4ee587ba3b76202855a9da7158c12884f11e3e156a74fc5a51dd53a161a18dd707b9399624a8b2e87db10441f641fd83fa397e14585628efb24ac3be892896ab114c26241fd8456053c17785db07b231540fe8727092a2d5266ac35f0ea12d562cd8b55124a1fdc4748913033e115473c4b558b36305c4728921121e115474241fd87b208ac62a8e611cbe07f424a8b2f0aea15e42cd8b551256244c66a841706be2dfa5aac59b182e15142a785510a2e24a2505c5db052e39420fec3d90456053c62a8a0b11ca237c474835f159e105c0fe8b549417397c7328a0b1d3d3ab629887d89417166c5058e849d3f24ac298882a9d0b305c3f989211cdb067c73c4e659cbe166c5058be49cc30d2420083dc9417118c22c8a0b182e281a72fc92d18a624ca714c3cf00920f52713c297061a0baa6fbc59f165d376e26884e59ba613926ddc4d11e39367e62987749ac314d429488869aa3067c65a4d3b8b422cbe2ed8b2e9a5316bc7394d27815a0c4a49dc43d087e0d0c49d4d198686346256ac5a515a9349637c86d91e293466239843c9a17165c2cc892c8f5b00143d6479b800a1e6a3d5c0050f552f162d48bc499f702b467d49ed88ba27b23d7c5b105fa17d20d3c1a7015d15a635c86e2890f1ebc2b385690a8e3c6c24347af8e3a2d4c36187ae99ff0d441a184ee83c307840e984f099f708ec01583e295af16942318ad714a518d631a873099f30644071815a99b30bf44624cd588b2244a659ccb3143115be2b78b52996736ec5294cb18b72145a657c8db05fa22da656c47b079d271e22e8467138d3136216844d073e12da215cc4d08ae24321c9c42b072532a620c8a531bee10b2651c01f03e932862ba85f0993f10142af472b8e56172264ac35d1bc5323623a84c4991707bc27a4c898b2e166c4844c87831202ba63cc6370e1e3a7a1a9c4ff06a531de16982c68ecb00143b246f78d661bdc216856f0a8d31ae0a083cd02793156481890718a7166460b4167833e059a626c46108aa23ba615c18903852d565aa86f8983b0c0c746867f0be92c1e5db84b5160d305e2688b5297db16945734be59d5a172a5eec5a915cd2f4e0cf870897a3118c22a8914979f0b6c5b44bc988c2118c47d4bc588ba2b9a596c5b11c512a5605a8a9486ff02fc1bf41cf8182073a57dc5e51da50fb61ad83ec94db10245364605817e1812565c3b119f52af601c8abc8513030414446f180621bc2542c49b1dc908be0ca822e94c70bf47014a4183360c4a10ac05d0429288e2ec85db02be00a40ae80ad07c6064c00847cb8152018c2ec80ab0962398a1d7c195075d154e02185528f8f007411a47c389a6151a3d7c56f090d1a6e2f5869a8f1b101c057477d89a62d4a3b8c4070c9d1c7e07d84428e13177432581688ddb020c3e28da10f951a6e23484c48cd706e47894667852e0b22332c5af0be5195e56b8da08c7f020c2a4877d0eea2bbc37e86cb0c7e19463b88da10edd18fe2f5877d0a921dd457786fd0d4e020c03f83ef06b61d9c1af876b06aa1be4388841f087a114c23787810aee1dba104c027003607d20e5c1cb041118be02881008bff0d7c73e453f893610fa28fc0d1099512b61d58104891b16f426a8516885710ac6ed43938856308c1c98c26885734ec3e342a780620a9a1d7c0eb09190e0603180c71b950dfe1e084b508250996063826486fb06545de43798b260d1c1abc4dd00590d4e2d28e270be50a9e0598708845f100c24784ac840b152c1484201893a0de20fec1fd135611644df41fd88aa11744d641fb81261ed422e87ae8127118c22c87be800b01940318005012607ec5e980050f8507ee03283ab076232320e7c165045d03c620c842c814717cc6d485c8800b147c0fd839d004a00640e783af012614fc28f800503f62f5c3c6839d004a00641b9813901ae0e74033806300b2009400c80a300fe00e460e8bed17ba0fec19f818302ca02d41b8842b08da11cc07881fd0c5e39642fc82010429028e1028063178a0e742ff8bcf0146006404b8c6b0ead097e0f884f4840b02a4742801083fb035c34c862f191107ee0028d9e83430594045c0b50341001604983b107560ebc28f853f0272019c31f865706fe022c67f800507620eac1d2803301ae0e746be8be506ae3362002c05903f60e741d283ab0ca20ec400280a304be34a412c8f3683f7060c05d80d7054e0874137860b0c1e396472786ed07060e04565408b87560ec41028c5507620eac0338cff02ca01fc05d8033073a016400c80230cca01b40fd86391cea0d4c04541fb830602ec01980d7042a1bb40fe81fb06fa0e04724420581760ec41d5803301ae019c02c866719fe081466c4667875602ac05484af18a519960b28c4c840b01fc102437f87560ec46594205838e081434d837d1cd90d5e0e38356840b071c10c807f01661a6c3058e591c9e3a9c084837f013e081232bc51f073a17fc04983a507560ec46be4651979e2e1231fc46d07620eac1d2839d179235f228fc51f012518d63888e9e8c67160c6f944bd864612f436b86948c6316242f8461b854617c229fc53f00c62f445fe43578146009400c8373012e0d5c26f823d0c6a195c0f5453f81260ec41d58d58860b35846a8853d1a21024e60b80690126352c1e18d448127)))) (q (q (ReplayFast.packedGroup 6 0xf842028351068632c45788cad1431122e2a8848b1c623a7250cc903120a286429288ec95e315242ad4ad78b3a176c14b85bb0b252866481890511da122c1ad8d248a8b021c50c8a210a892b3e3e38904944315241ef83e1080a2bc412f465785a6199a2a2ca1907da021c6ee83d907be101450e88ff1212240c2d285450fd619ac480865711f928762a58af09433021c1ef80a7080a28562ad89df840a1582455ce7f1e29195e22e86568b970d6c2e547c7891638c46db477d9e2a3bbc37143e38a920f8a37cc54b0ab519666e98f1487db021c3e383df07c217ac1f684c9015a00a40d9815a87db1f1c04383df07c215241a18351080a37741ec865919620fb46568a1887db021c3e383e106a20f7c2028ddd0cb232c42a5802b046a15241a185ed07b232b46cd877d07da1be477288f687db245c48d83ed11e11f8e0d8817e8cb3021c3e383e1068615246ee83d91156285420c87e3144228741af8f1d16fe19644ef48ab87b2021c3e385ed0a9615244558acf1ca62292567ce53159e226a455c8ab125928664958925125e0fb447c4a158b36286474f8a148fc7166c56b8cb28df310642cd84d30aa216b42458dc30df21cbc37387e30be938563978db68efb366c3be86db06be3c523bec6c30d3a1df26cdc92111ea24a420885511b35370e3628a529b6f15442d685f297af10645bf4acf883213442d2859b14a61b1c36486cb0dce1b8439a8293159e38d47074b2183ce36da455c91915ae24823f1c2f905260baa3e3c0871dba0f7a3bec48b14a6246a1f1c25f0efa0f8a0fec54f0ac1021e0fe854b029e021c730854907b2225c48387eb120602242a289090a92240c2cc890707b218a46dd86a50aa20fbc482835b0c3211ec476454589a2166444b80890b4a18dc31386290e1e1b643528f1107de23b41aa83cf08a6370c40f408783fa0f640a780870fee15242a588aa892311ec6e242d5852e38cc18385bb05aa19b4164408783fa053c73085490bd60f6404384910f8e394c2a24711803a08322a2c7f30112151438882dd12591c462d8859b0c52189c352871107de0d541ac88f516420f3a2a2c59b0a891f1e729859b0a9238344944491810e07f42a483d90fc6124472988c08923021c0fe814f07b2394c2f2854b17ae055c24885490fe6022470a44918b7a176c71984910f8e077c505802c9c2b15242cd85eb0a8b151447247e39e8e021e0fe854b029e0f647a085b11cb63c3c4498087114a0b762dc8e14810f07f42a583d905ba15243f18087113d3c3e2d8859b05fa39ca72dc54b0a92227c2688e5b1e1d3d1e0fe854907b23d1c1ec81fd1e92134c2a086e10b3618a27a4c5491e9132362f58c8c9e9315447a3ce5312513d062a4854b0bca176c1ec889f11220d7c14b8f410b7a3d1c2028f1f07ba0d3c2c94f479cc2152c28d8f470cda38ca7a3c5bd1cc2152c28b835107ba3d160538f43852215827a0c54b0a92227c2688e5b1142150437c86d909c6149c40849f783ce20aa4f6c9ed13ed313636b86c10d7216bc20b8c4c9e7f16f41664f3d8d2e3afa4e8c45908ca27425bfc59b16fd1f9631387110b56053c3f24f278cda199a78ec59b08ca3c4e2978be49dcb14cc4144c9f84be327a570c4751be5092e3a8891283fb092c0fe89068cb3114c1e741fd83fa2b8412583d91206166432c4e6785021582125c14f03fa092c2cd8e6107b21f8c3fb8e6704be0f742028dd71c1a1fd2733c7f707b21fcc729c35f0b3618ec3138c170d4e1b641f782430bfd092e0fe824b07b22b844554e0d8c521b842454dd79e6a146c2468e2a993f1df41ee4c5585f239c258ec45908c6281a125c1fd04962b86772825f8056007c12f477d814e327a245c4d30aa21502125c48b049607f42ed859b07b218ec353877d05da1c9c49688a506be02241f7477d87b22b842cd86599e2636ea125c48b0495021e2cd8087182d092e3be81fd04960bb478b857d05d60be42cd8e6684970f6412582dd15c2021e1af84d10b3618ec3138dbb0d4e1b6413c83ef0bfe138c04480870392394c298865895c3166c472889f011215162ee864b15c205a458e89208497166c60b85450bba227c2a786730112092c5aac2810abd1df61ec81fd0456375c5aa8c5503fa375c5aa822b07b21df40a78e0d0fed3b4e14085628efb07f46eb8b550cda08ac73083d90efa22aa732c53110211df62cd8545182e153c28d877c9c1b166c60b814f0fe5327e1488c9e9157166c4554dd7804e08d2455c8a312560d7c04488aa96ab1f1c5aa802b04bf0d441a1825e96ab0f740f08dd68e13228c044870883fb0bbc2ed81fd09161c9a18fc19f0e0507f65aa8907029e2d543f58b5503fa397c73083d911ba32242ee831f120239942ba85790b3e240c6dd854f0aa2145c482431f8d2e067c18f82971e0a22e25aac1fd1e4e2d547068e5f11d13836177859b124a39942be82eb05f217742b186971c192d5617781fd1da61254732859f0b360f6478e8b5517d93cee2d28ae71e6f11644864f2789663b4e769859f09162cba775c55111cd0c7e3258697033e0bbc17582f915c20c7c042828104cd3b4e0fe83d91dd62494177859b1da62482775cf271dd624ca793c1fd07b23bac1778f1d8b3624b4769c63b0c520d7c35386af07de3b4c73e4eeb88c63baa789c54f0ab5172e2718db50b95) (q (ReplayFast.packedGroup 6 0x366c48f466f8cde1a3a4f4cbc91d32380a4dcc5311065245e2918531110117fe2b485fe85ab245c16a83e31241245e16a89171249199e14b87f30ccd245e0a782d5122e24342cc8b3492e716bc20d82ad0bed25a617e896885ab0bc41f1897305aa26e47b282d9036227a4199890305f2166c73949e9893e27a24dcc59912e60b541788f631ce60be44dc49e99c26160c7b049c388aa33524dcc2d91d8925ce0a783e313d2129c4dc891912e624ac1ed816b174925ce31b8d9b0e5e284453189731d2926e64e189b907b6366c5d287c707be37741f0840506a232c44e049e993d216646cd89131ca71664704c71d0d863b2a68cc5b91c1127a61f1814f11c2166431b872f14c6166431b872f1a3227a469dc49f1a76399c7b04d19921611547ac49e993d234644ad4db587b6394a68ccdb51d2925ce17c8d1912e53d9e2d787009ecb16bc2d889629ec716bc2d888ba9ec303ec239843e8a8718a426885428a0b07fc2824f5f9e3615027aec8f9123a3c9c4834f5b88221bfa654c3db06be32a27acc919121627261af89c89eaf0d7c5eb4ddb8b32376a7aac59b1ba617fa7a0c35f0ef93cf62778ba380aa07c21f1c2f107c612642ed8e7f174536ae6d585c895b716a456d4ee588f623e25b0c59717d90f8e1f1891d1dca152448389131e8210aa1f1c3e31dca23fc2cd854912162bfe31b842b8e5e2d821f1caff07c63d442154e9d9e7a17721f1cd9b07b60f8c2538ba4959f100c1ef442b88562bfa478c4611ea910ae77288f111e6240448b8359085624941ed8ca891e323c47ab8f27120e0f6c74e8ace9eaf23e41ed87c71d3a23da478c8ff11e20d64208846112163d566fe8de29e4f0d6420884611e4d3d4e3618bc896c316bc5b04f5188f61c2274ec5490b7231bc74e8f349e9f0d645bf4f4d9e1213ba74ec05516a23a740f84f4b89e213bc70fc0551c3e0dc27a4c027005610a27a3c54f15e13d1605384ae97472bfc24c8ba29e77100c1ee4e9f86b2378a57fcee519123a7c48f8ee511fe2bfc4854e9f9dca3a7c4848c89083236f44994e9f9dca322479d8d9b1d3e241a79dcee51e7624027a0c6c517912bfe2d48afe9e5f152479a4f279bfa03c278ec54909ed15be1ed83ef048615bc2404f1386aa31ba6f5cdeb0b913c4600e802b06e139162cf84d51c892f2620c8482939b2734294852b10b127364e6853510d527464e889aa93f70a1418d49d188ce266a4e4c41716fd271e4e48bc9138e3c4214fc29f05d527264e489d11e2527264f589fb08be2722789c9e108ae2832788c9f308b6273a6b5c91f08ba242a1ecc49f08a60f62655cd6b096a32aa14fc29d053e00b273bc0d7010639da787c27b04053bbe1a183dc9b370f6c6cd4e9d8b3e176c14e84d90b2534ee24f8d3a9c77134c2a88e3b1d393b9624f8ba385e2167c2ed8ba29dbb127c07d847108893ab61ed87c69cff15243934e678b0610d46f94e659e5e17d232bc3070cad37a628e85191b8710240044db585f234626cdc71d090b1b0c2424d198b760a5c1788d189a7711cc1ec4d258c6e1a3c1914d1985d619b46cd43798bb600b414e8378915738cc1838f26869f0d3c45543d981f611121a7c087092e2ca404383d9069e24ee239870985b237121a7c0870b42125c64f814f02d60d3c47487f7124a24ac0cf85990e110f660438497083e053c0b585a107b2346478b854b0a921fdc4518d0b12753466043814f02d624cc47487f7124a165c31d8bed0c92114c6928166993f152c597434f8a92327a0b5cd3b07be05ac2f58edc82d734ec043816b07c20d3c68c4d3b810e107c24b816b1cc234641ee840515e236d42398d3a9b6b11bc5be8dc5025e0f526cdc2d70ccd35d617e8e9497cb01f40a24ae78b7a13742c9416b82d622ae1f08343069e00a41ef80871156127c38f48ab815a056a3f9c66d05d514862c685830a411f962cb8ae68d4b14bc4264521841614821d6c3bf07720eb46ba45cb9bd217220b5c0870b420f6420f8497029e1f9478b854b0a9205ac68587f9127622920b5c087092e1f942d08f170a92053c2cb816b0fe6172c34d87f10d4a3ab45f246a588ba1fb22e5c7f30b2e34ec35287e882d71f94043841f092e168478b85490a960f640b58d9b1cca366c04385a1092e3c5c2a5854907b2107c0b584d10b961694238843d06aa22aa2e5cd3b112a114c2e54d9b87b2021c20f84970b2e24ea352c4531e2505ae2cb8dc302d517166da85c482d718a42ee86a50c9605aa2e5c52f0b9534ee24b841f087a2df41a1805306e51f9604384971a761f9264fcb2f0a92327a69dc549193e152469d4bd38bf6146a3f2c087029e366c24b87e51a1622943fc88eb1652249c0448bd29cb7117c5034e3183ce20926ddc59708a62fb249dc63b01121924353816a9127399c19147e59b36053c44987f3029e0f6449d87f50b2e36ec2a787e49277165c70647e5810e053c39d8597083e125c2d08f4507ba00ac00f8a0b1276114c3f248939b36021c20f84970b2e0f64594863b0c921a9c72d8893033e059c076843f08a639e2449ce311125396e44e8e31811205ae1f7816b06aa03b42214dc38112227a6cdc54b010e125c69d4d2581da2df2659c5bd06f10fb602a80510885097e2a4825e810f0fb4043890694330bf46e04545850a3702043c54507da021c6ee83d907be) (ReplayFast.packedGroup 6 0x7bc024826b05020e5c4e384a708fa2cf438b86970c0a129c191831b030a2a5462b4605967a1c5436b870d1b4e028c7078f5d096e361c6128d8f1b6e09fc18086048acb03e424e84991cf906a62b28c6f131a0d942a48f3500aa13540d48e8703e207442298ca91bd126367c485648f3714ac4d045658aca35ac0d445658aca1e6c0d4845301f62df23cdc9c70351159616a80f903523a1c2b284530f361634584479b8a9213c45638161015a38fc70b4565931a1e6c2b241a98a92387479a8c6f1a12387c78180f91c3a31bc2a48f3500aa07c42cf802310623a1c68481a914ca15547bb41a99f1e377476181a90f95387607c8d091c3a167c2a48f8f16c23c0c47588d905f6247c498893307b6122a70ecd0901f215242cf8f8f16c2322447588d905f624c470e89329f1f176c1788ddc9e0703ec7814f778a92158c71f81a909621322684c2d501f22d84475856591b20bec684868f0d1a18dc6d385650bed342617d8f7698f3165c63c4cbf8a9213c261dcd09187632fa7c6cf230ac138f671e801085c30bec1704691833a1a4459e4ec19d8217c212fc25f07b93e262a48f888f37165c3cd8c789f1331bc70f8f34835f01240d74e879d0e2e9a6d6c05509dd1e6e4e6846308ca2774295885c8f171e6c3d680051b5a0bf43c54e8781f2127c2a48e870ab6366c70f8c6e9e7b3dbc1484e878a923cd407c8e4d95e2366e79182908cc7029c14840f9906215242cf82f501f212740dc8ddd02fe3934743866281f30bd441885490b3e03e424f8f171e7a0a2c6cd8f869e7b152424f81b11c9b167c17a85f10b0e3c5c3e58f3d09e903e617a88310a92167c7c480f91e2e17c47c6828b1c993e360d88f3d85ea05fc7c186ea83ab163c0ea8f3c81f306c47c488311f1a03e417a85490516366e13381ed047506460c9816081f33e242a4819101f207c401584d906e213ba0c8c4991f1a3e245638161014a3b540c88d9a958f009c5634f8d85aa152472f4f8985ea20c42a4859f1f123c5c2f8858709ea06c43e5c7cb02fe3e0c06e8e8700a600447c5c34300593e267c48af10a923cd424c84f71bc2155c05681609f13152441882f505aa3e1e145826a9f0b397c0f84f838056009c2ec81611c7a02b47c0cedb00211c7e6d1871e9eeb3dd416d40e1937e0bf40704f7f9e5604fc032802c8f5315443d44cb18b5e32c27bec2c91eeb049c1684f7385a20b6a418cf73009a3dd44188c6f0a92025c7bdc0cb1ed93de617d831c9eef22944fd882c9eeb20c42a48bf109ed3dce4188f1c9d33105c48642bd8bb60b6c14b847d068e0af409f48318a923a644184bf184b2158a5ebc9c7014527664e78bd713b1254e2de89439eca164a49ac94312a5210617d8934906329fc0658562905f2104417883092f325e45f08bf119713dc616680e70b253dbe05283109edb3c8c2af4f6b91b208b44994d8b9b161dcc6cc4bfb87520f0c5fd4f6988da13327b2c2991ec9394e0338e529e57043c09f49799e5625e27b2c29b00593a6674c8259174d385e2ab856090830bf418188408e9b00143a64dab9c2e00424c2c5a51b55028e2d280a292a7261418189529ec714ac3d44eeb86e2135c27842e385f617dc33f82e29d33013c74c4a019dd623a2078c42d01e2105c5004f2b8446085c5f44e9985ee15242cf84f10b0e135c795421d9806348c10e8cf097eb04fc0c8810f02c126fe74c89be93a314a440e49ad988a353c1f38d548867172421989cc933b2ffc1538c44932f1644164493985f624e24cac463126d26364c689a5135a11844df498d93a21194231899c92f333845f88bf492df1164410496b92f20c0c4a3494385fa0bec4a14961932626544cb8f27131903864b5896112b23c9c4b740df81be03842c94f59893e10fc09c817e835f06bc03e41a7835e069a7abc18d0621385670a8ce104422fd277cc86310da115c43c4ef79aa631241f38d588f0f1d4c29587ce8f07019469b8cf119060a943c182fb0f0d37960ff8de49d3326ec4d68f27134935261c18d489cfb238c46d88e11e4e2372729c06501520c441634e15843e08a45f44e13916a0c0c46449e985fa27a26eec49d0be118d631a8c7c9b3711f409f414b829602ba6b5c453093a3a92667c40707a9331e22f891293e30b544f881b305aa12742664cb18b5a284a654c583161127c616a846d13e12fb665f8ccf0a7a331a2a0c4d10a8121be20b886e978b0bf418d4adb8832105c4d74a0588f218624fac475099927c62cc814f15b627d47ab8e0913e127d650289c913e92b6e0a78adb1ca632a447e4b218b762b8256dc90b139223fa508cf2d0be90f8e2dc8ae0855b16bc20d82ad0be50f661ad85331ded0b561ec83e312420f8c1ec82d51255280e31b8e1485ab053c16a859707b20f8c36c8d9b14051b662cb8bc48c4f117448742d587c60f6416a892c8adf37b419b435789b60d5a241c63b0d96120a1ecc3d9124a0f6444e8a110b4a20942688b2089cf1acc21543d994222fb422e889912262fb456d8cb109a216641ec83550c76189c35386cb0db215bc2734cb194222fb416a8cb08e5716943954bed942216645f64ad59d2a2b543984cb188ba2f4447e4ba59df21c3256dca110b320b540a78d6b17d91b6e22e8ada890b39f41ed84850db52c862988b208caf19b432b4a1185aa24cc16a814f0b32))) (q (q (ReplayFast.packedGroup 6 0x28c13f87650e721c5436b86bb0e1e1acc2d4806700c601642388769082e10bc3a885a7096e113c226841d0306030c1fb8e6f0c02183c3d38786839b12a43bf400583f602ac05484af00d2019c03283890b2e169435a8b3d0e1a369c0028e951b0e34046478c5d0f9e09ec225835301ae061c08381cd0f3d00161c486b503f602ac05484af000a01a403380651b0e34046478c7301461cac1a983ff0716035c0c3869f1bb2042235ac38901260014034806308ba0f543d1438989521d6c3d641fb81da02ac05484af0126019c03280210032008c39d810102c61db43bb84a903f634046478d5b0256001465a80bb0d6a1f3c13d8389040634ac66d81f1047a09643788c568d6b1cac35a87ba8eb701a403183d48e771d6c3b080fb0e751d86054802102c6056a3adc093015602a4257806900ce019420f84a90eda16bc3bf845d1b0e3404647844b0f4e1d6c3e8873b0f7e371c6a88760937f3cb47bc48319aba351c27f8cec883b035c20e844e8fa3127c58447cf80ce019468082a5191d1f3617c872a8f7f02a4032806300420b4c3df830702b206c407d813c8f7f019c0328c768f6b105c22645038a9e028a1a9c50306a51e9e39582a5174a15da3c3c83117dd1d4e1d28d7c8b9711c41ea45c786ce1ee22d3c4630b95024e3a98dfb01261e1c3e785a70b8e1c346d38db70fa1024e00289e70f4e14c44df87cd0f6a13543dc80930f7e0d5450fcb3d0e1e285e359875093cf01a4033851b0a9e18d24ecc5bd0292163c16849bf8a621f344d0c5490fab0d9c78641fb83f61eec22a87d4839f00e40e7499d893e3d821c0c19b0701263605a8abc854f153415349618bb63e0a4a1c5bb05ae3bca300c05d0c01002e02e800a90630edc01b806e8f57011c702478b8b3218da3c1c6b31d3d15be6f6856f0bda157a3aac05306e114fe236853e8973067c25c474d9b3a361c1d88c248e3f0adc2c94631818e025a30dc4d706ca13ba288ceeb09ed10ce72380108647163c2c082ca857b1694658408b830a022a0d7c5110b2506a617a81b9155505de17d8dc0829316f428e40f98b7a368c4a140e18eca038424f81a905ee20c407d817f02ee03e42aa81a681f303840bb8c6f093e06a407c8365029215820c8c41f084605820bbc83101f206a417b80e1035e0af40bb843303da07bc24f81911ca61c7a15ec49f01f605fc09c8444832303e40c881a910620bdc0bb81af086607b407081ef093e1c7a0d7c17701c206a417b80f9106206bc15e80210152394c07d8161083e3d6215ec0f903520bdc070854910620d94153836d02ee368c01680f701c63d64763820f058d06be07c81a901c21524153817705b60c3c10881af0f5a00143a68f630f0506be2a481a910620bdc24f8365054e0db401680f702fe06bc151849f0b3e15246df81a8854f13640f684f083231eb4002874d1ec61e2a0bbc0e1093e1eaa0a5c1e1047505262a48f350b9e0bdc2cf861b0a923cd40f681ef05b616f43aa802d1eca05240758ee11d863912070c17709aa15245c88c6f03523cd40f78371068200945a88de103da0bdc07c88310b3e0384191823b04ce173c30d8e3d032103860bb84d50a9231bc0d48f3503de0dc41a0802516a237840f682f7047a03e441881630b3e178424c849d029615942e7819101c238ac659848d058615540d3847d0289038628e851b0b7a153c5eb80e083230b6c2de8cb3056214720a5c0251416158c1468e2b0a3615540a541778a92158c0d482f7106215242cf82a702ee0af419181910b9e06a417b85490c610af62a4859f165e10ca0bbc28102ee03e424c849d137e0af44b082fb06361a346d3898d12110af62a481a9057a07b40f782a702ee1eb427784d70d210af678e82a782ee1eb40d482f70a92167c6f082a703de07b42e78eab1f1602842f8817703520bdc2a4859f054e3aac2e787ad03da37840f78f8b014237741b8834106aa126423e89c71339038616d830f01c10a9e0d482f7106215242cf89a1165e0af2070c0e1054d268624e84990bc215241aa81770b3e13c42c7858109ae295c024847d138e0e5c4cec39313b126362fb85ad142e279c7938a1e8c63167c23e89c70c6105de0d482f7106215242cf8177131a26740c8c1b31bba2aac76085d901e6064405683df0021267641881a905ee05dc4c682bd03da15242cf847d138e267413385cf0c6126767418564931b05dc3d5c1a9064715246fb417783520bdc11e88310a92058c24e8177064611f44e38c45057a07b42b285cf17fe267437885351ab90af62a48269057a13c2153c2a71a6d1ea626c8cbe864705dc24e849910620c8c4c6847d138e31146a783e91a7d1e2e002878b0f521eaa4c6cacf010d1a460a6802c864706a40bb849d047a20c42a481630646135c1a0847d138e31146a384f10ac635742e78bff07621bc2153cc4119c62fdc11082a68c0b155c2ad45658476099a219c54904d213d415ec4d9047505de15e854902ee135c2774177835203e416d82bd093a152427b81ef03da11f42b185cf02ee05cc7bf42bd857a15941aa80f905b6127424c81a905ee20c42a485a5064600ac75c85630502173c23e84a7138e1a445fa80ed0866367215ec0f9035215242cf8323093a007c0bb8173057a01f41468f6c864706a42b2849d09320bdc11e88310a92058c1b883e1005e) (ReplayFast.packedGroup 6 0xf9453e43a5804208f454683b7074a2e3c73083e917392a3654683eb162d2a362d086f102c6059431783eb15590e2e5748b011d5e0fac53542099522263453440d58b3e168400e8ee8800f09f4110800680430374010409d8966292c5b24021871601ac2cf820901aa16741458021030204340c4813d05b60a8404e8a9715762ba4019810713d702ec04fcdd90c22005c037409d80420434145859d071601ac0c4813d05b60a840ca80d5006a005c04e860b0d9e01cc05d8227161502760c08e59020e2b7a010c59f0412008477080290036168404e8b171636100c1bb8b1507ca2c4204ec38b013a0084770809f07e616742d08035160e27ac00b806f0c2a1984546847c93d70e2c03580290036167c2d0854b13d60ddc1e84b07851a152c5d48bae93d710242ad409f817e02ec580813916c902764f5838b00d6167c10480d505162c6401a8a4f0542043c0a18add013a041c6ec8611002e01cc1138bb8813b0a8404f809d030e080c5bc82b31661293e2ce8bce93d70e2c229859f041200842f3888b096613342628e93080e0fcc4f5811f149e2a5c55680351495293e0198ba514962e3c2248ad8949702fc52749eb88a601ac071814291172e6c351c59d0b421a8c22a845d12111a8e2ce8df7165d0e2e146801b149601f4145859f041200842bc85750b3a16842a5855b1bf61554057810d07161a8c28e8b9307920f2c16d8b0f16b62da459284e1043621a4445845910e51a8e00d807d0ab604341c58021004e15d42be8513041a1a8c50f89eb059604d45d48997176e1f0658387c108922b7a4f5c027041a008451b82b316d51f062ce85a113d621c43e08a0c8d4704342ba857d0276064c165438b830213e41ce80d517662f5c57182a1020e19043518b930a262e641fb838b070e112419d8bb9079a2e2a5c9c57d0326260a4cbcad31726265c5d24e158b3a0b6c5ae84ff164937ee2a5855b005237ec707c40902dd37ee1468a4b0a9637ec09d8ba916d537ee146801b149601f42cf85a1088e0f3a509ca130a6221d2525ca4b14a92af622c89d294a3167416d8a429497167c146801b005200842d08a5d06ee292c1f28a5108062af26fbc459124d2ea601081951b992bf61f3816515f92a3e75a8eab04d1005e00b8df7073a167c2d0836f1709005e145823d1bf601ac02d83bb074a0ef45dc8b9917ae0a8470a8127026604e47078ab51616035c10a8ac11bb22a3c12a8259169a2c7c73080810392005c5d44e159bf60ef45b74dfb9bee37ec52a4bd78b3a2f5a57dc02b003e2bea707ca2d077a2b8a6fdcdf7073a0a3403e8049170a37dc5d983b9175a04ec5b24df79bee0ed41d983b71772298409d8b6e8e0f013c3834df7873a167c2d0836f17160f0c1df8a4b170e04ec5ad4cb98b3e16841b74b8194ee2e0473083e7170519de33b800b00260e125f0cbe1199a33c410c8c0297c332e4110821b17c132e665c822717d137be0c982ea992706b4265421d9c2a0872244c195091205725edc1d503e52f665ed8c9304422f625edc22704362f6a49ec2fb05fa24f2420c2fd1081371e6c385629b7f0eac1cf8c129b0f033c6c1c04900f936061da8d8086eb00740158374984330841d88d829ad712740d98e8a9aa3165c6e04d258b2e18dc692872f05022aac2b04d4f892a13325dac46909992a161b38bb5150934962cb8d248e771cec531448187b63d7c2404d4784ee1802695c5b91c01345e17d8d289a130bec70d4769845a3422338c5850b1e145a29dc0310a761da4338861487e302241f8410587620412684c5511a2d32d6102855a99670c0c73947278a961c9a658c2ef196208cc14f4cb182ae00b2645c54d06da322a655c2691953032c04a4a1185f628447bc4c779bfe131262ec35f12112ffe1d58b12974b2e945cdc59d0b422e6c47e4bf58aea15f42ce8e9b065e3b5c7b94207838e08641034bd785b62dba5d2c4530eda287a5cdcbd112192e56412892103ce22725b6c5e709992cbe2d08900960f114c5838b01096a2eba584c4cf1d9d2b562ce88fa8e0f167c2d08706957b06540574aab8a9e31f250fc5e70bca279a503c7cf0ab51f0622985e70b3e17942318531140e1f044f3c56316da13324cbc4491729260e2de82d08a0b16d4282495199fe0f72454c5a105ee297a3e7c40b1d251efe7b28cb2804700ac011801d05e20a7a3ddc5a10bb2125c2f847ad892a12740ad4631808618c23d3cf81068600423d1c05308791e7e3a884171bdd0b7e181829505bd1e1e24f84428eff160c4cb401589fe00523bbc983060625423b4c0b300e11d861ad84e28e773cb4782473988d637ca399c1e712591a8646081e7112108a601a86a080eb08a403a46cf806a01ba15dc213041e0aec0ee46b588fe056a350c22300d91a7e018806e8b53126c7b445a782b2112e00d844a8a87153c53241f780aa00b41b281f6895313ac0fb444b80520dca217c04703ea07c4200c54d09dd0ffe06188a8871332ac6b741d983b208321a4c401069205ba00ac6a1070e003c00a862a86a70d0c79d433d894613120fbc05503ed09ee10581f083f7117456a40598bb201620e6c6cf0e6502ae2cc85428153116450f406580ca038c01640418312056200bc33d0082005a049c05b1735016624c8726800b024c05580a9095e00140e6876d08a615dc3868da71d2a)) (q (ReplayFast.packedGroup 6 0x2a1c56e8ac1155d01065418aad15822b62018c0190aea15f4146828b047a0b345288a7315922b0454e804500fa0f245b2801787d62d6a00ac19d0032179c2ba857d0516096400a8017059a29445eb8b0f0aa60f2c10d8e8b16d220dc25a8b64802f15f42ba859d0516152c16d82d10ab601a420481931dc1005600b857d0af2096412a81e3033a006401085e70aea1674145823d0a3a1be401882db05a2010400a821b146a2c4c2a9813b07023a2c3e08b18802b06740218a2d147a2954526818304ea030c1fb80148087179c2bd80630086154c09d8381005a3a2c1e789970686222c27f8ba109262d2432f83db10f501065308b4d15c62ecc5cc812f010209d40c180c307ee009455a40318aea15e428e857d059a2f5c70a8b0f043620ea012c0d70c01006601880bb00da0a2c2ce82db00d60ad415982a1003209540128035004208f400b86cf0c16183472c8e4f0c7a0104101820704fa086427c81c70c4a07ac5a684ff09c22d3c5a08b3f08121c82020c5a1157e08540b88a98806301b4145859d05b601ac15980410542006412a8025006a2bb457582190c4a393c305803080d70104145859d00da0b6c1508025006a01ac0938133010e2bd45498ab7030e035c0838dd90c22005c585822700e5021e043806d0b3a0a2c0358127013e2b3413b818501760094040857d0aea0b6c1688067006a005c571822701260fcc770819515bd027e0128087010215f42ba828b0b3a01b416d806b024e0b440338133013e2a7c13b8ab5044e1bcc1f98ee1032a2ac204fc0bb004a0a2c2ce806d05b60a8401a809f0429021e145859d00da0b6c035812702660104150801904aa009401a8ac315362bb44f5821480d70104145859d00da0b6c00c8255004a01ac01085a1010e046c09f817182ea2b5208dc2a102360ae45498a9b153e2a6405d82770405021e020828b0b3a01b416d82a100320954012806b0bce03b409f82b9010e0356266888a810f2c145a48b31017609d410140418516167403682db003209540128021051a04e408f8087035a06cc020409d8102351a020c5e70afa17a4020815b05d60cf41598bf500d21d1c3b68219157e2cac2248b30810f0a2c00c828d02e230aa036c01900da05c40368025006a0a341458087024229240c58b6907e602740e140878b42008400c806d010e0a3414580d4825b007404a40d580d6050c06a81c3031e2daa06ac4c116d5021e0be8ad480db0094036822716dd01b657980bb004a006412a8b3b039200d411e806d0c1a18f40f44031802e01ca00cc025006a079401085e9051a0a2c2a58269002e006405f806f0c1639640438a730b3a0b6c06a82a114ce00c409c812714d6085453440318bce2a1c5d286a3099a06cc01840d58b3a0b6c15085e70266046c0958a8714d213340c48a6a810f006400b8021047a1bc41f583e701aa0a2c1468017047a1bc40b18019017e009401a806f07d6182c72c854b0bd2079413480210bce16742d082db054204b404381010266046c0958053099a2be45c38ad103131a8c0c1810a810f005c11e86f102c600641f383eb004216845518087155104b60b185a102ca00c457e808715f100c67508189185600c40ad40d582c616845ad8b5f010f0d0c0434019802e152c2f4802503ca09a401085a1051a0a2c11e80d5003204b4080801f00a62a0c2d080870e0d04b601a859d02c61bc453580bb00de182c3088e590ca604b453a8185034629cc25982db0266046c1508a8714d21a8c085412d83260ba41884019825a04ac08b82a50032058c3788a8280331684080801900a60e2a152c5750afa0b2c0ec8ac914e62d5c59280b3054a3c3a1c5c5e7031a02bc0e18a83098a100c38340d5955a005c2a585e9004a07941348021051a0a2c11e8a830de2058c0b28b011d4206240ad8c2b16ca00c62f385750afa167416d8139023e0b4419e8ed6804b00941c58031076e2a2a018c38b004a00c41288afb01aa167c2d08a9114fa29da06ac38b004a00c41288afb0042168411e8a9707ce0fac06a8b8287170094018825115f6167c2d08a91002e009454180250062094457d8021047a0e2c383cb9d07d22e121c5c5a101ab021c0b186f0810f0f7479d80ad010e0562018cb17004a29bc018801701660a2c03786150cc208f4378816301aa0a341c58b1307ee104c2598c2a804b009412c838b81aa152c03487070ab500961c5825901aa01ac58983ab0df22c7c01283d115752b5602581009577167c56a87cf91ea14c440e402584b2167c2d0804f06ee0094383c7cf16350e2e12c8b1681ab0a2c06a80bb01662ba47578a6a81ab0e2c06a839d151609645888b170e0e2ffa545c39d19722e141d58b8081ab0e2c2cf85a10516035458b8b851d5e094402a8afb06ed03561c580210b4208f406a8a8b15762be453b86f102c605943178aa29577094457d8a978b3e1684548c05506ed2a361f981951dc12a2e2d08ae9162229bc378816302ca2a5c247c053020103561c5859f0b420964588804f01aa0d0c1bb40d587160964588804f15d200842d08b1501aa01bc0198a9702ea040206ac3f50c161854725866106fe2c6c58c877101aa2c4c7348b1f09f213fc1078b0c87170e2c12c8b17091e0f9458a448f84b22c6c1d2c403091e0f7a1c5c28b07160e945418a6f04a22bec53eca8b1e76) (ReplayFast.packedGroup 6 0x241c47c865d0ab6153c32f86b1192a378c789892a8cbf16bc6f3465d922619042358907082e11d447c8453125e381c3c186bc8c8318640f483d888d314b40ff8cfc87b3156c205860483d317ac2a4854b1256228c320891303d224cc4fa88f9099a11ac4838c950d6e1abc1ec882a83d3244c2a588a30a9224ac32a81e911f211a4483835f015107a622989130b5e0d6c4fb81e88cab17ac2664641833a152449585990a96228c48985af0c8206fc474863b1ce6192417d88d7029e1fdc329c08902d11906489854912561664704891c8c7b02246d8824e8c730bc402c4625940e158a30ecac70c5d18460c582cc8c1b11ac6e24601899e09ca2fec6df0a09174e0e485188aef11742bb45c5833212ba2bac2fb1d29148624f817f05e2064228acded0365138e1e6836e8903053c258441b8b1e0a6c14c8f090f7109060ac815f032a124a042c085048230ea1a6c34d00110ffe47a83f386be23b21e5ceb307960d6442f43cb86be3aca0f0c54903c10e2e1698ec4859f0b4c1768307059e0cca0c4c251031101a603483f70f210e0606e815a86a30d341cb433d9272252219ac4051e4107a60f4852f0b890ace1a883e084f309e4152c2a5197a08845f342a5844e086c5f7427999ba30a410c8d0484ef11ec2dd85d284eb152c72f427386be138a136c1bd154109565e582ea8463152c2b1422985da0cca036c5830b220b2a033c06700d9003613a800c842b0d9c220858d0f71082628d8bd3071a0e3c1ee4207845a0b7a101c53110e107ae17e89fa83d314bc27441e3833612ba0eec2f10bb6168452f41c98b1e1604164400f8182003a0d9c2f5066906be0e88eab03e62e8c637406d83a201b20d1c45d08c6269a021c53d008501c60ec8e2b04d101a61d58068806b081c01a8070831707741074189808e3b42007c2731cdd002e1fb8183074e1124005800f0ced002e1d381830892002a0c3c0a7001105f628685150b2505c628581ae824716f4105851882370a642908ae6822b02ec037400b80160e12085c1070999001e110827d000d041e2f5856281ab02f411440b5832e045204fc0670586164c1a380e71b4610a204ec26d047e0a1a038c65d00e1024e03180cf015d021e0c282710d3101b61a38e5680d70024053807c80d302fc038405d8e2201f2021c279046100360408d8c800f13f40038003001a296a020c43f0fa22ef201ec03d129e0c0c4c0403d85fa0bec49f40398eee0bf417d89408043008417d893d05fa2652010c96b08c62534181897e80330bbc6f7401782ca1bc200ac41b0901000600c8001002e28c40108139023e29645168ba50892293452e80690029008600c8a43002f00042ce828b002e0b6c5798021026e293a010c28b0b3a005c16d800115e604745648063174a11245ae8b6b002b063c00a40178002005c09a813b00d62c1200bc00115e6005c09b8b68802f00045798063174a04740008af30aea15f456482cb089206345ae8b6b002b101c7704001803200842ce85a1051a0a2c00082a105b6294400a8045023201f4080813115920e740b18a4f03062d9406184b507fe1954330807308262d741fa8e6116bd0056145859d00020a8416d8a9d047a0054539801914a206742f38b65002e2b2409280d5149d005e4c6861d0ca6059401c859d05b616840c18a9507fe12cc527847d079a005a00ac28b0b3a000415082db153a00645288063033a179c146854b04aa09642a98b3b161e3a2c04081c9111600f4527812507960f34564806d16ca2d745ad805d0306035c5ab80c307ee0cec13b8e488003067400c828b047a000403380410086294452a8a2d0186060c00a813d14520acc56080d7148e289412a8a3d013a0fcc770819514b900562ba857d00820a2c00c804314a2005409982cb000200842f4854b01262a3c105808700a22ae2043c001051600640218a510a9617a4547820b00ce021a049c5a102e1010e00a81310002010c00a813b008217a42a5809303b208345648b0f153a09a459d81c500ba035c10a803d0aa6020431c83cb079a17f45ae833b16b5024e00080150276010403385750afa0a342a5806d0595021e134855b0aaa08ec1868ee080db04ec2ad8a3716d5010e02380308083005400c8125010d00560ce85e7099a00540ce80190bce010406a8a58808304bc020806d155d0106097859d0516000416d82b30572019c0ce823d00d62b740218b790306035c12a8b49175a030c04e8a8d176d00c62cf8ed8800300642ba857d0b3a0a2c2a5823d000228e459282db025e048c1688a99157e2b045388b330702156a000c019000200c40208087824e290a020c019033a01ac52c4031833a00040928b6d024600564458b68800308f400a8087000200c409d8ac9158204c409d8a9c806304ec5394001810e00c400a8021051608f404980010082027c53d8ad315822a9204fc0c300e61ab43558e5d1cea08240c18449021500062d0812f008a04040b18a7315922d745b28183096a000454a40938aea15f45278043025e0b32043c031002a00642ba857d051608f45288a2d149a28941668183016a2b04514813314b2112408586410cc22954039c3f7096a0e9c2094031802a00642ba857d0b3a0a34145854b00d200c416d82d100e6156c51b8a5c80e70054018812f027608f4021806d833a01ae2f380d48087))))) (q (q (q (ReplayFast.packedGroup 6 0x3a9204dc5310a46218202ec3db00b9012e04d8f010096110a2b4c9cf06be2792139c2730ad233523f1c45d130d1e3620b8bb08eef336c61282191a011d9624b8b7a8eb72f6464b8bdf043232723a9c93f19090016002876508ee1d6c3b2469f893613122f4c49b1769179e20f8da483bf168401381df083e056a0ddc1bb066d12b62568c230ea63612256c4ad0eee306a14ac295117d15f606681371b0611122a0c5810b0611bc5a3418789b20744278405d9e2a2eac2a040018a26002420380010ab631dc2f58137099100060008009014e02b420385130ac201f4022801b00ba34642a985fb030e15f40ad87c1138e11f469f8c4507d635522beca650ac2156c2f587e3040910a62f2855a87ff0ffc1ac8902816f125424d842880d7179c262406380c6310c0628c3e80c702dc05c8d1e800301ac00e820d00021644035801d1caa01dc2a9851300620b4c0318a6505d61e0c7a140638002144c6ff80628af7324465b8c5b158231d22b2ccb7096a3662031ce370af6327c33640018bf60004035801d1caa00440be82b104190006035801d1caa01dc00d8553026a04bc03185e90afa179c0bf856500020bac0af40018aa619b42f485e50062000413545658bce17ec24981950f1910be11f8c2e830f01241e4807d06820f240c34031808e074434f807d014e3aac018872d085d0e8e1d18d8081f335fc6c4839f1b2d00c6031804703a200c434f820d1d56252428585cf1d1207d421780f90b7a13b40f8855314ae0a5c2b240f986ca03e22b2c92b0ac9027e1618425013d25260238eab03a22534106494185de0baa34fc1d10d3e083a49fcd67089235ba213c0f5088110962ec8593084e1094016469f8d3e0744217c04703ea1354217469f83a2083c0e88047127e13b40f88bf11c5624fc031807b129216f402383631eca1a7c09a82cb0be63a5a34fc04703a2018c71583c9129a24fc28580311282178434f8a22929f11642318870929b074424681f4929307440238063041a07d40878f0892830d8c78480eb12a524fe0238ed8927b13340c784c48c5f18bc24784f492670b5c2dd8efe809b01340fa48d785da0baa2d5c5ab1b521eba407c34f0f811f7e40787e10a461f7a407c5270a62203a38fc73310950dde02483768abf102c2af44899eca1c7a1d7c54d11ae0a9c784437d875e0df4244843e880706542018e1900523b6a497c5850b1e1462495c5ed1e5e249612b8562923b17bc2f6847713cd19662cc865892270d0421e4907819a3b52366c6cd11ee14d441448f985b60502366c52b13a10b8636686cb0d0e1cd417048d791ae13ba474c029003e0402352c6a50a6214d44cf46a58d4a214246bcb3903de13da462c2a71e9922a66f0848e91470bf417d88b285c33adc170488b833e3de2308c58f0c2121ee2c7829b1e9920ee0cf8a1081cb0bec39540b581ca02d22c5c5850b1616440ef823a9057363c6ca83e718ad1fde1818e0281eb03d407e802c8f7f043c3df47cb88ae3132005c0c3001501ce06180728eef0ea46df4075817a01d234fc5db0eed12a623886b686a315e41a8427785ae09da02ec0cf00b9075e0eb84a8816702cc34f476d8a961db23e0c497166d1eae03187aa8ae7166c2b9479185363dc23c1c54b1d711dee2368dc88eef178c3e5476d85e63e1a3abc5491bad1bc62978d608d9f032456246a3819231b234dc0511c090c9619285f08be715242aa838f1bad14965ea8d4486a316042c7858706a1092e2b4875081a3092c49980d1124a1a8c489824b0d9e24ca25ec19f0979092e06889250496104447c847b0de2241c2cd8df30b461a6a125c5250be60344492824b11d237cc2d185bb19b23cca292cee50be61bc448383590a4a2dfa378cd3b0fee1bc43a3c4731be51c462a588a88d37092c47485bb0d351bce33c82aa8de3092c47480d1124a16ec37845f39226114c068892508aa241c22d88f9049623a47088e0b0b0623143e886bd0fed092e489871111f21d1c4998757118a16c4125854f01a2249437985f30e6a313449d89068e231d1c38847578f1e24cc3a3c5a50b2e092c2a787008e77083c75584d909e1092e1258af112551c467a889328cbf0a3c5d3424b849624cc489878b0cbd092e16e892f1ea2092c47c40d38b723ca47158f34811f01ec04780d28e0f0f5c39083d48cbf1c3c32f842a8de70344492845d08b624cc7a888f887170bd41c546f18d7a2312367c59717b91af60cf873a8d6f03f41b484408d5716bc17d8ebb1e5a17da34dccd91ce5190624e8df08c1b133c28241e98b3e1d5a068c1e91266034447c8cc716c107a60f4890708f218644978943118a034447c89131056115c0ff852d0426340a0f4c1e908f2126c263860d0e7204ac79c4525882e244a125c5990a4a133c6e9876081a3092c0688932849707a464686aa81a307a406885eb0a921a6c32f84c51256241c387845306be1acc12540d188ee1aac0f484c50936241c26585630ab60344499877b192602bc20483cf06aa1902355c1e915c211d42eb85630b76132c14088c5065e3cc4474465f8cbe249459e86a388ba244a32fc5eb03d22dd4262465d8b4236e2320c0a9122507a60f4855b0c8224cc2a7865f0cba19de22980a28cbf153c32089330936241c4898459014624ca32ec77b03d21894266464183d2244c320846b08ea) (q (ReplayFast.packedGroup 6 0x248204dc6f101361bc4222885e80db1e8c421400180020b4c036830b037501b600082d300da06fc12a406d8b7a0004169827500da0bb4333406d80da028e1018b6080db000416980a3014a02b418581ab02220ccc0e082c700da0c8c2f185ef0a260ad407e82cb00fa36ec0a242cb88e2162a15ac13d0282110c2388d828147000416980a30377045c2aa85610652095208bc981015e1c940dd40a380020b4c2de82b51302155453285210666082c051811701ea0b2c1c88670814716f400082d3056a26042aa855b0bd6028c1c5815d0b4e1d92051c471071e028c28b42b58e4a0cc212ac5970c6e39c439782f918fa150c19941c194ca15bc185833283231254262893d099a128c0e080ae811f02947a2405788be21ca000c001011e015c0cd850f0336113202bc001060a023c02b854f0b4a06420efc13f056a051a0c8c2f90b2e386a02bc44b08e238942de83110ac2064402b83d50126203c1b9419188e2158471285a10b7a279428c89970126163426e84db07ae12a43df80f5027d023e000830508e2023c0c88555084606640c783570bd227641e984a70416142c4a685d90b1506462b084290899023e000830508e20d0c2aa808f02220d5c71483cf13b20d843d3820b0a1615e2047c001060a0d0c2aa826d08e216842de80af00f60f541eb838d0a120d5c1b487a707ba043c3df8579139e1f040c88471015e01ec1eb87a704aa023c0ef43d388e201e41b483d286af0e3471c89830b2212a44e7434380020c1422583571c4a11c42de856100ae145c1ea80a30126125c159834280af082c1c6838f0a1a03d44ca8edf012615e40f9836900ad0d5e2de8519125e163416884a9021e0d5a2e2c9950461162e2d083cf1c520d844a945798b4225344a945218b7a174a287c555084511362b08423040b029c1024305860a00042268555032a108a226c305089a029c0568561040b08144bf444d80020c14211844b8ac210a60528cb4884712bc25880af08ee06f46a7437d942e1cba1b9c555071e0d0c1598516860b00042d283050fc9023e04782d4868715541c7840c811f069c0578995011d0c0623b8300860b114c101830184da155463b420384060bfc29889ec85ff219422e886684072c7422c8463040509b623b826d192602ba14dc5bd0b8a0b420dbc5e1071a143c07380b682e338e44c1411b903614c44724001800203962a785970c1231f2051c4dd023500060b880a30b421a940008297125e19c415f82b10bf6162c072817d880e027a072cd35060a0bec4c58535109100060b88001140e027e0ca84ae80031a940008453013e039446a4001813e16f40518a1502e2082c0be80ad06221a9400082b91ab634d44f182fb0fc5000605680a70002145c2c684db0fa2109c07a81c31b0604fa000c0ad014e0e4400080f514ca04fc21181c282fb37fc08d851700121084489411b8b1a136c0db409f82e2028c2de811b101e027c229872b05f23df410585db02fa0b2c3888cf882fb0d3c2ed81390266103405685a102fa15844a685e70a420244331409f8b7a046c05181710d4a285410585bd101e0d3c05685db0b4a027c59e872b1ab6363c386830105fe0ae435d8c8f0536145c2c684db0fa2109c225815a853716841bd817d0722365420a800101ea11346128e7718e5027e4f185c1101e027c298885b0db221720dbc0f5087d046e2ed85a5014616842de834d0a2e046c2c684db01ea37fc21f84530fc905c6051846d01460dcc21485790aaa1a7c24d81710b220a5c14d82b105860c745df89cf068606dc052818f17c906de05784cd036e09020b8c1710db60df20b8c5a10bb605c420f8195096110a62de8de9085205222bcc5bd0a2e287c214c42106822efa1b9c49b0b1a136c18e8373177d028e214854f10d2028a026c263009a099a214c8690f9a21a43958579143e0d2c2148a0b144915e6434872b0b7a285428b86710af228946ff8a65193e1fca434c86910b214c44bb485990b6116442c4a258d4a0bec46a4a1f940e002250ac51b125e14642c38579069a281e0538a148f4714bc422431d8f4610fa085c31d06360674140810a93ef147c083c107098921a629a852f08ca21a234dc69b08852356465852f11a927962aa838f0a35278e233852f1cb511460cd80ae84530c1c11441038b7a10542c6859102920b441bd810308a1267e105814893130c7c4cf47e38fc626224e5c8b71d9a232a263c46d0936131a4bbcabd139506ce0dc81b2908321044a28841060625da4ebc5991d9d1c4638882d493ab23cc36c88ee888b14ac4f14423893e2df421f8445084610841b9804f1d79274e4ee845d13a9027e04f89e48db7127c2368ea4813f276c4e986db13ad0016002809e93eb00146e549f1800a321a212c0050849109e00284268d37001434d40f5800a03d21d7c005075d12260028488923b001448e47bf800a1efa462c005118921ee002887a8c4b0014312441b800a106a1abc00506ad1456002851493d700146584953800a254a4f3c005167107de00281f6853f001414f49d1800a287a2b7c0050add1a460028690834f00140d349cf800a3d921bcc00506f1269e0028f08932f001474d4995800a3b824c3c005146d26060028dec92ff00146e640af800a02ba016c005005925360028da2929308044f8493f96fe15ac3f2486188f2) (ReplayFast.packedGroup 6 0x2de0008549000a040c05083af0ab6106c78685bd1e5e17cc21185c502260c0423b819b02e20f52050c0010a920014081855b0ac6106c08b82911bea198c0678f230a923c342de8f2f06d60d8c56381f104be061c0508f291c8a0f1c05b84cc822f00040028103035e044405682d3022d06de24a81c8835f197c2a4855b0ac6106c2cf8f0d0b7a3cbc2f980af06c60c2c7c081af1e52260c16481b70655040e00280010a92040c24d861b03760e2c1538445929a10d607a853e885b126c2058b288717001400085490ab6153c2b1810309361dec6fa867709990afe19684c88393129426441bb80360db41c5861b0b3e13bc2c685870b021a6a081c5c1000203840028549086a0a9c0dd89cd0b4a09d42b1855b039207bc12b82bf06aa37847428dab03d2125408142bf886a00042a48005039207bc2ad854f0b8203840dd82a7041e13bc2c7858113ce10b44c2810f0e95072600280010a92156c2a784350b8203840dd82a7041e13c42c785810c0a102c216898505f20724168811f024e132a081c42d020506ee000854916a231bc26a8de103762e445d3800118de0d0424685551e5e16f4794859f14160a3412b8445057e265c4c38e510bc21322222c01103d212540af443580023e245b0842d885a216429588f6885b14d4294845f10e910a6331860486af03dc3c340f3934e279c2774005800a00042a480f303ab0d9c23881d481e703cc5b0829b86ae069c22e829a86af118c22c8a090a5621c2192c5c90e2e1a5c38786b30ea224343f688df1116233a166c12f07ad0a6e4fc852b10cd069e4f7852b10c904462a486048207040c20c84171215040e5a1842c81e7001400089a109aa152478685bd1e5e108c2f9841b059a044419281a701e6269c462818705aa040c0d18ec705360f4c1ab82fb071224021abc98f08ba2642050c0a1174d040e00080050a923c342de8f2f0846106c2c481031c8903ce0798f2a8207001400085491e1a0dac26a8f2f03e2061c091854f05aa3b1c2d28b3d130a1c3435d810311be0bec4674325800a0d5c1924423879200c47944357800213542a488c50b3e3c341b5836301d60d5a1e9c4631e6d068e0d189b108b226aa1abca2312a50d0e06f8142864b00040028f2f0a923c341b584d503e2048c2a78b610b86165c38041118a923c341b585f31e5e106c32f8275015e07c41858111030e260a166c005000215247868453078e140c24641bb8a921ee451984f0828f10d42c94005800a170400080e1028e06ec2d285c9059a1c5419286d7068614ac4ee84b910090d0e3ed84b910b906ee0dd83430a56274a1a1c85b08ba21720ddc46703750b362d281bb059a37aa199c71b04cd0c963cd884c859b10440dd41478b820004070800507a60b342a4810f028e0e2c13a81d500aa3b447198aa683ab186c277858d09b2109a0a3c10f0a922d4413a83251c4218740ea814714661ee20a3c2d30a92167c2c3858109b21eac0a3432585a6152427b84f10a221ea4454858f0b0201240a3c357028e0ca42b142cd85a609d42a4859f08460ccc3dc84f1028207541a1843b059a0b1c2bf83248667163c19944238a920b4c13a842309ee144445480490285108e30e814087a7000422983918a92140c2ad438b89ee13c41b9c36d13cd0c961928ba68663163c1984357841e0b221a1c5490e750cce2c082cc8663075427843078b9e2e9a0a0c143120e0502166c73b059906ee29a8529110100162e0800101c215246378f2f00aa13542de80050c3637a41058a230af1001602a84d50b7a167c788837116a211f44e383411e5200c42c48e450dea001415881428357029c05681c282ef176c4a4409b9e0218c41eb404187b63832000c001008206ec16781ab02ee026c2cb847713a20c1c0ce83310a562d84507845913fa126c64f8e9d11610cc600081bb0b2e221c5018888860f3a2c5508dff032a102c2114305892a17c20ddc523000214c404d81ab02ee17042cb8d6b08ee1f7c4e886370bba1c3c3258b3d03821164435849b0bd2327c0ce8653102d05de0d58001013611dc0bb854f008216940dd83070a5627041828998860f00040d5809b08ee01040bb854f037616944228851060b0bec2fa810b8e6e1a5c08541bb8b4a165c2918531108e342442941ab800206ec0d580010db202620ddc001037505de00080410ab615842a582370502165c79e8305060e14ac4e0817713310c1e4228851110e222440a82fb0ed10c162cb85230a62211c0bb885283f707ec0d580990aee1c5c34b83050a562704406888b13310c1642286ab10a107ee2918531122e211c42982fb03f60702167c9c10a562142020c0411c66000404d8eb5060e0bb4169838b059e0cc4199877f058e0a3c0908cf914920f5420384090692156c2f58492822f06fc12a81171542102c6ff42cb8036025a020c3050082000404d830b05a606fc08b8aa108160b2a182c0410002026c16981bf123a0cca165c0010082026c15ac55b0bd609560df8e8a840706ec04c86d9035506ee48b86d9038106ae0dd887e8083039402040fd815a155a04cc8730a56283a020cc55071600042ad8561051e287404c82370bd6299416983330356026c05184710082129c0f985a50fca03f422e8c471a22332c0e08243115d010620f8040838317042918a12837714ac50d40fd922e))) (q (ReplayFast.packedGroup 6 0x51602b802100f30da4238807907ad04b600e8369047608346968d0d19c6138429e821b1111045e10f867481cb09bc33a402181ca0082052c3e71881028e0ec820d03a2098a021c5610236265427c8275047a00040ec820d03b600ac0e2801907ba06441878d331a6234e468683f9008502662538d5a809b08ec02640218236008405280a70b89008602b80210236152c13a800100e2026414d855b015a25fc22984cb033a131424a854f04620a042d2812d022e0bf4051412d91ba165c22c8adb136636f44d740a38002028c22c88350a562592051c001034e0ab44ad409980ae046c04c83af0036025400080210a9609d42e082db0146156c20284771359028e000811b00ae00840548099075e006c04a8071025a046c13a82ef014504b6000811b00ae09d42e081ab05b60ebc014801b015a0c4c0968251053e028a096c3af0052006c1538f1d0f0627ac032838118d502a6118811a8133000408d854b00ae00840388275042a04b422982310ab60a0420483cf06aa026405482ff039104b608d8057004200040388275042a046c2a5855b0a9e16ac10340718a9615544f28a65041a04b40384101932a094400c40218042046c2a58604814716942e4870d1b4e17dc00080390a5620ba010c05702360084118826d032a2652010c0a300ae046c1d7801b012a00040a2810118de0d540b68281004105b62a5814b1256099a010c59702da068c0108dc082db169459e83250e2a1c5c36b869705862f1446e4145875e006c153854b05e60a2c04a8267047604060a880ae8147046c2a58057000217040b682db014608c42ad847713a209b44ca818f033212ac47c814511d201e41bb810114da0f3a0bfc6f9023505b613a811a8133070404c411b82da046c0bf8549036a06c212ac5490377127c2e38367037616341ab89e6836b156c2b18605081619ac6cd417f8236015c6b5811b02da05fc16a82551ce105fe02b81b502fe046a12ac001007a148c01c41b58236015c6b580a28237015c0b681b102362e9c2a4855b1b3609540df85eb07b22a820d8c1b102da015c5b08453036a080a10ac2cf0a4614c442941b58b8e0d9c10a84d90dd63c720d8cb61053605b602b816d1ad6015c185816d134206c416a81911ce106c602b830b02da05fe16a8001036a0bd424f8edd01f606c453f817e862b0e341e7430b82da039602b8d6b01461524072855a84bf38ac28d41b5814a029c0da83150a29082e2cb85a51c360646000882f0a6200f20b6c057023626846378f2f06aa07940b68897015222620b6c54902da1fb405487ea82db165c2b182810c79046e08d816d0a62227a0b6c81102371704000819105b6015c10584530136097c0b6811b050a0bfe17e8d5082db209c00081910b820b6c02b820b08a6026c0f9859701a21f6431d80890c921a9c61784e107de0f6c411896f103e125c5be82ff02da3a2a12fc1f30002206429886a10ffe0224617419180ae082c0c885310616097c31389208617240c22c890e8323015c0c8825f05ff209422e882084bf06fc2f4419181a2207c413846308a620946da81911045082e73d82078002206429888c0839300044dc895e835f1c74397869d1c75015e02b86cc821b0ce4126406d8666098a02bc0570416043424f806d0b42327a02bc0570002272a086c06d021a135410582a7191625342a6861b086a0722086c0010416015c03681af0a96272c17785db0cba043413a806c835f152c4e582ef0bb619742cb87fb12aa1c746d381af128a067c69241af95562872036c05700da15240d782070ab6153c2cb871d1b4e1ebc46d4207800222da0d7c06d00ae082c79781e50a92168400085970392126c78b81af0e3a19f40688895040e232a0d7c5c101c2165c0d741c980ae27520d7c8a70ff618f41408ba682db0674076816c82e306bc38e410d8b2e1a9417e810d0a62217418f87da821b200c4c489da80db1f3c02bc20b05fe152c086849b00ae0a9c30d81bb0889015e10582ff021a14bc2d0849b193e14d40b8806d00ae2cb2086c2ff0a96082c0e484d51e5e0a9c30d8c8b0616043400085a50b820b6c01680f502a239040a084530b921c346d38aab04be09442b0425f85de0c4c14f410d85fe072418582a704161354645854b0c3600b44a68f2f18de1be42aa8001061e1e9c2a785c105b6152c30d82a70a6a03d412f81e9086e050408685c484bf17bc21f845304bd096612c856083930c2c0e44105820a2b2c60683b518290c865fd8bfd076235120e4c52f0a6a05c4352887f08ce0722185c27505ff0bfc63783550b82038429a85970722117c1df88131e161f72180c18703e10bfe2978535104d082e105881f0a6a23b2105c20b08ca1164477420b841631bc1aa893e8587251c4ae84b90ff9097e4178984841721a45b041c9967a1c340d7cda714c505c600088390a6a255a0a3c4d50c3613bc6f4820b0009050e2cf84eb028d044e17b81e8821f135479483411bd100161b280048207153446240b7929e0bfa050c2b10586050a002c4d506da15e2000c0b70002001408180a1075e16942a4855b0052383c2b1873b04ea153c1408a8508ee043c1ea81110816044c55084c5033a04d424a82c705f2045e2fa872f0e6e1b1434b8321022e069c4b989a8822f116456d89af1b5e26ca089c47707aa102c55081351ab5) (q (ReplayFast.packedGroup 6 0x12542f785eb0a9e09ac4ca84090aaa0f5454781351b9e00546a58ce704363312035c4c5092a10c419a81070a3e132c03585d7026a10cc1ea406b9926132c0df8431020e147c262849d092a17bc2f0869f00d619a4140854f1bea32ec21983d5006204d408e8ef7000e17142aa815d058e095417c815b0f22168c73288ea82bb015418985bf078207d41b1829f02b910ce20489f08863041c26583cf081206fc64985c51be910b637d8664871716641c54427810229121f7c47f094d0f7e416873311490f7671083d989aa16e47158de887a726fc2ba40058b7a167c2ed8005052e295a191c4730c3107b60f781ed00590a2e2c0858f05160c8a1e2cbf719c6088469b43c38a92156c78f84051dde1ee21cac055009e3ae21bbc37710390d2e1ca855a85ef0bbc17b85ef07860e641a580ad02b90f0e4b3897512b20e0c41f852d05e60b6c6a542e7861e0042074c2e701d10f067a48dd084130a1410443bd87860ea460242a5854a35c21ddccf7181208846b841a7834e056a1dcc40b1d910056446888f09a600521dacef910c621b443c84171e9d0eb6142863c84ab160412a432d958e279a00ac87910fa005444742538a92167c19685d904a50d2e5138349072e0d2c24943a38a92075213dc5bd18de3cbc087805504f50e8622d8f5a82ff05fc6c5439186a2388c27743738f961cd2043c373010d0e2e2cd890287030f6c628437d87b6335a170c2fb05c22f221bbc1e711290d5e41181e711350af615e85f6864b0d7419242cf8bfe0b3a19ec37d0cc90cce20b85b30ae50c9623085ad07061e7a190c41111e108ce4938bd11211008e1198022818b376c06840bd818a02f45fe43158afe3282185c02b19450c16014815a85ff07fc49442cf86be10c2161c0891e0d0b06293860c8557150470841478faa051a14dc5af196504a6094857c85330a6443d428b85760b42114c2d3045109f632b8e3284db000463c40a985ee02a212fc54908522e9a043c58d010e1e1a12ac58d0b0e1842129ca210865037e06f862e8493157c2574225837e2a8210bc471084d0856553813c841702b41ee4209849219bc4fd4207938a0f6c4dd4203842e0aaa0fdc1e7023507a620c886e83bb105c22a8f40816f02dc442887908aa21b20edc38308d107466678706839316bc2d68a0e828b05142b441c78b321c4a0e0c969136d06d62cc8b08836337bc1c041a7846a37ba0d1c2eb1bde0c4a0c8ce8f0ab5063e2d885f50de61cc20c0c33d060624e44bd417f98420f0c3b98c1881f303e41d6817f1afa0e9c6bc40f981f20e8c6bd83a91aed05fe1d983a11b0905b66058d6d075635a20a8ccab04c505161ad835913fd04b64b582fb05fa24da091c5d90609046e2cc84e4822f1c641c940f7822e03dc1e283b9077e303a08bc0f7022e0eec1d98c22822f304c1e08d7c81ef03dc08b83b5076e309a08bcc1f077a365a07dc0fb17d1041608284fd09fe3532082cce709f633ca07fc3eb189103ee67383ab19d503de6bf8d7b0786304207ac327046a235a072c105095902d605a80e507860ed45fc40e598060edc6a140c18642030205cc5250172341c5fe40c1980635641d58d4a81731e4c1cf8bf8816b35645fe83bd1a7902a62ec849903d102960038c788147134c2a88504812b0f4c47e845d1201006607d80f5053a08cc00c8380810f03fc07b89e6810b176c388407989ba048a038c49d10c101a616080b480af0eac034404d85020212021c0c1010d00d610c80348043152c32e400780ae00840218255000e168408d80010b8209d416d804d061e06445ac82010405013612a85a10a963e3c1014043823600842a5805703aa046c13a80070042152c021804d050207ec2ad842d0c09013613a85610a9e082a021c007023600842a585db05de1974101400d86ce3c72003c11b04ea00842a580570faa13e42d080010b820b6c00382f7093e05fc0218191061e2d6400640438042046c2a581dd000d00362ac8042800f046c13a85c100020b6c010854b00ae1f5427c80a903220c3c699800d000e155402182571d5e1eec62083df00f1010e699854b047a1c9468e80a3009a031467181c504de045a003cd3304ea0e742b0825f1a720a347578e2b071e0fe40578c4119c6060405c800717ee0fac1f383c91cc2358a006c001023609d4054830f0042152c02b87d50322170416d8cc300e21c9412d8c411a6602e41298d0d008615542e2818109f20254671821b001a0f9c1fb8d311cc234ba04ac001023609d4054830f0042152c02b87d50322170416d80710e4a096c6208d3300861554106802b07ba01e61f38d3080e3010c2aa8001023609d4054830f0042152c02b87d50322170416d8cc31a6613e4038828d0f760f7c6988079012a0292038c23d1a3a028c02680c5044a338c0e280e48087000408d827501520c3c010854b00ae1f540c885c105b6330c0968001023609d4054830f0b820b6c010854b00ae1f540c88d331a720fe42b0828d09f201c40218095132a338c620818104fa086c0e3807f017218aa096cd391986152c3ea801d025a08341048d308153008408d854b00ae1f5400080a9028a38ac4f28101053a01e40fa4145823602a414682ef0bb600842d0854b00ae05fc2aa8559132a051404a8269046611c40a8843b062a03d20a8c471129a11041b081510059) (ReplayFast.packedGroup 6 0x49c67c815f027a069c17282ed1ee9049e0d680e08067048423c81ad01c20154027801b09b2163c093876d046a00cc0af41278242135c0d6846d0eaa06ec063812719f204f2093c1ad024211b400d84d50a922d4423c8187018e167c09384c905b6161c14581930f5906f66d684f08243061c09041bb835a061c06385490b3e06ec2788f1d0b0e163c2c08049098e295a0ddc307035b061c0638aa0834b086c5e14199986630e410c8bc6830f2bc40ca8ea882db1544068406b845a01aa063c0c70a92167c0b684c30ac606646fa8257193e17c47ab8186833315240b68563098613042cf8329057e061e1e1801082db152431281218a9201742ad40c78a92031c23c8b88818f15242ad8187037e06b40de819d02da017423b8137027204842368f2f0a9e167c05287a9126216b40cc8c9f041e0c4406382a300060b1c64081ff05ed066614887a9014a3cbc10789790769061e2a48624830b135c27a40d981b2247a0bacc570e9a14ea0b6c4c3097e017202dc05b10ad030e2298df3138d00962d7841708aa166c73c878d0dfe18ec3808e73030a030c36083f904fe0094227415b9cfe0dba08ac0ad014e25fa082c0ad040903ee0b683bd1aca0ec460340db86e635d206cc04101a1032e0ff8002818f215c508884a8177317c6328219179902562c684eb088501ce7868f3501a6015439440618b723cbc03083dc80df26545d3406985fa3992030cdf30a923cbc63784d506d60f1c180851c80b7221416a831f0fc1010e4a98688806f15946ce403391ae0c240ad400f85d208ea001cceb019633a40018c9907ce0f9461a8ce5009e1a8a001c0cb19d2000c1fa8cea800733bc0018cf3081605d2001c1a5001e33bc001803719d5000e0348ce304fe06140658ce90106010c630800317d2016c01980bb1c5e0452001c0c719ca01a4671827f001e33b4677809519ce01846758185019633a40418003018612d43918163158901a60078ced19d6000c677898719e600dc0348ce7019633a419f8cf11c8639ac356807280d3000c034403799da0e741d983a719ca25f4673400f99de06ec082800f030e03ec2a98c34801f010c6308cef04022fa401980bb00de182c30781e30376339c0c38c35009e00dc63d8183032a003a01bccef03c6061c61a804f020a23bc0dd8ce7019633a41fd833f008631841008be9006602ec037860b1c960e1c2d9860f00c2114c0418003164a2c8c5938199001e00dc0c28ce301c639044c382c519e60d1c280802d038a17e406c80db0e161072007c0cb19d20fec030808300061a6400780af19c2102c67984271d46337a100c1e3020a000c6c1410583c60e740658ce90376339c19f83fb0086318400183cd19d62fa467880c3006601bc3058e4b070e04140ca89f483c73394063c0cb018d06ee0658ce90ee23bea0d2c187186905d6001811f832a02ba084c265040218c2065c3a519dd03265d385cf197d031e1048cea812b0f244be4075812a08ca02bc64d05060692009ce4b1cb20e140098108808733ac677804319ca015c06382891869015e6758cef008633941448074808733ac02b8042818f000c51f407582ea30d2034c40708a1003e001800f04e233cc4c38ce28087000c021405799d605d412a4043947e095201bc1850306338c0348c7a800733ac01b8ce707ee061c61a805719da031c5f480c91932032c6708cef0376029c03a81150006010c6718b031a9e078a021c05b0086047a03acceb006e339c1fb8187186a015c67680c717d2032464c86150cc20dfa01bc03719ca031c5f48187186a032c6708cef03760d0451584f919e2087403a86130cb60e7a01bc057018e061c61a8ceb06aa00dc1f28ce907ae17ea0c3c32f19dd031e67580c7186a061c19a43538cc201ca19ac3eb19c9015e6778057186a0cbe67583e719d20fac1a98ce485130f9c1a98ce880af06ec06380cb17d233841978ceb19de0cd467380c7019232640658ce107ee06ec05880a70c2618543018661082612cc10e828903c6338a01bc0c717d200dc673833b019633ac591821d00ae15842a78f66866b33bc0dd8ceb0ee233946788335186a031c0658be9043a3384559861307ca196c674834909f20e7e0038538866b33bc3b88ce507d633aa197c07519e106ee67580a7073a06ec67683b3074e33943968ce6837706ec053832f0c9e3392197cceb076e2fa4063825587d630d2104c3e519d106ee67580fb19ce0e7c6728187818e30d467580a707ce3bbc674415d830e083208fc6a906fd047622b87a0820f06ec070406b85f6082202ec0a500d6132c02e8107120e047c26285eb099604742b1832f1b89047e30c8117822e03da08ec619098a17bc2f584cb13ee158c6f98dc5023e16142dd819111de32ec64981a306260472083c69f1212131424a891f08323224241405d820e0574496869f098a01ac083815d11f6051424a854f105a247c299805d01a10576035869f06de13142f584cb0c32158c6f98dc50b760cbc08f8135032203dc4778c93062632bc3a9411d90821d4a083c4c50bd62e2403584c50bd63cbc2b18f1d1b0e1c641c988fa80d713142f585630996131424e84310d9e06f464981bf00d6029424a85ef0bd6153c1488107132a0dec2aa83d5151e04d46e780151abe33bc10d8cca820f132c262849d08621b3c649806b014a)))) (q (q (ReplayFast.packedGroup 6 0x2bbc3e187c90ef2294c2dc87390f6d09c63c0808301021b2c00882710f8628143bc427185221f5a038c0710e7a034c041817915ca190c361865084cb382c3c0417b8b321772069c0d102f6034c13280810ebe2ddc3b142658d061a14370864915de01c4069876304e21dd4104c01100c10816038873c82f705e4177878100e2288c0bd87450e4e152c24a87d315ca191413f417b85de05ec3c0807114461c9c24a806082f701c417787811446020c040817b0e821c9c2a587c705121de422a842b0d661bdc4e1835518de1d0a0bdc08301022b94323864b0dc209da0bcc0d30ec501c63c080d300e2081416a876302f208243af82d701063b1c17d8d3082f30824041807f04ca0c3c14182950f0a0bf46258b7302f205ec041808119021e5c60b8798852b0824141830f01060bec5b9808116ee1a1c2ee42838f2a1e24746867f0fed0826117808104120a0c3ca8295061e1e1417e8d14852b0b5c688428381020a0c2d782e30ec50a0e3ce808116ee1a0c37086870f8a020c04082778a8e159c2ee4209846e0816102807f0106082414a8c508413082403f820501020a5461e4209841209dc141429584ee129a104c277094e0824041807f040a3142148c5990c7508160bd8205173d0a0e67d8b8c840b25842ed823b010602045a284031695034e0698781023b11e438440d381a601843c0811d0e1211cc3d9847b0f4a08143de411d8e1211cc23d82d905061b1c35f876f0ece1dac08e8ef50ef10a0e0418a531b421ec2069c78100c20a0c06942898932125c39f428385da18fc3dd87090ed611ec3b782050ecd034e3af80d3010602046cf80d081a71e3c04180d10eba0c0c7a8848b01a61de213fc42b0f8909de24c85d9173d09c6572873c84cb176c173425f900e25644d286bd13c10956182829e844f364462c83e71b2d081e2f5823b02a107ee4e282070f8d008e01182d4834b133c29381fa833306640d28bc1044230b20d2c227034908e61cb8e231e4908d61c98e2301ed08ce179872684371e2c347889284331d3c5fe42098bb62e7c1a78499159d00ce70580331032206c239881f01b611ec40e403388f6152416c84730ba209d4019420586b20c8202ec05d18ed064e26e899e81d3064c07441478b7a051a069c54901a508062a88f6683c7072c6d940d398de3cbc069834107b107867078af08377134c19941b7928206b61288562834f15342b14061824209d40304187886e0dba090c1870242248c30c8453034e23cc0d689011d323d3a0d6c1210646248a0d3c121124634ac0c341218242069c0008927104a14b413b88f2834f04840d3892711c622fc17e85b514c61cbc39886b30cf21b7c412852d0a4e07fc6f288f312420aa42b882ab1c02243448085810f720d543a880d10892154428341a78a562092090c121030f029449341219c16061c479890d070622fc030854b09f206440908824830f238c13b8825117e050e05180d080c3029449381a71246061c0a1859900c224820c3c0a51a32249a0a1c1a7124602944938619028611cc48041438286234c14a88bf01a2069c491889d045a0294493890d082e16dc030892109a21b9c34082de8287069c4918187124231bc1aa80a5124e152426a81bd1e5e176c30c84530b7216745638bdb1c420de40a1841516fe24020c3c2d5034e248c44e87f10112137c05289270b72209471881f3030e0d6c2998c331e02334a0d3c4f901a2227441281ad11e614b40db8549034e234c11681bb0c360d2c48683831a36078411c41bb81a2134c480859b0aa22bda0d3c549104a23cc29682d5034d06de41281ad11e614b40688921172a376a0d6c82501a206b44908b950a4e376a0d6c0a5124e034415589010b36280a0d3c8f3113a1fc404484f9121a0e441c18c4f0c5a3c0407241879c0223ca083c549020d049e2dd8e108243084c23440c78c3203062a48c6f01a60f1c1a083d91e69024e48f8ecb1229015626881c680530b043458c708023031c00884951d1600442a4812101821254049859f00aa00a400f861b0482144464f8e2080ab004424a85490242030424984a3018e18147978c6f00aa16a41b840c18a9233fc06040938b3e1524008812301520bd4049812704f6097a093c127012600442cf854902460bd405485d90ab62e9c14c8e451b35049e2a48011092a031c7458120812700442a48495018e132425181b7099a167c7c7812305ea0c3c05285630c0a024c637815d0ee23ca42dc82db126a0f144164121883e2d42060c011092a031c79d84c88147154405181cd0f5d00460908dbb002215fc2a48581024211b40d684ef1e2206f4060812708f20b6c2c28b511c8a036664480d91261030600885810181057e2a480338b023d2a008c1ad0a920484236803309de06f47888127024206b42a48033034e00442368b5108f206ec0c38e630b3e164c15782da8023048423681ad0a9200cc2778de1034e2e44008847901c22d442cf859305b60a5c0af41a7806603060908479035a03842a484ef08da06f41b88341172206ec2b180c119523bdc00388fa824f11b42a48f850a2100ce09085870b3e163c23681ad0066295c26a8351056602940908479126206b447d812108da11e4068891f121224541ed8359070635ca019c0c70376048423c858f09b2006c019854909ee07bc02884d5041e) (q (ReplayFast.packedGroup 6 0x3e0028011011e153430280ad12fd001e008817c800b0bbc13a854d003213c42008007000a003c08785850b7216f400b83411b86158412881a2802f0b6c00180a50a3615540808d5f105a087c690400f8032001c002840106aa153427882ef04ea004411e8391001e0294019802f0c36013c0d680c90ac60bac75782930b0a39042e88df3018604cc09c8017016602fc68281ff0af5005e0598eaf05020044052804f017e14b447788b703fe03340328c9b18c62fac00b8c3680cb16cc27d8068809f0b6c23e89c7106224c2019c275001e349c088400f800e0064200854d09e2176c008859f052e003c019861b068a0d1c56b8a2f056e038423e88e9028100ce186854d037a13c417785db04ea00442cf81ed0066053407580e301ba1224089828d1e46096413340338a9a06b4278400f852e153400c81b709e10016153820f054e08342a681bd08020a9c0024007800e17cc007815500dd003e04080190022171c06f40078102006420083630b8e0a9c13a8033000e349c0b7831302aa01fc0a540078032171c1d7815700fe0064019854d003213c42e3801104ea03ec250829705f210040de834f05de176c153859f001e013c1408101195215640bc840d000e0f1c113404f9f1a01b2019c40106c600be2a681bd09e20bbc14f8251034d00662a6858f003225040d6808709aa00bc05283af02ae003403f80d8805f163c26a8019010e082413a858109ae176c2cf858d1282062c052804f1c1617446f9813b0a9a06b427b8139026611cc11e8511020600bc05f875b03320a9405d81650065013e13a8397054e00442a684df00ca07bc27b804906da013c23e89c71b3a30943bb817480cb24c41cb806505a20b6c0588d4904bd021e00c82ef09aa135c2c0858d0bb60a9c13a80110a9a167c11e8163029e1a440a6802f03de02441d7808709ee062c070835502b601247058df302e6114c07f8033120203c40e08f530d6100ce019827905fa033a019c0330eb6022c0cc40ff81fe0382019c033109d03fe15280be803309d40a48d27014e0bbc26b854d1c1603fc00c815705d207b41348ac509ed03fe0708081829a0eba00cc59f193e004400c83a3094100662c085db0b3e13542c68149031609d46938e0b193e029c17c84d7002215341a5801908a611f421b8f1d01fe1cac0404019815a09d405380110386167c64f8d2709ae153408b855d00e2077c00c84a0822f16042ed859f09aa16340c580ad04ea029c00881c31a4e382c26b858f05de15342b1807103be045c00c81b1103a271c0d6877682f324c40fd831b0d1a369c15e414b8aae0c3405282110101052626a854d0c0902fe00880bf00c104662d680610ff223ac46c816d1075044e76a81c30279040e7bd8ac481ff15341d18ed50022129c30d8dc304da05fc47d40fb802201d206fc59f0942327a000c54f01be000431a40df84ea242446c891f05c223aa06dc0a5126102ce2e788f70a920e440bf8105022101de07983550a9201c4073801100ee2074417808505e218e40d182930b0a37cc22980b3019e07a42da857309a6215443b80db110501de2a4807101ce32bc2a480710a5a0e6c06f854900e201dc0088499094e05fa079c54900e2039c03b84ef0b0e163c06f85ef05d6039442040e780ee039c07d881c81cf084c00880e70932129c1dd40e787fa037e2a48113085101fe17785db00fe1c9a058c2db0161033e0088835006620da066c1db134606ec4cd40bf8066208205bced51b0613ca059c011120200cc432407986ca0612038c5cf1b0e13da033c59f01bd0096038802480b701c4753404380e217e201ac4d50f7216f47978423054600d41b1836b139e3914276819301d603ca01ac38f006a16f42cf84d500020f1c2ea8f2f08460a8c1b1836b139e3914067806705923cfc0cb80af05f2000c1b38c8903da07941ce84df09f20a84008865f0a6e3dbc377805b1c9e229410f81e2806b135465f84d5006a05240188193019a0f4201ac4d5006a0f1c3dc403580862dc42de84d50b3e144c3c8810318de13e41e48c03073a010c28980030542356405f8035199a0d9c6ae85d5002202dc6ef821d1a2628ec0e58c491c9e182c05940438b7a123403c8d59071a398407383c70792010a073cd5307ca350a021c4d50a322dc42cf83d706d6010c4d380cf81ce0d0a066c4ed05322dc472280eb134d032e0bb82d48163032c498407787323a3c0c880a713bd015e1ad83f2809b15240a5402380461a42009cc3b009a090c660400b8016154c2fd8ef68017352c07f8d5907ee033465380cf1a4602c42a9807702f2357425a83a7103a068408c8c830892002c0c1801300ad06866538c4918d206844c683530c4105e607f8077019a329c0678d230aa631240928131190631a40c18d5f034205e4560831706320a845208d368343348c624823d048a3bf47688ccc81ff35646c18d430aa603fa0bcc5530262312474081a118d1032e4b380cb10f105a62d88c1c81a73c6c77140838ff2022445240818daa24c203fc011094101c6052817900e21d643a4820500fe02040b486490d2a3afa040c205033e018404081e700221dd2040c28500fe020412383390d2609940f5875c80e301c403080d30106020413886fd0d961bb4008848701a6020c0408c530f9109c63c080d304e21bb400880830102) (ReplayFast.packedGroup 6 0x2bc6a08447091e138c09e40af9542013200ac28d015e152c1778091002202942ed802101a2134400a811513ad005600880a50ab6153c2aa80db0a4e0052084c10904ea067417c80051a161c0c07f4109831a09d4188406f8456034400280a509a2342c0fe8af680030c5c09080011a1603440528123062e18a435784d10212005c1d0806e821303440008d0b014a048c31486e10bba192c26884710272019c0848dbd003a007c1b48415042d04e65be80ed02ce038a037c099020a036403787608213034431b872f0c761b2c1778067027204ec04c80d91dc6298c18f822b02120be471382548277382403341399dda0412099c12d0201048e0008d0b04ea040409180ff025b345c07e41238002046668580d10202053c59a80668127019c06880930d921b2c2d783db0dc21cd42fb8e350a8d00060838000814b02944964117814a1c7a000c0a50001020e0528082812702940494015814a005208ac0a518b9044e0528f6a822302944f94109814a259a082c0a514190406052891481ff029447540fd814a236207dc0a5118d03de052890881e7029445640f1814a264a075c0a51001039e052887881cb029445240e3814a1fe206fc0a510590366052880a81a7029443640cf814a2022066c0a500220d7c49640b5883e019a005c0170266002c05a40cb86ce1ee4028832c818f03dc00b40c38eca019a060c49300cd02fe23a87088177115c00b40b98742005a059c411002d02c61ac801681530d6c00b40a397c608fc5f940a188ea005c00f894b01c9026605289b4806700cc08440918066048a047c03302ed022e01982ba811300cc7c7408780663772042c033065502060198f1680e300cc344406d806617c2034c28f1ed9019e033806880d702e400b406780d6019c036406b810201b445e8943104601c4068808511360d5c16a806b11a1021604288d10f161cbc2ba890a810b152c0308071010a23fc48584e713850206411808100fe0342040c91b00da2814068806d0c3216e418b81211c0211cc00b890b11fe14cc0ee407f8a4e028a038c071002224640388069014a166448f894302e222f203bc35d002d01ce0198c9e80e301c445e806900c21af43f7407180da001c48c80610b7624cc68c8e0111fe246c4858325002d01a603488e080df067c73683bf097501a6034806d814a247a034c70908f23d4400b893b05b2018448588ff000e3bd448c83251235019e003891880cb16640bd8dc113ae37543038571040501661af8484809f02941ef404d814a0512019c0a50b3a24542ca85e515fd00c60698bc88033079c1d64017802e001c47a859900322bfc477402f8b32151200cc017000e006447b854b112a23d40d2881c8033005c30c859d000e23d42a5802f08a6032c00c88db112a1fa40bd80890ce63c1c40e402f8bda005c2ef85eb0e4e006446d889501a2207401788f503ce01ac465402f8bd617b400b85df1cfd0066017881d006223dc2f685eb0bbe005c293801880630b7400b402f802e001c47a85eb0bbe08cc1bb81f305b2333200cce7f11e9005e05288fa801704ec00540138a4e09ca007cc3b002610bc61f4007801e24ec0038f5105b2057c2e8400f9c16001c5d380c71c99001e002802f0b02005c007854d174e01c400382a709aa083c6f98279017d005e01785811c01001e01784d509ae13ac00381e11959001e0178007174e13ac0268af109aa09d407e83111c1603ca003c02f0b0e16040038ba704ae32046f9801108e61282003c02f0b0e153426a858d04ea167c0548007190200142b1803109d6005c578854f154e00640a989950cf610241458cad00e203940b488b680630a9c2a684f7072a081a003c02f0b1a17bc0038493005e135457884050aad00be2a684f1124a382c0088031005e001413a854d08020d5410482a7006638041b1830f0b72083c578854f1c1e003c30281ab00b20f3402740599c020f542e680bf000630041108d5e806737840398af101fa0562018c54d00620c543a3403188020aac064854d0f7600141538275002210dc21d86191be608e410784a70b760c3c1c9881d10820eea017c005002210040178e0b0a9a016413a83550412129c18780330c323714018836315e2153c70783d5026a013e1c48181025a00d622a833c8063186401840339c1611ec0608031819209d4187854d009a158c03b803901cd00be733899c8033135c153854d03da00b41ca84f6802f001400888d3014a000413a854d0fce232400b859b119a0aac46788cb08b6104476984bc802f0044469831f05fa382c4594001800a09d40088001023224c2000c017000a0a9c2a6859f09aa31bc2de81bd0032146408787d50002106c212401984ea1534153800f002e0064158802f0be61f544a88005002e00440078f2f18de153426a81bd0b7a0a9c2cf84250002123412c864f00ea20aa017c01905720ac4797803109aa16f413680110b3e038447d8e63028e11f44e38067027e1d340d5834c803313540de85bd1e5e31bc0088035021e038401882a3006a16f426a859f028e11f44e380670142109404c401784ea001416d80a5001e0c3c49a8d34801f0654008854d022a12ba003c275002215340038f2f0c0a02b40828248800f15344924005800a001c1538011013e101c2058757041d001e0088005000e003c28d840b013d))) (q (q (ReplayFast.packedGroup 6 0x140068015012202d4025810100c2020c0598a810171003600a8091016a003c2e3800d09b2135c04a83ed00360062002c015000a003a010c00f002a0084002802d009e00b4704404f802a003c0028011020a03640cf8e6d09760e8c090402d801e00441f78083005a2a247808c6e805b036c75680d0804300540078011000a0fbc5dd813c801f04040168119001e0082016c00101ca02942cc80870043002c07f400f814a1664096400b802a1dec00a8275001600b403c804f03e6003c02a85db01a2019c03483ef016a027c01085850b1e01c41dc406986fa01d2010c2ed013e15544f280210cda0bac1938bec80cf08bc0b54055801e00b46858066801f00b413a804f00aa002c03485bd001e0a0413e80d11a1618f46d9822d01d5003e005802d002a09d40f9805500f201a42de847105a6026c00788ab046d019e08080fd053603ea02ac275005a013c05280d109a2019c685806902262d4c314805507d2043203cc02d014a037c08a80a9014500b60058549002a09d479789a104f603846378f0109aa06f40ae8ac703e2043c2ad80810b061554777802d07de020c042406984ea0392028c0a9036900b60488240801709d40168015011201a403c80cb00a210e40054051805a005403c8069019615240288ac713ce016405b85cf1ed901e60168015001a03842a48079072e01a400880db0e0a0404088808f02120182047c061010602cc53c86fe810b0e040684069811e00b400a85490112024c1b380df06da0cc465f84d900d2083c03e856317c203d4042408f805a00542a4808901260d9c0708ac703ee075c0648081010b00b400a85490112024c1b380e1010a158a040c2ed0102025c0484085873600542a4861b0022023c0488253010a0852049c0150a92186c00880c3011f034407c83ef07b6364a044c0db002a15240ea811b01bd01d605a80c0805b036c0528d0b01a200b413a8092805b036c293820101cd006e057802c8033024405a80a0802b0054644863b0c6e03dc35c872f020201844e186651e8e029200ac0d101ee00440a380150036040420b82cf0149005607f80150032018464480e3033e01d200ac0ff002a322404480fd05f60004008808e811300040728011014a0464043c0e30c520ce409f401581fe005400cc08900323224099401985e2021a00acc89000200540668001191203cc06780ab1202034c00880a519120062055c6370d1e067c75f80d2803303cc46e8019019d021e2ed8c810231005e0438123002e2ff2043c139180501ce043807280ab015406840a3814a196406840a181ba09041058bbc812f009c14e81d31bde1ad2047c0e51ce615b408b80d0811302ac24f8c890e3a1b0c5e4849f191217ac04480ab01e2237417d8e730ad6120a03ac06100ea39e2046c195020d0226044806780020b52019c0dd0d69006e3bd8033017e03dc00d8033044a11dc0768f1900f6047c20582b48037006c0df82291c81006e019859b017e11dc00d82d301f602fc77380fc8037006c0768aa71de101360588b7e8087010c30b40338ef6006c08e80df0966004413a80a5009e03940f9811500660dbc0268cd109d21b8c37286a70ce6038c07b808301de0fc41278c31049a04ec52585530456028a019c4530022047413a877b009e029402684e901ee092c080401b85ea03b40d481b90cd6006c19b81b3006602344c38df8806703b40d482750cd6025c0538033032a1202019c2f501da06a413a81b90cd6006c19b81b3012e0b4c716401b832a09d40d4828f00360b2c70c401b8c82114c0ca898100ce0a3c0088275035200cc53f8097003603a404780a10149030604880c0822f02942688d0b038e3ac408b41478002013a0a2c1090859050605a8091087d04e609c8d58827b000409e80e501c60044052817b0ce604fe16180de827b000400ac0e501c601840cf86370d1e005200bc3a9002d04ee207801682730eac00b41238762005a090c3bf002d046e2968016822b14cc00b41118706005a084c45b002d041e23f84b081f311fc1f040e988fe0582033c4a300cd02be0ab8066815712640334091892e019a043c49500cd001600381068003000407e8275000a342c07f82fb1a520402002c001000a322413a813301fd0016008827500c203f407f810701c6067c00240318c6e06ba00acebf01bd00161e981008003034400280a51a16134431486e1002a08ac0008ee300cd000613a8001000a02940688015045602ac2a780e301fe152c177809100c2067c10d401584ea342c31b872f01fe005417782eb052e298c07d400184ea03fc2a5801505de176c043800101ee053c033803105d60a5c0574031845600c2057c9e901f500c60a7806704ea03fc17785db0a96021c00080f701a2001405284d1006102662cd89711162270417e854481270294267804f023501be1e780f9002d016611a80168053149c014401580b2005417c8275000a02942cc80011a52026202cc27505de152c037805904c60a04084405984ea0be400a81e501a20014049814f01d20162049c0a519123d54057405981a2001405284d103ca0bbc049806700b20442084cc89021102be057890080df09d40028d0b00de0a04084c2f91b8203fa057c8dd063e033a010c5550ac10056118854b05de176c01080890022042413a8015061a065c0cd82db0996) (ReplayFast.packedGroup 6 0x46c00884f9000e05b401688c1004e0bf4004400f800613e40008007000a240c48781c902da003633280350e620d5435f801f0f6a0dec03740018006114c003801100aa00140298903121e2304000845505fa1ebc085806080131ebc0c787310ae217f2003c02d0006137c0008011000e045400a800905fa1ebc2d887310dbe0b04482807700c9002602888c2800f005426f8009005a0004008800f001a001a007c011034a2264448800f1ae90026008854b002601a42b1805b00ce156c140805d0b46153c205807300123992009c0630b4600b403080d109be000400a85990022134400b801305fa386a009c003002a230c45c80131175005e0018011002e01fc00d88b8802f000c00c8904802b013c0318003022a034402b86588023001401d80150086000c027801100c6114c00b4015800600ec01f804902da149c016802b05821ba436e8600801f0734160400d91860bf4021400b882e02ec02640038072000c00785a880070054001804500fa01e2001c003008a0032001c01d002a000c025800b00aa10f418e843f00a60d8438380ad00d6008c019401d803a01d41a485cb0041007600e8021808a016200ec04b03a100562c1804500a9000e016800f002a000c010804b09660fbc0a0801d00e201f41ea402180060054748800900960e22001c045001601542c1804f000610fa00ac015001f011400740158b520182000c0250002013c008806308a601141c5801502e2005e00b804900ee105c068803f022a1df200ac00100620044022838b009e018c0128171008e005c02480b301620052000c16d1252153c0b68025000216642a7802116aa2862010c16d0085001e01788a08003152c00088291252045406281e7114100062a5803d122200041c58829000e00844fe40078c761ae448289c300c100060008006804b05b40368971006225b4008804512c600944af406d82da230c02780110062018c022806100da20cc012883480db045406888bb03ba22e201ec01f00ba156c32a807b03a1003e036800b007a10fa001c00f00050206045800280fb04bc001407b826a000a036c12b0005005622a8dfd0ea1000e00a806d003e0184059800280e702340394079801610fa038c407001605bc3908421087900860108098800334ec000406d9b9e0002035c0211a4d01a6590800080cf2b8400040639c02000202fc0211481016e23a800080ab37cc00040538b760002027c5b90001012e23780008093008446e4047804226f2021c02111cd00fe010881a80770084472402b804222d2014cd2b0001009e17f88c0803f11ec000401d8c46000200dc4551175005e01088de801300844518e12800f00a43fa40038002124400180071a8a101c6ab40078036000c0538ed5002d000e000800700020074001805f003600542398b97061607cc69e8009047a3514035833b024a04c42a98137008e31fc6338c43194a07d406b803f131a0714021401d8002006c77a8eaa8037000400380011992005423c801b172a00542298b630dfd006e6648015047a006c68f801d1886018c130801f17fa0494098813718fe319c6528ac1039e0a8430f81d90c06000c13781f8803f088c013401d847a154c0008bfd01aa184c3018223017a3bd404e82871a1e09bc75a80028037000400a8b67003a310c2a9825d04b6009c10c800300da3bd410781870056006a00ec001047a332400a803b1dea0a340248125026204dc6c3807d18fe319c6528d3d003a007c06b898d041e0e5c30b80031a8a0cec02d40498002005423980270432000c107802b06ea006a013c001002a11cc013404588e60002020c479000100a6000802900720104003804510422444487852700a10116000800700c2042406880b3028a12dc2a886d30f1624a2020c001007200a424d846b099a04a402c403d8c66000201cc323000100a6000812700020084237800b1c22160c21e83550072186415588e51036008447388b5140200a201cc03900020aac45d88c10b3200f4030819f1ece153c10d403d80020aac46085990c6e1cbc1f188c31b6e034201cc00108de1af4030803785fa042c5314031940a0002016ce0b0001009e1b783cb1a7900860008f510002001c000802700420dbc08e806105b202cc69e40278042015c1ff40219276000200dc39700d5006622a891080170004048849b07de37cc2dd85b90b0a160c6e2849f0bde17ac3848007004e006409a8563001606240d1830f00c200dc1c4801b0071006601080011be616e42f58018804f00046f985b90bd6009c00cc19100320032013c0010e12009c010c0011be616e42f58020804f17ac03d86d08043156c1ea84090e0d006e01e8527105d00662f58dc700dd004630c80008017000430c85eb0022040c00085ef0bd609ac140893300160544048849b0e12006c0568d270ab61ad4000854f1be616141f780270476006401b80608033000449983ef00320e2403040198002001c30c8709005a008400087090c32001c0168599003100b615688df05fa258a010c5990a4e3824488401b800218642f58604803320a400087090032010442a4019943200c441e40159b8a0002008c001088237146f985b9059a003e097805880171adc0078441008a002a007c049001b00046f985b900b1002e02980c6800b001c000c001001603fc00780110042)) (q (ReplayFast.packedGroup 2 0x20a40b6800700b601a401b8818800f000c00088210b5e207c03084550019000600380010012001401489288013000c00380051206002c487400180120184020800900c213e400080070022003c002806900ce230401385830afe017417e808100be33d2007c11b000e00440028143005a2302004c005001e) (ReplayFast.packedGroup 0 0x600140038001103e209c41080bb1391001e00080110052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24762 : (runProg 6 (evenMask 217) (s24762,get4 s24762 0) p24762).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h46 h47 h54 h63 h64 h76 h77 h84 h87 h90 h102 h104 h107 h116 h117 h120 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u13 := (R u77 Z599 77)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s24762 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4977,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z928,(R Z5789 u107 107),Z928,Z928⟩,⟨(R u71 Z2016 71),(R (R Z6845 u28 28) u47 47),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3324⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5173 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,(R Z6081 u104 104),Z1182,Z1182⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R Z7254 u28 28) u47 47),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3593⟩,⟨⟨(R Z491 u90 90),(R (R Z5375 u26 26) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u63 Z1563 63),(R Z6330 u104 104),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2625,(R Z7627 u47 47),Z2625,Z2625⟩,Z3825⟩,⟨⟨Z705,Z5515,Z705,Z705⟩,⟨Z1770,Z6602,Z1770,Z1770⟩,⟨(R u121 Z2955 121),(R Z7823 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4307 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,(R Z5848 u117 117),Z980,Z980⟩,⟨(R u121 Z2117 121),(R (R Z6875 u47 47) u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3380⟩,⟨⟨(R u7 Z317 7),(R (R Z5203 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1341,Z6136,Z1341,Z1341⟩,⟨(R Z2396 u102 102),Z7437,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3649⟩,⟨⟨(R u76 Z579 76),(R (R Z5397 u26 26) u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6404,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2665,(R (R Z7694 u28 28) u47 47),Z2665,Z2665⟩,Z3875⟩,⟨⟨(R Z779 u12 12),Z5593,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1820,Z6658,Z1820,Z1820⟩,(R u126 (R u121 Z2997 121) 126),Z4474⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5102 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1079,Z5988,Z1079,Z1079⟩,⟨Z2186,(R Z6992 u28 28),Z2186,Z2186⟩,Z3430⟩,⟨⟨(R u7 Z342 7),(R (R Z5321 u26 26) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1379,Z6184,Z1379,Z1379⟩,⟨Z2487,(R Z7512 u28 28),Z2487,Z2487⟩,Z3722⟩,⟨⟨(R u76 Z595 76),Z5426,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u65 Z1689 65),Z6466,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7745 u28 28) u47 47),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4087 u107 107)⟩,⟨⟨Z804,Z5638,Z804,Z804⟩,⟨Z1836,Z6717,Z1836,Z1836⟩,Z3071,(R Z4598 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5133 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1123,(R Z6022 u116 116),Z1123,Z1123⟩,⟨Z2253,(R Z7097 u28 28),Z2253,Z2253⟩,Z3501⟩,⟨⟨(R u65 Z422 65),(R (R Z5344 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1470 u13 13) u30 30) u61 61),(R Z6224 u47 47),(R (R (R Z1470 u13 13) u30 30) u61 61),(R (R (R Z1470 u13 13) u30 30) u61 61)⟩,⟨Z2576,(R Z7578 u28 28),Z2576,Z2576⟩,Z3780⟩,⟨⟨(R u77 (R Z651 u69 69) 77),Z5471,(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨Z1740,(R Z6548 u28 28),Z1740,Z1740⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R Z7767 u28 28) u47 47),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩,(R (R Z4262 u26 26) u90 90)⟩,⟨⟨(R u65 Z856 65),Z5691,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),(R Z6796 u28 28),(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,(R u126 Z3198 126),(R Z4919 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z5019,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z943,(R Z5797 u107 107),Z943,Z943⟩,⟨(R u71 Z2022 71),(R Z6853 u47 47),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3341⟩,⟨⟨(R u38 Z267 38),(R (R Z5179 u84 84) u117 117),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1207 u56 56),(R Z6089 u47 47),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u77 Z2325 77),(R Z7275 u47 47),(R u77 Z2325 77),(R u77 Z2325 77)⟩,Z3611⟩,⟨⟨(R Z515 u12 12),(R (R Z5380 u26 26) u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1582,(R Z6340 u47 47),Z1582,Z1582⟩,⟨Z2651,(R Z7633 u28 28),Z2651,Z2651⟩,Z3840⟩,⟨⟨(R u77 (R u71 Z733 71) 77),Z5525,(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨Z1789,(R Z6620 u47 47),Z1789,Z1789⟩,⟨(R u121 Z2959 121),(R Z7828 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4319⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z989,Z5958,Z989,Z989⟩,⟨(R Z2131 u107 107),(R (R Z6881 u47 47) u116 116),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3386⟩,⟨⟨(R u71 Z327 71),Z5214,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1362 u28 28),Z6146,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2449 u107 107),Z7454,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3689⟩,⟨⟨(R u76 Z583 76),(R (R Z5403 u26 26) u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1640,Z6416,Z1640,Z1640⟩,⟨Z2674,(R (R Z7725 u104 104) u116 116),Z2674,Z2674⟩,Z3879⟩,⟨⟨Z788,Z5609,Z788,Z788⟩,⟨Z1824,(R Z6666 u116 116),Z1824,Z1824⟩,(R u57 Z3021 57),Z4494⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5111 u84 84) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5996,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2198,(R (R Z6999 u28 28) u116 116),Z2198,Z2198⟩,Z3456⟩,⟨⟨(R u71 Z362 71),(R (R Z5327 u26 26) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1389,(R Z6194 u28 28),Z1389,Z1389⟩,⟨(R (R Z2504 u104 104) u128 128),(R (R Z7526 u28 28) u104 104),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3738⟩,⟨⟨(R u77 Z626 77),(R Z5434 u107 107),(R u77 Z626 77),(R u77 Z626 77)⟩,⟨(R u65 Z1698 65),Z6478,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z7751 u28 28) u47 47),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R (R (R Z4127 u26 26) u84 84) u90 90)⟩,⟨⟨(R u1 Z817 1),Z5665,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1848,Z6741,Z1848,Z1848⟩,(R (R Z3094 u28 28) u64 64),Z4627⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5151 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1127,Z6034,Z1127,Z1127⟩,⟨Z2279,(R (R Z7135 u28 28) u116 116),Z2279,Z2279⟩,Z3519⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u77 Z1487 77),Z6294,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R Z2586 u54 54),(R Z7591 u28 28),(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3786⟩,⟨⟨(R (R (R Z676 u13 13) u30 30) u46 46),Z5481,(R (R (R Z676 u13 13) u30 30) u46 46),(R (R (R Z676 u13 13) u30 30) u46 46)⟩,⟨Z1753,(R Z6554 u28 28),Z1753,Z1753⟩,⟨(R u57 Z2936 57),(R Z7780 u116 116),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4274 u26 26) u90 90)⟩,⟨⟨(R Z885 u26 26),(R Z5753 u107 107),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u38 Z1931 38),(R Z6808 u28 28),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u126 Z3206 126),(R (R Z4940 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z967 u84 84),(R (R Z5803 u107 107) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z2041 38),Z6859,(R u38 Z2041 38),(R u38 Z2041 38)⟩,Z3355⟩,⟨⟨Z290,(R (R Z5193 u26 26) u90 90),Z290,Z290⟩,⟨(R (R Z1229 u84 84) u87 87),Z6102,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u77 Z2339 77),(R (R Z7290 u47 47) u116 116),(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3616⟩,⟨⟨(R u76 Z525 76),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1603 u87 87) u127 127),Z6370,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2657,(R (R Z7649 u28 28) u47 47),Z2657,Z2657⟩,Z3860⟩,⟨⟨(R u77 (R u71 Z742 71) 77),Z5544,(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨Z1803,(R Z6636 u104 104),Z1803,Z1803⟩,⟨(R u121 Z2963 121),(R Z7838 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4342⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5089 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,Z5970,Z1046,Z1046⟩,⟨(R Z2161 u46 46),Z6951,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3413⟩,⟨⟨Z334,Z5298,Z334,Z334⟩,⟨Z1369,(R Z6158 u47 47),Z1369,Z1369⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7472 u116 116),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3707⟩,⟨⟨(R u76 Z587 76),(R (R Z5410 u26 26) u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1654 u128 128),Z6434,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2681,(R Z7735 u28 28),Z2681,Z2681⟩,Z3883⟩,⟨⟨(R u76 Z796 76),(R Z5618 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1828,(R (R Z6680 u47 47) u104 104),Z1828,Z1828⟩,(R u63 (R u57 Z3031 57) 63),(R Z4555 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5121 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,Z6006,Z1103,Z1103⟩,⟨Z2213,(R Z7024 u47 47),Z2213,Z2213⟩,Z3471⟩,⟨⟨(R u71 Z368 71),(R (R Z5332 u26 26) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1393,Z6202,Z1393,Z1393⟩,⟨(R u57 Z2512 57),Z7542,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3758⟩,⟨⟨(R u77 Z637 77),Z5438,(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R u65 Z1704 65),Z6500,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2836 63),(R (R Z7756 u28 28) u47 47),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u65 Z840 65),(R Z5673 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6757,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R (R Z3119 u116 116) u128 128),(R Z4658 u117 117)⟩⟩,⟨⟨⟨Z164,(R (R Z5158 u84 84) u107 107),Z164,Z164⟩,⟨(R u7 Z1137 7),Z6050,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u76 Z2283 76),(R (R Z7165 u104 104) u116 116),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3531⟩,⟨⟨(R Z462 u12 12),(R (R Z5355 u26 26) u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 Z1536 126),Z6308,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2608 u116 116),(R (R Z7595 u28 28) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3799⟩,⟨⟨(R u77 Z680 77),Z5494,(R u77 Z680 77),(R u77 Z680 77)⟩,⟨(R Z1760 u102 102),(R (R Z6564 u28 28) u116 116),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 Z2946 57),(R (R Z7794 u47 47) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4283 u26 26) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5757 u107 107) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R u38 Z1950 38) u46 46) u54 54),(R Z6816 u116 116),(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R (R u38 Z1950 38) u46 46) u54 54)⟩,(R (R u126 Z3210 126) u128 128),(R (R Z4945 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z973,(R Z5833 u117 117),Z973,Z973⟩,⟨(R u57 Z2089 57),(R Z6866 u47 47),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3373⟩,⟨⟨(R (R Z297 u69 69) u102 102),(R (R (R Z5199 u26 26) u90 90) u107 107),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R u121 Z1276 121),Z6118,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2384 126),(R Z7413 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3620⟩,⟨⟨(R u76 Z574 76),(R (R Z5391 u26 26) u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1614,Z6386,Z1614,Z1614⟩,⟨(R Z2661 u116 116),(R Z7668 u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3866⟩,⟨⟨(R u71 Z749 71),Z5572,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1816 u107 107),(R Z6646 u116 116),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R (R Z7846 u47 47) u104 104) u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5096 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5978,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2177,(R Z6969 u116 116),Z2177,Z2177⟩,Z3424⟩,⟨⟨(R u7 Z338 7),(R (R Z5317 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1375,Z6176,Z1375,Z1375⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z7491 u28 28),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3713⟩,⟨⟨(R u76 Z591 76),(R Z5422 u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1659,Z6452,Z1659,Z1659⟩,⟨(R Z2691 u56 56),(R Z7740 u28 28),(R Z2691 u56 56),(R Z2691 u56 56)⟩,(R (R Z3911 u26 26) u90 90)⟩,⟨⟨Z800,Z5626,Z800,Z800⟩,⟨Z1832,(R Z6694 u116 116),Z1832,Z1832⟩,(R u121 Z3046 121),Z4570⟩⟩,⟨⟨⟨Z88,(R Z5128 u84 84),Z88,Z88⟩,⟨Z1114,Z6014,Z1114,Z1114⟩,⟨Z2245,(R Z7032 u116 116),Z2245,Z2245⟩,Z3491⟩,⟨⟨(R u1 Z395 1),(R (R Z5338 u26 26) u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u76 Z1439 76),(R Z6214 u104 104),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2542 121),(R (R Z7559 u104 104) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3763⟩,⟨⟨(R u77 (R Z646 u69 69) 77),Z5452,(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨(R u38 Z1723 38),(R Z6536 u28 28),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u120 Z2908 120),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R (R Z4191 u26 26) u90 90)⟩,⟨⟨(R u65 Z849 65),Z5685,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z6779,Z1871,Z1871⟩,(R u126 (R u121 Z3156 121) 126),(R (R (R Z4905 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5163 u84 84) u107 107),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u7 Z1145 7),Z6073,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u76 Z2287 76),Z7195,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3575⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5359 u26 26) u90 90) u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1553,Z6318,Z1553,Z1553⟩,⟨Z2613,(R Z7613 u104 104),Z2613,Z2613⟩,Z3805⟩,⟨⟨(R u77 Z686 77),Z5511,(R u77 Z686 77),(R u77 Z686 77)⟩,⟨(R Z1764 u102 102),Z6586,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u121 Z2951 121),(R Z7801 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4295 u26 26) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5769,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),(R Z6840 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3317,(R (R Z4950 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4996,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z938,(R Z5790 u107 107),Z938,Z938⟩,⟨(R u71 Z2018 71),(R (R Z6846 u28 28) u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3326⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5174 u84 84) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1187,(R Z6082 u104 104),Z1187,Z1187⟩,⟨(R (R (R (R Z2318 u13 13) u46 46) u47 47) u61 61),(R (R Z7255 u28 28) u116 116),(R (R (R (R Z2318 u13 13) u46 46) u47 47) u61 61),(R (R (R (R Z2318 u13 13) u46 46) u47 47) u61 61)⟩,Z3594⟩,⟨⟨Z493,(R (R Z5376 u26 26) u90 90),Z493,Z493⟩,⟨(R u63 Z1566 63),(R Z6332 u104 104),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2632,(R Z7628 u116 116),Z2632,Z2632⟩,Z3830⟩,⟨⟨(R u7 Z710 7),Z5516,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1773,Z6606,Z1773,Z1773⟩,⟨(R u121 Z2956 121),(R (R Z7824 u47 47) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4314⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z982,Z5918,Z982,Z982⟩,⟨(R u121 Z2119 121),(R (R Z6876 u104 104) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3382⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1355,Z6138,Z1355,Z1355⟩,⟨Z2429,(R Z7446 u28 28),Z2429,Z2429⟩,Z3651⟩,⟨⟨(R u76 Z580 76),(R (R Z5398 u26 26) u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6409 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2668,(R (R Z7695 u28 28) u116 116),Z2668,Z2668⟩,Z3876⟩,⟨⟨(R Z780 u12 12),(R Z5594 u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1821,Z6660,Z1821,Z1821⟩,Z3018,(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5103 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,(R Z5990 u28 28),Z1082,Z1082⟩,⟨Z2187,(R (R Z6996 u28 28) u104 104),Z2187,Z2187⟩,Z3451⟩,⟨⟨(R u7 Z343 7),(R (R Z5322 u26 26) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1381,Z6186,Z1381,Z1381⟩,⟨Z2493,(R Z7522 u28 28),Z2493,Z2493⟩,Z3733⟩,⟨⟨(R u76 Z596 76),Z5429,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u65 Z1692 65),Z6468,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7746 u28 28) u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4099⟩,⟨⟨Z808,(R Z5639 u117 117),Z808,Z808⟩,⟨Z1837,Z6718,Z1837,Z1837⟩,Z3079,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5136 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1124,(R Z6024 u116 116),Z1124,Z1124⟩,⟨Z2254,Z7100,Z2254,Z2254⟩,Z3503⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R Z5345 u26 26) u90 90),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R (R (R Z1471 u13 13) u30 30) u61 61),(R Z6226 u116 116),(R (R (R Z1471 u13 13) u30 30) u61 61),(R (R (R Z1471 u13 13) u30 30) u61 61)⟩,⟨(R Z2581 u54 54),(R Z7588 u28 28),(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3782⟩,⟨⟨Z652,(R Z5475 u107 107),Z652,Z652⟩,⟨Z1741,(R (R Z6549 u28 28) u104 104),Z1741,Z1741⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),Z7770,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩,(R (R Z4263 u26 26) u90 90)⟩,⟨⟨Z859,Z5693,Z859,Z859⟩,⟨(R (R Z1923 u69 69) u117 117),Z6798,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u126 Z3199 126),(R (R Z4921 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5027 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z958,(R (R Z5798 u107 107) u117 117),Z958,Z958⟩,⟨(R u71 Z2023 71),(R Z6854 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3351⟩,⟨⟨Z268,(R Z5181 u84 84),Z268,Z268⟩,⟨(R u120 Z1223 120),(R Z6090 u47 47),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u77 Z2330 77),(R Z7276 u116 116),(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3613⟩,⟨⟨(R Z518 u12 12),(R (R (R Z5382 u26 26) u90 90) u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1585,(R Z6342 u116 116),Z1585,Z1585⟩,⟨Z2652,Z7636,Z2652,Z2652⟩,Z3854⟩,⟨⟨(R u71 Z736 71),(R Z5528 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1790,(R Z6622 u116 116),Z1790,Z1790⟩,⟨(R u121 Z2960 121),(R (R Z7830 u47 47) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,Z5960,Z1023,Z1023⟩,⟨Z2136,Z6939,Z2136,Z2136⟩,Z3388⟩,⟨⟨(R u71 Z329 71),Z5227,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1363 u28 28),Z6148,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7458 u47 47),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3690⟩,⟨⟨(R u76 Z584 76),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1643,Z6422,Z1643,Z1643⟩,⟨Z2675,(R Z7727 u47 47),Z2675,Z2675⟩,Z3880⟩,⟨⟨(R u76 Z790 76),Z5610,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1825,Z6672,Z1825,Z1825⟩,(R u57 Z3022 57),(R Z4498 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5113 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5998,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2204,Z7003,Z2204,Z2204⟩,Z3458⟩,⟨⟨(R u71 Z363 71),(R (R Z5328 u26 26) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1390,(R Z6196 u28 28),Z1390,Z1390⟩,⟨(R (R Z2505 u104 104) u128 128),(R (R Z7528 u28 28) u47 47),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3739⟩,⟨⟨(R u77 Z628 77),Z5435,(R u77 Z628 77),(R u77 Z628 77)⟩,⟨(R u65 Z1700 65),(R Z6484 u47 47),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z7752 u28 28) u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z4130 u84 84)⟩,⟨⟨(R u1 Z823 1),Z5666,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1853,(R Z6743 u104 104),Z1853,Z1853⟩,(R (R Z3097 u28 28) u64 64),(R Z4635 u117 117)⟩⟩,⟨⟨⟨Z141,(R Z5152 u84 84),Z141,Z141⟩,⟨Z1128,Z6042,Z1128,Z1128⟩,⟨Z2280,(R Z7153 u104 104),Z2280,Z2280⟩,Z3521⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R Z5350 u26 26) u90 90),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1495,Z6298,Z1495,Z1495⟩,⟨Z2596,(R (R Z7592 u28 28) u104 104),Z2596,Z2596⟩,Z3787⟩,⟨⟨(R (R (R Z677 u13 13) u30 30) u46 46),Z5486,(R (R (R Z677 u13 13) u30 30) u46 46),(R (R (R Z677 u13 13) u30 30) u46 46)⟩,⟨Z1754,(R (R Z6558 u28 28) u47 47),Z1754,Z1754⟩,⟨(R u57 Z2940 57),(R (R Z7788 u47 47) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4275 u26 26) u90 90)⟩,⟨⟨Z887,(R Z5754 u107 107),Z887,Z887⟩,⟨(R u38 Z1937 38),Z6811,(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u126 Z3207 126),(R (R Z4942 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5064 u84 84) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5809 u107 107),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R Z2055 u56 56),(R Z6861 u116 116),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3357⟩,⟨⟨(R Z294 u69 69),(R (R Z5195 u26 26) u90 90),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1235,Z6110,Z1235,Z1235⟩,⟨Z2342,Z7398,Z2342,Z2342⟩,Z3617⟩,⟨⟨Z531,(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),Z531,Z531⟩,⟨(R (R Z1604 u87 87) u127 127),Z6374,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2658,(R (R Z7650 u28 28) u116 116),Z2658,Z2658⟩,Z3861⟩,⟨⟨(R u77 (R u71 Z745 71) 77),Z5549,(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨(R Z1813 u107 107),Z6638,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2964 121),(R (R Z7840 u47 47) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4350⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5092 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1054,Z5972,Z1054,Z1054⟩,⟨(R Z2162 u46 46),(R Z6957 u116 116),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3415⟩,⟨⟨(R u7 Z335 7),(R (R Z5313 u26 26) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1372,(R Z6160 u47 47),Z1372,Z1372⟩,⟨Z2454,(R (R Z7481 u104 104) u116 116),Z2454,Z2454⟩,Z3708⟩,⟨⟨(R u76 Z588 76),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1655 u128 128),(R Z6438 u47 47),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2682,(R (R Z7736 u28 28) u104 104),Z2682,Z2682⟩,Z3884⟩,⟨⟨(R u76 Z797 76),(R (R Z5621 u107 107) u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1829,(R (R Z6682 u104 104) u116 116),Z1829,Z1829⟩,(R u57 Z3032 57),Z4559⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5122 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1104,Z6008,Z1104,Z1104⟩,⟨Z2242,(R (R Z7028 u47 47) u104 104),Z2242,Z2242⟩,Z3472⟩,⟨⟨(R Z386 u104 104),(R (R Z5333 u26 26) u90 90),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u76 Z1426 76),Z6206,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u57 Z2518 57),(R Z7544 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3759⟩,⟨⟨(R u77 Z638 77),Z5441,(R u77 Z638 77),(R u77 Z638 77)⟩,⟨Z1706,Z6512,Z1706,Z1706⟩,⟨(R Z2848 u56 56),(R (R Z7757 u28 28) u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4162 u84 84)⟩,⟨⟨(R u65 Z843 65),(R Z5674 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1868 u116 116),(R Z6759 u104 104),(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R Z3120 u128 128),(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5159 u84 84) u107 107),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u7 Z1139 7),(R Z6062 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u76 Z2284 76),(R Z7167 u47 47),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3534⟩,⟨⟨(R u76 Z467 76),(R (R Z5356 u26 26) u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u126 Z1541 126),(R Z6310 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2610 u116 116),(R Z7596 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3800⟩,⟨⟨(R u77 Z682 77),(R Z5495 u117 117),(R u77 Z682 77),(R u77 Z682 77)⟩,⟨(R Z1761 u102 102),Z6577,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7797,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R (R Z4286 u26 26) u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5759 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1977,Z6821,Z1977,Z1977⟩,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R Z4946 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z974,Z5838,Z974,Z974⟩,⟨(R u57 Z2095 57),(R Z6867 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3375⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z5200 u26 26) u90 90),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u121 Z1277 121),Z6122,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2386 126),Z7416,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3642⟩,⟨⟨(R u76 Z575 76),(R (R Z5392 u26 26) u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6390 u47 47),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2662 u116 116),(R Z7671 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3868⟩,⟨⟨(R u71 Z751 71),Z5588,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1817 u107 107),Z6652,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7847 u47 47) u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4422⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5097 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5980,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z2180,(R Z6972 u28 28),Z2180,Z2180⟩,Z3425⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5318 u26 26) u90 90) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1376,Z6178,Z1376,Z1376⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z7496 u104 104),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3716⟩,⟨⟨(R u76 Z592 76),Z5423,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u1 Z1663 1),(R Z6454 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2692 u56 56),(R Z7741 u28 28),(R Z2692 u56 56),(R Z2692 u56 56)⟩,(R (R Z4058 u26 26) u90 90)⟩,⟨⟨(R u76 Z801 76),Z5630,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1833,(R (R Z6701 u47 47) u116 116),Z1833,Z1833⟩,(R u121 Z3048 121),Z4582⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5129 u84 84) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1116,Z6016,Z1116,Z1116⟩,⟨Z2247,(R (R Z7034 u47 47) u116 116),Z2247,Z2247⟩,Z3495⟩,⟨⟨(R u1 Z396 1),(R (R Z5340 u26 26) u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6216 u104 104),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2547 121),(R Z7561 u47 47),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3775⟩,⟨⟨(R u77 (R Z647 u69 69) 77),Z5465,(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨(R u38 Z1724 38),(R Z6538 u28 28),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R Z7763 u28 28) u47 47),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩,(R (R Z4254 u26 26) u90 90)⟩,⟨⟨(R u65 Z851 65),Z5687,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u38 Z1879 38),Z6780,(R u38 Z1879 38),(R u38 Z1879 38)⟩,(R u126 (R u121 Z3157 121) 126),(R Z4909 u84 84)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5167 u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u7 Z1146 7),Z6074,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u76 Z2288 76),(R Z7217 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3579⟩,⟨⟨(R u76 Z479 76),(R (R Z5361 u26 26) u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u63 Z1557 63),Z6322,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2619,(R Z7615 u47 47),Z2619,Z2619⟩,Z3806⟩,⟨⟨(R u77 Z687 77),(R Z5512 u107 107),(R u77 Z687 77),(R u77 Z687 77)⟩,⟨Z1765,Z6588,Z1765,Z1765⟩,⟨(R u121 Z2952 121),(R Z7808 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R (R Z4298 u26 26) u90 90) u117 117)⟩,⟨⟨Z919,Z5772,Z919,Z919⟩,⟨(R u7 Z1990 7),(R Z6841 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3318,Z4954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4997,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z940,(R (R Z5792 u107 107) u117 117),Z940,Z940⟩,⟨(R u71 Z2019 71),Z6849,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3328⟩,⟨⟨Z247,(R Z5176 u84 84),Z247,Z247⟩,⟨Z1193,(R Z6084 u104 104),Z1193,Z1193⟩,⟨(R (R (R (R Z2319 u13 13) u46 46) u47 47) u61 61),(R Z7262 u47 47),(R (R (R (R Z2319 u13 13) u46 46) u47 47) u61 61),(R (R (R (R Z2319 u13 13) u46 46) u47 47) u61 61)⟩,Z3595⟩,⟨⟨Z509,(R (R Z5377 u26 26) u90 90),Z509,Z509⟩,⟨Z1574,Z6334,Z1574,Z1574⟩,⟨Z2635,(R (R Z7630 u47 47) u116 116),Z2635,Z2635⟩,Z3833⟩,⟨⟨(R u7 Z713 7),Z5519,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1787,(R Z6610 u104 104),Z1787,Z1787⟩,⟨(R u121 Z2957 121),(R (R Z7825 u104 104) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4315⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z983,Z5954,Z983,Z983⟩,⟨(R u121 Z2126 121),(R Z6878 u47 47),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3384⟩,⟨⟨(R u71 Z320 71),(R (R Z5206 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1358,Z6142,Z1358,Z1358⟩,⟨Z2431,(R (R Z7448 u28 28) u104 104),Z2431,Z2431⟩,Z3675⟩,⟨⟨(R u76 Z581 76),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1634,(R Z6410 u28 28),Z1634,Z1634⟩,⟨Z2669,Z7698,Z2669,Z2669⟩,Z3877⟩,⟨⟨(R Z783 u12 12),Z5596,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1822,(R Z6661 u47 47),Z1822,Z1822⟩,(R u63 (R u57 Z3019 57) 63),Z4483⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5109 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1088,(R Z5992 u28 28),Z1088,Z1088⟩,⟨Z2188,(R Z6997 u28 28),Z2188,Z2188⟩,Z3452⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1386,Z6188,Z1386,Z1386⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z7524 u28 28),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3735⟩,⟨⟨(R u76 Z597 76),Z5431,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u65 Z1694 65),Z6472,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7749 u28 28) u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4107 u117 117)⟩,⟨⟨Z811,(R Z5648 u117 117),Z811,Z811⟩,⟨Z1838,(R Z6726 u104 104),Z1838,Z1838⟩,(R Z3092 u64 64),(R (R Z4607 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5148 u84 84) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1125,Z6028,Z1125,Z1125⟩,⟨Z2256,(R Z7104 u47 47),Z2256,Z2256⟩,Z3505⟩,⟨⟨(R u65 Z427 65),(R (R Z5346 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u77 Z1476 77),(R Z6228 u116 116),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R Z2582 u54 54),(R Z7589 u28 28),(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3783⟩,⟨⟨Z663,(R Z5476 u107 107),Z663,Z663⟩,⟨Z1746,(R (R Z6550 u28 28) u104 104),Z1746,Z1746⟩,⟨(R u57 Z2933 57),(R Z7777 u104 104),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R Z4266 u26 26) u90 90)⟩,⟨⟨Z864,Z5696,Z864,Z864⟩,⟨(R u38 Z1925 38),(R Z6801 u104 104),(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R u126 Z3204 126),(R (R Z4937 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5042,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5800 u107 107),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z2024 u104 104),Z6856,(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3352⟩,⟨⟨Z284,(R Z5185 u84 84),Z284,Z284⟩,⟨(R u120 Z1224 120),(R Z6092 u47 47),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u77 Z2334 77),(R (R Z7285 u104 104) u116 116),(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3614⟩,⟨⟨(R u76 Z520 76),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1591,Z6350,Z1591,Z1591⟩,⟨Z2655,(R Z7643 u28 28),Z2655,Z2655⟩,Z3858⟩,⟨⟨(R u71 Z739 71),Z5530,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1794,Z6632,Z1794,Z1794⟩,⟨(R u121 Z2961 121),(R Z7831 u47 47),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4330⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z5086 u26 26) u84 84) u90 90),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1032,Z5962,Z1032,Z1032⟩,⟨(R Z2157 u46 46),Z6946,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3390⟩,⟨⟨(R u71 Z331 71),Z5275,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1366 u28 28),(R Z6150 u104 104),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2451 u127 127),Z7461,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3691⟩,⟨⟨(R u76 Z585 76),(R (R Z5406 u26 26) u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1646,Z6424,Z1646,Z1646⟩,⟨Z2676,(R Z7733 u28 28),Z2676,Z2676⟩,Z3881⟩,⟨⟨(R u76 Z791 76),Z5615,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1826,(R Z6674 u104 104),Z1826,Z1826⟩,(R u63 (R u57 Z3029 57) 63),Z4506⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5115 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6002,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2210 u47 47),(R Z7017 u104 104),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3469⟩,⟨⟨(R u71 Z365 71),(R (R Z5330 u26 26) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1391,Z6198,Z1391,Z1391⟩,⟨(R (R Z2506 u104 104) u128 128),(R (R Z7529 u28 28) u116 116),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3741⟩,⟨⟨(R u77 Z631 77),Z5436,(R u77 Z631 77),(R u77 Z631 77)⟩,⟨(R u65 Z1701 65),(R Z6486 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2816 126),(R Z7753 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4142 u84 84)⟩,⟨⟨(R u1 Z825 1),Z5667,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1859,(R Z6745 u47 47),Z1859,Z1859⟩,Z3107,Z4650⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5155 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1132 7),Z6044,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u76 Z2281 76),(R Z7155 u47 47),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3525⟩,⟨⟨Z440,(R (R Z5353 u26 26) u90 90),Z440,Z440⟩,⟨(R u126 Z1530 126),Z6302,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2605,(R Z7593 u28 28),Z2605,Z2605⟩,Z3789⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5488,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1758,(R (R Z6560 u28 28) u47 47),Z1758,Z1758⟩,⟨(R u57 Z2941 57),(R (R Z7789 u104 104) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4278 u26 26) u90 90) u107 107)⟩,⟨⟨Z897,(R Z5755 u107 107),Z897,Z897⟩,⟨(R (R (R u38 Z1945 38) u46 46) u54 54),(R Z6813 u104 104),(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R (R u38 Z1945 38) u46 46) u54 54)⟩,(R u126 Z3208 126),(R (R (R Z4943 u26 26) u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5067 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z969 u87 87),(R Z5819 u117 117),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2083,(R Z6864 u104 104),Z2083,Z2083⟩,Z3359⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R (R Z5196 u26 26) u90 90),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R u57 Z1248 57),Z6112,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2377 126),Z7404,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3618⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5388 u26 26) u90 90) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1605 u87 87) u127 127),Z6378,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2659,(R Z7657 u47 47),Z2659,Z2659⟩,Z3863⟩,⟨⟨(R u77 (R u71 Z746 71) 77),Z5564,(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨Z1814,(R Z6642 u47 47),Z1814,Z1814⟩,⟨Z2965,(R (R Z7843 u47 47) u104 104),Z2965,Z2965⟩,Z4371⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5093 u84 84) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5974,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2164,(R Z6961 u28 28),Z2164,Z2164⟩,Z3418⟩,⟨⟨(R u7 Z336 7),(R (R Z5314 u26 26) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1373,(R Z6162 u116 116),Z1373,Z1373⟩,⟨Z2472,(R Z7483 u47 47),Z2472,Z2472⟩,Z3710⟩,⟨⟨(R u76 Z589 76),Z5419,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1656 u128 128),(R Z6440 u47 47),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2686,(R (R Z7738 u28 28) u47 47),Z2686,Z2686⟩,Z3885⟩,⟨⟨Z798,(R Z5623 u107 107),Z798,Z798⟩,⟨Z1830,(R Z6688 u104 104),Z1830,Z1830⟩,(R u57 Z3033 57),Z4562⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5123 u84 84) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1105,(R Z6010 u104 104),Z1105,Z1105⟩,⟨Z2243,(R (R Z7029 u104 104) u116 116),Z2243,Z2243⟩,Z3475⟩,⟨⟨Z387,(R (R Z5334 u26 26) u90 90),Z387,Z387⟩,⟨Z1427,Z6208,Z1427,Z1427⟩,⟨(R u121 Z2535 121),(R Z7547 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3760⟩,⟨⟨(R u77 Z641 77),Z5447,(R u77 Z641 77),(R u77 Z641 77)⟩,⟨Z1712,(R Z6524 u47 47),Z1712,Z1712⟩,⟨(R u120 Z2857 120),(R (R Z7759 u28 28) u104 104),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4166 u84 84)⟩,⟨⟨(R u65 Z845 65),(R Z5675 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6761 u47 47),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R Z3121 u116 116),Z4666⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5160 u84 84) u107 107),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1141 7),Z6066,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2285,(R (R Z7170 u47 47) u116 116),Z2285,Z2285⟩,Z3545⟩,⟨⟨(R u76 Z470 76),(R (R Z5357 u26 26) u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u126 Z1542 126),Z6314,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2611,Z7601,Z2611,Z2611⟩,Z3801⟩,⟨⟨(R u77 Z683 77),Z5501,(R u77 Z683 77),(R u77 Z683 77)⟩,⟨Z1762,Z6580,Z1762,Z1762⟩,⟨(R u121 Z2949 121),(R Z7798 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4291 u26 26) u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5764 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),(R Z6829 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z4947 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z976,(R Z5839 u117 117),Z976,Z976⟩,⟨(R u57 Z2099 57),(R Z6869 u104 104),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3376⟩,⟨⟨(R u7 Z304 7),(R (R Z5201 u26 26) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1279 121),(R Z6130 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2390 126),(R Z7421 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3645⟩,⟨⟨(R u76 Z577 76),(R (R (R Z5393 u26 26) u90 90) u117 117),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6392 u47 47),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2663 u116 116),(R Z7688 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3873⟩,⟨⟨Z758,Z5591,Z758,Z758⟩,⟨Z1818,(R Z6654 u104 104),Z1818,Z1818⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7849 u47 47) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4435 u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5098 u84 84) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1076,Z5982,Z1076,Z1076⟩,⟨Z2183,(R Z6979 u47 47),Z2183,Z2183⟩,Z3427⟩,⟨⟨(R u7 Z340 7),(R (R Z5319 u26 26) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1377,Z6180,Z1377,Z1377⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7498 u47 47),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3718⟩,⟨⟨(R u76 Z593 76),Z5424,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u1 Z1666 1),Z6460,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2735,(R (R Z7743 u28 28) u104 104),Z2735,Z2735⟩,(R (R Z4059 u26 26) u90 90)⟩,⟨⟨(R u76 Z802 76),Z5632,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1834,(R (R Z6704 u47 47) u116 116),Z1834,Z1834⟩,(R u121 Z3059 121),(R Z4591 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5131 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1118,(R Z6018 u47 47),Z1118,Z1118⟩,⟨Z2248,(R Z7050 u47 47),Z2248,Z2248⟩,Z3498⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z5342 u26 26) u90 90),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1447,Z6218,Z1447,Z1447⟩,⟨(R u121 Z2548 121),(R (R Z7564 u47 47) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3776⟩,⟨⟨(R u77 (R Z649 u69 69) 77),Z5466,(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨Z1726,(R Z6542 u28 28),Z1726,Z1726⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R Z7764 u28 28) u116 116),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,(R (R Z4255 u26 26) u90 90)⟩,⟨⟨(R u65 Z853 65),Z5688,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1920 u69 69) u102 102) u117 117),(R Z6788 u104 104),(R (R (R Z1920 u69 69) u102 102) u117 117),(R (R (R Z1920 u69 69) u102 102) u117 117)⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R Z4912 u84 84) u107 107)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5170 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1148 7),Z6078,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2289 u107 107),(R Z7224 u47 47),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3589⟩,⟨⟨(R u76 Z481 76),(R (R (R Z5373 u26 26) u90 90) u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u63 Z1560 63),Z6326,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2620,(R Z7616 u116 116),Z2620,Z2620⟩,Z3808⟩,⟨⟨Z689,Z5513,Z689,Z689⟩,⟨Z1767,(R Z6592 u47 47),Z1767,Z1767⟩,⟨(R u121 Z2953 121),(R (R Z7810 u104 104) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R (R Z4299 u26 26) u90 90) u117 117)⟩,⟨⟨Z922,Z5774,Z922,Z922⟩,⟨(R u7 Z1993 7),(R (R Z6843 u28 28) u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3319,Z4956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5000,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z941,(R Z5796 u107 107),Z941,Z941⟩,⟨(R u71 Z2021 71),(R Z6851 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3339⟩,⟨⟨(R u38 Z265 38),(R Z5178 u84 84),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R Z1205 u56 56),Z6086,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R (R Z2320 u13 13) u46 46) u61 61),(R Z7273 u104 104),(R (R (R Z2320 u13 13) u46 46) u61 61),(R (R (R Z2320 u13 13) u46 46) u61 61)⟩,Z3596⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5378 u26 26) u90 90) u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1580,(R Z6338 u47 47),Z1580,Z1580⟩,⟨Z2639,(R Z7631 u47 47),Z2639,Z2639⟩,Z3837⟩,⟨⟨(R u7 Z722 7),(R Z5523 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1788,Z6614,Z1788,Z1788⟩,⟨(R u121 Z2958 121),(R Z7827 u47 47),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z986,Z5956,Z986,Z986⟩,⟨(R u121 Z2128 121),(R Z6879 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3385⟩,⟨⟨(R u71 Z322 71),Z5210,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1361,Z6144,Z1361,Z1361⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R Z7451 u28 28) u116 116),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3677⟩,⟨⟨(R u76 Z582 76),(R (R Z5401 u26 26) u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1637,(R Z6412 u28 28),Z1637,Z1637⟩,⟨Z2670,(R Z7713 u104 104),Z2670,Z2670⟩,Z3878⟩,⟨⟨(R u76 Z785 76),(R Z5608 u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1823,(R Z6664 u47 47),Z1823,Z1823⟩,(R u57 Z3020 57),Z4486⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5110 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1097 u30 30),Z5994,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2193,(R (R Z6998 u28 28) u47 47),Z2193,Z2193⟩,Z3455⟩,⟨⟨(R u71 Z361 71),(R (R Z5325 u26 26) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1388,Z6192,Z1388,Z1388⟩,⟨(R Z2503 u128 128),(R Z7525 u28 28),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3737⟩,⟨⟨(R u76 Z598 76),Z5433,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u65 Z1695 65),(R Z6476 u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7750 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R (R Z4126 u26 26) u84 84) u90 90)⟩,⟨⟨(R u1 Z814 1),(R Z5663 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1846,(R Z6729 u116 116),Z1846,Z1846⟩,(R (R Z3093 u28 28) u64 64),(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5150 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1126,Z6030,Z1126,Z1126⟩,⟨Z2259,(R (R Z7132 u28 28) u104 104),Z2259,Z2259⟩,Z3517⟩,⟨⟨(R u65 Z428 65),(R (R Z5347 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u77 Z1485 77),Z6232,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R Z2585 u54 54),(R Z7590 u28 28),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3784⟩,⟨⟨(R (R (R Z675 u13 13) u30 30) u46 46),(R Z5479 u107 107),(R (R (R Z675 u13 13) u30 30) u46 46),(R (R (R Z675 u13 13) u30 30) u46 46)⟩,⟨Z1752,(R (R Z6552 u28 28) u104 104),Z1752,Z1752⟩,⟨(R u57 Z2935 57),(R Z7779 u47 47),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z4267 u26 26) u90 90)⟩,⟨⟨Z877,Z5700,Z877,Z877⟩,⟨(R u38 Z1928 38),(R Z6803 u47 47),(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R u126 Z3205 126),(R (R Z4938 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5049,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5802 u107 107),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u38 Z2031 38),(R Z6858 u104 104),(R u38 Z2031 38),(R u38 Z2031 38)⟩,Z3353⟩,⟨⟨Z287,(R (R Z5188 u84 84) u117 117),Z287,Z287⟩,⟨(R u120 Z1228 120),(R Z6094 u116 116),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u77 Z2336 77),(R Z7287 u47 47),(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3615⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z6362 u28 28),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2656,(R (R Z7647 u28 28) u104 104),Z2656,Z2656⟩,Z3859⟩,⟨⟨(R u71 Z740 71),(R Z5542 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1797,(R Z6634 u104 104),Z1797,Z1797⟩,⟨(R u121 Z2962 121),(R Z7837 u47 47),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨Z35,(R Z5088 u84 84),Z35,Z35⟩,⟨Z1044,Z5964,Z1044,Z1044⟩,⟨(R Z2159 u46 46),(R Z6949 u28 28),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3412⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),(R Z5279 u107 107),(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨Z1368,Z6154,Z1368,Z1368⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7469 u104 104),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3696⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1649,Z6428,Z1649,Z1649⟩,⟨Z2680,(R Z7734 u28 28),Z2680,Z2680⟩,Z3882⟩,⟨⟨(R u76 Z795 76),(R Z5617 u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1827,(R (R Z6678 u47 47) u104 104),Z1827,Z1827⟩,(R u63 (R u57 Z3030 57) 63),(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5118 u84 84) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6004,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2212 u47 47),(R Z7020 u116 116),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3470⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5331 u26 26) u90 90) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1392,Z6200,Z1392,Z1392⟩,⟨(R u57 Z2509 57),(R Z7530 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3756⟩,⟨⟨(R u77 Z635 77),Z5437,(R u77 Z635 77),(R u77 Z635 77)⟩,⟨(R u65 Z1703 65),Z6490,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2825,(R Z7755 u28 28),Z2825,Z2825⟩,(R Z4150 u84 84)⟩,⟨⟨(R u1 Z827 1),Z5670,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6746 u116 116),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R (R Z3118 u116 116) u128 128),Z4654⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5157 u84 84) u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1135 7),Z6046,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2282,(R Z7156 u116 116),Z2282,Z2282⟩,Z3528⟩,⟨⟨Z458,(R (R (R Z5354 u26 26) u90 90) u107 107),Z458,Z458⟩,⟨(R u126 Z1535 126),Z6304,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2607 u116 116),(R (R Z7594 u28 28) u47 47),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3793⟩,⟨⟨(R u77 Z679 77),Z5492,(R u77 Z679 77),(R u77 Z679 77)⟩,⟨(R Z1759 u102 102),(R (R Z6562 u28 28) u116 116),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u57 Z2945 57),(R Z7791 u47 47),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4279 u26 26) u90 90) u107 107)⟩,⟨⟨Z909,(R Z5756 u107 107),Z909,Z909⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),(R Z6815 u47 47),(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,(R u126 Z3209 126),(R (R Z4944 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5068 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z971,Z5830,Z971,Z971⟩,⟨(R u57 Z2086 57),Z6865,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3372⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R (R Z5198 u26 26) u90 90),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u121 Z1274 121),Z6114,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u126 Z2380 126),(R Z7409 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3619⟩,⟨⟨(R u76 Z573 76),(R (R Z5390 u26 26) u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1606,(R Z6382 u104 104),Z1606,Z1606⟩,⟨(R Z2660 u116 116),Z7659,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3864⟩,⟨⟨(R u71 Z748 71),Z5570,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1815 u107 107),(R Z6644 u47 47),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7844 u104 104) u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4399⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5095 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5976,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨Z2173,Z6964,Z2173,Z2173⟩,Z3422⟩,⟨⟨(R u7 Z337 7),(R (R Z5315 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1374,Z6174,Z1374,Z1374⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z7486 u47 47) u116 116),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3712⟩,⟨⟨(R u76 Z590 76),Z5421,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1658 u128 128),Z6448,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2687 u56 56),(R (R Z7739 u28 28) u116 116),(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3886⟩,⟨⟨Z799,Z5625,Z799,Z799⟩,⟨Z1831,(R Z6690 u47 47),Z1831,Z1831⟩,(R u57 Z3034 57),Z4567⟩⟩,⟨⟨⟨Z87,(R Z5125 u84 84),Z87,Z87⟩,⟨Z1113,(R Z6012 u104 104),Z1113,Z1113⟩,⟨Z2244,(R Z7031 u47 47),Z2244,Z2244⟩,Z3489⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5336 u26 26) u90 90) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u76 Z1430 76),Z6212,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u121 Z2541 121),(R Z7554 u47 47),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3762⟩,⟨⟨(R u77 Z644 77),Z5448,(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R u38 Z1713 38),(R Z6534 u28 28),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z7760 u28 28) u47 47) u104 104),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,(R Z4170 u84 84)⟩,⟨⟨(R u65 Z847 65),Z5681,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6762 u116 116),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R (R Z3123 u116 116) u128 128),(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u7 Z1143 7),Z6070,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u76 Z2286 76),Z7189,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3550⟩,⟨⟨Z473,(R (R Z5358 u26 26) u90 90),Z473,Z473⟩,⟨(R u126 Z1546 126),Z6316,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2612 u116 116),(R Z7602 u47 47),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3803⟩,⟨⟨(R u77 Z685 77),Z5509,(R u77 Z685 77),(R u77 Z685 77)⟩,⟨(R Z1763 u102 102),(R Z6584 u104 104),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2950 121),Z7799,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4294 u26 26) u90 90)⟩,⟨⟨(R Z915 u90 90),Z5768,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1984 7),(R Z6839 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R (R Z4948 u26 26) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z977,Z5845,Z977,Z977⟩,⟨(R u121 Z2115 121),(R Z6874 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3378⟩,⟨⟨(R u7 Z314 7),(R (R Z5202 u26 26) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1280 121),Z6134,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2393 126),Z7427,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3647⟩,⟨⟨(R u76 Z578 76),(R (R Z5395 u26 26) u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6394 u116 116),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2664 u116 116),(R (R Z7692 u28 28) u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3874⟩,⟨⟨Z774,Z5592,Z774,Z774⟩,⟨Z1819,(R Z6656 u104 104),Z1819,Z1819⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7852 u47 47) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4453 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5100 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,Z5984,Z1077,Z1077⟩,⟨Z2185,(R Z6982 u28 28),Z2185,Z2185⟩,Z3428⟩,⟨⟨(R u7 Z341 7),(R (R Z5320 u26 26) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1378,Z6182,Z1378,Z1378⟩,⟨Z2484,(R Z7502 u28 28),Z2484,Z2484⟩,Z3719⟩,⟨⟨(R u76 Z594 76),Z5425,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u1 Z1672 1),Z6462,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2738,(R Z7744 u28 28),Z2738,Z2738⟩,Z4083⟩,⟨⟨(R u76 Z803 76),Z5636,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1835,(R Z6708 u47 47),Z1835,Z1835⟩,(R (R Z3069 u107 107) u127 127),(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5132 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1121,(R Z6020 u47 47),Z1121,Z1121⟩,⟨Z2250,(R Z7092 u47 47),Z2250,Z2250⟩,Z3500⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6222 u47 47),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2560,(R Z7568 u28 28),Z2560,Z2560⟩,Z3778⟩,⟨⟨(R u77 (R Z650 u69 69) 77),Z5467,(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨(R u38 Z1729 38),(R Z6546 u28 28),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R (R Z7766 u28 28) u47 47) u116 116),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,(R (R Z4259 u26 26) u90 90)⟩,⟨⟨(R u65 Z854 65),(R Z5689 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1921 u69 69) u102 102) u117 117),(R Z6791 u116 116),(R (R (R Z1921 u69 69) u102 102) u117 117),(R (R (R Z1921 u69 69) u102 102) u117 117)⟩,(R u126 Z3197 126),(R Z4916 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5172 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),Z6080,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2295,(R (R Z7252 u28 28) u104 104),Z2295,Z2295⟩,Z3591⟩,⟨⟨Z484,(R (R Z5374 u26 26) u90 90),Z484,Z484⟩,⟨(R u63 Z1562 63),Z6328,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2623,(R (R Z7625 u104 104) u116 116),Z2623,Z2623⟩,Z3823⟩,⟨⟨Z704,Z5514,Z704,Z704⟩,⟨Z1768,Z6600,Z1768,Z1768⟩,⟨(R u121 Z2954 121),(R Z7813 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4306 u26 26) u90 90)⟩,⟨⟨Z926,Z5777,Z926,Z926⟩,⟨(R u7 Z1996 7),(R Z6844 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3323,Z4960⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24762 ok24762)
