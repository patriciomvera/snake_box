import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s22285 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 954857685714108460) (lf 286725) (lf 286725)) (node (lf 59926672416805) (lf 138001461477438) (lf 59926672416805) (lf 59926672416805)) (node (lf 6510288983) (lf 1071975465952673824) (lf 6510288983) (lf 6510288983)) (lf 3490125)) (node (node (lf 253969) (lf 14227898452) (lf 253969) (lf 253969)) (node (lf 65425170161687) (lf 114354578259976) (lf 65425170161687) (lf 65425170161687)) (node (lf 15101296848) (lf 107764488323140) (lf 15101296848) (lf 15101296848)) (lf 10470121500)) (node (node (lf 86871553228934) (lf 1144034160576069722) (lf 86871553228934) (lf 86871553228934)) (node (lf 15235326147) (lf 936825693675978764) (lf 15235326147) (lf 15235326147)) (lf 2056403) (lf 139646433312779)) (node (node (lf 6509830173) (lf 137998776385558) (lf 6509830173) (lf 6509830173)) (node (lf 5436465223) (lf 828752501456273430) (lf 5436465223) (lf 5436465223)) (lf 3260687) (lf 100062403674152))) (node (node (node (lf 1335435) (lf 119858981978166) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488437388) (lf 936857582399258694) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 104576584825608357357961290) (lf 972878685588357156) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3490139)) (node (node (lf 1433759) (lf 15033221216) (lf 1433759) (lf 1433759)) (node (lf 9076653869361651925158) (lf 792726996127137800) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 13208400242012121219142) (lf 7969930296323065118788) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 11543085067)) (node (node (lf 1261056276323008520) (lf 138000118136840) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 14228693124) (lf 828759097855049740) (lf 14228693124) (lf 14228693124)) (lf 2023641) (lf 8043600157037493141532)) (node (node (lf 11476983971) (lf 137999849668640) (lf 11476983971) (lf 11476983971)) (node (lf 1712209) (lf 7969876227838769135638) (lf 1712209) (lf 1712209)) (lf 3522845) (lf 1008911876090232872))) (node (node (node (lf 13221798021) (lf 100062403936310) (lf 13221798021) (lf 13221798021)) (node (lf 11745452199) (lf 738667307118723080) (lf 11745452199) (lf 11745452199)) (node (lf 6510321693) (lf 972878685722574886) (lf 6510321693) (lf 6510321693)) (lf 3457383)) (node (node (lf 14027202705) (lf 1008922871206674504) (lf 14027202705) (lf 14027202705)) (node (lf 11732696719070564040734) (lf 936857579513495560) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 892973) (lf 14630838362)) (node (node (lf 18143888236557) (lf 1130496974353940492) (lf 18143888236557) (lf 18143888236557)) (node (lf 40136939708425) (lf 891794094777696276) (lf 40136939708425) (lf 40136939708425)) (lf 1941693) (lf 9371900838335818137628)) (node (node (lf 1368103) (lf 1130507971080994852) (lf 1368103) (lf 1368103)) (node (lf 51132995625029) (lf 828753601236353050) (lf 51132995625029) (lf 51132995625029)) (lf 3522861) (lf 7114244136))) (node (node (node (lf 614411) (lf 123158187999296) (lf 614411) (lf 614411)) (node (lf 864788446912544912) (lf 82465519747080) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 69825364418639) (lf 972878686393663536) (lf 69825364418639) (lf 69825364418639)) (lf 3416479)) (node (node (lf 5704491029) (lf 981901273710936148) (lf 5704491029) (lf 5704491029)) (node (lf 175926223028256) (lf 7453160222693544607756) (lf 175926223028256) (lf 175926223028256)) (lf 1941681) (lf 1008922871206674443)) (node (node (lf 1302559) (lf 1130514567077117972) (lf 1302559) (lf 1302559)) (node (lf 981897982089117834) (lf 101165002637332) (lf 981897982089117834) (lf 981897982089117834)) (lf 3219847) (lf 85769021341724)) (node (node (lf 1333091880732491784) (lf 1130500274902138922) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 990910679573217428) (lf 104465953177632) (lf 990910679573217428) (lf 990910679573217428)) (lf 3309887) (lf 819749695013699628)))) (node (node (node (node (lf 548883) (lf 94564845797420) (lf 548883) (lf 548883)) (node (lf 97318390292621) (lf 16845832286) (lf 97318390292621) (lf 97318390292621)) (node (lf 5973385289) (lf 828755800930730020) (lf 5973385289) (lf 5973385289)) (lf 3391829)) (node (node (lf 385055) (lf 14630469718) (lf 385055) (lf 385055)) (node (lf 101717107957927) (lf 792723697592205320) (lf 101717107957927) (lf 101717107957927)) (node (lf 7181475939) (lf 972886383511928902) (lf 7181475939) (lf 7181475939)) (lf 85771235803164)) (node (node (lf 2214780949) (lf 123152148234336) (lf 2214780949) (lf 2214780949)) (node (lf 14161633475) (lf 6493992581253686394892) (lf 14161633475) (lf 14161633475)) (lf 1728691) (lf 864776894657396764)) (node (node (lf 87046201075363972919820304) (lf 1130494776270176282) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 6375989323) (lf 7674593214670058078230) (lf 6375989323) (lf 6375989323)) (lf 3277079) (lf 14227767336))) (node (node (node (lf 1597603) (lf 139650191573046) (lf 1597603) (lf 1597603)) (node (lf 4228259887) (lf 1130517869235929162) (lf 4228259887) (lf 4228259887)) (node (lf 1126020867820241098) (lf 7674737337554715590692) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3408225)) (node (node (lf 1187857) (lf 17046683750) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 104465953177608) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 59930564976683) (lf 972886377472131142) (lf 59930564976683) (lf 59930564976683)) (lf 1008900880973791243)) (node (node (lf 10404098780955983101962) (lf 138001863180296) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 56630687883331) (lf 828744804740546580) (lf 56630687883331) (lf 56630687883331)) (lf 2056315) (lf 10469687324)) (node (node (lf 15235113123) (lf 138001460477984) (lf 15235113123) (lf 15235113123)) (node (lf 15101206673) (lf 891795195900248086) (lf 15101206673) (lf 15101206673)) (lf 3227943) (lf 116553870278696))) (node (node (node (lf 319495) (lf 981884781036519478) (lf 319495) (lf 319495)) (node (lf 16040452263) (lf 909804095508938760) (lf 16040452263) (lf 16040452263)) (node (lf 15101305051) (lf 7674728331454972461094) (lf 15101305051) (lf 15101305051)) (lf 3285391)) (node (node (lf 3422773267) (lf 123151745466440) (lf 3422773267) (lf 3422773267)) (node (lf 140200686117039) (lf 114355518177288) (lf 140200686117039) (lf 140200686117039)) (lf 69826438324303) (lf 1106022)) (node (node (lf 10478164980977407000588) (lf 1130514566540247052) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 48933703852101) (lf 828752501322055700) (lf 48933703852101) (lf 48933703852101)) (lf 69826975227967) (lf 1144000075715493916)) (node (node (lf 88859811120685952419553286) (lf 137999715909668) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12544182333624451366932) (lf 936849887898239002) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3375413) (lf 119853613269032))) (node (node (node (lf 1663115) (lf 139650862661696) (lf 1663115) (lf 1663115)) (node (lf 12282388643) (lf 101165136265224) (lf 12282388643) (lf 12282388643)) (node (lf 1843297) (lf 7674737344151785357360) (lf 1843297) (lf 1843297)) (lf 3539325)) (node (node (lf 117108525670547) (lf 1144030862041202772) (lf 117108525670547) (lf 117108525670547)) (node (lf 869299194305118384) (lf 828747003226963980) (lf 869299194305118384) (lf 869299194305118384)) (lf 1007715) (lf 6845808651)) (node (node (lf 6375612447) (lf 1130488178931875862) (lf 6375612447) (lf 6375612447)) (node (lf 981897982089117834) (lf 7674737328758622568468) (lf 981897982089117834) (lf 981897982089117834)) (lf 3350935) (lf 94563771711528)) (node (node (lf 10994736874783114616842) (lf 1130512369530224682) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 52232775721031) (lf 118759604551712) (lf 52232775721031) (lf 52232775721031)) (lf 3522881) (lf 116559775957036)))) (node (node (node (node (lf 1138821) (lf 981879283881033772) (lf 1138821) (lf 1138821)) (node (lf 103915728511141) (lf 1130514569895690302) (lf 103915728511141) (lf 103915728511141)) (node (lf 1794139) (lf 828759099465662500) (lf 1794139) (lf 1794139)) (lf 3539285)) (node (node (lf 1433745) (lf 868438) (lf 1433745) (lf 1433745)) (node (lf 101717107859607) (lf 936838887815544840) (lf 101717107859607) (lf 101717107859607)) (node (lf 1603340847750594628) (lf 972891881070067792) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 94560953106443)) (node (node (lf 5972959255) (lf 139646433280100) (lf 5972959255) (lf 5972959255)) (node (lf 6778593349) (lf 7674584201973245181964) (lf 6778593349) (lf 6778593349)) (lf 8523800663) (lf 1008892084880736284)) (node (node (lf 2886000675) (lf 1130507970409906202) (lf 2886000675) (lf 2886000675)) (node (lf 7449862223) (lf 7969786155846221561878) (lf 7449862223) (lf 7449862223)) (lf 3522841) (lf 819240))) (node (node (node (lf 2483101701) (lf 1144014369366540342) (lf 2483101701) (lf 2483101701)) (node (lf 7449468971) (lf 138002668699728) (lf 7449468971) (lf 7449468971)) (node (lf 1126020317460381850) (lf 828759099599880230) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3375461)) (node (node (lf 2214731785) (lf 981890278594658368) (lf 2214731785) (lf 2214731785)) (node (lf 12953559197) (lf 114361557975048) (lf 12953559197) (lf 12953559197)) (lf 109412288176133265261609034) (lf 100064618528822)) (node (node (lf 120407194837147) (lf 138002668584968) (lf 120407194837147) (lf 120407194837147)) (node (lf 98531217821735768159698950) (lf 6125012668180596998164) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2089211) (lf 8043645193033766928412)) (node (node (lf 6778331173) (lf 138002668584992) (lf 6778331173) (lf 6778331173)) (node (lf 6107619411) (lf 8781587010278994346006) (lf 6107619411) (lf 6107619411)) (lf 3424553) (lf 116554944118824))) (node (node (node (lf 1630343) (lf 9371954895824997842998) (lf 1630343) (lf 1630343)) (node (lf 91880723694654925561987088) (lf 81366008102920) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101304989) (lf 7969930279830390702118) (lf 15101304989) (lf 15101304989)) (lf 3391859)) (node (node (lf 12013707411) (lf 1144034160575987784) (lf 12013707411) (lf 12013707411)) (node (lf 1144019871287656622) (lf 6051198665889813790732) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 13503584176538181550126) (lf 17046683659)) (node (node (lf 121506572230805) (lf 1130485979774369812) (lf 121506572230805) (lf 121506572230805)) (node (lf 12101460473106039095364) (lf 7969732111551181389844) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 14093884496544902529086) (lf 981870487788011548)) (node (node (lf 100066766635142) (lf 101166210834470) (lf 100066766635142) (lf 100066766635142)) (node (lf 121510330785989) (lf 101166075904032) (lf 121510330785989) (lf 121510330785989)) (lf 3506485) (lf 123152148201512))) (node (node (node (lf 95118293049477) (lf 15033172040) (lf 95118293049477) (lf 95118293049477)) (node (lf 20669939732) (lf 82469680496648) (lf 20669939732) (lf 20669939732)) (node (lf 53332287299617) (lf 882809992917844030) (lf 53332287299617) (lf 53332287299617)) (lf 3506559)) (node (node (lf 116558702747794) (lf 1144034160575987798) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115490054320) (lf 7674539165976971395084) (lf 106115490054320) (lf 106115490054320)) (lf 811059) (lf 119856096428122)) (node (node (lf 4228112407) (lf 1130496975025029142) (lf 4228112407) (lf 4228112407)) (node (lf 5033730061) (lf 738672804677025814) (lf 5033730061) (lf 5033730061)) (lf 3178761) (lf 94564845453352)) (node (node (lf 94569476931722) (lf 1130534359763107882) (lf 94569476931722) (lf 94569476931722)) (node (lf 52232641372183) (lf 107758448312352) (lf 52232641372183) (lf 52232641372183)) (lf 3211591) (lf 139649520484396)))) (node (node (node (node (lf 1204359) (lf 94565114347564) (lf 1204359) (lf 1204359)) (node (lf 8707709976289488486564) (lf 1130512371275055172) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232909905995) (lf 7969786163542802956324) (lf 52232909905995) (lf 52232909905995)) (lf 3490135)) (node (node (lf 1695883) (lf 14630568026) (lf 1695883) (lf 1695883)) (node (lf 105015642742935) (lf 891803990382395400) (lf 105015642742935) (lf 105015642742935)) (node (lf 1603340847750348836) (lf 972881979425620030) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 9060401192)) (node (node (lf 5972860937) (lf 137999044263944) (lf 5972860937) (lf 5972860937)) (node (lf 14228693186) (lf 828755799320117260) (lf 14228693186) (lf 14228693186)) (lf 7986667575) (lf 8043555121041219354652)) (node (node (lf 11208532131) (lf 1130517866014703642) (lf 11208532131) (lf 11208532131)) (node (lf 13893198023) (lf 936849887629803542) (lf 13893198023) (lf 13893198023)) (lf 3293467) (lf 105557948629032))) (node (node (node (lf 11074117765) (lf 954863183406465078) (lf 11074117765) (lf 11074117765)) (node (lf 11879702699) (lf 138004682096734) (lf 11879702699) (lf 11879702699)) (node (lf 761947) (lf 882806693175001126) (lf 761947) (lf 761947)) (lf 3506533)) (node (node (lf 5436088337) (lf 1008911876761583680) (lf 5436088337) (lf 5436088337)) (node (lf 69823350956087) (lf 891820483057057800) (lf 69823350956087) (lf 69823350956087)) (lf 893035) (lf 589835)) (node (node (lf 981870491076804746) (lf 1130485979237498892) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 13826056326) (lf 7969687075554907602964) (lf 13826056326) (lf 13826056326)) (lf 2056429) (lf 1144000075715379228)) (node (node (lf 11544076450) (lf 1130496975964553252) (lf 11544076450) (lf 11544076450)) (node (lf 14698569923) (lf 101165404782618) (lf 14698569923) (lf 14698569923)) (lf 3309867) (lf 119852807929896))) (node (node (node (lf 79791760605864921497911300) (lf 12885491776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879702701) (lf 891794094777597960) (lf 11879702701) (lf 11879702701)) (node (lf 69825498701915) (lf 7674755355251759988778) (lf 69825498701915) (lf 69825498701915)) (lf 3187075)) (node (node (lf 14161207443) (lf 1008922871206690900) (lf 14161207443) (lf 14161207443)) (node (lf 1144019320927797406) (lf 7969660049559096819724) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 1958097) (lf 9060401224)) (node (node (lf 990878240020267148) (lf 1130500273425743892) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6107521091) (lf 882806691967041556) (lf 6107521091) (lf 6107521091)) (lf 140204511772862) (lf 1008892085552283676)) (node (node (lf 22542605918217) (lf 1130514568285077542) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510599237781) (lf 101166210138144) (lf 121510599237781) (lf 121510599237781)) (lf 3522871) (lf 7114358824))) (node (node (node (lf 774704907479523466) (lf 17046683720) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 34638307680295) (lf 91262015504392) (lf 34638307680295) (lf 34638307680295)) (node (lf 12986944727638820388896) (lf 891820490707484740) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 85771235426332)) (node (node (lf 1237015) (lf 139646433263702) (lf 1237015) (lf 1237015)) (node (lf 6644392003) (lf 738667307118886924) (lf 6644392003) (lf 6644392003)) (lf 2023651) (lf 1144037459110920203)) (node (node (lf 12819095707) (lf 1130512368188047382) (lf 12819095707) (lf 12819095707)) (node (lf 12249124504285399777292) (lf 82469680578582) (lf 12249124504285399777292) (lf 12249124504285399777292)) (lf 3178765) (lf 100061329932328)) (node (node (lf 26941055131661) (lf 1130514568956166192) (lf 26941055131661) (lf 26941055131661)) (node (lf 53332287348821) (lf 936859778536783904) (lf 53332287348821) (lf 53332287348821)) (lf 3408201) (lf 981879282807144492))))) (node (node (node (node (node (lf 548869) (lf 954857685848326188) (lf 548869) (lf 548869)) (node (lf 11068262641749675245580) (lf 138001998348358) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5973401673) (lf 828753601907441700) (lf 5973401673) (lf 5973401673)) (lf 3539277)) (node (node (lf 385035) (lf 14227914836) (lf 385035) (lf 385035)) (node (lf 11437512784544503578662) (lf 118753161641992) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101264080) (lf 1071964475802632260) (lf 15101264080) (lf 15101264080)) (lf 85771235688476)) (node (node (lf 100065692762246) (lf 119853881802842) (lf 100065692762246) (lf 100065692762246)) (node (lf 13624729795) (lf 972854491231813644) (lf 13624729795) (lf 13624729795)) (lf 2056371) (lf 774704900767809564)) (node (node (lf 53330676293661) (lf 1130534358420930582) (lf 53330676293661) (lf 53330676293661)) (node (lf 6376005711) (lf 7969732112650693017622) (lf 6376005711) (lf 6376005711)) (lf 3293455) (lf 1144014369366392872))) (node (node (node (lf 1597579) (lf 123157516910646) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 1130517868967493702) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357961242) (lf 101166076379172) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3277151)) (node (node (lf 1695903) (lf 139653010145376) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651925142) (lf 101166881308680) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 13208400242012121219110) (lf 972885277960503364) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 11543863340)) (node (node (lf 1269787) (lf 138000520839176) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 7969786150348663422988) (lf 1630279) (lf 1630279)) (lf 2023609) (lf 8264961085922410414108)) (node (node (lf 12013854883) (lf 138000118136864) (lf 12013854883) (lf 12013854883)) (node (lf 6510223433) (lf 882787996645490710) (lf 6510223433) (lf 6510223433)) (lf 3277089) (lf 105559827677224))) (node (node (node (lf 1105927) (lf 100062672371766) (lf 1105927) (lf 1105927)) (node (lf 12819226795) (lf 765688905285599240) (lf 12819226795) (lf 12819226795)) (node (lf 761941) (lf 101166210596902) (lf 761941) (lf 761941)) (lf 3359083)) (node (node (lf 1204243) (lf 116555078336584) (lf 1204243) (lf 1204243)) (node (lf 106115691372719) (lf 972886377069330440) (lf 106115691372719) (lf 106115691372719)) (lf 1941677) (lf 14630469643)) (node (node (lf 15944730714125) (lf 1130500272888872972) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933703852103) (lf 936830091722489876) (lf 48933703852103) (lf 48933703852103)) (lf 1810621) (lf 981870486714236956)) (node (node (lf 56628540153895) (lf 1130512369127571492) (lf 56628540153895) (lf 56628540153895)) (node (lf 51132995624981) (lf 7453250302382673575962) (lf 51132995624981) (lf 51132995624981)) (lf 3178801) (lf 139646433148968))) (node (node (node (lf 1155211) (lf 12885721152) (lf 1155211) (lf 1155211)) (node (lf 1466419) (lf 738672804676943880) (lf 1466419) (lf 1466419)) (node (lf 105784551419033653416149022) (lf 1071957878195994672) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3441021)) (node (node (lf 172037) (lf 981901273845153876) (lf 172037) (lf 172037)) (node (lf 175926222913568) (lf 6051225687487578062860) (lf 175926222913568) (lf 175926222913568)) (lf 15906513073) (lf 123154362794070)) (node (node (lf 2214846491) (lf 1130517865612050452) (lf 2214846491) (lf 2214846491)) (node (lf 113263322349706) (lf 7305793440084505690132) (lf 113263322349706) (lf 113263322349706)) (lf 3252619) (lf 819749693805658152)) (node (node (lf 1400875) (lf 138001058709546) (lf 1400875) (lf 1400875)) (node (lf 972894631594852500) (lf 107764488110112) (lf 972894631594852500) (lf 972894631594852500)) (lf 3350935) (lf 819749696892747820)))) (node (node (node (node (lf 548899) (lf 8265123224305089069100) (lf 548899) (lf 548899)) (node (lf 130304007577771) (lf 138004682702958) (lf 130304007577771) (lf 130304007577771)) (node (lf 6510288969) (lf 7674611236765148987428) (lf 6510288969) (lf 6510288969)) (lf 3424597)) (node (node (lf 81605370723245044590002182) (lf 15033172054) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101717107957911) (lf 101166075904008) (lf 101717107957911) (lf 101717107957911)) (node (lf 7181492323) (lf 108863999950918) (lf 7181492323) (lf 7181492323)) (lf 981870486713761803)) (node (node (lf 1543675913) (lf 1144037459110953056) (lf 1543675913) (lf 1543675913)) (node (lf 15235375299) (lf 828752500785184780) (lf 15235375299) (lf 15235375299)) (lf 1126035161941164210) (lf 954848888546983964)) (node (node (lf 1335331) (lf 1130496975293464602) (lf 1335331) (lf 1335331)) (node (lf 7449731147) (lf 7969741119849947774998) (lf 7449731147) (lf 7449731147)) (lf 3293463) (lf 704552))) (node (node (node (lf 7158066364012550996100) (lf 8043645207327418089526) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449485359) (lf 138002266046538) (lf 7449485359) (lf 7449485359)) (node (lf 1126020867820241050) (lf 7969885242734605287460) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3440993)) (node (node (lf 1140957193) (lf 17046683754) (lf 1140957193) (lf 1140957193)) (node (lf 12953526455) (lf 107764488110088) (lf 12953526455) (lf 12953526455)) (node (lf 61030076801067) (lf 972891875030270032) (lf 61030076801067) (lf 61030076801067)) (lf 94564711235595)) (node (node (lf 85232590831888008332066826) (lf 138001997414408) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 98530627489893313900199942) (lf 7969669061156398088212) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1040507) (lf 123155772080156)) (node (node (lf 8338730055520019054755) (lf 138001863180320) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 123159329751184) (lf 7969903249436533407766) (lf 123159329751184) (lf 123159329751184)) (lf 3260711) (lf 6711476264))) (node (node (node (lf 581639) (lf 9371927874227233570870) (lf 581639) (lf 581639)) (node (lf 16040583343) (lf 972854491231649800) (lf 16040583343) (lf 16040583343)) (node (lf 14832853205) (lf 7969876236634862157862) (lf 14832853205) (lf 14832853205)) (lf 3309935)) (node (node (lf 5570256915) (lf 139646433149000) (lf 5570256915) (lf 5570256915)) (node (lf 140200686117023) (lf 118753564753928) (lf 140200686117023) (lf 140200686117023)) (lf 69826438324271) (lf 835595)) (node (node (lf 10478164982626875768844) (lf 1130517865075179532) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 44535120437257) (lf 7231862348601457147924) (lf 44535120437257) (lf 44535120437257)) (lf 69826975096895) (lf 8265123215508996046876)) (node (node (lf 88859811120685952352403462) (lf 1130534359360454692) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12544200348022960848916) (lf 747687700647411744) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3391797) (lf 119853881704488))) (node (node (node (lf 1155085) (lf 14227767368) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 891795194289242120) (lf 12282388627) (lf 12282388627)) (node (lf 53332690018385) (lf 7969885249331675054128) (lf 53332690018385) (lf 53332690018385)) (lf 3359103)) (node (node (lf 117108525670533) (lf 1008926169741606998) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115624304824) (lf 7010456379322219577356) (lf 106115624304824) (lf 106115624304824)) (lf 1007699) (lf 139646433148939)) (node (node (lf 2080595991) (lf 137998775877654) (lf 2080595991) (lf 2080595991)) (node (lf 5436432453) (lf 7969885233938512265236) (lf 5436432453) (lf 5436432453)) (lf 3449251) (lf 981879282806915112)) (node (node (lf 10994736874783047434250) (lf 1130514568553513002) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 52232775720983) (lf 12348801056) (lf 52232775720983) (lf 52232775720983)) (lf 3547567) (lf 119858310889516)))) (node (node (node (node (lf 1204357) (lf 1008900881242652716) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 1130517868430622782) (lf 97318390243469) (lf 97318390243469)) (node (lf 52233044189259) (lf 7231916400593078714404) (lf 52233044189259) (lf 52233044189259)) (lf 3359063)) (node (node (lf 1695889) (lf 17046683734) (lf 1695889) (lf 1695889)) (node (lf 135802102669479) (lf 972867685371379720) (lf 135802102669479) (lf 135802102669479)) (node (lf 1603340847750594596) (lf 114361558089808) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 327691)) (node (node (lf 5972877321) (lf 137998104625160) (lf 5972877321) (lf 5972877321)) (node (lf 55531042054213) (lf 7969732107153134878732) (lf 55531042054213) (lf 55531042054213)) (lf 8523800631) (lf 85768618180636)) (node (node (lf 6644097059) (lf 1130511268944838682) (lf 6644097059) (lf 6644097059)) (node (lf 14027448523) (lf 855785094336987158) (lf 14027448523) (lf 14027448523)) (lf 3162395) (lf 835624))) (node (node (node (lf 4630585349) (lf 954863182332723254) (lf 4630585349) (lf 4630585349)) (node (lf 4228243495) (lf 1130534362313244752) (lf 4228243495) (lf 4228243495)) (node (lf 1810525) (lf 7305703377987562766374) (lf 1810525) (lf 1810525)) (lf 3391845)) (node (node (lf 3288473609) (lf 981890278728876096) (lf 3288473609) (lf 3288473609)) (node (lf 12684992669) (lf 118759604551688) (lf 12684992669) (lf 12684992669)) (lf 109412288167125515646877738) (lf 100061329932299)) (node (node (lf 711654513434574986) (lf 138003205521416) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 113263053914246) (lf 828747003763834900) (lf 113263053914246) (lf 113263053914246)) (lf 2056411) (lf 864776897073512476)) (node (node (lf 6778363941) (lf 138003205521440) (lf 6778363941) (lf 6778363941)) (node (lf 14698586323) (lf 972859989193064470) (lf 14698586323) (lf 14698586323)) (lf 3457321) (lf 116555078336552))) (node (node (node (lf 1140924421) (lf 100062404050998) (lf 1140924421) (lf 1140924421)) (node (lf 11215841098488869093392) (lf 747678904554258440) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14832803997) (lf 972868785286086694) (lf 14832803997) (lf 14832803997)) (lf 3506547)) (node (node (lf 14161191059) (lf 1144037459110920264) (lf 14161191059) (lf 14161191059)) (node (lf 1144019871287656606) (lf 6124985642184786214924) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 17114718415) (lf 17046790270)) (node (node (lf 121506572230797) (lf 137998641659924) (lf 121506572230797) (lf 121506572230797)) (node (lf 12101460469257547055112) (lf 828753600833699860) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 14093884496544902398014) (lf 9371927859933582409756)) (node (node (lf 100067236438150) (lf 138001058676774) (lf 100067236438150) (lf 100067236438150)) (node (lf 121510330785941) (lf 909817289648668704) (lf 121510330785941) (lf 121510330785941)) (lf 3522869) (lf 123152416636968))) (node (node (node (lf 6346382602072256233604) (lf 819272) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 169328146415636) (lf 84664543035400) (lf 169328146415636) (lf 169328146415636)) (node (lf 12986944728738600517712) (lf 891817192172601406) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 85764591550471)) (node (node (lf 116558232961156) (lf 123152013983830) (lf 116558232961156) (lf 116558232961156)) (node (lf 1597507) (lf 7969687071156861091852) (lf 1597507) (lf 1597507)) (lf 679987) (lf 1144034160575987723)) (node (node (lf 6375596055) (lf 1130500273559961622) (lf 6375596055) (lf 6375596055)) (node (lf 6241738765) (lf 101165136347158) (lf 6241738765) (lf 6241738765)) (lf 3211529) (lf 94565113888808)) (node (node (lf 95668988559498) (lf 138001058758704) (lf 95668988559498) (lf 95668988559498)) (node (lf 103367511432038939215151174) (lf 936857579513495584) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3227975) (lf 8043645201829859950636)))) (node (node (node (node (lf 1335431) (lf 1144008871808630828) (lf 1335431) (lf 1335431)) (node (lf 8707655931444491223180) (lf 138001863393348) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232909905947) (lf 882806693040783396) (lf 52232909905947) (lf 52232909905947)) (lf 3539287)) (node (node (lf 1302663) (lf 14630600794) (lf 1302663) (lf 1302663)) (node (lf 135802505322663) (lf 936839987327189000) (lf 135802505322663) (lf 135802505322663)) (node (lf 61029808365607) (lf 7674737355146901635140) (lf 61029808365607) (lf 61029808365607)) (lf 123154362794024)) (node (node (lf 5972959241) (lf 16844587016) (lf 5972959241) (lf 5972959241)) (node (lf 116561454579844) (lf 7305676342096147333132) (lf 116561454579844) (lf 116561454579844)) (lf 2089207) (lf 774704904525938716)) (node (node (lf 11476967587) (lf 137999044821018) (lf 11476967587) (lf 11476967587)) (node (lf 16040714443) (lf 972878684648833046) (lf 16040714443) (lf 16040714443)) (lf 3375389) (lf 954868679756480552))) (node (node (node (lf 13221601413) (lf 981884780365398070) (lf 13221601413) (lf 13221601413)) (node (lf 11879702695) (lf 666609712007053320) (lf 11879702695) (lf 11879702695)) (node (lf 6241869853) (lf 891813892429758502) (lf 6241869853) (lf 6241869853)) (lf 3539301)) (node (node (lf 5436219409) (lf 105560230625344) (lf 5436219409) (lf 5436219409)) (node (lf 11732417495893667069982) (lf 936856480001851400) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 7315742765) (lf 14227767307)) (node (node (lf 981871590588432522) (lf 1130488178260787212) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 113263053914246) (lf 738671705165398036) (lf 113263053914246) (lf 113263053914246)) (lf 2056413) (lf 8043735265026314502172)) (node (node (lf 11074289796) (lf 1130500274499485732) (lf 11074289796) (lf 11074289796)) (node (lf 14698569875) (lf 891797393312579610) (lf 14698569875) (lf 14698569875)) (lf 3391789) (lf 123151745466408))) (node (node (node (lf 106507) (lf 116561118134336) (lf 106507) (lf 106507)) (node (lf 12953460909) (lf 936830091722391560) (lf 12953460909) (lf 12953460909)) (node (lf 69825498701911) (lf 909820589526040618) (lf 69825498701911) (lf 69825498701911)) (lf 3219847)) (node (node (lf 1220629) (lf 116554944135252) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 6051207673089068548108) (lf 1581121) (lf 1581121)) (lf 1958065) (lf 123154362794056)) (node (node (lf 990895282651873428) (lf 138001058529300) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 7181393995) (lf 891813891221798932) (lf 7181393995) (lf 7181393995)) (lf 3162371) (lf 9371954881531346681884)) (node (node (lf 26940786663433) (lf 1130517866820010022) (lf 26940786663433) (lf 26940786663433)) (node (lf 119311307415701) (lf 972868784883023904) (lf 119311307415701) (lf 119311307415701)) (lf 3211583) (lf 139646433263656))) (node (node (node (lf 774704907278172292) (lf 14227783764) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 34638307680279) (lf 96760244731912) (lf 34638307680279) (lf 34638307680279)) (node (lf 123709890961617) (lf 909834889216999492) (lf 123709890961617) (lf 123709890961617)) (lf 774704900767711243)) (node (node (lf 5838921751) (lf 139646433280086) (lf 5838921751) (lf 5838921751)) (node (lf 13356277955) (lf 747674506507845644) (lf 13356277955) (lf 13356277955)) (lf 2023635) (lf 7114358795)) (node (node (lf 12819095703) (lf 1130514567211335702) (lf 12819095703) (lf 12819095703)) (node (lf 12249124504285802430476) (lf 6125057705276382412822) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 3162383) (lf 981884780365135912)) (node (node (lf 59926672416811) (lf 1130517867491098672) (lf 59926672416811) (lf 59926672416811)) (node (lf 48934106603593) (lf 972891874627551264) (lf 48934106603593) (lf 48934106603593)) (lf 3490121) (lf 94564845682732))))) (node (node (node (node (node (lf 286731) (lf 981879282807259180) (lf 286731) (lf 286731)) (node (lf 11068532857727317475340) (lf 138002266783818) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53332287332425) (lf 7305658340891777351716) (lf 53332287332425) (lf 53332287332425)) (lf 3178833)) (node (node (lf 647179) (lf 14227947604) (lf 647179) (lf 647179)) (node (lf 11437512784544503578646) (lf 6308495368) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709823844560) (lf 909835988728627270) (lf 123709823844560) (lf 123709823844560)) (lf 954848892238331932)) (node (node (lf 100066162565254) (lf 1144034160576086106) (lf 100066162565254) (lf 100066162565254)) (node (lf 14161600707) (lf 6125057699778824273932) (lf 14161600707) (lf 14161600707)) (lf 1859795) (lf 819740897712603164)) (node (node (lf 4362346513) (lf 137999044313114) (lf 4362346513) (lf 4362346513)) (node (lf 7449747535) (lf 6494001593950499291158) (lf 7449747535) (lf 7449747535)) (lf 3326223) (lf 12885426216))) (node (node (node (lf 1335443) (lf 12214648886) (lf 1335443) (lf 1335443)) (node (lf 3288719403) (lf 138001997611078) (lf 3288719403) (lf 3288719403)) (node (lf 104576584825608357357895706) (lf 1071957877390688292) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3318163)) (node (node (lf 1695919) (lf 835684) (lf 1695919) (lf 1695919)) (node (lf 9076626847213796245654) (lf 891809487940616200) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 13208400238163494748198) (lf 7969930297422576746566) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 954857684640038923)) (node (node (lf 50029725442067) (lf 16845832200) (lf 50029725442067) (lf 50029725442067)) (node (lf 56629748359235) (lf 5682272796012252938260) (lf 56629748359235) (lf 56629748359235)) (lf 1777849) (lf 10469572636)) (node (node (lf 15235080355) (lf 138000520839200) (lf 15235080355) (lf 15235080355)) (node (lf 12396644407632502259728) (lf 7674737329858134196246) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3293473) (lf 105559961894952))) (node (node (node (lf 73735) (lf 1144014369366655030) (lf 73735) (lf 73735)) (node (lf 16040452267) (lf 792710503452475400) (lf 16040452267) (lf 16040452267)) (node (lf 6241820701) (lf 1071957877524906022) (lf 6241820701) (lf 6241820701)) (lf 3457387)) (node (node (lf 1812111379) (lf 1144030862041055304) (lf 1812111379) (lf 1812111379)) (node (lf 106115691372703) (lf 108857959956488) (lf 106115691372703) (lf 106115691372703)) (lf 1957999) (lf 14630871130)) (node (node (lf 18143888187405) (lf 1130507969470382092) (lf 18143888187405) (lf 18143888187405)) (node (lf 44535120453641) (lf 972858889278324756) (lf 44535120453641) (lf 44535120453641)) (lf 137454792966332) (lf 1008892084881113116)) (node (node (lf 88858040197222780681601030) (lf 1130514568150859812) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12544200349672429731908) (lf 882806692369694746) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3260721) (lf 1008926169741606952))) (node (node (node (lf 1269899) (lf 12885737536) (lf 1269899) (lf 1269899)) (node (lf 450611) (lf 747680004065902600) (lf 450611) (lf 450611)) (node (lf 105785658228184424664121374) (lf 7305793455477668479024) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3473789)) (node (node (lf 696341) (lf 9371927890719907987540) (lf 696341) (lf 696341)) (node (lf 106115691389105) (lf 6125012663782550487052) (lf 106115691389105) (lf 106115691389105)) (lf 1712305) (lf 123151745466379)) (node (node (lf 2214846487) (lf 137998642167828) (lf 2214846487) (lf 2214846487)) (node (lf 119860593516682) (lf 7674728321559367811092) (lf 119860593516682) (lf 119860593516682)) (lf 3293443) (lf 11543085096)) (node (node (lf 10994466657705893576714) (lf 1130507971483648042) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 990909030104334484) (lf 108863999754272) (lf 990909030104334484) (lf 990909030104334484)) (lf 3408193) (lf 105564659515436)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981879283478380588) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119232770189) (lf 1130511271360757822) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101272277) (lf 7969759141945038684196) (lf 15101272277) (lf 15101272277)) (lf 3473749)) (node (node (lf 1187975) (lf 819286) (lf 1187975) (lf 1187975)) (node (lf 105015777091751) (lf 891802890870751240) (lf 105015777091751) (lf 105015777091751)) (node (lf 15235301538) (lf 1071965575314260038) (lf 15235301538) (lf 15235301538)) (lf 981870490002604060)) (node (node (lf 5972877333) (lf 123152416686176) (lf 5972877333) (lf 5972877333)) (node (lf 1613893) (lf 7305649320498383061004) (lf 1613893) (lf 1613893)) (lf 2023543) (lf 85767678656540)) (node (node (lf 2617548835) (lf 1130500273828397082) (lf 2617548835) (lf 2617548835)) (node (lf 6375989319) (lf 747680007824130070) (lf 6375989319) (lf 6375989319)) (lf 3408153) (lf 14630469672))) (node (node (node (lf 872488965) (lf 954863182198407222) (lf 872488965) (lf 872488965)) (node (lf 3154468903) (lf 1130534361910591562) (lf 3154468903) (lf 3154468903)) (node (lf 1126020867820175514) (lf 7969930278730879074340) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3490145)) (node (node (lf 2214731789) (lf 981890277923536960) (lf 2214731789) (lf 2214731789)) (node (lf 12886417590) (lf 108863999754248) (lf 12886417590) (lf 12886417590)) (node (lf 61030076604459) (lf 8781623070961850581072) (lf 61030076604459) (lf 61030076604459)) (lf 94565113888779)) (node (node (lf 10404368998033204142090) (lf 138002265882632) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 98531217785703672605851654) (lf 675621314274443284) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1007723) (lf 10469802012)) (node (node (lf 3020234789) (lf 138001997414432) (lf 3020234789) (lf 3020234789)) (node (lf 5839167571) (lf 7969930271034297679894) (lf 5839167571) (lf 5839167571)) (lf 3309863) (lf 116554004594728))) (node (node (node (lf 1237127) (lf 1008906378800791606) (lf 1237127) (lf 1237127)) (node (lf 1450033) (lf 675621309442588680) (lf 1450033) (lf 1450033)) (node (lf 14832853149) (lf 7674737338654227218470) (lf 14832853149) (lf 14832853149)) (lf 3482023)) (node (node (lf 10134659219) (lf 1008926169741606984) (lf 10134659219) (lf 10134659219)) (node (lf 140200551833759) (lf 5534689831825006821388) (lf 140200551833759) (lf 140200551833759)) (lf 69826438291535) (lf 868363)) (node (node (lf 86322065875085) (lf 137998105296908) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933166948361) (lf 7453223277486374420500) (lf 48933166948361) (lf 48933166948361)) (lf 69826438225983) (lf 981870487385358364)) (node (node (lf 819750800901554310) (lf 1130496976098770982) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12544200349672429617172) (lf 765702099425329184) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3424565) (lf 1144034160575987752))) (node (node (node (lf 3020136461) (lf 704584) (lf 3020136461) (lf 3020136461)) (node (lf 100067571941522) (lf 936831191234035720) (lf 100067571941522) (lf 100067571941522)) (node (lf 53332690018337) (lf 7969930285327948841008) (lf 53332690018337) (lf 53332690018337)) (lf 3383707)) (node (node (lf 85771907383428) (lf 119853479051350) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115624304816) (lf 7305604284502109274124) (lf 106115624304816) (lf 106115624304816)) (lf 1007667) (lf 1008926169741606919)) (node (node (lf 4228112411) (lf 1130493676490096662) (lf 4228112411) (lf 4228112411)) (node (lf 6241787979) (lf 7969930269934786052116) (lf 6241787979) (lf 6241787979)) (lf 3514795) (lf 1008900880973791272)) (node (node (lf 783720904639398026) (lf 1130517867088445482) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 48934106488855) (lf 130854232637472) (lf 48934106488855) (lf 48934106488855)) (lf 3195205) (lf 123156845821996)))) (node (node (node (node (lf 1335429) (lf 1008900881376870444) (lf 1335429) (lf 1335429)) (node (lf 130304007577741) (lf 138001460740158) (lf 130304007577741) (lf 130304007577741)) (node (lf 52233044189211) (lf 7305703376888051138596) (lf 52233044189211) (lf 52233044189211)) (lf 3408215)) (node (node (lf 1302667) (lf 123159932829786) (lf 1302667) (lf 1302667)) (node (lf 105015642841239) (lf 101166210138120) (lf 105015642841239) (lf 105015642841239)) (node (lf 1603336999258325028) (lf 118759604600920) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 105562176487464)) (node (node (lf 2214764553) (lf 137998641561608) (lf 2214764553) (lf 2214764553)) (node (lf 6778691653) (lf 8781388846397831544844) (lf 6778691653) (lf 6778691653)) (lf 7986798679) (lf 1144000075715117084)) (node (node (lf 3422904355) (lf 1130512368456482842) (lf 3422904355) (lf 3422904355)) (node (lf 14027448519) (lf 882806692101259286) (lf 14027448519) (lf 14027448519)) (lf 3195163) (lf 868392))) (node (node (node (lf 2483134469) (lf 8043735279319965663286) (lf 2483134469) (lf 2483134469)) (node (lf 7449468967) (lf 138003205570648) (lf 7449468967) (lf 7449468967)) (node (lf 6510321755) (lf 7969786164642314584102) (lf 6510321755) (lf 6510321755)) (lf 3424613)) (node (node (lf 5435957257) (lf 9371927879724791709760) (lf 5435957257) (lf 5435957257)) (node (lf 105565801250972) (lf 12348801032) (lf 105565801250972) (lf 105565801250972)) (lf 1941613) (lf 12885426187)) (node (node (lf 8043492070650799079562) (lf 16845094920) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 113263053914246) (lf 7305604288900155785236) (lf 113263053914246) (lf 113263053914246)) (lf 893021) (lf 864776897476165660)) (node (node (lf 6778298373) (lf 16845094944) (lf 6778298373) (lf 6778298373)) (node (lf 14295916739) (lf 738675003700281370) (lf 14295916739) (lf 14295916739)) (lf 3522857) (lf 116555346772008))) (node (node (node (lf 2751602697) (lf 1144014369366769718) (lf 2751602697) (lf 2751602697)) (node (lf 11215908654132681342992) (lf 101165002031112) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332690034775) (lf 828759099868315690) (lf 53332690034775) (lf 53332690034775)) (lf 3252619)) (node (node (lf 10403111059) (lf 139646433263688) (lf 10403111059) (lf 10403111059)) (node (lf 1144019871287591070) (lf 828743704692031500) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 139654017433774) (lf 105562176667712)) (node (node (lf 103914386137229) (lf 1130494775867523092) (lf 103914386137229) (lf 103914386137229)) (node (lf 12101460473106039078920) (lf 828759098391920660) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 140204511772910) (lf 1008892085149630492)) (node (node (lf 819750800901554310) (lf 1130507971215212582) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117112149942421) (lf 972867685371379744) (lf 117112149942421) (lf 117112149942421)) (lf 3359031) (lf 1144037459110920232))) (node (node (node (lf 702640716170477700) (lf 835656) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 20669825044) (lf 101165404733448) (lf 20669825044) (lf 20669825044)) (node (lf 12986944728738600517664) (lf 936853188446388286) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 85770966990876)) (node (node (lf 954848892909928580) (lf 123152416637014) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4765294659) (lf 693631314737446924) (lf 4765294659) (lf 4765294659)) (lf 13651140118577370775602) (lf 1144034161448697946)) (node (node (lf 6375858207) (lf 138001058545686) (lf 6375858207) (lf 6375858207)) (node (lf 7315480589) (lf 891795194289324054) (lf 7315480589) (lf 7315480589)) (lf 3227913) (lf 1144008871808172072)) (node (node (lf 1417261) (lf 1130507971886301232) (lf 1417261) (lf 1417261)) (node (lf 103367511432038939215151126) (lf 972886377069330464) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293511) (lf 864785693166534700)))) (node (node (node (node (lf 1597575) (lf 12214403126) (lf 1597575) (lf 1597575)) (node (lf 8707709976289488486540) (lf 1130534361507938372) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232909840411) (lf 891813892295540772) (lf 52232909840411) (lf 52232909840411)) (lf 3359067)) (node (node (lf 1433735) (lf 139652607492186) (lf 1433735) (lf 1433735)) (node (lf 135801968320663) (lf 972868784883023880) (lf 135801968320663) (lf 135801968320663)) (node (lf 65428391780391) (lf 7969885260326791331908) (lf 65428391780391) (lf 65428391780391)) (lf 6711214091)) (node (node (lf 1261056276323024916) (lf 137999715434504) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 13222035588) (lf 7969759128750899150860) (lf 13222035588) (lf 13222035588)) (lf 2023607) (lf 7822239228152575868956)) (node (node (lf 12013838499) (lf 1130534358689366042) (lf 12013838499) (lf 12013838499)) (node (lf 16040714439) (lf 101165136855062) (lf 16040714439) (lf 16040714439)) (lf 3391773) (lf 105558888153128))) (node (node (node (lf 11074183301) (lf 1008906378532274230) (lf 11074183301) (lf 11074183301)) (node (lf 12819243183) (lf 693631310173929480) (lf 12819243183) (lf 12819243183)) (node (lf 6510321749) (lf 909828290939273254) (lf 6510321749) (lf 6510321749)) (lf 3359079)) (node (node (lf 11879456909) (lf 1144019866924957760) (lf 11879456909) (lf 11879456909)) (node (lf 11732696719620923834398) (lf 972885277557686280) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 893029) (lf 704523)) (node (node (lf 1286173) (lf 137998104789004) (lf 1286173) (lf 1286173)) (node (lf 44535120453701) (lf 747678904554356756) (lf 44535120453701) (lf 44535120453701)) (lf 2056381) (lf 954848889621086236)) (node (node (lf 94569074278532) (lf 101166076616740) (lf 94569074278532) (lf 94569074278532)) (node (lf 981901281160872082) (lf 936833390257373210) (lf 981901281160872082) (lf 981901281160872082)) (lf 3440941) (lf 6711590952))) (node (node (node (lf 221195) (lf 12885606464) (lf 221195) (lf 221195)) (node (lf 11879686289) (lf 972858889278226440) (lf 11879686289) (lf 11879686289)) (node (lf 52232909938767) (lf 855785096081817648) (lf 52232909938767) (lf 52232909938767)) (lf 3375485)) (node (node (lf 172051) (lf 1144030862041071700) (lf 172051) (lf 172051)) (node (lf 35738356162593) (lf 6272568601973985820684) (lf 35738356162593) (lf 35738356162593)) (lf 16040730801) (lf 7114129419)) (node (node (lf 990895282651873420) (lf 1130507970007253012) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 58829979639883) (lf 936849887495585812) (lf 58829979639883) (lf 58829979639883)) (lf 3187075) (lf 85768752889884)) (node (node (lf 26940786647049) (lf 137999850127398) (lf 26940786647049) (lf 26940786647049)) (node (lf 121510330671253) (lf 909820588183601184) (lf 121510330671253) (lf 121510330671253)) (lf 3244351) (lf 7114375208))) (node (node (node (lf 139275) (lf 119860995244116) (lf 139275) (lf 139275)) (node (lf 34638307581975) (lf 12348293128) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709823844560) (lf 936856486981271620) (lf 123709823844560) (lf 123709823844560)) (lf 819740903416971292)) (node (node (lf 84023517546408279781031942) (lf 1008926170010091610) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 13624713411) (lf 101164465258508) (lf 13624713411) (lf 13624713411)) (lf 2023603) (lf 139647037456486)) (node (node (lf 104464276209814) (lf 1130517865746268182) (lf 104464276209814) (lf 104464276209814)) (node (lf 1695823) (lf 6272631657866327261206) (lf 1695823) (lf 1695823)) (lf 3211535) (lf 1008906378532012072)) (node (node (lf 24741897609229) (lf 138000521216048) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973401685) (lf 114355518177312) (lf 5973401685) (lf 5973401685)) (lf 3195211) (lf 1144008871808401452))))) (node (node (node (node (node (lf 286739) (lf 94564711579692) (lf 286739) (lf 286739)) (node (lf 97318390292645) (lf 138002669437008) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510288981) (lf 7969741127546529169444) (lf 6510288981) (lf 6510288981)) (lf 3375445)) (node (node (lf 253959) (lf 139652204838996) (lf 253959) (lf 253959)) (node (lf 11437512780695877238806) (lf 765702099425329160) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6913040483) (lf 936857586492899398) (lf 6913040483) (lf 6913040483)) (lf 85767678558219)) (node (node (lf 819742003734659206) (lf 1144034160576118874) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 15235342531) (lf 6272631652368769122316) (lf 15235342531) (lf 15235342531)) (lf 1859763) (lf 10469310492)) (node (node (lf 6510092321) (lf 1130493676758532122) (lf 6510092321) (lf 6510092321)) (node (lf 5302214727) (lf 828753600967917590) (lf 5302214727) (lf 5302214727)) (lf 3227927) (lf 589864))) (node (node (node (lf 1597587) (lf 12214681654) (lf 1597587) (lf 1597587)) (node (lf 3288719399) (lf 1130534361642156102) (lf 3288719399) (lf 3288719399)) (node (lf 104576584816600607743361050) (lf 7969876235535350530084) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3375457)) (node (node (lf 7600842271574581133446) (lf 868452) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076653869361651826838) (lf 972874282441244680) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 61030211084331) (lf 936857580453101638) (lf 61030211084331) (lf 61030211084331)) (lf 94563771711499)) (node (node (lf 50029859659795) (lf 138001460477960) (lf 50029859659795) (lf 50029859659795)) (node (lf 56630687899719) (lf 675621310113693716) (lf 56630687899719) (lf 56630687899719)) (lf 16510550200) (lf 116558702215196)) (node (node (lf 12013887651) (lf 16845832224) (lf 12013887651) (lf 12013887651)) (node (lf 15101206735) (lf 7969885235038023893014) (lf 15101206735) (lf 15101206735)) (lf 3162407) (lf 1144019866924613672))) (node (node (node (lf 188423) (lf 8265123229802647207990) (lf 188423) (lf 188423)) (node (lf 12819226791) (lf 101164465094664) (lf 12819226791) (lf 12819226791)) (node (lf 761885) (lf 7305793449980110340134) (lf 761885) (lf 761885)) (lf 3539307)) (node (node (lf 1812127763) (lf 119852807929928) (lf 1812127763) (lf 1812127763)) (node (lf 140200686117047) (lf 972891874627551240) (lf 140200686117047) (lf 140200686117047)) (lf 69826438324327) (lf 819211)) (node (node (lf 10478164982626875817996) (lf 1130512367516958732) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 48933166964745) (lf 81370168950804) (lf 48933166964745) (lf 48933166964745)) (lf 2089087) (lf 85768618557468)) (node (node (lf 88859811084653856798556166) (lf 1130517866685792292) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12544200349672429731860) (lf 891813891624452122) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3309873) (lf 119853479051304))) (node (node (node (lf 1400971) (lf 12885770304) (lf 1400971) (lf 1400971)) (node (lf 417811) (lf 792716001010696200) (lf 417811) (lf 417811)) (node (lf 105785658223678075989245982) (lf 7969876242132420296752) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3506557)) (node (node (lf 5704491029) (lf 116555078467668) (lf 5704491029) (lf 5704491029)) (node (lf 106115557171377) (lf 6272586616372495335436) (lf 106115557171377) (lf 106115557171377)) (lf 130857723101360) (lf 9060532310)) (node (node (lf 4228128799) (lf 1130534358286712852) (lf 4228128799) (lf 4228128799)) (node (lf 119860392116362) (lf 7969876226739257507860) (lf 119860392116362) (lf 119860392116362)) (lf 3318163) (lf 864785690750451752)) (node (node (lf 90068884478223274941366282) (lf 1130511270018580522) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 990910679573102740) (lf 114361557975072) (lf 990910679573102740) (lf 990910679573102740)) (lf 3440961) (lf 11543314476)))) (node (node (node (node (lf 1106053) (lf 981879283612598316) (lf 1106053) (lf 1106053)) (node (lf 130303739125901) (lf 1130512370872401982) (lf 130303739125901) (lf 130303739125901)) (node (lf 15034163412) (lf 765702102915039268) (lf 15034163412) (lf 15034163412)) (lf 3490133)) (node (node (lf 1302673) (lf 835670) (lf 1302673) (lf 1302673)) (node (lf 105015777091735) (lf 909817289648668680) (lf 105015777091735) (lf 105015777091735)) (node (lf 55531981545509) (lf 936859785516154954) (lf 55531981545509) (lf 55531981545509)) (lf 1008892087766876188)) (node (node (lf 2214780937) (lf 1144037459110969440) (lf 2214780937) (lf 2214780937)) (node (lf 5704851525) (lf 7453223273088327909388) (lf 5704851525) (lf 5704851525)) (lf 8523800679) (lf 981870486713860124)) (node (node (lf 2885984291) (lf 138001058578458) (lf 2885984291) (lf 2885984291)) (node (lf 7449731143) (lf 6494019608349008805910) (lf 7449731143) (lf 7449731143)) (lf 3490073) (lf 15033172008))) (node (node (node (lf 1409359877) (lf 100062403821622) (lf 1409359877) (lf 1409359877)) (node (lf 4228243499) (lf 972891876976427088) (lf 4228243499) (lf 4228243499)) (node (lf 9224362949183415074970) (lf 828755801064947750) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3514795)) (node (node (lf 3288473613) (lf 8265123235300205346880) (lf 3288473613) (lf 3288473613)) (node (lf 12953559213) (lf 111063023042568) (lf 12953559213) (lf 12953559213)) (lf 58830516477995) (lf 12214951990)) (node (node (lf 10404368998033136959498) (lf 114357464334344) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 98531217821735768226848774) (lf 6051225691885624573972) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1007707) (lf 864776896133988380)) (node (node (lf 55528357437477) (lf 138002265882656) (lf 55528357437477) (lf 55528357437477)) (node (lf 6107603027) (lf 936831192174034966) (lf 6107603027) (lf 6107603027)) (lf 3408169) (lf 981901273039798312))) (node (node (node (lf 1368199) (lf 1008906378935009334) (lf 1368199) (lf 1368199)) (node (lf 35737416605737) (lf 693635708220506120) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101305045) (lf 7969885243834116915238) (lf 15101305045) (lf 15101305045)) (lf 3359091)) (node (node (lf 10403094675) (lf 119853881704520) (lf 10403094675) (lf 10403094675)) (node (lf 864796144030826654) (lf 666609712812425228) (lf 864796144030826654) (lf 864796144030826654)) (lf 13503584176538449985582) (lf 17046757502)) (node (node (lf 103914386186389) (lf 1130534357749841932) (lf 103914386186389) (lf 103914386186389)) (node (lf 48933703852041) (lf 7674584206371291693076) (lf 48933703852041) (lf 48933703852041)) (lf 14093884496544902529118) (lf 981870487519576092)) (node (node (lf 95668720124038) (lf 1130500274633703462) (lf 95668720124038) (lf 95668720124038)) (node (lf 119311307530437) (lf 792723697592205344) (lf 119311307530437) (lf 119311307530437)) (lf 3473717) (lf 123152013983784))) (node (node (node (lf 80999653353768227677749252) (lf 14630469704) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 20669939748) (lf 972859988789870600) (lf 20669939748) (lf 20669939748)) (node (lf 53332689952801) (lf 972874282844225584) (lf 53332689952801) (lf 53332689952801)) (lf 3441023)) (node (node (lf 954848892909928580) (lf 119853881704534) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115624272048) (lf 7453178237092054122508) (lf 106115624272048) (lf 106115624272048)) (lf 811091) (lf 119853479051275)) (node (node (lf 6375596059) (lf 1130494776001740822) (lf 6375596059) (lf 6375596059)) (node (lf 5436432397) (lf 972858889681436692) (lf 5436432397) (lf 5436432397)) (lf 3547567) (lf 94564711235624)) (node (node (lf 95669055742090) (lf 138000118562858) (lf 95669055742090) (lf 95669055742090)) (node (lf 52232641470535) (lf 972885277557686304) (lf 52232641470535) (lf 52232641470535)) (lf 3162439) (lf 11543543852)))) (node (node (node (node (lf 1597573) (lf 94564845912108) (lf 1597573) (lf 1597573)) (node (lf 6936768500368374268044) (lf 1130534361105285182) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51133398212635) (lf 7674638258362913259556) (lf 51133398212635) (lf 51133398212635)) (lf 3424599)) (node (node (lf 1433739) (lf 14630551642) (lf 1433739) (lf 1433739)) (node (lf 100617327796375) (lf 882796790993436680) (lf 100617327796375) (lf 100617327796375)) (node (lf 13134568224772871192612) (lf 1071975470918910040) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 9060286504)) (node (node (lf 5972959253) (lf 137998775795720) (lf 5972959253) (lf 5972959253)) (node (lf 97926681115941660810297348) (lf 828753600296828940) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7986798647) (lf 7822194192156302082076)) (node (node (lf 6644129827) (lf 1130514567479771162) (lf 6644129827) (lf 6644129827)) (node (lf 16040730831) (lf 891813891356016662) (lf 16040730831) (lf 16040730831)) (lf 3277083) (lf 17046683688))) (node (node (node (lf 10000375941) (lf 954863183272247350) (lf 10000375941) (lf 10000375941)) (node (lf 7449600047) (lf 1130534362850115672) (lf 7449600047) (lf 7449600047)) (node (lf 6241869909) (lf 855785095410728998) (lf 6241869909) (lf 6241869909)) (lf 3457381)) (node (node (lf 3288604689) (lf 1008911876358930496) (lf 3288604689) (lf 3288604689)) (node (lf 1564735) (lf 130854232637448) (lf 1564735) (lf 1564735)) (lf 7315742821) (lf 1105992)) (node (node (lf 981871590655615114) (lf 138004682096648) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 13356253318) (lf 7674539170375017906196) (lf 13356253318) (lf 13356253318)) (lf 208915397443676) (lf 954848888547246108)) (node (node (lf 94569074278532) (lf 138004682096672) (lf 94569074278532) (lf 94569074278532)) (node (lf 14295916691) (lf 747682203089240090) (lf 14295916691) (lf 14295916691)) (lf 3195179) (lf 1144030862041055272))) (node (node (node (lf 4899282953) (lf 1144014369366786102) (lf 4899282953) (lf 4899282953)) (node (lf 11215908654132681310224) (lf 882786895388639240) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 53332690034767) (lf 7969786166841337839658) (lf 53332690034767) (lf 53332690034767)) (lf 3449251)) (node (node (lf 12013723795) (lf 981901273039814740) (lf 12013723795) (lf 12013723795)) (node (lf 9371810785588483047582) (lf 7305577262904345001996) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1958125) (lf 1144019866924613643)) (node (node (lf 846763051944411276) (lf 1130496974890811412) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1663051) (lf 855785094202769428) (lf 1663051) (lf 1663051)) (lf 1148555360443678910) (lf 1008892085283848220)) (node (node (lf 26940786663461) (lf 1130512369261789222) (lf 26940786663461) (lf 26940786663461)) (node (lf 121510599237829) (lf 792724797103849504) (lf 121510599237829) (lf 121510599237829)) (lf 3424567) (lf 6845923368))) (node (node (node (lf 774698310208405636) (lf 868424) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1499191) (lf 90162369658888) (lf 1499191) (lf 1499191)) (node (lf 12986944728738332016672) (lf 972881985465417790) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 85764591550475)) (node (node (lf 116558702747780) (lf 6845923414) (lf 116558702747780) (lf 116558702747780)) (node (lf 5033746499) (lf 8781343810401557757964) (lf 5033746499) (lf 5033746499)) (lf 2056439) (lf 123152013983755)) (node (node (lf 10671579287) (lf 1130507970141470742) (lf 10671579287) (lf 10671579287)) (node (lf 5436383245) (lf 972859988789952534) (lf 5436383245) (lf 5436383245)) (lf 3326217) (lf 12214255656)) (node (node (lf 26941055131685) (lf 1130512369932877872) (lf 26941055131685) (lf 26941055131685)) (node (lf 1777753) (lf 108857959956512) (lf 1777753) (lf 1777753)) (lf 3342663) (lf 864785693569187884)))) (node (node (node (node (lf 1204363) (lf 12214517814) (lf 1204363) (lf 1204363)) (node (lf 8707709974640019669132) (lf 1130514570432561222) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 50033349713947) (lf 936849888569327652) (lf 50033349713947) (lf 50033349713947)) (lf 3440987)) (node (node (lf 1695879) (lf 15033204832) (lf 1695879) (lf 1695879)) (node (lf 7010591510958326464662) (lf 91265773649928) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 61029808136231) (lf 891820484667686980) (lf 61029808136231) (lf 61029808136231)) (lf 6845431819)) (node (node (lf 1261056275651919880) (lf 137999849668616) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 116561454579844) (lf 765688908775505932) (lf 116561454579844) (lf 116561454579844)) (lf 17114783927) (lf 819740899860201500)) (node (node (lf 15235063971) (lf 137999715434528) (lf 15235063971) (lf 15235063971)) (node (lf 1071971074416656582) (lf 1071957876451164182) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 3440925) (lf 981890277923356712))) (node (node (node (lf 13221666949) (lf 100062269718582) (lf 13221666949) (lf 13221666949)) (node (lf 16040468655) (lf 76967961526280) (lf 16040468655) (lf 16040468655)) (node (lf 794717) (lf 936849888703545382) (lf 794717) (lf 794717)) (lf 3408231)) (node (node (lf 14026940557) (lf 116554004594760) (lf 14026940557) (lf 14026940557)) (node (lf 96114251527134608588390430) (lf 107758448312328) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 7315693613) (lf 1138774)) (node (node (lf 18143888236565) (lf 1130493675819008012) (lf 18143888236565) (lf 18143888236565)) (node (lf 48933166964805) (lf 101165002129428) (lf 48933166964805) (lf 48933166964805)) (lf 1941725) (lf 954848889755303964)) (node (node (lf 11544076420) (lf 138001058660388) (lf 11544076420) (lf 11544076420)) (node (lf 1744981) (lf 972862187813208090) (lf 1744981) (lf 1744981)) (lf 3506477) (lf 6845808680))) (node (node (node (lf 352267) (lf 119859653066816) (lf 352267) (lf 352267)) (node (lf 12953460881) (lf 81370168852488) (lf 12953460881) (lf 12953460881)) (node (lf 69825364451415) (lf 891813893100847152) (lf 69825364451415) (lf 69825364451415)) (lf 3391869)) (node (node (lf 237589) (lf 8265123246295321624660) (lf 237589) (lf 237589)) (node (lf 175926223028272) (lf 6493929530858903093260) (lf 175926223028272) (lf 175926223028272)) (lf 1941713) (lf 116557292945492)) (node (node (lf 990895282651824268) (lf 1130512368053829652) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 99740291233317385788735498) (lf 972878684514615316) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3195139) (lf 1144000075715608604)) (node (node (lf 1333088032240467976) (lf 1130534359494672422) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 990910679573217476) (lf 972874282441244704) (lf 990910679573217476) (lf 990910679573217476)) (lf 3277119) (lf 139646433280040))) (node (node (node (lf 139271) (lf 123159530176596) (lf 139271) (lf 139271)) (node (lf 65425170161703) (lf 108856349032456) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101296856) (lf 972885284000301124) (lf 15101296856) (lf 15101296856)) (lf 10469212171)) (node (node (lf 819742003734659206) (lf 1008926170144309338) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14161584323) (lf 891789696731185164) (lf 14161584323) (lf 14161584323)) (lf 2056419) (lf 139646433280011)) (node (node (lf 4362346525) (lf 1130522263792844822) (lf 4362346525) (lf 4362346525)) (node (lf 5436465227) (lf 6493992586751244533782) (lf 5436465227) (lf 5436465227)) (lf 3244303) (lf 100062269456424)) (node (node (lf 26941055082509) (lf 1130534360165761072) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332287348809) (lf 118753564753952) (lf 53332287348809) (lf 53332287348809)) (lf 3457357) (lf 8043735273822407524396))))))
set_option maxRecDepth 524288 in
private def p22285 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x362e087897a9b1314cc4f5839913d1361e02f8d6e9b0b076c05b855d1adf043c4b8455d809208ac045857f0ac616a42bd855d0b8635ba6c0c7511a3214cc6b2891b03b636044d78399135a127c3c987dc9b03012411580610716022c2bd857f0aba158c2e185a91b02268c6c1c067048607bc0f981f5031634c26c0c049045635be2988d6f1a1935fe0458d7d9aa234326bdc97112ae042c4904d7983ae076c48e4d7782f60a3c6ba45758caa15d26bac04d020935c6299892d073224aa3a8cd1900fe14c46b8804d02f60a3c16c8097014a090c4e680ff127e26244d0853d0a7614cc01380cd06d225540ad89d9027e12b43a8841d13b935ce25689d89ae301fc6b6c96f1ada26826b7c27705a20b6c12b4d6d821e247a6b5c53307160e3c4ec839913ad354e023808b1aa603f26b4c5331acf01a41b24d65816e02cc48d4d6380c601da6b0c9d9093e287a683cd0704a5357e13b8d0c996714cc4c48997093e0e644ca464f89ea14dc659864e9abb00e40394d519aa216a26a1c57b0cb215e22fac03b00ed169e1c98d428ad30e2c1c78a1e8acf17dc04585690b09000e2d385ad0aba159c2b885f50005356e2b18d598afe022a6abc08b0af615fc2ae85630ae217cc001c00300b1355632a85f29a9f062c0f94d478322071a6a1c0631a8314cc1b24d3b8a660e2c1c78d0b93f20e644fb49b9895a0bdc20e835e927f01946854719873228922e3c0c3018e34744c5407f9a3201fc38c85c6902326541cc8996817702ec1c289308e33349c0df8247009e14f429d85330a620a3416882d9039a0b6c04a80a302c205e4014818b033205741b48d41102226944c68943137627844fe89f9028210740fe87189023011c4dc8d3b102207dc0fc893e9a77011c4e28d431a7526e629e853b02ba14cc4a089b91316268c4f589ef03fe050420e87189a8305ec04a81bf1a8225c203fc247009e01fc0cc8d470b8f171c0bd8d4e9aa7161c6a8c6550afd353e4ba8925021e269a2e3c2470a7a14c467c40bb845602ec12ac08b0b0609542b385c69a9b35244cd817312d135260b5816f1301000e001832c9a8b12b44bd4d3f80ba017c4c540bb817602cc49849f3833200e40db407f848e14f4298807f05aa0b6414682f080ff34fc123804f02f6351403f81cd051a27ca6a2c96d133e043c48e407f82f601fc4d28973021e248a03fcd19048e018c69c8d3f1a8a063c0bc817b02c2028c29e85390432013c0fb8d471a92018c299807f016e20441b289ae9a970fc407e4d498462017c6a485c30aba15ec4ba8a09008e0e440454d498462094a6a3c28d03993516123804f039a0a344f145978c92165a6a1c1dd03ee24b4408c23100be14cc1c584ad1022079c2db85610afa022c05b8985083a26d24f9c9f303ba24926a0c0251a3a00a429980a302f60da44b9896d12d225ec4c081f7095a10744084d3f8a7a14e412380631a72086400a80630a7234f627380bf00ed1e4e2988797098e1e4a3b9c5310ee61dd426387709a7708c402f89f9138a26bc51581f7016e0e446844d39834207ca69bc53105ca0a341684d3584ee0b6c6954d3399920942698c227009214c40458d090afe0b6c2b182d10b5209dc0e24d2f85b609dc1684d2d80c601d2695c25119920712694c65b0b29349e29e8539043a088403382431a4b066c0f945ef8cb217ba691c5951a3f196c2be4d199a32282a09bc53300ca04da682cd050282018c4a74d199a32027468f4d21811e098268ccd191a3f26dc49b8d2102f6347a690c53105b20a3c68fc10f130534760bc8cf49a33028468c89b7126e045408789671306346e06680fe9a330a3c4c189b7021e24da68bc6490b5506fe03381be9a2b159c2d64d13851e03fa688c5ad0116159c2c14d0b8a66342a0dfc24303dd06e60dc8015037d343e0328d0a810f02240438d0d83220712685c0d5027534261288d078116170c32c857a9a0b04f409f814112ce253c681c03700e53406299838d071233fe5138399145933f60cc81cc99f70f6c0794cf985e20b5267bc05105f60cda32ec65d0a6d33d629982d380ca04ea168c2d301420b422ecc0a305a915be2b785d8834b068c0d2850a99d310fc67445cb8cc2172a1f9c515064e0fca679c3a109cd33c628e82ab0a4d33be289855299db061c17045d58cda1752675c52b0aa515ae2b585e68b9b09c40cfc537033e1732674c3a308e50a1607d82848c3b167c305c6570c15166e30e866d0b35155e298851b0aad163e2e881210adb15b42c74ce780ae100c5374ce58cda18722ebc56b0bae0a12671c3f30c0e184e336861299c3167c66fc6570b99135e26b8544891b0094013848c99bb14642008cdb81f60fd266cc2b10a89335e12081ec8507144c15c828299ab0fec669c3ad0789334600980270635333e01f8320873301a41cc830306d1333606680ec999703b401281ba9993169c32c85c2998f14c4662c2af0a89330e02883328cc714dc31a819f8cae198a0cec19d033e142a660c05107320cca65fc51b0a4d32f629888aa997724b420e893486c301a417e836099730e5465bc05105f60cd21b0c39306c132d629b82df0cbe19842f24cb38cda1972319c6610c6532c628484fb02ee05e4151466b8cda19aa657c3b5076e00aa0eac1a104820752210c4350a5e11541d8842086a30ffc1d1832706a1) (q (ReplayFast.packedGroup 6 0x7041548da50f0625dc4c084d51306153441447838f0636846d3c0b11aca26926d0c7831b42076c08789a49b43369449f8161014602540228da7046636440878953136a347c49e805b1a9e36842d64d4f8142025468681c51a9e268a3c1c7831aa3043c4da4851872234023c1c8511b4e369449f81790a0613dc0e082a90a6236dc0878dc10f0507266a881c89b83369449f81790a0613dc0e082a90a76153422f8459136e1374240883c9b6f21446d2893f02f2140c27b81c1055214cc3bd48518246115c0bc81d91b6e21440878d9e9b7f14cc410485183b236b409184570146369449f81790a0613dc0e082a910a2064402f80950a6612b46df8365145536fe1198da502c201142998391011615fc32a85a90396127c0878dbd935e0e644d648518a7614c46dc8dbd0a7614c44e484db09ca272c42889c69b7b081c4f784db09ca27c44f688518902153423788509b77160432485de9b73268c103899e9b5b02c405a84e5136136966d28dac9b6f27046dac20713ca028c04a853309b6285c2568db386ca28426d6c179127e011429e896b12ee02c41198dad05da368c0ed82dd0d6a24fc4b5817912ee0b744c08da902c236be045857b0cb2170c12b4dad927e26046d4817912ee08cc4b580b10246115c0b080a30142025402285331b5a022c2bd86590af236bc49c802d1b2225440678139027a01bc0fa83651a5e25ec4b8836f095a25f426e89829b630b6c0fa82609b5f24fc4b58d1f022a25426d6c05f00b625c46d5cd9b127136a62998389071a25ec1cc89789b4b05e413e8da49b4f05e46d2c10f1351368e4fa827d12e53496298823d1a65256e4ad89a68b7318942dc495b8a0613dc08a810f12b625d4066804d0202040c0bd82a0937726ec4f080671a490a3e1478d8c840f066c1034d9d809a040a689c19b043917de0668d128bc7178c2fb4d9b80c608240f74d439a86022a691c08b1a4604a26ccc0670481081e033820703e136460858d989b0f02c405589a5133e357449e4423886a0ec422a84229a73115448548278a6205e411e82d48e03017c0f245e199ea033c0af45b1849e0b8a2d2c0650a7a14ec2998013007a00e46c8456b8ad616c222bc045104e24fc032877304ee1e54299850309ee14c46c382db1b360284051816102f20aa469c80551b3a241c3808da3022a043c4a88d81130225c4067822f02720afc09e85e10c4a160c2d2808b08ae06226d1c04500ca26a44da89a3045e0afc2f08da18c4a160c04583891a8226ba6cec53d02f20bb46ce89a9136a15346cfc4db136d367649f853d02f20bb40878d811302153426d89829b37209c681ccf5019e24fc68189511b3304544b54d87904e24fc3b9850309ee14c46c382a3054a05e412382d49b0f209c49f8d8f0a4a361a109c0bd042609826aec063017a084c6ae4241834209040f94d978c4a15926cac9810a9a260a6c9c23b039916ce32685b29b23057c09c4d8f9b1e25ac08d89169b1f044c088891a9b0f25fc4d9810f126532f602680cd02051dce3b98827933614cc44d8d8719791dce413893f0a66226c65e87731121209e41380fb1121363629882e505a1361e22f88909b0b160c0454d81932224fc4bb4d79927e263a6b8c6190c5e19c2304c6610c1135be0f989e49adb0b944c74d4b9a1a0ae412b45538a22116c2a94d3d94220e2c50b4d2f80ca34ba699c17905b134be0f881ef004a028467a493f82ee24fa68fc0650a66033c0a681389a07043c0858952810f021c3b24cf9931612b44cb4087849a33e403f808713a6076c4924cbb9976246267ccd030a62092c043853d049a33e2681c24b0a62347a2e3c225044e27320b9c04713de27a42e381731a95021e12680870ea2092c0b28d03051a35b2681c087049a1d4412585311a3e0b623b9c45f13010596298817b051e0b6205dc08f012a340a043c087017606fc6b287730026347469f8d131a5e05940ed8d791236245c01e8d31821224523b9c7731a62344e026817b1a2534c60df87731a3a34fc05d8d65010e34bc0b281db1236245c0888525126534be4908d279ade268a0b2c24b0a6206440b28d308ee702ec12585310ee6347e05184d48ee7009405d824b1aca021c11380490a620b5416d81b71af21a44684816586fa1352043c0bb0496089c0df853102c202040b282d905aa09dc14782db1a9a33d40128013036e35e469980868b570da42b0c39309cd02ee05d81611a3215846a68cf5004a004c0db8d790ee5158668c80bb02c224fc2b0816f0ac7058c4da45619232076c3b9416582c2268c0b18165131624fc4b840bb849a02ea266c0490b0216ac04584cd039509560f3808b1a3e16da115c53919e502ee6c08d190ea235dc6c280bb07160e3c6b840bb9a321d446bb8d811b0a02dc024822b1b0e248402f808b0aba15f42bf85610ac616dc2d480bb04aa07e448980631a4d09560248d190456017c045857f0ac616a42be85610b6e064429881e7095a35c424f81cb04ee095416d82d09a4f35e429c80391a7902ee0c8805f009208ac29881f51a4e079c256892d1ae2169c24f80bb1a5e072a6c3c067048607bc0f981f51a4e0834012818b1af23474698805d1231361605b81db1b0a019c12181f3004a00a468e8d871b06017408789689b0f14cc1be838b07220da45154d859b0e36141be838b1ad2) (ReplayFast.packedGroup 6 0x272c2a682bc941706640e749e793ce270238cc08b0af619642e18d990e3237140cc81cd052228024f3ca0110230a4467e47839baa08a44f247198116341c2bd86590b8637144f281f713811b5e69f898b03223322081c53307120e3440840538146028429884d500a605ec08184cd899a08d411b89d4899b277c1198a168207040c4db811b1416149451b41038f0614cc08189dd099a0e2c1c7858b8e3228aa266c4cd13de06442d2899b00ba05840518095008a14cc045857d0afe196c32a85b70be607ac2568a2b07320da451282f305fa127c6e08a1a899b16944cd805d02c2028c050809b012a011429981f30052062c0cd8369139228ac0ec838b1992127c19a8a2482071e0c029817b02c2011429e85330a620e4408182ed099a1b5c02e808b0afe19542f989e70b1626844ea89d9139e26ee2a68d10916b0b7445a458b8142353c2c581db03b226ea6a7c53d02f60bb405080950a6614c40c5818d1ade07cc4dd854d134627ac688c2dd083a22d22c5c39102c2011402e808b0afe19542d4853d02f60bb466481c5093e09dc6a7854d1a22162c4d7841d1b7d353e05180a10136025450789e503e600a419d4d118a9a162c16e8d111b7d162e02e83910a6614c445a858b1a2310744fc46d78a7a014c0bd82ed072216940b08531131226444c2898d0a9a076c16e86d70b151336029817b02060e442d2816100be13344c48991130a26340ed82dd0b15040e1c887830b4a05840518095008a14cc08184571312344469f898b19f2022c256839906d215fc659899505e60bf432a89930be63702688c5a502c2028c050809b012a01140f98d9b040e00a40c5893b130e016c0ec8cc9093e0cd44ca410387221e0c02981610142026c04a804500ba022c2bf86550b52133468889a1134636e40f981d9004a353c13b81029a230e443c18161008a0174045857f0caa17cc26689e70b021924311857b0cb215e4029817b014202546b2854d1a2210744f581ef1b3607d46c889489acb0174050809513ca07bc6cd81f51b222512688c16108ca11bc6888d1789ca27b2688c5a5014214f429d85330a62366c0ae81810ea5279e05180a1012a0114299835706d200a417982fd03e6279c4e68d111b1113361c8878302c2011402e808b0b0219242ef805302f6028c04a853306ca1332688c49f1b8113360b08533134a133450849a58a6614a4298854d113a0b04455841d0836105425584a713b209fe13f82790c9d03e629980f88f0716940508533016202cc05580b5130a26d44db89a5127a26c46cd85a7134603e626689ae80a7014c2d2816101420254022896912de260402e80f91b521e0c4b881f30052066c4b681d91b42260c11a8d11199202cc0558dab12e53446051809b093e0cec4bc4cc99a22071a3c1c05301460284298878309aa260a3c1c053130216944b485330f0625ec266c41d042712b444d40f9814202540c5819103e625c2029c161008a140c27b80f9021e372c1098053056e08cc13e82a9099a353c6eb85a8936714cc1c5838f1b7916666dd808a899b16944c281d903b609f4119816101460284298805d134a36b46dc819110520aec2ef8649099a1662029c10f00a626a2328c4ad13c9162e11a8045016636ba12accc904ad014e08789b51b9616944c2825500a616944c2805d02c2028c0508531134e0b944d280b30b16166626a89b68b1726941c88d830aba268a12ac5a5130a031c02e816103b607644d389a51b7209546c64213821e16944c280c700ba374416d8dcb021e058429889b50b16076c0ec821305a2269c4d28db904ab09dc6d6822d1b3e0e446a983eb0a4a26ca109c161011e02840228d6f13ea270413082070426136c6da81f513ca251450b822d01560e4412a458b821e37444da82db00a626a22c4c66101fb194427a4053818e372c08780a1008a14c416882770b1226bc0298227045a08d44d289a3136e366c49e84dd06de26c2029c045018e16244d7841d071201740b080a30136353c2d686250b0615942c58599011603f40958d6500a60fc409e89ad1b0e063419982f3001916260b080a301420254299839906d226b401483f103e603f44d18589045a345c6864ddb8322254a6e8c2b71ba136fe29985311b7e0ae444e4dd98a66217a6ebc6550bba0aea6e9c25b05d935be0508095031606446b74dd181f216940be4dc7827e05044ae89451b4b00dc03a4d91805a05040374d4193e2081c4e5495383ea07923c1c0a3012a35022d2c7831b4a372c6d280a3014214c46cc8dd10dca34042d246e58a76017c02d8061134625044f58d890b4e0fc424089ed08de1b922d2cd991b4a169408789a28b4b36940bc893f02c2025402285331b8e364408789a91ba6254c117802d019e022c09c857b027a19642bc806f03ea07f42d2899e9b8f02c46b280ab1b8e26926eac22f044a27d26e9c93d1a3e254a6e3c12308ae02c405a89b1127a169c6e389ae8b4b06642d281b69ba335446d24dcf81460284298838b09aa28e26e6c4ad1455372e08789a09a030e4426a8d009b9308dc4f84dc7895a13744db4dc585ba095a6e1c10f135d33f6050809b19f937061a0832c9b6f11bc1d24da5927e1e0c4b78d9912e2048c22b80a3012a14cc6d08983095a0d944bd4da1814602844bbc53109a91e0e0bc893f0146028428184f70a62))) (q (ReplayFast.packedGroup 6 0x25d26abc01d014d021e0fb80869aa305945044d4f946201741bf8d4f13de08b46bf4d4f94620dfc02e8d8313fa366c67fc36f129928de508824b02ca28124dac0bf044126ce033824503e600a4299839b06d125d62988a1f073a13524a0c38d083a017429985a50aeb01144f58a2900ce090412280b50ae91696034839b06c915d60f9834513b2066c11989c50137022c0ec80310afe15d402c40538b4a026c05980ab016a014c4c6893b1332169c26e89b2927b28e41f889828fe314cc29889e512e227bc4f883f10a9a23c22c2c94d0b4e28c215ec94f0b4e28ca0cbca2d145615344f340f9942a284c4a2841d146d02ee4f7894113da10742d389ea80a7026c05880ab127a02d44d885a700a636644d18da1136e03e44da409b8b4a028c0508533013602ec4ca839912ee26ca0b0c983018e04ba05dc0531b3202ec6d080a101461fc468c8231032e34dc4f140bb9b42014c0cb809b19fe0af42d28d991a7e0584022808b017634dc0bd89748177160432486230afa196c2db85951a7e05840968161011e025409e858519fa02ec6e389a8817714cc29880bb113a226c1cc8d058a9a373267ec9b71a0a07d4097800703c916164f289a313de27c42a6818108c915262c2808a832b10ec2948531095a107c45581e903d615240ca49c3930210744bd47f18fe208bc1188977142d1fc66cc89e512ee21a20c7c8690fe102ee09e89ad027e05044af89471aba02ec0c789c2857b0af467e8d51130133f615e8533083a33f41cc8d8b135d33f604d89b9935a043c4bc42bd80a6026c67f8d9902fa169469f8161008a14cc0bd82bb045e022c4dc857d0cb616542db8da10252001c0f281eb03ea0af45128a390732373215ec5a500a6366469f8161008a022c2c086490bbe026c0cb808f014210744a9854d19fa0af267fc0a3014214cc4bb8851144a373c50549b9827a014c6cc809b02fa05ec15d822f0b4a34fc0b080450a66022c2be85810cb619242db85df1b4226e45128a39136a0e6409f8141145625944a684ad017607d40f449b9857608bc299841d12a6153415e817f135a0e6407c49538a6633fa15dc533141e28541cc841d142105f66c4841d13dd026e4a985330136226c298889d057636842d2817d1a32269e26388988fe327941188a1681370aec0cb80530b4a05f469b89a7021e0aec02980a30142026c04a853313021074433897a85770aec3f88da10b4a014c6cc8d3f02c201140bd8a1513ca285c118808b0afa196c2fe8d4f137228426a7c0530146028404d80950a66219a4bac9a7021e25d215dc2bb12a5344669f85330a62227409780c71b29254e6d080530146028404d80950a6626cc433c86706d10aee68885a500a6366469f87f102c201146d08869011616043248623057627c44f689a31a9e27bc2a6846f08c90aee4a985a500a6366469f87f102c201146d08869011615f432d85b70b2a0aec0944d4f80a6366405180950a6627bc20e836513d5254e2d280531b3234fc3f881611b4221a40cb808f0142026c4a98d01134604fc4ab495392a616940298d991a7e1fc40b080451b4221a4045857d0cb616dc2ca8d4f025e0aee00381e503ea0aea6a7c13d00a636640478095134605046d2894092a7344429d84811a9d063e0c789529a9f3684688813d1a9e04fc0a08d6f1aae35926b7c53112c6259c4b2846f0a9a228a6b2c0a3011e0254299836500ea252420e894c9aaf014c6cc8da110d21fc40cb85a51a7e058404780a1013600dc68089409a9f014c6cc8da110d21fc40cb85a51a7e058404780a1013634044d14d1189ca065a15dc5a500a6366469f87f102c201146d088690116160432485df032e023c050809b03a6098413b82db05753406022808b0b0219242ef857d0cb616dc0e781d3031609dc0f28db1057533f616d826093cf14cc298889d112610741f8897a9367014c6cc85a51357115c67c899c86bf12b41af499f8a6614c42a6841d0ea521a61178dc890cf00a40e747f19b420e3c1c68a38850334dc504419780a60a040cb89f51b4201fa0cbc281014602843f88d3b12ee27fa0cac197032a130432747f18b4a014c6cc8d3f050227841178161008a022c2c086490bbe1694140898d00a6058405180a1013602546d089ff13fa36644f0822f0a6614c42a6889d0582107413b89f906d200a40e642819b420a0238cc0451aad0a0614080531b3201fc3c187190b4a34fc0b080450a7a14c44db89b3011615fc4d182ed0caa21a443385f3095a1fc2140c719136e01142d280530e3201fc6cc8783135234fc0b089e7134612b44d9808b0afe19542f982810fe326cc0518095008a14cc26389af07320da44d682f305fa0cb41a089aa85031c642d280531b3234fc0b080450116160432485df058209dc6cc853d0a6214e467e899f043207dc3f8427b850209ec32749e79a7e268c0b089e70b6e196c2be89b30115282e1cc8a2a93cf07a4127879490230fc46a9471980a63664050809b0a7a14e438c8da100fe0bb44088a0b043115a62b48a27070e28b2408c0531b3228544f789e713e607dc40849f383f2279a408c05313e627244088a08946f169c50849f3821e24e44f9896c93cf0b743f24719814602842988d010b4a014c6cc8d3f02c2028404d80451b4201fc0be87830116160432485df0e3207744f382dd1416) (q (ReplayFast.packedGroup 6 0xa644b880c707e2354c44884cb1125059601884150b0e08fc034885102de0174299816504fe0294111824304720da415d89d513ea0bf424f80b303b628dc506427f82ca08fc299806904fd16964ed849f1445161e68c8a1682cb1054299823f073200c4428816f00ba01144f889cd13ca08d42c380a91ab605922c3c23f02e701a429985a482cb161c029853105b209dc0b9897102ca278a20ac23f00d214cc20a85a5814a0d922bac0b3016a13464a085a713f512ae22a8892894f14e4273441b808a277c51389ff143a076c019834100b1105611f80a90176105213dc53110f102ee02780690a6609ec0e740a980d2014c05480b3015602d405d81f30036029c1c989fb1b36252a20ac0310a6608fc034841504fe1534018885100ba05bc15b84cd008a022c2c186250c9605f44e6849f09a11056034853313e209fe0f9827b80520d9a11fc41d006221440b7805d145a08fc2ba89eb04f62844123823d0d9e271213dc41d0aea27ac11f8223013a00c45168415083621440b7805d00a6011429485310a9a22ac25384ab04fe08ec4fc80b30116160432485df058209dc13d85dc84ff00c420e8a2d0a9a15d44f5823f04460274428816f00ba014c02289d9032209fc04585a504ee09f42eec1051385169602282c10bba19542d48055038909fe20e89d90a62153445584ab094e105420d816f0a52160432485df04fe0b022bac03110a201740b7823f0446011420e823913f202cc04b8241145a090c508854d014a02742ba83391ac115d604585830c4a192c268423f8aea00c420e8a2d082a106c428816f00ba014c0228531047e27ac11885a50bea284416c86cf011615f42bf85810cb6195432485b70b52177c4da89428d9f02c44d745f58a62153436986cf014e03044f945a580621074516823f13d608c42ba885102de017402285a5011602cc27289f88b4b00c420e8a2d047e27ac118857500a614c42bf86550b52065c50882d905aa09dc2fa89b513b1065e2c086490bbe0e5450f809f145a08c40b7854d0582065c13b8104847f00c420e8a2d10a205bc02e85a5047e0cd22d2c0b3015627e46cd89488aeb00c420e8a2d10a205bc02e8045145202d42d282230116160432485df134a27ac2ba8a11048e08f44e2c9d913f215760ed855c8aeb14e42ba823b09cd15d620e85751459269629c823909cd169620e8a29016a00c45168415083621440b7805d00a6011429885a5066a27ac118808b0afa15fc2c0865b0caa19242db85a90bbe250c4d28a1105b226d614c89b4934b28b42a68a290a7614c424089af12eb11bc45149438462014c29889d91286284416c82d504ee17d24a1c9d9032208c40b7805d0a5215340f281eb058212ec255827e866b0114033824103e6276400d80290316066c11a89c503b2332419a8d608b4b107451480b5006228b4428816f00ba014c0228531013e0e7c191823f13d608c4045857f0b02195432485a90bbe169415d82d905aa09dc2fa89d9051a28122fac0451a1a076c50282e513f1169620e8a2d046205bc2a682c104ee074c2bac16f0462269211fc09f013200c420e8a2d10a205bc02e8053008a14c412081f313b200940c5819b046a271404581d90afe19542d481c504ee03fc16c89c304fa2842018c5330b4a00c20fdc39b1ad100c626c85751456105c20f805d008a14a451880b506fe00c4111823f0492092c12289fd13ba28544f781db032205b4045857d0afe196c32a85b70b52341c0f58d0d03f612bc13f4031806225da12ac1db04a9049e1bf804505ee049a2adc045024f0d1419640318aea28ac518809901260e7451282f7068a17d450a803113de049c6a88d4884ab0954686412780a614c416a8575145602d402e8045024e08944fe81e985ca2822093c37f03d100c6029853105b209dc51880b500ba011412081f313ba062c0cd89c903b200c402c85710cb2156c00681271a9d17d62ba839d144a0d14049809906fe02d402e804502da026c4f7822f03d3022c2be865b0b6e0d6c1b5836f03d2286c4a681f50be9026e022824103e627740cd8233013627222bac4d90ae9250605980ab128515d62ba824b014a025c20e85331b6615d4124823f0446029404b8415083610740b7805d0a6625041b28974946f0d0438c49e783b633224bac0450a5228a44fc89d9016a0e0c0c881db011633242bd857d0afe196432d86550b8616dc2d4825303d6071425d848b04fd25062ba8245083a05bc4a0457589b214cc4ba8d670aea107451b89b59b86270a4bac575083a14ec1ce839b143e28dc4e189e707e21164240888a8aeb13642ba46a380ce07cc00d89b48aeb14cc2d28575045e1a8c20e816f00ba011429889c31452031c05a8383011615f432d85950b6e04a426a8099013e024c6ae897503c91a8e20e80530a7a14e40268d65072e13744da8d6913d627e44f980a700c6252410e81f90d4527ce4fc89eb056e14f429c80bf135e0bb44a4821d13e526d629e853900ce07bc0f980a7033626d26b2c5330aea08bc2d285311aca13526b7c383016a01141a283a508aa0cba6b2c05d083a28a405a816f008a0e0c045857d0cb616dc2ca804d00a602640498d5d03ca25d409480c3020135760c58191039e27624bac13d03ea01e403689488aeb10740b7805d0aea26cc4a0c9411b1115d651483830aea) (ReplayFast.packedGroup 6 0xdbc0968a1d129e04f401d80748137026c515835f13dd105e2a68466857715f432d85950575105601883a58a6614c45128a2706c3153444e432982da0df402e839b073a287c4eb8233011615f432d85b70466024c04c805d06d60dbc50c894702e600ec4f48ddb00ed09fe018805d008a14cc2988381068a09fc26d84cd065228544ea858702de127c04589050af615fc32c86550c0a17cc1d2845b05790ca613f84db099a0e0402e804502da022c0228381068a136c2bf86550be60af42be865b0b2a15ec32c860502da14cc1978d67074214ec240834507020ca42ad849f0bea2772197c3a10a7612040188533147226dc2378894865300c402e853300120bdc194812b135e060447f42bd86460cac19782f305ee07a46b08a2c84ff0d141c0803100ba0114299853104fe28544ea816f09b6161c266849f011624142bd857f0cb2195430285f3074a116c197427f868a0e0419183a100ba014c022816d09b613341cf808b04fe0af404f80990a6604041acc02706cd0af602e816d008a022c2be865b0b2a029404c80310246344449e809b040e07cc1f8896d031604a44b7427f8afe19542f98099068a0e04022853304fd0aee0b6803100ba0a06004812e847f13642c3422b8a62092c26a4163824614c40b18d4d1352080614c82d883d708f425541e98a66072e0348368832b252c0b989ec82fb14c412484d48253011424f81d9199104962bf86550b5227c4033824113be0adc2668053008a350411c81d9031a07cc0e2801b004a09dc13e80ff130503e61148233139d02a6298824509a900c6299803101f204941cc8a25015204a40828a150ac6059651c819504620e3c02e80450322059424f823f19910416094805d02da0412094c0ab016a1612082c53300d204141158365146104162998399147228941c78231008a022c2bf86550be616a4082804f0b0219242ef857d0cb616dc029823b0b4a28c4094855b039e074c0c5827703d6131c160412980d214cc0be4105947208c45128053008a27740c8849f03961b2413b827d020a2602054c03101f228e42998125073228941c7806900ba27bc12089dd046a127c0548129142a05b40f440a981f227bc09280b3015208e44fe41e980d209044ee82010a660e6451281e90e3208fe0ed89fc840314cc1cc8a2506820d1450d8361146107a62998399144a01a40298239013616941a28a30824b03e409280b313fa02d42728a3082e708e46cd4125806203e451c8a2b0716049450a812913de12b40b9819593ba0a0403f417381f205944fe81db0f2905960298531047a07a416a412980ba014c022853100ce090412189dd03e60b6411a818b033609dc4e481d9038a16b431285830ac6022a092c03101f228e41c5805d008a05b411b808b0afa196c2ca85b7024a36644f784ad032a07ac0038128824b00c407c8a39071601740b68045046e022c2be865b0b6e277409289ef095a06440f5412581f227740188a39071601740b68045046e022c20b841f024a27f40ed8067046e022c2bf86550b5214a468381f503e2062c0cd8cc9038a272424e849b04f20804327412580ce15f432d855f0af619642bc80f900ba011411c8d9b03de07cc4a681f5031600b40378359024a003207cc03100a608fc0b28173057a0aec05880ab016a03e412384ab00fd0aee0b28031047e05cc15e8587046201a4428816f00ba0114299808b0af615fc32c86550c0a17cc20a807f057615741b28a12882b00c4428805d02de059411f8173057a161c1188045011615fc32a85f30af619643028053047616942ba80530b4a14cc1cc853b0a621054369855d80d201142ae44d180d214cc2684575942634dc503455d8a660d141d2845504fd0af60b7805d017608ec2ba80690a6602ec0528369005208ec1178851008a022c15e85810a9a19242ef82c104ee074602781d089a305f42ad42bd8a7233cc034853306ca28ca0b9c23f02e608fc02982bd016202cc05a84d1095716944d842bd82ca00c415e8587046214cc11f839900d221440b7805d008a022c2bf86550b5217742ae875109560d961c983648ea3214402e816f0b0e08c4022808b0afe19542f9857b0cb218143a8849f1add1d464ea86cf8ea2274a2aec587141e275c2ae89f68bbb00c4428805d02de059415e858704620114045857f0caa16a42f9857b0cb21814299823f0732014c29d85310b4a177420a88a90d9e1b4e4d6848112e91b3e1a2849f0beb36dc4d044158a660e640298531082a283c16a82e5140517762558a228b4b01a429986ce895708c402980450a62276c5098191093e0b6413b81ca857b00c4299823f073205940b7805d0a6208bc15e854d1152177425580b50b4912ae2a68851008a022c2bd85810cb2192430285df09560b022eec3931ad112ae299806906ca15342988533073222a442883930bba127c25589da8bbb14c42ee89d6895714c41a284ab07490af62fa80ab016a0af22fac9df045e14cc1cc806910a20114045857b0afe160432c86550c9215c42f985df0bea106c17e83668beb14cc1cc8a2700d2214402985f5082a28cc367c3930182355c1b44415808a0d1420a45f58a6222a416085dd83861e5a20ac0690a66117c13fc32b02fb0bcc1b34165847e00c4428816f00ba014c29884150b0e05946cc817d13ca091c16c80a904ee)))) (q (q (ReplayFast.packedGroup 6 0xe7405489f902fa278407c889b113a022c25788990afa143c32d84a10b2a18fc09786610196032407e449d8a6614c44fa89cf13fe27f42a6849f120910561a280310a6621ba05dc05d008a01b46ea808b0afa196c2ca803100a614cc360812f0186031c05d438593fa0fc44b94333814a02640f981ef031607d469541258b8e08b44e740bb820225ca03ac1db0f1901b6029806d1b3208ec03a837d017625dc4288414817702ec1be823b06460e1c09285a509ba15a2092cd69145102ee1be8381070a0dfc0be895280eb01b411d8053017601d4036823b1b32013c018812300a614f429d85330a62049419982d9053212ac4bb8d191a4e127406085a5014e018c378815d095a1a344d78141129112ae24e8395137112764d8810f12f90cce092807500da08ec6cc804f0062014c1978977093a0ccc255449d9426161c06085a50ac6029a197c16504620aec15ec3a504250aee5098395141d08c60b28a33072a289a0c7c9ed072a27a20b2c397073a288a092c07500da08ec6cc803100a614c409282d91a6e09dc15d8d190462063c0b24231824a01b4029853104760b6414c80751b3200c402e804512fa25c42d2823112f6022c23382bd0af9063e02e85330a62031c1f888ef11e2132c6a9412580ea01b411d8d9900620174029804509b6063c045857d0cb617f4197855d00da08ec03a812509b6013c0188053066714cc298889d0d8a153405380c11465049603a806d1b320174022812502c6063c0458a150afa196c2fe80750ab6058e1cb8a30824b01d4036823b1b3200c402e8053008a058c0c7808b0afa196c2fe8125065f279450985870b4a119c508412580ba0114045809300da08ec0278d01006214cc29883610249058e02e85330a5214c41cd83971452284c4f6822f0116226c44e857d095212bc2a5865b0b2a04bc199812c80eb01b411d805300ea02ee0b6816280eb02ec03a806d093a0cbc0be84aa8ac7065450844ab9b32105601882138a6628944f78a390732084c515432f80da12746cc80310a66136c1978414893b01d40368d9900620174022849d0956063c045857d0cb617f42ae89e50b0e119c6b48a108abb15f432d85fd0ab701b46cc81058062017451c89ef020a119c51544ab80da08ec4bb449d80ea01b411d8d99009e00c402e80450a6612740c7808b0afa196c2fe832f13ca161c2338a1100d2219a197c0310a6614c41b0832e893b01b411d807512ed126e1ce8a0288cf0bdc1af416582ca27ba03ac075017701b469b8a09074214ec24080310a6614c444e889508b6222203ac383017601b46cc84db006214cc03a841593ca283c2c383990426284203ac06d1b32136c0c7805d008a022c05d80310a6614c403a889b134e22721d2c5330a620d8205dc4db07420c8c1cf806d047602ea1c1c16d02de285219ac38107050aee26e8a0680db014c298806d047a0b54172895a8393072404541958a66019c32886f0813714cc232406d813601b42728a1280db00c40ca806c832f14cc1be8d670ad1065629984db10a228e41c7838b14160e92036c0310a6614c426d806d13ba0d844ef406d82da0174022809b032e136c266808b006214cc2988415073201b40ca889b1a0a22720cac53307320c8c028816d00ba014c15d81951b1208e419a42bb946227bc06082ba832b014401880530a6614c42a686f5032a029c11c8d16832b048c29e853b018202f40ca89b102ba05044cf406d82da0174022808b0afa196c2db8595006214cc519812501820644362812d03ca01b409e81f500f2253a20ac4cd013600c429983a508ca15f432d85b70b2a05b4018805d146604940608cfd0259065e04d80310a6614c426d84cd032e10541ca8a3106c228ca0cbc16d00ba011404585810c92188c01885330a62065c20bc9dd13be153420b8905064e23420cbc0310a66065c232c49f1131065e0b6805d008a022c2be865b0b2a00c402985330a5214c451c8a33024a0e4c0cb889b113a04b409784a9095e152c199c4470196032432742bd8cb617f215dc0670472029a13fc045068a0af204dc03100ba0114299827f01360e0c15d8a15141e05bc02883991422136c2668587011615f432d85fd0666126a1c1c53307060dfc2c542bb813609fc01884db099a0e94299839900ba05b4022808b0afa196c2fe80310a620aec2338465113a12740b6805d006215f432d8595025e030c028805302020582232c5810c92188c0b6803108ca0492233c05106670bcc19942bb8a660e642be865b0bfa00c402e85310576119c44e832f093b0d7c25544678a660e640188531024a119c24e425d84720972140c045011615ec32c857100b20004664425d80ce07bc12e80a6813709fc018805d008a14cc1be809b142a283c0b78399073a28442668587011615f432d85950bfa0a0424d436d86da193a24dc35f13ca0dbc0b989448653010418e409b86fa09fc018805d008a14cc298816d06521334045857d0b02196c32485fd0c4610541cc809b00ea126c232835f113a12ae2a68a2a88cb12742a683a308c9127651589ef02e633fa24dc27f008a00c4194837d00ba05b4266808b0afa196c2ca8280813714cc1cc857d0cb617f40188531057601d404d84678a9a234204dc16d06fa029404c803100ba026a03ac57d0cb616540b68093013200c402e895306d6) (q (ReplayFast.packedGroup 6 0x265c67c8061040e05cc0f989871276062c0558128825f04bc26d80a50132014c2998175127e04ec01280cf03e607941cc821392f2042c4af41e58062115c6bd8197095a07264bd810b12c1065e4c181958216259a0bac03108ae14cc4ca899d073233e44cb817306de24ea097c4db02d604ba0b8c4ad12e105ae19180990a66014c09d802707420d9c1cf41659302042c4b2416393e2127c4e641378a6227c44e689710a9a09f442b412f868a00c44ce899b0a9a09ea093c031133a262424f8323046e02d41d0837d008a14c4036839f1336153437f808b0afe19542f984d080ff019409b813b0032033c03f80a6818b02c405a89b080e700c4036839b06fa0264029853300e6265c51589d9127e04ec4bd80c304fa204203fc0bd02bd01de2f7857080e700c41ad845680db05c40ba8981127e266a02ac04500c2159c0934031806214cc3c68055006201b4039812f00ee346403f80751ad6076c062412f80e601b4018853d0a6614c403b8075025e226c44e84c905da26dc0b0c2dd10bd04be03980770a6634f41cc819680ef136403980770a6604bc511839914520e24518412f80e601dc1c68a3081ff36fc6ec40fd8a66162a04dc53d0a66161c4f880670482277c17689b703b60b743cf40759a7627fa039c06d0062026c039807500fe03f4062c5330f1902ee02281db066501d6039809b00ee014c298824b05b201d411280bb09b209dc02e89db053205f44be816502c6031c0b588108177026c03a822500a614c4039807984960b6413b82d505b6011412a407580e6092c04d807709b2014c29882d904ee0b5416d804513da019c12081bf03e6276c0fa818b03b6089c6954073813601dc036803100ba0114299838300ea36643c1808b0afa196c2ca85b70bfa01cc07f80bb018a284c2c38a0f073228440ca84ad06be0024005812b03ce04f40fa81f9128a02fc03c40c58f060e0c02e85330d8a04bc09684a7000e031409e81e503ea07e40fb82bd02c102ee07f807300ee0e0c02e8045013601b403a8d990f06022c2be865b0bfa00c429980bb1426161c2338a1102df01a41b240bb81fe01cc1c1805d008a026c03680751b321e0c045857d0cb617f42db8595006214cc362812f025a001c062813d03ca07d40fc81f7094e02ec0b0c967129e272c01e841481ff01dc03a8d990062278c07f832f13d2013c19c40ff80ea36644f2807300da00c429e80ff020b36fc1768dd881ff366414887f0817714cc2988361020901ce03b838300ba011404d806d00ea36643c1808b0afa196c2db8595017601dc018805d0a661b14097812d000e031409e81e503ea07e40fb84d912c6252c4e3817d007a024c03940bb8492366429889ed072e135203ac383013601740228075099a022c2be857f0cb619542ca85a902de02ec018807703c60cbc2668533113635a407f8d7313bd03fe1c1805d006204bc06185330d8214c444e8053008a076c6868d4704ee106c07f8160817705bc03b80bb141e0aec19a40bb82de01dc05d89d706da276a05dc16f070601740228075099a026c01885330a62076c10980bb0392027405284170f9a106e29984c71135105e19c8a26842705bc03a809b00da00c429e85330a6227c4109854d05da22d44d141c980ce022c2bd86590b8607246648277031636fc0f881f504a102ee03380bb013505be1c1805d008a01d4266808b0afa196c2db85950af619642b8809b00da0c8c253816f00da00c402e85330a62226c44e86c5025e04b444c8007018a04f426381e512ce106c0fa81f9007e253c20ac0bf00e505be03a84cd0706026c02e804502de27544f2858703b6019c24f8cc90457062c0f881f51a0d05be01880750706017402284cd0116160432486230a6614c420b803100ea0e0c02e8045099a022c2bf86550b5215ec32c85c30136076c0b780671a0e095c0fa8dbf03e209dc0c581c482df14cc23289f0817707cc05d81ee81970114045857f0caa16a42bd86590b86076c6a5407589b2026c03b80310a6601d44ed40bb831607d4065409b80ee01b401880530a6627ec05d822b13fe026c4fb816f072a10544f084ad0f96015c467441584861a8a04dc07f139e026c4ff40bb80ee01b44fd80bb13ee0db61ca833580a20ce205dc06d13ea05b41158031093a366405d422b80da01dc26c89fa817702ec4f04077866a01da0b7c5331a1501de1d0806d0a7201dc27340fd83b61b3a065c05d008a022c2bf86550b5200c40ed8d09038a09dc6df4077882a014c298807704960b64065817d051a126a065c06d019608ac029853104960b6413b805d008a0e744eb8a2503b6089c0b78d83011635f44f440cb93ee0e741154077882a01b4018805d008a14cc294853101fa01dc6cc817d0f060e6c1ce8383143e289450789e9011615f444d889d0cb612a4257854b0b2a04bc06580c906d901de1c1841501fa12ac02e80450a62156c4ea80a903b6089c4f284d5012e024468381f503f207dc4a289c1007201da2adc41501fa1314018805d008a14cc29485310452022c2be865b0b2a226c44e812f0196032444c848b0a1e1284265c5890c7d12ae018805d008a0264052839d0706275c507823303b6022c2bd857f0cb219542e185a91a0e095c0fa8dbf03de09dc68689e881fb1314036803100ba011429985290a6227d44fb816d0732) (ReplayFast.packedGroup 6 0xc44c68997131201541c5837f047e266202ac1db0062265c030800500a60114298808b1b0615fc097898b0caa092c2d48d5f05b100be002803100a6140c27b8531047a0b5416c82e51af20a92002c031000a36044c8853300ca014c03f400580aa00c40178005009e366406281fb00da14cc1cc80690062014c29c8075132a04ec01385aa80eb14cc0348053013601d41ac813a80eb00c4022898d12d234fc4ce80b3071e022c2bf86550be601d40f482f305fa264c1a0832b07e2266a04dc05300ea07a4013810080eb14e42b04005806201b4299802f073201a40188053000a265449f813b019e084a002c055005e03e4039853300d2014c28184f70a62001449f813b0552009c1b4816b072625f44ed8a33146209f42a683f11089001607c807306ae00c4022899d131a2624659838f0166076c03a81e905fa264c1a08281000600140e3407580620e4c093899880e714cc1cc803100a601141cd89b303d2009c17e8cf5132626344ca89891a7e00cc1a080b303b601642b886590af6022c1c084d9133100be039802f1b3204bc299806500a604ec067893f039201cc0178d99025e14cc03280530276033c49f803108ae3664054402f806201b402a8073005e1334061853300ca014c09d80cf127e072403984cd00aa00bc061803108ae03040f180ab00ea0e2c1ae809a815734bc299806500a604ec0678da7127e032c07e80610155032e4b9810b12b103060b280c0818700c44ce812f131a265c4ca898900c20e2c03681db0166019c0188045011615ec2bf86590caa170c2d480c312d209f411581c48187076c0598067018600940f881f504a5030e0298051020100be039802f1b3204bc299806500a604ec067893f03c902a604c80a9095a0652054c10b12ad02660b88982805f00c4036807300aa0264032893f0a66014c09d80cf01fa01cc02a84cd013224fc065853300ca014c09d80c30a0613dc1548da7064615a401780a91a5e02ae0fa80aa81970c8c0308a2d12f628ac6b083f10dd102ae0ed80451a0d02a64fc8da312e60e140308d52805f026449f8da7064615a4022802f026e03044fc805f032235844f34099806226744c4849f006226340ed8531133615343ef407380e605f402a8073013202a4032893f00a614cc09d8019019e009c19d8212815303e40188997131200c4054898b0322115c25484af00c226340ed80b3008a14cc294853100da266c0818cc90116032c2bf86550b52343428b8279113a1064209864e813301cc0be8073013224fc05580551b4e14cc03280530276033c4bb8245005e0722055c03100d900be17b838700c203e4299806500a604ec067893f008a022c2be857f0cb619542af85a9015600bc07ec96f02162552017c53300ca014c09d80cf018624fc0228191001a00bc4ac895103b609f468640ab8a660194029813b019e24fc0b1409980e600c44cb817d00aa00c44c680311312076c4bb8245131606441c38061045202cc22b80450a6614c4036808b0af615fc32c86550b8616a412b81c505720d6c44e407380aa014c2998099073a02ac49f813b019e084c02a80a5013214cc02980ab0276009404f81cf00e503166ea878313c101ce02a80f9072e031405280990a66014c055813b004a07cc49f80cf1af6017c28184f7055214f40398104815700c40368397018a0e741be8045131a265c4cc899b132a08a40308345011615ec32c86051b6e261202ac03100a614cc02a89911b02019403fc13b019e042c4ae405589b6014c299812900aa366411d807f1ace04ba02ac1290062014c2998055015601a41cc8369132a009c09d40ab80aa136c09480530a0613dc055893f00fe0aa411c893f0a6203040b280fd13b225ec2a6827d10510596299806500a604ec067893f0062115c256816392ae042c4b840c18a660194029813b019e24fc0cb40ab8062014c4ca812f00a2097202ac4db099a04a40188053008a14cc298806d00aa0d5c0348369004e0bcc17e8cf5132626744cd8cb306820e3c2a6832d0dfe17cc32a857f011602ac06285a71275015627b84db06461334094803108ae014c28185310ad20154060893f00fe0aa411c813700be05942568d61145625ec2a6816282cb14cc03280530276030c49f803100da260c49e89df04fa354c05889b6818300c40298531133226744c4899b025e03042a6849f00ce08e437e80a680ab136c1918569006201b4266812908ae014c02285330a0613dc05a805500ca24fc09d807f0552033c11c813702ca017c045857f0caa17cc13f819707e2351202ac0b5064615a4018899d1312265c24f805480ff14f429d853300fd04be01889aa8253136c018845700a614cc052812f00da04a46cc886902ea08c40c784ad044a287c1ca8a2882eb029404f84db1b3205d449f85330132014c09d802501860df41918d9304ee09042d280c5146225f44f683f100be354a120c4e5073d05d6018845700a626644ce85a519f104a6018812f014a026426d80530a6604a40ba893f0276009406781f303ca08961cc85a5144505d64cc8395132904a626d812f014a00c4029853102521694519899913b628c424f893f0a9a25f40b1c3f111f504a6018806d09b61334052809900a614cc094893f0276009406781f303c904de4f78163026d04a61be80a5013200c422b899d1312))) (q (ReplayFast.packedGroup 6 0xecc1ef4389881a0df21c3c27309e2125a1c2c2b30643130c2a243198632005c190438380820c821c0c1ed031d0dfe22c843508e90df622583b307c10dd63048633092213bc1e2427f87660f920f2c17d03ca09fa1b9c4f304e109e622c827886df01740308361075e187c30583c68487090c16a436588820d921b0c43706c10526073814886d3088c102436784b6139a1b1c06100be0d8a1b2c05d00b6060c0a34363891209fa1b0c3af04a10d7e1218d3286bb132c251435b807634b21acc03d037501de12e807700b10d5e228815e86770cec635834d18c90cee1a0834718cd0ce601d8d62866f05ec080433388a61512198c51f02550c1e18383050a150cbe02f822f1a450cb6079845302b90cae269812a86470094076430189c2151217fc4e30a890bde05283aa85cb0bd412b42db872a330a16cc4df0a89092e014831c84370b3c125812a842f086c2a0821683df00940de417583de05d215fc17b1ae90af605f8d2c857702fc6b142a7806e01ea14fc30105fe142a14cc18f03e611ca147c0cd0201012e14f84fd054d000e0258002851b00f466541b7807a06da140c52b19dd0166022805884ff14b4259427b8a5a12c213cc52f0849071602481c484bb012c196406f80b601ba12bc04b065509560258330825b017409641c78092071a129c52b0a9d09462978426848314ac2a8423f8cae185a11ec6570c6906163308184846319842dd422d8cc21672115c5eb0bd108962f585d2844717ac2e042138bd616d2103c5eb0b4107ee2f5859083e718bc31641f18c5e18820f7c62f0c3107b6317860e83d718bc30041e78c5e17ea0f2c64d0c89078e326864083ab19342ff41d38c9a18da0e7c66d0c850736336863c8393192431141978c92168a0b9c65b02e5065632d85ec832319a429b418f8cce14da0c2c65f0a6d05f6332853682eb194c27a400d8aca00320b9c55f001905c6121813682d7013c6c941658a5e108a0b1c52b0aa505860338cd680f7018c03d4159809e07320abc06906c504ee03483668273013c0e9413780ce07ca09ac06703d904ce03381ee825f019c0f8412b8a621552094c5310ab1049e299842a824b14cc21641238a6610ba083c53308510416026810682030134080410380ca04d207fc065026503f6032813881f314cc21840cb80a20cda018c3570061031e1818cc0818b013c0ea4005800a24d2061c0051265030600289308177001449540b9800a24a2055c005123d02a6002891c8137001448b4099800a2452044c04d1a3501fe157821880ab05642a1815680a708a405b82dd04a100d622f845d0b320b02018c0470a0613dc018893f00fd00c605a804700c20a3c6a68053006a0154023823d0a620b9416a808f051e35340548061000a247c49a8921071208b40c8826103ea079c01885b680ab014c023828f1a9a018402a8035840e05cc0df81f5000a246448d8cbb123a244c0638035028202b4037812b0af219642c94055800a0222029c047047a14c417282d501460a3c299896913860154029889a80ab011c14782e512d2270c4b5824d056e14f429d85330a5205cc0ae893902821cc41ba83731969014e29884d50131011e0298a05008e014c500404780aa048c28184f7127e014c1518773008e14f417480aa811700346cb85ac80a70014493804700a6366429e82ed00aa24fc0028923122e246c16e8d31000a2484491853d0a72347c489821d03f21f92029c055127e140c27b82a90a7a011c17682ac808f014c02a804702461dcc04d8d99000a24b4044c92109b612b449b40478136366402a893f000a14c4496891b122e24840308167008e08bc26d8937071612b449a854d011222f4267864b0c4a160c0c2808a81130e2c1178005127e245c023891b02ce0184044808b021202b448a8d1f122502262c086490bbe08bc002891b02ce09dc16d8089057d02d600289248137026c02940ab86b603fa04dc055127e140c27b82a9013502a6023804912dd026e0918773127e00142998531123e24b448b827d09b624dc1ad884b0113153449a4081849201e602781ce8063196c2be808b09ca00c202ac05500a501d6002892280e70014496406d8b02022a02ac53d00aa0bb400285331246246c65d816080ab001449384db000a24dc65d83a51269014e00289268063001448d80b9126100be490800580da001404d806d00e601a4017805501020224002803100a614cc2988989131a01d44c5824305aa0b640f982db04ee00a405d836880eb00bc018898d1312076c002845700ea1e4c68c407580aa0204044800500a614c403c407380da00bc02a8081011200140188053008a14c44c4898d03b601cc03381bf048607cc0fa82d505b2062c69a4073806201540408089000a014c298812f00f2262a02ac06d00a6015400280a900ea01ca054c00500a602c405a81eb1b4d01ce0368055005e14cc1cc8005006201144c48995131a076c11380731a320e3c24f86d70d3e360a02ac06d000a015404dc05300eb14c412382d9051a00c44c74055800a140c27b805500ea24fc6d3807f904e349417282a480eb02c4018898480ab001402985330a0613dc298805504460b5416c807500ca24fc09d82a5004a0b940f981251a4d01d600280530a62088c16a80311312089c6b6898c80ab0154036c0531a0501560178005056e) (q (ReplayFast.packedGroup 6 0x6c0c180ef0422115c2c182e7194a2fd423785ac85cf014402683fb069a0d3c64d8ba507ba0fac36f421181de08441fd834706860fa419f86df07ba2aea108c04f009a006c2da834518a22eb41ac83f1185a076434c40ef8032003c228844f01dd02762ad809d0b8e0844173830108fa16d2180c47d0af10b9e028804d15822b0c535846b07d611f4371421180a201342b1858305ce0d3c5d28c6907d60842173c051009a2e9c0878bf48423076c34c409d813a13940c1c051030608445b5834f16d108461a3834516d9060e02885ab14b102762ad801b0602171c2e1847d0422027422b85b507d20d0c371846d15010276027804d013a0d1c1a28bad0b460fc434c409d85ce027404680510b0616cc0ec82610d321a5434d82b307fe060a2e3c09f011a11fc1d545c380a2171c2e183470baf0d1464845c3991216ee1a78c86860316ec18045b5809a2a0c5638a6f08de0fc4371445780a2013453f8ac308ae29ac1f586e28ab716d42e1855b068e0d04026855f17de043c5d045d3897e06cc13a85c1899612622b1c34706820d1400e800f063a3282108c211036d156e2e1855b0ac616d40288ca9069a170464f45c780a22ab455983431561170e2ad85630b6a170a22ec08d001e11722e1c05115962b1419f8abf0b8311fc00e800f07ba0c6a2dac5b50a4a2ad2043c087005d16ee04f804f003a07a4018c03100e516d62da834100a201342dbcba9021e2fda2dac5630032003c67d804d1746043c5f845ad86b216b42d9458380a2013c6278583189916ce615834f1851117622e82d88b5b076434d456394be01342b18b2c8b5729741a18a5a8b53173c2d981de8b4f122425b84928b4b121c24845a38b4607640ee8c5109ca30d22d1cc07185a076c2728c188b432e540878be28b3b0d0463e459b8b362eec0a18afe8b37051409f8aec8b3301440268b7502162d022c8c5cb04dd162e2c58a5114760504527458b8b1628fc0a18a728b17051409f8a3c8af706cc25f84988abf0074007831c844f08d41138ab709b62a8a2adc55b0af6149435b858b0abe0d1419e8aab07b615a22afc5250abd162e028801d001e162c2c88aac8b1700740078345067a162a2cac589155901de3048629001710f423a40018016000403b4593855e096c1784591868a0d2c18f8c788b170c7c5554569809a15a22c4c345069631e22bfc0e5079915ee2c585890af21a5c007801b0af607640dd857e8b1715e456545898af2156c0288acb068a32a22c3c3ed16f5161660281dd1865160e028804f06860d3c54c43fb8b061b6c1fd86e28b070fe420286d88b03075c0ec8aa6830719d40c18bf48aff01342becb831526043c5ea457b809e013454e8b8b021e2f6a2bcc5790dc6102c36c45798802100c36d455b8ab615f40268bb30af215ec0878bfe8afb156c2bc857d0af6013408d8b788afb15e42ad81130af701440268acb14e20fb456245798ab615e4565804d14e2044454245798ab615e42bd857d05561a6435881c30dcd15f637186d50afa01340c38b788afb156c36a86e3030e044c5ff457b809a013c6298a9f02262e322bccab50ab601340288c9519162e741a383ed0db115d6559811114d115a62b3856914aa01342b8c10914d115a60268a7d0acf159c08781151651159e59f810b16e515960878bea8ac7042c0878b46874b0e94313455b8a4a156a2b0c44d0a89156e04f808d0756156a2afc051009a2e5c556810f17c915760ed81d91821156e0268b991562043c5f3455983b6317a2aac00f003606ea2a9c09f011a0eaa2a8c0e5072d000e00181c68357141428481aa8a9f05dc080454b81e603b429bc45307bd14a600b801d004600a465783e2873b0e746614201848e080228bc2fd03950c2e185850a8a07036408244f7829a03da27ac14f01ed125e06f80e50e79051e2cd814686f712f41bd438786260e1c1e484ef09e6125c2658270870f183430881d3044a0e1a274c4510901138e28f82c702510dee188849083ab05f40ea837a89ab00ec03d44d3952a30e41a08c3a81c3111407084b289a307fc58c406580d201942268124899f2cfc599814115a9133624984cb83a6173a264c26501be09c2256c26504e112ae59d814115a1007e00f82b10659007e25584c9003e037c33e8679095a1a2407d8ce70d0512b6256868d081a1a0c344868f00ae03ec22a8a70895b01a4032844b09591326264801f803e1aba264c0df01ca1a1200fc681003e004407684ab00c6019426480fb0d7d13265928acd02822c9a142c519050912ce1d683fd078d12c613884af844a1842196c063003e0044032832d00a912b61d981228957025400f8104895305f40e984908043004401081ba894f175c337449d828a04fc578449b8a860bc2238c633030a13a4249446782862c0a232c56704ad06a63d883110f51069e0d381a90a15117615d82b31a5902be05780b7147d115e2368471159110be01b842e886310c4235847117e110c6651846f17dd10be05e82091ac510b663f834b192110ae5ae834b16b110a61ce8334884f122424b4425855a149a211c34f06962e8220dc03d01e510660f9818e82b3091c0ac4417808200aa20ac17701aa04121d7ccdf0bcd0e963358252873f121c2494397875a0fe41e3439583e619c207fc44f07bd03de06780fe81e303dc00980f08717) (ReplayFast.packedGroup 6 0x11e22b2cab50aca2e7223cc3a308f10de61bc86188c5f05ec16a462d8756139a312c1dd03ae2a52311c5090541188615c881e8c33236422f88de8bd7101c2f5461788b611643dc461598621574551460f84da0a7a304c03f01e5180e28e86028c0b11442a240d181a2034c285407781ca01da301c26b0541180640284030ff1160e0d985828bff0c442bd45fd95162e040878bd08bf7117c1d88cda8beb114c1f0454f836612dc2a743f59ae20fd22dfc057151508c611885e488c709c42df83f4839301b40e48462885b0994216455b8366156a2d5c1b10b5517ce27082f088eb079c31c43a5874a11d2209c459082515460d88550875f33b41d782708bdf09d42dac5cb0b19152631c81e706a912e625c854882cb0ec422a85b502c917b601b80f28bd7102c20088be87fb10241fe88c88bd3028c1d545e781b236720f8c1f10841177e00a802501e517761d8845519b90ef6012802907791556072855485c7061c17145c38a5a170a2e3cd670736154a209c45b1159094e20982528b8714ac297890687f306b4185407787f201da2dfc5cb0c2916d630f823f19b907c611f861e831f07c425e818e88d7116423545b3836606c43b645ad80ae04822d5c1b30ed5166601f831c8b0b06b43e744b1896e12c22c1c4cd04e915e622387108ad3010401e83e486cf130c1b34563836606c43b343c5880a0c4c1e2455f847a179a129c4c70a1e094a1bac31506e912ee22f88f286d30da46b344b189761fd21e6c4b10799156e0d887748aab12c415445538a3604aa2a8c2650a9f153c2e7826e8a9f12240e9849286170994137430986120c2a245c1b30a56006e00d819084f7122c263827a8a9312f426088188a27132c13944eb8912007618a801c86d30e4c1b444af83620e7a1e5c39302ad020e2e8822503da064427583ca80ef116c03b808288fb198c24940e980d232bc1ef83e105fa03a4015446d83021cca235c45b11d9119e06780ec88bb00940138137014a072a1f5c0a101460faa22bc027002e03ca216c0e504e110ae28982b90481109e0f6863887f70e6c12283eb826e00a40e543e98b96182413c438187020f2a1e3c52514f90e5e2158a5486f3116422d88d68657146c1954373885a2aca1b7c01703750da61cd84e686730c4c66a432f844a12b218dc3cd05cf12bc13a42c18a3604a20f2c52d096e0792140cb4516da11bc5b7427986e60f1a0f2c48903c9088e0b6832e840b08bc1604201887a15420e2c43504f106f611787008347068c0e2414d896e109a06ac17b040102ce06a854e815f02cc057408585720a02041c43d072d01f621b836e80a301742998061132e0e644ca805f131636644c489b307d22672000c14d0002016c03084c300a206e458740518986088a000c001029a016c02f84c30372088c58340018986150429f853900a20b640004051802a005c09a80a502ad000626180010052055c05281328003130c028814d00fa0214041805b026a06f405282450472055c181822316222c3458a8a41160a2c241a2849f03b600020f5c49f000105360a68205017e14fc24081eb098612d4030805b00be0fec62d8c5917ba11bc35482e70ded08162618d63006e00e41118061151e2d3408a8bd2829b14fc18d8093017e359c0ab8029002e0bf418481270986115c03d814d07ca06f4102431b8a7e130c19c8d63002a005c01c845d02ae02941c98135040b14fc25a805f040a088c6078c0b09022f3423786f7062a1b82111c3eb036206b4355420580c2016c1bc860304460c6a0f5c4b500c2016c02f83690df606cc10285bf03d60de418886dc88bb005c01b827f0275115e0488093026a1066014815687f7024409943eb8d3a06cc34843e9893e1b2a1b4c4c30d590d8e295852f0de50c6e02d805f0d8e1a84180c1b304090b9e1b181b306d2191a154c0e509650a26206852684ab06bc25f839e844f08ec09c4211804a004c0dd41c5851207420ccc19903a1000e28482a480030004001409f813e119c5df41a1889e0f820c1c56714d2159c0888a7c82c3063411981c4813b0ecc093405183420582021c58503b6010a027c04f035a06c438d404f8e0606cc389404d88a20e1200ec4bd0921003e0268051013a0074007804f068e03d608a8b76809f01340278a6f14ca0d0c53684e514ce29c41f4855514c6075c34c409d813a0146292805081df106423c40ad88f6151204ec00f0216027204fc145027e2bca04ec00f021a003c0848a82811b13ec28482a880a3003c06d8568803b003c00e805101b61662028c01d022a003a021c1d918290076028800f009a29ac0848a7e801f027c046800f075600742af8051013a2ab4555833d1561003e00785250086007453e404381de00742af800f0ab601440b4809d016a2ab4555838d067a0bd4558847b01ea010c22e8a468087010c02d80ad044e152207ac051155a013453483f1071a178c12a849f09b22ada077c01d001e013c2928a94803b007400780ef0a4a0134028810f172d03be028852517c90276292800e803b003c29283410abe01342d0401b844a09d200cc019155a0d3463c4019868e0cfc555400f813a007400c800f00361144227831b030603d407741838032003c07a8051030629641a68b6283070d1c19f8a568037154c00d40ef80a229745b5834116cd006e04e855b00a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c06243837a8dff172c23945ad881616b237ec4bd032111ce2f2847319d91bee06f87248def044452646f580f2366411d82168dab12f424940038546091c00146d381be0394393422f846608bc61746678daa22e40bf87588c8f1b4c0914375897a0dd21e2c43d0789052622281488a07113c281407f84b601fa2cac4c30b2917ee02d86668b8b05dc68743018a2217ea086c4bf060103a622980e8821304340844595855e191a17dc2fb060a0f92183c8c711a2116c466421d837206ec0cd821c853b009c6ce8297053a0c1a17ec03b05fa0c72001c4fb000515d62ba85c5068e0d0c19f8aba8aeb15d42ca834d06922b022cacc9b069e2ae22bac575193913fe2ca8c8689f313e428384ff0d9d1bc612381388dab06040c3873488eb1b54110435188ea0d42165c45b05951ba626183328a930e8c2a446e78986096c36a86468a930dec18885488abf09542af85b08017061c203800a8a0710341f040898a0602241f046e388a212121bac44306e91b8629285928cc7121c25e866306f51b7e24384a08aeb15d465246838d062aa236ecbed173e043c55b46db896e12fc3fb46978a3e0a8434b82a48d47091410b43fd8bd60ff4460840311b107fe0ff86a315b909b61368306823b03ec08e46d9807e0f6c66880f28daf2f645c3810f15290076243801c83bf16bc0ef4493836206460be819103a608942494699897e06cc31985cb09271a6424946d5837206ec2618d128da7041c07e41ff80d61a8c5be81ff171d07e603581f9015106a60d486d3061e1eaa369c31503511a7606f869c8437086c09445b58726072a15ec0370579047606f811d0b6a12b2367c30701950e9622c83a48d8b06c436282748d931b243678a7b03b22f5a367c1dd03ae29e2364cbcf14ee076c5e546c589961252354c027002e03b2328c0e501be1cea0c1c1830ca10a8e27d8509054515d62e2834b15850fe62ba86a8833f067c1fc46c19ac6015235fc0f10acd1ac615882ec8d5f0aec00b83ca8d5b069403c4637947618dc56c811b159d18de2928ad4882f035c31b418980be08bc6ac4167853e105a029c05305ba059c0c441d5887e13040ea45c58b8a2af41a28ca08b8b0cf41a08ac6899f171426746ab90ca0ae441246a997d229f40898b728233044c08c811b164d1a8e35181fd03ee2b7a351cadb03f22dfa34fc0df01ca1c5a098c44d026116862d08aaa8d3b039439f469b8d36061c0c087088d371e840bf87108d0b158c3d1431f802a00a418f409f813e1a12341cbe1021e2e4a2d9c10b16ad12ae2558b2e8b532be45da81431675166e0a18afa812f166c34140958b52025452081f7148902560fc81fd1511007e04b8095003e0b3a2d4ca43150e07fc55042738b5209ca136c029004e09b22a8c4b70aa1164621f84470e5502f605e8d2c89e3164427884948b0b16cc2c288128d3313c413744a9890e12a2199c2b306651a5e16681008c7b0a84152817b0c7a040229eca91068e30a2125c0150495086629e8539043201d234ac53f0a8205721fac51107ea33aa10ec53f0a860872230c45308c11a4601c82ba8d1f1fbc0d887648d1b00fc1ef467d99a60eb467145c58d1a171433e468d828a19f2311c145027e2b921c7c4fb0c4507ae1c781ea848b091409b46838d062b5a344c68115a51a1656c8b3902822d12341cb4102822cd2340cb3102822cf233ecafd027e2ba22e2c1431771065e0d881ad0fc506260c481970b8915d62ba811b021e2e6a33cc6790236043c5c846798cfa299a32ac6790236195233ec111154d19e6549811114c50a4e09c8079052606922f0c4df0bc119d606880ec86b306741ac466d889e19b2081c411020519c6227847e8cdf0c7401380ec8cdb103423f4669889e1202332c0130cc9199e02f805d15cd1996013831c8c1f00a4013860e8a27144c2bd46618e461c440e187568caf195c09c80d90142041232fc139014235d232dc18703021cba03fc4c300fd196622481268493092409c45618a661582230ccaf07bd01b6230806c858b0b141774419855e374a1cdc2450736106409b4657834a074204ec44b013919560878b828ca7310413e8c76894f130c6634473856e04a20b1c511094e058a1cac43f030906362298cd882c32a5424f8aac811706340458160840b05b4102438b88960e2a165c473072a33aa164c4490901029e16582c9014d19465af8ab302162e6a1abc2b106ad193e1c983aa8c9b0ecc1db82d28c9304ec0234571843e088412c81368533116c14c45678ace29f42b88a5489a310fc21c889484c3098427340a998aa1344604406980d21922043c08718ae2c8c0fe8c18810f021c0fb81ff1639021e58981f9181901d603a8047010e02a211cc03d02bd04ce11c81328bc315142f0815c84c3029413045e9811e17a2325c0a11a41098604982608c5b0244052862c82f305e4169464985fa00aa07ac0f5168a29740878b2a8c8f096c11040f5821203d453741098212042c5414087837e021a0f4c029004a14cc1698d1d014607a40234337854a0cdc1504645956631840ed8c408c87114423f4641848e01e231fcbff19320b7463741318262049a2dfc1ad0b7d18663cb86190eed185630a8a8b0aba300a31ec2a50c6f0364285463584d218d2312c03b0575185631286148c6b09ac015461985721e1223cc187087e) (q (ReplayFast.packedGroup 6 0x86e020803b0ae1057e229837d0bea05141db815e83af18643414119955e2ad420e8a74812b025423588f8821305ec10d409588d6175a021c095008604240eb823107da2992084ca8d07da298a021c04303ba076c2c340f581ea046436f8109022e298236fc1190dee294204ac7cb07da2dfc04a8a6683ff07fc25544dd9b3a179c00980270a290f2e26e855286130c241e5468986da120a057c4ab015d08163448204859f1b7c3d140918122023c16782c085ef024417b47cd8aea148c36747cb84623052124c6f10492155a17dc2fb019518f6214812a893b13ec31e438d98760e34621426186da0cd42148260827f04fc5de813f093a2cda3d5c4590f551e6635485288513147414442eb85620baa1dec079077a1ab20a5cce102951936658864c891712fc245437586ea18a423c46df8f360c4c3cc467d8a561e5a151c51d0546012a17dc6a905f5123620b848d020104ee184813a8cdf103467844c58626131231ec5050a1218f230ec4430c390d4618883510e01145618e83e288fb12fc23e42998a560a62262c3270a2a334c30681e3098a04aa23ec1b308f91016202850f064e116c33e4315862a19ba262c4c50dbd0dbe014836e8f57116c3a141ef807a07bc07646638a5e198a337c311118514461f086550cde0f7a154c0e50551003e226800e887714c40c641478876051a038c2b300e10b2e28882ca883304f432842c7858e106234ac2650eed0d7e1af86948f5313840c64689862a0c44344469f892e06cc34f47a183661dc22ecc0a50bb11e56021823115190bae16382ea8f27039443e478398422acc0ee8c608ee7150c110476f897a13043b740af8d3602ba118c0431532075c55242038462080a3a8c2270d6105d628c81748e071c0c220876c8ca70afc20c461d862a194a0bac1750bb9057e0af875102b5038630e80e08ecf113c242475b821618da3acc4470cc51d4601d875083d7110c43f40af95062f7c6008bdb17ea2fbc057834103d5060e2018c8880cb36740c1400f80ca003c093475182be358c04782d28c43224c310885c8e6b14ac29788e4889314cc22445d79a7224022d9c5b31725162639a85888287050c2c54423975a108c537459b88a60c620a1c14303b2166a2ddc5bb0bad1cce3998a948b5f2af45258377158d006600c85ae8e732a6419f8a968e6b1cd454d834d18911cd61a78349152d175e64485d715651cce61d8345187d16061838c94895712ac2c08a9303b63062255cc350956301a38cca93185a0d1461545a38b4607641a58c268b13162454e459d983a0d1460f458998960d2c628436b86d62a7219dc33b03b60dae6258341189d0c1e1b583070e32234a05cc0c101720cf405d44ff89fe16242ce8ab08b7716ec5588343155916ee1a385ba8e6310a42a945af8b5e31fa37fc057023d16262c4833d155516be559834119110f1e2d781e0843f0f1c541406780ce018c10f46e78b960c2e0d8830a8db7089c09c82490c591b060ed8c5c8d570c4c1e44689834e2312236cd75082a32f404786c0874b14c4374415782ae05fc23688b6860b0c141ef40d387aa034a102c1a711a9022e02e820480930124045424d886a0e920fcc24d03f1014e05b805283d708d40f5402b997a00aa0abc733030e1d52067c0cf02ae028c07b809c8343367465e83b7034112ee22186da88d711ac25d46238d5622a22cdc6890c46166c5db46db888e1cfa258c6db096222ea346c44501ce0f32323c4470e710a0e2e485d5050508e61ce812a807300e411c46098142105a069c0d30c1115460598550859b1154487423b84760a4a068c48d01a104a628f82cd02510e5625e8394889311242a242a385461ab225dc4bb11f9048e0e580290269033e1d9844b0c8e033c0914179855e1b9a087cb99021e2ac2038c01300e205e232ac68d07c110de22284370e991546066809e86d70c1c22c845f1191058e07d816284a310fc43841a784a2138c2a88872825f069c097425186d60944439885910e21e1c3f38875030e157a128c2510e610dae29887310a361ba4439866d06d5154640e88770aa21e1a1b5c85910e21e1c37d81b10dfe09d2128c55309b219a20a3c14704a104760c084010239044e32a836b17aa044c5b8436b8caa29da053cbad17420dac5d5401f858e007c0534185830a11ca231c51908c500ae20a815a801f003c0154167801e059a230c00f08c1029e00780a680d3003c0344635801e18d2074c00f01d10b9e0078cae85530b9c154473190e621ac22184bd0e5e124c3c3472f8a5a21da20bc41702011c9626f84848d933224620849f192d1ade15882f0801f003c35b467994fa2ad42378ab088c703ec132846284ff112c13f41ff8d9219e408d81110caa075c532409583b22e12043c095010e044c0ff47238822072a38dc2650aa9194e25e84a88bb7194c5cd45a987b61822276cc1d093e3092255c1dd15390eee608852518310e0615f82c08107020c13884ed09e60e0218dc5350635051622983e682870514255413f827e050c0a08b42827f18dc09f8b0087731d2c3a2845f0eb505162d48145027e2b8a0fbc1f71615081602d806115dd05b60b682050bb634a4096402b87760ee40154579887e15e22d9c5b3155112ee25d890a8e33116422a88ca8e2f05ec175864a82f301540af844d02f11c2602f805b1635) (ReplayFast.packedGroup 6 0x95c3eb4299909e242440a825784ca06cc28941d9800e308c0ec8ab4806b149c27d8035089e190c28840358b26190c07881b900ca33c401a84e5090500d61778035057e095a14ac4bd0982205a032c065052a1a7432183fd06320394473831518fd0a5614a8cf101ca0a64032829b0f59019629380db09f633c403242998a4e036c27d8cf100ca0b2409e80e5052a33c414c800703860da2164ccf105320b2416e80e5052a149c06d84fb19e2001c0e1870b0a060df43308617059d0b76072852701b613ec32185f510fe116c167c40119290b2607282950a4e036c27d8cbf059217d415087b68593039414a852701b613ec65f8cf10e821c541f081c30a86001c113c6f1044e0ba2150ccf10537070c00382998de2089c177429581b6149c27d8cf1052a01961f1866500c90a5667880e5106e20b441c883306a221fc32180df0e3901fe678825b00fe12aa141c1ad100d05d622a875282cb05940aa841f02e909765c4849f1749095e18c81a90b41091626d8552846f015c3e2422f86260c6a041c0e5010508a626181b884470ffc14c41e1849e015c0c381e10ad616c2109c48708f9083629581e68413121c18581b1099907c62928c1c83cf12f421f849283b718cc0d884f0839703941b441c18d521662098c13108721e32098c40d089e0ecc2888389076604c4206844f0cb213dc27a85e1090906f60de87b110fe1ecc1a88786837b07ac28e840f19e21e1c2048161037a01dc1ba87da837b1e1c3cd82cf0f461e9426284050f4d066e29983228243102c23c40d781ae04820cac1c10b4505d62978174818b056464440318a6600c4324407f8332031403f418b8de229e454e81170222294c2fb8a6483130f5c18c417d8b3a2a2a0bdc4bd010505de5ae852516d905b60d8824f0d320f1a0b0c78f02c2208c4388173113d05860b68871113e0c4425e878f0362126431c81e71142058467883f700ae0d4c193888a82c312f418888a3036212640e9852b10c205f42c884d10a6605820b6c871113e0c4425e853102da05dc17588610f1e05860d884990c76084c112827500ae03940f0887f049e114c0b0417790e2227c411878f02e70c4425e81b10b820c2a0b6c72b10e2227c18884bd0f1e06c424c863b044a037c13a4161870a1fb20afc87f03d60aa20aec55309b20b220aac1f10bb905063078598826b0ac40af412d88860ce4213870082470afc176412185163672079c44301db12cc2bf830f10d9036626c8482819b1b0455440c983b213b2058c1970ec606cc3bf406f8ab61f6c0d6881a80db0a6c3564063956e076c631405982c22ada029c28f020203641f14045869a0d3c6098cb9182d00d65a48b5503ba2952019c3ab089e0c62016c265050612b2003c00717b1003e06685a8801316340904007952a045436b8b53019a001c08080a30669001e004811b188204545a986d7019a00b4211800701e20f6c04e8c3901da1aa401b8b1706e20ddc61e85b5187d001e0bd80a3019a16a461c84d31b3a1a5c13b838f054204c4286800708ae17b458b8371039630f2003cc3b027a05ec61b80a301422f041c68c4302d202c402283d9000e2c5c0ae800f06e20acc01a81231879001e1df813d02f630dc0508c3b02d202c40228155000e0fbc01a805305ea00cc0bd8c37014601740b480b1008a066c031825d00da15cc02c861504121c5a036c19b1806062c01482f5186e01744e8819502e60c5c064848f039610bc1ae8c3d18620bbc4dd40639aaa3564114842f1861001e1df8c3b05ea00cc61b81690162011417280070be2178c02981950aee066c18b80590362300a016c0b30dad002608d8c41022a2d4c36b80cd13a613f42838009162e01b413b829504d216a461c80f30a7230ec1c686090ae2310c0b480b1028230dc0168c43008a018c0378035985e08bc01a406f80b604d412281f5188a01bc11b8d4281e703342d48555187101b608a8b53197a1b5a031c587001f30dc02d804506e20b9461e8d5503123564617823707363112004c11b188204545a986d7016201142ca800f1979001e61d805d185e08bc11181891b0a00240038d550b7206f412b81f50e661894269400f82ee2f0402e817b186e028401b8063188605a4066827704d218d407680f305e604f400783db00a630bc11780351112107461e830318760e342698464806b017401a805d025a05b42cb806c80a730dc09a81f50412083461882ef0c2a0b74029879f08aa1e722cac6d701ae04022c3c5a91871145e20885168ae302cc5e0455589a614e606383711879108e36b8115051e2d4a0f5c43f03d50e1e013866504fe072a1b4c0df0e150c8e1f58cf48297110406f84c90302052a0bcc4430aa900e622882b10b2a00e40bc431b81ca0c6c1c3421998a231b40ed8ac682df039406f87368087010c255416b88060fca0acccf701960db40138d9d084502e600a8322815702ac05c8a8106862a0a05cc345068e2fea055cbf314fe0d3c5fa4031805202ac0ac80b9008e00c40b8836f043102e62998017004e00a41cc806902de02e20acc5330a7205640b58369008d02ae01481d1015620743c381c310e90ebe13282b9075d01de0c38076887b10f4072840707d211ca175c2ab05d514f638c853d069e0d0c546446b951230541a38c188463158c34281ad0fe9042628d81090581))) (q (ReplayFast.packedGroup 6 0x1fc6788023014e0064032836d05ee04e400684e5008501962f48d748033029c01a81eb001a008c00c8cf107fa030c0328415197a035c6ce81950ca61f340128013016201ec0b781d1022d019601a806500ff084420d80f480cb00642918023014e00d41fe80c3001a33c403f80650aea024e13680ca80cb0ff40f5887303622e0c6138a9301f6081408582dc806b026c01a80650a6e051407582b1065a118467880c5035614040c683b509f6008c229802b001a04cc105820f00860bb411c809280cb33c4032824b03a1019604d803519e2008c15884530056003467b80650f52010a04dc0350372026c29b85010dd1026e1b78328806b33c401a828d017900d60678cf1006a0f8c2f380f4806b008c6788cbd001a044c04d81ff014e096c01a409b99e2026a06ec3b908b605d2067ccf1038202f607a8cbd09b902ee2c28181009d029e33886430032029c6bb847f0906150c27282ec816303c434e80b111861c6c41740b180ae100c52e40a781e203d204dc0c501720742032c0c301360fb405d4035809e065c08e8584801b008c09d8135006a01941e9847f001a00d406780db004633c4053877680cb00d406780db001a008c678878700ca029c3be877b03020e8c22a83b108ee18ac11f83f30f01029e132811d095a1f142e485d50c260a1418082b705821f52032c135014e113c2884035806a0abc00680a7017a03d201ac00d026a029c0118cf1006a02c406f80648163179c6ce855109aa0f8a01ac0a7004633c406d8cbd017206dc05880fb170600d43c340b199e2029c65e80b9036e02c42be400d814e0374388802319e21c1400680db019e1c3c1d8845508c5033e05386a9019e04d206ec671026900360538cf10e0a0994011813506fa1c3c0a080e301ba003438881a101e9003607d85190cee19cc2ee816502aa186c17c856f050a0a1c1198193001a34540e384870e2505061be870f0e0a03ec59581a116de115438840bd99e2367405e8550814f008c053813b88061e1a09ac789004633c434a8178814f029c18c818b19e206544bf8134806b00d43d087d6826b1ba409a801919e20502053c18b19e206544bf82b1174206a42298537071613ec284813b05b2029a0cacd9d0ca6004c236418b99e2008c07d8776826706fc09986b080cb06e45958b5101f602c2011c0230f7a008c03287ad19e21de43e080e5053213aa032c18b08a6008c678877904ca1f0403283850ed2153c3de418b90da008c3de8cf10ef21efc38680df095a173c0e987008247132c2d240bd9b3a048c00980bc82b3087411041178c6e06e408b8b4f06ee2d2a08bc04f032e070c3404099819633dc294402390da05640118cf100ae02640c581c301b633c408b81d1004a367407a4117953a045c53c418b81be1c7a04cc86d00ae0564011801919e2062c04c86a9019602e40e8819503861c7c41e840b03022a0a0cac86d0382095a04cc05714ba02642058523107a070c529865701e9062e43680570046062c0788a5d081221ea0c5c18b19e2210c0ca82750b9e074c2d3883e832b33c40d8883e831733c400c844f10da015c0ac81c30316065401882c8832b09944368057038603fc1394183830216b20acc86d19e20564420402399e2008c420886d02b305cc47b40ff83620a0a062c6f10ea1024e110835f042d008e07f80c501fe005c678802903a2008c4368335085233dc1b68643012611841b3858907fa358c0dc81950b5d031600c8cf100ca21b41588159070a031418c81350283148c0a0415999e200a40e8845308a20ff418c857509ca0dbc25540ff80ca21b406580ff089a00644368065019603fc229845107fa33c42cd85750a46139417b83bd04ae0cec0e18abd062220fa07fc2b1070a031418c85990269031616c857480cb0ac4678853b018600ac6c7403581f60c9c2018159174e32f45b54019839a149c27d8cbf19e2060c00c803507fa0f8c1ef838b0a6e0a3435485430196089c30a81d909ca16ec1834019818a060c0d881cd00ca149c27d8cbf0032190c07f859301e206e45a84019836200642c08b5f18420e2c0cfc2110835060e0e6852709f61e1c00c84090806102c3d680ff0f75006600c836d06e503160cf8cf110e6060c3bf87bd064e100c07d80c4830721cc0e6819f00ca149c27d829b0c8603fc2c980f103060db41cb429b90e632fc678829b107e2154426845b0806325214dc2a1033d07360e6887319ee067c2c981838372060c3de85bf100d060e1938182839b164c67b8cf10536067c243830d0a4e14340dc80b1092a18c40e682ce85bb122c3f042cf903a1ddc40f853d064e1394252855d15190b261578320853709940cf8487061a019413886c50b9e074c24885930edd0a66197863a852b3294656849f18a1095e1b58739069a0d1c623419f8a4e13ec01a82570536019465f8cf1053207d40dc819f10ae24440378265097e26f42e6419f8a5607d424588530fae0a540cf429b88660f7c0f542998532164c3b84299806a058414c81b105361004447429b984208440328b5f007a095c29384fb0a950a6601a8cbf121223dc488845b192a23dc48483ff10e5095e01a806519e20c342c982990372095c40b88090ff61dc40d883ff1841095e186806519e2095c2c981b919e2019401a830d053206b42e9887318420ffc47b42578f02) (q (ReplayFast.packedGroup 6 0x2541fb840d024204a40bf885b0f3e04d609988b08253047420683f70e1e1cec099874c8243047420680f10ca2149459f411d823a1d2c387874d01ce083444e411d82c2225c02e878d022f037c0d885ef0305039e00f889681bb06f43dc4095812a0484073409582420474155800d09c6037444e805d01be04a404a811700ae06c452a828d151504a602e8b6107b20f6c17d8c81156a0d0464540dd80ba037438780571569048608e805d001a1034155878d01e2015c3288a54823b003408e840d00ba0fdc090883b0e86235c132868d062623b2090c129001a01741fb812110921dec099c1b1045d04a6006811d081a01741fb873b106a106407d84c90ba204d43d7412181ca0eb4216871b0ba210dc0f686aa823b017400683f7026604a408e8120826b15b437f411d913a007c424889d003e04743a6413380ba20ec47587430992060406f85d10ada16b43dc4129825214ac09980df0e1e079c3a6413380ba00341fb81330e4203ec25685d10ada047c02b870e82670474410412980ba00341fb81218e96211c06f84c901f617442b68237023d045e30b87c4821b0d2402e410b8a4a02d202ec8750f0e21cc02e872f0da90176090810d021610e402e410b834e10cc08585330a8a0acc323410d834e043409087fd04ee045a086c121021a069c4184121824214d443987e70f0e12bc0d886310c7619ac0e7822504ea1bec2198535070a14cc43b886f04a609ea090c10d022f21cc3c382550c7608940d781f50866042c13a81b9103a045c42c82ab137e151415886fa822f05b408a855e821b1e1c43985350411042e439810b0f0e12d439784928217110c29f825110d6103439240838886020a079c525183503ae00685250a8217ca073c40f001902a612e8bb0805f02a401781f71641038e2db8ac481bb03741dc87ab0e9103861ff82ca808b06cc02240cf849e11aa04bc143012e162c04f83470f0d000600081c88093000402440a788b2117c41e4045897e064200fc0a7037216ac00f854707960174398817d0796149429e401f8a8e0174067801f008a038420187b881c3100c02b816d115901162a3805d014e16ac02280cf0e6206e400f83bb01c6038461540e3814e151c0dc85ab0776017402280cf0e62007c2928c1d01c30c9c3dc824f1159033e0538601019e14942a380a7003e1fcc2d581b900ba08bc3ff840d17a2061c40540cf8a8e029c300876b0b5606e402e80571525011600f80a70a8e0174459880f036606e43e4816d049e304429283bb008a11aa00fc01f0162097c2718249014e06e430a878c817b149427f40a7818a151c053809b017a0384067805c81c304a415640cf8a62013428d8731091a14942ba81c101e9029e2a3805d019e026c0d880a70c7207cc42f812102c1033e3dc87c506a21f22064c32b075502f605e80c589b2154a05ec54700ba02f404781290aa60914062851b0a620e9439884ff04960d6c30783290d4502f605e80c58a8e017418c873109fd02f62a3805d0a3614c41d2848d0e6213fc0e085668163149400640a7897a0c440a6839f1205022e18587ae80ff0034212407d8a4a2b0a039c409045d0196206800c80c3100c20588ea80bf015c1aa81db0bf101760d3889c803f0cac00f82c080b7070c37381b103bd014607283e8805f02a40fc81fd1821002e3c087df0f7e1f4407d816308b613cc1fa400180161b0c01786bd00ba01841d8800100b6051c0bf86b48017002c368815d02c2146c01780010d6a0d941168472801714ac005867f0d8e1ae43ac86ca805f19fc005c001005e1ad400581610d42016c02f8693030e093c0d682030b61002e005805b00c20144045807f0b8a2b84045805b00c22524159832102a21d6c524405180fe002c028805f00b617ec2e28add163e0e6438483f10d79014603f83fb0aa6019412180730aa601fc005805d00b62bd457b805115d5019603f83ea80a3153435e86f908aa1bca005c06500a2002c22683848017002c032805100ba018402f86c700fa0ccc10785c7178501f60f586bb0d860174030852f031e0d82005c6d10566130c2b0836300ca014437481eb02c201f4313800b0cba12f4377400b8d6a116400586ba80fb1b0c672805d00c20714368406582a60192017c451005e0196032838480e70fac22e82d280cb01440f4853300ca05c409b8047014a359a032c051127e017c4b886e513dd00be35086b9005e16f411e86c70e021b2a017c05b00be0434363400180ca003420680b100020ac401780bd0d4900be030805f009a14cc028802f00e611740cd400180ca0314058800d07ee01f4157800080fb017402d867b01921a9a000c4430002112402e805b01ca01f4079868b014e1842064c0e102910316032800d081a1aea058c00d081a1aec00683f7016207d433f82b1017b02f422180010c0902f602f80511a5e00ba058c4450162167c66f860b01ce09e2058c05d00b60522053c207029101960b080650d8610d4000806100ba02c421081c5001a016c20786eb0876138c05386868163187c11f86cb0d7a0ec422a816b0d71029e0a586b281371b84006406580ca0584030805f0cfe1b3422081e50d8d0196158856100ca000203fc44d0a660e1203dc18706fd019621f8160806b0b0c17740238ad206ea00cc0c900b1003601a8319006a029c678801900ca) (ReplayFast.packedGroup 6 0x2aac0948c78826704cc0928aac829b011c5ac414b98e204ac6394149811616120a3c117155904fe04f858b022e04fa0a2cbfd17f210745de414384560b8a09dc29f0f3103ce09d8c8e81db110c08f80ec813729a45cd8127172d024655b8c830256323203ac4870122084a023ca5502562d6a01cc09b00720194006869f0372125c18c80d901e500e622880db0562056c01c835709020aec357801300ea0bfc68e804680eb114424080db06ae00e434886af056201d416c4141983a2a2c0948c1e8277324c20e8bc8826f02fc0424135816e02fc1f0405d864a0172099c33d00b904b61a1805c82570d0402e4129868a0172093c34700b904961a5805c82430d3402e405780ae017208fc40900b9047619f805c822f0d3c02e41098806017207ec32700b903ee20880fc8003049c00040f9824a0002068c0f9000103262268000817f112c00040bd8a660002055c015043501b6378824700d9024629a858280e3223c3b482130f79007603884b9003901c605583a50632016c0388731081e00c2038c0ab074a14c41c282b300b6136427280c9017e155c01580c50422106c038401d80b6058400e809100ba146c05e80fb087e034207dc7ef0f2206b40f040d181a21a6423940d18d1e11c423940bd80ba02ac29884c305660e141d285610866220444186630001024602d801d02c2146c21e401d817a00741638090803b02ac05e83a50a620174068831110b60e14219801d19aa217200ec60d03a6007443240d1815602f41d2885b0a36016c07d88b6817b016c055809109c621944318161046212c41cf863b044a18e40f681b900ba09bc3c284f3078a1cc442d845310ba102c02b832703e20182055c09109c602ac298833109ae034415a40ab8a3e04ac28f80ab0c7a017402d84d9081e0f5c05e40ab8a3e18f4068805b0662136402e81b9015602ec29e40d181a2147c04840d18122042402e805b058e18f40b0840b022e03440ab811d1149034629682c700b612dc244811f01a21104383411f80ba102c02b8548822f1ca43c5811711190426163805b00ba229c31e86670212243447a8403023b0c9c0834109881604240838327112104263ee81170ec1041e5f2852517e903ee21e886281a305840c287848123016c07d80910a361cc402e8531020e32fc084856701a216a406480bc820f0ab407dc51b0e620e0409584d9001a1494073c05d09fe038636c856681bb03c40e58b588047067401140d986220172067c3a300b903162618474816f0ecc00040b184fe000204ec50109390216083800080fb02740004039807202c422886b7016a085466240738a42149405084e50d5a185202fcc8118f610745e2405b80b6103418c805b0aa6031402e8525085213fa02dc0d90aa500c62ba805c805714fc3b9401f853e1662002c28f02020edc1f24001803e00044588001003e1e7c000801f00ba015c002882b00b622ca00fc031003e01f41588005001a01cc2078453005601743e384a7109223b402b880d037203ec0d68a6280630014039805d0062211c47e81730f8900c602f88ed001a227402e83a3087e038415b8073081e001403e8031031a12d4111405f80ba0e8c00683f70622017c3dc805d074600341fb831100be2274002845b19d218a43158633047e1dec02e8cdd09de0dea039c07d08a20ac4002800d0056103402e8073106a1ebc46b805701f6149453440738f1a017418780e5088600341fb857f0c2207ec0028057023e222407d8820805b13fc02e4005800a225c3c6801f036212f42e1802d10fa19bc2688190805b226402e812d11110016000805d0f3e00b4457840b000a04d442d400580ba000401688af0816001403e845300021e7c02e8057116622b4193852500c32b0c022c0cb19ee0c12016c0010f3e017402b88b3005a10344568403064e2b0c1b68668805b00043cf805d10b6102409a400580021e7c02e805711660014457828910b622b4072832714aa115c0658aac800b00043cf805d00ae001444e801f116100162098ab48003225c002818700021e342d886990bc9001644b8161000206cc002802d008a01cc02e404591c609543d7402d8c7608943c98274800b00040d981f5005a14ac20681b900ba01142ff863b044a09d406d80990a7a13940678130800322240308001005a021403e87eb08b6103c229807d000a0e12030c001010a23ac04288fd00c206c43e24061810a057c03e84530fd6042c1c24001810a1fac00088fd11d61f140d8815f00fa114c1c2805d00c2030a000c02d010a1fac29580b70002037441d88ed057233b41ca85e481bb01f422982b30802116c51a8320800300b4000883500ee20ea05bc02d0a8e021444b80b701ba01742f5805702660de456540b780fa1fac22982b30642030c045c40b00b90216042880d037201743b580570b5618040998a93081a1ffa042c05d00fa0acc2288321016a14940618403111100b6073889c8003000415c83af19da03942f285cb01162382000c2b903d61bb443f871b085a03942e485cb005a19ac2f2842b010a0b7c170823502d20e4405b8000812b0c4c02e407d80ba0254090874308060474344874f064e3224387805700f9048604a811d0ce203c406f80950242015c52e840911c2238c00f87350eb1048607880df012a1ebc3e3840906260c645b34095823a)))) (q (q (ReplayFast.packedGroup 6 0x32fc36d82f7063217a43648011011202ac2ed8780815319140cc8782811b02a40468cf7028e3222054c0a9021a045c55540a998fe0494559408d825a04a45594087810e2ab40908c78810f04740938aaa80d7056c08b8129020d00f601e804380862b140968aca8087045c0948ca8807f11540b0403180161cfa00fc08d01de007c06f8030803f02340228523018200fc283801e807f011429180e301de02340608ccf0036007400880d306b2003401f830d0a1619d4131826903460a2c0748385025e010c27084db0a8a053c09b80a90289010e07580e3008609c42e781d30eca021c2bd806b03aa1f3a077c5250089038e0228525011a1d9c07740438432010c3ca80ff01c503be37180f081d724bc51781271441038e0938a9081bf006c22b80ca81bb1eec0c38070815303740a88295022202a206eccab02222eba002c00503ad036600285d881af001413040d5800a1862067c0050c4103260028622818f001434d40c5800a192a05dc0050ac502e600287a2815f001442d40ab800a0b5a04fc0050f0902660028862812f0014432408d82ee02345b4812714b5023667b817716ca048452d4083817a1cf4400808181920e1203fc00b0e7901c6002885c80db00141684065800a09ac012851d00f20a943178602808b2f9c558811b022a043c6488b5d001e00b406380b3051e03cc051807d08ae330a01cc3f70a4a041c10f812b17c500be3ed80050f4e12f401087b70f8604243368161030e10fc067867d01dd008606c84bd0105006e0088044801b0014156400b8f12001442d817f0016220436981b10212015c2c782748017111c46d800b10fe016c46e852b0f5a06c406f84bd0035002e005801d11b9002e10687ac800b00342928005001a002c01c840e8017001401780f1004229545ae800b19ee0db45ac812516b9011e60d830d15160194092836d183d008600e802f000a164c0dc84e505de008430a80d50d7d008627282ef056e00842c983a1005e00141b6806d007203c402380dc80db007433e800d07ee00140f5807100da0b2c0b0406d803a1e5a033c01501f1019660e8c1b02562a2a027ccc3005900be02780050632164c0dc8c1b005e2a2a027c005003a0ac42c9806f05e202d4027803508b2161422882ff09d1013e15882f1016a13840a040358632320455a802f80ae06a2010c0050631002e52a812916b500160068525000a019c00584d50016003400283d7055e02d42a2821505e1002e0058005055e130c12d80ab0189002e002800d001602d41d083cf00ce01941fb801d0372139417782b700da06fc30a802f0e060082005c00519ee00341ed8067009d001601a80b1001a14940338005005a031c19a80cb0146009c081815c800b002c0068525006a1394162849b000a159a005c00d0a4a0db400e84e505de0afc378800a806b007400680670d52032c05c8525005a00d465e81d100170034292800700ce01941fb84e509b2164c0dc82ef0c2a0adc2fe800b0dba02ec24f8106806b003429280670d52032c01683d9017201942728593037200d41628079000a03dc30a856500fa15e433e81510f2201c42fe80e30ab5017e1c98722802b005402f406788a60ac400680eb02161512029c0cb0059002607280510011002e44787d10802002a020ccf706da31c40928c74807729a4556805907da223a01bcaa918ee049c0908c7319ee31c2015c31f005900863b4877505961db200ac1190256054a008c0150022149c27d83e30a3a32f41fc4011802a114c3cc8011006e330c051802a8023114c00a87990022113c15381ef07a602e40658021006217a427284d9051e02bc0a48112806f00541f1844f011a00ae02980f4802b0f7400a802b01ae03d2015c3dd07a214ec00a8523053e14540088453001a092c332844f017e008407a80b31aee040432585e900750086227853b0a7e0a4c11d80810c59005633285270a3a36741fc4011802200ac1e980210132150c29f80670056114c00a40218056114c010801507a60262008c3d10022114c1ee804101e900ae1ef83e30a6e004401582bd0a8614fc272815880570f8c29b80310d52032a008c655002e00441f180cb0055004632a8011006d00f66538cab024e2b2201bccf708a601fc1ee80f4805700fc01e803700621394015407f802a19b403f80130caa040405f85e90062070404b407f80fe33341f0407f808200c42f48052808314ec18e86651b3a147409d828b0a4d00ee160803b008204fc04f810902d612ac38840158cda01fc00a85050a0213ec33a80f5082e023412583e6813f003442e81610116027c31f84590e91025e006809702c2022c32d810702b604a45fd4097821205ac0b0408d87a217a4018407f89f619b429380b7003a01fc173852f076e1424282850101f610e404680f50522105c04785e900620d6c0b3809702d204240b5875502be1d5a0b5c45505022ffc08a8aca82d31d1438681e70e8d023600683d5007a00dc01886f505ee17a416a828f011902be00680ae81c703f422f80e282bf12f40af4165818e04da0b1cab318fe04ac644415f81b212a209bc0b7026d0126133804882830ac40648544809f06e407080b3099e013c0a0415d81e6017c092811882b7087c540812d14fd055e0798155823204a40a9cc8b178e10746424151911e117c16641338266) (q (ReplayFast.packedGroup 5 0x8c0018005051213942708007018a035c02d8100800f001400184e5004602d4144851d009a096434e8007052e01e4367802a800f139402284db016a001c099833509f2005a003c005000e000c1448cf707060062011c0db0acd004e05a80130669005e002851d0146036420b804a802b02740024013800a029406c82a28007004c2f4800300661b642b386650201000e019801306da103c00180b300fa00541c9801702020a3c1c340178066004c1b680030166103c03e8015011e193a001c005016a1474001803300260db42078017017e02c4000802305b2053c27a803900e6031a00bc003000a004c27284d900660db405a851d05ee1ab401c856502a200fc01d80dc80070094002801300660db420783b5076e02dc04e8079002e000a012c005002600cc1b680b5081e1474012802904d20cdc0d283cf016e009c02f8014804f193400240178166040400a80a30e45004e0028033081e147405a801700260094014826901960cdc01683cf0d59005e05a80050a3a02840528335091a039c0194013816a011400280130546036401b83350265004e00280130066103c03280b30202028c03e8335005a01a40ab40138066103c0228013002e032c01680370166040403e81550146145a007c057030e087a002c005001e007465e82bf1b3a197c10884e50c2a014a007c005004e001401980b5008a10542f38133001e148432b800700d6015402782fd099e062424080c70cc2015c33c4055808a04cc2cd805500020bf40ab405b99a200b2029c0d515522d5c08a8be0809f055c068402781960cd401380a3020901060c382010552002430881dd02850016002804f003a01b406a804100b1013e00e803306320f6c03680d50b650016002804f00b606e41b784c30652014c0318085805a0e742734063803a001417b85e905b61364055806280a70ca4272805280b700cc0708005009e185427280330a4202d4049802c809f04e40e880a505ee00a4125804e8083010455440058066103400286be80b3052c5544005800a00cc206805b09d200dc02c80cf00ae159c2b28a6908ae0fc416d8aac80b3016c03680b500662aa4638812b18e60b6c290826c806f159c36c8032800b00dc02d8004806f016c0364033818200dc054836d074e0ea402c803308fd018e00380cd0076032202cc08702c500ee003806300b2127c2ac4037811232fc293808d09f6147402284d909be0db404386db05ee0c642f4824b0cca001c05580110caa04140dd8069006e021404d803b0c2a09f4093802f014e322a044c0c10112136405440c189ca02a6046804481130234022836d02c6137c293851d0152) (ReplayFast.packedGroup 4 0x11140bf8008800b00740008011000a11fc0b0400580020044002808b0186001c05b81350caa137c03e8545029e119a003c469000e00bc02b8a831596061c01f8070800f11645658bff00ae061c04f40058116001428e80250146006c003800e8037030c234802f003602dc09a80db06b20a3c0b2801f022601ac06381870dd202ec05c401b88b2006c01e4025801e001c0178459007a2b2c6558cb7024a10c2007c13501b6059400f806b08de010a003c01b000e003c0384023835a1a3a00cc00b0e4d00560b6855f022a01d2001c001098e005400c80111122015c08480028033229c4428017890e025407286c4802b14ac3ec861d02be1ed421f81310fa5004e29a83c30782048c138400d84ee0012000c5250001001e334803f007900160068000800703f40304001803a00140198003051202d400980070032053401680f10bbe115c0cf84df09b211ec1d380ad009a011c048814f00de019c01a87230a9a000402c86410029001e00180050512004c18c8006802702d419a80cb09f2004c14e8016800f00cc0018005000e0a2401c81a9022a2aaa003c005000600cc05a851d004602cc00c8007052e1b3c016847b0612019a003c0070032001400180b505121854114836f0372032c042804d09b200ec34e4019800600141448318800f))) (q (ReplayFast.packedGroup 3 0x1ec0044013800a000400e800b001a1d5403f875f00ee1d1a000c00b001e00343968005009a0004061811f1101002e002813d0016001c008c00d0f21001e08f8057000d003e0068791001e0394007802304ea17440f680ec801f00340028880801b0034007852b00260044002800d003212f400780130a56124c00ac4390011004e00680050f11004600280af002a1fa2007c00d000a0074443400d802e039408f800d0a6a02542d2863903da003c27983c8801b0074017800d01ca000c2878487012a047c2bf860d0c0e074c0f1866b092a128425181b500ba0f340248240801f02541e480130799002605e8080800f) (q (ReplayFast.packedGroup 2 0x14473400b800a1eca004c00511d1001e0028007000200c425d83150d3a05ea003c0010eba001403f80030002001c3eb4003812e00060068099000a002c008800f001a007400081eb0026000c440890b080e010447c4003800a07d42878003001221fc0c3808b049a020a004c11f000a07ac028862902c2) (ReplayFast.packedGroup 1 0x18001001e0074004852b001a001c00581b100ae05b400280150df9003e0108001114900160028802801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22285 : (runProg 6 (evenMask 217) (s22285,get4 s22285 0) p22285).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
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
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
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
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h29 h30 h38 h64 h68 h76 h80 h84 h90 h93 h102 h107 h111 h116 h117 h120 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u115 := (R u124 (R u120 (R u116 Z2697 116) 120) 124)
  have u114 := (R u124 (R u120 (R u116 Z2703 116) 120) 124)
  have u100 := (R u124 (R u120 (R u116 Z2709 116) 120) 124)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s22285 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5271 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1089,(R Z6536 u28 28),Z1089,Z1089⟩,⟨(R u12 Z2249 12),(R Z7485 u80 80),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3677⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5545 u29 29) u93 93) u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1360,(R (R Z6788 u68 68) u80 80),Z1360,Z1360⟩,⟨(R (R (R Z2504 u80 80) u111 111) u128 128),(R (R Z7745 u28 28) u111 111),(R (R (R Z2504 u80 80) u111 111) u128 128),(R (R (R Z2504 u80 80) u111 111) u128 128)⟩,(R (R Z4068 u29 29) u93 93)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5827 u114 114),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u65 Z1695 65),(R Z6941 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2959 121),(R Z4719 u117 117)⟩,⟨⟨(R u12 Z771 12),(R Z6224 u111 111),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u7 Z1984 7),(R Z7205 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3386,(R (R Z5097 u84 84) u115 115)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5423 u29 29) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1128,Z6635,Z1128,Z1128⟩,⟨Z2316,(R Z7527 u28 28),Z2316,Z2316⟩,Z3739⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5567 u29 29) u93 93) u115 115),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1389,(R Z6818 u68 68),Z1389,Z1389⟩,⟨(R Z2634 u52 52),Z7808,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R (R Z4199 u29 29) u93 93)⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z5984 u68 68),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),(R Z6982 u28 28),(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,(R u124 (R u116 Z3105 116) 124),Z4958⟩,⟨⟨(R u65 Z849 65),(R Z6300 u80 80),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2030,Z7268,Z2030,Z2030⟩,Z3458,(R Z5120 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5476 u107 107) u115 115),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1167 71),(R Z6717 u68 68),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u62 Z2364 62),(R Z7593 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3789⟩,⟨⟨(R u71 Z370 71),(R Z5665 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1579 u29 29),(R Z6864 u68 68),(R Z1579 u29 29),(R Z1579 u29 29)⟩,(R u62 (R u38 Z2792 38) 62),(R (R Z4390 u29 29) u93 93)⟩,⟨⟨Z654,Z6056,Z654,Z654⟩,⟨Z1822,(R Z7075 u80 80),Z1822,Z1822⟩,(R u126 Z3208 126),Z5020⟩,⟨⟨Z917,Z6368,Z917,Z917⟩,⟨Z2141,(R Z7322 u28 28),Z2141,Z2141⟩,Z3534,(R (R (R Z5161 u84 84) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5514 u29 29) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1229 u84 84),(R (R Z6749 u68 68) u80 80),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2418,(R Z7693 u28 28),Z2418,Z2418⟩,Z3875⟩,⟨⟨(R u12 Z453 12),(R Z5762 u114 114),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6911,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u120 (R u116 Z2917 116) 120),Z4563⟩,⟨⟨Z705,Z6148,Z705,Z705⟩,⟨(R Z1919 u102 102),(R (R Z7134 u28 28) u111 111),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3320,(R (R Z5047 u115 115) u117 117)⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z6452,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z2185 u122 122),(R (R Z7444 u28 28) u80 80),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3611,(R Z5210 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5280 u107 107) u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1105,(R (R Z6560 u28 28) u111 111),Z1105,Z1105⟩,⟨(R u12 Z2257 12),(R Z7502 u28 28),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3708⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5551 u29 29) u93 93) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1369,(R Z6795 u68 68),Z1369,Z1369⟩,⟨(R u57 Z2512 57),(R Z7750 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4088 u107 107)⟩,⟨⟨(R u12 Z547 12),(R (R Z5838 u114 114) u115 115),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u65 Z1703 65),Z6948,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2963 121),(R Z4908 u84 84)⟩,⟨⟨Z782,Z6244,Z782,Z782⟩,⟨(R u7 Z1992 7),Z7222,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3427,(R (R (R Z5105 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5430 u29 29) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1137 7),Z6656,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2342 u111 111),Z7547,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3759⟩,⟨⟨Z334,(R (R (R Z5580 u29 29) u93 93) u115 115),Z334,Z334⟩,⟨Z1393,(R (R Z6839 u28 28) u68 68),Z1393,Z1393⟩,⟨Z2729,(R Z7827 u111 111),Z2729,Z2729⟩,Z4227⟩,⟨⟨(R Z620 u29 29),(R Z6000 u68 68),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1779,(R Z7043 u28 28),Z1779,Z1779⟩,Z3124,(R (R (R Z4970 u29 29) u93 93) u107 107)⟩,⟨⟨(R u65 Z856 65),(R Z6316 u80 80),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u120 Z2076 120),(R Z7275 u111 111),(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3501,(R (R Z5128 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5482 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1174 71),(R Z6725 u68 68),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2377 126),Z7607,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3823⟩,⟨⟨(R u1 Z404 1),(R (R Z5673 u100 100) u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1588,(R (R Z6875 u68 68) u111 111),Z1588,Z1588⟩,Z2839,(R (R (R Z4402 u29 29) u93 93) u115 115)⟩,⟨⟨(R Z677 u30 30),Z6080,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1829,(R Z7085 u28 28),Z1829,Z1829⟩,Z3229,(R Z5028 u107 107)⟩,⟨⟨Z942,(R Z6392 u111 111),Z942,Z942⟩,⟨(R Z2160 u58 58),(R Z7357 u28 28),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3563,(R (R Z5167 u84 84) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5520 u29 29) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1276 121),(R (R Z6754 u28 28) u68 68),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2454,Z7713,Z2454,Z2454⟩,Z3879⟩,⟨⟨Z473,(R Z5782 u115 115),Z473,Z473⟩,⟨(R Z1654 u128 128),(R Z6922 u28 28),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u57 Z2942 57),(R (R Z4603 u107 107) u115 115)⟩,⟨⟨(R u7 Z714 7),Z6172,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1923 u117 117),Z7153,(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3328,(R (R Z5064 u84 84) u107 107)⟩,⟨⟨(R Z1047 u29 29),Z6468,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z2194,(R (R Z7449 u28 28) u80 80),Z2194,Z2194⟩,Z3619,(R (R Z5225 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5288 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1113,Z6580,Z1113,Z1113⟩,⟨Z2295,(R Z7512 u28 28),Z2295,Z2295⟩,Z3715⟩,⟨⟨(R u71 Z321 71),(R (R (R (R Z5555 u29 29) u93 93) u107 107) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1375,(R Z6801 u68 68),Z1375,Z1375⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z7759 u28 28),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,(R Z4123 u84 84)⟩,⟨⟨(R u12 Z553 12),(R (R Z5856 u114 114) u115 115),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u38 Z1724 38),Z6954,(R u38 Z1724 38),(R u38 Z1724 38)⟩,(R u57 Z3030 57),(R Z4914 u84 84)⟩,⟨⟨(R u1 Z823 1),Z6260,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1997 7),Z7244,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3439,(R (R (R (R Z5109 u29 29) u84 84) u93 93) u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5453 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1145 7),(R Z6680 u111 111),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2347 u111 111),(R Z7578 u28 28),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3775⟩,⟨⟨(R u7 Z339 7),(R Z5626 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u126 Z1542 126),(R (R Z6843 u28 28) u68 68),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2740,(R Z4334 u107 107)⟩,⟨⟨Z629,(R Z6012 u68 68),Z629,Z629⟩,⟨Z1791,Z7055,Z1791,Z1791⟩,(R u126 (R u121 Z3151 121) 126),Z4983⟩,⟨⟨(R u26 Z879 26),(R Z6332 u80 80),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u57 Z2095 57),Z7286,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3510,(R (R Z5151 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5493,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1203,(R (R Z6733 u68 68) u80 80),Z1203,Z1203⟩,⟨(R u126 Z2390 126),Z7623,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3835⟩,⟨⟨(R u65 Z421 65),(R Z5686 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1601 u93 93),Z6887,(R Z1601 u93 93),(R Z1601 u93 93)⟩,(R Z2850 u56 56),(R (R Z4419 u29 29) u93 93)⟩,⟨⟨Z685,Z6104,Z685,Z685⟩,⟨(R Z1839 u52 52),Z7091,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R Z3233 u64 64),(R Z5032 u117 117)⟩,⟨⟨(R (R Z967 u84 84) u115 115),(R Z6411 u28 28),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z2167,(R (R Z7401 u28 28) u80 80),Z2167,Z2167⟩,Z3569,(R (R Z5173 u84 84) u115 115)⟩⟩,⟨⟨⟨Z290,(R (R (R Z5525 u29 29) u93 93) u100 100),Z290,Z290⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z6761 u68 68) u111 111),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2472,(R Z7733 u28 28),Z2472,Z2472⟩,Z3885⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5795 u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6927,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R u57 Z2946 57),(R Z4636 u117 117)⟩,⟨⟨(R u7 Z722 7),Z6188,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u38 Z1931 38),(R Z7188 u80 80),(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z3351,(R (R Z5068 u84 84) u115 115)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z6492,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2207,(R (R Z7465 u80 80) u111 111),Z2207,Z2207⟩,Z3644,(R (R Z5234 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5299 u114 114) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1124,Z6604,Z1124,Z1124⟩,⟨Z2306,Z7518,Z2306,Z2306⟩,Z3722⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5561 u29 29) u93 93) u115 115),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1384,(R Z6811 u68 68),Z1384,Z1384⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z7791 u111 111),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u12 Z561 12),(R Z5968 u68 68),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R Z6972 u28 28),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,(R u57 Z3034 57),Z4929⟩,⟨⟨(R u65 Z840 65),Z6276,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2016 71),(R Z7252 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3447,(R (R Z5115 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5468 u115 115),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1158 71),(R Z6708 u111 111),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z7589 u28 28),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,Z3782⟩,⟨⟨(R u7 Z343 7),(R Z5634 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1560,(R Z6856 u68 68),Z1560,Z1560⟩,(R u62 (R u38 Z2780 38) 62),(R (R (R Z4375 u29 29) u93 93) u100 100)⟩,⟨⟨(R Z650 u93 93),Z6036,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),Z7064,(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,(R u126 Z3197 126),(R Z5001 u100 100)⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z6356,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u121 Z2126 121),(R (R Z7297 u28 28) u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3524,(R (R Z5157 u84 84) u107 107)⟩⟩,⟨⟨⟨Z164,(R (R (R Z5509 u29 29) u93 93) u100 100),Z164,Z164⟩,⟨(R u120 Z1212 120),(R Z6741 u68 68),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2404,Z7673,Z2404,Z2404⟩,Z3866⟩,⟨⟨(R u65 Z428 65),(R Z5754 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1605 u93 93),Z6897,(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R u120 (R u116 Z2910 116) 120),(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R Z700 u80 80),Z6128,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u38 Z1876 38),(R Z7129 u28 28),(R u38 Z1876 38),(R u38 Z1876 38)⟩,(R (R Z3260 u111 111) u128 128),(R Z5038 u117 117)⟩,⟨⟨Z973,Z6428,Z973,Z973⟩,⟨Z2175,(R (R Z7413 u28 28) u80 80),Z2175,Z2175⟩,Z3579,(R (R (R Z5179 u84 84) u114 114) u117 117)⟩⟩,⟨⟨⟨(R Z297 u102 102),(R (R (R Z5531 u29 29) u93 93) u100 100),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1352,(R (R Z6780 u68 68) u80 80),Z1352,Z1352⟩,⟨(R Z2480 u64 64),(R Z7741 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,(R Z4052 u84 84)⟩,⟨⟨Z493,(R (R Z5806 u107 107) u114 114),Z493,Z493⟩,⟨(R u1 Z1678 1),(R Z6932 u80 80),(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u121 Z2955 121),Z4671⟩,⟨⟨(R u71 Z745 71),Z6208,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u38 Z1949 38),(R (R Z7199 u80 80) u111 111),(R u38 Z1949 38),(R u38 Z1949 38)⟩,Z3372,(R (R Z5093 u84 84) u107 107)⟩,⟨⟨Z1079,Z6512,Z1079,Z1079⟩,⟨Z2243,(R Z7474 u80 80),Z2243,Z2243⟩,Z3653,(R Z5250 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5272 u115 115),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1097 u30 30),(R Z6544 u28 28),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u12 Z2251 12),(R Z7491 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3679⟩,⟨⟨(R u7 Z309 7),(R (R (R Z5546 u29 29) u93 93) u115 115),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1363 u28 28),(R (R Z6789 u68 68) u80 80),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2505 u80 80) u111 111) u128 128),(R Z7747 u28 28),(R (R (R Z2505 u80 80) u111 111) u128 128),(R (R (R Z2505 u80 80) u111 111) u128 128)⟩,(R Z4076 u100 100)⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z5828 u115 115) u117 117),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u65 Z1698 65),(R Z6942 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2960 121),(R Z4904 u84 84)⟩,⟨⟨Z774,Z6232,Z774,Z774⟩,⟨(R u7 Z1986 7),Z7211,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3388,(R Z5101 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5424 u29 29) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,Z6636,Z1129,Z1129⟩,⟨Z2318,(R (R Z7528 u28 28) u111 111),Z2318,Z2318⟩,Z3754⟩,⟨⟨(R u71 Z331 71),(R (R Z5571 u29 29) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1390,(R (R Z6829 u28 28) u68 68),Z1390,Z1390⟩,⟨(R Z2635 u52 52),(R Z7812 u111 111),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R (R Z4200 u29 29) u93 93)⟩,⟨⟨Z599,(R Z5988 u68 68),Z599,Z599⟩,⟨Z1765,Z6988,Z1765,Z1765⟩,(R u124 (R u116 Z3106 116) 124),Z4959⟩,⟨⟨(R u65 Z851 65),(R Z6304 u80 80),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u38 Z2041 38),(R Z7269 u111 111),(R u38 Z2041 38),(R u38 Z2041 38)⟩,Z3472,(R (R Z5121 u84 84) u114 114)⟩⟩,⟨⟨⟨Z88,(R (R Z5477 u107 107) u117 117),Z88,Z88⟩,⟨(R u71 Z1169 71),(R Z6719 u68 68),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u62 (R u38 Z2365 38) 62),(R (R Z7594 u28 28) u111 111),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3801⟩,⟨⟨Z387,(R (R Z5667 u100 100) u115 115),Z387,Z387⟩,⟨Z1584,(R Z6865 u68 68),Z1584,Z1584⟩,(R u126 (R u120 Z2813 120) 126),(R (R Z4391 u29 29) u93 93)⟩,⟨⟨Z657,Z6060,Z657,Z657⟩,⟨Z1823,(R Z7077 u80 80),Z1823,Z1823⟩,(R u126 Z3209 126),(R Z5021 u107 107)⟩,⟨⟨Z926,Z6376,Z926,Z926⟩,⟨Z2143,Z7337,Z2143,Z2143⟩,Z3545,(R (R Z5164 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5515 u29 29) u93 93) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1235,(R Z6750 u68 68),Z1235,Z1235⟩,⟨Z2423,(R Z7696 u28 28),Z2423,Z2423⟩,Z3876⟩,⟨⟨(R u26 (R u12 Z454 12) 26),(R Z5763 u115 115),(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6918,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u120 Z2920 120),(R Z4594 u107 107)⟩,⟨⟨(R u7 Z707 7),Z6152,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1920 u102 102) u117 117),Z7145,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,Z3322,(R Z5058 u84 84)⟩,⟨⟨Z1023,(R Z6456 u28 28),Z1023,Z1023⟩,⟨(R Z2186 u122 122),(R (R Z7445 u28 28) u80 80),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3613,(R Z5216 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5285,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1106,(R Z6568 u28 28),Z1106,Z1106⟩,⟨(R u12 Z2260 12),Z7507,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3710⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5552 u29 29) u93 93) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1370,(R (R Z6796 u28 28) u68 68),Z1370,Z1370⟩,⟨(R u57 Z2518 57),(R (R Z7751 u28 28) u111 111),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4091⟩,⟨⟨(R u12 Z548 12),(R Z5842 u114 114),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u65 Z1704 65),(R Z6949 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R u121 Z2964 121) u122 122),(R Z4911 u84 84)⟩,⟨⟨Z811,Z6248,Z811,Z811⟩,⟨(R u7 Z1993 7),Z7223,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3428,(R (R (R (R Z5106 u29 29) u84 84) u93 93) u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5435,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1139 7),(R Z6664 u111 111),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2344 u111 111),Z7548,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3760⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5583 u29 29) u93 93) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u124 Z1427 124),(R (R Z6840 u28 28) u68 68),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2732,(R Z7843 u111 111),Z2732,Z2732⟩,(R Z4231 u114 114)⟩,⟨⟨Z621,(R Z6004 u68 68),Z621,Z621⟩,⟨Z1787,Z7049,Z1787,Z1787⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4972 u29 29) u93 93)⟩,⟨⟨Z859,(R Z6320 u80 80),Z859,Z859⟩,⟨(R (R Z2078 u100 100) u102 102),Z7279,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,Z3503,(R (R (R Z5132 u84 84) u100 100) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5487,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1175 71),(R Z6727 u68 68),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 Z2380 126),Z7608,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3824⟩,⟨⟨(R u1 Z405 1),(R (R Z5679 u100 100) u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1589,(R (R Z6878 u68 68) u111 111),Z1589,Z1589⟩,Z2840,(R (R (R Z4403 u29 29) u93 93) u115 115)⟩,⟨⟨(R Z678 u30 30),Z6084,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1831,Z7087,Z1831,Z1831⟩,Z3230,Z5029⟩,⟨⟨Z943,Z6400,Z943,Z943⟩,⟨(R Z2161 u58 58),(R Z7398 u80 80),(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3564,(R (R Z5168 u84 84) u117 117)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5522 u29 29) u93 93) u100 100),Z247,Z247⟩,⟨(R u121 Z1277 121),(R Z6757 u68 68),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2459,Z7714,Z2459,Z2459⟩,Z3880⟩,⟨⟨Z484,(R Z5789 u107 107),Z484,Z484⟩,⟨(R (R Z1655 u80 80) u128 128),Z6923,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u57 Z2943 57),(R Z4619 u107 107)⟩,⟨⟨(R u7 Z716 7),(R Z6176 u80 80),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u38 Z1925 38),Z7154,(R u38 Z1925 38),(R u38 Z1925 38)⟩,Z3333,(R Z5065 u84 84)⟩,⟨⟨(R Z1049 u29 29),Z6472,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2196,(R (R (R Z7450 u28 28) u80 80) u111 111),Z2196,Z2196⟩,Z3620,(R (R Z5227 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5292 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,Z6584,Z1114,Z1114⟩,⟨Z2297,Z7514,Z2297,Z2297⟩,Z3716⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5558 u29 29) u93 93) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1376,(R Z6802 u68 68),Z1376,Z1376⟩,⟨(R (R Z2582 u52 52) u58 58),(R (R Z7760 u28 28) u111 111),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,(R (R (R Z4135 u29 29) u84 84) u93 93)⟩,⟨⟨(R u12 Z555 12),(R Z5956 u68 68),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1726,Z6955,Z1726,Z1726⟩,(R u57 Z3031 57),(R (R Z4915 u84 84) u114 114)⟩,⟨⟨(R u1 Z827 1),Z6264,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u71 Z2007 71),(R Z7248 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3441,(R (R (R (R Z5110 u29 29) u84 84) u93 93) u115 115)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5464 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1146 7),Z6688,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2348,Z7581,Z2348,Z2348⟩,Z3776⟩,⟨⟨(R u7 Z340 7),(R Z5627 u115 115),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u126 Z1546 126),(R (R Z6844 u28 28) u68 68),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2744,(R Z4335 u107 107)⟩,⟨⟨(R Z646 u93 93),(R Z6016 u68 68),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z7058 u28 28),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u126 (R u121 Z3156 121) 126),(R Z4985 u114 114)⟩,⟨⟨(R u26 Z882 26),(R Z6336 u80 80),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u121 Z2115 121),(R Z7287 u111 111),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3512,(R (R Z5152 u84 84) u115 115)⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R Z5494 u114 114) u115 115),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R Z1205 u56 56),(R Z6735 u68 68),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u126 Z2393 126),(R Z7627 u111 111),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3840⟩,⟨⟨(R u65 Z422 65),(R Z5692 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1602 u93 93),Z6888,(R Z1602 u93 93),(R Z1602 u93 93)⟩,(R u120 Z2859 120),(R (R Z4420 u29 29) u93 93)⟩,⟨⟨Z687,(R Z6112 u80 80),Z687,Z687⟩,⟨(R Z1842 u52 52),(R Z7097 u28 28),(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R Z3234 u64 64),Z5035⟩,⟨⟨(R (R Z968 u84 84) u115 115),(R Z6412 u28 28),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨Z2169,(R Z7405 u80 80),Z2169,Z2169⟩,Z3570,(R (R Z5174 u84 84) u117 117)⟩⟩,⟨⟨⟨Z294,(R (R (R (R Z5526 u29 29) u93 93) u100 100) u114 114),Z294,Z294⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z6764 u68 68) u80 80),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2475 u64 64),(R Z7734 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,(R Z4049 u84 84)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5796 u107 107) u114 114),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1659,Z6928,Z1659,Z1659⟩,(R u57 Z2947 57),Z4647⟩,⟨⟨(R u7 Z723 7),Z6192,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u38 Z1933 38),(R (R Z7192 u28 28) u80 80),(R u38 Z1933 38),(R u38 Z1933 38)⟩,Z3352,(R (R Z5069 u84 84) u117 117)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z6496 u28 28),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2210,(R Z7469 u80 80),Z2210,Z2210⟩,Z3645,Z5239⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5302 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1125,(R Z6620 u111 111),Z1125,Z1125⟩,⟨Z2308,(R Z7523 u28 28),Z2308,Z2308⟩,Z3724⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5562 u29 29) u93 93) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1385,(R Z6813 u68 68),Z1385,Z1385⟩,⟨Z2626,Z7798,Z2626,Z2626⟩,(R Z4162 u84 84)⟩,⟨⟨(R u12 Z564 12),(R (R Z5972 u68 68) u80 80),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6975,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u124 (R u121 Z3045 121) 124),(R Z4931 u114 114)⟩,⟨⟨(R u65 Z843 65),(R Z6284 u111 111),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2019 71),(R Z7253 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3451,(R Z5117 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5473 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1161 71),(R Z6713 u68 68),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u62 Z2358 62),(R Z7590 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3783⟩,⟨⟨(R u7 Z344 7),(R (R Z5639 u114 114) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1574 u29 29),(R Z6858 u68 68),(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R u62 Z2781 62),(R (R Z4383 u29 29) u93 93)⟩,⟨⟨(R Z651 u93 93),Z6040,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z7068 u80 80),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,(R u126 Z3198 126),Z5013⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z6360,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u121 Z2128 121),(R Z7300 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3528,(R (R Z5158 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5511 u29 29) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 Z1223 120),(R Z6743 u68 68),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2407,(R Z7675 u111 111),Z2407,Z2407⟩,Z3868⟩,⟨⟨Z440,(R (R Z5755 u107 107) u114 114),Z440,Z440⟩,⟨Z1606,Z6903,Z1606,Z1606⟩,(R u120 (R u116 Z2911 116) 120),(R Z4486 u100 100)⟩,⟨⟨(R Z701 u80 80),(R Z6132 u28 28),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u38 Z1879 38),(R Z7130 u28 28),(R u38 Z1879 38),(R u38 Z1879 38)⟩,Z3317,Z5041⟩,⟨⟨Z976,Z6432,Z976,Z976⟩,⟨Z2177,(R Z7419 u80 80),Z2177,Z2177⟩,Z3608,(R (R Z5182 u84 84) u114 114)⟩⟩,⟨⟨⟨(R Z298 u102 102),(R (R (R Z5542 u29 29) u93 93) u107 107),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1353,(R (R Z6782 u68 68) u80 80),Z1353,Z1353⟩,⟨Z2491,(R Z7742 u28 28),Z2491,Z2491⟩,Z4055⟩,⟨⟨(R u12 Z503 12),(R (R Z5810 u107 107) u115 115),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u65 Z1689 65),(R Z6933 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2956 121),(R (R Z4679 u114 114) u117 117)⟩,⟨⟨(R u71 Z748 71),Z6212,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u38 Z1950 38),Z7202,(R u38 Z1950 38),(R u38 Z1950 38)⟩,Z3382,(R Z5094 u84 84)⟩,⟨⟨Z1080,Z6516,Z1080,Z1080⟩,⟨Z2244,(R Z7479 u80 80),Z2244,Z2244⟩,Z3658,(R (R Z5253 u100 100) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5277 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1101 u30 30),(R Z6548 u28 28),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2253,Z7494,Z2253,Z2253⟩,Z3689⟩,⟨⟨(R u7 Z310 7),(R (R (R Z5547 u29 29) u93 93) u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1364 u28 28),(R (R (R Z6790 u68 68) u80 80) u111 111),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z7748 u28 28),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z4084⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5831 u115 115),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u65 Z1700 65),Z6946,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2961 121),(R Z4906 u84 84)⟩,⟨⟨(R u12 Z775 12),(R Z6236 u80 80),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u7 Z1987 7),Z7216,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3390,(R (R (R Z5102 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5426 u29 29) u93 93) u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1132 7),(R Z6644 u111 111),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2319,(R Z7530 u28 28),Z2319,Z2319⟩,Z3756⟩,⟨⟨(R u71 Z332 71),(R (R (R (R Z5572 u29 29) u93 93) u114 114) u115 115),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1391,(R Z6832 u68 68),Z1391,Z1391⟩,⟨(R Z2637 u52 52),Z7823,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z4215⟩,⟨⟨Z606,(R (R Z5992 u28 28) u68 68),Z606,Z606⟩,⟨Z1768,Z7037,Z1768,Z1768⟩,(R u124 (R u116 Z3117 116) 124),(R (R (R Z4967 u29 29) u93 93) u100 100)⟩,⟨⟨(R u65 Z853 65),(R Z6308 u80 80),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z2055 u56 56),Z7273,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3473,(R (R Z5122 u84 84) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5480 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1171 71),(R Z6720 u68 68),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 Z2367 62),(R Z7596 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3806⟩,⟨⟨(R u1 Z392 1),(R Z5671 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1585,(R (R Z6866 u68 68) u111 111),Z1585,Z1585⟩,Z2825,(R (R Z4392 u29 29) u93 93)⟩,⟨⟨Z663,Z6068,Z663,Z663⟩,⟨Z1825,(R Z7078 u80 80),Z1825,Z1825⟩,(R (R u126 (R Z3210 u122 122) 126) u128 128),(R Z5022 u107 107)⟩,⟨⟨Z938,Z6380,Z938,Z938⟩,⟨(R Z2157 u58 58),(R Z7354 u28 28),(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3548,(R Z5165 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5516 u29 29) u93 93) u115 115),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z6751 u68 68),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2425,Z7705,Z2425,Z2425⟩,Z3877⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z5767,(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨Z1637,Z6919,Z1637,Z1637⟩,(R u120 (R u116 Z2923 116) 120),(R Z4595 u107 107)⟩,⟨⟨(R u7 Z710 7),(R Z6160 u111 111),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1921 u102 102) u117 117),Z7147,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,Z3325,(R (R (R Z5059 u29 29) u84 84) u93 93)⟩,⟨⟨(R Z1044 u29 29),Z6460,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2187 u122 122),(R (R Z7446 u28 28) u80 80),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3615,(R (R Z5222 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5286 u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1108,Z6572,Z1108,Z1108⟩,⟨(R u124 Z2280 124),Z7508,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3712⟩,⟨⟨(R u71 Z319 71),(R (R (R (R Z5553 u29 29) u93 93) u107 107) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1372,(R Z6799 u68 68),Z1372,Z1372⟩,⟨(R (R (R Z2556 u114 114) u115 115) u117 117),(R Z7753 u28 28),(R (R (R Z2556 u114 114) u115 115) u117 117),(R (R (R Z2556 u114 114) u115 115) u117 117)⟩,Z4092⟩,⟨⟨(R u12 Z550 12),(R (R Z5843 u115 115) u117 117),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1712,Z6952,Z1712,Z1712⟩,Z3018,(R (R Z4912 u84 84) u107 107)⟩,⟨⟨(R u1 Z814 1),Z6252,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1995 7),(R Z7224 u111 111),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3433,(R (R (R Z5107 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5444 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1141 7),Z6672,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2345 u111 111),Z7557,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3762⟩,⟨⟨(R u7 Z336 7),(R Z5617 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z6841 u28 28) u68 68),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2735,Z7845,Z2735,Z2735⟩,(R Z4239 u117 117)⟩,⟨⟨(R Z623 u29 29),(R Z6008 u68 68),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1788,(R Z7050 u111 111),Z1788,Z1788⟩,(R u62 (R u57 Z3129 57) 62),(R (R (R Z4973 u29 29) u93 93) u114 114)⟩,⟨⟨(R u26 Z875 26),(R Z6324 u80 80),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u57 Z2086 57),Z7283,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3505,(R (R Z5148 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5488 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1182,(R Z6731 u68 68),Z1182,Z1182⟩,⟨(R u126 Z2384 126),Z7613,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3830⟩,⟨⟨(R u65 Z415 65),(R Z5680 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1598,Z6884,Z1598,Z1598⟩,Z2842,(R (R (R Z4407 u29 29) u93 93) u117 117)⟩,⟨⟨Z683,(R Z6092 u111 111),Z683,Z683⟩,⟨Z1833,Z7089,Z1833,Z1833⟩,Z3231,(R Z5030 u114 114)⟩,⟨⟨(R Z964 u84 84),Z6404,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2162 u58 58),(R Z7399 u80 80),(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3566,(R Z5171 u84 84)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R (R (R (R Z5523 u29 29) u93 93) u100 100) u107 107),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z6759 u68 68),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2461,Z7723,Z2461,Z2461⟩,Z3881⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5790 u107 107) u114 114),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6925,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R u57 Z2944 57),Z4621⟩,⟨⟨(R u7 Z719 7),Z6180,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u38 Z1926 38),Z7163,(R u38 Z1926 38),(R u38 Z1926 38)⟩,Z3337,(R Z5066 u84 84)⟩,⟨⟨(R Z1072 u117 117),Z6476,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2198,(R (R Z7452 u28 28) u80 80),Z2198,Z2198⟩,Z3633,(R (R Z5228 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5293 u115 115),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1118,(R Z6592 u111 111),Z1118,Z1118⟩,⟨Z2299,Z7515,Z2299,Z2299⟩,Z3718⟩,⟨⟨(R u71 Z324 71),(R (R Z5559 u29 29) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1379,(R (R Z6808 u28 28) u68 68),Z1379,Z1379⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z7763 u28 28) u111 111),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,(R Z4138 u84 84)⟩,⟨⟨(R u12 Z557 12),(R Z5960 u68 68),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u38 Z1729 38),Z6958,(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R u57 Z3032 57),(R Z4920 u84 84)⟩,⟨⟨(R u1 Z828 1),Z6268,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u71 Z2010 71),(R Z7249 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3443,(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5465,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1148 7),(R Z6692 u111 111),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u62 Z2351 62),Z7584,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3778⟩,⟨⟨(R u7 Z341 7),Z5631,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R (R Z6845 u28 28) u68 68) u111 111),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,Z2772,(R (R Z4371 u29 29) u93 93)⟩,⟨⟨Z647,(R (R Z6020 u68 68) u111 111),Z647,Z647⟩,⟨(R (R Z1814 u100 100) u115 115),Z7061,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,(R u62 Z3191 62),(R Z4987 u117 117)⟩,⟨⟨(R u26 Z884 26),(R (R Z6340 u80 80) u111 111),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u121 Z2117 121),(R Z7293 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3515,(R (R Z5153 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z5498 u114 114),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1206 u56 56),(R (R Z6738 u28 28) u68 68),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2402,(R Z7633 u28 28),Z2402,Z2402⟩,Z3854⟩,⟨⟨(R u65 Z424 65),(R (R Z5697 u100 100) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1603 u93 93),(R Z6891 u28 28),(R Z1603 u93 93),(R Z1603 u93 93)⟩,(R (R Z2877 u115 115) u117 117),(R Z4434 u107 107)⟩,⟨⟨Z695,Z6120,Z695,Z695⟩,⟨(R Z1844 u52 52),(R Z7118 u28 28),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R (R Z3258 u111 111) u128 128),(R Z5036 u114 114)⟩,⟨⟨(R Z969 u115 115),Z6416,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z2171,(R Z7407 u80 80),Z2171,Z2171⟩,Z3572,(R Z5177 u84 84)⟩⟩,⟨⟨⟨(R Z295 u102 102),(R (R (R (R Z5527 u29 29) u93 93) u100 100) u115 115),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z6769 u28 28) u68 68),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2477 u64 64),(R Z7736 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,(R Z4050 u84 84)⟩,⟨⟨(R Z491 u90 90),(R (R Z5798 u107 107) u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u1 Z1663 1),(R Z6929 u111 111),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R u57 Z2948 57) u58 58),Z4648⟩,⟨⟨(R u7 Z725 7),(R Z6196 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u38 Z1934 38),(R Z7195 u80 80),(R u38 Z1934 38),(R u38 Z1934 38)⟩,Z3353,(R Z5072 u84 84)⟩,⟨⟨Z1076,Z6500,Z1076,Z1076⟩,⟨Z2212,(R Z7470 u80 80),Z2212,Z2212⟩,Z3649,(R Z5241 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5419 u29 29) u93 93) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1126,Z6628,Z1126,Z1126⟩,⟨Z2310,(R Z7524 u28 28),Z2310,Z2310⟩,Z3733⟩,⟨⟨(R u71 Z328 71),(R (R Z5565 u29 29) u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1387,(R Z6814 u68 68),Z1387,Z1387⟩,⟨Z2631,Z7799,Z2631,Z2631⟩,(R (R Z4167 u84 84) u114 114)⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5976 u68 68),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z6978,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,(R u124 (R u121 Z3048 121) 124),Z4956⟩,⟨⟨(R u65 Z845 65),Z6292,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2022 71),(R (R Z7254 u28 28) u111 111),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3452,(R (R Z5118 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5474 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1163 71),(R Z6715 u68 68),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u62 Z2360 62),(R Z7591 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3784⟩,⟨⟨(R u71 Z363 71),(R Z5649 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1577 u29 29),(R Z6859 u68 68),(R Z1577 u29 29),(R Z1577 u29 29)⟩,(R u62 (R u38 Z2789 38) 62),(R (R (R Z4387 u29 29) u93 93) u107 107)⟩,⟨⟨Z652,(R Z6044 u80 80),Z652,Z652⟩,⟨Z1819,(R Z7069 u80 80),Z1819,Z1819⟩,(R u126 Z3199 126),(R Z5015 u114 114)⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z6363 u28 28),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R Z2131 u107 107),(R Z7302 u80 80),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3530,(R (R (R Z5159 u84 84) u107 107) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5512 u29 29) u93 93) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 Z1224 120),(R Z6744 u68 68),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2412,(R Z7688 u28 28),Z2412,Z2412⟩,Z3873⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R Z5760 u107 107),(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨Z1614,Z6905,Z1614,Z1614⟩,(R u120 Z2914 120),(R (R Z4499 u100 100) u117 117)⟩,⟨⟨(R Z702 u80 80),Z6136,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1885,(R Z7132 u28 28),Z1885,Z1885⟩,Z3318,(R (R Z5042 u114 114) u115 115)⟩,⟨⟨Z982,(R Z6440 u111 111),Z982,Z982⟩,⟨Z2180,(R Z7428 u80 80),Z2180,Z2180⟩,Z3609,(R (R (R Z5183 u84 84) u115 115) u117 117)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R Z5543 u29 29) u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1358,(R (R (R Z6783 u28 28) u68 68) u80 80),Z1358,Z1358⟩,⟨(R (R Z2501 u111 111) u128 128),(R Z7743 u28 28),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z4064⟩,⟨⟨Z519,(R Z5817 u114 114),Z519,Z519⟩,⟨(R u65 Z1692 65),(R (R Z6936 u28 28) u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2957 121),(R Z4706 u115 115)⟩,⟨⟨(R (R Z754 u80 80) u111 111),Z6216,(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨Z1977,Z7203,Z1977,Z1977⟩,Z3384,(R Z5095 u84 84)⟩,⟨⟨Z1082,(R Z6524 u111 111),Z1082,Z1082⟩,⟨(R u12 Z2246 12),(R (R Z7480 u80 80) u111 111),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3663,(R Z5257 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5279 u107 107) u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1103,(R Z6552 u28 28),Z1103,Z1103⟩,⟨(R u12 Z2255 12),Z7497,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3707⟩,⟨⟨(R u7 Z311 7),(R (R Z5550 u29 29) u93 93),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R Z1365 u28 28),(R Z6794 u68 68),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2509 57),(R Z7749 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4087 u107 107)⟩,⟨⟨(R Z545 u107 107),(R Z5834 u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u65 Z1701 65),Z6947,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2962 121),(R (R (R Z4907 u29 29) u84 84) u93 93)⟩,⟨⟨(R u12 Z777 12),Z6240,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u7 Z1990 7),(R Z7217 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3425,(R (R (R (R Z5103 u29 29) u84 84) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5427 u29 29) u93 93) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1135 7),Z6652,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2320,Z7542,Z2320,Z2320⟩,Z3758⟩,⟨⟨(R u71 Z333 71),(R (R (R (R Z5573 u29 29) u93 93) u114 114) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1392,(R Z6835 u68 68),Z1392,Z1392⟩,⟨Z2723,(R Z7824 u111 111),Z2723,Z2723⟩,(R Z4219 u107 107)⟩,⟨⟨Z612,(R Z5996 u68 68),Z612,Z612⟩,⟨Z1773,(R Z7038 u80 80),Z1773,Z1773⟩,(R (R u124 (R Z3120 u122 122) 124) u128 128),(R (R Z4969 u29 29) u93 93)⟩,⟨⟨(R u65 Z854 65),(R (R Z6312 u28 28) u80 80),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u120 Z2064 120),Z7274,(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3498,(R Z5126 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5481,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z6721 u28 28) u68 68),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z7605,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3809⟩,⟨⟨(R u1 Z398 1),(R (R Z5672 u100 100) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1586,(R Z6874 u68 68),Z1586,Z1586⟩,Z2836,(R (R (R Z4399 u29 29) u93 93) u114 114)⟩,⟨⟨(R Z676 u30 30),Z6076,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1827,(R (R Z7079 u80 80) u111 111),Z1827,Z1827⟩,Z3211,(R (R Z5023 u107 107) u114 114)⟩,⟨⟨Z940,Z6384,Z940,Z940⟩,⟨(R Z2159 u58 58),(R Z7355 u28 28),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3550,(R (R Z5166 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5517 u29 29) u93 93) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z6753 u68 68),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2427,Z7708,Z2427,Z2427⟩,Z3878⟩,⟨⟨(R u26 Z459 26),(R (R Z5774 u114 114) u115 115),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1643,Z6920,Z1643,Z1643⟩,(R (R u120 Z2928 120) u128 128),(R (R Z4602 u107 107) u115 115)⟩,⟨⟨(R u7 Z713 7),Z6168,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1922 u102 102) u117 117),Z7148,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,Z3326,(R Z5060 u84 84)⟩,⟨⟨Z1046,Z6464,Z1046,Z1046⟩,⟨(R Z2188 u122 122),(R (R Z7448 u28 28) u80 80),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3616,(R (R (R Z5223 u29 29) u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5287 u115 115),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1112,Z6576,Z1112,Z1112⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z7509 u111 111),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,Z3713⟩,⟨⟨(R u71 Z320 71),(R (R (R (R Z5554 u29 29) u93 93) u107 107) u115 115),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1373,(R Z6800 u68 68),Z1373,Z1373⟩,⟨Z2570,(R Z7754 u28 28),Z2570,Z2570⟩,Z4096⟩,⟨⟨(R u12 Z551 12),(R Z5846 u115 115),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u38 Z1723 38),Z6953,(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R u57 Z3029 57),(R Z4913 u84 84)⟩,⟨⟨(R u1 Z817 1),(R Z6256 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1996 7),Z7227,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3437,(R (R (R Z5108 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5449 u100 100) u115 115),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1143 7),Z6675,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2346,(R Z7568 u28 28),Z2346,Z2346⟩,Z3763⟩,⟨⟨(R u7 Z337 7),Z5625,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 Z1541 126),(R (R Z6842 u28 28) u68 68),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2738,(R (R Z4316 u29 29) u93 93)⟩,⟨⟨(R Z625 u29 29),(R Z6011 u68 68),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1790,Z7054,Z1790,Z1790⟩,(R u62 (R u57 Z3130 57) 62),(R Z4982 u107 107)⟩,⟨⟨Z877,(R Z6328 u80 80),Z877,Z877⟩,⟨(R u57 Z2089 57),(R Z7284 u111 111),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3509,(R Z5149 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5489 u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1193,(R Z6732 u68 68),Z1193,Z1193⟩,⟨(R u126 Z2386 126),Z7614,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3833⟩,⟨⟨(R u65 Z418 65),(R (R Z5683 u100 100) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1600 u93 93),(R Z6886 u80 80),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R Z2849 u56 56),(R (R Z4418 u29 29) u93 93)⟩,⟨⟨Z684,Z6100,Z684,Z684⟩,⟨Z1836,Z7090,Z1836,Z1836⟩,(R Z3232 u64 64),(R Z5031 u115 115)⟩,⟨⟨(R (R Z966 u84 84) u115 115),Z6408,(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z2164,(R Z7400 u80 80),Z2164,Z2164⟩,Z3568,(R (R Z5172 u84 84) u114 114)⟩⟩,⟨⟨⟨Z268,(R (R (R Z5524 u29 29) u93 93) u100 100),Z268,Z268⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z6760 u68 68),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2463,(R Z7727 u111 111),Z2463,Z2463⟩,Z3883⟩,⟨⟨(R Z488 u76 76),(R (R Z5792 u107 107) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6926,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R u57 Z2945 57),(R Z4627 u114 114)⟩,⟨⟨(R u7 Z720 7),Z6184,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u38 Z1928 38),(R Z7167 u111 111),(R u38 Z1928 38),(R u38 Z1928 38)⟩,Z3339,(R (R Z5067 u84 84) u114 114)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z6484 u111 111),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2200,(R Z7464 u80 80),Z2200,Z2200⟩,Z3642,(R (R (R Z5229 u29 29) u93 93) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5298 u114 114) u115 115),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1123,Z6600,Z1123,Z1123⟩,⟨Z2304,Z7517,Z2304,Z2304⟩,Z3719⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5560 u29 29) u93 93) u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1381,(R Z6810 u68 68),Z1381,Z1381⟩,⟨(R Z2585 u58 58),(R Z7765 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨(R u12 Z559 12),(R Z5964 u68 68),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1736,(R Z6961 u28 28),Z1736,Z1736⟩,(R u57 Z3033 57),Z4927⟩,⟨⟨(R u1 Z830 1),Z6272,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u71 Z2013 71),(R Z7250 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3446,(R (R (R Z5114 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5467 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1149 7),Z6700,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u62 Z2354 62),(R Z7588 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3780⟩,⟨⟨(R u7 Z342 7),(R Z5632 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1553,(R (R Z6847 u28 28) u68 68),Z1553,Z1553⟩,(R u62 Z2777 62),(R (R (R Z4374 u29 29) u93 93) u100 100)⟩,⟨⟨(R Z649 u93 93),(R Z6028 u68 68),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),Z7063,(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z4992 u100 100)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6348 u80 80),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z2119 121),(R Z7294 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3519,(R Z5156 u84 84)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5502 u115 115),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1207 u56 56),(R Z6740 u68 68),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2403,Z7639,Z2403,Z2403⟩,Z3861⟩,⟨⟨(R u65 Z427 65),(R Z5753 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1604,Z6894,Z1604,Z1604⟩,(R u120 (R u116 Z2905 116) 120),Z4467⟩,⟨⟨(R Z699 u80 80),Z6124,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1871,(R Z7128 u28 28),Z1871,Z1871⟩,(R Z3259 u128 128),(R Z5037 u115 115)⟩,⟨⟨Z971,Z6424,Z971,Z971⟩,⟨Z2173,(R Z7412 u80 80),Z2173,Z2173⟩,Z3575,(R (R (R Z5178 u84 84) u114 114) u115 115)⟩⟩,⟨⟨⟨(R Z296 u102 102),(R (R (R (R Z5528 u29 29) u93 93) u100 100) u117 117),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1341,(R (R Z6779 u68 68) u80 80),Z1341,Z1341⟩,⟨(R Z2479 u64 64),(R Z7737 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,(R Z4051 u84 84)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z5802 u107 107) u114 114) u115 115),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u1 Z1672 1),Z6931,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2954 121),(R Z4651 u114 114)⟩,⟨⟨(R u71 Z742 71),Z6200,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u38 Z1937 38),(R Z7198 u80 80),(R u38 Z1937 38),(R u38 Z1937 38)⟩,Z3359,(R (R (R Z5088 u29 29) u84 84) u93 93)⟩,⟨⟨Z1077,Z6508,Z1077,Z1077⟩,⟨Z2242,(R (R Z7471 u80 80) u111 111),Z2242,Z2242⟩,Z3651,(R Z5243 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5422 u29 29) u93 93) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1127,Z6632,Z1127,Z1127⟩,⟨Z2313,(R Z7526 u28 28),Z2313,Z2313⟩,Z3737⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5566 u29 29) u93 93) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1388,(R (R Z6815 u68 68) u111 111),Z1388,Z1388⟩,⟨Z2632,(R Z7800 u111 111),Z2632,Z2632⟩,(R (R Z4171 u84 84) u115 115)⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z5980 u68 68),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z6979 u111 111),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u121 Z3057 121),(R Z4957 u107 107)⟩,⟨⟨(R u65 Z847 65),(R Z6296 u80 80),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z2024 u111 111),(R Z7256 u28 28),(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z3454,(R Z5119 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5475 u107 107) u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1165 71),(R (R Z6716 u68 68) u80 80),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z7592 u28 28),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,Z3786⟩,⟨⟨(R u71 Z364 71),(R (R Z5663 u100 100) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1578,(R (R Z6860 u68 68) u111 111),Z1578,Z1578⟩,(R u62 Z2790 62),(R (R (R Z4388 u29 29) u93 93) u107 107)⟩,⟨⟨Z653,Z6048,Z653,Z653⟩,⟨Z1820,(R (R Z7072 u28 28) u80 80),Z1820,Z1820⟩,(R u126 Z3207 126),(R Z5016 u115 115)⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z6364 u28 28),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z2136,(R Z7303 u80 80),Z2136,Z2136⟩,Z3533,(R (R (R Z5160 u84 84) u107 107) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5513 u29 29) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 Z1228 120),(R (R Z6745 u68 68) u111 111),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2413,(R Z7690 u28 28),Z2413,Z2413⟩,Z3874⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z5761,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6906,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u120 (R u116 Z2916 116) 120),(R Z4554 u107 107)⟩,⟨⟨(R Z704 u80 80),Z6144,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1897,(R Z7133 u28 28),Z1897,Z1897⟩,Z3319,(R Z5046 u114 114)⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z6448,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z2183 u122 122),(R Z7440 u80 80),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3610,(R (R Z5186 u84 84) u115 115)⟩⟩,⟨⟨⟨(R u7 Z303 7),(R (R Z5544 u29 29) u93 93),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1359,(R (R Z6786 u68 68) u80 80),Z1359,Z1359⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),(R Z7744 u28 28),(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩,(R (R Z4067 u29 29) u93 93)⟩,⟨⟨(R Z540 u76 76),(R Z5818 u115 115),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1694 65),(R Z6939 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2958 121),(R Z4707 u115 115)⟩,⟨⟨(R u12 Z770 12),Z6220,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u7 Z1981 7),Z7204,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3385,(R (R Z5096 u84 84) u114 114)⟩,⟨⟨Z1088,Z6532,Z1088,Z1088⟩,⟨Z2247,(R (R Z7483 u80 80) u111 111),Z2247,Z2247⟩,Z3675,Z5269⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22285 ok22285)
