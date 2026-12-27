import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s9415 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 1859795) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100813469) (lf 85765531271196) (lf 15100813469) (lf 15100813469)) (node (lf 125907840344261) (lf 125351036977206) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376087639) (lf 6272523563778688778248) (lf 6376087639) (lf 6376087639))) (node (node (lf 352267) (lf 7919747166) (lf 352267) (lf 352267)) (node (lf 15369347237) (lf 1080949679992782876) (lf 15369347237) (lf 15369347237)) (node (lf 43985633050636) (lf 126458870415414) (lf 43985633050636) (lf 43985633050636)) (lf 57731139264549)) (node (node (lf 10134659219) (lf 3211625) (lf 10134659219) (lf 10134659219)) (node (lf 26391299309580) (lf 112155286749236) (lf 26391299309580) (lf 26391299309580)) (node (lf 6107586627) (lf 125359358771264) (lf 6107586627) (lf 6107586627)) (lf 66528037642343)) (node (node (lf 1269787) (lf 13422878778) (lf 1269787) (lf 1269787)) (node (lf 3557064724) (lf 954875276826345524) (lf 3557064724) (lf 3557064724)) (node (lf 123709622493385) (lf 1080980466318524500) (lf 123709622493385) (lf 123709622493385)) (lf 131957436235982))) (node (node (node (lf 10000343173) (lf 991351) (lf 10000343173) (lf 10000343173)) (node (lf 2886000675) (lf 954848888547098652) (lf 2886000675) (lf 2886000675)) (node (lf 127007486189767) (lf 116554004594742) (lf 127007486189767) (lf 127007486189767)) (node (lf 1013431976714764448) (lf 6493992579054663139336) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 42334217805837) (lf 3293443) (lf 42334217805837) (lf 42334217805837)) (node (lf 126455045701766) (lf 8855473069064303984668) (lf 126455045701766) (lf 126455045701766)) (node (lf 1062970472097464460) (lf 1080989262411497526) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1099008066820260004)) (node (node (lf 29139004465171) (lf 3219847) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288719403) (lf 125351036895284) (lf 3288719403) (lf 3288719403)) (node (lf 48933972369429) (lf 1080976068271849548) (lf 48933972369429) (lf 48933972369429)) (lf 60480320979018)) (node (node (lf 17594132414484) (lf 123159530496084) (lf 17594132414484) (lf 17594132414484)) (node (lf 532511) (lf 15033090100) (lf 532511) (lf 532511)) (node (lf 51683154083914) (lf 131956428636246) (lf 51683154083914) (lf 51683154083914)) (lf 62129454063665))) (node (node (node (lf 319495) (lf 8121139304) (lf 319495) (lf 319495)) (node (lf 29140078338083) (lf 85769020948508) (lf 29140078338083) (lf 29140078338083)) (node (lf 118760746287240) (lf 116555346772022) (lf 118760746287240) (lf 118760746287240)) (lf 7181475939)) (node (node (lf 9961593105864873558022) (lf 3326223) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 96768164659336) (lf 94562295398444) (lf 96768164659336) (lf 96768164659336)) (node (lf 13893198023) (lf 8053588026) (lf 13893198023) (lf 13893198023)) (lf 131407143297191)) (node (node (lf 14295408787) (lf 9328607286) (lf 14295408787) (lf 14295408787)) (node (lf 16174686381) (lf 15032860724) (lf 16174686381) (lf 16174686381)) (node (lf 46734747664404) (lf 1026932873280389196) (lf 46734747664404) (lf 46734747664404)) (lf 16175177933)) (node (node (lf 253975) (lf 15033491542) (lf 253975) (lf 253975)) (node (lf 13624729795) (lf 131956428636212) (lf 13624729795) (lf 13624729795)) (node (lf 14832853205) (lf 8486529214475047567450) (lf 14832853205) (lf 14832853205)) (lf 140753663525040))) (node (node (node (lf 1630343) (lf 2105565) (lf 1630343) (lf 1630343)) (node (lf 55528894275589) (lf 8412670146501176623132) (lf 55528894275589) (lf 55528894275589)) (node (lf 99740291233317385788735498) (lf 126450683002934) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 15369789603)) (node (node (lf 9731940489) (lf 3309863) (lf 9731940489) (lf 9731940489)) (node (lf 26941055131685) (lf 954857684640202796) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 1080980466318344256) (lf 16040845519) (lf 16040845519)) (lf 1108012517094375590)) (node (node (lf 86871553228934) (lf 15033491510) (lf 86871553228934) (lf 86871553228934)) (node (lf 29140480991253) (lf 125351036977204) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002018649834406036) (lf 1026943874570682452) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1957999)) (node (node (lf 14966579351) (lf 15033491576) (lf 14966579351) (lf 14966579351)) (node (lf 55530505150469) (lf 8053538870) (lf 55530505150469) (lf 55530505150469)) (node (lf 15101304989) (lf 1080990369439416422) (lf 15101304989) (lf 15101304989)) (lf 679987)))) (node (node (node (node (lf 7158066364012550996100) (lf 1728691) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123705863938193) (lf 85765799706652) (lf 123705863938193) (lf 123705863938193)) (node (lf 125908377215173) (lf 8053588022) (lf 125908377215173) (lf 125908377215173)) (node (lf 6376087631) (lf 6493884492663606050824) (lf 6376087631) (lf 6376087631))) (node (node (lf 614411) (lf 17248952545) (lf 614411) (lf 614411)) (node (lf 15369281669) (lf 1026943870812586012) (lf 15369281669) (lf 15369281669)) (node (lf 1062970472097464516) (lf 131956428636214) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 57731139018789)) (node (node (lf 10403111059) (lf 3342697) (lf 10403111059) (lf 10403111059)) (node (lf 24741830492172) (lf 116553870131252) (lf 24741830492172) (lf 24741830492172)) (node (lf 14698586323) (lf 1080989262411497536) (lf 14698586323) (lf 14698586323)) (lf 66528037642341)) (node (node (lf 50031738724379) (lf 13422878784) (lf 50031738724379) (lf 50031738724379)) (node (lf 531454995955236886) (lf 112155958018100) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 15101272277) (lf 1080983764853276758) (lf 15101272277) (lf 15101272277)) (lf 16108085454))) (node (node (node (lf 13221601413) (lf 8121147479) (lf 13221601413) (lf 13221601413)) (node (lf 11476983971) (lf 85767678771228) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177349128326) (lf 123159530078262) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9445746397716005191840) (lf 6494019600652427411464) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 6346382602072256233604) (lf 3318163) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1368229) (lf 1080949679992946716) (lf 1368229) (lf 1368229)) (node (lf 1062970472097415308) (lf 131948912394294) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1099004218327990436)) (node (node (lf 29139004465157) (lf 3624304647) (lf 29139004465157) (lf 29139004465157)) (node (lf 7449468971) (lf 131948911968308) (lf 7449468971) (lf 7449468971)) (node (lf 48933972254741) (lf 1026943874033811532) (lf 48933972254741) (lf 48933972254741)) (lf 60480320782378)) (node (node (lf 17594132414476) (lf 123159530078219) (lf 17594132414476) (lf 17594132414476)) (node (lf 483383) (lf 125351037157428) (lf 483383) (lf 483383)) (node (lf 50033282596890) (lf 131948912394326) (lf 50033282596890) (lf 50033282596890)) (lf 140753663541484))) (node (node (node (lf 1122439) (lf 8121139288) (lf 1122439) (lf 1122439)) (node (lf 55528894275619) (lf 1080949679992520732) (lf 55528894275619) (lf 55528894275619)) (node (lf 1663051) (lf 1080980466318344246) (lf 1663051) (lf 1663051)) (lf 7181492323)) (node (node (lf 1187975) (lf 3277079) (lf 1187975) (lf 1187975)) (node (lf 1400875) (lf 954857684640120876) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 123159530078272) (lf 14966972619) (lf 14966972619)) (lf 1108016365720846534)) (node (node (lf 14295474325) (lf 9328656438) (lf 14295474325) (lf 14295474325)) (node (lf 3691421747) (lf 7114014772) (lf 3691421747) (lf 3691421747)) (node (lf 48384216432660) (lf 8855473095452583051340) (lf 48384216432660) (lf 48384216432660)) (lf 16175177901)) (node (node (lf 778271) (lf 131948912230411) (lf 778271) (lf 778271)) (node (lf 1613893) (lf 13422247990) (lf 1613893) (lf 1613893)) (node (lf 14832853197) (lf 1035953273654001764) (lf 14832853197) (lf 14832853197)) (lf 974931))) (node (node (node (lf 145136138895364) (lf 2105533) (lf 145136138895364) (lf 145136138895364)) (node (lf 11611185315) (lf 8855392004271011168284) (lf 11611185315) (lf 11611185315)) (node (lf 927853687049044106) (lf 131948912230454) (lf 927853687049044106) (lf 927853687049044106)) (lf 15504007363)) (node (node (lf 11879456909) (lf 3350935) (lf 11879456909) (lf 11879456909)) (node (lf 26941055131661) (lf 123156845559852) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 15033090112) (lf 1728595) (lf 1728595)) (lf 1108016365720617126)) (node (node (lf 1237141) (lf 125351036895239) (lf 1237141) (lf 1237141)) (node (lf 3557179428) (lf 7114063924) (lf 3557179428) (lf 3557179428)) (node (lf 9003002018649834291348) (lf 1035951073825439828) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 7584211051)) (node (node (lf 1318945) (lf 774704901438930972) (lf 1318945) (lf 1318945)) (node (lf 117111478853827) (lf 13422297142) (lf 117111478853827) (lf 117111478853827)) (node (lf 14832804045) (lf 1035953265735155812) (lf 14832804045) (lf 14832804045)) (lf 64877763379250)))) (node (node (node (node (lf 2483200005) (lf 2007269) (lf 2483200005) (lf 2483200005)) (node (lf 15100813457) (lf 85766202359836) (lf 15100813457) (lf 15100813457)) (node (lf 117111478853765) (lf 954875276826345526) (lf 117111478853765) (lf 117111478853765)) (node (lf 122610177917086) (lf 8781280757807751200776) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 1155211) (lf 3195139) (lf 1155211) (lf 1155211)) (node (lf 10847144907794593103878) (lf 1035951070067343388) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 990904631520952460) (lf 1035953265466703926) (lf 990904631520952460) (lf 990904631520952460)) (lf 55531914428452)) (node (node (lf 14161207443) (lf 3285391) (lf 14161207443) (lf 14161207443)) (node (lf 26391299260428) (lf 5771804724) (lf 26391299260428) (lf 26391299260428)) (node (lf 14295916739) (lf 1008922878454431820) (lf 14295916739) (lf 14295916739)) (lf 1621357445551800420)) (node (node (lf 85232590957989897410068490) (lf 15034024071) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 532539) (lf 123159530078260) (lf 532539) (lf 532539)) (node (lf 14564368585) (lf 125359358771286) (lf 14564368585) (lf 14564368585)) (lf 1974385))) (node (node (node (lf 73735) (lf 8121147447) (lf 73735) (lf 73735)) (node (lf 8338730055520019054755) (lf 123155771736092) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 110514207752328) (lf 1026937269984591926) (lf 110514207752328) (lf 110514207752328)) (lf 1153045214564909216)) (node (node (lf 7527046280383705464964) (lf 3211529) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450151) (lf 94561624293420) (lf 1450151) (lf 1450151)) (node (lf 6376005711) (lf 13422297146) (lf 6376005711) (lf 6376005711)) (lf 1099008066820014244)) (node (node (lf 46732801187861) (lf 3624304651) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 4295442484) (lf 1450033) (lf 1450033)) (node (lf 48384216547396) (lf 8486529206778466173004) (lf 48384216547396) (lf 48384216547396)) (lf 58830449360938)) (node (node (lf 17594132365324) (lf 1080980466318344199) (lf 17594132365324) (lf 17594132365324)) (node (lf 4362469408) (lf 131948912230452) (lf 4362469408) (lf 4362469408)) (node (lf 9224371956933029675210) (lf 1026943874973335642) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 132507124990128))) (node (node (node (lf 1237127) (lf 2056411) (lf 1237127) (lf 1237127)) (node (lf 29140078338053) (lf 1026906483658850332) (lf 29140078338053) (lf 29140078338053)) (node (lf 58829040083011) (lf 15033090102) (lf 58829040083011) (lf 58829040083011)) (lf 15504023779)) (node (node (lf 1302663) (lf 3195163) (lf 1302663) (lf 1302663)) (node (lf 58827026571307) (lf 123156845477932) (lf 58827026571307) (lf 58827026571307)) (node (lf 14966972615) (lf 1026937269984591936) (lf 14966972615) (lf 14966972615)) (lf 1108016365720846502)) (node (node (lf 14295408773) (lf 116553870131207) (lf 14295408773) (lf 14295408773)) (node (lf 3959857203) (lf 5771886644) (lf 3959857203) (lf 3959857203)) (node (lf 117112149942421) (lf 1035940072535146572) (lf 117112149942421) (lf 117112149942421)) (lf 15906676941)) (node (node (lf 14966595743) (lf 125359359058020) (lf 14966595743) (lf 14966595743)) (node (lf 55530505150531) (lf 15032860726) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101305045) (lf 125359358820452) (lf 15101305045) (lf 15101305045)) (lf 974899))) (node (node (node (lf 1646729) (lf 1941725) (lf 1646729) (lf 1646729)) (node (lf 15369281699) (lf 123155771998236) (lf 15369281699) (lf 15369281699)) (node (lf 981897982089117834) (lf 1026940568519524406) (lf 981897982089117834) (lf 981897982089117834)) (lf 15504007331)) (node (node (lf 11879587985) (lf 3195211) (lf 11879587985) (lf 11879587985)) (node (lf 24741897609229) (lf 1008922876306948140) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 125351037157440) (lf 5839167571) (lf 5839167571)) (lf 62129454243941)) (node (node (lf 1319063) (lf 125351036895243) (lf 1319063) (lf 1319063)) (node (lf 3557179412) (lf 131948912050228) (lf 3557179412) (lf 3557179412)) (node (lf 1777753) (lf 123159530258516) (lf 1777753) (lf 1777753)) (lf 7449960527)) (node (node (lf 123705863954589) (lf 774704902110019612) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907571876035) (lf 116553870213174) (lf 125907571876035) (lf 125907571876035)) (node (lf 14832803997) (lf 6051162634893771505672) (lf 14832803997) (lf 14832803997)) (lf 2023651)))) (node (node (node (node (lf 9463472261) (lf 2007253) (lf 9463472261) (lf 9463472261)) (node (lf 1008894837821505680) (lf 918820090991263772) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125907571875973) (lf 1026932871938015286) (lf 125907571875973) (lf 125907571875973)) (node (lf 1153045214564942040) (lf 6272631650169745866760) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1663115) (lf 3260675) (lf 1663115) (lf 1663115)) (node (lf 15503515811) (lf 8486529180390187106332) (lf 15503515811) (lf 15503515811)) (node (lf 1062962225558880396) (lf 125351439925302) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1099008066820260036)) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (node (lf 8707709976289488486564) (lf 15032827956) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14295916691) (lf 8855392030659290234956) (lf 14295916691) (lf 14295916691)) (lf 61030076604459)) (node (node (lf 15944730714125) (lf 123159530078215) (lf 15944730714125) (lf 15944730714125)) (node (lf 532535) (lf 1080980466318344244) (lf 532535) (lf 532535)) (node (lf 15101272265) (lf 126458870415446) (lf 15101272265) (lf 15101272265)) (lf 62129856913489))) (node (node (node (lf 188423) (lf 7986798647) (lf 188423) (lf 188423)) (node (lf 1351717) (lf 1026906483658768412) (lf 1351717) (lf 1351717)) (node (lf 118760746303624) (lf 1035944469373550646) (lf 118760746303624) (lf 118760746303624)) (lf 1153045214430691488)) (node (node (lf 7527046286980775231620) (lf 3162383) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879637129) (lf 94562295382060) (lf 11879637129) (lf 11879637129)) (node (lf 7449731147) (lf 15032909882) (lf 7449731147) (lf 7449731147)) (lf 1892455)) (node (node (lf 10537312403) (lf 15033491508) (lf 10537312403) (lf 10537312403)) (node (lf 35737416622125) (lf 116553870164020) (lf 35737416622125) (lf 35737416622125)) (node (lf 48384216547348) (lf 8855464088253328293964) (lf 48384216547348) (lf 48384216547348)) (lf 16175177957)) (node (node (lf 8117414157133615939732) (lf 1080980466318344203) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13356277955) (lf 125359358771252) (lf 13356277955) (lf 13356277955)) (node (lf 9224362949183415074970) (lf 1080987070501879898) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 140753663541424))) (node (node (node (lf 1368199) (lf 2105581) (lf 1368199) (lf 1368199)) (node (lf 55528894341157) (lf 1008922875233206300) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979623499) (lf 125351037157430) (lf 58829979623499) (lf 58829979623499)) (lf 15369789635)) (node (node (lf 927828394321723526) (lf 3211559) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 58826892337187) (lf 1026915279751790636) (lf 58826892337187) (lf 58826892337187)) (node (lf 16040714439) (lf 1035944469373550656) (lf 16040714439) (lf 16040714439)) (lf 1071983720075411622)) (node (node (lf 10256777031044682629126) (lf 116553870131211) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3557187603) (lf 119852807749684) (lf 3557187603) (lf 3557187603)) (node (lf 9003002018649834406084) (lf 1080976068808933452) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 15906676909)) (node (node (lf 10671579287) (lf 126458870685798) (lf 10671579287) (lf 10671579287)) (node (lf 55531042086981) (lf 131948912001078) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101305037) (lf 1080989269927788644) (lf 15101305037) (lf 15101305037)) (lf 811059))) (node (node (node (lf 221195) (lf 1941693) (lf 221195) (lf 221195)) (node (lf 11611185285) (lf 1035913683047989276) (lf 11611185285) (lf 11611185285)) (node (lf 42336164282380) (lf 125359358771254) (lf 42336164282380) (lf 42336164282380)) (lf 1876069)) (node (node (lf 5570207763) (lf 3178857) (lf 5570207763) (lf 5570207763)) (node (lf 26941055082509) (lf 8855392013067104190508) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 131948912230464) (lf 6107619411) (lf 6107619411)) (lf 66527500755045)) (node (node (lf 972865490509791368) (lf 9328656442) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 29140413874196) (lf 131954818023476) (lf 29140413874196) (lf 29140413874196)) (node (lf 66526426882133) (lf 1080987070099226708) (lf 66526426882133) (lf 66526426882133)) (lf 132507192058063)) (node (node (lf 15100813471) (lf 7822194192156302082076) (lf 15100813471) (lf 15100813471)) (node (lf 117111747322053) (lf 15032909878) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826911) (lf 6124949611188743929864) (lf 1826911) (lf 1826911)) (lf 2023635)))))
set_option maxRecDepth 524288 in
private def p9415 : Prog := (q (q (ReplayFast.packedGroup 6 0x54c09e804d0589044e081817502c2000e05f81130006055a09bc08f0225000e0a28147000504d617682e6813b057c1b34003814602740014113835606b4100817681df040c1ca40bb8676057c199400b81760744089800a800f090c0038110807b088c0b3834f039a03bc09a81370079044e0ec8112833b0d341bd419b87220a7a0c0c165069d056e0ef81b280130414088800902b5042e0ce82010336004c0ac40bb844602ea016c223017e07440c0802d021504a6068812880fb05e403e8214832b04fc1b74177843a055a085c22302ee063a028c10b05f6042c075832c8027004c028402d802600b201cc013007101f6009807c806f004c01b40038026000a0c3c01305bd00660e8838e8027098400c801302ce0d3a071c17501c504a60e9822e824705840ba815a80eb063c03a81868077087410b83968017088c0bb81f1025200ec094800b024506360b081cc82e303fc0e6406382ca08c202ac2d7050a018c166405180a201540014139836204e20b6c17102d9060611181f88263057c1224045828600ca020c04500820562096c0fb02ad046e16d80e505a503f601480c4805b00b40f840398072046c0c680fd0301041e0ca810680af03fc02b407382be04c200dc12d00e6006a09cc13703c1046617a82ff01d60cba03fc07f023104be16382b5012e0c7a085c0e705e5005600e8014802f05fc00b8058802b059400a40e382c2085206bc17502c2089205ec161005502ee0e881ea8143028405cc0bb06fa02e41c140bb817602f41c440bf81ae039405f40d784be03ac12940bf84be039c12840a187020e1c05f838a8113086c10f812e810f035c02480dc807b0e940c3402d83d604e401e4007800e00b2038c1d70141015e0bd815a80230044044400f81c6015c007810a80bf05d4111820280af038c0388056806b0e6c14b403382fa014c0db401783b201da009c01304e1005608181108027004c0ae8246802709e41058259049e034c12381ef0466099413c80350066006400b80150026017c043817d02b208940ff820104ea08440dc8276848f020c13c41a7839e049e081824680bb05ec02e4125824e087409240a1814206ea01cc1a7023603f2016c0390059098613180e504c1058e029816285f30be418142f381ca0bca181c33101d60c0a17ac0e701ca0bd217cc0e701ca0be21cbc081031d0d6600e81670221064e1cb835880df05741c6405d83a203fc091405b80b60174037413381fe0e52083c1070355009e0998026829305240c943a9839e06ea0f9c21303e605320c0c0a3035905a60c08168872b05f4029816502b507560ea8394874f06540d543a5843a07aa0ccc0470475046e0cc809d023506de0b28158821f08ec1c6804702ba0562057c059036e02bc08743a380ce047a0fcc177030d037e0fc80de874303cc0e6439f82be0ba20a4c14901b90e760af83168393025c032414b839206a40a5822c82a30d4c07080dd0346054207bc09701ed030e01480c2847b00a408f4021809a00820a8c1f902a102c600e80b0804300840a84197809a065a098c13d047903c60788131004d0e6e0af829c8733060403b439782be0d921cac101048d0bb6104821302be0bb2103c13d040d0e4e0ed80768723057c0414351809a08ea0a7c04d029d09a602680dc849301340704237803a017a097c0d103e100860fc80dc802300440104023825e008a110c01d0219080e0b0818683fb070c0e0837a81ef03dc116402b82ea0562005c00b005507be134815f04e1022611b80a480430084044802e83db073c12341c9812e03820ddc195023506de0dd81fd036d01de1048220801b01dc006408d8402080c046405983da085c0f74045808a0162089c1130391091e0ca81a681fb03f4083800282c7058c113424380160092107c13b03f5064e107819303f508f607b814c8477034c06e4233808e037201ec03d00ea00da116c191034901de017822c808701dc021805883bb00a4090418383060774110423182860d42114c0970185089e0b8814302b10896081815a842b088c0c7420782be053a0e6c01d022106a61048212832f053c0f98212831b06640cb800282db050c0b640838416084a03ec08300fa00da0c4c191039904660c68219031101060208058821708cc0d440ef81de042a032c0d301b5008e0118118803f007c0324057801e015a00dc2470035081611d8242805f09240174001845200020d4c227000100be1128000804b0094017402d804a00b208dc2050351009e013811a82b3081c0ac416f842a05ba0b6c21502d9016600a80588057009401541a7840a069a0d6c205035906ae10281aa82b7081c0ad4157840e055a045c017011508be11181f082170064085418580ea0612052c0110149071e124823c806308c40184119838e046200dc22f00610036006801a869b0dc408b834c81ab035406e4211837e084211cc039004a001c0154235849208d2115c22b04710d5e0c881c886ab04d40c24353841208421a8c20701fe05ec0ab434f803a043a122c13d02990476013813101e204720dec245069e06f40e18354869f0d5c0df8352848b0d441a781c1069908ce1228232871f05dc0954169822e05a20e5c11703950da608b816a86bf0d7c0af8368871b083410942df828a051c00141f5842607d406d40a982ca0b7a045c08b0151) (ReplayFast.packedGroup 6 0x140128001001a0044035400d80a20d64079834f003a075403881af00420034008c051069e042405f8065011e06ec10b821d031e01d40428036801b002c12a825706220c141598029047a077408a81e703d203140608087012a024405a8011001a0dfc09c8384801f0144000835901e6003c1c68026801f00ac0d7805c800f00ac038805103aa067c0d7800100160714120835901e6001c14d83910541001e0438021062609b41b0826f068e0afc11d8065047a012c0488115005d00160518106800301440008015000a003c0e182ee800b0004028801500a2000400781c300ae003c0e182a3000a05740288001001e070c18f834b06ea08ec023822706da073408b836501e604fc08f806702d5001602a800e800306a4034800f038607040288001000a0134106821302ba0dcc08081cc800b000402881d50025000600781c100020c84069835b04d20a92000c013001e07040288071009a034c1c6815d000e00d41ae8267052e09ac1a282bd0052019411d808f000a024402483a701e6007411e81dd022a07a400080c1001a08ac05a80b9014a02b41bf403584d200d200dc01b0615009e14482450515003e028800f00c6040c01f800b004e014201fc00f00c60144005805e804f02a40e6400f80160bc4007800b00b1003e0288013004e004c036807700160e340ae80d3041a08ec0238065044e026404981a103f60654023803f044e034c10681af00160dac1a4827306c6045c0a0818906ae003c065801080ef002c191406d80160dda02bc057063d017e081805f064501ae144815f051501761c6805d01060c22034c39f05c9018e005832300c30d7c1c6405f871a034c0ae813701b50136185828d009a081c18a405d827a013406f80f3040e023c1d3831880af0e340ae819900ad01661bc81bf06ed01560e18144807b0e7418640138016004c0d4403181ba035406982f6805b0d0c07383288057002c0d4801900460c4c0e1830c804701740e1801f81ce0ce200cc15f0032070c19f80e70635006619e80e7062d004e1af81c30325002e01180190016074c02880bf01a202240f8801f0432004a013c16502e1008e00580d100b2074c0f8821900a2006405f80230027027c04d818702ca004c0ac4023816206c40c0401382ca04b4009401f8162022c063401b82be0c5200cc00b025206a417a80ba802f02741ad400b8016046401e80508017002c08c8051017e06a40ae807d03be0424057400b80a2002c0ea81ed01e60ea404781af03ca067c0e2823f0482071c00b811b0032006c07582828037014400581a703aa07b407983a9011e06bc0f2819f038a08fc12081c7002e046c00c820d039e051c07382ae80330b04140824d04960ab40148121047a03f40618117022a008c064801b00ed005e028800b0752023c0d3801700ca0a241c8828a802f014400583a9011e07540d381cf00ca023c00b822f019a092415980fd0609005e124830a8017005c005828501ce0a02005c0510016006400b801f041a084c0ae802b01c6017c0ba802d00f6011c0c6806901f60554030802702de039c02a402b81d60b4200fc2c1055a00a40d4815d058e038c036802c802f005c00c801f01a60144015838d01ba011c0ae802d054500ae0e48062803f005c00c8051051e0a4413d8097045a0384079804702460a3200bc0170032034c028801f071a03740ae8047005600b6113822301c6017c0ba8075017a06141aa81ff0402056a015c0e70681007e0e480d3041a0e3406e815d008e036c0d081fb027600ac07382ba802f006400581af03ca014400b81c5060e0adc193825d04b60c0412082050412021c0148235005a03b4072806b019e03a400f8183006100b603d80e3063d005e00c8051005a0ac405580ed019a0ad400b805e815701ec07182b4805b014400c809701c2036c02381f7034a03cc09182f505fd006600c802d0586028607582ce805b006401682890532072413f402d803200b4186805d81ce0cd2016c019001606bc028805d00ca039c016405d810e0acc18282fd0622095c12a8097005208a406281f5019e08b405980b7019a057407c80f5000e0034008801d06fe02ac05040198016006402e81a902be01ce07382d480bb0b0416480730589006600c800b00ba0194005801900ba018c04b80e70529018e073827c80bb0a1c147829101ee09ea00cc351009a065c0af8151062d002e0288019001500b615c8097066900660e8817b01fe01740958239021a018c08e400b801600641c6815d005a044607380ba80330144159830d06220b0c04b8191035205741d081a480170064079800b03e605740af802d0539006608880188017006402883510236002c09280f3026208b4175412580de0732005c11b022203cc09882eb0342002c174411180a2049411c806f0221006600c812f05020a3c148814b04f504be00c812f01e6053408d822d059105360cb815d02be00b418a412f80a2049411c811102ba065c04182c48033006415b82ad04f6068c010401980320a0404b828e8033014409780f3003208e4104821302ba0442097c02102360b240c8800b025d04960e88125025605cc08e8220803303cc0d18019063d051e109814705c203f4066822f05c9051e0af82e905c608bc06680fc80db01ec023806c828b0e3418f40df809a037c0a7413d829a)) (q (ReplayFast.packedGroup 4 0xc8c0088005041a001c0058051001a00cc09d82f101a60ddc0fd81a101b50046028800501de0036003800b00c1001e005800d000e0c4c1c8831a800f002c0288005001a00441658053024603cc0034011800a002c0068051063600441c883128023014c06b400d80a2059c002808102f20034029800f846e010403c807e801b01440058005026a034c119800982f202040b382370086016c10d818e800b01440008009000a044c1ac80f3001a02840988072801b0b0c09882c48013001400481c30592039c16c4009800a002c16580e705b90016004800d03860704002800100a205d40058113031a07f4153832501e603fc11d810f037a04ec0a18371033a0e8c1b44009800201440028161001a070c08981750012063407f8181021203c400780bf00a205840ba810b0016043c0ff8187014e078c0da400f864e0c5c0ed8393073205fc0b6831c801b001402880010226002c0c680f3000e034c0058051022608240ba810f027601940fd81a10059001e104832b065206441168031008e036410780bc800b001400381c1001a0c3c0738336801b0704000805106b2066c0798020800f002c1048005000e00341a882ab0552034c0a48212801b001c005801e800f0144000835901e6002c189802105250016007815d000e00ac038805103aa) (q (ReplayFast.packedGroup 3 0x14407780048007000400381c300060c5c01e80828007000c000800703860c9c0288317000a04cc0b18033060e0c7409d81688007001c0e1831f0003000c0288005072a041405f8033030e08040ff80010266011400580070382070c1b980a7036a0764177837506960db403281cb011e02cc046400b800601440b08175000a014c040800e800700040058023071a00040058018800300340288001024e08740818002801b0034088838c8003014400680010022040c0be800380de000a008c0070382003400b838c801b01440028179000e02fc0b380810012011c0278039042e062c0bf823b0726046a003c00b000e) (ReplayFast.packedGroup 1 0x17c835300a20004001800502ce02fc004804f007600e2000c0070002006c0d440078006))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9415 : (runProg 5 (evenMask 217) (s9415,get4 s9415 0) p9415).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  intro h8 h28 h30 h31 h36 h46 h48 h54 h58 h61 h63 h64 h76 h84 h87 h92 h93 h104 h107 h116 h117 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u91 := (R u92 (R u84 (R u76 Z1428 76) 84) 92)
  have u90 := (R u92 (R u84 (R u76 Z1434 76) 84) 92)
  have u96 := (R u92 (R u84 (R u76 Z1437 76) 84) 92)
  have u124 := (R u92 (R u84 (R u76 Z1440 76) 84) 92)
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
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s9415 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R u121 Z2961 121),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z797 76),(R (R Z4937 u90 90) u91 91),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1750,(R (R Z5437 u91 91) u96 96),Z1750,Z1750⟩,⟨(R u63 Z2413 63),Z6719,(R u63 Z2413 63),(R u63 Z2413 63)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z903 84),(R Z5026 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R Z5489 u48 48) u91 91),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,Z2564⟩,⟨⟨(R u65 Z415 65),Z3794,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5316 u90 90) u91 91),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2100 57),(R (R Z5632 u48 48) u96 96),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z2671⟩,⟨⟨Z599,(R (R Z4374 u36 36) u93 93),Z599,Z599⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5363 u90 90),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2279,(R Z5783 u117 117),Z2279,Z2279⟩,(R (R Z2874 u87 87) u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u63 (R u57 Z3019 57) 63),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z823 1),(R Z4956 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1797,(R (R Z5464 u91 91) u107 107),Z1797,Z1797⟩,⟨(R Z2502 u104 104),Z6795,(R Z2502 u104 104),(R Z2502 u104 104)⟩⟩,⟨⟨Z267,Z3325,Z267,Z267⟩,⟨(R (R Z969 u87 87) u91 91),Z5048,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R Z1974 u104 104),(R Z5496 u91 91),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R Z2608 u116 116)⟩,⟨⟨Z446,Z3868,Z446,Z446⟩,⟨(R u7 Z1132 7),(R (R Z5321 u90 90) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2140,(R Z5722 u107 107),Z2140,Z2140⟩,(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z4562 u48 48),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u63 (R u31 Z1563 31) 63),(R (R (R Z5383 u48 48) u90 90) u107 107),(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z5799 u48 48) u107 107),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z2897⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z869,(R (R Z4962 u91 91) u117 117),Z869,Z869⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z5469 u91 91) u117 117),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R u57 Z2512 57)⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z3390,(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5209 u91 91) u96 96),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u71 Z2016 71),(R (R (R Z5519 u93 93) u96 96) u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2658⟩,⟨⟨(R u76 Z470 76),(R (R Z4316 u91 91) u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u84 Z1221 84),(R (R (R Z5333 u48 48) u90 90) u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z5741 u124 124),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,(R u126 Z2812 126)⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R (R Z4594 u48 48) u107 107),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R u65 Z1698 65),(R (R Z5400 u48 48) u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2380 126),Z5823,(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u126 Z3202 126),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z884,Z5015,Z884,Z884⟩,⟨Z1897,(R (R Z5476 u91 91) u107 107),Z1897,Z1897⟩,(R u121 Z2542 121)⟩,⟨⟨(R u71 Z361 71),Z3505,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1077,(R Z5237 u96 96),Z1077,Z1077⟩,⟨(R u71 Z2023 71),(R Z5614 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z2663 u116 116)⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z4342 u48 48) u91 91),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1296,(R (R Z5346 u90 90) u96 96),Z1296,Z1296⟩,⟨Z2185,(R Z5768 u48 48),Z2185,Z2185⟩,Z2825⟩,⟨⟨(R u71 Z749 71),(R (R Z4666 u48 48) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1731,(R (R (R Z5429 u91 91) u93 93) u124 124),Z1731,Z1731⟩,⟨(R u126 Z2390 126),(R Z5844 u48 48),(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R u121 Z2963 121),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z799,(R (R Z4938 u90 90) u93 93),Z799,Z799⟩,⟨Z1752,(R (R (R Z5441 u91 91) u96 96) u124 124),Z1752,Z1752⟩,⟨(R u63 Z2415 63),Z6720,(R u63 Z2415 63),(R u63 Z2415 63)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u126 Z3304 126),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z906 84),(R Z5036 u48 48),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1971 u104 104),(R (R Z5491 u48 48) u91 91),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2576⟩,⟨⟨(R u65 Z424 65),Z3800,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5317 u90 90) u91 91),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2115 121),(R Z5640 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z2677⟩,⟨⟨Z609,(R (R Z4422 u36 36) u96 96),Z609,Z609⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R Z5364 u90 90) u107 107),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u76 Z2281 76),(R Z5793 u107 107),(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R (R (R Z2875 u87 87) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u57 Z3021 57),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z849 65),(R (R Z4957 u91 91) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1817 u107 107),(R (R Z5466 u48 48) u91 91),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2503,Z6818,Z2503,Z2503⟩⟩,⟨⟨Z294,Z3326,Z294,Z294⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z5051 u117 117),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R Z1976 u104 104),(R (R Z5503 u91 91) u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R Z2610 u116 116)⟩,⟨⟨Z457,(R (R Z4253 u90 90) u91 91),Z457,Z457⟩,⟨(R u7 Z1145 7),(R (R Z5324 u90 90) u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2151,(R Z5732 u48 48),Z2151,Z2151⟩,(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z4563 u48 48),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R (R Z5384 u90 90) u107 107),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z5811 u107 107) u117 117),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z873,(R Z4963 u91 91),Z873,Z873⟩,⟨Z1871,(R Z5470 u91 91),Z1871,Z1871⟩,(R u57 Z2518 57)⟩,⟨⟨(R u71 Z319 71),Z3427,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1023,(R Z5212 u91 91),Z1023,Z1023⟩,⟨(R u71 Z2018 71),(R (R Z5610 u48 48) u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z2660 u116 116)⟩,⟨⟨(R u76 Z479 76),(R (R Z4320 u91 91) u96 96),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1239 57),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z5744,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z4611 u107 107),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1712,(R (R (R Z5419 u36 36) u91 91) u93 93),Z1712,Z1712⟩,⟨(R u126 Z2382 126),(R Z5838 u48 48),(R u126 Z2382 126),(R u126 Z2382 126)⟩,(R u57 Z2940 57)⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R u126 Z3203 126),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u84 Z891 84),Z5018,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1920 u117 117),(R (R Z5478 u91 91) u107 107),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 Z2547 121)⟩,⟨⟨(R u71 Z363 71),Z3613,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1079,(R (R Z5240 u48 48) u96 96),Z1079,Z1079⟩,⟨Z2083,(R (R (R Z5618 u48 48) u96 96) u107 107),Z2083,Z2083⟩,(R Z2664 u116 116)⟩,⟨⟨(R u92 (R u76 Z575 76) 92),(R Z4345 u91 91),(R u92 (R u76 Z575 76) 92),(R u92 (R u76 Z575 76) 92)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R Z5348 u90 90) u96 96) u117 117),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2188,(R Z5769 u48 48),Z2188,Z2188⟩,(R u63 Z2827 63)⟩,⟨⟨Z758,(R Z4922 u91 91),Z758,Z758⟩,⟨Z1740,(R (R (R Z5431 u36 36) u91 91) u96 96),Z1740,Z1740⟩,⟨(R u126 Z2391 126),(R Z5853 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u126 (R u121 Z2996 121) 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u76 Z802 76),(R (R Z4939 u90 90) u96 96),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1753,(R Z5454 u91 91),Z1753,Z1753⟩,⟨(R (R Z2453 u107 107) u127 127),Z6730,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3319,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z940 u20 20),(R Z5037 u48 48),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1972 u104 104),(R Z5494 u91 91),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨⟨(R u65 Z428 65),Z3823,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z5318 u90 90) u91 91) u107 107),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2117 121),(R Z5710 u48 48),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z2689 u20 20) u36 36)⟩,⟨⟨Z625,(R (R Z4486 u36 36) u48 48),Z625,Z625⟩,⟨(R u63 (R u31 Z1557 31) 63),(R (R Z5375 u48 48) u90 90),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R u76 Z2283 76),(R (R Z5796 u48 48) u107 107),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z2878⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z3022 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z859,(R (R Z4959 u48 48) u91 91),Z859,Z859⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5467 u91 91),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R Z2505 u104 104)⟩,⟨⟨Z296,Z3352,Z296,Z296⟩,⟨(R u92 (R u84 Z1001 84) 92),(R (R Z5193 u90 90) u91 91),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u7 Z1986 7),(R (R (R Z5509 u36 36) u93 93) u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z2612 u116 116)⟩,⟨⟨Z459,(R (R Z4255 u90 90) u91 91),Z459,Z459⟩,⟨Z1182,(R (R (R Z5327 u90 90) u93 93) u96 96),Z1182,Z1182⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z5738,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4577,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z5387 u90 90) u107 107),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2342,(R Z5817 u48 48),Z2342,Z2342⟩,(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u126 (R u121 Z3156 121) 126),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z881,(R Z4985 u96 96),Z881,Z881⟩,⟨Z1877,(R (R (R Z5474 u48 48) u91 91) u107 107),Z1877,Z1877⟩,(R u121 Z2535 121)⟩,⟨⟨(R u71 Z327 71),Z3443,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1027,(R (R Z5215 u48 48) u91 91),Z1027,Z1027⟩,⟨(R u71 Z2021 71),(R Z5611 u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z2661 u116 116)⟩,⟨⟨(R u76 Z481 76),(R Z4329 u91 91),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 Z1242 57),(R (R (R Z5343 u90 90) u96 96) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2171,(R Z5745 u124 124),Z2171,Z2171⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 Z740 71),(R Z4650 u48 48),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1718,(R (R (R Z5424 u48 48) u91 91) u93 93),Z1718,Z1718⟩,⟨(R u126 Z2386 126),(R (R Z5839 u48 48) u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R u57 Z2941 57)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R u126 Z3207 126),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z894 84),(R (R Z5022 u48 48) u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1923 u117 117),(R Z5482 u91 91),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u121 Z2548 121)⟩,⟨⟨(R u71 Z368 71),Z3663,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1082,(R Z5270 u48 48),Z1082,Z1082⟩,⟨(R u57 Z2086 57),(R (R Z5619 u96 96) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2667⟩,⟨⟨(R u92 (R u76 Z578 76) 92),(R Z4347 u91 91),(R u92 (R u76 Z578 76) 92),(R u92 (R u76 Z578 76) 92)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5349 u90 90) u96 96),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2242,(R (R Z5770 u48 48) u117 117),Z2242,Z2242⟩,(R u63 Z2839 63)⟩,⟨⟨Z788,(R Z4924 u96 96),Z788,Z788⟩,⟨Z1741,(R (R Z5433 u91 91) u96 96),Z1741,Z1741⟩,⟨(R u126 Z2393 126),Z6717,(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R u126 (R u121 Z2997 121) 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z808 u96 96),(R Z4955 u91 91),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1754,(R Z5458 u91 91),Z1754,Z1754⟩,⟨(R Z2501 u104 104),Z6794,(R Z2501 u104 104),(R Z2501 u104 104)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3323,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z947 84),Z5042,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1973 u104 104),(R (R Z5495 u91 91) u117 117),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R Z2607 u116 116)⟩,⟨⟨Z440,Z3866,Z440,Z440⟩,⟨Z1124,(R (R (R Z5320 u48 48) u90 90) u91 91),Z1124,Z1124⟩,⟨(R u121 Z2119 121),Z5714,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z2735⟩,⟨⟨Z657,(R Z4561 u48 48),Z657,Z657⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z5379 u90 90),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R u76 Z2286 76),(R (R Z5797 u48 48) u107 107),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z2884⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z3033 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z864,(R Z4960 u91 91),Z864,Z864⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5468 u91 91),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R Z2506 u104 104)⟩,⟨⟨Z298,Z3382,Z298,Z298⟩,⟨(R u84 Z1002 84),(R (R Z5195 u90 90) u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1993 7),(R (R (R Z5514 u48 48) u93 93) u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2613⟩,⟨⟨(R u76 Z467 76),(R (R Z4286 u48 48) u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1184,(R (R Z5330 u90 90) u93 93),Z1184,Z1184⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z5740,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R u126 Z2809 126)⟩,⟨⟨Z701,Z4579,Z701,Z701⟩,⟨(R u65 Z1689 65),(R (R Z5397 u48 48) u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2346,(R Z5820 u48 48),Z2346,Z2346⟩,(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u126 Z3201 126),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z882,(R Z5014 u48 48),Z882,Z882⟩,⟨Z1879,(R (R Z5475 u91 91) u107 107),Z1879,Z1879⟩,(R u121 Z2541 121)⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z3500,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1030,(R Z5216 u91 91),Z1030,Z1030⟩,⟨(R u71 Z2022 71),(R Z5612 u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z2662 u116 116)⟩,⟨⟨(R Z515 u12 12),(R Z4331 u91 91),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u57 Z1245 57),(R (R Z5344 u90 90) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2183,(R Z5750 u124 124),Z2183,Z2183⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z742 71),(R Z4654 u48 48),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1729,(R (R Z5428 u91 91) u93 93),Z1729,Z1729⟩,⟨(R u126 Z2388 126),(R Z5840 u48 48),(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R u57 Z2946 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R u126 Z3208 126),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z902 84),(R Z5024 u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z5488 u48 48) u91 91),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z2560⟩,⟨⟨(R u1 Z396 1),Z3793,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1088,Z5274,Z1088,Z1088⟩,⟨(R u57 Z2095 57),(R (R Z5622 u96 96) u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2668⟩,⟨⟨(R u76 Z594 76),(R (R Z4372 u93 93) u96 96),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z5360 u36 36) u90 90),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2245,(R Z5771 u48 48),Z2245,Z2245⟩,Z2857⟩,⟨⟨(R u76 Z791 76),Z4927,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1749,(R (R (R Z5436 u48 48) u91 91) u96 96),Z1749,Z1749⟩,⟨Z2401,Z6718,Z2401,Z2401⟩,(R u121 Z2956 121)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9415 ok9415)
