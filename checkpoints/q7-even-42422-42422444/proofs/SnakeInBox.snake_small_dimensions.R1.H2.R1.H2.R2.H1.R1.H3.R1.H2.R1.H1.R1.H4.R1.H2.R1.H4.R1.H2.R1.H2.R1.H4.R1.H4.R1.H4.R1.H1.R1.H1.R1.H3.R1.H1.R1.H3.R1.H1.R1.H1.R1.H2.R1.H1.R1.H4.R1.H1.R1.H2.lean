import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s23766 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125355869110316) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 1130511268676403222) (lf 1335331) (lf 1335331)) (lf 5302214727) (lf 2105589)) (node (node (lf 112710479093893) (lf 9150593965840568942644) (lf 112710479093893) (lf 112710479093893)) (node (lf 95669055742114) (lf 134704671424600) (lf 95669055742114) (lf 95669055742114)) (lf 1777877) (lf 3277089)) (node (node (lf 7822122132367603810436) (lf 9150539925943575281722) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1098979476296204436) (lf 7010483400919983849484) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 17248821409) (lf 15033171979)) (node (node (lf 981886983818403986) (lf 9150666044325327929434) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11953868503918561476612) (lf 8781505956480817807402) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 131957436235950) (lf 954846691000483864))) (node (node (node (lf 1597575) (lf 8486484153190006341676) (lf 1597575) (lf 1597575)) (node (lf 29140078338083) (lf 1130525562596212762) (lf 29140078338083) (lf 29140078338083)) (lf 16175079631) (lf 17249018081)) (node (node (lf 1433759) (lf 131953878499386) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 138003608223814) (lf 3154468903) (lf 3154468903)) (lf 52232909840411) (lf 3162439)) (node (node (lf 18143619768341) (lf 1008911876761583680) (lf 18143619768341) (lf 18143619768341)) (node (lf 34088820293658) (lf 855785094202769428) (lf 34088820293658) (lf 34088820293658)) (lf 55531914428452) (lf 1008926172358901850)) (node (node (lf 990879889489084564) (lf 1130488177992351752) (lf 990879889489084564) (lf 990879889489084564)) (lf 125908377182341) (lf 974899) (lf 8855473066865280729112))) (node (node (node (lf 10000343173) (lf 123157382692916) (lf 10000343173) (lf 10000343173)) (node (lf 125905692565637) (lf 134702523777060) (lf 125905692565637) (lf 125905692565637)) (lf 1744981) (lf 3227913)) (node (node (lf 14161191059) (lf 119860995244116) (lf 14161191059) (lf 14161191059)) (node (lf 1433773) (lf 5903633718300100444168) (lf 1433773) (lf 1433773)) (lf 14832853197) (lf 702645113813434392)) (node (node (lf 119307817394327) (lf 9150611993433217990732) (lf 119307817394327) (lf 119307817394327)) (node (lf 106115691405471) (lf 828753601236353050) (lf 106115691405471) (lf 106115691405471)) (lf 135805726941351) (lf 9150287705672744402968)) (node (node (lf 10805829783) (lf 1130494775330652172) (lf 10805829783) (lf 10805829783)) (lf 58829979639883) (lf 2056371) (lf 125354795368476))) (node (node (node (lf 9739988966106397196292) (lf 8855355988668131672116) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1515685) (lf 1130514568285077542) (lf 1515685) (lf 1515685)) (lf 135254830153938) (lf 3195157)) (node (node (lf 99516071190675) (lf 131956428636256) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170899) (lf 5534689831825006821388) (lf 12148170899) (lf 12148170899)) (lf 14967070879) (lf 810742499986800684)) (node (node (lf 50031738740763) (lf 8855473099850629562452) (lf 50031738740763) (lf 50031738740763)) (node (lf 17248559289) (lf 972878685588357156) (lf 17248559289) (lf 17248559289)) (lf 60480320782378) (lf 123155503644696)) (node (node (lf 87045020344130017658339344) (lf 134702523645972) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 42336164282380) (lf 2039929) (lf 1035913683316555804)))) (node (node (node (node (lf 286731) (lf 136350985551916) (lf 286731) (lf 286731)) (node (lf 3422904355) (lf 1130514567211335702) (lf 3422904355) (lf 3422904355)) (lf 7449731143) (lf 2007261)) (node (node (lf 112161729912964) (lf 8855473082258443518004) (lf 112161729912964) (lf 112161729912964)) (node (lf 1417261) (lf 138004682702958) (lf 1417261) (lf 1417261)) (lf 16711950553) (lf 3227943)) (node (node (lf 7822230220957885309060) (lf 9150566947541339553850) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16711622837) (lf 7231979437793722482700) (lf 16711622837) (lf 16711622837)) (lf 7181475939) (lf 16644104312)) (node (node (lf 18143888236557) (lf 9150621011627589025888) (lf 18143888236557) (lf 18143888236557)) (node (lf 14295802051) (lf 1071961177267748926) (lf 14295802051) (lf 14295802051)) (lf 1974385) (lf 8412697165899917639704))) (node (node (node (lf 873787397950718084) (lf 9150593961442522431532) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11611185315) (lf 1130494776672829472) (lf 11611185315) (lf 11611185315)) (lf 1974497) (lf 17248821441)) (node (node (lf 1140957193) (lf 123158187999296) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 138002266128458) (lf 7449468967) (lf 7449468967)) (lf 51683154018330) (lf 3293511)) (node (node (lf 48930482233367) (lf 1080969471202246720) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015911211163) (lf 828753600967917590) (lf 105015911211163) (lf 105015911211163)) (lf 1099008066820260004) (lf 123154362876000)) (node (node (lf 1302559) (lf 138001058430984) (lf 1302559) (lf 1302559)) (lf 1468229558381068294) (lf 64877763379250) (lf 94568469331996))) (node (node (node (lf 11074183301) (lf 131953475846196) (lf 11074183301) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 1130514568150859812) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 46734747664404) (lf 3178765)) (node (node (lf 14161240211) (lf 14227947604) (lf 14161240211) (lf 14161240211)) (node (lf 16174817455) (lf 675614717875765256) (lf 16174817455) (lf 16174817455)) (lf 15101304989) (lf 864774700399067160)) (node (node (lf 101715631349909) (lf 9150666036628746534988) (lf 101715631349909) (lf 101715631349909)) (node (lf 864796144299262110) (lf 747685506053357600) (lf 864796144299262110) (lf 864796144299262110)) (lf 135255434215590) (lf 8264916047727113371672)) (node (node (lf 12819095707) (lf 1130511268005314572) (lf 12819095707) (lf 12819095707)) (lf 99740291233317385788735498) (lf 9224480056518695862450) (lf 136349911810076))) (node (node (node (lf 1122437) (lf 8486457135990288580660) (lf 1122437) (lf 1122437)) (node (lf 101166211170440) (lf 138001058709546) (lf 101166211170440) (lf 101166211170440)) (lf 135254830153878) (lf 3211543)) (node (node (lf 117110136283283) (lf 131956697071716) (lf 117110136283283) (lf 117110136283283)) (node (lf 29140480991253) (lf 6124985642184786214924) (lf 29140480991253) (lf 29140480991253)) (lf 6510329944) (lf 12080701492)) (node (node (lf 85232590957989897477251082) (lf 9150666041026793046100) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4765294659) (lf 855785095410728998) (lf 4765294659) (lf 4765294659)) (lf 16175177901) (lf 131951596797976)) (node (node (lf 123705863954589) (lf 1130525562193559572) (lf 123705863954589) (lf 123705863954589)) (lf 13758980237) (lf 8121139288) (lf 9150666010240467468316)))) (node (node (node (node (lf 548899) (lf 9150449846254446313516) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 1130493676758532122) (lf 15235063971) (lf 15235063971)) (lf 1958095) (lf 7986864191)) (node (node (lf 385041) (lf 9150666023434607001652) (lf 385041) (lf 385041)) (node (lf 3020193804) (lf 1130525565012131902) (lf 3020193804) (lf 3020193804)) (lf 16711884953) (lf 3195179)) (node (node (lf 1252013892092182534) (lf 9150666026733141884986) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 136902151184537) (lf 828744804740546580) (lf 136902151184537) (lf 136902151184537)) (lf 15369789603) (lf 1116998269764829248)) (node (node (lf 88521223397525) (lf 1035953265735155812) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377182403) (lf 1071967774337515594) (lf 125908377182403) (lf 125908377182403)) (lf 925800) (lf 1008889886529028120))) (node (node (node (lf 4630585349) (lf 9150620983040286703660) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436579) (lf 1130511269347491872) (lf 125906229436579) (lf 125906229436579)) (lf 14698586323) (lf 3195139)) (node (node (lf 1543675923) (lf 131954281152576) (lf 1543675923) (lf 1543675923)) (node (lf 1564847) (lf 1130534363252768862) (lf 1564847) (lf 1564847)) (lf 122610245001371) (lf 3227993)) (node (node (lf 48929945329673) (lf 954875278302806092) (lf 48929945329673) (lf 48929945329673)) (node (lf 1126004372998013082) (lf 101165136658454) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1892455) (lf 1117018060974129252)) (node (node (lf 6375612447) (lf 1130525561388253192) (lf 6375612447) (lf 6375612447)) (lf 1613961) (lf 2007251) (lf 8412526031313100505116))) (node (node (node (lf 188423) (lf 8043645206227906461748) (lf 188423) (lf 188423)) (node (lf 15503515811) (lf 1130534359360454692) (lf 15503515811) (lf 15503515811)) (lf 121510330671253) (lf 3293453)) (node (node (lf 29139004497941) (lf 125358956118106) (lf 29139004497941) (lf 29139004497941)) (node (lf 1974465) (lf 7969741112153366380552) (lf 1974465) (lf 1974465)) (lf 1826911) (lf 1026904286984699928)) (node (node (lf 7969822186296669536392) (lf 8412724220483030745172) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 532542) (lf 909828290536620064) (lf 532542) (lf 532542)) (lf 66527500755045) (lf 98966247473176)) (node (node (lf 14966841503) (lf 1130534357749841932) (lf 14966841503) (lf 14966841503)) (lf 113263389532354) (lf 2007221) (lf 9150503880653881835548))) (node (node (node (lf 352267) (lf 8265123228703135580212) (lf 352267) (lf 352267)) (node (lf 90067113590792198824411146) (lf 1130514568553513002) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 53332287332377) (lf 3162395)) (node (node (lf 99516071190661) (lf 136354877866086) (lf 99516071190661) (lf 99516071190661)) (node (lf 3557064724) (lf 7231790286609372577804) (lf 3557064724) (lf 3557064724)) (lf 15101321437) (lf 1080962875676033076)) (node (node (lf 102814874558611) (lf 8486529214475047567450) (lf 102814874558611) (lf 102814874558611)) (node (lf 6644392003) (lf 972878685722574886) (lf 6644392003) (lf 6644392003)) (lf 1080994217999302828) (lf 864774698452910104)) (node (node (lf 106113677893785) (lf 1130491477466808342) (lf 106113677893785) (lf 106113677893785)) (lf 15906480325) (lf 9445854497302812229816) (lf 8412526040109193527340)))) (node (node (node (node (lf 1335429) (lf 8265096202707324796972) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 1130507970409906202) (lf 12013887651) (lf 12013887651)) (lf 1695949) (lf 7919747134)) (node (node (lf 81605370723245044590002182) (lf 123157785346106) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11611185293) (lf 1130525565414785092) (lf 11611185293) (lf 11611185293)) (lf 14564368537) (lf 3178821)) (node (node (lf 10671562903) (lf 954868681233039424) (lf 10671562903) (lf 10671562903)) (node (lf 34638576115755) (lf 7010483405318030360596) (lf 34638576115755) (lf 34638576115755)) (lf 1876069) (lf 981901276059746388)) (node (node (lf 121506840682645) (lf 9150666050922397696102) (lf 121506840682645) (lf 121506840682645)) (node (lf 15369674949) (lf 909831583300108350) (lf 15369674949) (lf 15369674949)) (lf 1974509) (lf 1026904285038542872))) (node (node (node (lf 2483200005) (lf 105565196386356) (lf 2483200005) (lf 2483200005)) (node (lf 12148056197) (lf 1130534359092019232) (lf 12148056197) (lf 12148056197)) (lf 1728707) (lf 3318163)) (node (node (lf 5570256915) (lf 125358016593996) (lf 5570256915) (lf 5570256915)) (node (lf 16040452267) (lf 5534689829625983565832) (lf 16040452267) (lf 16040452267)) (lf 9224362949183415074970) (lf 3285391)) (node (node (lf 101715094462613) (lf 8855446073854818779212) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362592315) (lf 82470351978518) (lf 4362592315) (lf 4362592315)) (lf 57731273252903) (lf 1117024658043895920)) (node (node (lf 4228112407) (lf 1130485979237498892) (lf 4228112407) (lf 4228112407)) (lf 1663051) (lf 2023635) (lf 105563585773596))) (node (node (node (lf 1237127) (lf 7822338320538517733428) (lf 1237127) (lf 1237127)) (node (lf 12416508069) (lf 1103486373450989606) (lf 12416508069) (lf 12416508069)) (lf 9003002017000365523092) (lf 3244303)) (node (node (lf 46732801122309) (lf 136354072559706) (lf 46732801122309) (lf 46732801122309)) (node (lf 3557187619) (lf 101164197412872) (lf 3557187619) (lf 3557187619)) (lf 123710025195727) (lf 774704906874748956)) (node (node (lf 50029859676187) (lf 9150593983432754987092) (lf 50029859676187) (lf 50029859676187)) (node (lf 106115691389089) (lf 87967910117408) (lf 106115691389089) (lf 106115691389089)) (lf 61030076604459) (lf 102264782405656)) (node (node (lf 53328528777241) (lf 1103469879568367636) (lf 53328528777241) (lf 53328528777241)) (lf 1679437) (lf 974951) (lf 9150593952646429409308))) (node (node (node (lf 80999653353768227677749252) (lf 9150566944242804670516) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102816082665643) (lf 138001461477438) (lf 102816082665643) (lf 102816082665643)) (lf 1549291054346960920) (lf 3293467)) (node (node (lf 117108525670533) (lf 9150449853951027707962) (lf 117108525670533) (lf 117108525670533)) (node (lf 1098979476296319140) (lf 8191020978444014092300) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 15101321377) (lf 13690830859)) (node (node (lf 120409073868947) (lf 8855473103149164445786) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235375299) (lf 8781505954281794551846) (lf 15235375299) (lf 15235375299)) (lf 7449960551) (lf 9150503878454858579992)) (node (node (lf 1008894837821505688) (lf 134702523662358) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 121509793800333) (lf 2056379) (lf 112161729380396))))) (node (node (node (node (node (lf 286725) (lf 126455380754476) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 134700241305622) (lf 2617548835) (lf 2617548835)) (lf 6375989323) (lf 2105581)) (node (node (lf 112711552966797) (lf 8486529193584326639668) (lf 112711552966797) (lf 112711552966797)) (node (lf 102266259734699) (lf 138003608961118) (lf 102266259734699) (lf 102266259734699)) (lf 16711885013) (lf 3195173)) (node (node (lf 7822230220957885309074) (lf 8412697184591615311930) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526453) (lf 828753600296828940) (lf 12953526453) (lf 12953526453)) (lf 9445746397716005191840) (lf 15301927012)) (node (node (lf 981886983952621714) (lf 8486529217773582450784) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11953940561512599404548) (lf 909831590682116158) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 131957436039342) (lf 8855392002071987912728))) (node (node (node (lf 1335443) (lf 9150566939844758159404) (lf 1335443) (lf 1335443)) (node (lf 29140078338053) (lf 137999044902938) (lf 29140078338053) (lf 29140078338053)) (lf 1843405) (lf 17249018049)) (node (node (lf 1695903) (lf 136351925076026) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 16845176902) (lf 4228243499) (lf 4228243499)) (lf 50033349713947) (lf 3211591)) (node (node (lf 13745439023113) (lf 9150593972437638709312) (lf 13745439023113) (lf 13745439023113)) (node (lf 34088820228122) (lf 972878684514615316) (lf 34088820228122) (lf 34088820228122)) (lf 57181383196708) (lf 1035947770123173978)) (node (node (lf 990879889489084556) (lf 1130494775062216712) (lf 990879889489084556) (lf 990879889489084556)) (lf 8412670172895966150788) (lf 811091) (lf 1080947480969691160))) (node (node (node (lf 10000375941) (lf 125356405981236) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436549) (lf 138001058660388) (lf 125906229436549) (lf 125906229436549)) (lf 48933972254741) (lf 3260681)) (node (node (lf 10403111059) (lf 123159530176596) (lf 10403111059) (lf 10403111059)) (node (lf 16174669997) (lf 6124994647185017716744) (lf 16174669997) (lf 16174669997)) (lf 14832853149) (lf 774702707851493400)) (node (node (lf 101715094462601) (lf 8855473095452583051340) (lf 101715094462601) (lf 101715094462601)) (node (lf 864796144299262110) (lf 828752502127362080) (lf 864796144299262110) (lf 864796144299262110)) (lf 135255904018658) (lf 7527046284777389129752)) (node (node (lf 12819112095) (lf 1130496974353940492) (lf 12819112095) (lf 12819112095)) (lf 58829979607107) (lf 1859795) (lf 126454307012636))) (node (node (node (lf 1188959098322862084) (lf 9150503893848021368884) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1351817) (lf 1130525563401519142) (lf 1351817) (lf 1351817)) (lf 122060287918230) (lf 3227925)) (node (node (lf 117108257235091) (lf 136354475212896) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550824099) (lf 5682263784414951669772) (lf 12550824099) (lf 12550824099)) (lf 1008928926708908190) (lf 954857688062918700)) (node (node (lf 50031738707987) (lf 9150621005030519259220) (lf 50031738707987) (lf 50031738707987)) (node (lf 17248559265) (lf 7231979450987862016036) (lf 17248559265) (lf 17248559265)) (lf 58830449360938) (lf 125354526933016)) (node (node (lf 87046200935750735069642768) (lf 138001058529300) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 5167939596) (lf 66528440295513) (lf 8855473069064303984668)))) (node (node (node (node (lf 548875) (lf 9150422824656682041388) (lf 548875) (lf 548875)) (node (lf 6644129827) (lf 1130525562327777302) (lf 6644129827) (lf 6644129827)) (lf 7449862223) (lf 1941725)) (node (node (lf 112161730035853) (lf 9150620987438333214772) (lf 112161730035853) (lf 112161730035853)) (node (lf 24741897609229) (lf 1130511271360757822) (lf 24741897609229) (lf 24741897609229)) (lf 15101272217) (lf 3260711)) (node (node (lf 1237015) (lf 1035930175990972474) (lf 1237015) (lf 1237015)) (node (lf 136901614280857) (lf 855760899712466956) (lf 136901614280857) (lf 136901614280857)) (lf 7181492323) (lf 954868683179196480)) (node (node (lf 15944730714125) (lf 1080987063388291168) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369543875) (lf 130854232637510) (lf 15369543875) (lf 15369543875)) (lf 7584202856) (lf 981868288764755992))) (node (node (node (lf 872488965) (lf 1026915280154820652) (lf 872488965) (lf 872488965)) (node (lf 12148056227) (lf 1130496975696117792) (lf 12148056227) (lf 12148056227)) (lf 131956429406412) (lf 1157561459784024256)) (node (node (lf 2214731789) (lf 125357211287616) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 1130534361910591562) (lf 7449600047) (lf 7449600047)) (lf 50033282596890) (lf 3342663)) (node (node (lf 48929945346057) (lf 1116998268758081600) (lf 48929945346057) (lf 48929945346057)) (node (lf 102816351084699) (lf 747680006213517334) (lf 102816351084699) (lf 102816351084699)) (lf 1099004218327990436) (lf 1117015861950873696)) (node (node (lf 2214846491) (lf 1130507969201946632) (lf 2214846491) (lf 2214846491)) (lf 1468229558850871302) (lf 2023669) (lf 9150359765465805717532))) (node (node (node (lf 13221666949) (lf 136351522422836) (lf 13221666949) (lf 13221666949)) (node (lf 1324114368157466630) (lf 1130525563267301412) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 48384216432660) (lf 3195149)) (node (node (lf 7748434236364146507923) (lf 131955623329876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581229) (lf 828750301493461000) (lf 1581229) (lf 1581229)) (lf 14832804045) (lf 918817895927611416)) (node (node (lf 119309428072601) (lf 8265123246295321624660) (lf 119309428072601) (lf 119309428072601)) (node (lf 105565935485086) (lf 855785095008075808) (lf 105565935485086) (lf 105565935485086)) (lf 135255904018598) (lf 774702705905336344)) (node (node (lf 14966579355) (lf 137998105100300) (lf 14966579355) (lf 14966579355)) (lf 120410416455883) (lf 2040053) (lf 837755299711893532))) (node (node (node (lf 1253513) (lf 954862084163272756) (lf 1253513) (lf 1253513)) (node (lf 1400875) (lf 1130507971483648042) (lf 1400875) (lf 1400875)) (lf 135254830104726) (lf 3227927)) (node (node (lf 86321931657349) (lf 136354743648356) (lf 86321931657349) (lf 86321931657349)) (node (lf 3557179428) (lf 6272559594774731063308) (lf 3557179428) (lf 3557179428)) (lf 53332622901280) (lf 954862086109429812)) (node (node (lf 85232590957989897410068490) (lf 1008926170412744794) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033730115) (lf 882806693175001126) (lf 5033730115) (lf 5033730115)) (lf 15906676941) (lf 136349643374616)) (node (node (lf 106113677910169) (lf 1130534358286712852) (lf 106113677910169) (lf 106113677910169)) (lf 112713566560397) (lf 8121024600) (lf 98967589650476)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8265060173910305767468) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 1130494776270176282) (lf 11476983971) (lf 11476983971)) (lf 14966972619) (lf 7986733119)) (node (node (lf 647185) (lf 105565599039546) (lf 647185) (lf 647185)) (node (lf 11611234469) (lf 138001460822078) (lf 11611234469) (lf 11611234469)) (lf 15101272277) (lf 3309867)) (node (node (lf 1252017190694215686) (lf 9150503900445091135552) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 16711622809) (lf 7969669061156398088212) (lf 16711622809) (lf 16711622809)) (lf 15504007363) (lf 954875280248963148)) (node (node (lf 88521223397517) (lf 9150621013826612281444) (lf 88521223397517) (lf 88521223397517)) (node (lf 14295867589) (lf 1071975470918910040) (lf 14295867589) (lf 14295867589)) (lf 16175194349) (lf 8855446045267516456984))) (node (node (node (lf 1409392645) (lf 1080958476085968940) (lf 1409392645) (lf 1409392645)) (node (lf 12148121765) (lf 137999447277600) (lf 12148121765) (lf 12148121765)) (lf 14295916739) (lf 3252619)) (node (node (lf 1812111379) (lf 136352327729216) (lf 1812111379) (lf 1812111379)) (node (lf 1958063) (lf 134706147213416) (lf 1958063) (lf 1958063)) (lf 9224371956933029675210) (lf 3277145)) (node (node (lf 48930482233353) (lf 8855392030659290234956) (lf 48930482233353) (lf 48930482233353)) (node (lf 1126002723126591642) (lf 972878684648833046) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 61029942616135) (lf 1080990363466727526)) (node (node (lf 2080595991) (lf 1130534357481406472) (lf 2080595991) (lf 2080595991)) (lf 14564237449) (lf 2007219) (lf 8855247889082935050268))) (node (node (node (lf 319495) (lf 864790091615698996) (lf 319495) (lf 319495)) (node (lf 15503581351) (lf 1130496976098770982) (lf 15503581351) (lf 15503581351)) (lf 9003002018649834406084) (lf 3326221)) (node (node (lf 46731190542357) (lf 126458467762266) (lf 46731190542357) (lf 46731190542357)) (node (lf 131954281660588) (lf 855785093397463048) (lf 131954281660588) (lf 131954281660588)) (lf 6510338139) (lf 1035911486239457304)) (node (node (lf 7969822190145161576584) (lf 8486511196778003169364) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4362584096) (lf 972878685319921696) (lf 4362584096) (lf 4362584096)) (lf 66528037642343) (lf 7527082313574408159256)) (node (node (lf 8191210140627843104918) (lf 1103464382010146836) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 119860593524939) (lf 2023543) (lf 8043735265026314502172))) (node (node (node (lf 614411) (lf 8412697181293080428596) (lf 614411) (lf 614411)) (node (lf 90068884478223274941366282) (lf 1130525563669954602) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 66526426865689) (lf 3195163)) (node (node (lf 117108257235077) (lf 16107044970) (lf 117108257235077) (lf 117108257235077)) (node (lf 101716973740197) (lf 666609715362562060) (lf 101716973740197) (lf 101716973740197)) (lf 15101321433) (lf 1116991672695062580)) (node (node (lf 120407060603027) (lf 1026940568922259546) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624713411) (lf 999900283486847014) (lf 13624713411) (lf 13624713411)) (lf 1957999) (lf 8855301930079440338968)) (node (node (lf 123705863938201) (lf 1103473178237517846) (lf 123705863938201) (lf 123705863938201)) (lf 13758931085) (lf 1121531563521802424) (lf 8855247897879028072492)))) (node (node (node (node (lf 1597573) (lf 954857686116761644) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 1130511268944838682) (lf 15235113123) (lf 15235113123)) (lf 15101190349) (lf 7919616062)) (node (node (lf 1302663) (lf 125356808634426) (lf 1302663) (lf 1302663)) (node (lf 15906218125) (lf 1130534361507938372) (lf 15906218125) (lf 15906218125)) (lf 16711950553) (lf 3195205)) (node (node (lf 10671546515) (lf 8855392024062220468288) (lf 10671546515) (lf 10671546515)) (node (lf 34638576115739) (lf 7969714097152671875092) (lf 34638576115739) (lf 34638576115739)) (lf 57731139018789) (lf 1008922873824018516)) (node (node (lf 121506840682637) (lf 1117024657037197418) (lf 121506840682637) (lf 121506840682637)) (node (lf 14295801989) (lf 1071961172301365310) (lf 14295801989) (lf 14295801989)) (lf 2105585) (lf 8855464059666025971736))) (node (node (node (lf 4630683653) (lf 112162266251316) (lf 4630683653) (lf 4630683653)) (node (lf 15369412773) (lf 1103473179177041956) (lf 15369412773) (lf 15369412773)) (lf 1728659) (lf 3326211)) (node (node (lf 10134659219) (lf 126457528238156) (lf 10134659219) (lf 10134659219)) (node (lf 12819226791) (lf 5903624711100845686792) (lf 12819226791) (lf 12819226791)) (lf 9224371956382669815962) (lf 3252619)) (node (node (lf 119307280507029) (lf 9150593979034708475980) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362592303) (lf 1071939182068809750) (lf 4362592303) (lf 4362592303)) (lf 56631493189671) (lf 85772107743256)) (node (node (lf 6375596055) (lf 1130488178260787212) (lf 6375596055) (lf 6375596055)) (lf 50032947060803) (lf 2023603) (lf 112160655638556))) (node (node (node (lf 1368199) (lf 8265060178308352278580) (lf 1368199) (lf 1368199)) (node (lf 11208532105) (lf 1130507971215212582) (lf 11208532105) (lf 11208532105)) (lf 9003002018649834291348) (lf 3260687)) (node (node (lf 83417800140907063963435012) (lf 125359358771296) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959840787) (lf 8781505937789120135176) (lf 3959840787) (lf 3959840787)) (lf 123710025195679) (lf 810733703893778460)) (node (node (lf 32437539397651) (lf 8486529211176512684116) (lf 32437539397651) (lf 32437539397651)) (node (lf 141300197744825) (lf 972865487422292000) (lf 141300197744825) (lf 141300197744825)) (lf 58830516477995) (lf 105563317338136)) (node (node (lf 35736342732817) (lf 1130491477332590612) (lf 35736342732817) (lf 35736342732817)) (lf 42336231399437) (lf 16712130791) (lf 8486529180390187106332))) (node (node (node (lf 81000833945388945089052676) (lf 8486511179185817124916) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102815948431523) (lf 16443179078) (lf 102815948431523) (lf 102815948431523)) (lf 1549304248486494232) (lf 3178785)) (node (node (lf 117110136348821) (lf 8486421110491804434490) (lf 117110136348821) (lf 117110136348821)) (node (lf 1098979476296319124) (lf 666609717644263436) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 141302345490593) (lf 14228185172)) (node (node (lf 837756402579759250) (lf 9150621008329054142554) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1017928978064244931) (lf 101166479114282) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 132507192058063) (lf 8043735262827291246616)) (node (node (lf 1008911880453079196) (lf 138001058545686) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 130305886822541) (lf 2105595) (lf 116559775957036))))) (node (node (node (node (node (lf 548869) (lf 11543593004) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 137998776188950) (lf 2885984291) (lf 2885984291)) (lf 7449731147) (lf 2105565)) (node (node (lf 94568470126724) (lf 8855464075059188760628) (lf 94568470126724) (lf 94568470126724)) (node (lf 102266125508770) (lf 16443179112) (lf 102266125508770) (lf 102266125508770)) (lf 14564368537) (lf 3162407)) (node (node (lf 7822230218758660702340) (lf 8486484160886587736122) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115288703129) (lf 855785093665898508) (lf 106115288703129) (lf 106115288703129)) (lf 1859683) (lf 15436144742)) (node (node (lf 1286173) (lf 8855464099248444571744) (lf 1286173) (lf 1286173)) (node (lf 11953940565910645915652) (lf 972881985465417790) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1080995317645164718) (lf 9150539907251877609496))) (node (node (node (lf 1597587) (lf 8412724198492798189612) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 1130534358689366042) (lf 55528894341157) (lf 55528894341157)) (lf 1974477) (lf 17248952545)) (node (node (lf 1695919) (lf 116561118134336) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 138004682096710) (lf 7449468971) (lf 7449468971)) (lf 51683154083914) (lf 3227975)) (node (node (lf 48929945346069) (lf 1026926275271098432) (lf 48929945346069) (lf 48929945346069)) (node (lf 32438948806682) (lf 828750302432985110) (lf 32438948806682) (lf 32438948806682)) (lf 130307497435301) (lf 1117012563415990362)) (node (node (lf 990878240020267148) (lf 1130496974085505032) (lf 990878240020267148) (lf 990878240020267148)) (lf 1468216364241534982) (lf 811059) (lf 1116976278525526040))) (node (node (node (lf 11074117765) (lf 126455917625396) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 1130507971080994852) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 48384216547396) (lf 3293449)) (node (node (lf 12013723795) (lf 125358553464916) (lf 12013723795) (lf 12013723795)) (node (lf 1581231) (lf 828744803935240200) (lf 1581231) (lf 1581231)) (lf 15101305045) (lf 810731504870522904)) (node (node (lf 119307280507017) (lf 9150621000632472748108) (lf 119307280507017) (lf 119307280507017)) (node (lf 105565935583406) (lf 828753601639006240) (lf 105565935583406) (lf 105565935583406)) (lf 1108016365720846502) (lf 7822194189957278826520)) (node (node (lf 14966595743) (lf 138001058463756) (lf 14966595743) (lf 14966595743)) (lf 99739700883462732043010058) (lf 1859763) (lf 10469851164))) (node (node (node (lf 1188963496369373188) (lf 8043735278220454035508) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12416491657) (lf 137999850209318) (lf 12416491657) (lf 12416491657)) (lf 1108007568621060246) (lf 3326229)) (node (node (lf 99516339626131) (lf 126459138850916) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550824083) (lf 5903624713299868942348) (lf 12550824083) (lf 12550824083)) (lf 1843297) (lf 1035922481355735084)) (node (node (lf 85231410240267290920763402) (lf 1080980466318524500) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1153027620231119008) (lf 8781505953182282924068) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16175177957) (lf 126454038577176)) (node (node (lf 88521357631641) (lf 1130507970007253012) (lf 88521357631641) (lf 88521357631641)) (lf 13758980293) (lf 66528373178456) (lf 9150620974244193681436)))) (node (node (node (node (lf 286739) (lf 864785693569187884) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 1130534358420930582) (lf 11476967587) (lf 11476967587)) (lf 1695947) (lf 1153058959936815324)) (node (node (lf 918828892453707908) (lf 1080962874132480052) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3020242980) (lf 138001460543550) (lf 3020242980) (lf 3020242980)) (lf 2040025) (lf 3309863)) (node (node (lf 10256524826167014998022) (lf 8855473085556978401338) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953526425) (lf 8781505939988143390732) (lf 12953526425) (lf 12953526425)) (lf 15504023779) (lf 1035933476472012864)) (node (node (lf 18143888187405) (lf 1117015860944126048) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747289283) (lf 972888582535184458) (lf 117111747289283) (lf 117111747289283)) (lf 7584202856) (lf 8412724187497681911832))) (node (node (node (lf 1409359877) (lf 9150611975841031946284) (lf 1409359877) (lf 1409359877)) (node (lf 15369281699) (lf 138001058627616) (lf 15369281699) (lf 15369281699)) (lf 6107603027) (lf 3162371)) (node (node (lf 2214731785) (lf 126456722931776) (lf 2214731785) (lf 2214731785)) (node (lf 1433771) (lf 1130525566756962392) (lf 1433771) (lf 1433771)) (lf 122610379350171) (lf 3195211)) (node (node (lf 18143619751945) (lf 8265096220299510841420) (lf 18143619751945) (lf 18143619751945)) (node (lf 1126004372998078634) (lf 7969741119849947774998) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 9003074083391570215076) (lf 1035953267681312868)) (node (node (lf 2214846487) (lf 137997836664840) (lf 2214846487) (lf 2214846487)) (lf 12027736546106338197510) (lf 2056437) (lf 98966515908636))) (node (node (node (lf 1105927) (lf 8855274923874838855732) (lf 1105927) (lf 1105927)) (node (lf 1324114368627269638) (lf 134701181108260) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 117112149942421) (lf 3244301)) (node (node (lf 1220629) (lf 136353669906516) (lf 1220629) (lf 1220629)) (node (lf 1974445) (lf 7969714090555602108424) (lf 1974445) (lf 1974445)) (lf 14832803997) (lf 954846692946640920)) (node (node (lf 7969714099905612644488) (lf 8855419056655101018196) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015844126878) (lf 882806692772347936) (lf 105015844126878) (lf 105015844126878)) (lf 1108016365720846502) (lf 8855211858086892765208)) (node (node (lf 12819095703) (lf 1130514566540247052) (lf 12819095703) (lf 12819095703)) (lf 120410282221763) (lf 2007269) (lf 9150422815860589019164))) (node (node (node (lf 106507) (lf 8855392017465150701620) (lf 106507) (lf 106507)) (node (lf 32438747504683) (lf 1130511270018580522) (lf 32438747504683) (lf 32438747504683)) (lf 1777753) (lf 3277079)) (node (node (lf 99516339658901) (lf 15435907174) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557179412) (lf 828743704692031500) (lf 3557179412) (lf 3557179412)) (lf 6510329888) (lf 1008905281637974068)) (node (node (lf 102815008792731) (lf 8855446081551400173658) (lf 102815008792731) (lf 102815008792731)) (node (lf 5033746499) (lf 101166210400294) (lf 5033746499) (lf 5033746499)) (lf 15906676909) (lf 9150422813661565763608)) (node (node (lf 123705863954585) (lf 1130488178931875862) (lf 123705863954585) (lf 123705863954585)) (lf 121509793849485) (lf 1153058410315284696) (lf 8043591158634331406380)))) (node (node (node (node (lf 1106053) (lf 9150503889449974857772) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 1130496975293464602) (lf 12013854883) (lf 12013854883)) (lf 16040714443) (lf 7449862207)) (node (node (lf 647199) (lf 116560715481146) (lf 647199) (lf 647199)) (node (lf 11611234445) (lf 1103512763341062206) (lf 11611234445) (lf 11611234445)) (lf 123709622493337) (lf 3244351)) (node (node (lf 1252017190627065862) (lf 8043735284817523802176) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1116998273120764056) (lf 7010456383720266088468) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 15504007331) (lf 1008918475777507404)) (node (node (lf 86322065875085) (lf 9150666049822886068324) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369609413) (lf 130854232637544) (lf 15369609413) (lf 15369609413)) (lf 17248952559) (lf 9150593950447406153752))) (node (node (node (lf 2483134469) (lf 1116987273641803820) (lf 2483134469) (lf 2483134469)) (node (lf 11611185285) (lf 1130514567882424352) (lf 11611185285) (lf 11611185285)) (lf 14295916691) (lf 3260675)) (node (node (lf 1812127763) (lf 116561923440716) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 138004682096744) (lf 11745452199) (lf 11745452199)) (lf 9224371956933029675162) (lf 3211615)) (node (node (lf 88520954929301) (lf 9150539935839179931724) (lf 88520954929301) (lf 88520954929301)) (node (lf 1564735) (lf 101165136936982) (lf 1564735) (lf 1564735)) (lf 61029942616103) (lf 1117019160485757030)) (node (node (lf 4228112411) (lf 1103463281961631756) (lf 4228112411) (lf 4228112411)) (lf 1777801) (lf 2056439) (lf 9150395794262824747036))) (node (node (node (lf 581639) (lf 8855301945472603127860) (lf 581639) (lf 581639)) (node (lf 1035923583015338118) (lf 134702523793446) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 9003002018649834406036) (lf 3162383)) (node (node (lf 46732801155093) (lf 14630600794) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466419) (lf 101164197134344) (lf 1466419) (lf 1466419)) (lf 12913153249393756454942) (lf 1080947482513244184)) (node (node (lf 7969822190145161560200) (lf 1008922871877861460) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 532512) (lf 101165808025632) (lf 532512) (lf 532512)) (lf 66528037642341) (lf 8043591147639215128600)) (node (node (lf 1318945) (lf 1130485979774369812) (lf 1318945) (lf 1318945)) (lf 119860459299010) (lf 991351) (lf 8855392004271011168284))) (node (node (node (lf 1155085) (lf 8486484157588052852788) (lf 1155085) (lf 1155085)) (node (lf 90068884532267570048622602) (lf 1130534359763107882) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 66526963769369) (lf 3244315)) (node (node (lf 117110136316053) (lf 16643981418) (lf 117110136316053) (lf 117110136316053)) (node (lf 99517816152213) (lf 7453151215494289850380) (lf 99517816152213) (lf 99517816152213)) (lf 123710025179297) (lf 12483354682)) (node (node (lf 120409073885339) (lf 8855464095949909688410) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161584323) (lf 101166210678822) (lf 14161584323) (lf 14161584323)) (lf 7584211051) (lf 9150449835259330035736)) (node (node (lf 123708011454621) (lf 1130494776001740822) (lf 123708011454621) (lf 123708011454621)) (lf 14832738445) (lf 1153058410180837560) (lf 9150395803058917769260)))) (node (node (node (node (lf 1204359) (lf 8855392013067104190508) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 137999044624410) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1843407) (lf 7382745150)) (node (node (lf 1433735) (lf 126456320278586) (lf 1433735) (lf 1433735)) (node (lf 1062944631225090188) (lf 138002265882694) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 15101272217) (lf 3227973)) (node (node (lf 711652314142883974) (lf 9150566950839874437184) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638576050203) (lf 720657311219318804) (lf 34638576050203) (lf 34638576050203)) (lf 57181383442500) (lf 1080980467862077524)) (node (node (lf 121506572181645) (lf 1103463281693196296) (lf 121506572181645) (lf 121506572181645)) (node (lf 15369543813) (lf 8781560010671462629438) (lf 15369543813) (lf 15369543813)) (lf 974947) (lf 9150611964845915668504))) (node (node (node (lf 4630814725) (lf 116560312827956) (lf 4630814725) (lf 4630814725)) (node (lf 15369281669) (lf 1130494776941264932) (lf 15369281669) (lf 15369281669)) (lf 14698569923) (lf 3178761)) (node (node (lf 10403094675) (lf 131955086458956) (lf 10403094675) (lf 10403094675)) (node (lf 16040452263) (lf 828743704423596040) (lf 16040452263) (lf 16040452263)) (lf 15101305051) (lf 3187075)) (node (node (lf 88520954929289) (lf 8486529206778466173004) (lf 88520954929289) (lf 88520954929289)) (node (lf 11732417495893935505438) (lf 972859989864153110) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 61029808136231) (lf 7822122132363240767512)) (node (node (lf 6375858207) (lf 1130491476795719692) (lf 6375858207) (lf 6375858207)) (lf 58829040083011) (lf 2056419) (lf 116558702215196))) (node (node (node (lf 1122313) (lf 8412634130898297126964) (lf 1122313) (lf 1122313)) (node (lf 1515687) (lf 1130511269750145062) (lf 1515687) (lf 1515687)) (lf 16577716441) (lf 3293455)) (node (node (lf 83418980732527781374738436) (lf 126458870415456) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550840499) (lf 972852292208869384) (lf 12550840499) (lf 12550840499)) (lf 15101321375) (lf 864776899422322716)) (node (node (lf 50029725442067) (lf 8855464092651374805076) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953575585) (lf 1071944679627227168) (lf 12953575585) (lf 12953575585)) (lf 60480320979018) (lf 116558433779736)) (node (node (lf 53330676293661) (lf 1130493676355878932) (lf 53330676293661) (lf 53330676293661)) (lf 5167988804) (lf 2040055) (lf 8855464061865049227292))) (node (node (node (lf 81000834017446539126980612) (lf 1008905279691817012) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102816082649251) (lf 16845832262) (lf 102816082649251) (lf 102816082649251)) (lf 1549304248956297240) (lf 3211553)) (node (node (lf 117110136283269) (lf 918836585679126586) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002839869819446395028) (lf 8781316788803793485836) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15101304993) (lf 15033171975)) (node (node (lf 981871590655615122) (lf 1080983764853407834) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1613893) (lf 7231979454286396899370) (lf 1613893) (lf 1613893)) (lf 132507192058031) (lf 8412670144302153367576)) (node (node (lf 1008911880453079192) (lf 1103486372377247766) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 8707854107422429315212) (lf 2056429) (lf 119858310889516))))) (node (node (node (node (node (lf 155659) (lf 131952938975276) (lf 155659) (lf 155659)) (node (lf 2886000675) (lf 1103492969447112726) (lf 2886000675) (lf 2886000675)) (lf 6375989319) (lf 2007277)) (node (node (lf 112160656171140) (lf 9150611980239078457396) (lf 112160656171140) (lf 112160656171140)) (node (lf 102266259726498) (lf 134706147819630) (lf 102266259726498) (lf 102266259726498)) (lf 1843417) (lf 3211559)) (node (node (lf 7822230220957683957892) (lf 981886980462428218) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416622745) (lf 909828289194442764) (lf 12416622745) (lf 12416622745)) (lf 6913040483) (lf 16107233392)) (node (node (lf 18143888236565) (lf 8855473106447699329120) (lf 18143888236565) (lf 18143888236565)) (node (lf 13758931139) (lf 999903583229689918) (lf 13758931139) (lf 13758931139)) (lf 131407076245678) (lf 8265123213309972791320))) (node (node (node (lf 1597603) (lf 8855446056262632734764) (lf 1597603) (lf 1597603)) (node (lf 10773132750418740527108) (lf 1130493677161185312) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 16175079629) (lf 17248952513)) (node (node (lf 113261375897734) (lf 119859653066816) (lf 113261375897734) (lf 113261375897734)) (node (lf 4228243495) (lf 1130525565817438282) (lf 4228243495) (lf 4228243495)) (lf 51683154083866) (lf 3260743)) (node (node (lf 18143619768329) (lf 1035933474525855808) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911276715) (lf 7969714098252183502870) (lf 105015911276715) (lf 105015911276715)) (lf 1099008066820260036) (lf 1035951068658057312)) (node (node (lf 990879889489035404) (lf 134702523547656) (lf 990879889489035404) (lf 990879889489035404)) (lf 12027736546106338197510) (lf 679987) (lf 9150666008041444212760))) (node (node (node (lf 13221601413) (lf 12080463924) (lf 13221601413) (lf 13221601413)) (node (lf 1324083581831888902) (lf 137999715713060) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 48384216547348) (lf 3326217)) (node (node (lf 14161207443) (lf 126458065109076) (lf 14161207443) (lf 14161207443)) (node (lf 1974447) (lf 7969669054559328321544) (lf 1974447) (lf 1974447)) (lf 15101305037) (lf 10201653272)) (node (node (lf 88520954912905) (lf 1117004865827848268) (lf 88520954912905) (lf 88520954912905)) (node (lf 105565935583390) (lf 7969741125347505913888) (lf 105565935583390) (lf 105565935583390)) (lf 130857387704486) (lf 8043555118842196099096)) (node (node (lf 10671579287) (lf 1130507969470382092) (lf 10671579287) (lf 10671579287)) (lf 99740291179273090748661770) (lf 1728691) (lf 131951865233436))) (node (node (node (lf 1188963496839159814) (lf 8265096207105371308084) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1515657) (lf 1130534359494672422) (lf 1515657) (lf 1515657)) (lf 135254427451542) (lf 3162391)) (node (node (lf 117108525670547) (lf 15301689444) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482805) (lf 6051198665889813790732) (lf 1482805) (lf 1482805)) (lf 53332690018337) (lf 1116987274648551468)) (node (node (lf 85232590831888008332066826) (lf 1117009263874359380) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 828755801064947750) (lf 1597507) (lf 1597507)) (lf 16175177933) (lf 10201415704)) (node (node (lf 106113677910173) (lf 1130514567077117972) (lf 106113677910173) (lf 106113677910173)) (lf 14832738507) (lf 8121139304) (lf 1116978477548781596)))) (node (node (node (node (lf 548883) (lf 8855301941074556616748) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 1130491477735243802) (lf 12013838499) (lf 12013838499)) (lf 1827023) (lf 7986864223)) (node (node (lf 253969) (lf 1116991671688314932) (lf 253969) (lf 253969)) (node (lf 24741830492172) (lf 1130514569895690302) (lf 24741830492172) (lf 24741830492172)) (lf 1777817) (lf 3326247)) (node (node (lf 10256524826167014998022) (lf 1116994970223198266) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16711688377) (lf 5903633724897170210836) (lf 16711688377) (lf 16711688377)) (lf 15369789635) (lf 1080969472745799744)) (node (node (lf 17594132365324) (lf 9150666047623862812768) (lf 17594132365324) (lf 17594132365324)) (node (lf 125907840311491) (lf 111063023288394) (lf 125907840311491) (lf 125907840311491)) (lf 925806) (lf 8486511163792654336024))) (node (node (node (lf 2483101701) (lf 8855473077860397006892) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565667) (lf 1130507970812559392) (lf 125905692565667) (lf 125905692565667)) (lf 1745107) (lf 3187075)) (node (node (lf 1204243) (lf 12885770304) (lf 1204243) (lf 1204243)) (node (lf 1433767) (lf 138003608305758) (lf 1433767) (lf 1433767)) (lf 122610245066907) (lf 3178841)) (node (node (lf 48930482233365) (lf 8486457149184428113996) (lf 48930482233365) (lf 48930482233365)) (node (lf 1126004372998078618) (lf 855785094336987158) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1099008066820014244) (lf 1080989263955099748)) (node (node (lf 4228128799) (lf 1130514566271811592) (lf 4228128799) (lf 4228128799)) (lf 1777861) (lf 2007267) (lf 8043591149838238384156))) (node (node (node (lf 73735) (lf 9150422829054728552500) (lf 73735) (lf 73735)) (node (lf 10847144907794593103878) (lf 1103512761596231716) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 119311307415701) (lf 3260685)) (node (node (lf 46732801122323) (lf 123159932829786) (lf 46732801122323) (lf 46732801122323)) (node (lf 16174817453) (lf 828753600028393480) (lf 16174817453) (lf 16174817453)) (lf 14832738461) (lf 1008889888475185176)) (node (node (lf 7969822190145161576596) (lf 9150566961834990714964) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1581121) (lf 101165807747104) (lf 1581121) (lf 1581121)) (lf 62129454243941) (lf 9150359763266782461976)) (node (node (lf 14966579351) (lf 1130525561656688652) (lf 14966579351) (lf 14966579351)) (lf 981897982156300482) (lf 2007253) (lf 9150449837458353291292))) (node (node (node (lf 221195) (lf 9150539922645040398388) (lf 221195) (lf 221195)) (node (lf 58827831877675) (lf 138000118366250) (lf 58827831877675) (lf 58827831877675)) (lf 66526963769429) (lf 3293463)) (node (node (lf 117108525703317) (lf 131956831289446) (lf 117108525703317) (lf 117108525703317)) (node (lf 29140413874196) (lf 7010429357724455305228) (lf 29140413874196) (lf 29140413874196)) (lf 6510280736) (lf 1035926879402246196)) (node (node (lf 120407194837147) (lf 9150593986731289870426) (lf 120407194837147) (lf 120407194837147)) (node (lf 5570650179) (lf 909828290939273254) (lf 5570650179) (lf 5570650179)) (lf 15906480301) (lf 8043645190834743672856)) (node (node (lf 123708011454623) (lf 1103469879702585366) (lf 123708011454623) (lf 123708011454623)) (lf 14832738501) (lf 1153058410315284664) (lf 8264952087519248678956)))) (node (node (node (node (lf 1204357) (lf 8043735273822407524396) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 138001058578458) (lf 15235080355) (lf 15235080355)) (lf 16040845519) (lf 7919747166)) (node (node (lf 647215) (lf 119859250413626) (lf 647215) (lf 647215)) (node (lf 130303739125901) (lf 1130534361105285182) (lf 130303739125901) (lf 130303739125901)) (lf 16711885013) (lf 3350935)) (node (node (lf 10268893331) (lf 8486457142587358347328) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 828750302298767380) (lf 1531963) (lf 1531963)) (lf 1035953273856082082) (lf 1117004866834595916)) (node (node (lf 88521223348365) (lf 1117019159479009382) (lf 88521223348365) (lf 88521223348365)) (node (lf 13758931077) (lf 8781532989073698357310) (lf 13758931077) (lf 13758931077)) (lf 1974511) (lf 8486529178191163850776))) (node (node (node (lf 4630618117) (lf 9150666019036560490540) (lf 4630618117) (lf 4630618117)) (node (lf 15369347237) (lf 1130525562998865952) (lf 15369347237) (lf 15369347237)) (lf 1794259) (lf 3293443)) (node (node (lf 3422773267) (lf 123158993305676) (lf 3422773267) (lf 3422773267)) (node (lf 12819226795) (lf 5460866824533992112136) (lf 12819226795) (lf 12819226795)) (lf 9224371956933029609626) (lf 3318163)) (node (node (lf 84122774184073) (lf 9150566957436944203852) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738356244527) (lf 972859988790263830) (lf 35738356244527) (lf 35738356244527)) (lf 65427989127239) (lf 136348502524010)) (node (node (lf 6375596059) (lf 1130484879725854732) (lf 6375596059) (lf 6375596059)) (lf 14497120392) (lf 2023651) (lf 102265050841116))) (node (node (node (lf 1122439) (lf 9150449850652492824628) (lf 1122439) (lf 1122439)) (node (lf 1368229) (lf 138001058676774) (lf 1368229) (lf 1368229)) (lf 9002984002601856041108) (lf 3211535)) (node (node (lf 46732801187861) (lf 131956025983066) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959857203) (lf 972878683709308936) (lf 3959857203) (lf 3959857203)) (lf 15101321435) (lf 1116976279532273688)) (node (node (lf 1269787) (lf 8855446078252865290324) (lf 1269787) (lf 1269787)) (node (lf 12953575609) (lf 972865486348402720) (lf 12953575609) (lf 12953575609)) (lf 61030076801099) (lf 9150395792063801491480)) (node (node (lf 35736342732825) (lf 1130488178797658132) (lf 35736342732825) (lf 35736342732825)) (lf 119860593516738) (lf 8121147495) (lf 9150539909450900865052))) (node (node (node (lf 42334217805837) (lf 8855419039062914973748) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884532267569981440010) (lf 134702926594110) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1549304248956297300) (lf 3277083)) (node (node (lf 99516339626117) (lf 136355548954736) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973625493) (lf 7969660049559096819724) (lf 101716973625493) (lf 101716973625493)) (lf 17248821471) (lf 13690830855)) (node (node (lf 102815008776339) (lf 1035947768177016922) (lf 102815008776339) (lf 102815008776339)) (node (lf 15235326147) (lf 1071957877524906022) (lf 15235326147) (lf 15235326147)) (lf 7584211047) (lf 8265060162915189489688)) (node (node (lf 864779649745649816) (lf 1130496975025029142) (lf 864779649745649816) (lf 864779649745649816)) (lf 15906480269) (lf 2056411) (lf 105564659515436)))) (node (node (node (node (lf 1335431) (lf 8265123224305089069100) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 1130514567479771162) (lf 1351717) (lf 1351717)) (lf 1974479) (lf 17249018097)) (node (node (lf 1695879) (lf 12483117114) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 138003205521478) (lf 1433647) (lf 1433647)) (lf 1794139) (lf 3342661)) (node (node (lf 1253401) (lf 8486511185782886891584) (lf 1253401) (lf 1253401)) (node (lf 32439015923739) (lf 828753600833699860) (lf 32439015923739) (lf 32439015923739)) (lf 57181383442468) (lf 1117009264881107028)) (node (node (lf 720662262378037388) (lf 1103464381204840456) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125907840311429) (lf 1071961172301643838) (lf 125907840311429) (lf 125907840311429)) (lf 974931) (lf 1035911484293300248))) (node (node (node (lf 9463472261) (lf 119858847760436) (lf 9463472261) (lf 9463472261)) (node (lf 125906229502117) (lf 1130496975964553252) (lf 125906229502117) (lf 125906229502117)) (lf 14698569875) (lf 3211529)) (node (node (lf 12013707411) (lf 136353133035596) (lf 12013707411) (lf 12013707411)) (node (lf 16040583343) (lf 7969660047360073564168) (lf 16040583343) (lf 16040583343)) (lf 14832853205) (lf 3219847)) (node (node (lf 101715631349911) (lf 8855464088253328293964) (lf 101715631349911) (lf 101715631349911)) (node (lf 106115691405487) (lf 7010483408616565243930) (lf 106115691405487) (lf 106115691405487)) (lf 131407143526567) (lf 8043483061248158040088)) (node (node (lf 10805829787) (lf 1130493675819008012) (lf 10805829787) (lf 10805829787)) (lf 58829979623499) (lf 2056403) (lf 123155772080156))) (node (node (node (lf 9739988966106397196292) (lf 8486421107193269551156) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1368201) (lf 137999849930790) (lf 1368201) (lf 1368201)) (lf 14967054487) (lf 3178773)) (node (node (lf 83418980840614172431630340) (lf 15033253984) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12148170915) (lf 8781623031379431981064) (lf 12148170915) (lf 12148170915)) (lf 14967070927) (lf 954848891969896476)) (node (node (lf 50031738724379) (lf 9150611997831264501844) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526433) (lf 828753601907441700) (lf 12953526433) (lf 12953526433)) (lf 60480320978986) (lf 119856968712216)) (node (node (lf 53330676293657) (lf 1130496974890811412) (lf 53330676293657) (lf 53330676293657)) (lf 5167988748) (lf 2023655) (lf 9150611967044938924060))) (node (node (node (lf 95118293049477) (lf 8855446060660679245876) (lf 95118293049477) (lf 95118293049477)) (node (lf 837765199746654370) (lf 138002266783818) (lf 837765199746654370) (lf 837765199746654370)) (lf 15101272277) (lf 3244321)) (node (node (lf 6641530511650192507012) (lf 9150503897146556252218) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1098977826827436180) (lf 7010456379322219577356) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 15101272225) (lf 15033491552)) (node (node (lf 981886983952629915) (lf 1117012562409242714) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 55531042086981) (lf 855777392386883626) (lf 55531042086981) (lf 55531042086981)) (lf 131957436235982) (lf 8486457120597125791768)) (node (node (lf 1008911880453062808) (lf 1130507970141470742) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 1695823) (lf 2056413) (lf 123156845821996))))))
set_option maxRecDepth 524288 in
private def p23766 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x285a190c32106460c94330c339115d0c8e1918a9306a216f42d682610bfa14a4330825d0b6a203449282cd1252153c2a489268cc30b2c18782d1106620ac2aa883486470c8c192c2cb10090c8e4578321067229e201cc039064317e444f42db951e101454b426d83920d3201cc039066a09b419282d705b60ce41908cc5115d0c862d685f70b8217ec2fc88af108e0d9417d81bf017a060a16dc2890bf22854156828284db09b419c82db04c2285a18cc03100c50b6e5088a170b5a16f42fe8529115e239c1128cc484db0c6419a833904da087c16d88af05d6331216dc21f0b5a17dc2e085b50bf617e44578365037e17bc0c1817f11ea02f40f881f505f61d9c46f884708ea2e8a136c5c104da250c457426d8b5a16f42fe884705d6089429488e680730c8419182db05ae09b433080391986036e4d08267142d00e61448a1913561a144ff8c1b138e322c664819313ca28bc090868513fe322c0c98a2f035a33244f28051021a199c33686bd0d72197c34580db183200e452d825b1489306e1458263148919862fb85f9198e286434289ff183628bc0df8183188a02f44e389e50152048c3304c1b8d0a27fc05681270cc11a160e38c1a8cc3332c027828900be18f431f86bd0d7e1a143308c1914b6036c4e3828b04ae291206dc5f70bf233244f280db030a060400b8084999317dc2fc8cc8999717dc2fc802b005a271c4f28cc9817a06540c04cc7809e01c42fc82b11986331c1a480a3035207340e881c313da288450780ad024e0434333866d0d7a1ae431e865b0132101c2018ca1143d331e50b8cc58606211a661c2b10bf207241a481c90bf20b141a64cc18cc21afc31f4cbf85ae0c8265eca150ab2287a65dc5f7177932e62de85b5196932de20880a693b7105c27149d793b6275c4db81871375275e0c6818913ad276e4ed8a0f031626f265ac5490b0d32ce02c81cd023932866508a050056049c02f4cb18bee0f4c65083d9005601ea657c6bb0d1132b64fb89df134a32ae091810c995319fc320c6bb0c8118ce0288632987b02bc05a8c3c994f0b5c1754ca589fe07f261ecc3d1425328e051834c994317dc1e983e9139518ce04c86590c6619ac08a4c9f876a1192635c5f918d532765308c9b8a7a2a72325c6bf0c95299652f853314c92a8e29e85351545288e5098535144532660228084992f1afc3484c9580a631ea417c575105d324e0d58189013201ec648c6550d7a1922647c3f3191b011c0444c8b807e0212644c5f90aea242a63bc5ff007e01040d24c5f881a31da31cc40508122a72317c6850d1a18bc31c863d0d52317a643c6590131321604c86550cb218bc319863d0d4a317e62f806299071aec3524c818d1a1adc3544c7f849231f6100828698f7081c1244c798a7a31d263bc5f7185531d61b683ac98a717e46294c738a7a0e9a638c023050d31be2ac836d09420f22636c53d075520be4178579106531ae0e1834c98d310245504c6780be00040864c65881a029a631c6bb0cd5318633586bb0cb1317e00283a698bb01bc0388a1498b7065c6084c598d7a199a4eec185030e021402189dc98af017c60ac099182a18f262ac5bd0b6a150c12a46778d7219da629c2b7069931461a78344988b064c6224c4f8d7a1a12626c6bf0ce5312e35e86a098931afc32b4c47838617e4158835d06912a266218a88988302d40288c40988b17e42fb817e988717e41ab83449883196461fc6330cd6043a61ec1c9180530ee05d811c987319b435c868a986f043402f8c358cce1af431e4c338cfa30c635f8660985f17e4616c2b1069930ae1f483d2985319bc1038247184f18e43464c2589a2308e2df85b508d53086284855c983f1a3404c86390cb930762fc8344983717e42fb8c169833081c1234c178186060a60ac6bd0ca9304e0c28187031227ac4e88c1180860212607c407154930362fc809b013a0d32605c5d50c3130262ec8618980f17fc2df85ad0732114a602c23b1285300e2fc85f703050d1e2ea85e6868b0d1c0508344842f173c1c984cb08a5085610a82170b9117b62e584970bd930062d384a697ff175430d4bfd8b96187c2f64bfb842200a25fac5cb085e120c5fa4bf9885a129a185c0ed06152fde0ef835297eb03ec22a430b8b960b7418582fa97e7173c2178485099a03bc22a4bf183ba0d4a5f7c5cb0bd92fb62fc832f06620b8c14042c98592029a28bc023004a145a5f5c21b05720a025f4c5bd0b5e2ec25f3c2b505012f962e685270c16114a5f1c20f041a0cca5f0c32f066608345efc2b705012f7617a80bf01fd250e2e8830305f1250605d80fe927f24fc4a0854f0aaa25124a0c9490aa2250a49fc941127e154c49e43338bf20cca5edc0a303f12f663538bd78d7219b25eac2dd05f12f4e0e284e297a3027c0144211841e08442e44bcf8bba17b25e6c417014d17d631185f49797134c2764bc9838204f40fc4bc7817604025e2c09b03f52f0e24d85f49783172c2fa450185661612234c4690b72118a27bc50109fa1832278c4f709e218325dfc5d1047614ba5dcc37317712ef60e284f91777103c2714bb987ca2ede20683ce976b090c1188028976711d42f44bb1899e18325d7c3bf09492eb61df856097570efc2554ba9883a029a5d3c0c902f92e96219843500512e8e2f485a105d52e8610982b504a9) (q (ReplayFast.packedGroup 6 0x1a9432b86bf0d5a195435e8649064a07040e680a30bee0c7c1e983d707b20d9c1b98c5f06de161c1e089cb031232c22c3c06f14ba2704018818900f50f06027853d18f50dbe0278a2918e628ca18fc06f081617dc2fc8615151e12842ac890707920c7c307836e866f17dc2fc8337145d0cf619281c1039a0c8c66e80a10bee17e405680a9141e28bc51b8a39137a333462f8a2b066f28d418e85590942241a192c323064a33740d480a1009e27b44fa8a0b00de0cf4668833713ee0f0450682a90b0e0dc40548cd287830c9405185f901420cdc53f89f686e3307c1244337864a028c0508cd5064a27d415083231416334466e89ed00de06a4050804f0bee17e419b8a0909421564483860f0c2a0c7c4ff8c6b13e202b404c86570d7e1ab41e4836f86de0dc42d44337867a33744f6806f0352028c02785f707a60f5c50283d9004a006c1b383730a7a280401883a70d421a8c35286bd0d7e1aec34c86310cb20e040098099088202cc05680a913aa27c44dc89fb0292065c0804323864a073c4fa81d113fe07144f880a301420cdc1918cd719aa0cf466e89ed00de0a9c05681a90146013c327868d0d6e19743228099078210246508a088c9f0a9c12485878a7a281219ec0a10bf20804103828713ed0cde0278325039e07444ff8cdd13da27d40e289f1015a01bc15381a9014602842fb85f918fa1a3434486b70d76197434a8099067a0c744fb8287004e0f5c504840519a90c9619b864f0b0e0c9452180b5054e0cd40858cdd0352013c60e81d30ca2225c10186788ca30cd466e85f903a62a0c1af86670ca2224a60ecc3f1487337461e8615144a249e05180a11249225e44b831d124e0d7c333815f09a61ee40f488a8924f29a46628a42912f17dc2fc8927112d0c9666e8c1d14320c943274c1d81420cdc6358aad983a0d5c5164587866e33740508587155a28646358a0e988307140e88a2e955b161c1a7864f183a0c9619280b50352013c55686798cf2091a556c0a3014217e415082a914d62a5c53fc283059a160a33cc68d0d6e19bc08a4587869e193c19b8cdd19ae0c8c53f8c3d187e0cd40858cdd03a60a9c0d480a30142013c32886790d6e1a3412685310af2161c5584679816a01bc027866f0cf225c40b2811f0256061455684ff03fd194603782a70142013c2fc831d02be29cc1438283199a080414489cf048e02a401580790ca21a3261fc2a7038a02d40d4804f022a19b435c868b19b530f651081c5141d29fe0858c24924f134408585b50bf216fc2698899090e1192333c5f7114d193e19b8a29038a042c61143378cce0cdc3278c3d187d193e0e88127015a33740d4804f1886285c54180b50c9e290c675805e8c9f337450b806f024e02b40d480a3009e33146638a6903c23104150868101321ae420184070c9e32c453f405f809e017a333c337024e02b466e81a9009e33bc50c80b512e2249c333818503121af44e3863d00c21a4c0178a4499df06a46778127015a30de1538c3699df337419b8127035202840278a1314b625c4677866b13821aec34a8ccd14a60a8c18e833c99df3374509806f066e049c05681a90142013c2fc818903c228f4340831d0d72294c3278283051200ac03c4a3d816a01bc51e4ceb8c7a1af4333810e864b02842fc8201040e0c92633c3f3010d30fe09381a9009e043c33386bd0c7a049c0568067809e019a51ec165187e19d219bc127015a33740d4804f066e319c50989710cce1af431e8ceb147a017e017805e99d702b4027805f00561a4c4e04ce9805633ba633c127015a33740d48ceb18ce28446628ce91429319e09380ad19ba06a405180a1009e080c61b8c6705521adc512868d19e133ae0278127035225c433686b90d16199c35e863d015a028c0508ceb186e017c1548003005e33b4678c24b0a62161a677c18900f133b653a8cc514a133ae09381a9015a33a61508c36866f0cdc2ff81d519ba068c0278127035233a44b886670d7a18f433686b90d16049c05681a9014602840278c3700be0a84154800304963334298858714e933a609380ad19ba06a40508c370542333450a43378bfe075466e81a3030a049c05681a90146013c2fb8a1300de02d44b886670cda19ac35e86b90d7618f432d867502ca059c19b8a6107a60fac6708a5c866f01bc0d484a114c6074452d8323066e0f0404c4ce7956233962ac8aa699c7013c670c03100c1337e1558a7499bb072c3428c2298fb02842fc8c19048e31f44fb4cdb814217e460c824718fa28aa61bc04f18ce1adc3468247001a000c61b4c67809e19143378c6699b3102c6074cd78bee17e419c889699ab24945064cd3999a26e2668c407140931260098099189218c2667cccf144933161068cc4999f0c7453a469d8d761a72659c0bb19651aae34b86aa999b17e414a82829923324404c4ccb8cae0262664c38b1769331e0c281890d262712662c5f905260a1264cc6410c9925c605a810c927b25c41df893c99170ce41a84c1b855a0a1a15ac5f90569249e02780ad035a07840868c630cfd194635b86508d270a6464c42b584260ad414346378d26004c35b8636924b165c2c14833885a11cc223482b8cba0262406c2d705d919861eb8a8e864b0a1c5354323869e17e4330889e8643289430a8a20807300e41908cc300720c842fc834506ae) (ReplayFast.packedGroup 6 0x27dc53984a1021e29c433683d70d720d9c35383a48b0f05a40d486590d7619ac18c84d103a2310408785868633195435e867b021633740d485f903a6310c5168319024e31440f043198216028c2fb8a0b094228241eb831906e62802085c1690cf2249c66e831f056a31740d4804f021607342c38a6b152e0a9404c86570d7e1ab434a8c6f151d1a5666e831f056a317433c81a9009e05a44938a9714d60a9404c80a30bee0f5c18c83731515056e2da85bf02b61a540e081c508d51a5631c81d10c72073461146458c72073418f8c430cf2337415a8c5d0352013c04c86590d7619ac516810f13f518e60c281690cf2249c66e831f056a31740d4804f14d62a5c51782a5030e062404c89e5138e195c3498c110d7e291414486310d2218e2192c1c104eb07146114271924e337405185f713ae0f5c18c83731435043e0278127021d05a666e831f056a317433c81a9009e249c4dc80990cb21aec3358645124e224c4eb8cdd063e0ad462e86790352013c4dc80990cae1afc348831d04ea09c4144816884eb249c66e831f056a317433c81a9009e26e404c86550d7a18f4192416982d2249c44989d7063a337418f82b518ba19e40d4804f124e26e404c86570d7e19cc32a86bd0c7a095c0318001005600bc0b28a2713ba26fa105c04f112d05a6493889313ae0c7466e831f056a317433c81a9009e26e404c86570d7e1ab43488673038207140b48c251532282c5588aa706d602d42ac816504ea0f1c0c2828907b201dc04589ce82d307140e089271126275c18e8cdd063e0ad462e86790352013c4dc80990cae1afc33981690096011c6128a0b13d2273c05a818b02c905a60e281c1124e224c4eb831d19ba0c7c15a8c5d0cf206a402789b90132195c35f869102d2080413b8c2519cd05a60e281c1184a249c44989d7063a06a466e831f056a317433c804f1372026432b86bf0ce6026c0b48029015e05940c28c670d5a1a444f68aa7139e0db44fa4169924e224c4eb8cdd063e0ad462e86790352013c4dc80990cae1afc35686910ce616f42df801b06ce0dec4b8831d02d227b410581c1038a282c55380b50ab208240b5420b863a337418f82b518ba06a402780990cae1afc34885f70bf21a540e7820b154d1a5618e8cdd063e0ad462e81a9009e026432b86bf0d2217dc2fc86950416282234ac31d19ba0c7c15a8c5d0352013c04c86570d7e1ab43488673016a05940c28c670d2a26f451a89f58ab209d403b83c68d2b0c7c0d4804f024e1a524f6c31d063e06a40278ab1038a073c51c8a0d024e1a5451e818518cd05a62da85bf09a205a40e0846a93af0c7c15a8cdd13ab00e465e8a2482d30cd40d48169030a319c4ea8189066e28e24eac9cd13a212844e4c559079105a618e81690942271630a8aaa92e3337418f82b518ba19e40d4804f124e26e404c86590d7619ac322ca750c8a0c7c15a8a2b19ba28540d4804f0c2a29cc0e789f7024e25c24dcc2a319bd224e33c892719ba0c7c15a8c5d0352028c02785f707a60f5c1f28c5f07b2224c53a8a6d0556225e18c809891270d9c00d80250cf2337418f82b518ba06a402782a30132224c18c8a1b139200ac6128c93038228c218cc6550d7a18f402783189127337418f82b518ba19e40d4804f0546026432a86bd0c7a224c0e283191531224e66e831f056a317433c81a9009e0a8c04c86550d7a1a6431e86490bfe068c4498a31137a00c41c0807b00c211044eb811f0201224e151867919ba0c7c15a8c5d009e224c0e78a211532225c4e74893854619e466e831f056a31740278893140226e44f688978062324a449ccdd063e0ad462e86790352013c15180990caa1af431e81270d2a338450d4695863a28f40c4825d138919e6493831f056a33740d4804f0812101c3078a2514ea2a245588c5f152e07140e789d1063a28e450681890cc3049c51e465d98862a0a328cc4313f5082e2ac8907041309dc30884a3041608242d443c385460c74007801102d60f0c13b464f809e3212322c1c50c2a29ca31cc31f056a29ac66e8c5d0146013c2fb802f040a004c13983670ab21982307c639154a100455545879522073c4ff440b8caa026219ecc5f151d0c960018062863f028c0508cb9064a073418f832386460aa41558a5a8647299c1538a96863f0cf419281c1039a0c8c66e81a90142013c2fc831f14ce289451c8a971562303c03780990caa1af431e840b14ea0a1c1068a51005e018a205ccdd144a01bc0d4804f181e026432b86bf0d2219cc05185f7063a081c1388289182605940b4800109422aac1e983d919260f0662f89d0863f0cf419281cd0646337418f8a63152228841e08a73063a31a41e08a73040e3374510806f0352028c02785f70132195c32c86bf0d761a4435282770ab22a9c1eb8aa106ce31ca1e0ccdd144201bc0d480a30142013c2fb85f9050e009c10683d714962a9c017840507810c7e205833d19ba06a4051804f0bee0c7c01c858718ba32f404c83d70cb2288c50e83670d761a941d3458799ba06a4050804f199a26ec036802b0783026432a86bd0c7a018a18fc3250382073418f8615145d0c7e205833d0352013c0378099063e195435e8649064a073430a806f014217e45358283199a0a2467489c686df1854535431f88160cf40d4804f00de026432c86bb0d12))) (q (ReplayFast.packedGroup 6 0x6ac0ac8cbb146a28bc158833682b305740b4833d0cf21024037810b1372013c0e988fd0d4a1aec32c809902b205840d586a10d7a19240ab85ff0bee17e41dc86910c8a01d4015807b077e1f2c5de81a291fb102402788fd06ce0db44de8c9d075526f62fb83d693730a7c1918927981a029a47ec40911f9249632c86bb0d4a2492486c5f9191224320aec1d30bee057405689271371227e2ac889e924f074c0ae80ad0152249c322831d021605a44b88c5f0d2125c602d82af014d249e2fb8bbd13791a462fb85bd0b6a17e419e854d177a28d451c8a290ab21942322c5f7177a28ac31b89bc874f29d431b89d082d3103c0e9415d82ba17dc49381d282bb05a40ae433d8b7a16d44b841698b0e183a0aec15d054606d4037804f0132195c35f8691067a0e9c0b48a9c874f0cf40e983a7154a193c0ae82a300de06d402780990cb21aec3448c1914bd0e9e20b8aa4867b0574151806f036a013c04c86570d7e1a4419e816900de06d402780990cb21aec35286550d7a18f44df8645074d26fe027800500c505a618e82a300de05a21e1c04501190cf64df83c315560af419e49bf82ba0a8c03781b5009e026432c86bb0d120f0c5308c7b0a722aa24b8c2b319690f0e0ae82a300de06d402780990cb21aec35286570d7e1a4433983c311f905760e9815d0bee249e209810b09c60c6621183d282bb074c18c860f124e0aac0da806f009e026432c86bb0d4a057415a8a71124a29ba0aec927055606d40ae897093732ef451946398132196435d86a50c710eee04c86590d761a94639415d80de013c04c85f9055a331431b8283050e0a24100815d153a195c35f86310caa1af4324806f009e291c4e5802f07750576037804f0132195c35f86310caa1af432489b9005e0f0453089c106da05721e0c04f078126e632b86bf0c62195435e864900de013c52489bf06da00ac0aec15d00f125c6155806f036a013c04c86590d761a945388a5314de013c63c492783a60c64555860f14ea0ad419a8323036a01bc02780990cb21aec3528aa5124b0db447ec04f0749197632c86bb0d1229d415a8a67066a0c8c0278ced048f080c123464f857a249231cc36d07490c6620b8275856624920e9c5870632074c13a831f0cba2a421e0c53d06e10c7e18f806f036a0f0218fc0a9063d0f065588aa108120a9402780990cb21aec35283c115622a84204804f18da298a13ac58706322ac4550840900de29cc15a8a63055214f413a8639152206d43274275863229cc0e982ad04e9193e3278aa083a7161c18c8ab10b7a16d42fc8aa703a602b40548a37139e311c548863714e6156418e8aa10a862abc299890a912f298c55885bd0b6a17e4550854d0ca314f44854637855a33320e9c319154e074c5488319021617e41588637069118e60858c5283a7161c18c8ab1080a01bc02781b50556026432b86bf0d2218e415a81d314e518e62c383191562101403781b5009e0aac04c86570d7e1a44531863914e6156418e820704ed18e618c85871562101403781b5009e0aac31c80988aaf155c2d446398cae1afc31886550d7a192418c806f009e17e41568ccd05060a1c4e78289040200ac1ddc65100f20eec0aec15d00250c6631c83c10631224e157833687830abc02d810b18c90c6631c858711260f0444b80a905620c6244bc5870c72224c1e085f7014a0f5c1b3829f19b206dc037804f0132196435d86a50562161c33c804f151a31cc52d43c18bee02941eb8367053e33640db806f009e225c04c80a90c2a0f0244bc6150cb21aec3528cd9009e0e9455243378bee0cda449c6390bee042c19bc40d066d1a5629c8ab48cf32a2454b4275821617e40548275050e007c6324661881a0f5a328c02b00f918e625086510c7212842c389c48ca3161c250810b0bf2271419246458a662aa231cc2b1151d0e9e02783a68c6f0d5c541458785660cf62088924866f0f5c01080a6864b0d34547427185720a1a085c0a10146337408580a904e226ec62f892513ad09c61928270863f317c4e743199522271c250833c84eb29cc4e184a118be29c2138c10b015a2ab408580ad015226f462f8a35063e0ad45158927147215642fb85f9145e09c418e836b120e28c41dd83f311f909c608580ad015226f462f8a35063e0ad45158927147215640488cdd18ba28bc19b831d146e073c4f880b504e2095c5134271809e00bc102863704ed082630a8ce482c729cc30a8a748217042c0b1831e83a70c740b4c5590411058e12e8a7c82b726e4449410f8c2a2a92085ccdd063e0ad462e81a9009e249c33c810b144a285413882a50131042e0b48927063e0ad42fb85f902c6056c0878907021607445358a970d2a1564547410b8216308a087c16302b6042c0b481a9009e09d408781d1188219844ff410f82c6042c33c892719ba0c7c15a8c5d0352013c0e98a8906320264152810f016a27da18cc27502c60c6213ac163021619e4493815d0c720744087864482c7042c13a415b82b6042c0b48679124e337418f82b518ba06a402781630b0e026444b8c228b0f042c0b48cdd063e0ad462e81a90cae1afc3398167016a19444ff416382b6042c0b48679124e337418f82b518ba06a402781630b0e0264087889783a2224e53582a5152d043e18f82b519ba06a4051804f0bee074c54482a51456) (q (ReplayFast.packedGroup 6 0x18540e98904864302dc2de85b50bf2268c4d589af13660c742ac854d0ca226b218fc13d19490ad605b89a504ce29a2127c423058202220b1c16305460a8452d416386de29aa0acc4a11505044620b833c816f0c9405b410b874e138a05cc4f508cd02de05b8039021617dc2fc85870172286433c8183004a04442ac8661151d044605c8159055a29aa05cc587021602e408882b5055e0c7c0b14111817202dc08585f70bf20c8408883d7143a00940c141118642161c19180b9016e00e4085804f0bee17e419b868503060c7c05780bd055a16b41e0855914c228244f382070246044433686b90d16326c12743c18d0a29c44fb81b9078116b60278a0d14ea299c0dc8c290bf90f062fb85f90216060c05e80af0d0a02dc01c804f00e610142ac89df13ee048c086866d0d72196c04c80ad015228ac62289c2866f02dc50e43218b0e0c8c05c80b70216013c2fb85f906420f5c013802506ce300c5128a13144610241d686a90d6e1a3460d80b7009e31ec50a4321817217dc085832109c6161c19185b50b7e0cdc34283a7890e119a19bc60f016e013c5128a13143e0cdc29e836d198a0eb450886a904061adc3468248864316d42c385bf074e02dc190431f8bee17e418f4337816e275205cc0b9014a027c2c382b502c617dc2fc810b0306008c62a420980e218ca0b1c0b70072042c5128337197902e605b840f014a00e408585f70bf2058c05c8a1d0306008c1438a6f0ab20cdc54e4163814a042c19b80b7021e161c19180a50072042c2fb85f907821a140c18023015e02f41438209015a02a40b185ad0ab228d462289cc87830ffc05280b7007217e45128a13143e32f40398637050e26ec10080a9078108261ff80b70072013c10480710132196435d866b0bfa15645048cab13cd17f60278a0d195627aa104c3ff014a013c02e820900e602646308cac8b5b28e462289d08ab729d429e8a52874f1a14235436f854e294a18fc183003a029a13acc4b0c79056605b810b0bee17e450c815914d5082605b810b0bee17e450f8a7102b331c40c1410f837206f45058685144102de08780b7015a09d2087c10f021605642c385f70b7a16d418f82af066e082433c8a8f151a156454985430a6625da104c10b02b20c7c1578337021e17dc2fc831d120e25c4207820902b2161c18f85f90bee16b42de85b50bf617f412b825d0a522ad42a185ef120624142a88908863f043c0ac80b70152161c18f89c70cf2317c54785590693296c33c85f70b7a16d42a68a8d0a7a25da18fc5f90bee0564087831d0b0e241c2de85b50a9a24142bc8a670d2a2a920e9c69514cd043e05b80a90b0e02b41d3864502ba043c15a836f14e5043e05b80a903a602b43228587074e042c0ac831f021e17dc2de85b50a7a15343918926863f05642c385bd0b6a1534087853d0bee25dc2ba841f02d1082e66b866682d317dc4be857912f102de085816900b60abc05b83ff014d02de0b482af021602dc0da86a1188e32ec18c40b782d20abc08585f9069a02dc0b482af00b6042c053815b881e02e45468615154102e62088aa4816f05a4157810b0bf20d340b482af016e016c08580a6816f05a415a806f009e02dc208815b013202e42078a908173195c35f86ad082205a415a840f063d02de0b482af056a0564037810b009e10440ad80990cae1afc35680b714d619e419b853b151d02de037804f0132195c35f867302b217dc2fc8349063a241c105816b0c2a184c54d80b9016e2ee44e2855b0b510c7e0ac806f156229cc18f8aa70a770db44e443498c2a197218cc1b5036e2a420b4c10b0bf230b40b4427582160ac42fc834906ae311c516416982b2042c0b4831907fe09d218cc16902b2042c18c8a91081e09d218cc16902b2042c0db831904eb09d454683bb8cf2296c2fb85bd0b6a17e429e854d0e4625dc48280a70aea0ab44bc8a6b058609bc410431982d2296c037804f081a10445478a8d064619e41b683ba82d305a41ff853b067a17dc1ff810b09c60c64307453b8a7633645588409021d14ee1ff827482d314ec20781b500de013c085833d0646026432c86bb0d4a05a447e86550d7a19ec31e85f709c613945de84f314662a7c09981e300be06140c48a470d26272a0b4c04f02d22a92167c2cf050514ee34482750d2206d4037804f0d1209d4191809902b2042c2fb85bd0b6a17e42a6810f0a7614f43918905063a249e30a87cb14e514ee32b86bf0ce606d40ac806f0bee17e4558865d063a05ac4828613017202dc29d85a88d131044191810f0b7a16d42a68691036a01bc02780990cb21aec34480a502b217dc2fc89270a7a241418e861518fe29ca493c1b500de013c04c86570d7e19cc0ac85f70bf22ac432e840d138a0c74483816b0ab6184c05c80b70b51249635188938d7e1ab23e5c2ad014d1a46531861514cd193e0238086821f043c55041d394a618dc4e04169874a0eac1b3836d137a3274555415d938e18dc53541598216074c0ae8159015a05a4158840f124d05660ac8325821630ba0acc15d02b22a320b4c5f7177a28ba0acc1d3021605a40ae806f009e17e40ac8893055e32ec32786790c1e1a4415286a10132249419246a18bf206ac1a68a2e8d230ad42fc834d14d505660b4815d03a601bc085804f067a19e420489b911fa1a9435d86590132) (ReplayFast.packedGroup 6 0x1a1608e845f02a91a0e05e81bf032205ea1aec1c106ba07f214dc68318b6065c021829b053207fc32885cf09ed1a0e1af8c5b032e010c14d8299010e194426585cf0cf11a0615882d28cfb0fc433c40018002019233cc3630c1919ce21783008c1f0a6c3074671885a1292318c1cd0695092e318824a8cdb13e40fe466b993201ea333c04901760bdc331c13901fd19760e7811c8b37165c16945998b361664306465b8a0e148232cc0a90056018232bc4f903f5195615881d102c518d60e886348ca3040408480bf059d1916240842f042d18ee1b483a48c6f192c33e4635857e2f32318cc810755116e62c85fa87eb04345eb845a833b06741fa80868c5f039411580288c5b110c06e4613857e16122dfc1d10b7d18462e885cb0629183e1fb80888bfb02ec08e45fb836602d408645f58046031417c82448be70e542b58be9066117c619a83528bdf318c086437586ee0dd42e445bf857e0d2a2dacc59021916b628780288b0f1a2c5eb81148ab709342abcc81075914ee05a811486e3014c1b8452f80aa18ba296c0730a7514ae2018c748a5317e45f045278b962f0a031c04f00c50196027806480c3013c030427380e209ca0b3c06f02cd05ae037816a875301541d4407980da01e21e3c073078d0e9602a83a4875b01541d643ab80aa0eaa125c05304950936029824c822b014408a411380a2044a086c05102190f1603983c480f701b403d427780e209da1e4c073079105662e5815889eb1aec35844bb8d76198a205c6bd0815115e35e845689731a5c34f44b78d721aca25ac6b90d01116635f845889671afc34d44a38d7e1a0a009c63b0025116e31a801288b318c400944578c5a004a0aec1ab02b911562668bf488a701245ee43c18b9617d21ddc5cd0a510bf62e882fc85ff174417f425580b60952197c5f9065d0e9e2e7845486df17dc25a43498bee12da19ec5f709710cde2fb84b2823b016408e43318b9a149a196c5cd0a5d0c862e6852a863f1734296431b8b9e116a18cc5cf08ad0c062e7845285f7173c22c42f98ba20bea16dc5d106010b3e2e882f8856b172c2f742838b9617ca127c5cb0be109262fc8330848f17e4196420b8bee12ea01cc3b9007108062e88bd483a7016c5d040b7816e26ba0b4c0b71355059609981e282c301640e0813f0239057e0e08059026a30ea0aec06f0166061c0b2415b80b2070409e811c82b312345e74145838a13d40fc4039806a330c01a82b10bf20d3405183450bee16f42da814500720b442c1897d0a8a056c5444039828a056401c4145806a310c50b8035056217e41a680a3068a16f42da815905a2160c0a24159806a0ac42fc834d03a2310c0ac415b8aee25da0a2c545151215d40b441118d7a19c2087c0250745042e05b89a8806b02dc0ad803502161a142da85bf076a119a085c157007202dc2fc89af0b0e26cc2ac89a5055a0a1c0118c030396044201ac03504be02dc12e89a881b7014c12440998bb2185a03ec65b013100d605b85b50bf216fc06d80a10352042c50c8a1f1342284c0398053054e161c4ea8a25198a18dc1418405142226ec1448035021e01f40558c3d141e13440e08c9e821f02dc4d083db0762286a085c10b016e056a085c5b501b6028c19e85bd0a9a02842fc810b15563274087410b81b6028c19e85b50b7a15342ff8145038a057408586370346057c5328aa302bf17dc2fc889d11a6057c3e1415d8b6a16f42a685ff0bee17e45338aa5156a14e444e88d3199e057c31b81a30f85051661180db01460cf42fd81c1039e0514133836502b2082a087c89d11da0c7419c857514e222b416788ee821717e418d831d113d036e08580b701b5042e085826b02c205746628a45006a296c029858705b619e4547806f0bf20ab41438201151a0db429e810f13fe02d400986310d7e1a8c63a410f816e26ac08585f9055a0a1c00f8163021d05862fc810b055a0a1c00f8163184617e408582ad050e007c0b08163881e029a0b0c5870bf2042c1568287021e051605b89b3022318544d8410f8046007c2da85bf023a0514230407d992201f2085c5bd0b6a17e4085810f13aa06d45478a5b14d619e42ac854d151a0d2429e81611215043e0b18a190222043a0b1c1110631042e05b810b02b70ad44d5410b8b6a093c2de854d02c627542fc831d02162aac64e889c8217058c12789d502b6074c20785f70b6a16fc0854163849e27540ad8163016e269452989f700a602d408a866d0d721a2c1318247147d0c6e53a85f70b7a16d42fc8a6f0a9a156c44e88d311da0c6c25186110aad093e0ad824e856b099c53c424f8b6a16fc088846a82b70ad42c389d502b60c842fb85b50b7e093c19b831f177a118219bc05906470b14053424f8b6a16f42a6832100b217fc2fb85f906462a3c52d8a8d0cf20eec29e85590942242c54880a702be138c3f08c77049e068a191c5b50b7a153402c831d0646298454e8aab0a7a2434192c2c7014d0c8e18e85b50b7a15342fb85f903a6138c191855912162a8c53243238b6a16f42a685f70bf2299c5528ab50a72241448583bf084623ea0e9c31d03a6156430a889683a716d42de854d154a2ac425081d282b70ad42c3840f02b62a3c4e28aa682b7056c5488ab1063a156444b415b8b6a16f42a684a102b6074c1a485590cf1074e2fb85f9063a)))) (q (q (ReplayFast.packedGroup 6 0xbc50b4a19881228624f2c2b113c901e601980788a5b10042964c5d898a28f2622c4c3188930de25f8c369807072c6014be183962f825eeca3517b9273e2a789ce8fc3130c3f04a2189222882345c0c30d15195e0e2865693470c0c4d14c5b8bf2027404d80210bee027c1eb834d00692a7e16e82468193072c064452789062a7a188c6210a4d093e188824e8d1b072c346419d8086067262acc510111314e1e983d108620dcc17d4c518032006c14080a507a1311e29e8002988b05d41a44c43881a0f42620c5c7066530fe2408672987b105c15c80a6987703341784c3782ea303a617c5550bd530a62408300984b123c2344c238b8a152260fc127186d14be16e832e87530da41d44003800614ba5cac1d109c52e3e024810696f72e3c5ca855916f530761bf8a0a98370dfc1f14945898a0e9a257c96306fe2512064c0c9095d306661c81129827010405d813702012096412837f1031303e218836e981b072c08443758b920dd45f3c5150051084e1098be69807104c25884e2962b13243128b148b03177c2a1457f8afe02942c046cf8d9e11bc54c86d694ff14f453f4bf5899e069a5f4c193010d2f86258817c97bb0164234809f013626b42714bd5835a2f3e058810c979b06ec0864bc3899a25c25dec033031603725d3c3db00f52e8602d8b4f8bbe1522500c35914012cfe2b28a6286c30d843064b3b80b2170c2db846a967313445064b31840e0dc2595c22505e12c661508c94962b15a43064b01803a00542e885cf02092bfe2d082ec95ef14341dd4adf8b8616dc2334add8ba22ec256ac5df1535152e3138a728a8f152c2db8546956b132c4b84aad81362ab2558c5df15112abe2ea8616955b052c0fe43c586da0f12555c42d08892aa637386f3044a1cc234fc09b023e07f454640038022000c34f4aa78aca0cc2552c383096618fa546c05900ae2a32551c63d1543312c1d24a678bba299a54fc5dd15352a7602b8adf0a7a2b7254cca990bba1234549c09f0136016454984e2953701642178466953301642468468952f17642bb8616952710dc2334a9195ae04a45624a8d8dbe2a3455e805900ae2a3e0908ac4951b016436f805715951b7e36f8127025a2c4236fcb1702462c922c3c58701b51b6e36d86de9517016402b8b3115aa049c5a74a8980b62a0e28685488a5f14bc06d4a7f8552036a53ec10501fe13341804a7986e60f3a257c4af03051bae250816a8a7706cc29d46df8d821b3406b86c48db71bac36d80d50dbd1bae06980d10dd529d63b285510ec529ce2fc860c94e315541a34a6f8c521832536c59f088d147e2aa851f0b3a179a535c4a50b461572534c5d50bc9299e1878a4a94cb182c0d181a100860222531c50d066129862ba8c20894b134c2524a5f87160e74014410f802e043a52ecb6716de15645bb4a5b819a0bba529c399076d2946311848d1781292e31182b494930dfc2224a478aca1832522c06b091e0eda521c48f08c928fe0668a30947b124c1804a39819a069251bc5df08cd28d6262847f12e128ce284851e946311bc47d4a0988e22822517c3bf0ac528b6216847101aa111a510c3111781287e50f8a20945710b42698bae943f287c58c818b160128865108b3e945317443064a2789a6129a512c4370679288e0f981a2849f17742488623049d288658a818d15fd287e0c3818915dd28762bc8c088433086410d85c89437172410d8332879310041b683ad124a0f22202c40506da14f41d64a198a7a0eaa50bc203044d285618280f181e20b6a509c295011109fe1568293041a09fa508c5d70bcd283e2aa8522940b154c2f34a0194020c5450281c303ee07f427c848703860d1450780a50695283e50681c313e20ccc0b8816108d1283602c84688d63132423f842f0d61282e2848520941310b42234a0585ba0d12500c1c313ff07f4244c5dd091127ee57b812b15c127de59c8b3b0a6a2caa4efc0490209122624489de93eb10b45d7462d807618b24f8c2b7014d27b6221847893d3110c4f4806093d702c405a8ae293d3330406e49e787ee02242b4842a93cb070c05349df8c422fba4eec4090a660eb21f1c07707c5275e2af89d5866a09ac12349d18b3a185a4e7c5070a3d273618783c0939703b417c49c984660b3a4e3c30705f1271607a830505f1270e262860c938313141804109817a05ea081c109002e040a4dfc5750c3126f61ca833093770adc1a549b988620c024d9c61f0c1926c62d28520935f134c27549ad897e10c41d3423f847e0bfa4d5c399135310bc18c49a588de17a24d1c23b05b5268623985e892fb1894306497789a2185a4b8c42f074d15862ba8560924f18a40fa8364920f130c483490d88de23f2485c50f0661241e0ba836e920b0e645f249038a2200a2254c4d3095123f62ea85e891f7111c44fc59f0bd1225e0ef84ee8b5b14442d6482188620cda3f0c175086e0dba391c2c3014d1afe0f480a68d7b11b42f446bb84760b3a35cc20d05011ade18182008d6714242b146b181f60e9a356c42d095509b615b832904d91a9602986a91906309c643800901b51a86260833c8d3f0eb434dc27500c51a5e0e281628a5701442958bd9022901e60c680788d2b13240d3469384ea0182348c03f010d1a362578ba68c6f01e431b81e28d17071c09c811c8d1310dc25e84d7066d) (q (ReplayFast.packedGroup 6 0x35ec2b28aa71b060e741c585c705c60b945e883d106791be62688c448def134463d46ad8492115e135855e819f033c41f80cf08ae223c4de8863077e129444044ab89a213a222bc9bd019e3574420884708ae11bc25585c509a62aac1be8aa718f62232255cd5d137a033c6c584579aa221621c1c87d0dda216c6b185a302ae21fc18fc56501b3360c67c82e305ca297a067c9bd019e036446c425b84a2152206cc0d904b623d4236842d0706357449d8d73077e2ebc0ab8d0d09a2310212dc0d915560df412d831f070728ac45f431f92760efc2d18d0d167e263a12dc98d09a613a206ccd5d1b1a2562067c0cf119e0364237889f088a111c1be80d50ebe17a42e985d711a6143424783210a92096c1db40d99aba2302067c9bd0e2612ac237842d15560df422380cd019e03641c1845702ae35ec18f82d51a81115e237842d175617a45d18d371a710e0e1be846f0a321fe41c181571af634ec5d143838dee1be423786ad06d60e0c34c845704422e8a620cd7b0bbe15242308213188112ae46f88b7085a23f42368bab02ae2ebc26883bf19da12ac46e85650bbe360c2e384609b1f159457b4d718aca0cb2389c7131b1e35746a888c892630c340aa47139b1e3574389492f83be0d52389c713126217542698617013215d44978933167e15941ce838b1ae22bda6c7cd5d118536364b38d511269362e2168a271556111c0ab837d019a0c7e6bd852917be0c7c00c860b1b1135ce49d8d7312de2eac4c64d89811206926c3c42d175536162f4859f0889360e6bd8529077536061df83dc9aff08f41964d6b9ad60cc26acc5110a1e35626b5cd6b1af52a261c78a889a3f35ec2b5833107760e3c5f18d5895132a2468f8d589afb175c46349bd8ad635f46bd89bc9afb15ac0ba83fd1ad626f21fec4cf0ad6006c040839f07f935ae0b8816d02ea14442878bd11ad635626bdc5c50a222f7a6bcc32f04920b8c6b34d77813a0d2a6bac1051ac135ce4b7842d12b132b66568d6684fb3334123421d803e087413e80a69acf359c6ac4d71845a35626b7c6ed1ab135b62a4854304a6160a6b5c4e31675223643088771aa222326b4c09f0855359e04e82809acb09841b24d6390e2216c5d5887c9ac319841978d5f838606826aec3991851356e666832e9ab333340148d5782e22f7a666c2e305ca00a2619c3d3199a11aa330c1fd03410ff633083fc81bb037461981e29aab233c5d588b69aa70dcc1e84d51877e12926a7c5cd0bf20b8c28885c8985310bc2668c289a9b0efc5354d4b877e22fa4ebc50b0af2275c6044d498b3e0cd42af84a71a0709ac6814d47899a03bc24c831a9a8b0efc6764bad85aa0baa2d1c575077e2eb4177855d04d60cd42d182491a87055c5d54d4199ba0c8267cc33119f20cb269fc3bf0ac209ac123833505dd125e217849698e703346394d0b814207445f64c9b8ad6326a2b1c5cd0ad62ec2252c4d3095212940ab85a30b3e158c30d8a3984d6342a255c8e1119e15d42b082ef0aba09ac19a85a30492055c25542ef8aea15742ce8618851f0bbc1478075147134f606681d5034118c61978333056e18c269dc21f064134e62eb88ec9a6f087c69ac50d064134ce2bb858e86eb17e401482e306e90f561b983d49a63134c54b4d1d88da3472507c225141d34be2b58330892f125c1804d2d8ace26ca695c5df06e934a61128a0a9a4f08946874cd589023352692c1df09d52f7e1998bdf065d152e2e785670996152a691c0cd1a39343e1778d0f0a4134862888d1f845a0eea68ecaff0bd1346e2eb86bc9a33144411783ba9a2f0bec1be8a0a9a2b177c2e44d138ba617a2688c3731885343e1be80cd05f51fc642e80770fe1343667689889a170cd41244d0986fe2aaa4d8c9b105d52ec62fc8bb0813315e404c42e988860ba45054d07844a2e8a682c34b17d9340e0ab82489a0318541a84cff881a0f4a67ec5bb0b8a150a67dc5a705dd240e19683bb073e240a67cc5c50a5133de10f83ba99eb17745fe4cf3814207da678c46d17dd112617882ed0b4e1684224851b0bcd196e112865a87c30dfc35983e105163072677c61f02b133b628585790ab933ae2b9854699d301dc1ef4ce7855a0a02672c077051d33860ee835499bf035c5184cdd843e0baa66dc0d718c3318422448fb81ae23ea66cc247039205f266bc34b048d33565d28301074e0dcc073802899a707642774cd189a62ffa667c0bd01fd3336051811c998f009400d8104998b172c310860c998710e40144cc18bbe11842e18580997b033417641e583ca029a65dc16d034532e62ef8460996b177c2a64cb181ae2032656c21b041a0eea644c865191221aa655c43b005132862458460993f14342c04c9d8b8616dc2304c9b872a298a64cc1c7018605f264ac39518d9324e06b81dd031d3246283854f0a3932264368a6b10cd32162ee848d08c1320608e846a98d315d46344c7f80520b9463ec43b0b9126ce2e589b2944f10b45134c7b8aea2aba63cc0d7088d31de3f480d712d131d62bb8c0898e7087c1784c7181ae0bc2637c33906a531b611b832c98d701ac0a64c698af22222633c44718c3169c1764c5f83ba13ba31bc0ab0c6d1a160e786848c5f08e431745f5817617d2508c5511421059605681648a5706ec2954bbd81662ef2535c57514d51bae0db86ea942f) (ReplayFast.packedGroup 6 0xdf424b8a2d12350c2e2fc84cf1a5a115418582dd0102149c46b88cb144e055c6b080cd14121da2293c527100a1cac39045278e421c5438c84cf0e561cdc5f988c9144e055c4238225051a0a4413580750a4d1cde26786450e6e289c0ab8563019a28243b34737925e1e02395c4d30a1215d430e8d490c2d1c8604087fd0e2a020446a857518421bdc112883e8e33177435087f70e2a020438c87210e56214c51687708e57020438a87190e4214242ba87268e531234141472789a61874513855f066a340a390c64511491c663b78851044a191448a80d505e11c562ee848d06120a0a189c4910bba0c4a37bc28d0ab2163a293c333034a0b5452d438f8bba133c2e5842f092e149c07c838f07f91a86248831386260a0a311c37d0a41176e2ba835a851f089414745638342198405081c317d903ae57f861a8103172c0ba84c3010217743f0843709be0cf41fe83d105ba0b9400d83731b12125c08280890922068c09a84668103130c0ba85cb0bba1f8421b84e10d422a641e683fd199a020407581fd03450ff62fc8a1b17bd03ae075808103490e3e1c68ccc86b714242af435993be2f7a18fc419014d0ad61df8c20849f0894175424397e6206a0a5c225183904e60218104819f033c0ba814b0dee24840a580cf0dee05d42618d5d0fc2342c12189bb0b8e16ec172833d08260f4400d8d89020a124423381390505090e6ae87e10dee05d46bd84c30b9a17e42ee824f086e137c2e4833d05ca0ad20a5c243019e0b740ba85290a5e0ccc15b82010b9a052c3f08d0b0695090e067817505ba2f7c00f838e8297130c0ba835b06b2299453940d983fa028c21540cf9206052c06c85e1019e090c18f87150e421ca41df8ced15621c9a121c14b119e052c6ae80d90bc2033c16e85d5048625542f4838388e608c43c84243829603642f080cf05ba3574121892d1a7e255a121c14b01b2178406782dd048608c42ea82dd0bd211cc69f8776848710b42ea8939175e17a42688d8712da11b40ab8c408297052c212814b0ac603642f080cf05ba3014315414b81b235740a5890d1191052e6ae80d90bc2033c16e824302960c7c00f80211ace2a7c19a8cd1121a1c620a5cd5d01b2052c515890d1299052e6ae814b01b108c618389ca829724342698c7b029624ca06cc23101b2033c39b831f0462036439b80cf05ba090c6ac899b0b1e15cc2bb8581132d036643580d9108d08c61188383019e1c94515831f13010e0e06c886b145633bc43b423181b2176c1c183fd04621fe406742318ad6158c1ca86230662144428782311add0e0e2ed8383019e24ec395831f05ba34fc4c743839aba03644358867085a0e0a4bcc3051395176e2ed8903872a0ff42b58d6a8e2f11c469245db9aba176c0678717126a1c7c1df8a6b063e25a238bc5db019e134c216897912060c7c5d7871692f3176c4b5cd4b14d5240e2168baf1291176e06c8d5d10d6240c67785da920710b42698baf107521ae16e8902863f0b741218d590aca0c7c553886b0775242e20983d292070c2435d486b82e2332242cc23b06411fe6395838f85ba15ac6c181710486356419883bb071e2ed2356cc310d45176e42c886510d60efc644459d89a6055c5fc42318ad632b416e8a9f066607240b882310b3a240a118c231073d167600f839f8052359c04e834b153d090e07b824305fd0ad61e8801b020a362206cc2e70ff2299c06c414b9aa2253206cc6f71aba167426181750fc235ec6858a99073e26ec2e385bb05ca0cf420980d907a2180c532801b06e60ad45f7814b0d5a36222cec59d0dee35744de8a21121614342ed896b12f228ac46b4979951212940ab83bf147e22d2485ca21137a167437b890b136625e42e388d30132134464249b3894a134c1df8099117525e64eb8a2b12f1242e2b583fd136605b41ca890b066232b42e28d591aee091a544c4a5144e0efc45a49bd8b3a1bdc6ae89bd0bb614344648a891192289c46a4a8982ae235451fc42d09a628fc301860b17de11b42238d3d09d525ae37b85db0a1a15ac1fe896a937b33bc4de49b38ad626ca4ddc33313760cba4efc019004635d24dec8d511e634c44764713873a0c82356c9df064116764de871311be2a2462287e109a223842ba86170c3a167419a86ac988b311445b85a3119d311654488e092db25b449c8d45130d2a266bd8565147f360c1dd82d519b9288667786f6937b1bdc3898920936733e41cf838f013602741a58d78931715dc2c6492195320e7e2b58cf9073e347a389c6f71aba05d438986230ac6237c4908157119e188c2ee8a2119e2262a389c17502ae1bdc6ae871311be2484467842d1aa9262e2168bab088e03543bb4921929624b42d18cef12ad1c4e37b85f90ad6133c4d98713124228ac470496b9512298a490c5f9099e15ac4d9817502ae25ac490898b085a129c680858e8e271bdc2fc84cf0ad626cc6ae89551456255a37bc7f910961bdc6ae80cf02ea26f438987f909861f842688c45147e311423784ea988b21ac63d886c8def26f406787130ff221fc37b887c8ff326f406787130ff223d451588f6947f075451f81a08def1bdc3f04a2b8aea163a389c17509861c4a44fc41307a11fe606789bd0fc213443fc488d814a10aa3fcc17509862ffc19a8249065e171c16a833d18a20bb40668d888e27))) (q (ReplayFast.packedGroup 6 0xb74040876f10f10f865f984cd05ca0b8c2e38c3702ea0cf427085631a0a03e404e802903fa0f3404481a28487133417d81a507d6314a10dc21b04861ffa174c481197a25c2121c2e9085e1dcc121439f8bbe17241c7c51317cd0ba610d88df07060ba410e82430436230c1ac82d114e2209a1acc22506b10ba610d8243043a0ff41c185d50a120e3c467842d0b520ba4224438f8436230a12dc51504b50e0e47e821c8487086c1cf86ed070613342e782430e3217e428f846d085e25c418080f91a560e3a1cfc38301f60be41818243070603ec2ea82ff0a5205b42668719073d0e0e10d83e110fa2554121838311f90f86121821b0b460f8422a82d110fd189e0ba832e87c3086c2d187ef10ce090c37c887107c2115442d842510fd168e121821b0e3217e428f85a312f20c0c31382ce8b47147c121821b0e3217e42d182cf1396189e10f8a330ba2154434584730d9e189c3c7468b8ba21c6c4a986278e4e16722d1c2310486175410d851f0e2a168c17f85e70aaa154424f87190c4e11cc3a48793084a1d322d1c46d068e03b4066849f0aa2168c41987608b47254c2ef85a302da1a2c56f846913b6150a38ac51f0486086c38a811f01da0bfc29481750e6d1c5637c894b08e61e1a313c71b12a6177c2ce82590acd147e47e8242871f284443d424384360204440821b010208744c680fb05fe087c266862684371d7410d838f0eee11d4237871509a6147c121874a8e2b1d743bb846f08ea0e3c10d84d30a3e1c545f987fa8e2b1d143228d510e85147e2ea82250c360cd419782eb02ae300222ac5750e410e3e22a88470eba1ddc23a846d043611541c784cd17e610bc180864506fa36043a9438f8eba1ddc237821b08aa1754269838f0426026430b8ceb10d1086e3ae87150436147c2668bf3085e1dc43bb846d08ea0c043a3878b06fa34a23b8c4550ee21c5228fc71504361d7422a87710eee11bc40b822505a2147c4a6477791fa1d723b8c21b107d1c563ae84550ee21be438a84cd0ffa10bc31147158e2a243440b47158e2a11bc46047718eba115437c87ed0eee21945f987708eef11bc38a46f982ea1be43f04773899a188a3b8c7ed0eaa11d438a4623844a188a3b7c88f1aa21914431475d843a10bc266808108aa212c311822510111c9626884ea8c470bc417580cd0b4a188c17d46f989c226ea22ac6f9043a243422a439f8e4a08ac11c839e8e4b10cc35e83a68df303ec35bc4cd0c3d189e2178d168c3f12044b8459d845608e401445678a26152222ac21d11fa11d42b3430b86960afc15d8546843b0874147c081019e23aa10ec08111c60a3c0408808843705d4199852917be084c0ba833304360cbc1a087e109be0872147c30b051e0b54127859c851f0c2c040828f0102167422a826b071e23622cec08110950a3e47a8175066609ac19783350986212c14786b30b420ee437c861a8617020418588e287fb05d44dd8d0b0fc10c2e04088f50eba0ff416e830b0d6e1674294430b81021d741fe861f05ba189c16e86b7043e17442fc8c1d126e0c2c4c087250ba215d42c6854f0c5e25ec393c4390a263452313c30305f1187e16e876e87fb02043ae861f11ea236428487270ae615e451388f102ae177c1fe461f85ba05d4261852f066626ec19a826b1a160d241dc86b30c3d0c2e313830a8edf05d429489428ebb0204466474d8e6e0f8411887768e6f08c43c347218aaa163238acd07107d12961bf84a487fb0b742e883fd0666170c10985448def15cc1ad461f92560d4c0ef82310f49168e16e85d107fa0ccc2e182130a91159e118875c86b3282c22182f08617159c5d8408181020c2c06788da8103020418588de81031c541ac80810616033c37b85a3103e204c1df8c21094e15d430f88268b47133424b837d094e187c505822510e2216c2d1887e8def177437b881f1026209440c85a31556209c2368bfc8def230c45b8c1d07c20894438435986161ffc18584cf06b217e469688e086b31c5418583590aea1bdc61047198046355a1acc225108102060ba87e109be138454c835901010c2e533830a8bdb055c0d04527890625c21acc0a7067e1f2c124430b819e020418583590a4e22e46a888e68a4f25cc5158cef12e90d6618583590a4e17b46a88cef11e517b667788bc8a4f02041ac8cef11ad129e2ee85ec87c30efc1f044a588963074066821f05fd0d6638a83590e5620144238225051a09ac5d6838f89a6091c199833502ae186c2cf84a686b3020451588d48617033c2fc84cf1a5a0c2c474830b019e02041ac8bf311a2239c2ba84a511890d6618580cf010222ac1ac8737019e020418588ab019e133c1ac85750bba1294293842f090625c4073838f02da04742334527925e1df2252c4d313a21c9a1acc92f0f110c2e2fc84cf1a5a020429388d706160d644798bf31196201c28484a50e4e15644248455844a0a321acc30b0102133c2fc8d2d0a4e235c269845506b21e8c0ef84eb08e219144b243598102133c2fc8d2d0a4e235c185845509a62a6438c83590e2e1d321acc4410a1212943938559144e055c1ac82d5051e212238cc5f9099e34b438c864510391c6626985dd0bf2133c69685cb01321c642178483092e25c407380f906fa0e345058375044a222238cc78303be13b222ac77310aa24a440782251416) (q (ReplayFast.packedGroup 6 0x205e01d8816927302f45f04937981a0cda499c27b06650236021808c925b08dc2b683ba894b072c25247db8aaa1f6a06ec0b1035a0372428c4cd10a124a601f80888cc710bc4b883010096198a490c04b0601246e2ba855e8ee715b43b94881882e220248ac56b0659241e05e80c106dd240e26682fa849b0a9c126455b8a720a9c2ad48d58bbe096c2b380289183102462348af80620dac1ed8aa5111f02a40314557840e10242ab4881857e160a43fca910266049c599487d804603fa43dc0b502cd198e05d86628ca712e43294871838207f2435c1cf1775198633081c103411a96020894086e30104082400b8d4a0eb4005801106e121a61b9889e90cf118423381cf014d1ca62ee872890b71bb401480e105f1215608b846690a703d424c83188d6b171c2dd846489ab13540b38c4d0d6921465d28300907f10ec23348338d2e1182417c19b0c19172601680b3030e02b40b385c900c1209e0dd8bce904b101c31d40df8cd230c406f482388020db41d2481f89ce06c40b2481d81862f8240dc08700360f4240cc02d13d1205e1b484430701203e20683e9010e006c1e74805897e303a2f9c5f31ad11fb602d85468d7b177435e880f178a1bfc402870908ea11bc236809f0136007400a85df141a138c3f680ff17ba1b323f6c05900ae007400a814d020e1ddc3f6870490272fcc364480f8dfe2014384847508de1bec5f986c6900b344c54c87088ffb016461286c68ff30ce437a47ef94221b423f0c399154d1af63f085df0e0a1af404f809b0902283427187770fdb0e6450887028d7b1af437f87e10fda174c02c80570ffa1fbc0a987f88ffb174c02c8057003a00543fc81f1020e1fbc0a847f9934a1b323f7c5d3134a0c3436647ed8dfe1f842e98bb28fc3177438447a5861a054a35ec5dd0e12174c35e479197422cec268805b0a8e15cc557478b8aca0e64531478982422f523c3c56d18d901e6055807882e7130c0b947818ada34623bbc4bf137117be09285ee8aaf14f42ab8a7e8cbb19740404773846e2bda3b8c3311a42297a3b7c27904911d7624a89448ea710b4223c0d3088d1d3e5918ad702462cca3a6c0a10146160a3a5c5b90b76032a1c8c50f07220cc23a4c48b15bd1726626863e8a8315042e4474783ea1a523a2c3390eb11d0e02581048e6f0a7416182868e57070c4dd472788ea24b236fc6df15962a3c55e465d8bf21972390c5df18f912960e8832e82e705cc252471b85ba0be238cc1c70186047238ac373005115762ae8b1b157e049c589455d8aba2b1c0968b268abb04840918acc84e7156413944ef8aba186a21fc4c3087e05cc27786f9913e0cf2277c4c309de0dbc1e8817317a105be0b7836e8a3f147c4594545855e1512379c0e500511bb616f82e100511b3e21b84ee8d630474234468b915e15e44564673899a2e9401480e7074d1976264897c8b531874604897b09a626222d1c0ed05b5158e23788948abb1764478454b95a62c840968b4a8a3f0ce44514515817e03042e444ef89860cda252c43f06dd126e0e8834a85d31324537428f802a008402b83a3076d087604084c90bf20a3c2e7821d0c52183424d82e90ae1126e040828f043a11fc2fc80810992173c314860d07e219ca20dc4670cba118210ec081085208741478515083602042648d2312e1125e2a885551111106e10e84a50935087617484a5092e145414785cf0102132447a8645146a10bc5f9841b01f2039c18083150a3e16ec171821d048a2e345b084ef077e236228fc37d11ea17e428f88d914162aa427782251a560efc4178c208a3f224443c8d3f10c5125e04084c90bf233142b8828f07e2125a28ac28f08fe0202277c815044a218a210c421014d129614786b10101126e617884888ab121c1db444985620d2a147c8fd051d0e0e2ce82ce851f0a3c174c42901010a3e14782e90b66020426485f907c215c43068383119a2364555837f117d0e0e04085c7099205d4483833d09b213ec1e881a300360222174c0810c4216ec174428f81020f841c1841b089211544bf842d051d11561f083830892020420d842908aa3424515894888ab208c49b8c1d044a129443c444987c20e0c0408967126a106c4a78d3f085225a220dc4d70fc10ff641b822511210f86211808087071224040435982da342a174c49b17dd0a3e4b38a49128d086e20d80a6819f13341d340818102033c46d821b0102033c1478bf311fa11d43b1428f8436020406788fd049f11bc462424388ea1df210dc28f0103020446f8243049e133410d82d505d1093e121838301021ffc1ac88c28487020410d82dd1081020610d808104860b5417582251009090e040821b05ba211a10ec90b18650206040821b043a0b9417185bb0b8e23f4266846d15360e9c18080f9071200a210ec081043a23f423787fa843b087410d82d5049d087610d82dd010223f4237883c8103090c10e821b05aa171c0408809099a1122121c21b05ba0204121887907c2087428483fd10c60efc676888b0aba15cc67e43fd8a961cac4484243843a133410d82dd05c60b542e38081186e05d419e84df048603e41fe84cd08921b9c66a44498a12349a1fec4cd0de633521f0c21d17e6133410d82d50b8e02041f083fd044a20443a781df05da03344b8846d09dd0ff626685091a1d0f8610d821d07c2) (ReplayFast.packedGroup 6 0x47c65289fa80a30abc57482b115de0acc57e8535011e06a2003c00b04e62bf40538af3081a27741b68af4800b0094579805315c600141ff840708022be457a84b1079e108c601400580fa031c5748af3000a2b8414f807100a2030c57e853d000e2bbc15b8aeb16321a3c355840515222bd45dc8af080a3031c5748af3000a2b84057808f05660ab408a8afd15d619bc29e805081870014570829f015e0afc15c8aef15d606e4104407180e22be40298ae3000a2b8414f80af09622bd403980c302c22bf415f8aef037218ca0b0c0c300a62b8c0388af909622bd424f80c715d22bcc0028ae1053e14f400383c915de156415b8aea818701c457c800515c202bc04782b3055a045457e8aeb0cd2224c06140c7855e01f2061c05315c62bcc24f84b10a5a2bd203ec07115f20074005816280e3002403e8afd00e20ac430a8aee80e32bcc03e807115f9014e0298afd00fb0acc152405380fa2bcc0298ae90a7a001457082ad0a762baa03ecaf300a62ba4038c53d15e6001457080af003a002c053840f081a2be42958af480a7008c02982af04a9014e002815700a60af415240538e9633f42a185c3019500260048ae8800b001402982b315f9014e0298687000a0abc57482ad15d6081c552405381862b8c00282b115de0ab4575831d055e2ba41038053014a0a7c0578025192e313413b816b0ab20d32029c00501862b8c14f801d011e06dc0da8af915de18d434982bb15fa2adc57488c115e5001600e800b014e2bcc0638ae900fa001457583ff00a6030c571806f053e01c457e8417082a2be457a81b70c7101c610383ff01862b8c14f8a7f0a7a1a3c03886ab036e0f5c57c836d08262bd203ec2a115de1a4c55b80ad15ca045c20e835c800b00141ff80c715d2014c0618ae300de0a7c03e882b190e19dc6138c8306522bf4579853d02c20f5e1ff83ac865302bc0118417082a2be41948af4869b127c1eb8af485430a84152c01d001632da150c01d00162bf4053840f0c2a2be2063caf3136a26dc06380c5004609541508afd0a62030c57182a5081202bc011840d081e2bd457c8afb06da12841d685570d462bac62683298dd60c5c143429f80120a7a152c01d0016029a150c53f0a810a7e14f801d0046002c57482a905422bf457582a505021c8c2c142a595d20a9c577829f00160d341548afd082a2bd4579836d082e2be41508aeb054e2bbc04b80af062e0ca457186eb0cea320c50c4273856632da126c0ad02660182125c1411949070e1528272835330641264051984e2c62005c00b0d262ada005cafb00122ba42c3800b015a2b940e18aef15e6004629c855b0022092a005c58700122ba40d48af30a72002c1538aef13d6014461a806693d7070c0e68ae5024e2b822c3c09313d6161c57c49eb80122ba40d481cf03a207145708aef183e2b922c3c40715e501460d481cd03922b844f5810c801309745764007837201440038c870c6632bc5574007800e00242c3453b853e0abc574820701b630e429d4ab1801e00440868c3901b51aa635386a917ae309c0868aaf801a036a09fc13f15d928661d6853915f528061af8aec8d27099c57645578a6615641e4407180e22cc20b0c01114fd050e1f28d10800b2bb40028ae502c204fc0618ae3036a28045774005835606c40d78ae315f22bbc002825d15d100161368aeb15e61c640a18ab7023e0164002863515f900162ab8a19000a1a4a552ca7f15e52a4629e836908120eb2547c299191d02e605c846a95130124080495188e611d44a848ad8a3e2274508889b91560ce444d489d915a0ce444e4a8196a62b2c0958b2494df147c2b1ca6f0672158c51f4a6f914a11bc45445a9981616a2535c12b026204cc587486790ce2a020b7c4c302dd298e1b489dc932712bc4c94a5b801e0e92256c3330392091a0bfc1cb095a05fa3a2c7450eb5292642087ff044a236a51fc339113128ce0ef8c6e85fb167417e4a2d885e3452513c5a5019a14841be89a89443133c0d14a1b80ee035c0c74a0988ea23f24a2c493128927a61cc8c3e84eb00ac13a888e93bf2d2c0938b2e93b7171419049d18b76308a0c4c18903c5082e21b820a937b177414145a38466168a4dcc0e3022e12140a849b3936609ec13e49b3805205e46ad498d810e0a72441c4971106154c44249898b9e174437d86c701aa1ba24bfcc4b0d5d25f60328275104525ee0fa850290cf219c542497984ea01924bac4e50855256e1db895387e6193a4a7c1b9179d07b6304860103da137428149478fb2035c4ac4833928e16ac2d88832848717341218473129e10a44ad87970f37154c3cd494f88e611bc3c785510f19090e2e685cf129e10a43bf8551048625423bfc95308ea1dfa3c7c46f08e61e3a4b9c7d701aa1ed24adc94f0aaa15444ad479388de11cc3c9496d92be25a42a7896292b711cc3d048678b5e16ac433895b04a615224adc95b0b9a172c2e788c711e22394237855511ba10a4477495b90ce172c4ad89650a9e0b1c47b493183e224c24b2c5cd0b9623aa4adc5cd0aa2154c4ad846f12ca10a447449658b9a236a4adc2c7129f17342e7894f12ab154c2aa895a929f17342e7894d92ba15444b0494b8b5616c4207846090cf11b443389478b5616c402c846690cf11b42d585b108c2103c2d885ab10cd25063f2854f0fd1))))) (q (q (q (ReplayFast.packedGroup 6 0x164556814915be2f7437d8a990e1226942eb8ba10e0902e611d8268804313142498ad513d21fbc369401180221b1c05c811300421bea089c09b00b2015c24c887102a603bc0fd40b980ae016424e815303e6016432b8c2480431ca43848011046a008437f8059090e2b7c5d0834711fa07dc3694021846a1bfc220849d10e202e4076805700b2054c0108c250d260cd426b81bf0a5e1fe2010c01100b2015c0108b2f15a6256c582865702262e1a010c5d1013a026c1a1820118b6015c0108015076e108c27b8525074508d611a869f08de01643928c248d3f0044363423580220754363805900ae123c0a941f78aa61b7436a40b980b2015c11a81528023016402b801d002a047c00880b90882041406184870d3d02e602c80570df61c4404d811f03ee016402b81fd0926030c0c881d50d2631bc37a89bb0b8e16ec05c401190261bec43f805700b20044349807d090e1c5c37f462785ba189a008c05710fe016403e846d111e2a2c203805b082a027404d834b037600442f5488f8e521c2243fc09b023e07f424385191419204e08f809b00b2015c40981fd03ee124c07d80c29027016402b8711890201f2387c0fb12061c362e382f8846b07cc11a470b80b6015c13446dd88de10a437f46c98aca2efa349c6930d9211b424688fd0e211b2602c8a0d15be13445d08a970e191a4e38784290d261c3c37f8cef0e22175436489a50e151b262ea85e908ea204a349c70f0dba33bc38885d508521bfc43f8a0d0d2617a423784750e161b2407a8bdc90ff11b42478cd30d911f5607a83050faa21c602b805902a11f564e285c7060a21c42ad885b07121f52438c2df138921b6266831a90cb17342fc8d4f18fd067e2e78515089a17220c1c4c3033e02040c1482d8926131418d482b88860bf2413c0f306312086221803b07091f565d288528fa709dc21c8caa8a7b2d745ac853d16910fe61fc864e8f5f31d4418478f868a33344dd477f906220dc2a7882c8eab00b4056812d00c114b631d803112f10f161e28925104505fe2b687550f02297a064c0c9181a05fc1d341618a5a189424c83d102c2314a3bdc43501fd1d4e23887528ee304a455c47558eaa0cc23abc0250036041a11ac015003a015c11a47558b5a0904196474f8e9e19fa39bc7370f6d08d60838150845308a411a80288e9f318c2fd473786721ee208ac1150ef6035c3aa4727885e2702391c72312e6034c068886e8e471e143a080d70ead1c4e23987268dd7245c2bc891885470a9c1518b668d531af454d46a5830e31ba11bc2371ae11a4e35e8a928d1f0ce465f40f381c603cc014418983560622296c4bf0a5909de2ef8276840708ec101433783560cda15fc031057d19b62e78a2c8a330714336443f804610fa10ec51904390f1620083c48ab712642ad453b8c5214ea343c56f192905ae2ef816a8497070412545a3860e168a33bc1370d4907b624581ec8cdf00ac4474653827a21c22b3c5df0acd18e609288268c6712044d54625897e208230ac197053d06fe0c881be838f071c60b45ef816217ba277cbff09dd17d62b48736887f005c21f45ed802e17d22e4c04917f5062605581888b3703fc081804b0eed162e040856f1761161e2e68a468ab703cc1cd83188aaf19544934541819a17b229fc5df085e118229dc4c912f514b63bb8143104114ae2ef8d6d0822160211fc5cf047d13d627a89990af2266a27ac5750aee265a0ddc9df15a5044e054802b00c218f462c81bb022505be270816e852301dc14840978aee025a265c4cb0601121623380bb08350a0e2488282882b2d145948127159d0c765b3831d16d110160e4834a87ff2ffc47e84e706a50f3e01b83810ca601ea1e4c4170b050eb60d681e2875704bc3164337825a17220c0c395122905ee0bd818103960cda1aec019004604021a6c62914e50ca623c86af09ea312c33f83a5012a024c0f142fd880e139c1d2897f08f10afe40f8ca904990ae605988188567068c02181a0855b030466142a9860e131407a83a70b8e10cc21a82fc854b24dc51242a1817a05f20dfc0bd037e05f214fc043010d09de2478466847f18944e142098ee234842d68a5f1afd081e37682fe8407276c60241b98642171417f41a98a1a1c4a0b5c5130a85058e243846882c3009400d80fe827f04fc06980d50f6504fe3ea80d110d9045608a87d301a2219208ac0d301aa1eba06dc40d1855031e3c7877e81871d3c0618b1102622b12061c12b024a2af204bc54f0b1501f643f8a8080e312144b8406385c2039411f405387320c642e18aa680a316dc2dc890480170fac1ea40098566166a003c3eb1919001616e82fe80072b7c5d0400195f60024000853915e500063498ab70006016402d800115d22bcc576826115ce080c01780630c7a312c62780db012e0eaa001c009000e2bf43498ab700160aa400280a700a22bcc2048002800b0aa43498ab707fe00140018af2800b1a4c55b80050001001e0058272800b02b40028ae48003014c570800b00ba01445798093011e02440008af902c6016c574853915621aa41d6400180a62b8402e805115e6024c00080070756016c29c8ae880031a9c3558bd70c8e00045e64053815a2b94005811f13f628046524051956e02b45728051000b04fc002800b023901460568ae500162b84576835f00a2) (q (ReplayFast.packedGroup 6 0x155e305830086c310e41b0453d85ba250c18182390a7714a438d8121817a040206ec12101b911fe23f87268a4b020c510437586ea14ea0e3c4c903e606840e3814e892b0df406689a88553125415444cb920e166a226c2c10109111638c8660884307246af419f86ba0bfa001c003033d0fee0018c3c873f000c413439380061f4a1c7c00310c90e3600185c88453000c11440f3800603ca0bfc00302fd0e0e001878e86eb000c2ab432580060c92154c0030551081e0018206855b000c156436380060e3a1b0c003073d0d7e0018c6484e7000c1394357800626ca1a1c0030b590c8e0018322863f000c428430f8006235213ec00304f90c36001885a8413000c10441e580060792182c0030e290b260018672854f000c376421b8006086a147c00308410916001831e8407000c2ce41f7800633320dfc0031ab5060e001837482a7000c52f411380061f2a083c00313e1038600189e48187000c35f40b980061a5a053c0030c5d027e0018634813b000c32a409b80060b22042c003014d016e0018ba88053000c014405980062e9202bc2dd060e2722026c56f1451008628d8444803f15bc041829c803b038400ac003070500461c684ca800f000c07b86f28007000c003830f000e29440014007800600540838085003a001c082830300b2008400880c300ae0ebc03e4011803e0214083800716020044147846d002a000c00e810505a2027c04e85830fda013200fc015010a000c083801d000e0414181870a8023000c00a8107010a007400381050606016c02b80b8800f000c00882cb0136007400a801f000e02243a38183034d001e089801f000e030c001801118b6133c5fa83fb06c1044e083801f151a1b1a00fc007010a000c02d835f003e268c16d82f913a20a3c236804d8e1207dc534401f800600440fa80c305a2027c00f83950855007e001835f0596016c02b8015003e0d0a003c0030596016c02b8015003e17442e68245000e0d7c1344007802a174400182cb003e1734122805b00ae001c1ab8268800f000c16580c30c1200440d380070b9a17441be82d1020e015c026815302261b5c36a86c30da2283c362415393122762061c00305a2030c13081bf1ad224540a9404d80b6016402b804d140e27bc4e98a03133e27f40398401015a00b409681af18ae0a9c4f941bf818600540838085003a000c181810500220b2c21180890e8d030e00180c30406054e00182d10e121c0c5388706818700540838085003a0414008800305960b4402d8057003e09a41228021151a0d8c0fa85f2810b00442668c3f00060214181848100221aa429d84d1059600541c98089099a0d7c0d3844d05a20e6456a81bf0186054c50886230dc9054e39787110e59030e00182cb05a22aa4292408587260e6400182cb00b6015c00a801f0686000c165801501120044168809f01f61d1c2154021820e1b1a008c1070d8e000c0088303020e026c02c8057003a005401081010902283403e84f903f1004600887088043026c02c805701862a3424381f880230044083808500420c12042c011020e000c16586c1061a005400e80ff010a1b3436d8a3100021bfc03b84230d9500463748015003a041c07f8011146a0c12008c003002a007408380ff00b2015c36d8d1d0186054c1af8010861b005400e810701fe000c16586e70dc21b0c36c80d1061a054c24384810dfe28c4371430d88da11cc5ee86e2860b120435441538006016402b80c306be1572083c00300b2015c2478107061a174418287d502a60a3e0018c5b00ae0edc14783ef0cf90c36083800300b6015c00a801f05960c341a1c24504d1041e247853d0006016402b801d002a0c343d2887103e20d0c083453d8006016c02b8305017107de11d800305a2161429e81f70b0b15442aa87328a7b000c168823b0e5d06fe3788a970ddd044e09381211339004653587710df5000e00180110e09000e0898d1b0005044e001848d0e3e000c08986930dae077c24386fe80231e44001846d02261a4c2468ba1090e1b5c59d86ff09a23492001c0030022016c2a3809f013a160a008c1bf0e09000e008853d08521bfc0df80590006044c3698a090e6914f621486bc837f06fc67a86f50e06195c0df809d0a62027c2c286dd0226026c02d89ff0a791b762a787068caf0274298809f0b0a016c02c80570dba195c38e89f702662b2429c8ac28dbb044c36346578252049c32b41bf8dea1b740898693013a1b5c39881bf0e3e077c37f842905a506fe29882cd0e7206fc2c8471f86aa1a4a37dc05900ae29ac560812515751bd636e809f00ae0edc1ca86f5085634cc37d471d80b601645968b370a722cf237dc4890e711bd602b83b707321b7400884290d7a026c08981fd0dfe1a4c02d86d70e3e077c23886fa8d7b2ff418486bc8dbb175c50886dd140a1bd2388cb39152d1b7650885d70226015c2f483b70dba10a437f84750da20e6436646fb968e2d5c29c8b5a8deb044c02b86d50e5e0edc1cc89a10e391a7e06a8c608caf016c02b8a9d15a1149639c8731139e1cd21a1c0570932294a11ac37d0eed07de2a9872c837f15542a787348293023c0304113823e044c26887fc8227044c24e805915be2e843828a9708521c1a089c1130dfe016402b848f029a2a640668709029228c437d414981ea1aa2089c6ff0022) (ReplayFast.packedGroup 6 0xf722aec155002e157424083b1085626a420785638cee11a22aec017111a055421784810442157425f8625135a1ddc512838d09c230341c4834b06ad15761cf815509020f7426ec37d076d0f7600b85e1127e0f7400b85630c4615544774155873e005c0aa85cd0f0e24b42b683af0b7a327420784f1085505562ea85e1002e24fc2f4846d02aa01ac11085630aba137434486e28abb093c1bf88e489bb005c2f0893f09ba0f742ae85638aa2154c474455d802e1af4127862301ae15543f141558baa05542f444dd802e178449f83dd0d7a318412744958aba26121cfc017073e1066240842f0bbe14fc233825b081e35b4289841910d6131417d86da883312fc2c286da880b16e42e18d6c87ff16e412d8058877b01ac03483b118ba1dec4164161897e18942068160873f005c1cf841d0bbe121c6b68c9d09ba0b0402d439f8ee6005c2f0862b073e10642b785df1ada16f42d7860d07de291447e867d0aaa12521cfc017111a0cec2c085c311fa11b465c8353881e10aa19dc4110b05093e46285551195076e24089a8837b0e646b841778bae2392029c24f00a5005e166801681970b9421d811b02ee032a0a5c119094a3092029c5e90bae35f40de87c319be211200bc05303b6052c2b284cd0fc20e6400b85c30ce60d0a0a5c4290295088e0a98aa68297076c2e680530aca19740a585d505a223f42b186190dc615e434583ff11bd076e21480530446052c47e8bf303b5088e21486e682ab29d40aa84730aa22312063c0c70aa21252110c143076d063e2a8889c80a710a40294155918e11cc53a4053831e175447e846d02aa15943f082091a42014c1cf85c5017a2f7c168859b0dae0d4a0aac8fd0296063c168822103b60c1c0aa422185a2063c322814b044215443e088db19c222aa110c8e5108a22ec40186d10f85076e53a8475037b23742a888da831f17cc3738565041234840c782e50dc9063e0a582d111fa109437386e30be6159410482e5015e10140c789d71191063e237818f0e02237c42087bf0dfa1ffc04c8ced18e228741118221143606f420183bd0676076c62446e791fa052c127c6e30aa2093c46d46e584762f7c05e80048dc7237423788c68be723f42f082d10296175453786190be615e420287c517e2237a2f9c5e10baa29bc30c85f306a62fc446e45f3923e11bc375449592a217ca0a5c49502961b862668bf30db503ee07d870f05f21b761cd8389054d1b6e2ef8481085e1b4e242861e834f32340d344998da608e411584988db305bc21b81731901125621484948dab0ab424245e38b8e0b8420d4495829623f416885e308da02042f08a6f092a2ffa369c2cf05b603dc1534499800e0a9c17c41fb83a20734234414b88521b4c16884990296175447e846d03f60d4e39b83530c36139c3df46d385a212643dc41fb85ba07ec18386d2893310a4168814b09320b740fd830711fa11b4369c5df04b62f7c38c8a370d1a11a224cc6d50da60b440a588fd09321b5e36b835317e2075c3b046d78e8a11d451f46d58da60b4447e856306a11b4e168814b080a12642cdc8a914121d6a24cc30704ed125630c84d10ae63302202c8a9121a22920fdc38f0afa094c2a3415580d603d424c815502a207040fd438f85ba08041c784050a510e3e16e82010d72091a0cfc2df033d063e48688b68297052c64d8b3f06fa063c41d87ad07c61faa0c7c14b0aca08246c7821f167e0e2c1ce818f0a1a329c3db85df08760e3a0c7c14b1b1e2cfc1be8c9b0f16087c63887fb07c622d20a5c4950f5a10940a5849505a2063a13bc06b0bbe10bc4dc855b148a096c2cd418f90761fac41c8077085223f423685d5108207745d9818f0ea20334217853f04ee26b443544958da6052c3e087c50f520894683846d1416125417846d385a21b4c455835503ba10a446d46d385a2052c36987f70dae1b5447e846d09da134429f46d783ba1b5621487fe8da7052c1128ba305e20bac2368a268297052c41e814b0f7a052c462814b084a1fec45a86d1844a0a420a5c14b0f5a10940a5883b1086306c3f5414b8da210943dd87c10f8a052c3d446d198e223ec237842914911b362ef8a828d97350c199455792c2155c4c346c7854a26b2038c0f300e11b1640087c107c622e235fcba3043e1afa360c8070f8e1b0445e46c381ae33ec63c46bf8d7e34d2360c07701ae0002185ca9f0a52072418546bf86fa361228ac51502011af642386550aa6217c1df8874845b0e6411646a9847606e234bc4810c6631cc190422d892631741908433086a08b2349c5c50a0a157c13789d7109919f63c9895708ea1e0a32ac861108e0efc43b455799be1f8a116c23d045a00a2287c05905f50e861b2809d0a050c86190832d0b86155a0dcc3210372143c28880e885f703cc3ae4017802e0e8432a83910b9a0cc42e185bd0b6e0bea339c0e71205198624084668caf0e646a3439f873212641c883310b8614441cf4655865a0eec1d083428c6b028c0fd462f8fe21ec2311c93d1321161624c89ad0b0a1dda2f9c78d08de1df2164c389059117264028413054905be21b816e854b10c425f82a48b5b2fac2a3459d808e069a07ec41f010903a607e80e8871b24841d342fb871a0bea2cdc389005100862f4859f00422e8a074c0e9005116161c480f28abb1f744ae8cdf1109))) (q (ReplayFast.packedGroup 6 0x8e4153848d08da174423582c504c613a401c85170a2913a626883b90826021427088fd09d22564338896e8897148c47e844b12d9148e534844b0a46257a1e4c5df0a8e0f24235455d8956098c11c802502020e241db84ab04720094240810089570c0c16784ab076a05fa2abc2530aa512ae16884aa8aa7008467e44d5882210aa255c303059e16ec5258303058a125c16785c501161604236857311fa163c47b40b7816e16341a384f4816f238433e88cb08e21e9a01cc0b704ae00e2230c46108d5125e167826905be0952230c13b08c110d639083610051037e05880df179d0a9e153843486331c3418c44958b720dea095cb7102562ca2237c46f0a6a14e45c5446f96da14cc5bb43e787ce310a20dc7a308361e7a22ac65105b50006016802b000110fe2e2837a886b03a417c40a5814a328a219c2cf05f201245e3441d8bbe178c23382cf05f210ec544441b939e1e621c9c4f507250aa615482da872f10c41cb837306790ffe53685e4877b1a3c352880c85c7021c2fa40ef81de03cc171827b073f0ccc25682a0872f10c437c8804872b09ec13e43938afe2e4a0bfc5bb0bc5018e031817e803b0b7400e4363804a10fa186c1b709a90ae609882b8857b04c440c42a98096194211fc569047d0a961c38a44850f12b466b4277853a0b041434109854a0f4405181090b9109be06181a084b7177c2178481083503c611c80f0849f055462e423d914a28fc5198894846b171429542318a2614aa045c5df04b6022a110c017068d06a618382a70619005618185c7086a10cc00a415587360e2407480591289043e02e826880a7094c010c74d0792320200bc0210aa608d4029801702a9014e01085530aaa005c47282310442014c08781a880a7014c118422180421554118855311ca005c46d826f047a093c0d4806b091e291411084e906fa134455586cf11a108f613780210aaa154c11e88e484df08c4010855508de014c4624231804215542a988e5046223f211ec42f090212ac65c42318ec611cc23a88c507c6236a029cbf3085e014c2ad885301ea0e2415389c6821f01ac0f984c90bbe0e4c22a841d021e35b41b1804b0b39022e2f1830312860be411c86d48043005c1ca82a9057a022c029884917e623a4465839f0041022e00b82bd11d2022c47982a9072a08f411885a30b76171413786f70a8508f600b82bd072a0c1c04582a904ee08f215ec2a9002e0e541de80530cae0af432b88cb077a21242f486bf092d0c36186802300290aa61ca8017093a23cc1cb808b00d60aa446583930aae22f420e88d7080a10b45d784d119710aa600b82a9072a014c1cb808b01de20b43ae839b07fd0e5e1ca801711e60554477806b0846155c45e8d4511ad0aa61ca8017092a022c15483968aaf12741108688892b0e541dec23b092a0c1c1674395802e0ef41ca8557077a35741ca45578dc2022a137c8f30102201c13788a08a7f074461644978bae23ba24ac5c505be0b840a9885887bf0a6404443bd877a014c1ca83990d510ef61de8395002e0f7c26286db01150f8e26286da87bf0e5400b88e10ed2022c0ec847509d613441eec4810a7d0ef600b87c6872b005c47e88cb08e61da20d4c0530352014c1ca8017072f0c1c035849d08aa177c1c9810f083a35b41b18749193a012c27c8684803b0c1c00e871a872b014c1ca81a98a1a0c1c0d488590d760e2c1534395847a15543e08053047a155400b8393148a043c1cb8395049e11bc46d4397872622341c2836306770cec2c0439591b6317c455423d802e1f1c00b805307262914446823d070a0e8c19d816a847b005c1cf823c870b08e450a423d91c2317c458416182c2154c3ed41a9847a06a215ec8e108de232a0b0c7e30aa21f72009c01309720e12045c8e90aa223ba029c08b0c8a058404583951a5e060410f80170846326c02982bd0aa60e5c4238c690b1d0e5e3e188c70dc61b0a15ec21f057a1fcc423888918d21a4a15ec7c711c2232c23786c2811705840458397057a154c1cc80170902055439388d311ba23b46a688ba857b005c0b0808b072e014c15e87f310c21ecc32a8ce8872f12fc4f442bd87321a5a045c01702c205540458553046b28ac4764155993e1b3415e833a8117005c02981550116201c42488cb0f8e22f447986c100ee1d5c1ef8c43077e1a2446b4155909223840aa88ca82c30e5c322839700a605842aa823509261c9c1be86c4846b0e5c02981610aaa1204362823511b622e44738d4d11a10e5e0b083bd08460e5a1dec05302c215541de83dd108e217431783df07720efc344887287bb0ef402981610aaa022c24388010d8a231445c88e70f820df463d807701ae1154268856300010ef61cb816182c219141de4161877a005c2ea805307ba1fcc4238861110a1ecc1f180770a360f7c67286550ab225dc0b043dd802e014c1de85d5100e23a43e388bd11e6089403b8ce507be15641df861711ae13440b043bd802e014c1ee8423077a23f21eec8e9100e093c3e38c1b11790ef600b84950cfa15441c98557092d0e4e2ef8392872f15541de40538596014a1c9ca4504b60e1c1cb8029022e0e4a1dec8db118a210c66f87c0873f093c23788e082ab337c3e34053873e055421186450d0e014a0aac155077a0e643c343bd82aa0e7c240855d077a1c9c110837d0d12) (q (ReplayFast.packedGroup 6 0x84148801c804b135c65086d8804303b424581c6803b007416e80111392020200ec011093200841668021004a1ca400e402587161b2200ec015068a0074013828500ae05ac11088eb004a0df41b98387191a013447885070a3a14842998b9916fe2c2c2ac828b106901361a28b9f173623c429b8618804b004400a801d0042088407d8057004e0a140b5801b084a0d144758089009a00944788507117e0dfc5be85211612087c0aa404d972e3024257402592ce15e44b14021802a00740108057004a08841a287290099015e00a82210e52147a026c4f517360f640268b9d078a127c2d4404d879a16a2012c01d02d500860108729002a042a010c02106ee00742c040218022008401282cf003a015c07d823b0e52013202bc513092a150a026c015044213d428f8345172e264c63a88f6804b171c21f40218e52005400e810b06f2160200ec015002200742d18008803b004424c8025003a27242e385bb05820b34010402f8a3e186200ec01500110046026802f00220a9400e404d8022013401780f1093a01ac00e8025004e0b7400a814b01161a2418283b6809b0134008802f05ba107c0a58324809b00bc0088057002a2234169402f802201a44e485bb05060134211802e80cb15d44b4404d80d20b3400880f100d200bc0d489c905be17142e085c704660a2400a8345023e0b9c315804d00d60e1c110818f0a3e33f427a8b65172e2b6c01e8064831f15bc138829d07da0dea017c01100d208cc4e482df051200541a280f1023e0b9c11082e30a3e01ac0c784f50afe2d9456d802f00cb019431f84a3044e285c1028b7903a62e020c7c01100d208cc4e482df01e20b8c11a41558442147c1a28b6305162022085c22109ea147c60480d281d325344b4406980d226f40348491002101a60088069043e08ec035822111d623d4505848f09b9034e11088f080d3004403482cf05be01ac13482c704aa17142dd85970a8501a616d8c11002a0d14110851f11ee0b3c16f82850b8a14ac27a857f16ca2e04586828b0f5d0046008806905ba080438d89c9047203a2034c0d3062201a414889c880d3034c214801100d208ec00a834501a6121c153841d115a08842bf815480d30054034874500220b3c16d80d3090e042c20e86b509a213ba034c01101a6115403482db002a121c085807d19e60b4a069c729031e08e4119801101a60b7429d40e9824214a2069c0a701d2063c00a8345047600440ff80d304c606ec21982f50a9503a6053801103de0ed40c78233002a0d14074801103fe082c36f8719084a08841e1851f143e1f22074c18f047208cc008801501d207d4050838e83af07640eb8922824f153c3d340e9814e063c131812681a7147c11e84730e6e147c074823d01a60ffa0f7c2a70839049e00a8345031e08ec11981ff04fe02940f7812701d206ea153c17f086509fe0c7801503fe00442ef820b05f2093e2e382e10aae2742105c34505ea10cc0e481ba831f0044167819f055211542e085c500d2063c16682690582095439483b7002a18ac23685810ae61044215804d098223f42c783e6831f01a42e2801504d20abc12a80090b0103a644d818f0a3d0046240820b047208ac12782f901d201641c48777002212142db8cff06f5093e17a86dd063108c63ca81dd0ee9082e167848102fd080e11088f483eb0b7438d8121137507be2f6811c8393088428f417d8a3e055627a8b888217005405285fc814f08843b540a581420b4a045c17d137500e638c8cb3065d005600a82d10072273411083e4802b00541c281a905a208c202dc8f711d6031c2c84039891e005601c8429060600e400a829105f100560fa823b04660c0c01c85d1002a1324162826300b6080c053834c80b7042c0e4401583ea098c0fa803904560054119853d03ea08e401c822b002a0404119830305ea10cc11d821f058a09fc0aa808b014a093c02d40a58c5214fc27c8d6480b702940f7805a814b0c44012862906ca01f41d080a50c26131c5db841b16f6005c49f87a704161e72127c4bd120d05562438038802b13140aa8015147907d62e889430b8a00e42e382df0606080412785bb0b8207d428a8069058a0c0c243808b092d07d616581c9924e07d426482e9185a07240d183f714c90a46243817e80730b4418184ab047600e417c82e102fe16ec2e285c7054e292c1628021002e160414888f6854f16ec2e285c7054d0fc6268861c854f292c23682c50042160415343ef89020e241db403985a200e21a0c4f50c2d014e156830f0bbe014c0b5420382da080a053c2450ae100e62558039014e03941318341076e0e1c21580a3081e1ac21a0c4ab0072095c053830306821ca42b3801707cb13a447b4341895600e4053846d09560c0c39482570ace0a9e2f588f709ea1632093cad916aa049c59a4291818e23aa105c54f0aaa1f94148883084070d0429740c78a9e02de2aa88f0807312ac2ae8203060608cc11d85ed045608e41538263019a087c2e8820b139a0edc1be83a307ca0fbc1f880390cf201f420e844b016e031c3b5420b88da1234235845d09560b1412b8303046608ec2ae82030bda03041e4822b04720a9c10588fd07ce13a627a858e87cf1fa44b489810f4e1d4c4c7420b817a241c1f3820a88d712ac1628257060608cc11d855d040617b406083c90456) (ReplayFast.packedGroup 6 0x13fc0098b03009a2b3c01580a914aa295c04d8199075e2dac2cc866f16ea2db431e863f06d2312c32589dd00f62ddc1ec84d481370ebc02e8b45009a2b3c58f812316520704125801316062dac3378b7516da18f4139832306d2312c23783d6809b0ed408f83b100ba2d1402684fd0136045418d8041000a030208ac09b00ba2d1402684f916e62dc41d88b6b08520c445ba8b6d06d2209435184b3000a047c0818b1f027e20842aa872281372dc41d88b6b01362c7c221804d00ba2d1427c8b7309ca2dd45b688250d4e12dc00b84768137061402e8b45009a13e45b984fd023e0ec45b58191084600145a08b6d036e209461486a306e2331c62680af120e2edc0978166809b047c1d8805d168a013458f8041000a026c0608c2906e202ec08a81730a320b1405c411580ba2d14234840f17a5030608180ff01820c0204dc005033207fc5ed8103022a0b44215404d96e20ec45b5805d168a03340928b2903822f24329886d02661814267804d16de0d7c206809b111901365b880131606047c1ed871317820132099c11f019a01745a28b71024a2ca45e480130e320692009c05d168a04cc0cb8b1f00260f641f483f316de2dac1b581d7159e0ed45b88b6d0802205c550869883af004c1fb805d168a04cc0cb8b1f0336295452b812302622ca45b886790495004e009804504d1004e02e8b450266064c5a0806f032e2c7c059803f07620ed45b58b7116ea2db4221805506d2004a099c05d168a047c0998acf03ae07e427f8b7102622c7c211861483af04cc567805d168a047c52b81c11652048c14d8b1e826701745a2811f007e1a441da800508462dc408a810317922c7c0928b28825f12845b7405d80ba2b3c0978b290252075a009c26314262d7c5b3803d0a360814009412f80ba2b3c0998b1f025e075e1da8b708267017456783b10176047c02e8acf0082001407f8c2906e104b6002810280bb01740ea813316e2088c0b48b6d025a2c7c20a80bb015a047c00281d716d600c434d863a84670014082423186d209d41d2422f816a2ca2115c15f163d089e2738b728447117c20a421388be2ca2105c27b07c108061df82ee81f731bc0ea80fa83fb088439141f58f92035c46641ef904a1a9c25b847c83b300fc30784f083af113c3a1415582aa221a0e3c01910f906ee11088f683730ecc13441a983a2041a0cfc241045e00a2000c00100c1063e02a80730802321a0bfc22502fd060667b828c82ff0014425417d8bbe12120b8cc591896101c52d8bcc82d71cac197416996da101c5b9414b933226044a48d45133503e6240814b01f20e6c48141559122153c445414b85920c7a08ac2170ef62ad2085c1710665042638c846481f720342a08cbe81ef095c65a40f1897e0e5a076c42f0cc10396264826e814312fc26589ac80d3045439f40638d8e26b43bb83730211016e08c87a480af23fc1df890880a7244c49583bf1239011602283de809b24ec49a84710ef100961a18222802b1034215401187320c82002c01108520012008c011061208844718053002a004418480250442147c5fb801106120c1c053403983ae00e40ef87d8804b009416e80110612088447889d711e900e63ba81d70f9d009600282cd007200142e8865d0b26009201cc005059a001416e85f900220c1c00a80250afa15ec14386b917d619b401c4025802a0b74012854680730b740cf832501420a04256400580220c2411088f7002a00441848221000a147c003c3510041001611080110612001c11d8005030200e427a822111e2302419a88f5117e189c6a288d88073001c11d806300d10016003823b000a0e640dc4005809a001c11d800505ba0044183830900ae0e7401c405782420cbc19a8c7501a500e60088307000e08ec0cf82dd002a2efc2b6803880a700541108011061222ca026c0150022001c3b982dd047634d4002830707320132003c0110612001c110805a804f1c643184007800e08cc029802705fd014e2ef8011060e093a013c0070022097400885df060e15242a385c30e9a17f416083c880430884459400780a6005400883090442008428f800704ca0d140b4825904720bdc183830f0a8e10ec2b9874d004e121c31581fd082210ac56e89e717e9014e0088021000e096411c801504420044184851f060e0c3c2a3843b0ae6009c2368481014e233430c859f01e1009e1f88cb88043004400382f304b208e411580150bf2174421a85ad0615001e010802704a2094c00883070bbe001c17f85c705c2154a003c011060e03dc0728053000d009e01089d100ae0bfa010c01500220c2401383070042120423682210a3e23dc05388cd01da03c622387c881db167c4df88f480430044183817f05fe00540088307014a17f4010402780d2009a045c22111d501a600a82dd004a001402bc0e501ee0c3a013c01505ba00441838005009a1204013404d86ba00e66738681048d009e008830705ba001401c8020804b094c1098286804328dc2348adf0b02105c202401d84621d02008c01d08520094008801d0622008416e871b139600e424c8439090e119c23485d309a208841a04025803a0c44010857f002a08841a2817c804300442e880210bf20b74100871b093208e407283608043004401082cf13960be4115823901ca014c24c40218bbe007400885c7004a)))) (q (q (ReplayFast.packedGroup 6 0x43c31d83a9012a11bc06f83f507f60b645b3820505d5043e22186a7096e13b423c410d8c722f6441240b58772040401b8b1f16e2004c05581b1031a139c0f183b10cfe2dac64180b482032b3c05480e196de00dc58f8acf005a004c030863d1896050c5b580b5904a2db2005c3af07d6193c01b8bc3008e0fac1b983a30c9e323405a800b0ada05cc0cf8343077502d61f58868812700dc58f818b016618f40888167036e06d45b98b690826038203dc07b076a2b3a03dc07b16da00dc58f80ad012618f43218c4b096a02d40c2818d1606203c4a984b1025e2daa05ac40d075e2dac05a842b16ea298c08740b58026139427981e303622dca049c0370eaa2c7a03dcb6d076a2b3c0568037163e00b45a08013075e01845b5863d0c82312c62c806f0bf618ec59481cf02d1019e01b8b1f030e02cc0098b7100ce18b40258ace80df0d7c2068037163e19d40ae811305620c72033c037163e02b415c8b6b1772127c19b4043835600dc58f80b31652010c56780ad0bde0ae433a8b6b02ce017624f8bb8808700dc5948b1f0166004c1d88b6b0c5a116c32f4041806e2c7c059840700260c3424f8bb916d600f641286ad0c5900de01b8b6c806300c41264037808200dc021847e806f00dc2118040806f00dc5b78401007900de01b829f16060104272801300ba2ca401e816909f22d1403389391681019e3a7818880bb010c5b580370026304c56786590c7a312c4128b73103a019a01ec03d16e2010c5b5804109ca004c31d86a7096e088423e404d802600aa021c03700262db44a98b0302862dbc1d8804c807b01042498037093a04b201bc05d16d600dc5818197168a06545a081ab008206142728013007a2b3c056807a807b01045b6842300ba2dac1b483b516e2015401b8b03032e2d140ca8b4100de010c020801314aa295c044860f0532284c2788b5f16ce2dcc01e8205104a0bf4351844108b204fc117405d806e2c0c0cb8b45032a2d040d581850082017402fc3b1159d01762728013015a078c33f8641151e017c5af403781262d1402e8acf006e2dac02080b501830ebc5b840b58152061427280130cb2190c25a81e3103e06bc5b9809d16d1024e02e81911682051405a81b3002616d456780130c7a196202ec03700970ec45b54037808213940098037015202ac5678b45076a13e45b88b7316da08840f74037808200dc5b8804b16520ed40c284e500262b3c27f8b4500ba0eb2025c03716e201040c284e50026117c5b9804b159e13fc5a281b100f7078c02ec1310cfd012e249813e806f0df4020804b165200dc033805d159d019e5a0804109ca004c32c8643096a0624095403780962ca41be8185008206445a28b6d06d200dc1ec83db16de017456782bf16e612c467f405d88fe04fa01bc037002604341e78acf088204fa025c04108da0dd40c2805d0d4e012c5b6405d830a0104272801317ae12d42fd83ad168206445a2404b86d200dc2728013104a0e945b98095081213e45bb8b450c6e0a240044041802603040258b6b0082019c0c2810107b20fa45818037021a2b3c09f8b6d1652017403d864d0c92318c0b885fb16e6300c5a0405d8026019c0c2810107b201041f48b0300962dac01b810d159e2db4060813f1652024c055863b168a1a9c0c88bd700b9043632c80a90cd50406020806702022d140cc840d022904065ba8041081a10ac0808b0300962dac0098b6d06d204345b883b5159e196431e8c4b13ba043e2cb8b76821b012c060804100ce0614009846d076e04fc59481ad08d2300c5a085fb0cd2313443d849f1215040652a8a57033a1662033c04100ce0fa414f40678182019c567806b0259019e58180130cb218f462c8067017602f409940678182043c0028b8e8083012c5b580c116de010405d813f159e019c5b8813b16ea04340808043009204d4581410d80962dac0608041027e2b3c0188b6f002606140868b030cb202a41ed866a821b01040338b71017604ec06080050271019e0608041027e019a020cb6f00962dac5ba812116e20434021804100922c0c567813596be146c457412180962dac00983b5159e2db4200852c821b2ca45b7804b16d6004c0338b6d10461a8c353864b17ae17ec5a0810d030a06440ca8b45160600dc0558ba6821b004c5b688230d4e2f5c2fd8b4100962dac0608121028e2d1408683d907b61a44581410d90461a9c25b8013078a127c11082a108fa072c113406788da0edc025c01307622b3c5b6804b1652050c5b7802b10462c0c353895317ae065402e404b82862dbc1d88acf0182012c5a280ad16da2b3c00988230d56191c033404b8176012c09a8232801f312c62c83a5001e04320a2c15f165104fe05d8041026e08ca099c05d165104c63208ce2825f05a431d412b82be2d12093c1270f361e72093c551024d0306060812b16de2dac1b58441187e0674581803707b60e0434c8c4b10462db2095c12b09022dc2095c645018211b43bb8cfe8183050c1d88acf0c8a2db42278b7108a211045b780c116e6103c08ac42b14aa295c2cc40c186da004c17e802b168a1854581409b92fe11ea02ec5fb16810136567802b86da10045518658802701745a2804d159e004c5b8812b026208aa009c01316060134567805d168a047c0158145075e2db40b4823116d500ae0c2805d168a) (q (ReplayFast.packedGroup 6 0x76c1cd802880cf23c4176800e80731d646538750803b00e400e406393c2278c3064061841e083466c8be280bf1a341c68ccf074d01762e289d680b7001401f4057901a226202ac04f000a003406a805501a2033402b86b702c1015e35b89410fbd0156074895512d9013e09387a1016e1e5a026c42f0909012e1108808808f07ac02d4045800a0c52021c76d002e0d1c3b640418862085c031403f8442224201ec5270c0a129a01dcc6106fa34ec1784037885e03e2019c80d0ea100b601688088063015c487400f90c6003c43c402d82fe23aa015c5df04b6120441f401384f20cfc124400f9a8a211a006c88302a9002e28f8b4a8003002c5a2800116de00dc58f801316da1004006800f030a00ac1d88b6b076a2dc431d86a3186218b4057815a80572b3c01b8b1f005a00045b78b6d002625f2007c00d16da002c5a2800116de00dc58f8013001e139427f84f909fa2dc45b98031027a2b3c0158b031046254c3538b6b096e27b2018c00b168a07040008b6f006e2c7c009811d0e3225c434480c516820be42508068801f002c5a2800d038200045b78b6d006e2c7c0098bc903f22b3c0a08b7100562c0c41189530d4e2dac25b8443044211ea006c00d165200045b78b6d104600dc58f80b100022dbc1b6840100261a8c353889317ae0f1c5e685fb129e2dcc5a08b69013e09b452e400d806e2c7c594800116de2db4200801307b200345b583db1606003c567803b0c761a9c3558bd70c8e05245e7400f806e2c7c058800116de10040058b45002600fc3488be9076a06145a08b71036618b4007865e801b2db40068b0300be00040268b6e801b0f640058b45006e295452b89530336011c547860f0cf2166427b80d903720ec40a8400b801606c40008b6f006e2c7c009800d16d600ec0188033076a2b3c5b680ad00c219040c7403396e200045b7800d16d6002c01b8b1f08860dac00982fd16d900c60488031159e00dc58f800d16d600ec0008b6f0016100c00980610c7a312c31d8b6c806300045b7800d16d60dac0058037163e004c1da8b6d10562dc2006c0c1001a002c0d88037163e139c02f802d049a32a40b2400d806e2c7c0c2818d12a62c0a005c00116de002c2008b6c801700345bb803316d206bc0058b7116e600045b78073006e2c7c0188acf005a02b412680410c7e190c151864b096a0fec02181cb16062d0414a81870572323c5b54031801a2ddc0198b6900162dc45b9800116de00dc58f8045007a00c415183fb04c6072c5af8b410166061c1d88b7516d6146c1b583ab104212e4332404596e6105c0058b7103aa00dc58f801314aa295c0558b03007e09cc2cb860f039e2dd4131814f076207645af832d16d610ac28d8ab508861df2018c00d16ee00cc5b4800b16e206bc0008b6f00e6332c325840b0cf6010c5818c870d3a0ec45ba803116d5010e0d78037163e004c0c6807903c20a241a780088083013c020400d80662da415581af00162dc40008b6f00e600dc58f800d159e013c01680ad00833054126400d8096003401ec05516d900360058b7100662da400680ab16062dd401886991896298c5b6403180022dbc1b58037163e110c01d88210702146c1ec804516bd00360008b6f00e606bc1558031159e0dac01b8b1f088600ec0098c87199612ec34e8c9707020f641ed8b03007e1a444948185051218b40068a1303862d9a018c04f015a30540184033813a2dca005cb7316da00045b78037163e117c41180331651000600580011605002e1f4800a80672f643c4400b80662d1403d800a806700dc58f803316d600ec0058a5514ae0004581840d07d213fc2158b6d076a2dd40208b77007a298a020c3e9081a16542c9882f103500f6567801312f1000600583b500ea2b3c0548acf00662dac0058037163e004c5b680010c7a312c62c863b012a05a45e7821280670ebc005c0331606010401f800b07d2021a005c04316e62dc45b68037163e01745a080b300662c0c0098185007a002c5b5404180862dcc02e8b4100662c0c5b883b914aa295c56780e1015a2d1420683e916da019c0c2819b008216644ba4067806e2c7c009895304422dac221809b1049010e0198b0307d2010c00d889e8087019c5b58413006e2c7c02e8b41016600cc5818b710026021c0c2862d0cbe04440218b4507a60d8c24f8167011e06cc15e8b2902b62b3a021c037163e2dc402e8b410166004c31684bb00de073c02140678066002c581405d80662c0c20683e900ba061440d405d80662c0c1f4840d103600cc581805d16e60fa42068b7103262d141e884e7006e2c7c009836706e62dac5b684430651017625880da80672dc401b8b1f00ea00cc02e8b450156063405a8b7300ce2d042588bb916d6110c0368b2901ba1394601406d903a1a54601406780ba2d1405a8b73006e2c7c0c68b710086073c03784bb00cd01765b88037163e004c0368acf0152196406f8b4103160ae4049805d16d5037e0368acf00262dc45b686590c8612dc31f84b30c7a312c1dc810116e600dc58f84b117722dac2218369075211ec508882080db2db45b88037163e004c1d88b6b16ea110c0368b29027a037c5b988250d4630c45de87191681037e09e84f90a322f241e0886d002e1e12036cb6d06d200dc58f844300aa0754019806d002602c40868b73038a) (ReplayFast.packedGroup 6 0x80a05ec2e5021502de3b980d2816b08844a3405984420162018c22100610076110801c816708840fa40b184420ff2057c22118ed02b611084f48157088447c40a98442248a052c2211269028e11088be8143088440a409f8442218a04ec2211225026e1108948812b088449d409384421eaa048c22110ad023e110884e810f0884425407d844221ba03dc221119901e6110883680ef0884414407584422042039c22111c501c611088fe80db0884405406b84422442034c2211145019e110890080c308843e7403b84421f3201bc2210f9100be11087d6805b1dbc042400d84420b440068005005e13d4016850d0076088416884f50ae61434002802f0596033406b80d5006e1dac0f880f715ee34d4305856b034d00b6110800505a200bc006802d019a035c06a803700c21daa016c221059600b2017c02f007d01960b9800e80c710c4007406180d6123c498405f900a003a02cc8f712d623d2000c0011629015e000858a80ab000432e40538002060a023c00114e5011600084f680730004306402d805a0bc2011c00b1185003e007848d139a008c453402f8aea211a011c0230ebe24bc4678489001d008e189800e802f079c65d400f84422362006c06512cd0026110896880030034000800f058a0022007c2d1001b00042d7800f044200341668017148217342e5802c802f00042d78257169d00360068001014a16bc2d582730a8a0b4a007c25d169d003600082c1001316bc19d4001800217342e585d1001e005c006800900aa0bc42e685cb0442003c165802c802f003c11085cd0b960b2c0168058801f0884000800f0b9615fc27a8ab2801f003c2e5822111e200042d585b30b62005c12e82610c22123c4a585010046113408c8a43094a13845ca851f14b214d454a40238b9623c42e685d1001a1dfc01185350aee28ec11289948047293c1128964802f172c47885b3002e112453b851f0072015a00bc5cb0146005a007c00f090e172c0228866802f140427a8a86801f172c11088f10002176424385b303da252c2248113048e13d40174009891e01ac023894b06450006007826700021754542806b048617a2000c023001e099c16885cb11e20b340008a850a6a0024543400f8046172c00782d1002e23c402980590c22015e000853914f5005e02b801700b329341308a8480af0b44007802300a7087c3088268801f0b4416385cb084a123c2d585b30ba216c407e88330232053452180cd09a21384252822111e2147c075800e8047014c247825d05a2097c15786090b6618042e585cf0c0e17444d382550032008c082806303fa015c4fc812300720d143a28a7680af182408e8719088a028c072405384ba219a027c4891185000e1c880f30a220cc400183ba8087329c44c404180ee324a01cc2af03a60a1a01bc7e90aea1f9a01ac5a105aa1694019c91b13aa26fa018c8630f6a01dc3fa402b85ee199c024802b0206071c02c8be50b6e03b2015c2f70732040a014c0d51185009e02b8840803b1f4448981dd1275002e00580290db618140ac825b0056031401c839b02361c64240842f02fa26b41ee83e30dc20e242718bdb05960114110801d0085002e1658035001608fc0208029008a00e4240864508821394110839309ea15fc23b86af1896009c1ea8b9110462e2a013c1430d11002e01c8005009e0104014804507360e242408645085e0884019800b019e00dc06683d5004e07dc13d82c3050d009e47883450a3e019c0078b8305ae00c2005c041044200cc01c8029008a0e6c1c4848103fe00745a9805308a22c5c005801d03fe07dc0228027164a04943b5405380520114002822100720e6c1c486450c3e03fc05f80bd0086028c53c8b51001606fc2f8805280170d140054033844200e40028029008a0e6c1c48481097e26b401980a103fe03fc00e805f09c202fc021c3831376002a019c481135a03341108039000a00a4022864501ce05bc08e80f102ea1a0c1a2851f16962cbc5c281290066010a027c221009e010401c837d11e2324447b404f808200a401c839911d6013c0bb8985140a260a027c1770bd211d402785e6808300a4240842f0bba056430286d280730b2c61481db09021ddc014804108a60a4c1cf82630092087c61f8605085e11fc0ff8159008a001453e80bb00fa00e2020cc3f0c0a05640148c2908fe0b2c0ff8221003a01145a1878703fe011400e8b4d16aa146c4754029948a0b2c014806d071210bc2ad806100d20e54020406981ea081a020c64517e61204020822107320df42178071146e01cc2ee806880e712042178071146e2fcc020864500c200a4110855b006a173c232821909a226343018569094e23c454b814a80e32fcc24080410c8a0184014839906fa10bc2ad80350b9e01c410c8215131a182c30f8663026e09a2038c2210bba177c034c8f111d63244166814a80c30e2421782fb071201c4014838917e612042288069022e01cc030863518d501ce30583f904ed0186065844c805301b41c4842f0ab62fcc2408029037e09f41ab8c99041a03bc030850f01962eec2314029806a0e24217855b0902173c039821110aa00a2039cbf3090201cc08b80e30e9603246124073871208a2037c02903ee24ca036c48103f60b2c224406180c200a201ac5f90c8a17dc2ff8c3f07aa00d4165834480d3))) (q (ReplayFast.packedGroup 6 0x2600b801b00260024212801d00470df41bf82370115007664580708013005c004801b002600742148042803b005c004837d043e35c4045837f044a028421380768013012c272800906fa007400fc21f044a35c4045401d818a0baa00bc017004610a400e800b003d00760028025010e002c212802d00820072016cc8b007500ae212809e804b001442080b5101a002c44c4023802e0014017807d077a002c03340178032005c6458ce10075005e00c8c8b08522262009c5f9002e004c3018586803f01b403a8077012631ba00cc2cd00230014008800300f500460008087006e035c08082ec8017002c04080190c16007c008802300260064101856b005603242168bab02ae0092015c0130032159402d4025877e080451c856080470044001800500f90046001807b0016004c00c85650102182c00f82030ad6180c00880a7091607cc28184d113ea026c071858e803f0364072801581c2003a008c0d50406004c176869f05e20b541be821f13ae34d4069400b801610a400582d1006e01cc6708020801706ec008800b0405004607f80030165002e01a82ed01fd000e2408003001618cc3f081bd00a2144402480ed01760092005c003090210bc0088a3707ba073c0058a3512e2036c20f80f88017001400883dd085e120451b81cf0006177c370801f01161914005817d017619dc2ad842907de0edc20f814306fa114406080cf00a605ea008c01f01a6000c00f8005010e10a4039801101b6134c04c82028023007c005808b187e0df432d804a8007002c00f800308fe08b41be808b0832034c002802c8007000c1ee864506a5000e01184810016191400f8005007235744f48c070022023430580db00a2087c1018015007a027c0188003077e00ac583403d9876008a01cc005003e002c0458023019a00fc069808b018e262a011c01f0016120431989a901160df4002802301a600b62838521192202c2011c48112e2036c2178a35146e0f740e7840f01f1007e01e85dd0d421774241804c8037037400f8023003627d4101401b8046133400f860b0032037403388a50672006a011c4cf0c1600640388c8b0139006e30d859f0035007e26480dd09a6182c00c8899191602a200dcbaf040500660098017040600b40dd8575019609ac05e82088027002400f84c90116000410e846d0072038400980230ae200642e382dd001e03d444f801b1b1202245118cc680330384264832f06662f7c15b80190112068c0f4828e807300e4064802d0002022c10e80390992089423682f1136203342218971014900e60458203005a0efc01c82250d660bac13585a705aa1b2a01cc203077e022c2148a6100b500b6000804a8047018c02f80f5138203bc6a9401f80020f8200bc00100a9004e07080090026039407b40138012004c2fc80dd0072000400b800f06b213ec0d182b3003e0ccc0fb80f10111007e62a80f1020e06fa00bc009002600042e380df06662f7c10583d08027037407780fc80130204000c017059600040b684488003002c00f824704d609e405b808b0bf2004c000801701c20024101816d02ae2eac1ad821b01c50026101842d0bb6002200fc01701c2007c216807a803f0b74043801706560b54070815704060bac5d5821f003e028a00bc0130bf2000405b808b002e008c124826b040614240168056804717e400980010596008c0e88881066a26ec1a585bb0b8a0aec2a680d3015a3022011c00b004500b62b780448047004c165804703e600b401189bb0b760b9464040578abe28bc0714047802613240d082b3005a008c16589bb0b760b741728461020900b600981cd02c5008e00984c90b8e0ccc13d802303d2108415982ac8047171c16589ba802f004c26480fd0026132401181a3002e1324124832f04f2171c06180ef001d008e00984c900fe008c077804701d600b2023c013099201fc00b802380ca003c06f806e802f004c16580ef0352008a009c0170026015c21280850c55004e166801701ba0384009801701ba0384315804700b20924297832f04f20a5c2e382e50346069407a800f113e104c00d81e50016041202cc01701ba03840118297064e05ac0d140238406037407083330b8e16ec2e280f5001e0ee407485bf19da0aec2a680d2802f0b340dd80230b12016402b80170c55016605b808b040615d402c82b5012901661018d4d0145008e039802300b2015c165862a8047055c2128023012a134c0058bf90149008e10183bf0952361c011401380260364073800e802f133c041801700260912042c4cf0106005c0708525002602e404280f301ed03a624d824881cf039c0748084816f02dc3c382cd0a6202b4101850b0f02054c22b80bc81ef038406e80f6808b0114292407988e2319a01fc079165600fa080c1bb0b4a0b542d08033040503fe002808681c715d404d405381c6014a060c2030a1214846c080c081fb036400740f9893e138a007c36f001d03de1a4800e81eb0cf400740f38796003a078c3cd001d03be26c800e81d7136c00740e989be003a073c4e1001d039626b800e81c705e400740e182ea003a06fc43d001d0376261800e81b712fc00740d9886e003a068ccef00f5033e51284e28197157c2828180803b027400e83548193001404f40938126077403a40c585ae01a2060c09f044a028205fc0d3143a) (q (ReplayFast.packedGroup 4 0x8403c80190047008c012800303be047c46584710e2e26bc268800e804b008c00888e080470044011892f004e11b401482e705da00942d282d50b4200cc46f4027800600444978c671185002e00181df112e11c40058894801f0364015800d0c0a008c084800e802f000c00b401584ba0052012c025004d00260048444805b00243a2400199de0002015c48d000100a65f78000804b188400040238bba0002010c0091149007e00481fe803b00243ad401b801220e200cc009115100360ac80008017002c00687bc80172f2c00584ec802f003439e40158e520002009c313000100462448000801b0004027800919c22292005c0d909a2134c06e80148013299c000400780522102000c003000e0004006858e800f06ec1688001800e002402d800b0002001c00480af101a0044035400b800e0004004805b015e2034005806a801328ac10140018012000400540098042072403480ff003603ea003c005010e002418b81c9000d0026004801b002601a2004c017001600240338cdb0075005e010801903920d42004c009002e01d445284250046027200bc009000a02441be80170036004c055801f194d005e002800901220a2445280611962002c055400981a2005c00d8013000a0df4004808f067200741bf808b167e02fa00ec0050055) (ReplayFast.packedGroup 3 0x100260044002800700061d841a88ce1005a020439d400380060014003876719161d643b9892d00ba1d92002c0070039000e0088007000600143b180970eca003430280090b8600545a74005800e1da2001c007000a002c001875102061d8c00b80d719b6004400f8c710a3600743b081dd1639002e39d8007800a000c005800f00320354010801117ee001a005c003001e006406a80210672004400180d50042002c003400f8022000c420811f003620f40ef847109d6210426884d3001d0026015817d001228da00cc00500320044420892f0036006600880030046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23766 : (runProg 6 (evenMask 217) (s23766,get4 s23766 0) p23766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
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
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h46 h54 h58 h61 h63 h64 h69 h84 h88 h91 h94 h99 h100 h104 h107 h116 h117 h127
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u88 (R u71 Z370 71) 88) 104)
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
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
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s23766 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5216 u27 27) u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,Z6204,Z811,Z811⟩,(R u7 Z1990 7),(R u126 Z3200 126)⟩,⟨⟨Z291,Z5401,Z291,Z291⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z6554 u28 28),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R u107 (R u100 Z2270 100) 107),Z3472⟩,⟨⟨Z488,Z5549,Z488,Z488⟩,⟨(R Z1340 u94 94),Z6937,(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u104 Z2500 104),(R (R Z4343 u27 27) u91 91)⟩,⟨⟨(R Z650 u69 69),Z5835,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1734 u36 36),Z7659,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R (R Z2873 u117 117) u127 127),(R Z4864 u117 117)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5287,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z869,Z6284,Z869,Z869⟩,(R u104 Z2064 104),(R u126 Z3302 126)⟩,⟨⟨(R u71 Z330 71),(R (R Z5428 u27 27) u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R Z6644 u99 99),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2310,Z3642⟩,⟨⟨Z547,(R Z5634 u117 117),Z547,Z547⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z7128 u28 28),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4622⟩,⟨⟨(R Z701 u94 94),Z5968,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1758,(R u57 Z2941 57),Z4895⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5320 u27 27) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z909,(R Z6362 u28 28),Z909,Z909⟩,Z2136,Z3353⟩,⟨⟨(R u65 Z422 65),(R (R Z5465 u27 27) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u88 (R u84 Z1209 84) 88),Z6749,(R u88 (R u84 Z1209 84) 88),(R u88 (R u84 Z1209 84) 88)⟩,(R u126 Z2382 126),Z3974⟩,⟨⟨Z579,Z5741,Z579,Z579⟩,⟨Z1582,(R Z7322 u28 28),Z1582,Z1582⟩,Z2657,Z4749⟩,⟨⟨(R u71 Z736 71),Z6052,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1885,(R u121 Z2960 121),(R (R Z4960 u27 27) u91 91)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5370,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u88 (R u84 Z1007 84) 88),Z6428,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,(R u107 (R Z2236 u99 99) 107),Z3413⟩,⟨⟨Z469,(R (R Z5491 u27 27) u91 91),Z469,Z469⟩,⟨(R u121 Z1271 121),Z6884,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u107 Z2440 107),Z4190⟩,⟨⟨Z615,Z5780,Z615,Z615⟩,⟨(R u88 Z1650 88),(R Z7527 u28 28),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z4806 u27 27) u91 91)⟩,⟨⟨Z779,(R Z6130 u28 28),Z779,Z779⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),Z3071,(R Z5047 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5220 u27 27) u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z828 1),Z6212,(R u1 Z828 1),(R u1 Z828 1)⟩,(R u7 Z1996 7),(R u126 Z3205 126)⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z5409,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1076,(R Z6568 u28 28),Z1076,Z1076⟩,(R u107 Z2274 107),Z3501⟩,⟨⟨Z492,Z5564,Z492,Z492⟩,⟨(R u84 Z1435 84),Z7001,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u57 Z2512 57),(R (R Z4362 u27 27) u91 91)⟩,⟨⟨Z654,Z5845,Z654,Z654⟩,⟨(R u100 Z1740 100),(R Z7740 u28 28),(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2878,Z4877⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5296,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z891 84),Z6300,(R u84 Z891 84),(R u84 Z891 84)⟩,(R u104 (R u100 Z2073 100) 104),(R u126 Z3306 126)⟩,⟨⟨(R u7 Z335 7),(R (R Z5436 u27 27) u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R Z6668 u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z3649⟩,⟨⟨Z553,(R Z5647 u117 117),Z553,Z553⟩,⟨Z1487,(R Z7217 u28 28),Z1487,Z1487⟩,(R Z2608 u116 116),(R Z4658 u117 117)⟩,⟨⟨Z705,(R Z5992 u28 28),Z705,Z705⟩,(R (R Z1789 u36 36) u43 43),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z4922 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5324 u27 27) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z940 u20 20),Z6380,(R Z940 u20 20),(R Z940 u20 20)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3372⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5469 u27 27) u91 91) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u88 Z1217 88),(R Z6762 u116 116),(R u88 Z1217 88),(R u88 Z1217 88)⟩,(R u126 Z2390 126),Z3998⟩,⟨⟨Z584,Z5750,Z584,Z584⟩,⟨(R Z1603 u127 127),(R Z7421 u116 116),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R (R Z2663 u99 99) u116 116),Z4777⟩,⟨⟨(R u71 Z745 71),Z6072,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1897,(R u121 Z2964 121),(R (R Z4964 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z5377,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z6456 u28 28),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R u107 (R Z2240 u99 99) 107),Z3424⟩,⟨⟨Z476,(R (R Z5496 u27 27) u91 91),Z476,Z476⟩,⟨Z1296,Z6888,Z1296,Z1296⟩,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R Z4254 u27 27) u91 91)⟩,⟨⟨Z623,Z5786,Z623,Z623⟩,⟨(R u1 Z1663 1),(R Z7588 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 Z2813 126),(R (R Z4810 u27 27) u91 91)⟩,⟨⟨Z788,Z6160,Z788,Z788⟩,(R u104 Z1954 104),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z5054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5245,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),Z6240,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u104 (R u71 Z2013 71) 104),(R u63 Z3229 63)⟩,⟨⟨(R u7 Z305 7),Z5415,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R (R Z1102 u24 24) u30 30) u54 54) u150 150),Z6592,(R (R (R (R Z1102 u24 24) u30 30) u54 54) u150 150),(R (R (R (R Z1102 u24 24) u30 30) u54 54) u150 150)⟩,(R u107 Z2278 107),Z3519⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z5584,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1439,(R Z7043 u28 28),Z1439,Z1439⟩,(R u121 Z2542 121),Z4462⟩,⟨⟨Z679,(R Z5853 u117 117),Z679,Z679⟩,⟨Z1746,(R Z7758 u28 28),Z1746,Z1746⟩,(R (R (R (R (R Z2904 u24 24) u40 40) u54 54) u64 64) u184 184),(R Z4885 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5305,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z899,Z6320,Z899,Z899⟩,(R u121 Z2115 121),Z3319⟩,⟨⟨(R u1 Z389 1),(R (R Z5440 u27 27) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u88 (R u71 Z1163 71) 88),Z6708,(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,Z2336,Z3727⟩,⟨⟨Z561,(R Z5713 u117 117),Z561,Z561⟩,⟨(R Z1497 u94 94),(R (R Z7250 u28 28) u99 99),(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2613,Z4686⟩,⟨⟨(R u7 Z714 7),Z6020,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u104 (R u100 Z1857 100) 104),(R u121 Z2952 121),Z4946⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5344,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z947 84),Z6400,(R u84 Z947 84),(R u84 Z947 84)⟩,Z2180,Z3378⟩,⟨⟨Z452,(R (R Z5482 u27 27) u91 91),Z452,Z452⟩,⟨(R u88 (R u84 Z1226 84) 88),Z6814,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,Z2401,Z4026⟩,⟨⟨Z596,Z5768,Z596,Z596⟩,⟨(R (R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64) u160 160),(R Z7447 u28 28),(R (R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64) u160 160)⟩,Z2668,(R (R Z4784 u27 27) u91 91)⟩,⟨⟨(R u71 Z751 71),Z6100,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1920 u69 69) u117 117),(R u126 (R u121 Z2998 121) 126),Z5010⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5390,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,Z6472,Z1044,Z1044⟩,Z2255,Z3441⟩,⟨⟨Z480,(R (R Z5501 u27 27) u91 91),Z480,Z480⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6893,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R u104 Z2482 104),Z4302⟩,⟨⟨Z631,Z5823,Z631,Z631⟩,⟨(R u1 Z1678 1),(R Z7593 u28 28),(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R Z2821 u117 117),(R Z4834 u117 117)⟩,⟨⟨Z796,Z6176,Z796,Z796⟩,(R u104 Z1962 104),Z3120,Z5202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5270,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),Z6260,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u104 (R u100 Z2057 100) 104),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u7 Z317 7),(R (R Z5424 u27 27) u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u88 Z1114 88),Z6620,(R u88 Z1114 88),(R u88 Z1114 88)⟩,(R u100 Z2283 100),Z3632⟩,⟨⟨(R u107 Z526 107),(R Z5613 u117 117),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1458,Z7073,Z1458,Z1458⟩,Z2560,Z4558⟩,⟨⟨Z691,Z5866,Z691,Z691⟩,⟨(R u100 Z1752 100),(R Z7776 u99 99),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u104 (R u88 Z2920 88) 104),(R Z4890 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5314 u27 27) u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z904 84),Z6348,(R u84 Z904 84),(R u84 Z904 84)⟩,(R u121 (R u107 Z2123 107) 121),Z3326⟩,⟨⟨(R u1 Z405 1),(R (R Z5458 u27 27) u91 91),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1171 71),Z6731,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2346,Z3823⟩,⟨⟨Z575,Z5735,Z575,Z575⟩,⟨(R u63 Z1557 63),(R (R Z7276 u99 99) u116 116),(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2623,Z4722⟩,⟨⟨(R u7 Z722 7),Z6036,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1871,(R u121 Z2956 121),(R (R Z4953 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5363,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z998 84),Z6414,(R u84 Z998 84),(R u84 Z998 84)⟩,Z2187,Z3385⟩,⟨⟨Z460,(R (R Z5486 u27 27) u91 91),Z460,Z460⟩,⟨(R u57 Z1244 57),(R (R Z6846 u28 28) u116 116),(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2429,Z4054⟩,⟨⟨Z603,Z5772,Z603,Z603⟩,⟨Z1638,(R (R Z7472 u99 99) u116 116),Z1638,Z1638⟩,Z2735,(R (R Z4799 u27 27) u91 91)⟩,⟨⟨Z771,Z6110,Z771,Z771⟩,Z1924,(R u63 (R u57 Z3029 57) 63),Z5040⟩⟩,⟨⟨⟨Z268,Z5395,Z268,Z268⟩,⟨Z1051,(R Z6536 u28 28),Z1051,Z1051⟩,(R (R Z2264 u36 36) u43 43),Z3447⟩,⟨⟨Z484,Z5519,Z484,Z484⟩,⟨(R Z1336 u94 94),Z6898,(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u104 Z2489 104),(R (R Z4327 u27 27) u91 91)⟩,⟨⟨Z644,Z5829,Z644,Z644⟩,⟨(R u65 Z1704 65),Z7604,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u63 Z2836 63),Z4857⟩,⟨⟨(R Z806 u72 72),(R Z6194 u28 28),(R Z806 u72 72),(R Z806 u72 72)⟩,Z1968,(R u126 (R u121 Z3157 121) 126),(R (R Z5211 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5217 u27 27) u91 91),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R Z6206 u99 99),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u7 Z1992 7),(R u126 Z3201 126)⟩,⟨⟨Z293,Z5403,Z293,Z293⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z6560 u28 28),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,(R u107 Z2271 107),Z3489⟩,⟨⟨Z489,Z5560,Z489,Z489⟩,⟨(R u84 Z1431 84),(R Z6961 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2503,(R (R Z4346 u27 27) u91 91)⟩,⟨⟨(R Z651 u69 69),Z5838,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1735 u36 36),(R Z7735 u28 28),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R (R Z2875 u117 117) u127 127),Z4865⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5290,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z881,(R Z6288 u116 116),Z881,Z881⟩,(R u104 (R u100 Z2067 100) 104),(R u126 Z3303 126)⟩,⟨⟨(R u71 Z331 71),(R (R Z5429 u27 27) u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),(R (R Z6648 u99 99) u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2313,Z3644⟩,⟨⟨Z548,Z5636,Z548,Z548⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z7133 u28 28),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),Z4630⟩,⟨⟨(R Z702 u94 94),Z5980,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1763,(R u57 Z2945 57),(R Z4898 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5321 u27 27) u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z910,(R Z6364 u28 28),Z910,Z910⟩,Z2151,Z3355⟩,⟨⟨(R u65 Z424 65),(R (R Z5466 u27 27) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u88 Z1212 88),Z6751,(R u88 Z1212 88),(R u88 Z1212 88)⟩,(R u126 Z2384 126),Z3982⟩,⟨⟨Z580,Z5744,Z580,Z580⟩,⟨(R Z1600 u91 91),(R Z7401 u28 28),(R Z1600 u91 91),(R Z1600 u91 91)⟩,(R (R Z2660 u99 99) u116 116),Z4773⟩,⟨⟨(R u71 Z739 71),Z6056,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1888,(R u121 Z2961 121),(R (R Z4961 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z5371,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z6440,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,(R u107 (R Z2237 u99 99) 107),Z3415⟩,⟨⟨Z470,(R (R Z5492 u27 27) u91 91),Z470,Z470⟩,⟨(R u121 Z1279 121),Z6885,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2451 u127 127),Z4214⟩,⟨⟨Z618,Z5781,Z618,Z618⟩,⟨(R u88 Z1652 88),Z7531,(R u88 Z1652 88),(R u88 Z1652 88)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z4807 u27 27) u91 91)⟩,⟨⟨Z780,(R Z6132 u28 28),Z780,Z780⟩,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z3079,Z5048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5233,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z830 1),Z6224,(R u1 Z830 1),(R u1 Z830 1)⟩,(R u7 Z1997 7),(R u126 Z3207 126)⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z5410,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1082,Z6572,Z1082,Z1082⟩,(R u107 Z2275 107),Z3503⟩,⟨⟨Z493,(R Z5577 u117 117),Z493,Z493⟩,⟨Z1436,(R Z7002 u99 99),Z1436,Z1436⟩,(R u57 Z2518 57),Z4430⟩,⟨⟨Z657,(R Z5847 u117 117),Z657,Z657⟩,⟨(R u100 Z1741 100),(R (R Z7753 u28 28) u99 99),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z4879 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5299 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z892 84),Z6304,(R u84 Z892 84),(R u84 Z892 84)⟩,(R u104 (R Z2080 u72 72) 104),(R Z3315 u127 127)⟩,⟨⟨(R u7 Z336 7),(R (R Z5437 u27 27) u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),Z6672,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3651⟩,⟨⟨Z555,(R Z5648 u117 117),Z555,Z555⟩,⟨Z1490,(R Z7220 u99 99),Z1490,Z1490⟩,(R Z2610 u116 116),Z4666⟩,⟨⟨(R u7 Z707 7),Z5996,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z1790 u36 36) u43 43),(R u121 Z2949 121),Z4935⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5325 u27 27) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z941 u20 20) u27 27),Z6392,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3373⟩,⟨⟨Z436,(R (R Z5470 u27 27) u91 91),Z436,Z436⟩,⟨(R u88 (R u84 Z1219 84) 88),(R Z6783 u28 28),(R u88 (R u84 Z1219 84) 88),(R u88 (R u84 Z1219 84) 88)⟩,(R u126 Z2391 126),Z4006⟩,⟨⟨Z591,Z5761,Z591,Z591⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z7444 u28 28),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,(R (R Z2664 u99 99) u116 116),(R Z4780 u117 117)⟩,⟨⟨(R u71 Z746 71),(R Z6076 u99 99),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1899,(R u126 (R u121 Z2992 121) 126),(R Z4975 u117 117)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z5378 u117 117),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1023,Z6460,Z1023,Z1023⟩,(R u107 (R Z2241 u99 99) 107),Z3425⟩,⟨⟨Z477,(R (R Z5497 u27 27) u91 91),Z477,Z477⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6889,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z4274⟩,⟨⟨Z625,(R Z5819 u117 117),Z625,Z625⟩,⟨(R u1 Z1666 1),(R Z7589 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 Z2815 126),(R (R Z4811 u27 27) u91 91)⟩,⟨⟨Z790,Z6168,Z790,Z790⟩,Z1957,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z5193 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5261,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z6244,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2018 71),(R u63 Z3230 63)⟩,⟨⟨(R u7 Z306 7),(R (R Z5418 u27 27) u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u88 Z1103 88),(R Z6596 u116 116),(R u88 Z1103 88),(R u88 Z1103 88)⟩,(R u100 Z2279 100),Z3524⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z5606,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R u84 Z1440 84),Z7049,(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u121 Z2547 121),Z4514⟩,⟨⟨Z680,Z5855,Z680,Z680⟩,⟨(R u100 Z1749 100),(R Z7765 u28 28),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u104 Z2907 104),Z4886⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5307 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z901 84),(R Z6324 u99 99),(R u84 Z901 84),(R u84 Z901 84)⟩,(R u121 Z2117 121),Z3322⟩,⟨⟨(R u1 Z392 1),(R (R Z5441 u27 27) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u88 (R u71 Z1165 71) 88),(R Z6710 u116 116),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,Z2342,Z3729⟩,⟨⟨Z564,Z5714,Z564,Z564⟩,⟨(R Z1498 u94 94),(R Z7253 u28 28),(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2619,Z4698⟩,⟨⟨(R u7 Z716 7),Z6028,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u100 Z1859 100),(R u121 Z2953 121),Z4949⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5348 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z950 84),Z6404,(R u84 Z950 84),(R u84 Z950 84)⟩,Z2183,Z3380⟩,⟨⟨Z453,(R (R Z5483 u27 27) u91 91),Z453,Z453⟩,⟨(R u88 (R Z1232 u72 72) 88),(R Z6839 u28 28),(R u88 (R Z1232 u72 72) 88),(R u88 (R Z1232 u72 72) 88)⟩,(R u63 Z2404 63),Z4030⟩,⟨⟨Z597,Z5769,Z597,Z597⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z7449 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,Z2671,Z4788⟩,⟨⟨Z754,Z6102,Z754,Z754⟩,(R (R Z1921 u69 69) u117 117),Z3018,Z5013⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5391,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,Z6484,Z1046,Z1046⟩,Z2258,Z3443⟩,⟨⟨Z481,(R (R (R Z5503 u27 27) u91 91) u117 117),Z481,Z481⟩,⟨Z1316,(R Z6894 u99 99),Z1316,Z1316⟩,(R u104 Z2485 104),Z4306⟩,⟨⟨Z632,(R Z5824 u117 117),Z632,Z632⟩,⟨(R u65 Z1692 65),(R Z7594 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2825,Z4835⟩,⟨⟨Z797,Z6182,Z797,Z797⟩,(R u104 Z1963 104),(R Z3121 u116 116),Z5205⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5273 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),Z6264,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u104 Z2058 104),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z327 71),(R (R Z5425 u27 27) u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u88 Z1118 88),Z6628,(R u88 Z1118 88),(R u88 Z1118 88)⟩,(R u100 Z2285 100),Z3633⟩,⟨⟨(R u107 Z532 107),Z5614,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1459,Z7078,Z1459,Z1459⟩,Z2576,Z4562⟩,⟨⟨Z693,(R Z5869 u117 117),Z693,Z693⟩,⟨(R u100 Z1753 100),(R Z7781 u99 99),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u104 (R u88 Z2924 88) 104),Z4891⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5316 u27 27) u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z905 84),Z6350,(R u84 Z905 84),(R u84 Z905 84)⟩,(R u121 (R u107 Z2125 107) 121),Z3327⟩,⟨⟨(R u65 Z415 65),(R (R Z5459 u27 27) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1172 71),Z6733,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2347,Z3854⟩,⟨⟨Z576,Z5736,Z576,Z576⟩,⟨(R u63 Z1562 63),(R Z7277 u99 99),(R u63 Z1562 63),(R u63 Z1562 63)⟩,Z2629,(R (R Z4736 u27 27) u91 91)⟩,⟨⟨(R u7 Z723 7),Z6040,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1876,(R u121 Z2957 121),(R (R Z4955 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5366,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z999 84),Z6416,(R u84 Z999 84),(R u84 Z999 84)⟩,Z2188,Z3386⟩,⟨⟨Z461,(R (R Z5488 u27 27) u91 91),Z461,Z461⟩,⟨(R u57 Z1254 57),Z6855,(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2431,Z4058⟩,⟨⟨Z605,Z5774,Z605,Z605⟩,⟨Z1639,(R Z7484 u116 116),Z1639,Z1639⟩,Z2738,(R (R Z4800 u27 27) u91 91)⟩,⟨⟨Z772,Z6112,Z772,Z772⟩,Z1931,(R u121 Z3046 121),Z5042⟩⟩,⟨⟨⟨Z269,Z5398,Z269,Z269⟩,⟨Z1054,(R (R Z6542 u28 28) u99 99),Z1054,Z1054⟩,(R (R Z2266 u36 36) u43 43),Z3469⟩,⟨⟨Z485,Z5537,Z485,Z485⟩,⟨(R Z1337 u94 94),(R Z6899 u116 116),(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2490,(R (R Z4330 u27 27) u91 91)⟩,⟨⟨(R Z646 u69 69),Z5830,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1706 u99 99),(R (R Z7650 u28 28) u116 116),(R Z1706 u99 99),(R Z1706 u99 99)⟩,Z2857,Z4860⟩,⟨⟨(R Z808 u72 72),(R Z6196 u28 28),(R Z808 u72 72),(R Z808 u72 72)⟩,Z1969,(R u126 Z3195 126),(R (R Z5212 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5218 u27 27) u91 91) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R Z6208 u99 99),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u7 Z1993 7),(R u126 Z3202 126)⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z5405,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z6562 u28 28) u116 116),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R u107 Z2272 107),Z3498⟩,⟨⟨Z490,Z5561,Z490,Z490⟩,⟨Z1432,(R Z6992 u28 28),Z1432,Z1432⟩,Z2507,(R (R Z4350 u27 27) u91 91)⟩,⟨⟨Z652,Z5840,Z652,Z652⟩,⟨(R Z1736 u36 36),(R Z7737 u28 28),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R Z2876 u127 127),Z4866⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5292,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,Z6292,Z882,Z882⟩,(R u104 (R u100 Z2068 100) 104),(R u126 Z3304 126)⟩,⟨⟨(R u71 Z332 71),(R (R Z5433 u27 27) u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),(R Z6652 u99 99),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3645⟩,⟨⟨Z550,(R Z5639 u117 117),Z550,Z550⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z7192 u28 28),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2605,Z4642⟩,⟨⟨(R Z703 u94 94),Z5984,(R Z703 u94 94),(R Z703 u94 94)⟩,(R (R Z1787 u36 36) u43 43),(R u57 Z2946 57),(R Z4899 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5322 u27 27) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z915,Z6368,Z915,Z915⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3357⟩,⟨⟨(R u65 Z427 65),(R (R Z5467 u27 27) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z6754 u28 28),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,(R u126 Z2386 126),Z3986⟩,⟨⟨Z581,Z5745,Z581,Z581⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z7413 u28 28),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,(R Z2661 u116 116),Z4774⟩,⟨⟨(R u71 Z740 71),(R Z6064 u28 28),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1893,(R u121 Z2962 121),(R (R (R Z4962 u27 27) u91 91) u117 117)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z5374,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1010 84),(R Z6444 u116 116),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u107 Z2238 107),Z3420⟩,⟨⟨Z472,(R (R Z5494 u27 27) u91 91),Z472,Z472⟩,⟨(R u121 Z1280 121),Z6886,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2454,Z4234⟩,⟨⟨Z620,(R Z5783 u117 117),Z620,Z620⟩,⟨(R Z1655 u94 94),Z7538,(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u126 Z2809 126),(R (R Z4808 u27 27) u91 91)⟩,⟨⟨Z785,Z6136,Z785,Z785⟩,(R u104 Z1951 104),(R (R (R Z3092 u58 58) u64 64) u188 188),Z5049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5243 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z6232,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u104 (R u71 Z2007 71) 104),(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨(R Z298 u69 69),(R Z5412 u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R (R (R Z1098 u24 24) u30 30) u54 54) u150 150),(R Z6576 u99 99),(R (R (R (R Z1098 u24 24) u30 30) u54 54) u150 150),(R (R (R (R Z1098 u24 24) u30 30) u54 54) u150 150)⟩,(R u107 (R u100 Z2276 100) 107),Z3505⟩,⟨⟨(R Z514 u27 27),Z5578,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u84 Z1437 84),Z7008,(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u121 Z2535 121),Z4450⟩,⟨⟨Z663,(R Z5848 u117 117),Z663,Z663⟩,⟨Z1743,(R Z7755 u28 28),Z1743,Z1743⟩,(R (R (R (R Z2900 u24 24) u54 54) u64 64) u184 184),Z4883⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5301,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z894 84),(R Z6312 u28 28),(R u84 Z894 84),(R u84 Z894 84)⟩,(R u57 Z2089 57),Z3317⟩,⟨⟨(R u7 Z339 7),(R (R Z5438 u27 27) u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u88 (R u71 Z1158 71) 88),Z6692,(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,Z2325,Z3663⟩,⟨⟨Z557,Z5710,Z557,Z557⟩,⟨(R Z1495 u94 94),Z7223,(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2611,Z4674⟩,⟨⟨(R u7 Z710 7),(R Z6004 u99 99),(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1791 u43 43),(R u121 Z2950 121),(R (R Z4937 u27 27) u91 91)⟩⟩,⟨⟨⟨Z88,Z5337,Z88,Z88⟩,⟨(R (R Z942 u20 20) u27 27),(R Z6394 u116 116),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,Z2171,Z3375⟩,⟨⟨Z440,(R (R Z5471 u27 27) u91 91),Z440,Z440⟩,⟨(R u88 (R u84 Z1221 84) 88),Z6789,(R u88 (R u84 Z1221 84) 88),(R u88 (R u84 Z1221 84) 88)⟩,(R u126 Z2393 126),Z4010⟩,⟨⟨Z594,Z5765,Z594,Z594⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z7445 u28 28),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,(R Z2665 u99 99),Z4781⟩,⟨⟨(R u71 Z748 71),Z6080,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1902,(R u126 (R u121 Z2996 121) 126),Z4977⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5379,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1025,Z6464,Z1025,Z1025⟩,Z2242,Z3427⟩,⟨⟨Z478,(R (R (R Z5499 u27 27) u91 91) u117 117),Z478,Z478⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6891 u28 28),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z4286⟩,⟨⟨Z628,Z5820,Z628,Z628⟩,⟨(R u1 Z1672 1),(R (R Z7590 u28 28) u99 99),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z2816 126),Z4824⟩,⟨⟨Z791,Z6172,Z791,Z791⟩,Z1959,(R Z3118 u116 116),Z5200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5266,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),Z6248,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u71 Z2019 71),(R u63 Z3231 63)⟩,⟨⟨(R u7 Z315 7),(R (R Z5421 u27 27) u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u88 Z1105 88),Z6598,(R u88 Z1105 88),(R u88 Z1105 88)⟩,Z2281,Z3609⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z5609,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R Z1443 u91 91),Z7059,(R Z1443 u91 91),(R Z1443 u91 91)⟩,(R u121 Z2548 121),Z4526⟩,⟨⟨Z683,Z5860,Z683,Z683⟩,⟨(R u100 Z1750 100),(R (R Z7768 u28 28) u116 116),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u104 Z2912 104),Z4887⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5308 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z902 84),Z6328,(R u84 Z902 84),(R u84 Z902 84)⟩,(R u121 Z2119 121),Z3323⟩,⟨⟨(R u1 Z398 1),(R (R Z5454 u27 27) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),(R Z6712 u116 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2344,Z3752⟩,⟨⟨Z573,Z5715,Z573,Z573⟩,⟨Z1553,(R (R Z7255 u28 28) u116 116),Z1553,Z1553⟩,Z2620,Z4702⟩,⟨⟨(R u7 Z719 7),Z6030,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u104 (R u100 Z1862 100) 104),(R u121 Z2954 121),Z4950⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5349,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z969 u91 91),(R Z6410 u28 28),(R Z969 u91 91),(R Z969 u91 91)⟩,Z2185,Z3382⟩,⟨⟨Z456,(R (R (R Z5484 u27 27) u91 91) u117 117),Z456,Z456⟩,⟨Z1235,(R (R Z6841 u28 28) u99 99),Z1235,Z1235⟩,(R Z2423 u43 43),Z4038⟩,⟨⟨Z598,(R Z5770 u117 117),Z598,Z598⟩,⟨(R (R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64) u160 160),(R (R Z7451 u28 28) u116 116),(R (R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64) u160 160)⟩,Z2677,Z4791⟩,⟨⟨Z758,Z6104,Z758,Z758⟩,(R (R Z1922 u69 69) u117 117),(R u63 (R u57 Z3019 57) 63),Z5018⟩⟩,⟨⟨⟨Z247,Z5392,Z247,Z247⟩,⟨Z1047,Z6492,Z1047,Z1047⟩,Z2261,Z3445⟩,⟨⟨Z482,(R (R (R Z5504 u27 27) u91 91) u117 117),Z482,Z482⟩,⟨Z1322,Z6895,Z1322,Z1322⟩,Z2487,(R (R Z4314 u27 27) u91 91)⟩,⟨⟨Z635,Z5825,Z635,Z635⟩,⟨(R u65 Z1694 65),(R (R Z7595 u28 28) u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u63 Z2827 63),Z4836⟩,⟨⟨Z800,Z6184,Z800,Z800⟩,(R u104 Z1965 104),(R Z3123 u116 116),Z5206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5274,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z859,(R Z6268 u99 99),Z859,Z859⟩,(R u104 (R u100 Z2061 100) 104),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z328 71),(R (R Z5426 u27 27) u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1127 u94 94),(R Z6632 u99 99),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u100 Z2286 100),Z3635⟩,⟨⟨(R Z540 u91 91),Z5630,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1461,(R Z7080 u116 116),Z1461,Z1461⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z4578⟩,⟨⟨Z696,Z5958,Z696,Z696⟩,⟨(R u100 Z1754 100),Z7786,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u57 Z2939 57),Z4892⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5317 u27 27) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z906 84),Z6352,(R u84 Z906 84),(R u84 Z906 84)⟩,(R u121 Z2126 121),Z3351⟩,⟨⟨(R u65 Z418 65),(R (R Z5461 u27 27) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1174 71),(R Z6738 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u126 Z2377 126),Z3866⟩,⟨⟨Z577,Z5738,Z577,Z577⟩,⟨(R Z1574 u27 27),(R Z7288 u116 116),(R Z1574 u27 27),(R Z1574 u27 27)⟩,Z2632,Z4741⟩,⟨⟨(R u7 Z725 7),Z6044,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1877,(R u121 Z2958 121),(R (R Z4956 u27 27) u91 91)⟩⟩,⟨⟨⟨Z141,Z5367,Z141,Z141⟩,⟨(R u88 (R u84 Z1001 84) 88),Z6420,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,(R u107 Z2221 107),Z3388⟩,⟨⟨Z462,(R (R Z5489 u27 27) u91 91),Z462,Z462⟩,⟨(R u121 Z1268 121),(R Z6865 u99 99),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u107 Z2434 107),Z4070⟩,⟨⟨Z606,Z5776,Z606,Z606⟩,⟨(R u88 Z1640 88),(R Z7488 u116 116),(R u88 Z1640 88),(R u88 Z1640 88)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z4803 u27 27) u91 91)⟩,⟨⟨Z774,Z6116,Z774,Z774⟩,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R u121 (R u107 Z3047 107) 121),Z5044⟩⟩,⟨⟨⟨Z270,(R Z5399 u117 117),Z270,Z270⟩,⟨Z1060,(R (R Z6544 u28 28) u99 99),Z1060,Z1060⟩,(R (R Z2267 u36 36) u43 43),Z3470⟩,⟨⟨Z486,(R Z5538 u117 117),Z486,Z486⟩,⟨Z1338,Z6900,Z1338,Z1338⟩,(R u104 Z2495 104),(R (R Z4341 u27 27) u91 91)⟩,⟨⟨(R Z647 u69 69),(R Z5832 u117 117),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1712,Z7652,Z1712,Z1712⟩,Z2858,Z4862⟩,⟨⟨(R Z809 u72 72),Z6198,(R Z809 u72 72),(R Z809 u72 72)⟩,Z1975,(R u126 Z3197 126),(R (R Z5214 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5219 u27 27) u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),Z6210,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1995 7),(R u126 Z3204 126)⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z5406,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z6566 u28 28),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,(R u107 (R u100 Z2273 100) 107),Z3500⟩,⟨⟨Z491,(R Z5562 u117 117),Z491,Z491⟩,⟨(R u84 Z1434 84),(R Z6995 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u57 Z2509 57),(R (R Z4358 u27 27) u91 91)⟩,⟨⟨Z653,Z5844,Z653,Z653⟩,⟨(R u100 Z1739 100),(R Z7738 u28 28),(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R (R Z2877 u117 117) u127 127),Z4876⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5295,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z885 u20 20),Z6296,(R Z885 u20 20),(R Z885 u20 20)⟩,(R u104 Z2070 104),(R u126 Z3305 126)⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u72 72),(R (R Z5435 u27 27) u91 91),(R (R u71 (R Z333 u69 69) 71) u72 72),(R (R u71 (R Z333 u69 69) 71) u72 72)⟩,⟨(R u7 Z1146 7),Z6664,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3647⟩,⟨⟨Z551,(R Z5643 u117 117),Z551,Z551⟩,⟨Z1484,Z7198,Z1484,Z1484⟩,(R Z2607 u116 116),Z4654⟩,⟨⟨(R Z704 u94 94),(R Z5990 u28 28),(R Z704 u94 94),(R Z704 u94 94)⟩,(R Z1788 u36 36),(R u57 Z2947 57),Z4901⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5323 u27 27) u91 91) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z6376 u99 99),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3359⟩,⟨⟨(R u65 Z428 65),(R (R Z5468 u27 27) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z6760,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,(R u126 Z2388 126),(R (R Z3990 u27 27) u91 91)⟩,⟨⟨Z583,(R Z5748 u117 117),Z583,Z583⟩,⟨(R (R Z1602 u91 91) u127 127),Z7419,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,(R (R Z2662 u99 99) u116 116),Z4776⟩,⟨⟨(R u71 Z742 71),Z6068,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1894,(R u121 Z2963 121),(R (R Z4963 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z5375,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z6448,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,(R u107 (R Z2239 u99 99) 107),Z3422⟩,⟨⟨Z473,(R (R (R Z5495 u27 27) u91 91) u117 117),Z473,Z473⟩,⟨Z1288,Z6887,Z1288,Z1288⟩,Z2461,Z4246⟩,⟨⟨Z621,(R Z5784 u117 117),Z621,Z621⟩,⟨Z1659,(R Z7568 u28 28),Z1659,Z1659⟩,(R u126 Z2812 126),(R (R (R Z4809 u27 27) u91 91) u117 117)⟩,⟨⟨Z787,Z6148,Z787,Z787⟩,(R u104 Z1952 104),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z5052 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5244,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),Z6236,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u104 (R u71 Z2012 71) 104),(R u63 Z3228 63)⟩,⟨⟨(R u7 Z304 7),(R Z5413 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6580,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u107 (R u100 Z2277 100) 107),Z3506⟩,⟨⟨(R Z515 u43 43),(R Z5582 u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u84 Z1438 84),Z7038,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u121 Z2541 121),Z4458⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5850,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1744,(R (R Z7757 u28 28) u116 116),Z1744,Z1744⟩,(R (R (R (R (R Z2902 u24 24) u40 40) u54 54) u64 64) u184 184),Z4884⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5304,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z897,Z6316,Z897,Z897⟩,(R u121 (R u107 Z2112 107) 121),Z3318⟩,⟨⟨Z387,(R (R (R Z5439 u27 27) u91 91) u117 117),Z387,Z387⟩,⟨(R u88 (R u71 Z1161 71) 88),(R Z6704 u116 116),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,Z2334,Z3725⟩,⟨⟨Z559,Z5712,Z559,Z559⟩,⟨(R Z1496 u94 94),(R Z7248 u28 28),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R Z2612 u116 116),Z4682⟩,⟨⟨(R u7 Z713 7),Z6008,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u104 (R u100 Z1855 100) 104),(R u121 Z2951 121),Z4944⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5338,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z943 u27 27),Z6398,(R Z943 u27 27),(R Z943 u27 27)⟩,Z2177,Z3376⟩,⟨⟨Z450,(R (R Z5481 u27 27) u91 91),Z450,Z450⟩,⟨(R u88 Z1223 88),(R Z6808 u28 28),(R u88 Z1223 88),(R u88 Z1223 88)⟩,(R u126 Z2394 126),Z4022⟩,⟨⟨Z595,Z5766,Z595,Z595⟩,⟨Z1606,(R (R Z7446 u28 28) u99 99),Z1606,Z1606⟩,Z2667,Z4782⟩,⟨⟨(R u71 Z749 71),Z6092,(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1919 u69 69),(R u126 (R u121 Z2997 121) 126),Z4989⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5380,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,(R Z6468 u99 99),Z1032,Z1032⟩,Z2254,Z3428⟩,⟨⟨Z479,(R (R Z5500 u27 27) u91 91),Z479,Z479⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6892,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z4294⟩,⟨⟨Z629,Z5821,Z629,Z629⟩,⟨(R u1 Z1677 1),(R Z7591 u28 28),(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R u126 Z2818 126),Z4830⟩,⟨⟨Z794,Z6174,Z794,Z794⟩,(R u104 Z1961 104),(R Z3119 u116 116),Z5201⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5269,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),(R Z6256 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u71 Z2023 71),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u7 Z316 7),(R (R Z5423 u27 27) u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1112,Z6600,Z1112,Z1112⟩,(R u100 Z2282 100),Z3613⟩,⟨⟨(R u107 Z523 107),Z5612,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1447,(R Z7072 u28 28),Z1447,Z1447⟩,(R Z2556 u117 117),Z4546⟩,⟨⟨Z689,(R Z5864 u117 117),Z689,Z689⟩,⟨(R u100 Z1751 100),Z7775,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u104 (R u88 Z2914 88) 104),Z4889⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5310,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z903 84),Z6340,(R u84 Z903 84),(R u84 Z903 84)⟩,(R u121 (R u107 Z2121 107) 121),Z3325⟩,⟨⟨(R u1 Z404 1),(R (R Z5457 u27 27) u91 91),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u71 Z1169 71),Z6713,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2345,Z3756⟩,⟨⟨Z574,Z5730,Z574,Z574⟩,⟨Z1555,(R Z7274 u99 99),Z1555,Z1555⟩,Z2621,(R Z4714 u117 117)⟩,⟨⟨(R u7 Z720 7),Z6032,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R u100 (R Z1868 u99 99) 100) u116 116),(R u121 Z2955 121),(R (R Z4952 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5350,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z6412 u28 28),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,Z2186,Z3384⟩,⟨⟨Z459,(R (R Z5485 u27 27) u91 91),Z459,Z459⟩,⟨(R u57 Z1242 57),(R Z6844 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u107 Z2428 107),Z4042⟩,⟨⟨Z599,Z5771,Z599,Z599⟩,⟨(R u88 Z1637 88),(R Z7470 u99 99),(R u88 Z1637 88),(R u88 Z1637 88)⟩,Z2731,Z4797⟩,⟨⟨Z770,Z6108,Z770,Z770⟩,(R (R Z1923 u69 69) u117 117),(R u57 Z3020 57),Z5019⟩⟩,⟨⟨⟨Z267,Z5394,Z267,Z267⟩,⟨Z1049,(R Z6534 u28 28),Z1049,Z1049⟩,(R (R Z2263 u36 36) u43 43),Z3446⟩,⟨⟨Z483,(R (R Z5506 u27 27) u91 91),Z483,Z483⟩,⟨Z1328,Z6897,Z1328,Z1328⟩,(R u104 Z2488 104),(R (R Z4325 u27 27) u91 91)⟩,⟨⟨Z637,(R Z5828 u117 117),Z637,Z637⟩,⟨(R u65 Z1695 65),(R Z7596 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u63 Z2830 63),Z4852⟩,⟨⟨(R Z805 u72 72),Z6188,(R Z805 u72 72),(R Z805 u72 72)⟩,(R u104 Z1966 104),(R u126 (R u121 Z3156 121) 126),(R (R Z5209 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5285,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,Z6272,Z864,Z864⟩,(R u104 (R u100 Z2062 100) 104),(R u126 Z3301 126)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5427 u27 27) u91 91) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1129,(R Z6640 u99 99),Z1129,Z1129⟩,Z2295,Z3641⟩,⟨⟨Z546,Z5633,Z546,Z546⟩,⟨Z1464,(R Z7097 u28 28),Z1464,Z1464⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z4582⟩,⟨⟨(R Z699 u94 94),Z5962,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1757,(R Z7796 u116 116),Z1757,Z1757⟩,(R u57 Z2940 57),(R Z4894 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5319 u27 27) u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z908,Z6356,Z908,Z908⟩,(R u121 Z2128 121),Z3352⟩,⟨⟨(R u65 Z421 65),(R (R Z5462 u27 27) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1175 71),Z6744,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u126 Z2380 126),Z3868⟩,⟨⟨Z578,Z5740,Z578,Z578⟩,⟨Z1581,Z7298,Z1581,Z1581⟩,Z2652,Z4743⟩,⟨⟨(R u71 Z733 71),Z6048,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1879,(R u121 Z2959 121),(R (R Z4959 u27 27) u91 91)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5368,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z6424 u99 99),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,(R u107 Z2222 107),Z3412⟩,⟨⟨Z464,(R (R (R Z5490 u27 27) u91 91) u117 117),Z464,Z464⟩,⟨(R u121 Z1270 121),Z6880,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u107 Z2438 107),Z4082⟩,⟨⟨Z609,Z5777,Z609,Z609⟩,⟨(R u88 Z1649 88),(R Z7491 u28 28),(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z4805 u27 27) u91 91)⟩,⟨⟨Z777,Z6124,Z777,Z777⟩,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R u121 (R u107 Z3058 107) 121),Z5045⟩⟩,⟨⟨⟨Z290,Z5400,Z290,Z290⟩,⟨(R Z1070 u69 69),(R Z6548 u28 28),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u107 Z2269 107),Z3471⟩,⟨⟨Z487,Z5540,Z487,Z487⟩,⟨(R Z1339 u94 94),Z6923,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u104 Z2498 104),(R (R Z4342 u27 27) u91 91)⟩,⟨⟨(R Z649 u69 69),(R Z5833 u117 117),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1729,(R Z7653 u99 99),Z1729,Z1729⟩,(R (R Z2872 u117 117) u127 127),Z4863⟩,⟨⟨(R Z810 u72 72),Z6200,(R Z810 u72 72),(R Z810 u72 72)⟩,Z1977,(R u126 Z3198 126),(R (R Z5215 u27 27) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23766 ok23766)
