import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s32436 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1117024657037197336) (lf 155653) (lf 155653)) (node (lf 88253503491431971867082756) (lf 9150611981338590085174) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 42336164282380) (lf 138000521101360) (lf 42336164282380) (lf 42336164282380)) (node (lf 16712130791) (lf 1071978769856446526) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000833945388945089052676) (lf 837761896781660200) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884478223274941366282) (lf 9150548947436481200212) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 999917878962176150) (lf 972852293282758664) (lf 999917878962176150) (lf 999917878962176150)) (lf 3293463)) (node (node (lf 117108525670533) (lf 8486421102795223040044) (lf 117108525670533) (lf 117108525670533)) (node (lf 134152566636692) (lf 8855473108646722584676) (lf 134152566636692) (lf 134152566636692)) (node (lf 7181492323) (lf 8781442895090918227990) (lf 7181492323) (lf 7181492323)) (lf 1116991672695062580)) (node (node (lf 17594132414476) (lf 9150548929844295155764) (lf 17594132414476) (lf 17594132414476)) (node (lf 5570617411) (lf 137998776270870) (lf 5570617411) (lf 5570617411)) (node (lf 1080994217999302828) (lf 792723701350400036) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1008905279020367896))) (node (node (node (lf 1335443) (lf 8486322014807327686684) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 9150548933142830039098) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7449731143) (lf 16844980294) (lf 7449731143) (lf 7449731143)) (node (lf 2105595) (lf 972888577166475338) (lf 2105595) (lf 2105595))) (node (node (lf 647199) (lf 8486466136592473571368) (lf 647199) (lf 647199)) (node (lf 24741830492172) (lf 9150621005030519259220) (lf 24741830492172) (lf 24741830492172)) (node (lf 123709622509781) (lf 792710504929165324) (lf 123709622509781) (lf 123709622509781)) (lf 3309867)) (node (node (lf 100615985488019) (lf 94565114265644) (lf 100615985488019) (lf 100615985488019)) (node (lf 3691421721) (lf 1130496974085505032) (lf 3691421721) (lf 3691421721)) (node (lf 1099008066820260036) (lf 122055857864726) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 136347495645195)) (node (node (lf 4228128799) (lf 1035926877456089140) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289283) (lf 1130534358689366042) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129856913489) (lf 999903582021468198) (lf 62129856913489) (lf 62129856913489)) (lf 954865381221548056))) (node (node (node (lf 13221568645) (lf 1008892085552283676) (lf 13221568645) (lf 13221568645)) (node (lf 819747502366670982) (lf 8265096220299510841420) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 14430150867) (lf 7231754255613330292744) (lf 14430150867) (lf 14430150867)) (lf 17249018081)) (node (node (lf 5435957257) (lf 1035920280386322472) (lf 5435957257) (lf 5435957257)) (node (lf 4228243499) (lf 9150611998930776129622) (lf 4228243499) (lf 4228243499)) (node (lf 15101305045) (lf 7969687075554907602964) (lf 15101305045) (lf 15101305045)) (lf 3211601)) (node (node (lf 5972893719) (lf 7896026217641687826484) (lf 5972893719) (lf 5972893719)) (node (lf 34638576115739) (lf 1130496974353940492) (lf 34638576115739) (lf 34638576115739)) (node (lf 135805726941351) (lf 792721500045443104) (lf 135805726941351) (lf 135805726941351)) (lf 1116978477548142616)) (node (node (lf 2214830105) (lf 7822338321638029361206) (lf 2214830105) (lf 2214830105)) (node (lf 12027736546106338197510) (lf 1130511269615927332) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 974947) (lf 122057602416688) (lf 974947) (lf 974947)) (lf 1008922871206674456))) (node (node (node (lf 79790579942186610048679940) (lf 7896017203845363302440) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7046832169) (lf 1008918473831350348) (lf 7046832169) (lf 7046832169)) (node (lf 121510599237781) (lf 6125039683181291503624) (lf 121510599237781) (lf 121510599237781)) (lf 3195149)) (node (node (lf 14161191059) (lf 6863008545114027376684) (lf 14161191059) (lf 14161191059)) (node (lf 97318323159184) (lf 126450951569498) (lf 97318323159184) (lf 97318323159184)) (node (lf 6510280784) (lf 6493974572352735019030) (lf 6510280784) (lf 6510280784)) (lf 123154362794008)) (node (node (lf 85231410240267290920763402) (lf 918833287144243252) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 516151) (lf 1130507970007253012) (lf 516151) (lf 516151)) (node (lf 66528037642281) (lf 87967910117408) (lf 66528037642281) (lf 66528037642281)) (lf 837764092583575576)) (node (node (lf 2886000675) (lf 8265105215404137693238) (lf 2886000675) (lf 2886000675)) (node (lf 99739700883462732043010058) (lf 138003608813606) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859795) (lf 8781532989073698357310) (lf 1859795) (lf 1859795)) (lf 7114276888)))) (node (node (node (node (lf 286731) (lf 6641602571436743295004) (lf 286731) (lf 286731)) (node (lf 99517413499043) (lf 1080963973644107830) (lf 99517413499043) (lf 99517413499043)) (node (lf 1062970472097464516) (lf 1130511271360757822) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16577781943) (lf 122058944675908) (lf 16577781943) (lf 16577781943))) (node (node (lf 112711552868493) (lf 8265060171711282511912) (lf 112711552868493) (lf 112711552868493)) (node (lf 102266125508770) (lf 1080980466318393428) (lf 102266125508770) (lf 102266125508770)) (node (lf 1108007568553951382) (lf 7453160222693544607756) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3326235)) (node (node (lf 954848892909928580) (lf 7896161321232462676012) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3691307031) (lf 9150666049822886068324) (lf 3691307031) (lf 3691307031)) (node (lf 15369789603) (lf 7453367393773962166294) (lf 15369789603) (lf 15369789603)) (lf 102261695397899)) (node (node (lf 88521223397517) (lf 98963160776756) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161633475) (lf 1130491477735243802) (lf 14161633475) (lf 14161633475)) (node (lf 7584211047) (lf 882795691616272420) (lf 7584211047) (lf 7584211047)) (lf 1080962874132037656))) (node (node (node (lf 1089541) (lf 837755299711893532) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 1116994970223067194) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130856783569098) (lf 138002265931850) (lf 130856783569098) (lf 130856783569098)) (node (lf 2105581) (lf 14899019856) (lf 2105581) (lf 2105581))) (node (node (lf 1695889) (lf 1008898681950912552) (lf 1695889) (lf 1695889)) (node (lf 95119232770189) (lf 1008923970718351446) (lf 95119232770189) (lf 95119232770189)) (node (lf 136904298930391) (lf 7969849200743446724620) (lf 136904298930391) (lf 136904298930391)) (lf 3326257)) (node (node (lf 963857191810515078) (lf 1008900881645305900) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 991287) (lf 1130514566271811592) (lf 991287) (lf 991287)) (node (lf 1099008066820014244) (lf 7453205266386399789082) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 1117018060974129252)) (node (node (lf 10805829787) (lf 1116991671688314932) (lf 10805829787) (lf 10805829787)) (node (lf 15369609413) (lf 1130500274231050272) (lf 15369609413) (lf 15369609413)) (node (lf 62129789796432) (lf 999903582289903658) (lf 62129789796432) (lf 62129789796432)) (lf 1116994970222805016))) (node (node (node (lf 11074183301) (lf 9150611967044938924060) (lf 11074183301) (lf 11074183301)) (node (lf 22542605918217) (lf 9150539935839179931724) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430134419) (lf 5534689829625983565832) (lf 14430134419) (lf 14430134419)) (lf 3187075)) (node (node (lf 9731940489) (lf 1116985074618548264) (lf 9731940489) (lf 9731940489)) (node (lf 7449600047) (lf 1080981565830152278) (lf 7449600047) (lf 7449600047)) (node (lf 14832803997) (lf 999889287162134548) (lf 14832803997) (lf 14832803997)) (lf 3318163)) (node (node (lf 1677893641) (lf 819754095341912116) (lf 1677893641) (lf 1677893641)) (node (lf 34088820293658) (lf 137998105100300) (lf 34088820293658) (lf 34088820293658)) (node (lf 135255434215590) (lf 999895885037305888) (lf 135255434215590) (lf 135255434215590)) (lf 918826688060915736)) (node (node (lf 87046200935750735069642768) (lf 8412634131997808754742) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14564237449) (lf 1103500666968145956) (lf 14564237449) (lf 14564237449)) (node (lf 811059) (lf 909823888732012592) (lf 811059) (lf 811059)) (lf 1080980466318344216))) (node (node (node (lf 9731907717) (lf 8486313014205142695976) (lf 9731907717) (lf 9731907717)) (node (lf 92919941079177) (lf 8855464088253328293964) (lf 92919941079177) (lf 92919941079177)) (node (lf 9002984002601856041108) (lf 999887087333539848) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3162383)) (node (node (lf 945840594210685075) (lf 819749696221659180) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 131953274978448) (lf 136347495776346) (lf 131953274978448) (lf 131953274978448)) (node (lf 123710025179297) (lf 7969714098252183502870) (lf 123710025179297) (lf 123710025179297)) (lf 136348502523928)) (node (node (lf 102815008792731) (lf 954862083089530932) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819316918) (lf 137998642053140) (lf 12819316918) (lf 12819316918)) (node (lf 61030076801067) (lf 972865486348484640) (lf 61030076801067) (lf 61030076801067)) (lf 94564040146968)) (node (node (lf 11476967587) (lf 9150548930943806783542) (lf 11476967587) (lf 11476967587)) (node (lf 113263389532354) (lf 1130507971483648042) (lf 113263389532354) (lf 113263389532354)) (node (lf 2007253) (lf 104460584534078) (lf 2007253) (lf 2007253)) (lf 1035951066443415576)))) (node (node (node (node (lf 548899) (lf 7822230220953321111580) (lf 548899) (lf 548899)) (node (lf 125905692598437) (lf 918836585679126586) (lf 125905692598437) (lf 125905692598437)) (node (lf 8707854107422429315212) (lf 1130522266477199422) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147497) (lf 1071967769371164742) (lf 8121147497) (lf 8121147497))) (node (node (lf 112711552966797) (lf 8265096200508301541416) (lf 112711552966797) (lf 112711552966797)) (node (lf 12483649698) (lf 1008922871877861460) (lf 12483649698) (lf 12483649698)) (node (lf 48934106603545) (lf 7969687071156861091852) (lf 48934106603545) (lf 48934106603545)) (lf 3178789)) (node (node (lf 954862087519248516) (lf 9150539918246993887276) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135802505322647) (lf 1117024657037197418) (lf 135802505322647) (lf 135802505322647)) (node (lf 1876069) (lf 972859988790263830) (lf 1876069) (lf 1876069)) (lf 116557293109332)) (node (node (lf 720662262378037388) (lf 8486511179185817124916) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 46734412128323) (lf 1130500273828397082) (lf 46734412128323) (lf 46734412128323)) (node (lf 7449927759) (lf 972867685371740196) (lf 7449927759) (lf 7449927759)) (lf 963870381587218456))) (node (node (node (lf 4630585349) (lf 8855355975473992138780) (lf 4630585349) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 8855464078357723643962) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12396716465226540220432) (lf 16846143568) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1941725)) (node (node (lf 113260302041222) (lf 8412724196293774934056) (lf 113260302041222) (lf 113260302041222)) (node (lf 1062946280693907596) (lf 1080981565830021206) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16711950553) (lf 76972793839628) (lf 16711950553) (lf 16711950553)) (lf 3211591)) (node (node (lf 18143619768341) (lf 9150611975841031946284) (lf 18143619768341) (lf 18143619768341)) (node (lf 991285) (lf 137997836943368) (lf 991285) (lf 991285)) (node (lf 65427989127239) (lf 720660609754202138) (lf 65427989127239) (lf 65427989127239)) (lf 756690501989793816)) (node (node (lf 10671579287) (lf 7896044233139708969014) (lf 10671579287) (lf 10671579287)) (node (lf 15369543813) (lf 137999447359520) (lf 15369543813) (lf 15369543813)) (node (lf 132507192107185) (lf 93465468338218) (lf 132507192107185) (lf 132507192107185)) (lf 1008918473160097816))) (node (node (node (lf 188423) (lf 1116978477548781596) (lf 188423) (lf 188423)) (node (lf 57727649128487) (lf 963882477557563468) (lf 57727649128487) (lf 57727649128487)) (node (lf 48384216547396) (lf 5903633718300100444168) (lf 48384216547396) (lf 48384216547396)) (lf 3293443)) (node (node (lf 11879456905) (lf 7822230229749414133804) (lf 11879456905) (lf 11879456905)) (node (lf 62125695672361) (lf 1035951066443415642) (lf 62125695672361) (lf 62125695672361)) (node (lf 123710025162911) (lf 972858890352525332) (lf 123710025162911) (lf 123710025162911)) (lf 3252619)) (node (node (lf 5972893705) (lf 8412553066105004310580) (lf 5972893705) (lf 5972893705)) (node (lf 137451705688234) (lf 1130534357749841932) (lf 137451705688234) (lf 137451705688234)) (node (lf 66527500755045) (lf 999903581618815008) (lf 66527500755045) (lf 66527500755045)) (lf 1008898681950502936)) (node (node (lf 1008894837821505680) (lf 7896161326730020814902) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14497120392) (lf 1130534359360454692) (lf 14497120392) (lf 14497120392)) (node (lf 2056437) (lf 1071953475720052784) (lf 2056437) (lf 2056437)) (lf 1026938369496236056))) (node (node (node (lf 106507) (lf 7527091329569755938856) (lf 106507) (lf 106507)) (node (lf 792726454291169416) (lf 9150621000632472748108) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 48934106488855) (lf 792708305905909768) (lf 48934106488855) (lf 48934106488855)) (lf 3293455)) (node (node (lf 46731190542357) (lf 7527109346167288709164) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959840787) (lf 8855464099248444571744) (lf 3959840787) (lf 3959840787)) (node (lf 1153045214564942040) (lf 7969732112650693017622) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 1008900883591462956)) (node (node (lf 102265051635858) (lf 954862084163272756) (lf 102265051635858) (lf 102265051635858)) (node (lf 516145) (lf 1130491477466808342) (lf 516145) (lf 516145)) (node (lf 60480320782378) (lf 972865487422292000) (lf 60480320782378) (lf 60480320782378)) (lf 1080958476085461016)) (node (node (lf 15235113123) (lf 100062672404534) (lf 15235113123) (lf 15235113123)) (node (lf 13826089154) (lf 138000118448170) (lf 13826089154) (lf 13826089154)) (node (lf 8121147495) (lf 972881979022901310) (lf 8121147495) (lf 8121147495)) (lf 1035953265466703896)))) (node (node (node (node (lf 1597573) (lf 810733701947621404) (lf 1597573) (lf 1597573)) (node (lf 99517413499013) (lf 954865382698156090) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436465223) (lf 138001863196740) (lf 5436465223) (lf 5436465223)) (node (lf 140754200477940) (lf 14899019846) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 918828892453732493) (lf 8855392010868080934952) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 24741897609229) (lf 8855464092651374805076) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526963769429) (lf 999887087601975308) (lf 66526963769429) (lf 66526963769429)) (lf 3309863)) (node (node (lf 84023517438318590189256710) (lf 8855401020266358947884) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135252682399894) (lf 1130488177992351752) (lf 135252682399894) (lf 135252682399894)) (node (lf 57181383442468) (lf 82470352060438) (lf 57181383442468) (lf 57181383442468)) (lf 9060565082)) (node (node (lf 990879889489035404) (lf 8486529193584326639668) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11953940561512599404548) (lf 1130514567479771162) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16108085478) (lf 792724800862027814) (lf 16108085478) (lf 16108085478)) (lf 1035927976698888216))) (node (node (node (lf 2483200005) (lf 9150548916650155622428) (lf 2483200005) (lf 2483200005)) (node (lf 100616656707747) (lf 9150620990736868098106) (lf 100616656707747) (lf 100616656707747)) (node (lf 5839167571) (lf 138003205652568) (lf 5839167571) (lf 5839167571)) (lf 7919747134)) (node (node (lf 3288473613) (lf 9150593959243499175976) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 8855446079352376918102) (lf 3288719399) (lf 3288719399)) (node (lf 6107578394) (lf 999917873928011788) (lf 6107578394) (lf 6107578394)) (lf 3342663)) (node (node (lf 18143619768329) (lf 1116987273641803820) (lf 18143619768329) (lf 18143619768329)) (node (lf 991273) (lf 1130488178260787212) (lf 991273) (lf 991273)) (node (lf 65428391780391) (lf 84669375234074) (lf 65428391780391) (lf 65428391780391)) (lf 963856087935844376)) (node (node (lf 14966579351) (lf 8486340043499488362550) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182341) (lf 1130494776941264932) (lf 125908377182341) (lf 125908377182341)) (node (lf 132507124990128) (lf 882802288686039088) (lf 132507124990128) (lf 132507124990128)) (lf 1080976068271767576))) (node (node (node (lf 1237127) (lf 8264916056523206393896) (lf 1237127) (lf 1237127)) (node (lf 26940786647049) (lf 1035940071327088716) (lf 26940786647049) (lf 26940786647049)) (node (lf 48384216432660) (lf 999881589775319048) (lf 48384216432660) (lf 48384216432660)) (lf 3211529)) (node (node (lf 1812111379) (lf 8486313016404165951532) (lf 1812111379) (lf 1812111379)) (node (lf 97318390276241) (lf 1035953265466703962) (lf 97318390276241) (lf 97318390276241)) (node (lf 1008928926440472734) (lf 693636811356061718) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 98965106622488)) (node (node (lf 50029725442067) (lf 7822338320538517733428) (lf 50029725442067) (lf 50029725442067)) (node (lf 1564735) (lf 1130493676355878932) (lf 1564735) (lf 1564735)) (node (lf 66527500754985) (lf 999906880153747488) (lf 66527500754985) (lf 66527500754985)) (lf 1080956277062172696)) (node (node (lf 123156108116112) (lf 954863183674900534) (lf 123156108116112) (lf 123156108116112)) (node (lf 50032947060803) (lf 1130511269750145062) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023651) (lf 1071953475720249392) (lf 2023651) (lf 2023651)) (lf 1117010363385823256))) (node (node (node (lf 1155085) (lf 819747498272145448) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 8412679184486756958292) (lf 1400875) (lf 1400875)) (node (lf 122610110881943) (lf 7969849198544423469064) (lf 122610110881943) (lf 122610110881943)) (lf 3162391)) (node (node (lf 99516339626131) (lf 7896125292435443646508) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557072917) (lf 9150621011627589025888) (lf 3557072917) (lf 3557072917)) (node (lf 1153045214430691488) (lf 792716002487304214) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 1008905281637974068)) (node (node (lf 18143888236557) (lf 8265105214304626065460) (lf 18143888236557) (lf 18143888236557)) (node (lf 4161142816) (lf 1130500273559961622) (lf 4161142816) (lf 4161142816)) (node (lf 16175177901) (lf 1071944679627227168) (lf 16175177901) (lf 16175177901)) (lf 918833285130780696)) (node (node (lf 55528357437477) (lf 1008906379203444790) (lf 55528357437477) (lf 55528357437477)) (node (lf 42336231399437) (lf 1130534359763107882) (lf 42336231399437) (lf 42336231399437)) (node (lf 974935) (lf 999917877283455038) (lf 974935) (lf 974935)) (lf 1080990361923141656))))) (node (node (node (node (node (lf 286725) (lf 6641584557038233780252) (lf 286725) (lf 286725)) (node (lf 95119098552483) (lf 1035927976967716918) (lf 95119098552483) (lf 95119098552483)) (node (lf 121509793849541) (lf 138003608895536) (lf 121509793849541) (lf 121509793849541)) (node (lf 16712130775) (lf 1071961172301643838) (lf 16712130775) (lf 16712130775))) (node (node (lf 81000834017446539126980612) (lf 9150422822457658785832) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884532267570048622602) (lf 1008922871206723668) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 9076798002144061571222) (lf 7969660049559096819724) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326231)) (node (node (lf 117110136348821) (lf 918828889097732140) (lf 117110136348821) (lf 117110136348821)) (node (lf 1499191) (lf 9150621013826612281444) (lf 1499191) (lf 1499191)) (node (lf 7181459491) (lf 7969849206241004863510) (lf 7181459491) (lf 7181459491)) (lf 1008906381149601846)) (node (node (lf 15944663597068) (lf 1008905279020679220) (lf 15944663597068) (lf 15944663597068)) (node (lf 13624713411) (lf 138003608682518) (lf 13624713411) (lf 13624713411)) (node (lf 1957999) (lf 855774093852000292) (lf 1957999) (lf 1957999)) (lf 1026919677798285336))) (node (node (node (lf 1597587) (lf 819740901202378780) (lf 1597587) (lf 1597587)) (node (lf 8412526040113757855906) (lf 1035930175722438714) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14966972619) (lf 16846143558) (lf 14966972619) (lf 14966972619)) (node (lf 2056429) (lf 1071978770661752906) (lf 2056429) (lf 2056429))) (node (node (lf 81605370723245044590002182) (lf 963862686348263464) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26391299260428) (lf 1080980466318524500) (lf 26391299260428) (lf 26391299260428)) (node (lf 14564384981) (lf 792710505600253964) (lf 14564384981) (lf 14564384981)) (lf 3326251)) (node (node (lf 118209782145171) (lf 1080958476085837868) (lf 118209782145171) (lf 118209782145171)) (node (lf 8120623157) (lf 1130500272620437512) (lf 8120623157) (lf 8120623157)) (node (lf 1099008066820260004) (lf 1071939182069088278) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1035951068658057312)) (node (node (lf 2080595991) (lf 8855473082258443518004) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311491) (lf 1130493677161185312) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129856913457) (lf 855775195645329446) (lf 62129856913457) (lf 62129856913457)) (lf 963872580610506776))) (node (node (node (lf 10000375941) (lf 9150593952646429409308) (lf 10000375941) (lf 10000375941)) (node (lf 1035920284480454790) (lf 8486457149184428113996) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14295916739) (lf 7453115184498247565320) (lf 14295916739) (lf 14295916739)) (lf 17248952545)) (node (node (lf 3288604689) (lf 8855473075661373751336) (lf 3288604689) (lf 3288604689)) (node (lf 7449468971) (lf 1035945569153761366) (lf 7449468971) (lf 7449468971)) (node (lf 15101305037) (lf 7969714097152671875092) (lf 15101305037) (lf 15101305037)) (lf 3244369)) (node (node (lf 18143619751945) (lf 819754094268170292) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638576050203) (lf 1130500272888872972) (lf 34638576050203) (lf 34638576050203)) (node (lf 135255904018658) (lf 7453277327278972731424) (lf 135255904018658) (lf 135255904018658)) (lf 774711497837576216)) (node (node (lf 53328528777241) (lf 7896125297933001785398) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027736550504384708614) (lf 137999715713060) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 974931) (lf 96764003139632) (lf 974931) (lf 974931)) (lf 1026937269984591896))) (node (node (node (lf 9739988966106397196292) (lf 810740297943646248) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 57727649128457) (lf 8855446073854818779212) (lf 57727649128457) (lf 57727649128457)) (node (lf 119311307415701) (lf 6493974564656153624584) (lf 119311307415701) (lf 119311307415701)) (lf 3244301)) (node (node (lf 10403111059) (lf 7527091331768779194412) (lf 10403111059) (lf 10403111059)) (node (lf 131953275011240) (lf 1080990361923141722) (lf 131953275011240) (lf 131953275011240)) (node (lf 6510280736) (lf 7010483406417541988374) (lf 6510280736) (lf 6510280736)) (lf 125353386082328)) (node (node (lf 85232590831888008332066826) (lf 8855355988668131672116) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228341815) (lf 1130511268542185492) (lf 4228341815) (lf 4228341815)) (node (lf 13282196222757368004648) (lf 1071944679626948640) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 918828887084204056)) (node (node (lf 3422904355) (lf 8486466144289054965814) (lf 3422904355) (lf 3422904355)) (node (lf 99740291233317385788735498) (lf 137999850209318) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1126035163149254866) (lf 909831583300108350) (lf 1126035163149254866) (lf 1126035163149254866)) (lf 131948912263192)))) (node (node (node (node (lf 548875) (lf 7822194192156302082076) (lf 548875) (lf 548875)) (node (lf 125906229436579) (lf 1116992771199942710) (lf 125906229436579) (lf 125906229436579)) (node (lf 990904631520952460) (lf 138001460543550) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577650871) (lf 999917877686108228) (lf 16577650871) (lf 16577650871))) (node (node (lf 95118293049477) (lf 8855355982071061905448) (lf 95118293049477) (lf 95118293049477)) (node (lf 11544125602) (lf 1117009263874228308) (lf 11544125602) (lf 11544125602)) (node (lf 1777753) (lf 675616915288408076) (lf 1777753) (lf 1777753)) (lf 3178785)) (node (node (lf 954862087519248530) (lf 8265096202707324796972) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 34638307680295) (lf 1080990361923174502) (lf 34638307680295) (lf 34638307680295)) (node (lf 15504007363) (lf 882787995705966614) (lf 15504007363) (lf 15504007363)) (lf 1008918475777507404)) (node (node (lf 86322065875085) (lf 1080962874132348980) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 1130493676758532122) (lf 15235375299) (lf 15235375299)) (node (lf 7449960551) (lf 882795692287361060) (lf 7449960551) (lf 7449960551)) (lf 1116991671687872536))) (node (node (node (lf 872488965) (lf 7896125283639350624284) (lf 872488965) (lf 872488965)) (node (lf 8412526040113757855876) (lf 8412724206189379584058) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 62128917192781) (lf 138003609108554) (lf 62128917192781) (lf 62128917192781)) (node (lf 2105565) (lf 122060287049816) (lf 2105565) (lf 2105565))) (node (node (lf 1302663) (lf 92366091010088) (lf 1302663) (lf 1302663)) (node (lf 130303739125925) (lf 1026938369496268886) (lf 130303739125925) (lf 130303739125925)) (node (lf 16711885015) (lf 999903580276637708) (lf 16711885015) (lf 16711885015)) (lf 3350935)) (node (node (lf 963870385950048390) (lf 8855446056262632734764) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8120623145) (lf 137997836746760) (lf 8120623145) (lf 8120623145)) (node (lf 1892455) (lf 720660608143589402) (lf 1892455) (lf 1892455)) (lf 1117019160485757030)) (node (node (lf 10805829783) (lf 9150666023434607001652) (lf 10805829783) (lf 10805829783)) (node (lf 13758931077) (lf 1130507970812559392) (lf 13758931077) (lf 13758931077)) (node (lf 62129789796400) (lf 855777394668585002) (lf 62129789796400) (lf 62129789796400)) (lf 954875276826345496))) (node (node (node (lf 13221666949) (lf 8855473069064303984668) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241189) (lf 963882476483821644) (lf 57727112241189) (lf 57727112241189)) (node (lf 963886882651390098) (lf 5903624711100845686792) (lf 963886882651390098) (lf 963886882651390098)) (lf 3195139)) (node (node (lf 10805715085) (lf 9150666016837537234984) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 1117010363385987158) (lf 1450033) (lf 1450033)) (node (lf 14832738461) (lf 81370840350740) (lf 14832738461) (lf 14832738461)) (lf 3211625)) (node (node (lf 5972893717) (lf 8855256909476329340980) (lf 5972893717) (lf 5972893717)) (node (lf 34088820228122) (lf 1130514566540247052) (lf 34088820228122) (lf 34088820228122)) (node (lf 135255904018598) (lf 792721502327144480) (lf 135255904018598) (lf 135255904018598)) (lf 954855485616750616)) (node (node (lf 123705863954589) (lf 8486421108292781178934) (lf 123705863954589) (lf 123705863954589)) (node (lf 1769668) (lf 134705073913892) (lf 1769668) (lf 1769668)) (node (lf 679987) (lf 8781560002974881234992) (lf 679987) (lf 679987)) (lf 1117009263874179096))) (node (node (node (lf 11342520453) (lf 810740299017388072) (lf 11342520453) (lf 11342520453)) (node (lf 97318121824393) (lf 9150611993433217990732) (lf 97318121824393) (lf 97318121824393)) (node (lf 9003002017000365523092) (lf 720650714149552136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211535)) (node (node (lf 1220629) (lf 8264961094718503436332) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 1117024657037197402) (lf 3691421747) (lf 3691421747)) (node (lf 141302345490593) (lf 999887088273063958) (lf 141302345490593) (lf 141302345490593)) (lf 92368037298216)) (node (node (lf 102814874558611) (lf 8265096207105371308084) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819316894) (lf 138003608666132) (lf 12819316894) (lf 12819316894)) (node (lf 61030076604459) (lf 122056528756768) (lf 61030076604459) (lf 61030076604459)) (lf 1008900880973791256)) (node (node (lf 15235063971) (lf 1008906378532306998) (lf 15235063971) (lf 15235063971)) (node (lf 113263389532354) (lf 1130511270018580522) (lf 113263389532354) (lf 113263389532354)) (node (lf 2007221) (lf 1071961172301365310) (lf 2007221) (lf 2007221)) (lf 123152416636952)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810733700873879580) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517145063557) (lf 9150503897146556252218) (lf 99517145063557) (lf 99517145063557)) (node (lf 1062970472097415308) (lf 138003609010238) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8121032793) (lf 6979977286) (lf 8121032793) (lf 8121032793))) (node (node (lf 774704907479523460) (lf 8412670153098246389800) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1417261) (lf 8855446078252865290324) (lf 1417261) (lf 1417261)) (node (lf 66526963769431) (lf 6493974566855176880140) (lf 66526963769431) (lf 66526963769431)) (lf 3162407)) (node (node (lf 1237015) (lf 963864884297777196) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 1130480481410842632) (lf 135801968320663) (lf 135801968320663)) (node (lf 57731139264581) (lf 82470351978518) (lf 57731139264581) (lf 57731139264581)) (lf 1117009264881107028)) (node (node (lf 990879889489084564) (lf 1008905279691817012) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 55531042086981) (lf 1130507970409906202) (lf 55531042086981) (lf 55531042086981)) (node (lf 110620845065368920025317422) (lf 122056797192228) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 100061598367768))) (node (node (node (lf 1409392645) (lf 8412670146501176623132) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 9150611983537613340730) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 101553901350691461298487312) (lf 16845176912) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1153058959936815324)) (node (node (lf 1187857) (lf 8486511172588747358248) (lf 1187857) (lf 1187857)) (node (lf 1062944631225090188) (lf 1117010363385856086) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1117015867454570708) (lf 999910177346502668) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3227975)) (node (node (lf 13745439023113) (lf 8855473077860397006892) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120606761) (lf 1130534357481406472) (lf 8120606761) (lf 8120606761)) (node (lf 57731273252903) (lf 8781370839695903424538) (lf 57731273252903) (lf 57731273252903)) (lf 774704900767711256)) (node (node (lf 12819095707) (lf 837769592289312822) (lf 12819095707) (lf 12819095707)) (node (lf 125908377247941) (lf 138003608764448) (lf 125908377247941) (lf 125908377247941)) (node (lf 141303419363505) (lf 7969849220534656024624) (lf 141303419363505) (lf 141303419363505)) (lf 1026932871938015256))) (node (node (node (lf 319495) (lf 9150666010240467468316) (lf 319495) (lf 319495)) (node (lf 2751782921) (lf 8855401037858544992332) (lf 2751782921) (lf 2751782921)) (node (lf 48384216547348) (lf 6493929528659879837704) (lf 48384216547348) (lf 48384216547348)) (lf 3318163)) (node (node (lf 11879587985) (lf 7896017206044386557996) (lf 11879587985) (lf 11879587985)) (node (lf 7583703085) (lf 123152416637018) (lf 7583703085) (lf 7583703085)) (node (lf 123160269340878) (lf 122055723646996) (lf 123160269340878) (lf 123160269340878)) (lf 3187075)) (node (node (lf 1269787) (lf 8486340042399976734772) (lf 1269787) (lf 1269787)) (node (lf 137451705688218) (lf 1130485979774369812) (lf 137451705688218) (lf 137451705688218)) (node (lf 57731273498665) (lf 8781505950983259668512) (lf 57731273498665) (lf 57731273498665)) (lf 1026913080728420376)) (node (node (lf 123156108132508) (lf 954863182601158710) (lf 123156108132508) (lf 123156108132508)) (node (lf 1769608) (lf 1130496976098770982) (lf 1769608) (lf 1769608)) (node (lf 2007267) (lf 972874283515314224) (lf 2007267) (lf 2007267)) (lf 1035945568885194776))) (node (node (node (lf 221195) (lf 7896026211044618059816) (lf 221195) (lf 221195)) (node (lf 92919873962120) (lf 1117004865827848268) (lf 92919873962120) (lf 92919873962120)) (node (lf 531473140380483606) (lf 7969786148149640167432) (lf 531473140380483606) (lf 531473140380483606)) (lf 3326223)) (node (node (lf 46732801155093) (lf 8412553061706957799468) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 9150612004428334268512) (lf 1482805) (lf 1482805)) (node (lf 1013431976714764448) (lf 7969741119849947774998) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 1116987274648551468)) (node (node (lf 102265185853586) (lf 8855392017465150701620) (lf 102265185853586) (lf 102265185853586)) (node (lf 516129) (lf 1130493676490096662) (lf 516129) (lf 516129)) (node (lf 58830449360938) (lf 8781623044573571514400) (lf 58830449360938) (lf 58830449360938)) (lf 1116987273641295896)) (node (node (lf 1017906985415508131) (lf 1080963973643976758) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 1679437) (lf 1130522265135022122) (lf 1679437) (lf 1679437)) (node (lf 8121147479) (lf 122058542022718) (lf 8121147479) (lf 8121147479)) (lf 1080989262411497496)))) (node (node (node (node (lf 1204359) (lf 9150395794262824747036) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 8855392020763685584954) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449747535) (lf 138003609059396) (lf 7449747535) (lf 7449747535)) (node (lf 136905708437720) (lf 130849266532422) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 918828892453707908) (lf 9150539916047970631720) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 26941055082509) (lf 9150611997831264501844) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332287332377) (lf 720652913172807692) (lf 53332287332377) (lf 53332287332377)) (lf 3195179)) (node (node (lf 84023517546404981246148614) (lf 9150548925446248644652) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135252212498582) (lf 1130491476527284232) (lf 135252212498582) (lf 135252212498582)) (node (lf 55531914428452) (lf 1071939182068891670) (lf 55531914428452) (lf 55531914428452)) (lf 131950455947354)) (node (node (lf 1302559) (lf 1026919678201331764) (lf 1302559) (lf 1302559)) (node (lf 13758931139) (lf 137999044706330) (lf 13758931139) (lf 13758931139)) (node (lf 16108085454) (lf 8781442903887011250214) (lf 16108085454) (lf 16108085454)) (lf 100062672109592))) (node (node (node (lf 9463472261) (lf 1026906483659063324) (lf 9463472261) (lf 9463472261)) (node (lf 127004935774371) (lf 1080966172667363386) (lf 127004935774371) (lf 127004935774371)) (node (lf 6107603027) (lf 16846143592) (lf 6107603027) (lf 6107603027)) (lf 966718)) (node (node (lf 5435957261) (lf 8486529186987256873000) (lf 5435957261) (lf 5435957261)) (node (lf 4228259887) (lf 9150593984532266614870) (lf 4228259887) (lf 4228259887)) (node (lf 6107512858) (lf 8781623033578455236620) (lf 6107512858) (lf 6107512858)) (lf 3195211)) (node (node (lf 2214797335) (lf 9150666019036560490540) (lf 2214797335) (lf 2214797335)) (node (lf 991257) (lf 1130491476795719692) (lf 991257) (lf 991257)) (node (lf 61029808136231) (lf 84669375315994) (lf 61029808136231) (lf 61029808136231)) (lf 1026906483658555416)) (node (node (lf 14966841503) (lf 837769593363054646) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172895966150788) (lf 1130496975964553252) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1153054011731837104) (lf 882802289357127728) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 1117004865827602456))) (node (node (node (lf 1368199) (lf 9150359772062875484200) (lf 1368199) (lf 1368199)) (node (lf 2751766537) (lf 112157300310092) (lf 2751766537) (lf 2751766537)) (node (lf 119311307530437) (lf 675614717875765256) (lf 119311307530437) (lf 119311307530437)) (lf 3227913)) (node (node (lf 1812127763) (lf 810742498040643628) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833321) (lf 125351439925338) (lf 132503030833321) (lf 132503030833321)) (node (lf 122609909481630) (lf 7969687076654419230742) (lf 122609909481630) (lf 122609909481630)) (lf 100064618266648)) (node (node (lf 50031738724379) (lf 7896125296833490157620) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341815) (lf 1130494775867523092) (lf 4228341815) (lf 4228341815)) (node (lf 66528037642341) (lf 87966299504672) (lf 66528037642341) (lf 66528037642341)) (lf 1116985074618007576)) (node (node (lf 1335331) (lf 8855392018564662329398) (lf 1335331) (lf 1335331)) (node (lf 58829979623499) (lf 137999849930790) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023635) (lf 882809985267433534) (lf 2023635) (lf 2023635)) (lf 123151745499160))) (node (node (node (lf 42334217707533) (lf 9150404808059149271080) (lf 42334217707533) (lf 42334217707533)) (node (lf 32438747504683) (lf 8486466160781729382484) (lf 32438747504683) (lf 32438747504683)) (node (lf 135804250415255) (lf 7453367386077380771848) (lf 135804250415255) (lf 135804250415255)) (lf 3211543)) (node (node (lf 117108525670547) (lf 918828888023990316) (lf 117108525670547) (lf 117108525670547)) (node (lf 29140413874196) (lf 1080987063388291168) (lf 29140413874196) (lf 29140413874196)) (node (lf 1859683) (lf 792716003158392854) (lf 1859683) (lf 1859683)) (lf 1035926879402246196)) (node (node (lf 15944730714125) (lf 8412679166894570913844) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 1130507970141470742) (lf 1597507) (lf 1597507)) (node (lf 15906676941) (lf 7010510435711887654948) (lf 15906676941) (lf 15906676941)) (lf 954862082686615576)) (node (node (lf 55528894308389) (lf 8855446061760190873654) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388872717) (lf 1130507971886301232) (lf 44535388872717) (lf 44535388872717)) (node (lf 974903) (lf 972881980096708670) (lf 974903) (lf 974903)) (lf 1117019159478976536))))) (node (node (node (node (node (lf 548869) (lf 8264898035527627112476) (lf 548869) (lf 548869)) (node (lf 99517145063587) (lf 8855473083357955145782) (lf 99517145063587) (lf 99517145063587)) (node (lf 112713566560397) (lf 138000521297968) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130743) (lf 107759119417412) (lf 16712130743) (lf 16712130743))) (node (node (lf 95118293082253) (lf 7822338313941447966760) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884532267569981440010) (lf 1035944469373599828) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1108004270019068054) (lf 6493929530858903093260) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3195163)) (node (node (lf 117110136283269) (lf 8855355984270085161004) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228309031) (lf 1080989262411546724) (lf 4228309031) (lf 4228309031)) (node (lf 15504023779) (lf 999903580947726358) (lf 15504023779) (lf 15504023779)) (lf 1116992772206690358)) (node (node (lf 17594132365324) (lf 1026919677798596660) (lf 17594132365324) (lf 17594132365324)) (node (lf 14161584323) (lf 137998776467478) (lf 14161584323) (lf 14161584323)) (node (lf 62129856929895) (lf 855774096133701668) (lf 62129856929895) (lf 62129856929895)) (lf 1035926877187244056))) (node (node (node (lf 1597603) (lf 7527109337371195686940) (lf 1597603) (lf 1597603)) (node (lf 8412490009117514285188) (lf 102261695660090) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16040714443) (lf 16845176902) (lf 16040714443) (lf 16040714443)) (node (lf 2056413) (lf 122060286918736) (lf 2056413) (lf 2056413))) (node (node (lf 1187975) (lf 8855401018067335692328) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 1117009263874359380) (lf 97318390292645) (lf 97318390292645)) (node (lf 136903762043093) (lf 7969786150348663422988) (lf 136903762043093) (lf 136903762043093)) (lf 3178801)) (node (node (lf 118209782210711) (lf 1116987273641672748) (lf 118209782210711) (lf 118209782210711)) (node (lf 450601) (lf 1130507969201946632) (lf 450601) (lf 450601)) (node (lf 1099004218327990436) (lf 6493974574551758274586) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 123154362876000)) (node (node (lf 4228112411) (lf 9150620987438333214772) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182403) (lf 1130494776672829472) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129856716849) (lf 855777392386883626) (lf 62129856716849) (lf 62129856716849)) (lf 102260621656088))) (node (node (node (lf 11074117765) (lf 8486529180390187106332) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981061849222) (lf 954875278302806092) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14295916691) (lf 630578719991365640) (lf 14295916691) (lf 14295916691)) (lf 141303889133792)) (node (node (lf 5436088337) (lf 9150620980841263448104) (lf 5436088337) (lf 5436088337)) (node (lf 4228243495) (lf 8855473100950141190230) (lf 4228243495) (lf 4228243495)) (node (lf 15101304989) (lf 999887088138846228) (lf 15101304989) (lf 15101304989)) (lf 3293521)) (node (node (lf 2214797333) (lf 8264961099116549947444) (lf 2214797333) (lf 2214797333)) (node (lf 32439015923739) (lf 1130507969470382092) (lf 32439015923739) (lf 32439015923739)) (node (lf 1108016365720846502) (lf 792721500716531744) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 810740295393411096)) (node (node (lf 6509830173) (lf 918834385582129206) (lf 6509830173) (lf 6509830173)) (node (lf 12027736550504854511622) (lf 1130514568150859812) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 974899) (lf 1071953475719970864) (lf 974899) (lf 974899)) (lf 1035944469373550616))) (node (node (node (lf 9740061023700435124228) (lf 8264952085320225423400) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7046766601) (lf 9150593979034708475980) (lf 7046766601) (lf 7046766601)) (node (lf 9003002018649834406084) (lf 7010483398720960593928) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3293453)) (node (node (lf 14161207443) (lf 7822239236948668891180) (lf 14161207443) (lf 14161207443)) (node (lf 1080961228892078224) (lf 1117019159478976602) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6510215200) (lf 720658408449245206) (lf 6510215200) (lf 6510215200)) (lf 126452897726488)) (node (node (lf 85232590957989897477251082) (lf 9150503893848021368884) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4228341791) (lf 137998641971220) (lf 4228341791) (lf 4228341791)) (node (lf 13282196226605860044840) (lf 909815091028377632) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 954857684640038936)) (node (node (lf 6644129827) (lf 963870382929657910) (lf 6644129827) (lf 6644129827)) (node (lf 113813212455107) (lf 1130534359494672422) (lf 113813212455107) (lf 113813212455107)) (node (lf 2040053) (lf 972881979022819390) (lf 2040053) (lf 2040053)) (lf 136347495645208)))) (node (node (node (node (lf 286739) (lf 9150359765465805717532) (lf 286739) (lf 286739)) (node (lf 99517413531813) (lf 9150666024534118629430) (lf 99517413531813) (lf 99517413531813)) (node (lf 1062962225558880396) (lf 1130514569895690302) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1117028512710705334) (lf 1071964470836527172) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 112710479093893) (lf 9150503887250951602216) (lf 112710479093893) (lf 112710479093893)) (node (lf 12483657899) (lf 8412724220483030745172) (lf 12483657899) (lf 12483657899)) (node (lf 53332287348821) (lf 675616916899020812) (lf 53332287348821) (lf 53332287348821)) (lf 3211553)) (node (node (lf 954862087049461892) (lf 954857686116761644) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638307581975) (lf 1117019159479009382) (lf 34638307581975) (lf 34638307581975)) (node (lf 15504007331) (lf 882787997316579350) (lf 15504007331) (lf 15504007331)) (lf 1117004866834595916)) (node (node (lf 121506572230805) (lf 1116991671688183860) (lf 121506572230805) (lf 121506572230805)) (node (lf 1017928978064244931) (lf 1130494776270176282) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 61030076833871) (lf 8781532974780047196196) (lf 61030076833871) (lf 61030076833871)) (lf 837769590141796376))) (node (node (node (lf 1409359877) (lf 8412634117704157593628) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 9150593969139103825978) (lf 1368103) (lf 1368103)) (node (lf 12396716473473078771788) (lf 138002266128458) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 2007277) (lf 1071975465952804952) (lf 2007277) (lf 2007277))) (node (node (lf 1695879) (lf 1080956277062582312) (lf 1695879) (lf 1695879)) (node (lf 97318390243469) (lf 1035945568885227606) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101272277) (lf 909804095509413900) (lf 15101272277) (lf 15101272277)) (lf 3178821)) (node (node (lf 963870386419851398) (lf 9150593961442522431532) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 434217) (lf 1130522262853320712) (lf 434217) (lf 434217)) (node (lf 61029942616135) (lf 7969714100451206758426) (lf 61029942616135) (lf 61029942616135)) (lf 136347495776263)) (node (node (lf 12819112095) (lf 7527109351664846848054) (lf 12819112095) (lf 12819112095)) (node (lf 15369674949) (lf 137999447277600) (lf 15369674949) (lf 15369674949)) (node (lf 62129789599792) (lf 8781505956480817807402) (lf 62129789599792) (lf 62129789599792)) (lf 963882476215304216))) (node (node (node (lf 13221798021) (lf 9150620974244193681436) (lf 13221798021) (lf 13221798021)) (node (lf 3288670247) (lf 8265105227498765598796) (lf 3288670247) (lf 3288670247)) (node (lf 46734814781461) (lf 7969660047360073564168) (lf 46734814781461) (lf 46734814781461)) (lf 3227907)) (node (node (lf 11879456909) (lf 6715425585324827770924) (lf 11879456909) (lf 11879456909)) (node (lf 3288719401) (lf 9150666042126304673878) (lf 3288719401) (lf 3288719401)) (node (lf 1008927826794610844) (lf 122055723450388) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3285391)) (node (node (lf 2214797321) (lf 9150404814656219037748) (lf 2214797321) (lf 2214797321)) (node (lf 32438948806682) (lf 137998105182220) (lf 32438948806682) (lf 32438948806682)) (node (lf 1108016365720846502) (lf 8781442900588476366880) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 963862685005709336)) (node (node (lf 123705863938193) (lf 918834386655871030) (lf 123705863938193) (lf 123705863938193)) (node (lf 14497120392) (lf 138003608797220) (lf 14497120392) (lf 14497120392)) (node (lf 64877763379250) (lf 122057602498608) (lf 64877763379250) (lf 64877763379250)) (lf 117653784674328))) (node (node (node (lf 11342585993) (lf 8855247895680004816936) (lf 11342585993) (lf 11342585993)) (node (lf 97318121808009) (lf 1035940071595622476) (lf 97318121808009) (lf 97318121808009)) (node (lf 9003002018649834291348) (lf 6494001586253917896712) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3244303)) (node (node (lf 46732801122323) (lf 819749697295401004) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959857203) (lf 8486529217773582450784) (lf 3959857203) (lf 3959857203)) (node (lf 123709890961569) (lf 720658410730946582) (lf 123709890961569) (lf 123709890961569)) (lf 1116985075625295912)) (node (node (lf 86871888846994) (lf 8412670159695316156468) (lf 86871888846994) (lf 86871888846994)) (node (lf 12819284126) (lf 1130534358286712852) (lf 12819284126) (lf 12819284126)) (node (lf 60480320979018) (lf 87967910199328) (lf 60480320979018) (lf 60480320979018)) (lf 1026915279751708696)) (node (node (lf 11476983971) (lf 1026920777310224438) (lf 11476983971) (lf 11476983971)) (node (lf 13826097355) (lf 138000118366250) (lf 13826097355) (lf 13826097355)) (node (lf 2023543) (lf 7969903271426765963326) (lf 2023543) (lf 2023543)) (lf 1080987063388209176)))) (node (node (node (node (lf 1204357) (lf 8264952078723155656732) (lf 1204357) (lf 1204357)) (node (lf 125906229469349) (lf 7896161328929044070458) (lf 125906229469349) (lf 125906229469349)) (node (lf 1695823) (lf 138001460822078) (lf 1695823) (lf 1695823)) (node (lf 66528373178456) (lf 130849266335814) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 918820095555379332) (lf 8486457129393218813992) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 26941055131685) (lf 9150593983432754987092) (lf 26941055131685) (lf 26941055131685)) (node (lf 53332287348761) (lf 720652911562194956) (lf 53332287348761) (lf 53332287348761)) (lf 3227943)) (node (node (lf 47832447000599) (lf 8265105209906579554348) (lf 47832447000599) (lf 47832447000599)) (node (lf 104465886920854) (lf 1130484879457419272) (lf 104465886920854) (lf 104465886920854)) (node (lf 57731139018789) (lf 909809593470238742) (lf 57731139018789) (lf 57731139018789)) (lf 1008923973335646294)) (node (node (lf 990879889489084556) (lf 8855446060660679245876) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 46734412128261) (lf 1130511268944838682) (lf 46734412128261) (lf 46734412128261)) (node (lf 132507192058063) (lf 999917875538624548) (lf 132507192058063) (lf 132507192058063)) (lf 1008906378532012056))) (node (node (node (lf 2483134469) (lf 954848890023739420) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952419553286) (lf 1035930175990972474) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12396716473473078771728) (lf 138004682096720) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 7986864191)) (node (node (lf 1140957193) (lf 1008898682622050344) (lf 1140957193) (lf 1140957193)) (node (lf 1062946280693858444) (lf 8412724221582542372950) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 50033349713947) (lf 972854491232206860) (lf 50033349713947) (lf 50033349713947)) (lf 3260743)) (node (node (lf 1677910037) (lf 9150620983040286703660) (lf 1677910037) (lf 1677910037)) (node (lf 8120606745) (lf 1130484879725854732) (lf 8120606745) (lf 8120606745)) (node (lf 61029808365607) (lf 7969732114849716273178) (lf 61029808365607) (lf 61029808365607)) (lf 810733698323546136)) (node (node (lf 14966579355) (lf 8264979114614571089974) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289221) (lf 137999447556128) (lf 117111747289221) (lf 117111747289221)) (node (lf 140753663541484) (lf 999903582692556848) (lf 140753663541484) (lf 140753663541484)) (lf 1035940071326973976))) (node (node (node (lf 581639) (lf 7527046293573482151976) (lf 581639) (lf 581639)) (node (lf 7046766631) (lf 9150548943038434689100) (lf 7046766631) (lf 7046766631)) (node (lf 396363501956268052) (lf 7010438362724686807048) (lf 396363501956268052) (lf 396363501956268052)) (lf 3350935)) (node (node (lf 1204243) (lf 810742496966901804) (lf 1204243) (lf 1204243)) (node (lf 7583703081) (lf 1080987063388209242) (lf 7583703081) (lf 7583703081)) (node (lf 123160269340830) (lf 1071978767037874196) (lf 123160269340830) (lf 123160269340830)) (lf 3219847)) (node (node (lf 32437673631771) (lf 837768493851426868) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004372998013082) (lf 1130488178797658132) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 66528037642343) (lf 882793492593016864) (lf 66528037642343) (lf 66528037642343)) (lf 1035920280117379096)) (node (node (lf 1008894837821505680) (lf 8265096208204882935862) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14497120392) (lf 1130500274633703462) (lf 14497120392) (lf 14497120392)) (node (lf 2007251) (lf 122057602695216) (lf 2007251) (lf 2007251)) (lf 117654858416152))) (node (node (node (lf 352267) (lf 8264961092519480180776) (lf 352267) (lf 352267)) (node (lf 96768366002312) (lf 9150666036628746534988) (lf 96768366002312) (lf 96768366002312)) (node (lf 122610110882003) (lf 792708308187611144) (lf 122610110882003) (lf 122610110882003)) (lf 3178773)) (node (node (lf 46732801187861) (lf 837764095804915756) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187621) (lf 1035951066711900256) (lf 3557187621) (lf 3557187621)) (node (lf 1153045214564941984) (lf 765694407004733462) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 918833289090400308)) (node (node (lf 1286173) (lf 9150539922645040398388) (lf 1286173) (lf 1286173)) (node (lf 4228259873) (lf 1130494776001740822) (lf 4228259873) (lf 4228259873)) (node (lf 16175177957) (lf 122056528953376) (lf 16175177957) (lf 16175177957)) (lf 819754091852234776)) (node (node (lf 1351717) (lf 1116992771199811638) (lf 1351717) (lf 1351717)) (node (lf 44535388921925) (lf 138003608846378) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147447) (lf 104460584615998) (lf 8121147447) (lf 8121147447)) (lf 1117018059967332376)))) (node (node (node (node (lf 1335431) (lf 6863008536317934354460) (lf 1335431) (lf 1335431)) (node (lf 125905692565637) (lf 9150539925943575281722) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302214727) (lf 1130534361507938372) (lf 5302214727) (lf 5302214727)) (node (lf 140754200461528) (lf 111057654382666) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 253969) (lf 8265105207707556298792) (lf 253969) (lf 253969)) (node (lf 26391299309604) (lf 1035944469642133588) (lf 26391299309604) (lf 26391299309604)) (node (lf 66526426865689) (lf 7969732107153134878732) (lf 66526426865689) (lf 66526426865689)) (lf 3244331)) (node (node (lf 84023517546408279848181766) (lf 1008900880974168108) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1107989974220062870) (lf 1130493675550572552) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 57181383196708) (lf 972859989864153110) (lf 57181383196708) (lf 57181383196708)) (lf 136347495645191)) (node (node (lf 2214846491) (lf 8855464075059188760628) (lf 2214846491) (lf 2214846491)) (node (lf 14295802051) (lf 138003608715290) (lf 14295802051) (lf 14295802051)) (node (lf 16040902862) (lf 7231979452087373643814) (lf 16040902862) (lf 16040902862)) (lf 1080963973643681816))) (node (node (node (lf 10000343173) (lf 85769021243420) (lf 10000343173) (lf 10000343173)) (node (lf 127005875314855) (lf 1116994970223198266) (lf 127005875314855) (lf 127005875314855)) (node (lf 6107619411) (lf 138004683014254) (lf 6107619411) (lf 6107619411)) (lf 901182)) (node (node (lf 2214731785) (lf 8855464068462118993960) (lf 2214731785) (lf 2214731785)) (node (lf 7449485359) (lf 8486529212276024311894) (lf 7449485359) (lf 7449485359)) (node (lf 50033282596890) (lf 5903633724897170210836) (lf 50033282596890) (lf 50033282596890)) (lf 3244363)) (node (node (lf 48930482233367) (lf 7527091336166825705524) (lf 48930482233367) (lf 48930482233367)) (node (lf 8120508441) (lf 1130493675819008012) (lf 8120508441) (lf 8120508441)) (node (lf 4353927054535982596134) (lf 972862188887408666) (lf 4353927054535982596134) (lf 4353927054535982596134)) (lf 1035913683047514136)) (node (node (lf 8191210140627843104918) (lf 8855274924974350483510) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 56630687883331) (lf 1130500274499485732) (lf 56630687883331) (lf 56630687883331)) (node (lf 140753663541424) (lf 999906881227489328) (lf 140753663541424) (lf 140753663541424)) (lf 963886874261880856))) (node (node (node (lf 1122313) (lf 6715425583125804515368) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 1117004865827717196) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311307530389) (lf 5903651732698609958920) (lf 119311307530389) (lf 119311307530389)) (lf 3293449)) (node (node (lf 10134659219) (lf 8855247897879028072492) (lf 10134659219) (lf 10134659219)) (node (lf 132503030833297) (lf 1080989262411497562) (lf 132503030833297) (lf 132503030833297)) (node (lf 1843297) (lf 693636812966674454) (lf 1843297) (lf 1843297)) (lf 116557292929048)) (node (node (lf 50031738740763) (lf 918833286070501428) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341807) (lf 1130496974890811412) (lf 4228341807) (lf 4228341807)) (node (lf 62129454227497) (lf 972865486348402720) (lf 62129454227497) (lf 62129454227497)) (lf 810742494416699416)) (node (node (lf 2617548835) (lf 9150539923744552026166) (lf 2617548835) (lf 2617548835)) (node (lf 58829979639883) (lf 1130514568285077542) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056419) (lf 7969876249829001691198) (lf 2056419) (lf 2056419)) (lf 125351037190168))) (node (node (node (lf 42334217805837) (lf 837761895707918376) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827831877675) (lf 963886875604074580) (lf 58827831877675) (lf 58827831877675)) (node (lf 122609976631447) (lf 882780299124572168) (lf 122609976631447) (lf 122609976631447)) (lf 3227927)) (node (node (lf 117110136283283) (lf 8265060173910305767468) (lf 117110136283283) (lf 117110136283283)) (node (lf 16376045732) (lf 1117015860944126048) (lf 16376045732) (lf 16376045732)) (node (lf 6913040483) (lf 7969786155846221561878) (lf 6913040483) (lf 6913040483)) (lf 98965107064884)) (node (node (lf 18143888187405) (lf 963869283418030132) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 137998776188950) (lf 4765294659) (lf 4765294659)) (node (lf 15906676909) (lf 7231889378995314442276) (lf 15906676909) (lf 15906676909)) (lf 963869282075574296)) (node (node (lf 55528894341157) (lf 1026920777712959542) (lf 55528894341157) (lf 55528894341157)) (node (lf 43985633099844) (lf 138000521019440) (lf 43985633099844) (lf 43985633099844)) (node (lf 7986798647) (lf 8781623061066245931070) (lf 7986798647) (lf 7986798647)) (lf 131948912394264))))) (node (node (node (node (node (lf 155659) (lf 9150341751067296202780) (lf 155659) (lf 155659)) (node (lf 125905424130211) (lf 9150620988537844842550) (lf 125905424130211) (lf 125905424130211)) (node (lf 121509793849485) (lf 1130534360165761072) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577781975) (lf 8781560013969997512772) (lf 16577781975) (lf 16577781975))) (node (node (lf 112710479126669) (lf 918826689000734760) (lf 112710479126669) (lf 112710479126669)) (node (lf 102815948431523) (lf 116555346821204) (lf 102815948431523) (lf 102815948431523)) (node (lf 1108007568621101206) (lf 7231799293808627335180) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3244315)) (node (node (lf 810733704834072708) (lf 9150503889449974857772) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4228309015) (lf 1117018059967381604) (lf 4228309015) (lf 4228309015)) (node (lf 15369789635) (lf 8781505945485701529622) (lf 15369789635) (lf 15369789635)) (lf 102261695397895)) (node (node (lf 88521223397525) (lf 1035926877187555380) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235326147) (lf 1130534358420930582) (lf 15235326147) (lf 15235326147)) (node (lf 7584211051) (lf 8781505953182282924068) (lf 7584211051) (lf 7584211051)) (lf 98963160465432))) (node (node (node (lf 873787397950718084) (lf 837755298638151708) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526037914533249156) (lf 1080966172667232314) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16040845519) (lf 138004682096710) (lf 16040845519) (lf 16040845519)) (node (lf 2105589) (lf 118754235842640) (lf 2105589) (lf 2105589))) (node (node (lf 1302673) (lf 9150548923247225389096) (lf 1302673) (lf 1302673)) (node (lf 97318390292621) (lf 9150666041026793046100) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101272279) (lf 855760899712466956) (lf 15101272279) (lf 15101272279)) (lf 3309873)) (node (node (lf 819742003734659206) (lf 8412724198492798189612) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 450585) (lf 137997836664840) (lf 450585) (lf 450585)) (node (lf 9003074083391570215076) (lf 7231844337501482516506) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1117015861950873696)) (node (node (lf 4228112407) (lf 1080962874132480052) (lf 4228112407) (lf 4228112407)) (node (lf 14295867589) (lf 1130496975696117792) (lf 14295867589) (lf 14295867589)) (node (lf 62129454063665) (lf 7969849217236121141290) (lf 62129454063665) (lf 62129454063665)) (lf 1026922976333217816))) (node (node (node (lf 13221601413) (lf 8855464061865049227292) (lf 13221601413) (lf 13221601413)) (node (lf 1384489) (lf 8855392030659290234956) (lf 1384489) (lf 1384489)) (node (lf 14430134467) (lf 7969624018563054534664) (lf 14430134467) (lf 14430134467)) (lf 3162371)) (node (node (lf 5436219409) (lf 1080956277062713384) (lf 5436219409) (lf 5436219409)) (node (lf 7449468967) (lf 9150621006130030886998) (lf 7449468967) (lf 7449468967)) (node (lf 14832804045) (lf 720657311219318804) (lf 14832804045) (lf 14832804045)) (lf 3342673)) (node (node (lf 48930482233365) (lf 8412535051706494795828) (lf 48930482233365) (lf 48930482233365)) (node (lf 34088820293674) (lf 1130511268005314572) (lf 34088820293674) (lf 34088820293674)) (node (lf 130857387704486) (lf 7969786161343779700768) (lf 130857387704486) (lf 130857387704486)) (lf 819747494782369816)) (node (node (lf 6509830169) (lf 8265060179407863906358) (lf 6509830169) (lf 6509830169)) (node (lf 98531217821735768159698950) (lf 137999715794980) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 811091) (lf 909823887121399856) (lf 811091) (lf 811091)) (lf 116555346771992))) (node (node (node (lf 9740061028098951421958) (lf 8412526037910170271784) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 97318121824421) (lf 8486529206778466173004) (lf 97318121824421) (lf 97318121824421)) (node (lf 9003002018649834406036) (lf 7969714090555602108424) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3326221)) (node (node (lf 14161240211) (lf 7896026213243641315372) (lf 14161240211) (lf 14161240211)) (node (lf 131953275011216) (lf 131948912394330) (lf 131953275011216) (lf 131953275011216)) (node (lf 53332220182560) (lf 720658409120333846) (lf 53332220182560) (lf 53332220182560)) (lf 131950455947288)) (node (node (lf 85232590957989897410068490) (lf 7896161325630509187124) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911309471) (lf 1130514567077117972) (lf 105015911309471) (lf 105015911309471)) (node (lf 61030076801099) (lf 8781559994178788212768) (lf 61030076801099) (lf 61030076801099)) (lf 963864884028997656)) (node (node (lf 11208532131) (lf 8855401025763917086774) (lf 11208532131) (lf 11208532131)) (node (lf 113263389532354) (lf 1130500274902138922) (lf 113263389532354) (lf 113263389532354)) (node (lf 2007269) (lf 122058541940798) (lf 2007269) (lf 2007269)) (lf 1026943867054456856)))) (node (node (node (node (lf 548883) (lf 6715425576528734748700) (lf 548883) (lf 548883)) (node (lf 95119098552453) (lf 8486421110491804434490) (lf 95119098552453) (lf 95119098552453)) (node (lf 1062970472097464460) (lf 138001460625470) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2039929) (lf 111056043720774) (lf 2039929) (lf 2039929))) (node (node (lf 112711552835717) (lf 7896161319033439420456) (lf 112711552835717) (lf 112711552835717)) (node (lf 102266125508770) (lf 8486511196778003169364) (lf 102266125508770) (lf 102266125508770)) (node (lf 66526426882133) (lf 693631313126834188) (lf 66526426882133) (lf 66526426882133)) (lf 3244321)) (node (node (lf 7822230220957683957892) (lf 8855392013067104190508) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015642742935) (lf 9150666050922397696102) (lf 105015642742935) (lf 105015642742935)) (node (lf 1035953273856082082) (lf 82468741365782) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 1008922873824018516)) (node (node (lf 88521223348365) (lf 8412724202890844700724) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 1130496975293464602) (lf 1613893) (lf 1613893)) (node (lf 7449960495) (lf 7969903257133114802212) (lf 7449960495) (lf 7449960495)) (lf 954863182198259736))) (node (node (node (lf 2483101701) (lf 918820093004709916) (lf 2483101701) (lf 2483101701)) (node (lf 88858040197222780681601030) (lf 1026922976736215098) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12396644407632502292496) (lf 1130534361910591562) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007261) (lf 130856782774376) (lf 2007261) (lf 2007261))) (node (node (lf 1695903) (lf 1116985074618417192) (lf 1695903) (lf 1695903)) (node (lf 1062946280693907620) (lf 117654858448982) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16711885013) (lf 76971183226892) (lf 16711885013) (lf 16711885013)) (lf 3162439)) (node (node (lf 7896026205551422750854) (lf 8855464070661142249516) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 434201) (lf 138003608567816) (lf 434201) (lf 434201)) (node (lf 61029942616103) (lf 999887088541499418) (lf 61029942616103) (lf 61029942616103)) (lf 136348502524010)) (node (node (lf 14966595743) (lf 7822257256844736544822) (lf 14966595743) (lf 14966595743)) (node (lf 14295801989) (lf 1130514567882424352) (lf 14295801989) (lf 14295801989)) (node (lf 62129386946608) (lf 122057199845418) (lf 62129386946608) (lf 62129386946608)) (lf 112156226453528))) (node (node (node (lf 73735) (lf 1080949679992946716) (lf 73735) (lf 73735)) (node (lf 26940786663433) (lf 8412679180088710447180) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933972254741) (lf 5682272789415183171592) (lf 48933972254741) (lf 48933972254741)) (lf 3252619)) (node (node (lf 10805715081) (lf 7527082324569524437036) (lf 10805715081) (lf 10805715081)) (node (lf 3288703017) (lf 1026943867054456922) (lf 3288703017) (lf 3288703017)) (node (lf 123710025162959) (lf 81370840432660) (lf 123710025162959) (lf 123710025162959)) (lf 3309935)) (node (node (lf 5972959257) (lf 837768492777685044) (lf 5972959257) (lf 5972959257)) (node (lf 105015911211163) (lf 138003608600588) (lf 105015911211163) (lf 105015911211163)) (node (lf 62129454243941) (lf 7969849211738563002400) (lf 62129454243941) (lf 62129454243941)) (lf 92365016858648)) (node (node (lf 88521290514576) (lf 9150503894947532996662) (lf 88521290514576) (lf 88521290514576)) (node (lf 1605768) (lf 137999715991588) (lf 1605768) (lf 1605768)) (node (lf 2023669) (lf 96764003221552) (lf 2023669) (lf 2023669)) (lf 1008923970718318616))) (node (node (node (lf 756683911430455428) (lf 9150395800859894513704) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 96768366002340) (lf 8855473095452583051340) (lf 96768366002340) (lf 96768366002340)) (node (lf 1761367) (lf 747672311913824264) (lf 1761367) (lf 1761367)) (lf 3260687)) (node (node (lf 29139004497941) (lf 9150404810258172526636) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959873587) (lf 1026943867457142880) (lf 3959873587) (lf 3959873587)) (node (lf 141302345441441) (lf 8781370837496880168982) (lf 141302345441441) (lf 141302345441441)) (lf 918828891043889196)) (node (node (lf 102265185861787) (lf 8486457135990288580660) (lf 102265185861787) (lf 102265185861787)) (node (lf 105015844192414) (lf 1130488178931875862) (lf 105015844192414) (lf 105015844192414)) (node (lf 60480320978986) (lf 1071944679627030560) (lf 60480320978986) (lf 60480320978986)) (lf 94565113888792)) (node (node (lf 15235080355) (lf 1035927976699183158) (lf 15235080355) (lf 15235080355)) (node (lf 13691871426) (lf 1130514568553513002) (lf 13691871426) (lf 13691871426)) (node (lf 991351) (lf 909831585313407038) (lf 991351) (lf 991351)) (lf 1117015860944044056)))) (node (node (node (node (lf 1335429) (lf 8412526031313100505116) (lf 1335429) (lf 1335429)) (node (lf 125905424130181) (lf 8412670162993851039802) (lf 125905424130181) (lf 125905424130181)) (node (lf 5436465227) (lf 1130534361105285182) (lf 5436465227) (lf 5436465227)) (node (lf 1153058410315284696) (lf 118754235842630) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 918828891648401540) (lf 954855487093506088) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941055131661) (lf 1026937270387376212) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526426882073) (lf 7969714092754625363980) (lf 66526426882073) (lf 66526426882073)) (lf 3260711)) (node (node (lf 84022336846697872777953286) (lf 963864885371519020) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135252682399910) (lf 1130485978969063432) (lf 135252682399910) (lf 135252682399910)) (node (lf 57181383442500) (lf 909809595080851478) (lf 57181383442500) (lf 57181383442500)) (lf 123154362794074)) (node (node (lf 990878240020267148) (lf 9150593965840568942644) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042021381) (lf 137999044624410) (lf 55531042021381) (lf 55531042021381)) (node (lf 131957436235982) (lf 8781623046772594769956) (lf 131957436235982) (lf 131957436235982)) (lf 1026920777309929496))) (node (node (node (lf 4630618117) (lf 9150539909450900865052) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 8855473085556978401338) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728595) (lf 138003609223256) (lf 1728595) (lf 1728595)) (lf 966766)) (node (node (lf 2214731789) (lf 8855446054063609479208) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 1008923971389489238) (lf 3288719403) (lf 3288719403)) (node (lf 6107578442) (lf 76972793921548) (lf 6107578442) (lf 6107578442)) (lf 3293511)) (node (node (lf 48929945346069) (lf 1080958476085968940) (lf 48929945346069) (lf 48929945346069)) (node (lf 335897) (lf 1130485979237498892) (lf 335897) (lf 335897)) (node (lf 65428391780423) (lf 792718202181648410) (lf 65428391780423) (lf 65428391780423)) (lf 918820090991050776)) (node (node (lf 12819095703) (lf 8412553067204515938358) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311429) (lf 1130534359092019232) (lf 125907840311429) (lf 125907840311429)) (node (lf 1153054011731837104) (lf 8781505959779352690736) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 112157300195352))) (node (node (node (lf 1122439) (lf 774711500924616744) (lf 1122439) (lf 1122439)) (node (lf 57727112241161) (lf 1008918473160212556) (lf 57727112241161) (lf 57727112241161)) (node (lf 46734747664404) (lf 7969669054559328321544) (lf 46734747664404) (lf 46734747664404)) (lf 3178761)) (node (node (lf 1543675923) (lf 8264952087519248678956) (lf 1543675923) (lf 1543675923)) (node (lf 91882494582086001678942224) (lf 1117015860944044122) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123160269275294) (lf 6493947550754970746902) (lf 123160269275294) (lf 123160269275294)) (lf 92368036757528)) (node (node (lf 32437539397651) (lf 9150422829054728552500) (lf 32437539397651) (lf 32437539397651)) (node (lf 137451504222362) (lf 1130491477332590612) (lf 137451504222362) (lf 137451504222362)) (node (lf 62129454243881) (lf 882793493264105504) (lf 62129454243881) (lf 62129454243881)) (lf 92366090600472)) (node (node (lf 123156108132496) (lf 8412670160794827784246) (lf 123156108132496) (lf 123156108132496)) (node (lf 1663051) (lf 1130507971215212582) (lf 1663051) (lf 1663051)) (node (lf 2056439) (lf 1071978768916922416) (lf 2056439) (lf 2056439)) (lf 1080981565829988376))) (node (node (node (lf 614411) (lf 8412535045109425029160) (lf 614411) (lf 614411)) (node (lf 96768365985928) (lf 8265105231896812109908) (lf 96768365985928) (lf 96768365985928)) (node (lf 119311441748119) (lf 8781442887394336833544) (lf 119311441748119) (lf 119311441748119)) (lf 3195157)) (node (node (lf 83417800140907063963435012) (lf 7822338316140471222316) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3557187605) (lf 8855473106447699329120) (lf 3557187605) (lf 3557187605)) (node (lf 1153045214564909216) (lf 7231916392896497319958) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 98965106933812)) (node (node (lf 18143888236565) (lf 963869282344288308) (lf 18143888236565) (lf 18143888236565)) (node (lf 401441) (lf 1130496975025029142) (lf 401441) (lf 401441)) (node (lf 16175177933) (lf 1071978767843180576) (lf 16175177933) (lf 16175177933)) (lf 837768490630152216)) (node (node (lf 29140078370853) (lf 8412724203990356328502) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388921869) (lf 138000118644778) (lf 44535388921869) (lf 44535388921869)) (node (lf 974951) (lf 1071961172301447230) (lf 974951) (lf 974951)) (lf 126450951569432)))) (node (node (node (node (lf 1597575) (lf 7527091322972686172188) (lf 1597575) (lf 1597575)) (node (lf 125906229436549) (lf 8855401027962940342330) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449731147) (lf 138002265882694) (lf 7449731147) (lf 7449731147)) (node (lf 2056379) (lf 999917878088761418) (lf 2056379) (lf 2056379))) (node (node (lf 647185) (lf 8412679160297501147176) (lf 647185) (lf 647185)) (node (lf 26391299309580) (lf 8855473099850629562452) (lf 26391299309580) (lf 26391299309580)) (node (lf 66526963769369) (lf 999889286625263628) (lf 66526963769369) (lf 66526963769369)) (lf 3260715)) (node (node (lf 84023517546408279781031942) (lf 1035922479141044268) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 450613) (lf 1130494775062216712) (lf 450613) (lf 450613)) (node (lf 130307497435301) (lf 8781623039076013375510) (lf 130307497435301) (lf 130307497435301)) (lf 136348502523994)) (node (node (lf 2214846487) (lf 9150611980239078457396) (lf 2214846487) (lf 2214846487)) (node (lf 15369543875) (lf 137999044902938) (lf 15369543875) (lf 15369543875)) (node (lf 1974385) (lf 7969849215037097885734) (lf 1974385) (lf 1974385)) (lf 1116992771199516696))) (node (node (node (lf 11074084997) (lf 8412724189696705167388) (lf 11074084997) (lf 11074084997)) (node (lf 127005875298467) (lf 9150666026733141884986) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107586579) (lf 138004682096744) (lf 6107586579) (lf 6107586579)) (lf 17249018097)) (node (node (lf 3288473609) (lf 9150611973642008690728) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 1026938369899003990) (lf 3154468903) (lf 3154468903)) (node (lf 50033282596890) (lf 675621314945531924) (lf 50033282596890) (lf 50033282596890)) (lf 3178833)) (node (node (lf 1677910025) (lf 7822239241346715402292) (lf 1677910025) (lf 1677910025)) (node (lf 1531963) (lf 1130494775330652172) (lf 1531963) (lf 1531963)) (node (lf 131407143526567) (lf 7231916398394055458848) (lf 131407143526567) (lf 131407143526567)) (lf 1080949679992307736)) (node (node (lf 1318945) (lf 9150422830154240180278) (lf 1318945) (lf 1318945)) (node (lf 12027664488512300269574) (lf 1130507971080994852) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 140753663525040) (lf 96762392526896) (lf 140753663525040) (lf 140753663525040)) (lf 116554273030168))) (node (node (node (lf 22541666230281) (lf 7822230227550390878248) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288670217) (lf 8486511192379956658252) (lf 3288670217) (lf 3288670217)) (node (lf 117112149942421) (lf 7969687068957837836296) (lf 117112149942421) (lf 117112149942421)) (lf 3178765)) (node (node (lf 10403094675) (lf 9150395803058917769260) (lf 10403094675) (lf 10403094675)) (node (lf 132503030800529) (lf 1117018059967332442) (lf 132503030800529) (lf 132503030800529)) (node (lf 53332287299617) (lf 8781343815899115896854) (lf 53332287299617) (lf 53332287299617)) (lf 9060433944)) (node (node (lf 50031738707987) (lf 8265060178308352278580) (lf 50031738707987) (lf 50031738707987)) (node (lf 516155) (lf 1130500273425743892) (lf 516155) (lf 516155)) (node (lf 66527500738601) (lf 122056528674848) (lf 66527500738601) (lf 66527500738601)) (lf 819749693805658136)) (node (node (lf 2885984291) (lf 963870381855916086) (lf 2885984291) (lf 2885984291)) (node (lf 58829979607107) (lf 137999850012710) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056403) (lf 999906882167013438) (lf 2056403) (lf 2056403)) (lf 126450683035672))) (node (node (node (lf 80999653353768227677749252) (lf 8412553059507934543912) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 8855401042256591503444) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1108007568621101266) (lf 909801896888844296) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3277079)) (node (node (lf 99516339626117) (lf 8412634126500250615852) (lf 99516339626117) (lf 99516339626117)) (node (lf 16376045716) (lf 9150666047623862812768) (lf 16376045716) (lf 16376045716)) (node (lf 7181475939) (lf 792716004769005590) (lf 7181475939) (lf 7181475939)) (lf 1080962875676033076)) (node (node (lf 17594132414484) (lf 8855401024664405458996) (lf 17594132414484) (lf 17594132414484)) (node (lf 5033746499) (lf 1130514567211335702) (lf 5033746499) (lf 5033746499)) (node (lf 15906480301) (lf 7969759141945038684196) (lf 15906480301) (lf 15906480301)) (lf 98962086723608)) (node (node (lf 55528894275589) (lf 8855464076158700388406) (lf 55528894275589) (lf 55528894275589)) (node (lf 43985633099788) (lf 1130514568956166192) (lf 43985633099788) (lf 43985633099788)) (node (lf 7986667575) (lf 122058542219326) (lf 7986667575) (lf 7986667575)) (lf 136347495776280))))))
set_option maxRecDepth 524288 in
private def p32436 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19fc36986cd0cea1a5c07b8ec100722f5c1348bbe9f630a6414b8bbf04da2fea33bc61f1f622e4c75f8b7b1f6e2eac0d481731dd6037c5a28b61016a04cc33b4fb79d7e2dec05e81390ced3afe0d88ebe8cef3ed4027829300c2195c32c86d30daa1a4c33b8ec117ae03dc5a28299052e2efc1338bfa81ef187c7d98b6101ee05d40b78171014e00540494fb38c3e3eca7dac61f005600b45a28b611f67037c0c581709f63187c77a8faf86d63eb60dd8b9c9f570bbc1b183489e0f032c7834fa9827204cc5ab8eeb16693e9e5c7856b17313e963108623084e3db27d1c5d70c3e0c6c7d0c1b706d53e7e2ee85d71f3b15242ce4f9b856e0ae45e94f99884e135a7cbc2cb1df53e561bf80129f27187c1b4823d1d413e4601e8f849f1f09645dc4f8d81923d427c5c0df1da53e260538eb69f0f3e1c7c48b3502ee2ce27c4c17d02f22d527c3cb57171205ec59d4f8580ae1884311806f01523db62df859a9ed73db45b7819d16e13c4e0cd8ba7033a067c5c78ebf16ed164678980530cde1a5c0518591046d0a6e14d8f6b16813e0e064806e9f03078429d82369eb7014c7608f5b04693dfe36886949efb2ddc5ae8b211ef704cc08b429b85360a5c5dd4f6980a6093c7b44f798ad62f727bbc42117b53dd602880a31e32047a7b9c46f09b62f827b8c0c701453dbe1848a029edb067c0d18b889ed70a5459e4f69805a01827b3c61f0bae06b418d836e9ecb2f7429d8c1e9ec71b543304ebd9d7a0b5a7b0c53b0a5e30927afcb8d0a5e2e7a7aecbdb0a5a2f8a7adc53b17d93d6602280929eaf2ba419889889e2f3c5c34a4f558cd21b4c32f4f53808e025a7a8c03b01253d3e30f858714693d36312803b007a065a324c02b1e1a019411886570022192435783c09e97107c2108c1e8ca73d2c79c86991e1a194c59486b71e6d3d2e30f8b8d17ba15ac1bf8a3515c20f040ae86558d72028c32a86729e1b1a4c34c86490ca6195c35b8f0c9e9319b40514f099e120af430f8f0b171e2fb45f88b21084216945718a3702ba193e05186690cda192432786570d663c3678680649e8f028c1e0866d1e8b1b443594f4385520a327a0c6990d921ada79fc05300aa2f6a79ec075057a187c79e841b0b4a2c2c5718a3704fa0b5c35286490cd21a4c0518f3902ba2e3279ecbdf18423ce421086990ca61adc1e083c506fe11bc614842309b53cee0ed82909e7307841184f3786fe0f0279ac53b07813cce01082909e63014c30f822f1d82076c1488be69e5f3bac5d44f2d88422ff2795c0db1e293ca60308001022d3c9e0d6836a9e4b00f40374f239e32028a78acf1501453c86368867c9e3f0ddc5d64f1d8bba175c2a14f1b8c4618842db4f198cfa3c5e368866c9e2b19bc789ce65022d1a9e32986a69e23097c58c4f0f83462e0a786c00507813c2e0398075171d3c2606380bf16553bee30f8efb06d53c1e0c78eb69e0b1b4c33c4f03807601ba780c17502ee024c0218b589df706ec77d8c029dff014401780bd0272018477ec0a31d773aec32b4efb835a06ec1bb8bb29df3187c77bc1ed05213bd630f8ef383660daa751c61f1d9606dc7514ef188fe04a2777c30306d13bb60d181169dd7062476a4ee98a86090a773c05700dd3b9630f8ee3814e0daa770c1e905213b7e6178edd882e30d276dc6d30d5d3b6634286d50cd53b5e0d68eca9d933b243384ed58c3e05ba769c1b31d493b4606e81269d9f196c0334ecd822e018433c86d30cad3b167628ecb8c3e0daa751cea306d13b2611786530d313b1e27f856c9d8b06ec61e4ec38d32028c32986709d7f187c75f422b8c3e0a32111c223002e08aa760c1e1045d3afe07181729d7b028c3528ebb8da619a275cc17502ee05e45b68b511d6f010c0494eb580b63ace0f382409d6318842eb85d10c313abe02d81e704853ab62f786389d4f18942ef85d11d4d3aae067806e9d530ea42044ea7875a1192752c61f02e53a8e2eb831a9d43187c2ce80af06d53a7e2f483a7098e11920f7c1ef0bc53a762f284af0c2d3a6e04384129d3317bc31d4e978bd60bfa30dc5e50956186a74ac6051cf93a4e3028e8e9d23179431f86169d1f179430d4e8d9cc2009a745c5f90c753a260e38e87892a138a741c5e5088212947414e858bf618ea741c10308cd3a062f286010c3139fe06982e09cfb179430b4e7b898a06521a9c61f06a539e61ac863c9cef0084011850e88e704542394e75898e15ec1d984089ce7179c290863108c939c60f483569cdf0d5c736c1e9051529a602b80d104da01ba533ca6714d2153c2ad8a7094d329d42a88a6e94cf29ac534855514cd0d5e30f83569cd7029c05484d69cd302a405781d09ccf1ad4732c6cd0cfd398e05680269cc307ac2f14e5f88460fc272ec0cf0356073a72dc5b51cb3109c0584e5781c2112a72ac4c3081d394e300861a8867105c2194e51870a0e1c2f14e4f81ba04220ecc4c30825074e0ec80a703a51876258861c9c9b179430e4e4b8d5e121e36986be8903121c2ed848089ab17ac10a852889a7135405784d29c93087c10580269c8f132c3194e4587b612da721c4c30c6539061ed84bc8bab175407f82fe9c7f038407381929c7b039c0b64e3b9c762a4c2478ab89c77124c24c8a7e9c73110c22280269c6f084410d886c9c6b07b41224e33887a12da718c2d30539) (ReplayFast.packedGroup 6 0x8ce119852b0b393f9612482571fd53ebe0bc807e8d3f2fe47ea8bd08b1b013c09c819b1f9219fc366869f0d2e19bc03980bd015e029c0f082bf01463b3411b82470a560b842ce8293050209fc7f2858d068606ec60b4bcf827202f40cd804f1f5e01cc7e486790cfe1b4c36686570cde1a5c7fd8247049e092412b90091f162f3a804c19b015e3b840f082bf014608dc796852b200f1674603435d837e4004312819506ba3ebc0398625037e40040ca804f0272066c7d78fc90cf21b4c32b867f0d9a1a5c7fd8249049e091c33e86d10d0e036c0ba81611fc23b84601827903763f627f0cfdb1f162f345dd81bb1fc22efa7fdc139017a066c057804f1d9a018415c82bf058e000c0178ee104663f6c295859d17f13ebe09c80bd2002066c7d78ecd05720afc5c88fdb171d3ebe8008247049e09245eccfaf17210d7631281bf200206540ba8139017a044c0cd80af009e2e3403980db1f9219e433f867d0da61b3436886570cde1a1c0b0816306ba2f741f684051ff62f621aec0730336175c5f081bb063a2f5c47a835d07ba028a802c2c1056e2fea801c0bd01822ec2800c1a9036a06cc7ffcc1306e62eca7fec02b005a2cfc7d98b5a9ff700c40314ff985922fe27fbc59b1feb188431185be9fe72f0c12e8c249fe30dcc5b84f3b8a56090a794c61f1d8208bc79d8ba69d9b013c32e86c90d3208bc00680031d991976027865d0d023ca27f7cf1704693fb630f835f13653fae5e78fd517ed3fa614982e09fcf2fec1868b789fcb0afc0f080750cde1a5c05182370a5616347f1c59d18793f8606d81a300ea0d0c18681611f923c843434ee18c3e2ef47708be69fbf3f7c5d04fd583d23f527efc34317f13f761f88bfe8d731aac35c4fdb8c3e0a9c1464f559eaa028a76cc34301463b640b04fd997ce0d0c5fd4fd7873e39227eac61f054a0a3a7e9c0491fa3079c1104fcf8bba175c2a44fcd8686058259ac02b005a2d6459a8f2516bd3f2e05382e09f93036c08b4fc5868609fa7d4c07504fd3e462ca8f598c42188c2da4f118c4a187c17080a7019a05bc75280df03313b4e311861f16ab0a44159484f8c3e05bc3128ea501be066403c8ebf1f522d4c0a18b7081ef03dc75f82f50bae187c779831881ef03dc7e28b911e223d645c48fc517223b4c5aa80f7048e1894310862300ae00f47c181951f222e6c5d085bb0b4a1ff40e0884e9eb33b4c5aa80f7048e3d6458c8fc780ae00f47554fc59da62d5407b82471f8a015c01e80d100dd3f167ac8b189f871b1c35586669eb33d645cf46a18d42199636486649f6f00ac0178b391f5f2e2c7c5c0cd055a0b827acc26501ed3c9606682ad1eb13b4e07585d11e4a0bfc7694f25865a03da769c0f70ba2175c3108787067a3eda75dc0a316df3aec0314881802a00ec0cc817090f3029c0558f248e130dfc1df42f581ee0c9419b879a81ef174430f80f705ea22040d4817301be1c2443c831f05fe21aa384c7090226175c18c861f05ea22040d4836a910303dc30f888106be0bd47938b928e1303dc17a861f11020d7c79386eb97263afc5bd42f58c3e03dc440835f0c3e03dc31282f50e122e2475f8f8b03663b4c0b78b7116ae00540cc86eb0eae3e0c0998b1a8e1303dc3848756945f10f425c47098e120bd407b86eb028a05345178ebf16aa2c6401e8ee500dd28be5b78f8b16a51c2607b813b0ead0bd65c98ebf0c3e03dc44085d71f560c6443c40f781ee09ec17a8709145e3ebc7decfbd17553f061f88c0c9f7b0ddc5fd4faf9d7e187c0d481731dd6008406f82910ba2175c31182b106320bfc476831f11b53bd61488be8945f3afc2eb831911eb187c1af8fc28e1309ec5c882f506e22e4a17ac27b1dea3e5c5c8427b81ee187c13d8ef301ee09ec30f8fae84f70bd45c9835f04f50bd675f85d7063209ec17a82db11da0d7c3848b7a85eb09ec1af85d7063209ec2e8862116f61c2447682f50422186460a89fd1416156c50442f58ba20bf45df894905ea0d22384c5d10bae1884184831f06522f5c13382fd1f6d09ee2e885d70c3e23d416d827b1f823afc18c89bb06c22dec184831f17ae255413382fc84f7187c51d836906d602bc0d981b70b363b147e28589047a28d207bc61f1f7a3bcc7de8293045609ec30f80f70e121c1c5c78a2f171a3f1415f81e1036e0a141b7869d06061b4434a8ec0945f17442ee86230c3e099c5c582fd0a4628bc4aa4fc596de175c30f8b8d06360c244dd4fbd84f603dc7de8fc09f870d844dd4fc1972617442eb86210c3e0d844dd831704ce0bf430c89551f7f0cc451e4fbd8ba2175c310861f1d7e0c644dd83290c3228f213dc0f71df609ec7de4a2f83fa28ba13dc29304563afc2eb861f063226ec1b08bfb04f62fa27decefb1f7719d45c9427b852e2d141bb827b17553ee6606841f182d3ede30c89a881ef0d7c07b4fa181be05ca33bc03100c919d61b88b9085e30c145c6427b83523baa07bc34906960bc417782ed04f60a4c33b80f71dea2c647d0867516720a6414b8b8b04da2e427d0ced717123b2c0cd81b716de014408b867f0d9a1a5c7608377171a09ac5c846758c3e19d47d08b6e8ceb04d45aa8f0702762e2207bc29317262c9475f8b7b1f622d140648f511f6606245b08bab02623afc5bd80c91ea206245d5819f1f662d8402881170cf2)) (q (ReplayFast.packedGroup 6 0x5e45d38ba303be0a6413f50239e5a019c800815b1dd205d41ac81bd176605dc0bc8b6b0ba2037480f82fd020d40860538095169d407e1198ef900ce3fe48058f2d20023c2c0cd80a70156012c0218b4120222d1a80ec38307e13ba611980ab0bba175c0f382671dd13c0680082331df23c2c805819b009e019c7fc80a30cd61b5434286690da6195c79680a705c2091c1338065000200ac017816117463c0459e5011809e028c33686d10d6619ac36a869b0cd21b4c32b803106fa0f04032852b048e090c0ed8fe904fd00a602780170052404280dcb8316d62d3c06d817b02c140661198ef92002405e07b8fa717410f8e2b583e2859b2fd480082331df22e3c0cd804f03722ddc09c8fc906b60b3280ac1af17e93fe61608ff8a02719b436886b30cd21b4c32b837b004a013c018806507823cee1238f3aa02301941238242a017019c7eec421083230d27e0c1390599019e057805d00ce107420c8c291f5b0fc41c183ce80cf02bc2cd859f0b3a14ac11990011df23c2c0cd804f00ce3f045fb8c330582028c7d6866d08621b441f986b307da0f041bf8c2c9f83013c057819b04663be48008f0b0b3a14ac0338fad0b36167c7e081af17ea3f746184fc19f82013c057819b04663be48008f0b0b3a14ac0338fad0b36167c5d38bb11fbb0b0421a80a309ba19cc35c8fdc9f83013c057819b04663be48008f0b0b3a14ac0338fad0b36167c7e0843509ba3f7435986b50da21b34336867f01460b045c78bf50372134c5bb846f0272036c08c4fdd809e0f141e0846f06fe134c8054fc180ce3cb4057859d0a5640041198ef91e16066c0278c3117e22e6c0dc834305822e04327813904ba0b345e3817502f23c945a64fad8d861b1c36886ab0d6619cc1e080a306f60dfc16083f117dd019e80080671f5a2e4a033c067182a06ec61d406780ce191e7d78c13035a2eca033c0af0b36167c2ce852b0336013c03381bb1fda303c09c80db0c8e0f0435786b50da61b3435f867f086a0d7408c4647800a00443234067815e1674295804f029a099403386570da61abc1e0837f20153cb67e08f2d1df62fea796cfc1015e18843118fdd1e5a3db46034fdd9f823f745fe500f850a18d425a81e503c61732803c2c10686003c008816707be0a127eed00104663be47858fc117ce0b040cd804f014619b436886b3015e301480383c106f60dfc7ee5007815e14ac2969006a01b0dcc5d4426384c6193e027864e9f830ddc77d83711f81402e057804f18560fc4611837b07813f067d78c12850308cc77c8be920023c2c057804f005e077c009828106f615ac7e0500982723f2276fcf4b1dbd3fb660981b916f53f8e80282bb17d108ce1198f35815e3e7a119c233036e3cd47b3cf67058e0b245eb4f6797ca0b1460b4f359ece30f47f18233036e3d9c8008be118262e747f68bf506863cd42108c229e6b3fb45fa81e120022e74039819b015e013c051866b0cda1b54368869b0d660a142b58c2b07e2308c1bd8f349fdb40045ce8073033602bc027861f052200940f483f1179a30ac124802f083e3fb27fdc375174d3fb60518feb8cd21b4c32b806486170c2c2e64fe3846606ac80142339ece08cc5c14ec39d8608c27b3c233037206ec5bd81af1fe13ca620b80a2846708cc7948f671f5f06bc0dd8baa9ecf044c1198f2918263d9c5d94f299f5e08cc08990010bae0d6418e88f51fc23ca47f5830d058a066c057804f1fda1b2434c82350a56162c7f14fed809e1a0409f8fc88ccb01fc33286989fd7095c61d4f29861a0b147944fe783c20d0c7f2c29304fd3ca60d780db00e62eb45d881af0336029c02780c10832028c7ba86690cda11bc36986d109a61afc34a84dd1e5210d4123824f0b3e0ba45d44fe1973a06bc5c44faf84662e940d78be09f370d844d84efd86c23fb25e7c2931f110b3606d80730d1a0582119c139017a044c800819b014e013c30f823306060da4166830d172601cc5e78f77181e191c014802b005e00c45a28bbf1812025479284051fce303412782b9082e3bf40334647a0022e4c06d8073027202f4057804f00c6195c369864700260dec1f88c0d06fe302a7bbc61f03b6078477a4bcf827202f40cd81751eee072434786d10cb62f3a7bbc1bf2002187c1818369061a2e4c06d8113037a04e40cd804f09ba134c23781190cf21b4c32b8bcf8c4a06fc800819502ea187c1818369061a2e4c0898139017a013c0318067005e091c1278fe11fcd1a3634386850da21b5433e868d023216360e4835d88de137426942cd8c3e08cc1818369060e2f5a119c139017a40040cd804f06ba08cc5c680731f9219e433f86d30d9a197c32b866f0b1a028c1668bb90cbb00bc12d8060859b02f4053804f059a0184014802b167e3c940498bd505523e6a166d001171a01cc05e80a7048e0b345ea8f2505c22cfc149802b1f5d163605785dd0bae3ddc7ce8be4846704e405e900103363f942c68b9104662e2c7ea8b8f057e3b3412b8b9e846704e405e9001033602bc027824903ba3b3432e82c70d922e8434c82328b1b066c7f28bcf027202f402780731f9219e433f86d30d9a195c33786970b1a2d0c804802b049201827f2c139017a093c15c8ecc8b1b013c09c819b1f9219fc36686970cf21b4c32b80bd015e16347f28ecd00c20b1c001802f0d3e) (ReplayFast.packedGroup 6 0x28c33486d31f5f1afc2184f95849e3b0a79dc36b17d13cb61ba8bae9e030efc77fc46f02513ade02781db0022000c0f083c100ca3cec5ee4bcf82ea02a40bb817916ce3adc5a5415f82ba057c033861f179e3bbe1b58c129d9f187c764c36b18192f3e039861f06862fd477c869d05222f8461581db03d20b145e6802f1862013c0608417014619ac36a864b1f2a308a59ac1e104a63b24051469d8c3e1a361488025084a0fc2119c04f0c3e2fbc6148ef9018208ca166c29117e108ce1488bdd03d20b145e28099814609240178fea80cf026403381af02af03046184099a006019e8008067172e019c166809882730d0c0b340998466019c04c81bb0b1a06e477c8bed0272302c1a181568d172edc60b8eb906860a4c0b3800d04fd19761a1864d8ad6403a166c1af184504e60dc81bb00ce40041198ef91e16066c0278bad16fa0b3406d81390d1916362c682c11815163677c8bec859b2df45f68c0b01b63f32140cc270836308212dc6d10c99055e0ba80671e5a40041198ef91e16013c5d68b7d17da05e409c815716921a7479286d11fe63b3a0decff91ddd055e0ba8bad02ee05e45b28b491e4a3e247f28bc28133308c033d00104663be4785819b009e019c805809917422e3c59a82c30145026604c806704663be430f82cd02ae096c51281bd03762fa460b865d0ad630320dec2cd02ae187c12d8a251dfe019c80085dd0bae06f4762858b0a86288a12dc2cd02ae3bfc04c819b009e096c14081bb1f5e3f045bd4281859a3bfc8058067200208cc77c8f0b0336013c140868b01450a0612d82cd0b1a036c780425b859a3bfc0338159050206ec345825a859b02645e7415782ae3bfc04c900b00ce40041198ef91e16066c02790112026028c7e482cca0273bfc80082331df23c2c0cd804f0cd219ac36986d50cae1a140b1800101b62dc40a68062a023055c77f80992016019c80082331df23c2c0cd804f02be1634051868b1f9306ec777cbe90586305a345c2331df24004166c1bd059a3b122c6c099033619a433686d30da21a2c33e8eef03763ebc7f681390b1a409a777c66d0da219f477f80992002066c027861f037a191c78081391dde3f22780cb831dff026408981b71fd9197680082331df23c2c805819b009e02640338c1717d20b0c05180af01560fc480983831811055e04c81570cba2f3e0df86468cbb0a040dd806705023b141198ef904b60b361618bf484b70a040db8f2d046605d404c900b20023be4785819b009e028c33486d30cae191c0bc82cd169e3c945e6825b1dfd0b360278b37029a3c9432e8b72850305d404c900b00ce3cb480082331df23c2c0cd804f17d2305c5d582c302ee05e40518b61168a19ac7928f890daa2efc149864b0d360a0204cd00b00ce3cb480082331df23c2c0cd80ab009e0d647fc80a30cd61b54342869b166a0b340d581af168e0264780816117ea003406c80db04fe2d4c1498bcf1e0e2dcc14c8b369e0308cc77c834320292d1e7858b4702ce3ba606d8b82968f0d0c5fa409982ea40041198ef91e16402c0cd804f00ce3fe40518b35059a06bc0d5866b0daa1a6c3428f2d02b62fd45a38ee9203602641498f00813302bc05386250c46024c04c8019008e0fc42044ee99e4a406a5a3c0ab014e066c11990011df23c2c796900b00ce3fe402780a3166a0b340d581af17ea404433586d50d360d6405786250c462f3c774901f20423c041498f89168e40742074f01a00208cc77c8f0b04fe077c5e64ee9815608cc796806706b2400477c8f0b2016066c0278ff901462cd416681ab179e029c310862300f20acc2da82e6979f175c13383191d652cd680580670466400405780ab20320fc4809838317290b3680082331df23c2c805819b009e019c7fc80a30cda1b4433e8b35179e0b345d34bcf966a40041198ef91e16402c0cd804f00ce3fe4051866b0daa1a6c34283431dd205825b1c3f307d92cd680082331df23c2c805819b009e019c7fc80a30cd61b5434d86851e5a029c0558175166a2f3c7c38f01068640440b3800d01b209fc5b182932047011c0494f01974e05dc5ae4bcf966a40041198ef91e16402c0cd804f00ce3fe4051866b0daa1a6c3428bcf0686059c774c00d04fe0a4c7804bcf82ea40041198ef91e16402c0cd804f00ce3fe405186690da61afc32b8f2d014e2fc45d3817916823c94021809517760fcc017842f0386018a59ac175200208cc77c8f0b2016066c02780671ff2028c33586d50d363cb4165815b1dd240948118003005e2cd45dd8b3d179e09fa811d00104663be4785900b0336013c0338ff9014619a436986570c4a188481184f5037240ac8148b7116ae40b60998062a05305dc8148b52a0571884312902309ea06e426e82331df2400478580671ff2402c0cd804f014619ac36a869b02b63cb4774902502ea19a436986bf014e407c815902917622cec04a83f3085d40a680082331df23c2c805819b009e019c7fc80a30cd21b4c32b813900c5408e1198ef920023c2c0338ff92016066c02780a30cd61b5434d815b1e5a19b43688ee9204a05640ba867d204606e4269846f205240b45b88b57205f04cc08c502d82ee409c5a95029a00208cc77c8f0b033640ac8138b3b174e40a45d1502b96ee2cdc5b990299f123f960ef8fe4a04f013c09c8118a04b))) (q (q (ReplayFast.packedGroup 6 0xb0403981a5009e028c33586d50d3600a429b81e300b6160c33686d10d6619a436986bf0cae0d0c6148eb7050a09fc149864d17fe40ac2d283c108620e04722464d80e6069402780a30cda1b44359866b0daa1a1433486d30d7e195c3268c2d1fd519360548073009e0014007806502c2091c0ba8bcf05ca2ebc2cf87091cd114de1a182c100e619320f2c6350b99078e014802f058201cc0d2804f014619ac36a869b03c62f747b281e104a63b0a0f1c5830bae17742a68343058201cc30f84b50ad60a1451a81e503c614dc2e64029805e0b0403981a5009e028c33486d30d7e055c0338c1b005230bc213859b09ae167c614870989ba10d2014c05b005e0b0403981a5009e028c33686d10d6619ac36a869b0d0a19a436986bf0cae0d0c0ab8067200e1c2479b8281077e14ac1f983db07ee11bc014828309b60a4c0548427012e2d4260dc1570bba175c60d8c2f084e3e7260dc02f058201cc0d2804f014619b436886b30cd61b5434d86850cd21b4c35f834302ae401c3848067009e0a041df83db08de0a1426d81e1084e2f92384c067009e40ec1ecc42718690a0602783bf06ba10ba017c157005e0f64384869d1fba0a02384cbed08322fc21ecc42307e2009430f829107b11a4602783be87b3019c21184d709ba0fc41bd83ed07e62fb411786af0da61afc2178bf0805f1c247a5870905920694039804f014619b436886b3005e3be45f7820117d908be033804f2075080677c8bf120223cda017c7090592069481b815907b2307c0d2807317b612d4164804f0146187c14682910526076c0f4866d0da21a5433486d30d220b240278bfd1786093c0178201046208bc175900087b30b2403981a5009e028c33686d10d2a187c12c8bdd1eca306c5ff425980e6013c05183d904b22f5281dc4db08de0efa12cc6690da6195c027861f052207a45dc802f04b201921ecc04f014619b436886b30c3e14ec79b82911802076c7ca415980e6013c051861f1faa3f6c14682910526076c0ac83d9183d40e606984f887b319ac36a864b0cd21b4c32f8073009e2f0c5a4802f07b10566039804f014619ac36a864b0cd21b4c32f9039005e40ec5ee8b3f06fe056281dc04f0a76092476150398cd61b5432586690da6197c039804f178a2cf41bf802b02b3056403f5037859201cc0d2804f014619b436886b317de2f4c5f68f438a763cdc5f8470982ae1c2476f8bf91df22f941ac8f67034a01cc02780a30cd21b4c32b9035180e2f46127804f0c3e0194015802f16a23d0c5e850358cda1b4434a8bf91df22f941ac8f6700ce013c30f869f04920774148822f003a0084181830d024e2e1a384c1a500e6019c21384d709ba14e477c859b17da40d42cf87090d5e1b4c35f843517e140d68188c1f2067105c6105031883a1064614500f85760b145ea4c1b8522093c0ed82308e13019c21384db08de013c38482328a73109c7cf430b81a602c20afc0db061a3dd20abc15f0616308c80781572052304c29c819d1dae2eca29ccc3d058610840398067009e187c051866d0da219f429c8be106de3b5c1818c1a8a730b0c2108538a053055c03981a5068640a2815c6210c46187c2d285bb0b1628ea814cc3d18461084161804f014619a4369866d0da21acc33586d50d361afc61890291fd614b461d502985860dec00883ef050a0fcc2c38430a01f057c61e8c23084201cc5fa900f0a6a304c0d280988617055c18550278a5a28d2805cbe1187a17742eb861f18462cd62a6865d8a7628d2185cc2b061614d4609453980e6019c027861f1dae0dbc5d98303033a2cd229ac0671d950c2e0af8c3d083e01cc02781a50592028c33586d50d360c2c77c865d17e90c2e0af8c3d083e01cc0d2804f0592028c33586d50d362f841858bf50ad60d0c0f0828486172f840af8c3d083e01cc0d2804f0592028c25a900b1806093c18585a318750c2e16480a30cda1b4434a861f1d7a0a4c14781db1d8608bc29c85350615402e33586d50c9619a4369865f00e6013c30f8fdb051a0a445a7829303b600ac1ecd00b00fe0f640acc159002540962968c32a0430dc4603501f817a030480dcc0f20333b5c5d8501580ce187c809c36b17ad3cee181836e9d8b0e0c0668412983b3be479d4c179d8a305a33bc04f17ca301c60e824f0ced40462968bf6a01f02fc05a80c117e230047ed8b4ca01700ac04150098a760924327500386e22ffa616c52d1859400629c85350b993f961828bdc82bf057c21283ed07e2308c1f9837b18621064060859b0b3a167c29584311c963faa7e6c5331875098e05f841d04c5057e61880670c3e057c7f28bf51f9a3bbe0d28eee9f9b16742958c2b00ce187c7f98c1306de3f346118f37882e013c79b4ff38b3a14ac20b80c100e6013c16080a30cd619b436a86d10d0a1a6c359900718463fae02783c09fcb166c03386210c46187c1468291003a02c416e85be82bf30ac61880670c3e057c7774fcd860630ac20b80c100e6013c35986b50da21b34336867f01460afc5f08ed718370c3c5d990091705057e611837f0152105c060815f00e6013c0d2809917ea0b0405186690cd619b436986d50da21afc34d86b3078214ac2cc859f08620fcc1ed83f507ee0a0c60d8b4f05263d4a04cc04f0c3e3be41488be103d20b1404c8bcc9f9302fc05a8b429f83) (ReplayFast.packedGroup 6 0x58e0148073009e0014007837f077a018c0b18baf03862b42795c3bf078a0dec1bf83f11eca30ba04cc09918252d1e2998c1483a32d147ed8be8813310640398067009e069479d8f670852028c0e8846f1e5601cc0d2804f014619ac36a86850052054c04c8b4683a319b436886b30cd61b5434286690da61afc32b81a501521064014807300ce013c1df83c506f6001400783ef00c6059c0b183f3068605d4217903509ba070c29d81d117493cee0d2841900e6013c79d80a3058a2f8279dc425083219ac33686d50da21a14359809f04663faa795c0ad1e3f175c18b812c846730ec2998be0813f06940148073001e0dfc0b38343046500a6014901f013d3c7678f8bfc9cd3129c24246738d7e10d21f3c0a31e32046204fc029013e14d4605409f805239a404f8efb181d055e1bd837f07e230a204fce6902ae019c04f84d709ba136c237802900e6013c20c83e71df23b2460b8efb17d22fec16185a5086a1b0c36386d10d561acc33983c5014605748154f1782a6187c0ce8f6b17563c4e187836e9e133be45f84ecf894e13e2734c09f02ae019c26d84d71cd218943108c2d094e40e2764c4190b3616742cf8e4b8a56392a734c09f0052055c039804f1f3e305c21083e71cd208bc35986d10cda028c0ce901a9d6f3b5c607422f8842019c26d846f009e08bc1bd837f07e23d941e24e69858e2f7a117c421045d0f9e014809f1f3e305c210815700ce135c26e84db08de01cc0278eb707ce39a429d8ecf17ae0b0c76b80a3033a2e92734c04f013e055c03384db08de135c26e80291f3e305c75b83e70842175c2ee854d00e639a47644ecf8c3e3d9429d83f117a600941484ec988423d3c725c3c51c9610d21f3c4210cd219b436986d10d7e1acc21783bf078a0fcc1bd83e71ec93ade014809f1f3e305c21085d70bba15340ab806709ae137426d846f00e6013c1bf83bf0d5e1acc36986d10d7e19b421a81591cd3057405182c7202905662cf8589146d027e014809f18163bec033861f0052055c04f8c0b06de0c0c2138c17082a01cc0278ed7175a06740a681591df20c3c5f68eb716f905660ab809f0052302c76b8bad033a187c033836f0606109c60b8423082a01cc0278bdb058e094c0ac80a31e2e3d6a04fc029013e303c77d80670c3e00a40ab809f181e0dbc1818427182e1054039804f1dae2ec40ce814d1cd23be41878bf117023ade1618f2a9cd3027c0ab8029181e3b5c5d8819d084e305c211841500e6013c5ef82c70a76094c0ac8ec303c22fc260ec067009e2ffc5ee8f65049e3cf2329c66d0da21acc33486d30d7e013c1bf8f37077e14ec2378bd509a61694384409f8052055c2138c17013e0b0c211841500e6054c033804f0c3e194c60e8c0d06de3b5c18783031ed62dfc09f8f2a983b30740148157084e305c04f86210c46187c2b58f1d146a16242da8a3a983b055c211802900ce187c764841500e600a40ab8427182e027c161804f02ba028c33686d10d6619a436986bf06fe3cdc1df846f09a613742c484348ca700a40ab8427182e027c1618423082a01cc0a9804f00ba17742eb854d183a39a45ee8f6504a6194a734c157084e175c2ee854d0052305c033861f0ad628d429d9012983b00a40ab8427182e027c1618423082a01cc033804f0c3e0574051866d0da21acc34a901503c214ec79b82371e76303204fc029013e307477c8efb17d130760ab84270c42188c04f85bb0052305c211841502a617742eb861f0a9a2844146829304b2057451b853b20562f5251bc61f1e9e28da12ccc1d00e6013c12c8bff17ba093c2d28ebc983b0af41638bd49423013c02e8be717a6093c29d8f08813f00a4033861f183a00a40ab8427182e108c20a807300ce013c2ee85d70a9a39a47678a0f013e3f6c5f48bd31dae0b1c7a18f130ca9027e0148b45013e3b5c0ce8b3a941f1894311807907ee103c30f8a110b16283a734c02902ae1054039806702ba056c734802b013e3f6c7658be8813f00a40ab8427182e108c20a8b41013e2cfa734c02902ae109c60b8423082a2fbc5ee809f858e0562015c02b06fe0fdc04086630cc21b4436a86b30d820a02014c0290182027c6104c1b8ad626ea04fc157005202f405a80c1169a02fc6008b35068602cc033805d013e135c6168c1b07da2ec420284e9079930b602d80b0813f055c211809e98373e7c017cc29186a15ac0174b35969a3f6c5f8469197f23f6c5a8409f8052030405a80bf013e055c02783d9185230045a6837f1fb62fc429b86d50d6240941e045378d3614da017c5dd0bae187c59a8bde8053055c03380290846135c01786910c9a30845e7c6210c46106c7b68c268d2300bc0ab80670052108c26b86210c46108420c8c351eda19361f88383003e0fb431180b1019a0762017c02902ae108c1f8806709ae0fb41f9837b09b611bc01782c100e6069402780a30cd21b4c35f866d0da21acc34884dd085e3082014c0292062307c0149031206500a601782c1034a01cc02780a30cd61b5434d80290c9a14dc60f464d805200bc1608073034a013c05186690da61afc0ab81e3184e0a1603384d709ba30842cd859f0869057e0d2807302bd078e2138c26805300bc1608073034a013c051866d0da21acc33586d50d36055c03380290a6e078c26d846f077e0e0425b41e3805e)) (q (ReplayFast.packedGroup 6 0x169457385690b163fac1e285f907021732000c02900e6013c30f8167144e0004006806505a209fa15dc61f1fb2301c51282598b0e289a0abc6210c4616ec5f38bf90b4a2b9c2c58bf51e6e108c5f7409f8272019c30f8427013e19cc7898f0e813f019c30f836b084a018c039804f0c42188c0ab9005013d055e21281391df2018c039804f0c42188c5f48be70576027a09cc0630052054c2ee85d70c42188c09c85bb0a9a0dbc12c81a5182e16342d28bfb17aa300c0ab853b08462b842b58c1c8b1b2b9c2c58ae282af013c5ea8ee102ae14ec1248f0c84b33a8c031813906de096413c8073009e028c2eb85dd0a9a188431185bb005219342c68be117ae2f9421183430ca63d9451b464d8bae17742a6861f17aa3f64603853b14451636039804f014619ac36a86850cd21b4c32b802902a6093c7b580650a76000460b8fdf02cd0dbe7518f6684b3188c031861f02a604e42c6828d052207a415a8293004a01cc02780a30cd21b4c32b86bf06de193412c8bd117c919361f783f3080a10c42d286768b1b175c2ee854d0c42188c2dd8a1117f10dbe5ea8ee12012301a09cc0670c3e109c777861f00ce0dac09c415780ce187c1b7830317aa3b841248f308273109c031807317c2300c60982c5049e3f347b5409f8146027c29580998b7e1662031c06700c602646108099082a10746188c290c9a135a04cc4150832105c61184d70c9a307a031c09900ce018c09c81a51d6e3c5a09cc13900c6308209cc53500c6026477c8073009e16340ab81bd014604e46074157809e16745f8852b181e055c1608f468b1b018c04c8ef900e6013c18581bd0146303c33586d50d76018c18580991df200a40398c3b0d7a108c1ec815518510c2e2138c308403159c2e640638132016c0338063040206941858f16850b136c73484d6840314d4031809900e6013c100858d014619a436986bf050a302c77c802900ce187c61184d7184e19345f68343144a193e2b58c1e850b0a14611420180c6026477c802900e6019c027864f037a028c33586d50d7604e45f48c171826055426b864d181904e633686d10d6619ac36a86bb0d0a026477c802900e6019c02786bd09b6135c237864d077e080400781388d7b00a40398c3d17ea40a40aa8c2a8c9f026477c865b0c9e304a32dc067009e136c26b846f09ba3b22327c05d17ea3fcc7d68c2a87c70e6c1e7406380ce187c1b5806282ab0dfc1f1406380c6302c04c8ef90c9e018c01486210c46187c6138bed068628942c385b5144d018e32780991df200a40398067009e187c77f81a51e2e19cc5f48c17084630341bf856b1832289435e81550da200ac41e865b168a063c5b0802d0292018a77fc0991df2193c0de802900e6013c051866b0daa1aec77f8c13182e108c606837f18313bfe04c8ef90c9e06f4039804f014619ac36a869b0d0a19a43698657015200a461d834302ce0004006806504fe091c7f44c3b9df22fd421182018cda1b443598ef9206a08045f7464f884e193c339c1a51825193e21380991df201cc02786730c9e028a339c42701323be40148073009e19a433586d30daa195c3428c1317ea30ec1a1826502ce0004032464f98260f861608bf4813f19b436886b30cd61b543428f371fd6027c606409980ce3b2c04c41639fde028a04cc09902c6303a140cc1706fe14ec7a341638132058c20a8f9f045f30842108c3482c7058c04c8281034a01cc0278f9f1ece028c33686d10d660f841178c2087c3019c26d846f009e3cac6134281805217742eb861f084e0f646108bdf0a9a14ec1af8a2282c730c404cc28102c62f5c04c802900ce0f8426d84d71f3e11bc26e8c17181617742eb83bd0a7615343578ae10da6161c33943e1805201cc21384231816305c606853b06fe3cdc60c86b10daa1aea0b1c1630503105420c841b1f3e309a0b1c09905023e7c7b3806709b611bc7cf8073034a013c051866d0da21acc1de866b0daa1aec34d86850cd21b4c35f865709ae13745ed8c27085e0fcc0b183ed183d058e014807302c60fdc1f18b491fb62fb21dec04f1e550a060d28099005201cc027842708463d9c05186690cd619b436986d50da21afc35d86b3077a2f6c5ee8be506fe3d2c14043bd80e6069402780a30cd61b5435d869b0d0a19a436986570bae109c2ee854d084602b4014864f183e0ef40b183e08c9f01cc0d2804f014619b436886b30cd61b54342802900ce187c327834302ce288c06a800f01b614ec1df8eff170d193e03981a5009e028c33686d10d6640d481b853b1faa193c79b824917893dae02780a30cd21b4c32b806500063b0a7adc61f051a3cf616e80b098330f8c1f08be907ee3f6c5a240998132308a5e1c04701290ef616280a900e60fcc1fa83f718322d247ed804717da3f9c04b4163834a01cc0278005200e01945f682491faa2f0a04ccc1301323e7c7b3841900e6019c02781a50146058c06983bd07e2007c05843bd8cda1b44359866b0daa1aec20c802900e60ef47f58f3d1eca14ec1f08f4b87c60fdc7a1cbd31fb62cfa79ec66d0da21acc20c83bd1fd62f9479dc533187d0ef61bf8c2a82c7013c20c8f9f0cda1b443598f2b0cd61b5434286690da61afc32b81a50bae17742a68c3d02c60fb41f883f306f610c42c48fea82c7188431284f50832058c7f5853b17c1) (q (ReplayFast.packedGroup 6 0x2ddc099830d022e19fc366866f014602f405a8ba71dd62d02119c0631ece03040008067009e187c11984db08de0b341f683f107e60094011837b07063a945ca8ba1171a3d7c0188421078e1abc35b86d30d921ab434c83990522000407b84ff009e2e3c79c825704921462166c0c100ce08cc26d846f09ae018c7b385d70bbe0b3475f8e68859b3b7c000804f17422e345cc81e30a760dfc7ea83c717161adc0ee82490d921a6411842338182019c11982c98c4a187c2c641e38002405a060c0c103c6096600080f700ce187c1ec8423173630a40b9856b00420b320f1cc31018302b403180670bba175c30f82c9018221f475f81730042196a060c0010592078c04f80631ece03020f1c00101ee078c211864f04b10306060841500ce013c30f887d1d7e05cc01080d501be0a445f68bdb16fa2d9403a830d02663c524a7c415000203dc027805d00ea028c33686d10cfa08bc2b58bdd16fe19245b3422f809e2e1c5b6864917c9017620a804f00ba08bc5e98b7700ee0c340518f191ef921f60008b968053030420a804f005208bc3d2cb7f16ce1aee03a802d02663aea164c5d700c60b2475f82bb015a187c03381730042177432dc54304b914d618c82408577187c033817300420a4406f80d51d7e000407b853508460aec326c1a7170e2dfc1f0c56b16ed0aee7fc80c1082a000407b804f07c20b7403a80a30cda1b4433e82bb009e14ec5c38b6d0c930c347bd43e1818210540278029185e2f741178b7f07c22d9a29acebf0c3e019c0b980210522037c06a80c10a6916465db8eeb16a114d6000809f1ff2013c61e8bf517c22e0c5b583e180ea078418681330b210b765fc853b17a50b2600080f717420b2477c83e0859300045d082c90182105407b8b8d0a760b741f0cfa70703108c5ce42dd8002013c7ea8fdb17162ce41248648846700045ce40638002019c312861f0702000403386250c3e018c326806304663e7c2cd800100ce30b45cb80d305be0b7478842338b3615a47cf865b0002019c61680d305be0b747888b9c80c708cc031830a84670004213809f082a02b42b48067009e187c12c8b9700ea0b0475f817301462df406a80df0cd219b45b286d30da204cc32b867d022e14d41868bda80c7109c2128c2b04663be40008427013e1054056856900ce187c0318ebf02e6008412e852b07c200a212ec5d706320912031c07704663be40008427013e105405485690596013c5c782c100c600a405183f307ea0fdc2958669172a2ce42cc86d3008e025c32b82db173e3edc5ec825d00c908ce213842518560004213809f082a019c30f86bb02e60084148823305821af61628bd2846715a411980288d770004213809f082a15a45c682c5005219de2998b9e87032e4c76a81730036037c1c08653884e304a326cb9b0b1b3b540b9801b01be0e061c080b08ad3000403380bd016a03045d88b4d1dd62e6a29ac00100ce013c30f8b971d7e05cc5be802101aa037c5b2802d0266018408b83bd848e0c0c12041398002109c04f8425082a04e46154381819a034c0cc436f884e2fd21a2c3bf1db6195a0aac00100ce187c5c9815517d1096600080670c3e2e5c0aa8bec845f0004033861f17322fbc0aacf3302e504e600080f707b6018a04fc1a717063afc5ce406380ee013c01480a30a5619a42cc86d30b3e3eba014c04f00ee195479b40018052000406080bd2031017e5eb8c170bba175c2a68c0b0a762b82014c001018202d405f80290ba2175c310861f1802303c59a834300c6017c43e826705fa18644a78a29066a1e9202fc0010052187c02f87a480c7303c2eb861f17be0c5c18289b280030004031809f082a3fda000c09f000208ba04fc5350002303c04f81550002018c01483430c3e289431086230b76096461a409f813e04e477c837117d10556000815500e6013c04f806302723be47f180a30cd61b5434d86851e12303c0008063005201cc1a1816702ca003406c817504fe0a4c14b829516d22d345e38ff7009202a404942bb9ef22f920aac1a5181d04e600080290bae303c18b8efc813f00040318c008003018c000841508322f3a000c0631df604e4000815518163be403186210c46027c2dd80010052187c6138bed0b4a0d0c51341558272018c3108623013e16ec00080290bba175c613854d02ad04e6031800117f9027e00080631fee109c611400180c63bec03186210c4604e42dd809f0052019c02783451df20aec00081a50ce6305c26d84d70b4a055c23784dd1c95000609c83451df206f401480630c42188c2dd82bb013e01cc02780a30cd219ac36986d50d7e1aec0008c1717d216940aa843116c63032000c139068a3be40de8073009e028c33586d50d361a1433486d30d7e195c01480630c42188c2dd82bb013e019c1b7834300010dbe5fc85a5086a137426b8bf4868b018c3108623027216ec04f802900e6013c2ee85d71ece15341a280a3034a305c0ab8bfa868b175c2ee854d0c42188c2dd80670cda1b4435983bd08de136c6018c3d02af16942c6413980c63fdc04fc0630052188431181391df2027c77d85bb0576055c0d28673182e2fa421185a5181a15ac57341578052018c09c8ef9013e3bec31086230b760aec0de8073009e028c334866b0cda1b4c36a86d10cae1a1434d86b302ae00041a18345182e) (ReplayFast.packedGroup 6 0x1a6c213802d048e3b045f0402d9e7e109c05482e1052600a41a18bd7181630540f08533046d00a613f81e117c100267e785988003187c033836b0002019c30f8009172605cc01182330002002403180f700522f5c77c8be90ad6305c7d28c1280571074605402980ee000400486eb1726187c033817301be2d840998ed502ea018c05e8fb517f63da432c86d50cc200a40cf8bab181e3bac5a283f7010100a6031800917f600043758b930c3e019c0b980df16c204cc05e8f690cae1b4c33c8669057201dc06a804f0146046420a846f09b6304a004c0630002019c02780290012016c77c8263005600b404e80a1013e108c26d83f107da0304237837b07e63afc5c88b9717420efc5cd86af090e0182016c00100ce187c0168b9702e6008c1f88423184500b6033804f0c3e00c40168173017a008c06f83f107de105421183f31806017403280a300ea2fd2032c6690da61afc61880618b4a10c202ec04f17f22e1c35d8b6c805b0004033804f17223c2c5d080bf0842028c33686d10d6600b41f8837b077e11bc26d8b9c80630004033804f1d7e2e447858ba1017e1084051866d0da21acc01683f100460dec780402d80020e02015c4251fed002601480630002019c0278009013a028404f842309b60fc4060846f06f60e0c75f8b9517222e5c5c68031049e0d14032400980c6403c00080670c3e00245fe8b9717b602fc75f8173049e037c164400980c600a4807802b00ce187c004817300460fc415d842318610026807802b0002013c5d08b91171a3d7c21080bf049e3dac7868009046100ae0008067009e109434e83f100460e0c7528b9517222e5c5c68b8f006202fc12780650cae1b4c34986771e7100a600080f70052017477c81e31d7e1934014805d1df2078c30f806702e6037c03180bd1d7e3fe4015804f00c22dfc5b38bef005a04cc03a80b5014610545e78c28816b013c5b740618052017477c81e30c3e019c0b980df00c602f475f8ff9009e01dc03080b50145018600080f71df2058c02786690da6195c030856b02722d72030c6690da6195c027813916d90176015887d1d7e01740d38b7c80bb018c014802b1ece21f430f806702e6037c05e8ebf00ba0b345fe405d80523d9c031802b10fa3afc2eb831d00ba018405ac41f1db90186115829300ee187c033817301be035476a8175017a3afc02780a30cd219b436986d10cbe195c33e822f016a08d47fe8b7516b601fc0998b3f00c20aa47c7423580ee013c051866d0da21a5433486d30d4a197c149800101ee093c16b85851dfa3b0c11a83db00060774186808316e60aa459b40b5809e2de45af864917a9017630f806702e6037c06a8ebf016a0922015c02900c6000407b805d1df2078c75f80bd02aa19340f1861f00ce05cc06f8ebf1ff23b7c027828500561e945f7402b8c3e019c0b980d51d7e3fe400080f7009e175c2ef807702c6028c33686d10cfa00ac26d84d708de1214274884f023100ae7fc804f00ee028c33486d30cae000407b8ebf0c3e019c0b980df1daa05d412c8257005615ac1ba8590850b000407b8c2b17ea15ac61e416387c22e1a0aacbff17ce15ac603405d8052018c0008f6706ca3afc02e809f01820aec12c405d80c600a47b383650c3e019c0b980df01aa00842eb8ebf017a177c1cc828500523d9c03183651d7e02f430f806702e6008406a80df07323b7c027835b014619b4368867d02aa00a40318f6706ca0d6c05e8edf00ba300c115829302c50d6e03b8c2a82c7093c2eb85dd0a9a013c61e8ebd0a763d3c1ad816280bb0d9475f80bd0c3e019c0b9802101aa037c1cc8edf009e01745fa8c3d17fe01d40f08f651f290e6630f8291129d0d962eb85dd0a9a3b7c00086210c462e845cc8b8d0a760e642dd8365146d0e6629d807700022e4412780bf009e0c140b142c996fa0b245b242cd97ba2dfc5b3824f05930c340998ecc8183000403385d70bbe069c0d0809f16e2136c26b84e9090902f603380bd017e3cbc7e4405d86fe107403b900f0c3e019c0b980df01aa3afc02780a30cd219ac33686d30daa1b4432b864b0cfa1a5402e80c102ab2dd45ad8f73205d030630f806702e6037c06a8ebf009e0784009802d16be2d4c127830d1d81017630f806702e6037c75f8be716ba2ddc0aa8bd2805300a40318ff68053018c0008067009e187c0568415084e15a404f80c11d7e05cc01080d501be0a44131802917fa307c5be8b6500ee00b409980a30cd219b436986d10cae19f47b48061022e0ef45ed402980c6187c03380c102e60084148826301be3afc0008427013e02b402e825d0a5600a2131d0051fc62f9a014c02918662fc46148c0100ea098a12bc569009e2d745bb8139805a40b202ec61f00ce018c060817300420a4406f80d51d7e0004213809f0ad21054027900f00ba01d405186690da6195c09c856917be2e045b48c0102ab04cc7b4413980c6403c2b480c11d7e175c18e81391df90306000867480c7000407b80670c3e018c0608b93182e05cc01181550ad608ce60683f10846304a0aac1550183018c03386250c4603041198ef90592078c1f683f11d8a30b2119c2330182019c164887c8493013c5c38bf917ca069c186822f0cfe1b3434b8ec104ae30fa05ac61f00ce05cc06f80d51d7e000407b804f00ee107c2b58bd316ba))))) (q (q (q (ReplayFast.packedGroup 6 0x5d40b04133800200be1ba8b1a8053187c014819b005e2e4c5cc8b8d00ee014c1628f35202e2e847ea8fdb051a107c5c58b39052600d4099805f016e3f82099c3f7173503de31086230b6a30d45a88c3f016b0fdc533409d8c4a188c30f840f032a02d41a1806501ee0c345ef8ba5013a2cfa07bc61f16e22e0404e8b36816b2fc45d38bd316822ddc1fb8179061a207a04fc61f169e2ecc618809d82f20fdc41240658c3e26ec4d983db135900be0398029033602bc79f8f9f1dbe3d9c0178c0d17ae305c6058f7706fe01945bd80db013a15ac5f481d11faa2efc01a80130c961b5433580a3016e191a04ec06516f6175c18e8bd7015e3e7c60b8c0b0a7617742a68f6e80cb044c7f6402f8bae00a40578f9f0bba153430f802f17ba30bc7b280b5037230aa017c029015e3e7c7b385d70bba153476f8f3f00e6066c312861f01ee0c7401781af0266019413c8fd51fb60a3414881950526076c04e813917b62dd45d28f4317720dfc06d8179006a02dc009809f00fd04e61868b7d16e22dcc59b853b016e2e141258ec2813b02747ae8f61013b187c4dc89ef02b62082032c5d70bba153430f8065013a2f6c5e98be3068615ac81341338bae17742a686250c3e2f945c38c27061a30fc29989b913de3f7c0ad8fdb032a2082017c5d701ee0c7401480af1f3e00ba07bc5d7005202bc7cf85dd0a9a06e418b8efd17c20c1409940b5863a2dfc18680a186be26e204ec30d016a0d0c5bb40658c3e01941a18c1a8053175c07b85dd0a9a02745d08b8d17322e4c0148fdb0c4a188c18b840f060a04e204ec02904f202840e88fd5177e00d45eb805301ee3ee460680731ece187c14881db18160dfc04e8b7b01b6068c009864b0daa19ac05180bb181d028607b8f6700523f6c31285dd0bae188c76f854d013a0c7420780a117ba2dfc6178f6518522d2c18689ef1406272c05d815f017f10f472240a18c4618947ed840f0c3e0a3414982910bae17742a68f3f03b609e40508139017e0c345c08b3706c6283a09ccfdb04f204e40f18f4302ca2f7a09cc13913dd078e29d8c21169205961fb858b139904e650183db139502860398b87186a1a4434f8c2701b60282017c02f0bae17742a68be1026627bc7b08c3c8267187c25a8c3d1ec2280c4dc85670682079204ec61f0052027414840f7805204cc21380f7173904ce30f8291003a3d6c2cd40f78052187c1488539013a30ac29c8f3f00e63f6c30f829103b60a341498fd51706036c6188c23179a2d3c050c37f006a0fdc05d80830026027e12d8662813b008400e85d70141017e7aa8082805317742eb861f0052027480b81a5181a2f5c5f48c170ad61534605805f0a76057451a409d813a2e4c29c809e813b14e43394067860a02fa017cb83061a2f82014c067005e175c014831d0bba153404e8c0d17ae302c60b8b7b0a7615ac7b7409d8bae00bc2ee854d00ce405c014831d0c3e0d0c04e8bdd16fe30bc7b2830d13710276033802f202e175c014831d013903061b0881c813b0d0c04e85d70bba153405a80bf860e2dd205ac61f061a2df45c381630cb902762eb85dd0a9a187c4dd89b90ad62f9479d8c2680cf00bc80b85d700520c745f48bef17a62ddc186806597f217742eb861f17da153416e89b913de280c1a084b50c6a0802017c02f0a722e72017c029005e175c18e85390062304c29c83431dfa30ac2ef85d709121894311861f17062f84611830d137626c41ed8471135a30dc1e4840880630004597402f8a722fd2014cf0b006200a480b80b5013a034402c86250ba217742eb86210c46177c2a680c100ca11bc0eb8e5d00ce13740ba8f4d14d2148c1e583170b6a049c01180d501ba119c1dd83f3005e0d0c6068bd7182e02fc607402f9dbe3cfc01781610d0e1a1436886d50d661b04795842d184a168461340c18c4a188406080f7182503063128621018203dc61540c18c4a188406080f789ae136c23c84f881830d0c61e856b201502d601480b500ca02a421484cf03ad02fe60a8f610ad6168458540bd82b228ea05ac031005210540168f0b1e7e02d46068bdd183e018c61780a30cda1b4434a8fe51f0102d60148f0b00623cfc20a802d016a2f5c605805d050102d679f84150152187c1a1802f016a28942b58bb7018a028c33586d50d0a1a6c3458164805f00bc61040b58686175c2ee854d1e7e105430f80b50ad614dc51a86d50cd6028c0628ba50a762eb205ac415015201642eb8be5176e078406280a30cd61b54342869b04fe0a4c75c816101aa028618b8126813b00042ee85d70c3e2c7c5928b2916660d0c2b5854d0cba2c9a014c0590052034c05884270052034c2eb85df00ca11fc033c4a703ad019602c8f1e80533e7c016842700522ecc062830a80c730a40628bae80bb303c0628baa809f000458d80c5165500c60188bf917a62fa42ee85d70c42188c5f6854d17e20b7418b85b517ee0c142d08a048063000459080d100b20dbc058402d805a0b0415f8bd6805b1af45f44029884e3c2c5fa802d00520bc45c94029882a3cfc051866d0da21a542138029048e00c45eb8c0b168e3ce2018c30517c100a620a8f3f014619ac36a869b084e02a4170829300520d0c609402d882a3cfc051866d0da21a540168b8d172e078433b8236805b105479f80a30cda1b4434a866b0daa) (ReplayFast.packedGroup 6 0x15c75f802902a60bd4312862300ee0f741ef809d1fe2069c1838065081e10247d9803b0132078476086990d921944031839b004e0354009813b16ae00e45d1409986e62e92031c6710d02028c08b80d716ae03145b4404f9fe200d61838064805f00fc534402980a2014c5ba400d9d7e000458f8b2916362c5c16281a1061a01dc02980010c3e2cac0278417014619b43688695001a08dc0ed81e105222c82006c001166214cc593400380063eec0018b9900523be480b8b9706fe10745c98b8f0582000458c8f0b00b609ac0688b9b001a00bc5c4400d80aa068406280a30cda1b4435983c10a5616742138b9c800700a477c8003006a30345f480630132304c7d28c170ad6003204cc0350052000c0008b2500b6175c04f831900022c94067805b0482005c037406380022c940678ef900b6188c031403580523be43108623006a02641a1822f0b7e3e941b8861f180a05546038c010b4228ea04fce5d1e9a3aaa04cc0291df200d41b88be6806b000c0148ef900b6188c06980350132027c031c26b00c602f478182b2817b09ac73f409f868600042ee85d70c42188c30f8b29166615ac2da85430179026600180d300523be402d8001164209ac78180290006000477c8b2100c609ac0698623013100d6014800301a6016c01a826b005f3c0c017409985660b82017c26b01a63be402d85d70c46018c15982e5005e005c120824306323e440d580b080c709ac02d803f1d5500d600080d3165e06bc2138c2c805f09ac069805b00dd003660b8ef917d22fec0008b250c42188c13485b7182a2efc15785a3052a24da001c00d00063ef2006c003001a0802015c1e70449003600680290006027c0d28ef904c604cc09c8343013209a42e882fd0c460abc31085d70c32091c0158f0b0bba3b7c2a18035005e032431285d70c42188c2ef80971ea210240c983c9074e043427c80dd00c500be2ee85d10c46148c312840f01ee056401740998052000c04f8ef902720d0c015813300b601bc3128621014e02a40b2402f805e02645d480b91675026606180b7168500d602a8f1c805f028c33486d30cbe00bc5d48bbd168605e401a829900fd00be14d8ebc80571894311861f007a00ec7a680411f0e1044413882907b62092006c029000618840d28ef904c63c2c3118ff7084e04e4017815f0cd619b436a86d10d0a1a6c3599007013200bc295815d0782308a001c00d0052000c000802b164900360068001165200a4001802a801b000c0148ef91e1600ac0064063890a134a015c6210c4616d4068826b05d100360d28ef9037a000430f8b331642107c2b58343144a1c1c29b86d50cd6013c05140039ffe0004213859b0b3a167c2958003164a30345d5802b181e0174605805506fe0f0435786d30d7e10d421884df07ea30441e48c08800700a47ff84270b3a14ac2cd859f1df23c2c0d2800317de30a40318c1f0582015420c80a30cd219b436986d10d7e1acc21a835d0789000e0d280291ffe109c2ce852b0b36167c77c8f0b02ae09ac068815d05c20a4c0f282c10466000c0068bb1175a02ec1bf8b3b07823e2c3588ba30daa077c34d8fc4801b0b04149815d0b3a14ac06280b7184208d41bf81df1f8a1a8c35c83c080070d0c160829302ba06942cf80a30cd219ac36986d50d7e1a1434d82831f8a003400181df02ce0f6c02f8431046b2f1c1568b4c8467109c028805516fa06e461641e582ba3be45d38bf117da031402a837f07821abc36986bf086a10c426f83f517e60f245f5415d883a40ca0abc0011642013c5958b270582105c02a837f1e8d03661b98bae813b0dcc5d3402f80aa308a014c02f00523eea017c029000218843118073005e2c946068bd717f6014c15c823301b2305c7dc8c13035e303c2dd80c70b4a055c0f286690da61afc04e4157982e2f5c2ee85d70a9a302c0ab853b02ba28da06cc5dd0bae18843118c13084e0362119c02f00523ef20f1c5fb0b990276067870903ad00be017802920420dc431086230b76175c30f8bd5062e0c1447a835f013901961af8064813b161c4de402f83c6188c014809d0c3e0a3414881e9056a00bc065801d0162109c117c371180500be31080290c46027401780af1ed900be311861f051a0a440f482b5003a000409984270162032401742019e5a2ffa04ec09d03c702bc2cd80291fe90276014809d200504ce60183751765027e000802f805e2c8a04ec029013a0dc45ea409d805204cc04e809f084e078a0f2c4171ee1078e2ee85d70c42188c06cc5bf0a92165a04fc053201e069404f8bf5068607846188417019e01cc60180c7014619ac36a86850d3609fc1498f511e0e05d45b580d902c1027e31286230562103c5fa8343169e30c430f83f711e20a5c601409d805204cc80786250c42027404f842702cb135c76784da813f032402981a500e604e41a181e102be19ac36a86850d3609fc1498f51013e05d4774816082bf30c420b80a3018e03145d4409f8076032402b86250bae188c2ef8f51012e064c20480dd07923bc204ec621005218942eb8623081e065404f842709ae136c27c8479063a027204fc1390686027a09ccffb17cd04ce80781a500e6000458f8b2b16422c8c02980c7082e0d0c0f080a30cd61b54342869b04fe0a4c14b829516262c7402281331e0e032c58a809301b2)) (q (ReplayFast.packedGroup 6 0x7b40b3466f83ce099c0b3466d8b1619821a3c27d068d19ae0f885e28cd3189c31086658bc607c41ab46639c16137c6ac46618bee18e232fc0d30cbb06b4058465b81a619660d780b0851307a414442538046193c71c8108849b093463a82531b31097e067803f1dcd0936130824d04be31ba1a2c4c5094211041a2465789fe146a329c3f7010105860d180db02c10f9e02883e68ca3013401341df83be0a647d4464f8a16193630485e28c9702a42cd464981120ac2323c1590af615f404d4635884214b411b412f8362038c097461d8ade18661ac82790185185e2e086368ba309f42c38dac860f0c1c679459789fa14622c9c439091a114a2c8c3611d0916362af86148ae313043194569898204e22b3c605022318fc07b410b8222005408545378b0e18e229ac3a702ad14be09c85298bc2058a293c1390a4b176c73e45238c7e18ca290c5750b7d13de73e85d9037913ce3018e7c89d3190473e44b59d16121e1b984e288db0244209446b8c161222234c60b0631119e1d6815588820552232c3ad02ad10b606984f1035e396a1f0c6430c650f7e32184f887bb11040b243d9895a04e21e3c3b302b10f1610d80a28787161c2b8434b86be0d2a1e0c35906a50efe1d68e72877b0ea42094399820204ca1c0c5090a0e009a1bac1cd039602c20c1c0f503050dbe10a80a286cb156c30a435d895a13c21adc2ed06990d562578e90830307140c0435189fe15ca1a2c10302c90d0e21d84bc86230054110430b87da0fc41c181d880ff00cc02880b700fe00a4782865e80ff05f403f430181720fe401b805e85ff13140cc42fd8b4214b42c942f589ee18ac27942f18bc63984013850704510b9605d803707f6020a160c4a709e101d603a82c11db10b7602c81b701610b360dc8126859313f428d42c586ae0daa15fce97044d0aee0dd8e588537128c2208e9e8023014c0088236850b0c442f1428385da0d1a140c4df039109fe730822484f703e4102802684c71a8403f425d9cc208a212dc37d046d09660db805c84af0ea40b1424f80423a5c114424b8c7e3932124c1290c160c5a122cf41046d017e038805e8053067c01442438bca18720b0c07302c1020e0388082848301541e1423780aa0f0203fc07100fd08d602a83be846301541e2405380a608c208fc051023d046602881188237014408d411d80a2047208bc051022d020603880808073179401c42338d561b1a117c6c90d9d004e36a864b002508ae06d80511dd90806064803b1dcd079602b8eaa83c3180474e41db89923a0a0e8c5e51ca506f62f38522834f016c12041a180b609120b3c05b048505962f48466824f0164093412d80b204b2097c059025d04ae02c812a8253016409441638bce14820afc5e70a5105762f3852482b3179c29341578bd211b20aac5e908d104e62f48464826717a423541318bd60c0207bc5e50c31036630f83548187187c1a8400d87ae003205ec6011d21028e2f582fc813f016c71a400180022cb204cc001165101be0008b2280cf0004592406580022cc2031c1ab00bb0164768404f8c8a18ca01cc4ab0c06185a01ac1af09b50036001861f06d23e8c001c00d0006400c60640038006054c2eb8ebf06320bd4000861f009e06a40b9801b006a2c9406780391df22fa42b58c170ca602c201cc003009e06a47758035168a3b540c38b610066054c3758051001a2fec30f8173004205d403b8bd70612093477a82b901723b0414b8664806b000c75f800d009e06a477585d70632017401c803480bb0dc45bc404f801a3ef40068371201900e63128623081d00a606b8131022d00360018ebf02a600042eb800d1df200e4123827b04d60c645928b29162e2c84014856b060e06a477580d3009e2cca01cc00d00b6000c75f85d70c3e00e40d48173004214d201cc00d00b6000c0008039164a034404c806e8073003477c805b00063afc0a985d70c460c6478882f51d6609041598029002e3e0a014c00d1df2000c0008b29164200a42b58b32805b008c1dd402980022c6c0d080771df2016c75f861f02ae14ac2ce825d015e00840b9400d80063afc0a980010ba2175c30f831d001a06a47758ed502e6061c010805d005a00e401486eb164a2f5c5a28b6117d209b47d882ff177e3b4c18480648053187c0d481730042017406a8ed5030e034c775815305ea3afc033804f00ce1894311840f0052018c5bf813516cd019617c88cc80bb187c1484039800600340d48eeb02a63afc2eb831d0c4a188c01c86eb181a2f5c5a28309181e103c1fb8c1504aa21c201cc61f035205cc00a801b01a63bac75f806f007100a601486250c46103c0318bef185e2dfc6148b4b00ea069c08b841b01763c8a027c61f02e6006c31286230162103c2138065185500e600086250c462c7c5948b17061a103c032400d80063afc0148153000200343758b25181a2f5c5d5819f00ee00e4123826d177e305418481dd009e09e411581d105b602dc0048f67182e3ee42978ec2809f01dc5eb802d17d23b0434c86c90ce2303c02e8f288073000404f8b24801b000c75f85d7063a00347ed86250c46103c02780d8801b000c00680a304da091c01c40a38006003404fc099013b03447734099807a189430f888080c7058c032830d17a615ac5f2403980063afc2eb831d005a03642ee81f31dfa) (ReplayFast.packedGroup 6 0x2d0c13c8b8906ce20444cc8351169a198c5a34999969e2d145998b6510a1204613c8b8f1022178c5bc8b3b04f22df40e283510c0e16744cc858b1aed2e3e4b8881913260bfc5c6c1c509c52e2614382c696872d8c32ec65d06a5198e3318b3381ea07146624b27818e3f02409c32d06622322408c6271641203e5938351133e0ce4433464787e2008c1c1838b0c3e09e41eb8153069e05b40d48647054e0a9416d830b02b22e24407815904f2204c5a1881304f20d4440888b106662bca408c8110cc5204e5a2844f169e204607a8b32901f0e0c1c5838907ae104c31785e3101e251c40983431021203e4b883431311200e40d88030656203a5c4c3f107160e242f2863f170f178c300859d0b69191e3238b2e970718fc2df4b2f87e20e0c597494796fa0d44305898f128e07141b08d5096fb0d444c28e3312f5148e2f28522965f104c31585be904738cc4b3464787e2008c0b681a902a600641c1838b0712187c13c83d700f20aa4203864716fa2d8c4118b210c7e0d445c18b2f15192e0e0c1866297030d0c5bfc33115bd2d8e32184f490472c84313863f0bc6208c41a81811521208e2dc859d0c9e181c0c1882306c22d8a5bec27916fa2cb41a88b7b13092df64b8898916f710ec25c4b7986a2263a593cb271351287e1af8a1e83d307a40ac4b7786be3a2a5bac33114650a0e1af828296e712c42784b7183d206f21b2c9a706ca266a5b7c33106a20f0c5844b6d8ab61b02598c08f16612dae18f8a0a96d30cc45b3ce8b15812d8e1988b6296cb0ca44114b639d162b2a5b0c329128d2d7e1d483ce96bb0cc45534b5b863e27925abc5890cc12d4e198872696a30edc2094b4f86622bf25a6c33115e52d2e1d580269693122c7474b4786622a6a5a2c331154926761a883c313392d0e1a8889306662a6a5a0c35107862a6259fc0f508b12cee40d8329101d1cd60e38734967326a459bc32912912cd624987bc966707140bf4b318756104a597c18110652cb64b6835112e12cae3c583290ee9198e1988848889f0cc442842ff89160bfc26f8663089e331217fc2ff1c110d362b985c909fe0d344a84b29893212344c04b27867221aa592c9ab078626a217fc44f199909ee26282fe834b084c13d4075834a01d2127c0dd049d0bf621082fc8d8f161c363470986761c22369c5e90da512fe21e84be9647190c2df4b218aee16fa1ecc4c107b1299e1348a66936706d44d940ab899602aa58fc1ab0251090e2a785968053014401441718c82090a0b7c61f02e2008c0b780af07e206cc00144a98c8212a258dc5790aee2c7c0548b1a963f15dc1f64b1d870604ca58dcf53012e00ec1e7435d8c6218a41ae4b1988460fb258bc5010ae52c560fe82a0962703cc33f468583f61a12585c5f90c6d2a5625181388a4f12bc2934a69804200541134a67807e3f4251dc2671d6909061be8240946f109c0dd84d68eef0cec19887768ce70e4c32b417782ee19cc69641358292315c09a8c4c946b13040b24a298c12289e282854294470d5c1528e6e94232a841c98a70941f07a41124a058bc639444dec50d004d26ee24c861493730dd4267812883db07b414549b38846135a4d8c2e10af20ba2069c0d3039e075c17082e901331314321809880b3016418981ef0bc60e2c01349ad8922125424b8a94929f1b8424c80a50dd1014e29d805291eb10ec228417782fa05dc648486f8c160c7238ac1630bc204ca36ec0590bc21764244469f8b120d8433040998af218ca006c00d0131046663f83f91889001e35a8f451cca3d2400381188a9714140de45478bc21764242446d8bd6391a186c54b0bb2151a0a1c5ef0c6d02ae2bf846c814b23d4255869f061a04fc18680ab014a1a7c0eb88f50916015c4378143095e0f3c36e838f0e2a115621c845490df02b4055805909b233aa186c0ab015a016402b830d09b23162186c0ab014a1a7c0eb805b00ae21bc18181150e2a3184186836d18c921be05580a503ae02b402b886f09b231a2437c69f10e221ba34fc87101560db447a80ad00b6016425584d90d3e1b6a49bc57502c523d602b83d291e3016422084848d3f0d8434f48cd82823142440c13b189121f66288135189505260a68149027e32f2438c05b00b2181418d486f838e1c0a38ac1c70e291b7636e81c70e1d213e02d8059063520a602d88278a0a1522163c3530521014e163805290431d041988734903f02a42ce43e987060fa240ec1a301b6047a3d2c4470b7b0e2c2f145b98b7218a42de4709866e0cbc437470786761e7217fc1951f420bfa375c3750d911b562f886148da71104368c60b0bc51b3e2578e9e8d9b13fc28b46c9898a13d2363c4b70b8e15b2360c5ef0c2911362e3844d0a351afe31881950326010c04b46bd8a0a058a35dc60b08fd1ace2c285010ad91abe2bf809105611ab61cf83b1004d00b600a802c808f011c04d46ab81e219fa2fec5fd0a021732352c2ef06c60d1a351c4fd0b991a863508c8b07ea321a350c3f707f2342a34fcd050612368234ec4b11cf912a625484f28d370d8c2e8469981d6115a34bc4cb081d1a562c186388d2703ac0cb46918c0e1212345c4c109420f72343c4ff0a311a162ae85188d03126c33a467f88721244229467d89fe09f41ed85728cf309f42b746778876391233ac43b08a519ce0bd8c968ce3))) (q (q (ReplayFast.packedGroup 6 0xe6626383b507310d961d380aa85d3131c1d38107026502b61da841280b301642658091015a0ba47998173032e043400b829085d302bc1b242c78b162b62141c019044d02b602c82830cba0cc4163827907ae0ba45a080ad144e2a9a174c2c7050609e41eb82e9015a0f0c197880085d30b1c13c83d705d120ce2e584bc815b132c30f82870122007c5a28832803f007c05642c785060a1c1eb8847096e12ec2e18153058e2dc61ac863a969b0cbc3ff4b458bca19043194add888e009a423c32f0fc10be622c845105f2113232ec05905060a1c13c88470cba2d1419884cb0c3e148c1eb8add06a22a6a5a2c287108e09e419884cb0c3e148c1eb8b2d86a22b7a32ec0590996187c29182830cba2b745a24b1782a60d0a56ec43b15330f5c25b465d8996187c291865d050528965a689aa906720cc0554a198bf60d8431c4a17847a0c32435c42507e20e0c055428385060ea405548478996187c2f386330122190c05583a3106602b605683f0908b058c41ac38b07e120ce26583a3076e0fc401380a9015e05ac0eb8194850709e41eb828316590d3619d878285070f5c13c828308760244265834302a6065c0758457071e02aa176c33b0f0d0a0e4c483511309016602c827907ae0d34176828310662dc41a883c31532211c4358a30906709e41eb8b7106a20f0c56e435b86622a2a141c059069a0f5c141835b165e20d21adc27907ae0d6a227c60308fd0d6e1ad8b2f14310a0e02c834d04f20a0c51242ed84f20f5c5b882ed06a2113c4228a1706b620ca422cb7105da0f5c13c8351089e1a3477b8b75162e0c344224b7587ae09e41a8886b172a2dd2227cb9516fd0bb65b8827905da113c50c883506b7056c1ad444f96e20bb45ca844f07ae21ac7df4b958c7e1a342da42ed9dee289441e8a8715b603d417682fb03ea07ec45582db04dd0d3602c834d16e325441484b5d87e225561c5838302c525460f88b70869b09e41eb834d165920663048316869b20641a8834d12a226140ad8816903325544c4881910d7056c1a14481884a16d21b2c291004a0fc202cc48100b209e41eb886b06ca2d741988a2787862a921b2c86b090201641b28331144d1b562aa86d4944f2e24143827907ae289c1e18b9515d12e5e3038542972b2e545c88b0c972b17dc2c4834302a60b1c5c9c3590c712c962f085d908fd289e1eb8b11162e2c3c18f8a29141921ae1eb8279090201641b28b2510d60f0c5134b9187521af2513c3391c6e0ea40af486b87ae09e45928b89134e289c2ec833910d608440de4a27850e2e441ac8b93144e26825c9c5891d592e461948949058e0c645b7c1b101c605b24cec32912950d9602c848104f20f5c1b28b6f13390d961b28b45171f0cc45b44365965a26a42f78365093a1e1a5c4c4250b352df6245847e96f312743f54b69965e2ba25a6c6c713192d2e3d283f08113171c2b940598902016405480af084a2d345a5808896b70e3c22b4b4b87522da2420c15306a506162828b64811319040ea862b050e09e41eb8089082601e4153884116f206145518a91106a07142728d770b4a35220c2c185165e2b4a0c2cb2f107a03d40e28184811319041eb8405011221065a082e987860d445978adc81132de40448aa3152220d40e28d771ad616846ba4089871e2d2c044884116fa2b4a044cb2f107a03d41d582e9061a2d9411e85e10b2602245ad4b4b871e2d2c57a8aef15f613f42a7851696972e1c597883d15b62b840e285890a9e35e2174c2e916952e1e5978ae6969b016421280a90bca120430f83d70c66100c5a68b6996d22e0e108815e96fb03d421d8456969b09e40858b4c96f32ccc5964b69879e057c01f8998967f17dc2c4863680bf015402f409f967e2a8a02cc48100b22da2044c603095611fa02cc62b07e20e0c20980890b360fc41c583890706008c00c82a9054e2d9400f80b10bca187c4cc826f013e0164302836706312da61f880230032043c1c1838b0902166c13c83d702c62d32152c275054a09ca5b2c6010a852d3607b860116ca2d344ce4b6581ee18045b280f70c0a0cbc18f879a96cb2cb43c3899b1342269c40c80f10a9e334a5a6c35116820f0c58088470b1603d466a4b4b844e0ad25a1c5e50c3e178c1a9860506d92cfe2c48a9c9677161c2c58a9e8c8f161c2c589a28903191c21284810c5616d24a3ce570bc521de1b08e8a907711242f14481884a0f9405780a9015a1204401c6430b6912062dc82a70826187c291827907ae21dc401894707520e3c1a88b47169a12041a9835906da203c5b4448182a6038c41d848b091a12642408ac090772cfc1a1883a928f0b6c30f85231025200e0ea82a708260b6c30f852304f20ea45968b3310060db44078b7c90072cb459983531c7a038c5be880f0912251c4014b3393122cbe21d84b690ef0a9c20982871695204606e831a901f1124091846a8cbb0cc4574464784f20f5c1f8801f07160e0c323865d054a0b6c79e8159102218ac3178b2f101e2e241b388771025203e13c83d7101d275e18f89d690ef0d4418f832d10ed2cbe1f883890716187c5c349999dce0f3a408c3f107060a9c209465d87e20e0c1c581630cba0aa45974663863e276232ec3f10c8e007c15a80890cba0f5c1f8801f07120e2c1c180230032043c323861f17060ad420380890162) (ReplayFast.packedGroup 6 0x640118baf0b760b0e0868b17032d08be0fe8d8d1b12362c6be851d058618d417e822f0d6d075602c857707de0fb42bc80250516006401180af01522c6c31881d483bf2fbc0ef41d5975e075c0868198821f100c5ea405980b2192431f85e5021e0f5c0ea8b2f107907560c081d48c9301642268513969a26a2226c33105d907a628481e885f32f4431b417f9242262456d8ae915a607f42f7849902fe192417b82f9089a144c2e6464995d2192456942638662266a02cc26300b112064aa8bd907e1098e31f85b5084a30420c0c61f1c8d016602c81810c86098c2618b63090210944014481803e0fc4185801901961bac049426384c6060202cc1810c86098c02c886b0b69098e32181d589020fb20c0c1d512aa0fc42128be907ae098c0c04b7f97be2be2599cbdf15c9098e1eb833104c52af60a9827906ad261e5ef898690c7162c2fb863683ff08f440c41d587ae218c0ea833103fe30820eac3d70662308476381d50b06162c572831f061a08f44fa4863965e218a0ffc4ff0ae609e40ff4863930a260c4c684990d823b1c2a8855f0652160c4c38863142e250a2ddc98512ba2fbc46a42ff858a0d4a0eac32d115d043e0ea810f12aa0fbc1f88175090218ac605417f899a07f417d85c90b962f8428c410f82ea05fc0ea82ff0b762f641f8802500460064114810f17b20fc41c4860f01ea0f5c55e8b33168707f46644b33924238cc18f891711da12ac35d4abd98022fda2ddc3d7171d1336597892085ff0f5c59941d582ea007c02c83ef004a008c10e817500b20fbc01183ed015e05fc00c810f02da0e0c1c583890152187c1eb8abd1836075432185bb05b62d0c40941d5899a07542918b7f05fe2bf260dc3d702fe05d402c8331157b26244b0899b08760e4c22b834302f61002279c15301b105fe1eb8c1d02fe25541f8842517b22fa40c0cbdf165e2b920bfcc1d1836060407a861f07ae05fc32184c309e2122c2798bd30cea2b7a279c4c30a4505fe07a83d702fe2f4c1eb8c2117be16d42c1856d0b8e114c24584f3017a2af20bfc0f50c7e30841a8827906ae054c1a1817f038a2b5a610cb2f15bd307e0fe8686983b0cc40c04b2986ae2ca40b64c1b87da0fbc012802318360a2c0578175175d306e1f78023004a0fb421280af030205d400f8baf04f20cc42da83d70c7e08741a88a6b0cee2b7a2c7c4c309e107fe58b8356830305d41eb81ff0b1e01641a88ec70b0616d43218c1b04f20d5c061815306b20d0c0c0898298372cbc46a458f82ea0f5c1f683ef015e008c1a88279175d07fe1eb81ff12aa0fc42128be904c72f7c597898683ff2cbc4c241df87263b1c1a8858f0ce610041fe81ff03be02ec1314c198c6218a45b94c1384f215ca608ce810b39139e0e384e6981f182418d4c0d977e2782605c3a908263e345af40458bce0ea4209816302be17842ec804505e13026745898085bf0b7c2dc4c07819a16e2601c27906a130062b38b0697ff162c4d24bfd85be02c25fdc1ed062d2fe60e281c10f0106060e28181052e0de25fbc31f13f92fd624583ca97e72f7c4b741e385d6078a5f8c58314312fbe1c9835108020a6433945bd871216f25f6cbdf12692fae5ef8a7097d3152c18685b9145228ea5f3c6090a852f9630280f697c7123c24c8ab497c3184c2294bdf8a02162c2b64bdd8c7e16d25edc6950b692f6631f8480880f101c4ba4bd7847a15225eac36d01852f4e7638bd18b0616d25e7c60909120c3c1864bcd8b163b1a59bc331166d2f1e18f89ce843b1ab40b1815f0716087401345bb884a16ea55ecaed091a2af25dfc43908a52ef624684e2977310e45aec39308a1192624c86c08807187c3274283879601041e94183884a167202cc1830506100c02c80af1089016602c82830c56007c32485b48507060c14180af16b919262128648880f0c7c4ee43bd863e27d2141c05906ae060c0b6802307e210941de84050b723c940af418380b2060c20382b105660b6c53480c3175e02bc0d983f11ce20a0a5d7c16d06ad060e02c818316c62ebc1ab8a27039d2ede175843d0b992ece0a984ba97630cc456b4baf835206b406c4bad8b063b1a594c3670185060e0c18059108f030c0d98356830701640c18356904717bc2fb8b028307187c291805907ae054c423816d01860d641b6880f0306208c1988e8b1501208e41189688307008c1f88425004201645948bad0b720b6c11382b300f20cc40c18842975b016401183f1084a2ca401085b905b6089c159807903020cc4196880696532ca474c899696532ca474c8bab971a206a5d4c1b302d9192679e864901612e9e1c480e71cc60fc2513c0a7144d2e9630f8632974707140e087e68d1b181c2a642a796ea1a3426383a708260a9c2dc4b7596ea131c00f808f050e02445d08b9d01552e8671c813902ca0e0c5cfc0fb004d2e761c18463004e05ac0cb4b9b89f6058a5bac28716ea12b400f808f1c72131c09c82f507060fc45ccc0a9015e073a5bacb75098e17a430f86330c8a0a1c00f808f1c721b3a5bac287003e023c71c8b74963b009c0838b1c876b0cbc3fa408f898e0ed40478412972b02bc1b64b7f90a22e3457e4b75898e0e9c20982a7011e0ba401183f1168b10942dc4b4186761f8256cc5870285289e0b680a900460fc2423c015003219760b680af07e1)) (q (ReplayFast.packedGroup 6 0xac406c818b05890366158818b01b1043e02283ed07de008c05782e907ae2ebc13c810f06a22cb45358bad17a5043e02280ad07de008c2bc8025003e0872056c04505d2016405683ef071200944eb83ed05160e2c21280af01520f5c087865c87830f3c2dc830d04d63b9a087c4c90032025c2f481d7032a054c08784ff17d62fb40fe83c10b960cbc72087e48cbb29ac56f8a270a863914303843d158102b602283ef004a0fb414580230cb901161748045132e01642638577003e17a41eb80ad011e2e945ba883301221abc05582b30b662e740f38bdf061a2692419c4c710362ea420281c5027207a624584e2815b0ba40228997131a01641eb8bdf134a02b40f48365886e12da0f4c5e90c3e16444a68955172902b64c683d71756122c2c88e33096e25344c084370d75011602c884906ca212402c857705d2007c1eb81e908860fc405780ad1c720114419836d1806030a422c36113e920ce22183f1084a10dc1eb884510662af41a84b1797f6030a022c05908860fc4212844505d201145a38845162d011602c82e9098e15dc00f861f07ae01145134833897a2cca0f4c4c707ae20cc0f48b1709fe0ef460083c103fa16444774b178b222802419c4c70bd2187c1eb8b9503d2255451384ff06a209e45f6835703fa054c1e088331665289e5ef8b0292ab182428685e283d3131c2bb83b303d204cc209818b06ad212602c84c70aee0ba41eb884912aa2dd45d4840502662ca41de84b70976170c0a98bcf0c7525561eb835104f22ea41eb835104f225545e684c70aee04cc20980431f12024c513898786da0d4a4aac3d706a209e4763858312aa0e3c32b81fd03f62fb450b885a92ab131c5948132909301642bb884916ea2ea4263840502662ca42bb808f162e0fc40118106880b0ecc202484980b20ba41eb895515be2bcc42481c509c6122c2c884b71c66280421b86bb1581261619d87ae85d30cc417483ef071200941f6842500b217a41eb898517be210420185b9061a0b6c0d3498586620ba41f78389004a0fb405780590bd20f5c1458bdf021e210619d87848cbb02bc5d742e980b20ba4010802507e202bc32e828706ca2eba32ec2e900b20cc42bb865d10820e9c1eb802507e2109405784c70826261421b85db0bc22d8425b8986930b0f5c099818b18060d5a420c3d70bde2e844c2863b06b2210425d4ba18042131c2bb801f0c3e01125b0c54d108a07b45ea48458bc2176c5d042e980b2131c2bb801f1766023c1748091173a104a174c059003e15dc5d9808f1c72131c1988b75108a1444202813316522c5c1f8802305d121162bb84c7003e023c71c8845080a04cc5948b60908b15dc263801f011e38e41d9813316522c5c4224b299652037c1ab4bb380b22e5432e40ad898e02b25cac4c70aee007c40b816b16fa38e4056c08d01592df62638399004e0e0c209818b0265205e14583568cbb01641988be107ae255440b8ec706a2160c13c8b7d1766110c32e8b9507e12ece02c8bb3179b0e0c58b83f096fb0f5c02c833117c2255440b835104f23b1c5be844516512df62c18bcc902f261440b898f096e38cc5b081c5086e25ec3058b7d09c5301e09981870c6615e414582fe9803172c25b4bf78a1a398a5d4c4450cba2ea41ab4bf38b960f025f0c4c70aee17a43218ba4974308fc2a64b9d973a2e825e9cc13175d2f460a98bcf86b203625e6c3a71767131c2bb84130266010c60380928cbb110c222865d01b12eb62e38e4494d315e410e44058aee0e0c20283f105620acc05782db14d22eba4aac4c70aee0ecc4aa841307e202a405781e9012600545d743c185f60f0428d4b8f8a12081c0de4b438aea1af24b6c31f11dd20f61c786568903181c2f143c1871e03ac09941d582a60f0202cc83d0aee01640ea897112da2f641f88389071612024b6c05903aa25b455249d78aea25524b6c1d500b20cc44b8483d80b207541f7838b071225c41988aa509032d0c33141d5907a07542bb848112da075441e80590aee2f641f8838907162d0c1eb8b8f0b063b1c4eb4b8f8aee2f724b6c05903aa15dc41e896d07ae2f641f8838b171e2eb45b24b8f80b225b44b783d7179907561f6883d015e0fbc1c4838b16860db401281d517030a2c06141d5884a18fc0ea4b438bca187c30285e283d307a4145486b87f6327a41ec059107a21ac5a183d7168e0cc45ef8aa0968f15d42828be902c610941d183f0968715d44aa83ee96370f5c5e9486b80b220f443584ff07ae0cc45458bdf0ae63b1c55082790b0638cc25d84b70b222a040a9843713ba2f3c06c4b17815e2f524b4c2db056921ae02c8b47107b01641eb883d0aea25541f8842517d22fca41ec05912d225d42f783d712da18ec1a8835904f22ecc06c46b7863e27c2324cacb1c662ba22ddc43b05fb10e455942c3837e0de20efc4cb1d3507562bc85b480b301640ea8c1900b215dc1f686310af20fbc012828b0032008c0578b1b07ae077c5d782c31ead077e17e80590c6215e458d85750aee0fb41f78025051600641148023015e0f5c2dd833f175e05d4086819702a6077c5f78b4301e60d0c3d741df8686077c47d45bb85fa01643188579163615d42bb83ed07de00941458019004602bc1eb8baf021a065c0a98b8085fb0f5c02c85790aee0fb41f78025051618c458d8575015e) (q (ReplayFast.packedGroup 6 0x2b8a17dc2fb163a13242bd85c90822023432280a51092058a58ec4c90c3e2d0c5348ae515d21876280858b0c3a19b2536c331099a0bec58e8e7514da12ec43183db165a161c31b863d0b822cce2e183590ade12e4279c27909e52cb653a8abd14dd29b62648b2d167e29b421584e509c2122c0a781390bb63a3c3ff4a6d94e62af45364b2d89922c444098ac9165328bc0ea8e8a963b132430f8b4314d21cb45a684bb10c60f6c5384ac58c1208f428285448e5b15d43964abd8c021af4542c62901ed29a62ba8522899b13341988ad710d6275e18f89ea90d718142578e8e909313242f085090a0e2e7c09944cd875a212419884cd05f621ac26489d70b0e0f0c532881316162932513ca19138d275e5318aff07b6204c7198ab890d715ec396c4c9082221640c5872c90b339bc0af472d8af61c521e1c3db078609e439680c290930cc457e83ad0992204c55b85f90b2218ec17f89f8902711042528138899b132430f85750a462ec417d84cd0992204c30f85750a4621241ed833114c9212630f85750a460cc45bf8833875a2d0a266c61f099215d429182f316a61332409c61f099215d42918b4e899b15d426485e70c3e0ecc208808d02c6057c2f085d91cde05ac17842fb85f6108c4d984d706b706ec1a942fb85e60bea03ac07505f60d6c1eb84bb011e204c2668a8486b701d41eb84bb06b519a62bd8b9086b70bec1ad45c98bce15ec0c044cd87ae2f7a17fc3590d5d013e2f3861f0af6132c02742fb80ea023c1eb84cd05f60bfc1f68425030a12ec5ef856d95c627bc191c58714310bee0478075099a13241eb84bb0646161c17f856d07de13ec2e48389070604cc07582fb03ea057225dc4bb096e054c2e385c30ae618ec13c8bce864727cc1918aea899b0f5c41986690d5e0d645c4818517be3a2c2668ac485ff15ec1d982fe906713242f3861f0c8a18cc2bd83ef004a0e241c5828b0bc6030c2f68b70850f178414348139712061225fc3c3099a09e41ac84f3097d1cb61ac84cc8d5f181458b46938b0e17e431c465d863e0cbc3ca44bf86c227ac25f89e08c930cbc3f444cd8b0e15b42e0863885870d64161417f86b207fa087c2fb054201e4349407b81d606fc0c9407587ae023c03a807b0c921974087817f099910fe25581d082ff2cbc0bf8b2f05a610fc0e387e08cbb023c551890d152e07f41eb8a87045212dc71984370b8e170c53e85190c6e181c23f85a109161382324c08f00f62bbc1988afd125207f457d83d715a638cc55b84ab0486074457a407b80f60e0c1d483ee887f0de41ac8361165e105606189f103da181418b440588263e341e743658b120ba616985ac80f7023c03a833105d20fb421283d7021e0d945b4818500f50d96552818504510ba62bd83d70d7a043c03dc229165e01ea114cb3f1539043e5c38aa2815b187c5024075811e0f5c198807506ca0fb41f780a9084a009400c837b07120e0c114828b012e101408780ad082a2b9c4908adb05d2296a20ac6af096e10f455f891705d22942202cad30c922bf21b2c3a7098e023c198807506ca04cc20286cf15d1101607583d70d9e24e458381fd18020bea1b2c08f07ae110c1f880a9084a0d94573892105ce0b4c6eb8dcd0b42375203ac07507660ffe1c183ee80eb0f5c32e840507da0fbc20a8425004a0e2403a8ae715d2061403dcb3f15c101d614586af1c6601d40c280ad167e2b0a03ac9390e5a29cc21584b709760ffc6d785c3087e01ec03e80750c751abe58880ad096e10f45644669888202b232ec3d715a62bf420283ef071219260568e33156d10162bd82ff8a520a1c0b142e983fa10ac6c942a7840e38e2143c4c7076604cc2bd801f0a120e2c40b83f101be02bc5be816c840707b418a408f80b217a400f808f0982190c5f0844f16c60fb41f780af004a008c00c838907062c741458133030e0bfa047c0450406023c1f7838300b20a1c4d484af07950a1e1018045011e0fbc1c5805907ae183c4c48e3312fa0d4459c4203811e0fb4212804500b2080c2bc833117ba0fbc1c583d70c920d445b5422f824e1222101c08f07de0064012804500b2275c114833107da0fbc1c48025051602a400c809707060dec212810f17b218c4174410f92722c1c53981fd045e21ac6c9408f808a01641eb808f131238cc14d897c811f011402c810f098e15dc334808f0406197419882a7080a04cc5948b6a840719a4048857700b2023c022810f098e007c0558b9d050e0acc10188128cd3011402c810f0cd20f5c198885115fa0714271831f0916282c32484410d7519a62bb85e90302043c1eb86af06622ba418f8a0b172a192425d860b02a619a2357c10f07ae110419886488cbb007c5d482871c71113e2bc8ba4878315d40af43518c3e1b4a174c4af0271043e00f863f0bd215dc263818117b20fc4012802300320e2458e404580b2011431f84af1c9903660fe81fb10b102b6252844e808b01642f4861f003e0114260864316c62f841f683ef015e0094011801907120e0c6038b1c808b01141f7838b07da109417483d7015a26345ef89a50a86181c7198980815b0ba402283ef07060e2400c8023004a0fb421280a9003e01641eb80ad021e13240998a6901b209e41e083510ae6140458140d98af202bc06c82db044e0acc0c582fe843b0cbc3f240d9815e) (ReplayFast.packedGroup 6 0x1bc40b4872d17a920a6046857b00260ea40b1887116551c8e009863f1d02187c0098a69099608a4027856701da054c37c831f0c3a27ba37cc4bb16f60f6c2c889c0845301d4009804f04520d94300850514121be45048a2716f627c45f88b968df3054c35b807b88761be431486311cfa122c229807b09c51be64ac885886cb004c3008829009e1bfc0b587228453297c114831f0df108a652f804f150a1bfc0a9822916f6296c5738ae1124210ac1b24a858af602341d48a6d82c602945954a5f809e159c31f80ed02a600e4513ca0916f627c443b8aae941316444ec41ad86a6261c05381ad0d7d254616985aa8e07005c01089508df3282459f8a02853f275454a843b13d501d6381807500260a7c076804f14be2a142c386ff144e0f0c37c46ff8c0a205c5ba802514da1bfa542c0ed15aa19dc5314a6d8c5200e252fca4115260f0c541471d95aa298c57b869987b62f7a14fc07501da24a457d82d3009e2a445368ad308760d5c13c829d053e07d403c81bd02ba18c41c78699032d1c0e03a86f18af60ea442c407582d6054c009804f00ea1bc4381871d0c0a297c38b861d0e462b4252fc60508763904385861d14be1c8e54287218a0a1af40de86ad03ce152238ecb7b13ad1c0e5418a411c820f0c21e8a9304ae29da378ca9116f62b4a30dc6030c35095e31f803880eb004c30f857b0996148c03a871d0e42161c12b86f10df328644f546f18b0e02340a9834307ae132c50c870311d62cac16986f884af15ec046861f0996148c38e872102a6095c1a183d70e4618143788b2b02c625661c78b4911e91c8e265861d05a61be4282872316551c860a98b7b15a91c7630f84cb0af6148c046815315a624a43928afb08762cac16984bd07ae1be62bd840f037a01e40fa82a280eb01d437c4257811a1c5c595857b04ad1be6265857b1d511a062c386368a07161c31e405985a610ac2c385ac8027004c02c898d02b30cec3bf4059809e004c0ac897500b2259421d8e4513510e562828b9682b30164009804f072a140c2b18499009e016400981590ac517f60a98b7a8ac70a1c4ac450392e21264243c4871d310e56027839192d610ec4c9895f16fa0f0c0a980ed13290bae079868081db15d45ba401380b20cc45c38a5d15ae013c545801309361f92009c92515d2179c30f8ba113ea004c21b8439156603b4282848081db2ba45d088450df1004e2fd82eb0e421c74288845108a617f42e6838f072a0e440768ae50a062d0c0098aeb0d9610ac2c385ad0b520b442b14ba18c3e18745728b69086e11441c78b4315d610ac2704b87970e2e845d2843b174e2ea62468b7b02a619dc52a861d172229c25d3ce4514c92e9657e849b0ffd2e860ac8b87809e2e1a5cec61d14b12e56282815c972329b4303854903da0d5a25bc6090a9110062ba854a81130f6c2008299011212da0acc43b16f623d42298153071e03ac5368e6f102e056400b86310197064c0cb80cb012d2e1e5458aa5050e29225c0c43b1c812dd65368e6f03792da62f385050c992d4610b815e965714242838b5290bb0ca419c885c811b132c2bd808d16a11be6574866d15c908a61148aa280eb26cc03a40598df2172432283a900b129b6284881692a3043437e4849865a1d6a36ecb47165501662bd8859099615ec02780591366102202cc16b099615ec2f3861f00b21044046816302be17842ec86dd05e11be61d486f88e5b254414546ff8042112c53646f98b92132c2bd804f09a6191402c8408809f0eb402746f58df22d4a36ac5010b0a15ba294c78b064e2532293c33b0ef90bee0818e96809f013c26484af0a4e04e43148528809f1324266804e854f258c4c589a7050f0f6c25d404f85f6013c5b48103050e1bd44a58101054e1bfc36a8b7510911b562f3861f02ba178c73781690dee1b542b088410e5a18241038b7f86da2e0237fcb6905f6013c08182870dfd0a9e2f082a702ba054c7374a2586761e024a5c32b0f02125c4bc46ff8dea252c19586fe92971b0437a42a796d210dc17d82870206013c5be86f5054e0cae24f84930ef90a9e17d804f16d2040c14386f50bc2176c07d86c102ba0a9c737882902d228940948fd30e5a303c2b0832b12952df64c1895f1c82264a5b4c4c902ae04cc22284430bc2013c14382fb02ba2da47248b7580ae0f3a5b4c6f50bb6122c36082a710521bdc2b0872d144b081c10b8e388e5b0cec3a246f786761e22153c6f7054e1b5442046ff9306257c4c983c313291bf60eb83530df706b40c942a790da085c43686ff054d1bde2b0855913451bd64d4898d12ca0f6c512404f809e0a1e26982fb099215d45a1828702c61784284850702660fbc07d81010206009c73186f70dea1bf437d859d0b160f6c71142878aea13243968287011e0f1c105821f020639bc5d3813296c31dcc24a891a96a7009c5a7c16b102d2d364928a2f12352d1e198831f065e1e7a596ca2f097a1f541ed87ac83af064c0cb80cb03ad2c7658882d312712af62bd8162952b27ac72089c694db179c30f85090bc5292e22084c91529204e1ed86c6899b110454a42fb875a29b419884cd163a0bec55e8b2d0b0e2c2c2648b2d0b0e2d1c4098a4b1672244a5a3c92514ba2ce621582e8965b2ba452d842b167e1384570848b0c021af43148e7c957b2b9c5758863157a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7f414e82790b52074456145a9945e2f44745443f83a2268220aca51139a0bfc74542e98d9e0d9420a82e911f6248421585870b52153c21f891e85d30b4c30b8a5b131210ac0fe82e90b5e0c7c12185830aba27c45708a171155185e169858705d216ac215854f0956074452c441586ca185c2c38989063e105230bca1908290d9630d86cf06ca1c343638903122e1dbc21586168d8f1b1c1ed87631d1223e2386c7230e190d961b287208c2f125427044f38c2e13ca3d7c72316f51da65a484e28e372b9c1c8898b065e1f8a1c8c71b0c06179430f839101463a5c30e81a515c61e942238e510a160e32397c4ff0b0e18f4599863689e718f45bd856f06b213ca393c3d705a60a8c03c8657071e102a367c61b0d9d1c761ac86af13f9105620a8aaf13be161c73c86ae882b17e4745863706b2161c20a46cf8d9e054c30f84cb0e221c743938919145e248a393c721145e245c2c385910c7a0bfc47347258d5e23b2390c7691d12244a38ec6cf02a6187c26587110e331c342c88719145e12e44f385c316e21aba38cc7e31d122ac2386c59106ca28bc25c85c30c7618dc1ac85870d5e27921b2c70d038e138c30c849506c91c363e686810fc1186616983790c32139c71846818bf21a02087c1fd021d1b3e265870d1cde028c3674717865e0c7c19687468e2315dc291470d89961bf440b80250042112c22e870c8ccb187c33288168e1b176c74746cf8d9e1bd2385c1f90e891c0e27f856e8dff0c9c3f046f98ef60c9c49f46f58e06205a2e4c4250b7a0fc22b1c153145d0ff61ed83fc89cf07d405144e591260cdc3e144bb8f9a0d96197897685f303b44cd410d8c3e205c1ab802102190a9e2df802f079d08a630f80f9031a205c1ab810d804a112c33540ed872623d2046c0eb0916114a02cc193032a010c086404f888e392201cc7231701007e0a984b8802700e43078013009e132c1d4857b003e0234027c0590072183c009804f045215d40768b750e1e1c2c38b872502a62e02114c059007208a4569891d15aa161c2f782d30b56286431c861d0ac227ac1ac8ad103fe22a2114c059009e00e4307801304522a4421d8b790e5908a602c804f045229041e18a928453016402780390c1e004c114843b0e5a12741e187b0845310ec531872d17021c7471d81531721016601c860f0026016426583a90af6007c02c808d8b9200e4307864480b300e43078013009e016404680ed0e22216438c408d811a2a1c52d8ae7093210ac27387e0811b21645228aa3085613940e387c680b300e4307801300b203b400e828b018601ee1ac8e9880b300e402c8ad900eb0cec3f14059809e00e4307801310b22b6403d403980ea016401c899306de1fac19b88b48073016401c83a9011a15ec53680130e5e256201cc0590072004c39780ed00b200e40278aa514e62c4421585630ffd00e6027807500722624543871914b603b43f086f515cd00e603a82a70c7e15d401c80a501da08a44be42a780ea0a9c4b089a7085601d44d388db05d216244d0859106ca2522153c36f009e029415382f9112e0cdc3e342f985f22cac30f89cb093612343b787b70faa10ac01c82e90c52162439087f6854f2a8c3fe849b1395016603a82a700b2260c1b787db066e22a202cc2a700b20ea4046857b14da004c38f895880b30a9c25d801314ba249438f805901da2baa25dc0750976257437c898b0c7e15d401c822912ed1be62c3842b05d2235225dc6ff09751bd621585638936139a25dc36f072212ec2158887066e1eba25dc58706de1be442b82d50b590e4645683370fc50a9e03a82a70722023425d80130e4e256225dc57b0752058c284850709761bd21c8c2a70722004c532872701da0f0c57f4391809e01d41c885630dff0294076456386de158c1e18889066e1ec22b1c8b7066e1fb2153c2a709960ea42e4808d0af629b40098645003f102400f80ec89ef126c37842a7809e0a9c00984f714921c4c1ed86c701da2a9a27bc2a7002610ec2b184f701da39143864563854e1b1c1ed8ba9105113de21d8e4514e90a9e03a804f014a13dc2b1843b1396123437f82a70c7e00e4722895a8dff0f0c2c88b7b127a054c37f44f786de13dc07689ef110a204c44c49ef93de204c03d40ed85f22cac2ba80ed126e290c0de49ef866e1eaa03dc07b148d13de1b782f9165610ec4e5848b0936123427b89ef144e1b1c1ed874889ef0be4595863f0aea03b449b84f7148705ac7eb4a278c3e27bc363858707b61eb416a80390c521c842d585570f691c862f386010bc6112439049ef9c8a1ee24e5c4e3037e17f45ba86ff0d7e029c4c349c5888e178a4e0c18b02611b7e19d86de92b315ec5ba816b05f22cac0b181bd0746392242cc43b09321cb2391c1530e4520a627181c70f751cb617984528e4739bc05146f98b0e0ba225dc57b0e5a030c1ab81b302d6028c10584bb1c911bc60e384e2897721c45bf42f981fe087c09842f381d63a5a03ac2f300e908a62fc82f880f70a1c544407580ea004c02782290e461bc430083650cd201ec25d8587143223a459c89c489770c7c4f9407b8df212ec0a983db00f6291c19189c08de31c8c114807500261bc4414885909760f6c4318591139520a602786ff02a620a442ccb9d0c3a2b8c02c891e905312ec5bd83db10c6290a378c57b1052) (ReplayFast.packedGroup 6 0x1d421cbc32b0bde02240518e970c2a16342a8833b06521b843f487510f2a1c9c0d2432b811200e44cb82fb0101076e194875e811313cc044410f8b0e1c6a044c10f03b61dac24f875d0f0e13fc087876b093e122c1cb81db087e1324195844102720a6c1c787790112146a21fc10f0ed612641cb81db0bde10fc0f688630c6e1da44b7479386761d723b5c487021d14a63098c1e872f0e5c279c331021d0e5e08781db02b1043e040810f088213cc2f485290c1619941cb843e8a5300e40ed84b9968e14a2087c4f30102132401c81db0ed610fc13c810f02a62d3425c81fd086e171c5f9410f86a60d64745863b12361714087476b96522602279c0390172076e17d808103b613ca36fc4a307b91b3e1028213004d076e24c85ef0c2a076c2a8855f10b21b3c0518e970dbe0694393833b0fbd1c9e304823d0deb142c2a446cf86761d3a0edc8590652076a365ce6f030e3a5a279c0810bde13cc543863b06b20d841a989d902a628bc53e860b162d13ce04084f30359159619d87be89e713cc24f87bf087e18740a181ed0ed21f12279c5ef0c2a1544279454d86761d92279c33b01461efc3e28e6f087e18241cbc34f162d0e461c7829f8aee2a64204421d86b22c5a040c0130072020454d8b070c3a2c0c56f84f3087e2dec2c8858303da054c50088170c1207c42a24081807208744968793132e07f457e876b02ea2b5c14f86870ce6132c30e8657071e0e5c040827906ae054c39342eb8aee16d210ec76b0f2600e410e88df124a0bac3b9421d80721dac3c9821d13522ba417587fe843b00e43b587930c3a1bd410e86cf14ba29c42798b7b087e18242c1815303da15140f88816843b00e43b587930a9a054c5bd80b9843a2632040c1fd07222c54718829d0aca02e40408f630d95153601c879306ae205c0f6854c8deb0a1c33981fd13191b3e36785a90de9153627f835704f215bc2c1835306b207c4265863b0bda1714087854d17fd1e4e01c879315fa24b43b58ad7053e132c05181f51cde195c0a9838f0e4f0d0c1eb872715fe15dc20447b1888e142c24047ad8aba0a523c9c76b00721ebc27b87e48c9f111c327476b80722a94545843f0c3a09e40f68aa10e061da62c1830c8e5f0cc44c7472580261c8e19d87e68e43156c38ec4e70d0d1c6e2ad82948e3325b446f470d96d626a237acbc712c91b3e1de898c8d8f10ec3964617872619cc30b84588d5f0d5c30cc2790e0516be0c5840a852b1a1c2d582950e05148e19387fe897f031c2d282bd1d7906b619481ac882b2c6c20443558662234214fcafd15ae24b42d48a6484af127424787ce83b70cec3c941818aee06020d6c33b0f1d00e612b801300722b3c0d689f703b62a3401c825700260bec11441db84ae004c01c843b03b608a64c7832f0fcd076e302808c835b00e412b8013064e1f9a0a5c3591d1500e612b80390296264c19787ea829700e412b87eb035a2984569814b1522076c20a8563156d052e21d839311ea052c22b41ad85f600e412b861f09961c445698afb12521fac548843b0c323a5c075814f08a504363938ec68073186c01c408d9d2e023474740bd8aba1a1a01cc10d04ae00e40d686050d5e0d6430e80bd1d1624544bc8a4d03fa0f0c3398ab906aa29da05ec983123a295c14f8ad103fa19cc05e84af150506b612b8039021a06b4114831f138e02fc4f041ad8b222512086c2570072132c0d6886b021912ee0108b4e821b187c38884ff021a235c48e89150a4623aa086c4bb021a12fa291c5f9176d0a7e554869315a908a64eb8982835b132c01c82570dea054c0d68b7b0f820cbc4b541ad93060cbc3ed410d8e4e07f419189448073095c2f286cf00721324086860504523a5a086c723053d00e617d86cf04ae179400981ad007218143578367021a028c74b816b03ea0124094865706360e3c0158269079d06b648e88fd0b5e242a01cc2570d9e187c01c8523053e054c0d6429f8b220a7a01cc6c70c3200e4193814f028a30344ea40398fb61f0401c87b08d9f0bec30f84cb0e22095c38686cf11d60c8c495470d8996179430f86050d5e21c41b3810d01463a5c0b58049031604a418d81e7004e394407b862908251b3e12b84cb0c3e1c4426586c7014607d439384be8d8f16444fd45af922a1dac24880ec897727ec18f8994882b132408186fc85ff16246cb42e989961c4212bc61b00261b3c12b82e905fe0a1c55f85910e3a3a2a17fca4f0bf218ec1ac83610d5e2722174caab0bf218ec1ac83610d5e27b212bc2570d9e0ba417f439183fa0b3c14e425785d20e4412b871a87230e442c884150d5e0d6474584ba87230ba4367839105ff0bfc36385af050e095c3fe46c78b5e095c3dc45af8c06071c3b445a987b62fba17fc5a90b5e0a1c3ea85911d160bfc3cd45af838e138c24584950b220a1c56489e50c7e3a522d4c5a90f5a17e421e8b2d03aa18ea2d4c1c709c612542c88a530ace270a1c8c2e90b5216bc174839115ce159c4f8439185d20e442d4461781d607d409845af8dfe0e463018111072116a61748591082a18140518e6f02a603dc31f8719124510563c98e8913bd0d96024802a85d31b3c1b282e90c36105221fc0c306ae0d640a9863b0b8612e220ac4150e5e245c2fc863b06b20d84392441585a61cbc2c88b3f082a10ac270848b087e)) (q (ReplayFast.packedGroup 6 0x1efc25d871f039604a429a818706ae07b43f1c31b0bb63a7a3edc01d01611f3e4d5898d078625923e6c1cb030e261a3dfc0ed09721ec600986410e3e3a543d847b78026190474a47b1802600e432084c50e3e0f6c27c81870a4b149451a47ad854210dc19787e51c821eea101c20301851eae2fb8ac68ed726044c680bf12c91c96384878a8e3f00e4363c4ad0025185e0fe891b165224922b2c5990b36100c5fb43db8026261c1ad81cb0d910be60c383de8197004c2628817002e032a14fcd7f1b1e15ac6cb421d920e07f44b240ed85f600e203ac43b08722ac201cc03901da198c14f80750662262417c896080eb01d401c80ed0cc60a7c0098643030215dc2e780130c86087459b429f8d8e2d020acc331119d03b601c807507b615940098159087603b447a838f06620a7c59486f312b50a7e00984c5053d056601c807507b615941988158843b08742f78bda8acb1594009457386761d8a2b2c6430bd6060430b86c713090f6e03a803907b600e425ec331087b0cec3bd43db8026159432185eb030213fc262871f07b615cc13c835702a612f421e833b1d2e1ef40c383908e3f0cec3d546ff8652238a03ac039002601d438f85fd0662262c59486ff12fd1c7e5b680388e270cc446e45fd866225ca03ac03900ea17f2388c6cf014501d65b686c700e917f62fe866386761f1a2fec47316da243a239c10f06761f221cbc43d08e507363148408811326ac191894c808b198c4b840398072011414a8089039a2ba421d83968723129c1ef41cd8072011414a8089039a004a1a1c5810c65073625381cd0b5e23d20e6c92514ba19cc0fe86171319022601c8045052a004c5248aa515161c4c26284a707862a9c32183df09e207340e584cf0161011601c829500261314086804515d210ec47a838f08a603ac2fe8089053e2c72022c10d0686004c2bb86430302187c23680450e22131421d839111e91c46492898d03fa004c26284a707be2f240c48e6e868704341a1801301721bfe21d8451071e1bce25383ca8d5f0bd427c84cf0c52189c5a58e548b5f0e3c1e543438976004c262861f0bd61bfc37989251276161c357815306860f5c388860b0b5e216c74b80a303161c9436745af8aba02f436681f5071e16bc0984711943223ba37fc6ff0d8e182c2f584bb0026131430f871f15d6161c3d68711115d1c96728840a8dff004c2628415087611441c7845301d604c4737815306860f5c204840b0c5206247674415908a27d457585fb0a6d04364888aa50e26004c262861f0dfe043455386430aee060427c846d039a25d40228189082904364888aa5002613142c3872512ea07f408647698b1a2d4a392c911154a161c3d6889b0e2612ec00984c50c3e17ac19189dd0c161c4674b80a31cde1b3c0c587a50736102a37fc4a700250b0e1978974852b12a4009403980720a5437f82c301da2ca452a46ff95022ca4545429582e2004a01cc039052905a60b4835a852b0a54150cacb16522ba214ac0130c3e0a54321857708da0a84022441583fa39bc1a98bcb0376396a150c6430c3e15dc23680870542020426286ff082a2a0237fcb29054301e432184c5124a1c7c4c686ff03fa0d5c13c82a0882b15dc228838f08290a5600984c50e221864040829516522b3214ac58716160a5448d461995662bac2fc85870c720d6430c80c2852b0434228851505291c6e2fc85fb13d11c465408681154d1bfe0b481891cb62d8a022c5771caa0114211830a811b18042794039811a00e400986ff165229f201cc013011a00e437fc6ff0c0a10ec32084c516e612c40d7801f130d00e630f8013098a1c4401c8b2914fd00e637f86010b0e2c2c484803914f512c632084b109f11bfe27980128d3b02a426d408d802602342b6c60509e7190434e408d8c3e004c2628711011a180427989f115ce1a7c57044f38c3a15b2046c08d0dfe27c2046c0130c3e131438884f3011a0c7c47489f303fa16162c3810c811b16144ef8943087202322c2c0130c3e131438885850b8610e455883610a6d1616009861f098a1c4422980eb1d2e0c8c4c544f380261904262861f0e222f945448a870646274a1cbcaa516ba29ca161cab317722972044c3530586064a040c43b087a2a0201cc54f0b0a0a52009c0890026020401c872515e5098e3f3849715690206009803901120204583826305f6004c01c808901022c1c54b8adb10b2098a143c49309e502061cb80810112004c38d8487093e1f7414d82870f651c6e040808900261c3e2438499093e1f0a1cbc0810112004c1cb8331090e124c4bd439785f60e5a279c49f0fa10e5e04080890026121c5f1849314f102060448039002602042f487290c3e12ec56f8287165229ac560861d0b22110458184f3140102261cb80888dc3181c2f1832b8a1626f2044c03901120cac2d4c32f0fdd1636286823b0a910e5e198832b872e0224512832a89e70e642018955004d0e5e17d8089072e0cac19d87ea872f02241cb88d712d60cac2798983087616a4087895f132a132c14f838f0c261b32279c3970112235c4b5832b130610ec2d488f5021e257c1c7899509960a7a1cbc3970656022425d861f014607d419c84f30d0e16342f585510e1e12744a786e10fd11c3e2f5870f151e1b863d886ce8b1b095c53b84970f8113ce448843f893a) (ReplayFast.packedGroup 6 0x1a721f0c5f90f550bf62ec85471d2e11fc0dc80f9024d092612483148103020417e8a8a87bb0d7c5094397872e392216ec2dd06350f6e1af8a1c87870c6c1dec0e50bc50e5e07c8e9686f303e4013435d88f611dc2f143558b3a16e219fca3d0b1628e2191c60b10750bfe26283e085f328dc26b84d3037221ba178c0910d2d0b361af8f9a854312644d7429f8bee281a13dc37106e6351a126c24d06e20ddc6a8424d9b6a0dcc6a4421d8e4a1c2442442038e120ce43a241db83b60c94193875a83b71e7c19b887a83970cec19483390e8d06b61b0835f137d062e092846a83130934132826104aa31b20b4c0e10bc5054e2f7871a821f06e418a410d86be2d5a042c3750162021413d408789a2049424440458662217200fc6cb0145007601c848b0026131402284bb003e190c2bb818109f213c42e781cb03b606241ab881703da00744dc831a803f00e42458013043a00e4022801f0c16021c086890d021e12743b7410f8916004c2748938821b00e4043810d0cc6043c24e83310f0d043e331849d0f5e1f82086c03909160114043801f0c16004c08684e91621043600980390916011400f860b010e062c262861f05a604344d481fd1c620a8c13c807901860d641bc81bf0d5d04361788038810f011400f8039010e04342a6849d021e1c4c30585ef162e0d6429b410f8e421dc2086c473093a043408783310f11043624e848b0c161c8430e87f90e3a1b9c2af83cb05061d641cd8768810f13fc022801f0c1600e424584bb0026062c043810d1276237c342861d10b624d411e854905060c342f085d30ac90436305829e810f043401c8045031613fc00f860b0916004c14f80b9010e26ac0fe85af0a35021e3058013098a187c1698b1706b20d9c1bc81bf05ea1abc267808702a5043601c8045003e182c245801309d2043200fc0390316007c0b482a106620b3200fc0390316007c0d68355091e0cc446941ad835a123c294810f12fd06b608785fc803f00e4022801f035a1864594891a835b122c3db401f808a00e40b4801e81130224247849d0fa9016624b87c8803f0a840c58619010212ec00984c503c60b4c0d6801f00b106b625d8013037e072c1bc812906b2080a0b4c03909161edc022415396f6054c0b4418b8916004c26280a31d2e39bc0c3818b09f20bd431481ad1ca9078e553880109222b32022c0390916004c26280450c8615dc27c84f10396261c0c481db881e06b618583e51cbd011602281ad05f605820d6c1ad008a00e40f1849d03b5078e47283270ec906b601c8045035a282424e83290f3506b60d6849d0652043c3ce40ed81da123c24e876681db242424b8764811329f424b87c6808b00e407680450e32122c009821d0e1a13fc00984c5080e02240fe83bd0876078c2c28a0c808b00e424580130c82011417884c50bb605943e684f885e3004c14fc48b09d1011600984a9008a03b414f82f912190a7e009864107b6054c14f8b7b12460c8c474429f921e0c8c47240458072122c1788013095203b4022829f05f3004c32083db02a60b345bd86b6859b25f45948988853f01140098641098a12c45b981cb07b6054c0c484db0846102c1c7829f16f6262c1918942808b01140098641098a12c45b981cb07b6062426d842308160e3c37c829f83fa195a0b4c7db102d03b617d80390916004c076829f052a0bd40868169130e0b342918a0a859b054c5bd841481db004c262829f09f20bd43148169130e136c21180ed1382395214fc01303961f3409880ed86da034e73680c28197244448d84910ee502ee2ff839680f71214166847e807300e417c80bb01da1b1c0b0807b0bd2004c262868b0882032a03dc5e90026190c30f84c50c6612ec14f81cb06ba04a426d84270b720f4c069826b00f60c5217cc2f9066202ea17cc71f017603b401c82f905fe2db44d342ff85e2004c26284ff067e0f740ab82ff071e156c28b433f89fe12ec2f48013098a187c080833f0882182c09c88f1071e281428b85510ab6268a19fc2f116da0bfe4c5897f017e258a178c013043b13141d38e9f02ae110c10e8629082610240c782f085f302ec0768b6d13390bc672f82f4843b131427c84f1031e397c20541618c1e0cec36e40bb807217a4009821d0e3e131405d868b08821efc065c60b05f2199205dc0390bd2004c10e8643030212ec38f80ed053e072c09482f105421dac30b80bb146a032c0a987ac8177004c2cf84dd02ea0cfc0c781871cde205c69a8c9d19e200940b083ef0d1236446c7823301760fdc21942f180261c7c10e80390c8614940098643053e3a543e6429f8026190c26284f8843b1c7c07680390bd2004c262861f0f621efc25d84eb0d16110430586d3020204e433288f11ca202b4287818703160bc42cc866b0d5e0fbc10e893913522c4458681fd05fd087614f87cf043a07f449283c3127513ae3d882a1007214d43d880ed0e3e004c26287cf0c2e13ac41e815689d703b43d885350f7e00e43e786170b021c7c2f48013098a040427587e302a61eb441e81388fc713141a9819506ce025c34e82f489d7187c00984c50c6613ac0c38e6f1b2914d601c871f0026131429a87fd0026131401c87bf0e3e1f8c0c5881310523a7a3f1c4bb06a60d5c1b381ed02521f8a414c45f0825204e262862909f11ff600984c50072))) (q (q (ReplayFast.packedGroup 6 0xe2c1f748d58aee190c72145718c8615c2163c2c715b5083e2bc820f12d11a7634e8b8f07021ab45a848d3814611a410c8123004d233e2e184529027142c2a147ef935a1fbc24e849f14ed1ff63fe88128cb3108c32c425f84d2097a3f7c9ad157626b424d8a808f8316842d28dd484af095c3f787cb091a1f620b9c1b502e5095e46782570f81233e24c8b348ecb1d94675813f18d11d960a6813b18b10cce199878880b7016c12046ff8dfe1d92466c5eb0c651c661d38718917717642ed83be916b06ec26c41cd8c560732178c57f05e122ae2ec8316915315f4108854a8a6b0d8429a42b98c120c620f7c1ef02cd09060f3865080231ae4120400f85721064299887b0d863d147bf8010800f10640cf813d08e2001c005800e800f04f40cf8471000d096e20c825a8a9b047c73381dc81c7038c1878352846b14fc2a64007800e08d2335c66b0521225e34186b90461222602d85e31ca2039471c844a86ff0dfc11b4887818e169c21848858b4a2c9a328ce510ca122060f3826902cd21f60f382be90f7031c2d384348713108c1c4487181463a5c437c0490211215e19d87f08c6b18d4197833b12c920ee24e849f1519202e2bc82db107520261b0835f136d02861b080a08ecb1ccc633813f19d11cce0a888cc854306b41af885706c20a82241c1250c16120a079c7330eca202c07988088ecb03bc07888d08e671d9439980f50eb91de626584088c6b1eec198877886fb0df431a485d8bce17ac0f3822690b328445814805833e11c408e44518872123c228443187ea10c21f3cac70abe2282007c3e7000e003c11a463f900a18fa42bc35f06c226d2402c1c70382201231fc751038a1cc20a4c1490c7e21f2240c44109011d8e1d487628e1b15d41d6815e85ef10e417b417782ee1c3242ac4ad07bd13361d684cc88cb13042568464909f183c10148498afe391a422c35f0c7120f611e8274856716e44d885b4839305e40e440958566033404a483b841a0aba41bc5550b5518b619d83310f05173e2e985cf17ad189e313862d0b7d20a606b811a83ef21944c781f911ad036606c892703ee22c2057c0af0c4e18b472d42c1899e0b02409ca8f093e1f123fec499093a1fa2317c83701e6206a216c62f0c4e18b421647e38cb616d2216cb23085a0f7a3f0c49d0fa11f6e13e8e3087130e241f847cf82d2009a369c5e9062e0c6c0db83c30da604a23e6c04301351f262be821b0a951f1e108857d03791efe26383b302711ede19180268cb7109c32d47b18aea16d21adc1b506b51ebe25683ba8f5b068c69047ab83460674675478d91b2254c13e89a08edf068c0ce8c508ed7106420d8dc48b3b00ec2ce443388660e0c00147698d161304250804b02711d9e213859a8ec715ec0af44c9899204ca392cac70ff61244550472186e637a22c6c6070b1a1bd4013471f84d2079c18781a68e3708f41374719898e055a389c55b0d991c366418cc102f2330a2abc70d0aae22fc465854f11891c363868713117a155445d47138aa2156c461470d8ab2157c2b08b008aaf1c34584855716051c362a9855d161d1bfe09d814d029e315a377c37f083a08da320c4ad14690d2617783488c7f05140df81491101088601f8227044215f40b14281850214cc6c185151bb50a066bd85151b39075e06282808327075c0d581928363038c0d84573838e071439c432181ba04aa0acc321120e15cc0ac4431882e10c2190c573119e18fc07b860511c60c843b1463f8c8223f431f89050c56186c47c86ef11ee12bc0e88e8f1202176c2a78139075a23fa377c5f9120a123427045738ae6238c37786ff120e0dbc47f870d0c7e24142a78361120207442558e8b11f11c3637f89070ae6238c07b860310ee23e237fc5730dfd1bbe42a8573064a238a2b9c573120e1814088890501461bbc42a870d0aae2402377c573120e18140518e970092044448286ef06de23fc2a789010e4e08f4367824f06351c3630488550e1a24140888573120d1c3630486ef0ac2157448388ff041603dc31486210d7a2da474b80e10d5903b62ad86150b821462065c0ed01951c2626384128df3397c23f46e7809a11aa270c4e10b4218da030c0c700c11aa606382d7086208cc35446dd84d23ad20eec41d06fe08d2029c42103ba014a365c3ad126d1b1e27e85510a311ade304884e8a770e3c1e7430b87da15dc185440d8afa2e0a1e3c57b078d094e01282528817014478a400780a2001a122c40d0c62102a029c53b048a014a357c03f1d191a760b18b8f0d591a5e19d879a8d13083405145cd81e2114a17bc45308a20bdc1c78b9b0b991a16057859a8cc7048c2a346198c1208f430bc123063517fe134831a8b3f16545cb43b78aea0edc5a8459d8192025a1d2c507074a058a13dc27b1b660ddc6a744b982c212e22c2ced7000516061b583168acb176418c43e18bde0f822a6c5410bc514d61af878c8a5306ec1b541a9835205ca292c3ed0005148e223838c843b182c4e24203843a0cc410144eb868e2b2a1a5c27d069513a67cb806e8977181c41d44b1903e16e223dc36106be23820d8c1b102510b8677182e088ef02a417041278362038c0934473836605ca188c021062111ae1c1802688670fc4001441586360c5c203c1b70251013e2f386d10bce0c8c027429f8c763a1414f43e5814e) (ReplayFast.packedGroup 6 0x2de1bb8d6280c310642108dd106ee35ba002c3f3019e001423882310d6a39940a0811a800b01440028c971a5a35cc6a38d6900e2068c13084be800b067c09d81170cf61a0c7b186b9046608dc00280b7196a32ec0308ca4819f02a41f880ce81af356c1bb8dbe819f39541f280cf1c4a035c49140cf819e036e31f82611b81035e6df85a31c29033e6a08d5d0b4e248a063ce8b105503162478499113901fe20c841b082e384203bc3390e6100ce67d837719cd002e46582d310b5001e00580071a3209a401f81e51ada1c7c1b98df4800f001c495807f0dba079c13481670a7e14ac2a0802f01ae001c00580cf083200fc42e8057075201dc77c86ad064603144448cbf1a2e33fc66e837f018e1ac47b18033191a0aa42ce4033806605ec329407780fe1b740f3826902ce14fc01780d70016033c01f885d00ae1ab403b871f01ca000c32640778d5a059c29f852b083201545c28d1719fe33d419180c500ee0dfc06382b719ba3d147a4819b0f5a109c26d407f84d2079c03f40d7800e09a40f380d700ff069c13481e700fe059a06bc3e9075224aa067c269007e344c0f2871f0e423582064c41b0b4a10d2005c00b0db900a621088968017001c1e48269007e079c181800b199e389c709813708e220a415f868307521ae40ee8e1d07d228a40b3400b84d2079c0b3800b0792015c29580290832035c34186b9019208c42388d711c56033c32c40d78606002c00383c904be331c6b880d7026e11c408d402980fe002c02b8d61019e00a2062c6ad01ce1932014c60902260c6415d8e188017001c1e48269007e21740cf800b1d6a0c0c0628ef90ce214ac03f853f01b600a43418f210d721a3c09e8e17028e05d40be8cb105523e3209ec52b0832032411884710c9a0e2471540db99a2332c20c880508e2225a062c02f000e031474b8a66818b09a4003803f1256147c0628ee68193106406d40c581920ac203fc0071279002e13481e7034e09a40038ccf060600bc1008cb700fe0a4c0f68912800f0f2449f86dd0626044c09e813b000e389c709847101be34ec61980e104d2079c01f8201196e22040bc869116d21ce407c8226800f04f406f80d5127e0c4c0cf86dd06060f2413481171e421a3c0038e171a72137c0e482011961001e06a819f0606045c34186b9018a038406f8269007e21740f3841902ce14ac118823708e2002c61c8007046a38b401782bd1ba504f618986dd060624fc1e4826903ce015c37389490c3e30e46198c25000611cc09e841902ce14ac205494992921b72205c0db0d6a3994402822b1a79036e118837f08e23882003c19f0832001c20580db1a792526134803f10ba079c02b89490ca10c4e36e893f129a0dcc189802f19fd25361bb893e862709a401f885d00ae0c3c06e8313182a09024a4c6091101250e06e8879025124fe1348fc71ac235b420c83c91ae22ed401f885d03ce015c01786dd1dce08046a583030166326c44080710c12194406a80dd01be03846768d31046a11c40d18d79057a3dd249eca29125709a40f3803f057d06be27c81af09e124a622f8e568def0cc437b492590020cbc4d549239c762bfc566848d154d24860cf8d2a8edf1dbc62e819f189d247e48e8cef033a337a48ec1a3033e34ca02cc48f00b11f3e02b803d0f9d246602083ba922f24ec5ab8934922b245448b879f091e1e4248bc491093a27a248ac78f13a2125c4ee488588362212489cdb1196e0a5c6e7490f8bc63a5c0708650921b190c26185bf081e0334204c40f204610221f4c42507d10f1e3df85e1078d242e2fb863a8eef056c7d5448389a2120a317c77712150d260ad834881830d7c06040f5888215a2077c0f50c5e03c4077897481eb1f2c3a080f50f15242e4ab832f0f5116a62d48996816f02dc04149099c5e09846eb4905920a35142d18d6e920b169c2d08d4c90432bfc24d8aa690372084482833b10352416197882090cf219c3ac832f10d9219e19683370f11071657f81c510a51e0e3c18867065e1d4a3c1c337065a1e0a481c62d0a031fd4197899e839306740e442518bee1402007c251001d001e0628006900b04f440244818bd21202030c41b00c10076288801c8073144401c49018c0e204a37ac6070de9119e25184668ed311043b448ff8a921662357c0570d5d0a7e74c829e91f715e45aa42f9884e0be225fc41b097d093e00a824e8da317ac36840878c16021a0edc1cb03b51e1e0248e8c839302dc0e4458f8aea16545f443a58c86163a176c3a505da26a21d2c78711f50e662bd83b3074a24dc2f0850909920e645cf48fb8c3625f23c3c787095e23ec4b847878f0e0c9c749894891f723ec4c98787038e2ef247ec5050ece150a47dc2ed02e226a247cc3710b5523de108876288ff181c220847e8ae317a42b8453d8a7a2c3c2c58b108a7b161c2c48b0c80bb06dc187805c8a0314042c5853c91e301f415148ef875224da3f1c7e30b7d18ce26381388b67121406e807a83df07bc18d436d83660db22d8c23f0635075e2d985b10c65051e0a381d68847108c80e48ed98fa0fdc63d48eb8d423422010c01700420422474c3fb07f2371a473c0ff01f20caa472c3f1048909ae13581668dab09f436a48e38726115a470c0e115b9237606f816c91b735941fc8c948cab0df4210865491b3008400a822491af)) (q (ReplayFast.packedGroup 6 0x2b602b80ac8353015c50241a780ae1ab20d2c05704a5068e02b865e833f015c79e419d80ae0dd20cdc0570349066602b8e5a8323015c72440b180ae02c2013c057004d05f602b8e3882eb026401c415783620c6208fc4ff0cf1047603c83d70489045e06f8e968227015c38840db8352066206cc3a10c65035e02b80ff06f1035606e8128819f0ef409440c991da310205bcc5b029a33b2059c13f027631aa04bc09703210296273859680af029402b80b3016e0cec19b832f0dda1c0405186b703ea0854395872909fa14ec28d40b7814a02cc374833906621b5c36c80a30d6e07d410a86e50d8e1b8a059c0b306520cec36d40b38e0a0c9c37440a582e2029203fc4c110a901ce2bd83b3098e1c52030c3ad095e39f4314862b0a5d017e2ec85db095e0efa028ce031bde15ac6d540378a12079c0de401b8046006c74b81a5014500ce06c81f6805300a408e401186e6352a002c011000a0f2a008c26900be001401f885d03ce015c01786dd1dce2204304806102ea00ac00885b90ace15e4591853f046a046c22e84b2802300fc13481e7000a017c7e386dd1dce2204067802f0c1200cc089817500560a4c29580b301520c0c100805700221374279800700e601442c185430a160cac47383eb01aa01fc05b8037033e0324341813b022d032620d86b9046610d42d08dc30dde372201bcd43192600dc69f40b7857a169406486c30d8a3c8435382d706ee098419b822b1a6101fe03f83771aae055c46d8d6d04c2222a03fcd451a6e36ec651813b11d205e439b40518066044c02f8269000a00fc77388810dba182400884f300e63f1c01781750056080400384dd01520c0c02b859b0a56044c2a1891f0a160cac1f580d500a201fc05b8dc480ff107437786b51e8a39943618117027635bc6a6887b1af101466e583771acd004601f826903ce001402f8fc70dba3b9c44080cf005e18240198113063205d4015852b01520c0c43c820100ae067415880511dee01fc1a7859b0a86142c19588e701aa004447283ea8023247406b846f023e153434180111c0d035e26c8d77121218fa03fc6090b36150c6e28d631c36239c0d1405180be00bc01f826903ce00147e386dd1dce22040678609006605d40158201052614ac05980a9060621e402b85830a86142c195807f11ce23941f580d500a211bc26c80d71c32036c6af40d781ae38a46b581a31b99035e3e080d71ab20ddc6de40d784b61ac47a28f630d860b942188cb280a301440cd86b51e8a3994361881d023e05f40cf8d311a4a349c4438d2880a3069c02880d70cce1a0c172881d191d01460288dbf195e383c6ad82bd083e067c18040d78466135c06b811f0cf63d8c1728cb11942221c65641a79b72355470281a384c218fa0cec03f04d2001436e8ee7110218240198113063205d40158629055603dc03983571dc5066e210823082fb2074490811e82eb28a45a1864a82af168c2d28d6c828f182c24285470bbe046a02fc1e704d2017c0b34083859e0b5449d4037806e105c1fb842f1f86020a09ec579164504de25684c102ad046e10e87b6818f1fbc12b405f800a09a40f38e97019d015624c8898806700cc36e803f04d22204304802f000a21740f38057019e3a5c06e8943004e018432740338dba00fc1348ee71102182405980a9040200bc12f800500aa02342b383190c3603dc1ac8ee30c5218ac35e841300560a4c158864b069e150c0ca850b106a017c0388033026e18fc13080c7190a05e466b40cf807e089c282822080e31a8447580711911015602a80738dba00fc13488810c12015c18c807300ff141419580df10f901ce01f82691dce3b9436e88810c1202a412f800510ba079c02b82210bc63a5c0738e3911c204240c683cb0a860f942598b630b35015636e803f04d222043048201005e097c002885d03ce015c02a8f850a7e0f2c11082351c723a5c0b488e1021239ec259405580aa1b7401f8269110218240028a2900560a4c409805e80e30fec68a405f807e09a477380b301520804017825f1a1a346467f8c8d19da33746918d1300e200dc0ce841b057a017a02ac6dd007e09a477388810c1202cc0548201005e097c00281e700ae28a42a180330056089c43e850b06560a4c03880f900a901c61f986a107d634241fd8c8880ab1b7401f82691dce220430480b301520804017825f000a28a42a1850b0066239409b85b907d6015426e863f00e21ecc0e0882c80e315742af81c48067322c038803280ab16e409b807f085e1b0c7a280550b4e1ee40e0883080ab340467c837d19ed00ce6738d1b19f6343c66c8d0b057a01540ce8654800f15fc0ec400584d200fc42e81e700ae0f24003825f005e1b7410088810c1201841208005019e03740b480df0a0a14fc01582270b720a4c07c80fd03a200b41f98033026e046c66d8d1f1a2233f4039819d057a01544424137920a33846728cef08320af413086a882370ddc6808c8519ae16840bc861310a5033e13480cf1101001601f826911020f2400386dd005e18240308005019d035e089819f0f5634ba067c3c903a23a5c10140618bba3e142a1400582261b7401f82691dce2204304852b06060804017825f10ba079c02b82411ca203540b480df0a0a14fc2a3802b044e16e414980f901fa0744016857f000a018406b841b0ed6) (q (ReplayFast.packedGroup 6 0x17a438c809d07da000c2f18147033e05f20a3c3af07aa00fc098408f877a010c138860902961434047816506fa101c18e86310c56051c2df419f847e1b4a0b6ce970779046e1b18e9682330f3c1008412821f17a40be864c81bf0d6434a40af800a0f3a04ec595013a235c2a1409d8b2a10a2034c88f09262242021c2710c12052c30781ed00d2010c05485951f220df405785b90a861784285808f096611e442784690a52028c74b8a2301be09a2021c1ed0086134c0344043821e08fc03481ed04e218240a5809d0a86213c2f58a3709ae029c08c816d1f96010c08d8ee708660f3a0b6c6090a8608fc7fb830f023611d4141409d821e01a41388609029617842ee85d30a1614fc2dc83bd013a06ec0518e97033e2364134409d80d20274234410f80d207b40b688b5021e13620b6c609096e0c6c04ec12308f20a0c118406983da09c4304814b0c1e01a4259809d0b2a0df40478542813b07b430780690966052c1388609077a17ac04e808f02da2f9c1e983cb050600147738ee301a210cc18781df9ca2395c098416d811e08fc2f586090c3e0f4c1e580051ca21f3c098409d8c12206404e8ee305b9010e00b8042813b052c0f6860f00d20ef404e8271096617ac0b686090c3e0afa0b6c6090bba142c1e983cb0506080448c8ee70aee03442df862b0b92103a04ec14b0c120ef4138806903da15142dc809d0636051e28681471f9604840218230828f04a40cf80dd028d027630485450bc216e42f5840706ce0f7c0cf816d0cc9023e29f83d3050602742dc4043843204c402188fa80d3052c138880f00d202a42cf8595085216e4285823108ee26c42da862b16620fba034c23302960ef4034853f047e17ac138808f03be177c08d880f07d1077e407818b0da20dac05886230866000c43881df07d901a62f58609047e203c7ac8901172e009c2f0818b016201a415d430f9fee189c11a4233829609c40478609096e17840c58580811f1824119859f0b2a0df421485b90a1a142c195808f08ee0c3c12042338c3e203c42785eb0c9e0d6c11f8027046608d41f4c5d510e10d6e40784b70bc208c40c580b100d20f3c185c04d009604c2119c609172e1784195818b061e16e40cf8b1683db052c304827103da0fac1de823307d214fc2ca835b0a520c2c2f583f286b716541ad84da87d308cc30483e90a520c5a119c3bd0bd6052c1f585950c86182411984170a7e106c5b186250831106e0a5827103da0fac1de8417083614fc2ca85eb0c123c9c18583f3846a0fcc18c430b8866000c1e782010615106e29f86430b2a08cc2f586090c3e106674b816910e1069600c81a4882f052c1f583bd0c861654119860908173a5c408887087d3052c13881ed077a1824203836707d1101e18e81b106a50fd61e982831dcd0fce06780e5014e112c00c838513310fc627a8f27163e0c521f5c14b04e2200c2bc83bd07d63a5c1b280a287d7052c401860904e207b42dc85791f960ef41f4c389063507b625383d3079607b41418197123200b47738447120203447c2822a82cb1784285816506c704141b142b38c8602a4159415782ae0d4a1efc367033e004a1dec271109d0cae2f0848885d7190c17542f981ae3a5a0cbc6430aee0e9412d81968573178425b427182960cac11e8a1706fa09c417c80b104a60ae217cc4d105f109c615e85e1047a0df4407818b03ee094c0358271009a0f3a1d0c3a10ef6125c4b343a1891e12743be413d85b604f21c0c4c5033a0f7a1bec59506190cae198837d0656149a1bec23d07790dd62bb83a70e11052e1ba814b0ab615441be43758296157c2ad83750702052c2a8855b06fa0e840a5855b0abe0dd21d0c33b066208f4304814b0ab60e843c443bd8c120ef21bec33b0ff10dd619d875882970b5c2aa885706fa052c2b084a706ea0af450b87671649052e0a582d686c703f4013414b82960d8a1e1c4390b990ece21c872c857301b441e419b892e123c3e1414b82960cec3e8414b83360ecc2b0814b05722dbc745835306be21fa1dec14b062d0ece1cc862c87430c5c1cb831a873308f4304831b03fe0e5e0db838982520b9606e8e968337066c1b182d683370e240cd82e4871315841ba819b8c5a182474b801b014608f40cd831706361bd42034381847a1bd430485cf057a285c2ee850d0ece166c4078e6300d609cc11083ce86ff0cc44bd437d86f22bc42b088b10aaa2bb4195872e86f3184c243437586761d4a1b1c55510ad0cae05182130d12182411e831b049e0c4e11884b6860303740bb42e5867222f216bc33b0fe50b56308861309c10afe1e18414857b08f425b42bb8146016c1e741398c6204e215bc44704550aae7378e970553037c08441b586c63a1207ac4a101e9065e32184c309f104660da835281931104115407180e204fc064811907ea0fec62140db81b6065a149cc81027e34720c9c1b1032506ce0d986fa82db05b446e814791b204c202bc057028d046e02b811a84d3015c3c3425f80ae243a12dc0570fc5095e02b839884a7015c5fe424180ae234a11bc05711c108ce02b86ea8463015c195422b80ae1b82113c05711cd088602b8650843b015c1c040af80ae02ba0fbc0570b1907b602b842c83cb015c32d41dd80ae1a720ecc05708d5072602b8396809f015c027408580ae02120e2c0570d9d) (ReplayFast.packedGroup 6 0x17742f085e703de037409481b701cd026e02381b10322213c04d801b04360b8c0c442458eaa15543ac409b808e02a40c8801b109e087c105821b0362183c13d825709660e7c1d481a70392026c08b831506b20bcc12285550eaa225433f88a0822f02a40e9811684af095c13dc21f0416182c18d81230566188c0bb425789660f52122ce8b1149023e1228555011d091643683350eb106f60de88c68467069c0af41bd8aaa23020d8c0a91d5e0646051884e8317158419e83328153011c00d86090a0a02a41d6815d0316006c05483ad079d03163eb85610e9902a6023801b03220ec40628ee70152166c51440c58036011c0b5860f09660f4a034c0c500d1064600d804702d61414304860f02ba12cc1ea818b807e3b9c002864b0a8905ae2828609104e08fc0a181a711fa203a0a1c0af02b9011e00d80470aea200c2c18142820f129c1e940f1888212842414047803603c436585d90aea011c1d68b83078207745c78107024606c40908817015e1602083c01b01e21b2c2ec83ad078202bc18d40f1803615d402381dd171e03c408382db04220abc2df862b052205ac37e80dd0bde1f1c5b88564820f011c00d8575171e077401180f105f2062c00d8575008e0774011860f020e134c1f784b3018e18d470f8e2507ee32e42ce83d2831703c400d8047002615d40ee814b824611a4224836b0a52062a078c14b008e183c00d81070aea03c4066cb8305b6084406682b481e3184c00d804706de183c0c8801b0aea011c0ee81070c1e12cc00a809b03a603c4122881a81e3183c259881b037a0e3c198843d08b21144078877c837b15d40b183c107aa17642ff4191803615d402381dd024618445b884688297006c023809d8a0a0af2023c01b008e027436583ad109e0f0410f814a822f0914119409d8036213c2ba8191043e082c0bb80230392006c42785750322087c10581770436027408b8e6e813b213c00d81910436087c30781070136011c0e981bd096615d41058177013a08cc122827b1dc60fd2122c1b1060108ce19d87310ab21cf20dec01b0aea213c0c8821f041605dc023860b0465064600d8047109e15d40af83b1037a052e2ba82bb029505de0d3821d02c504d609181ee813b1ff42ac8135013a127c3a54135893210fa073c50902ce22aa066cbc3019a12c204eca8f0ab22242023c01b0aea1af4200839f109e0724304860f0036041c2ba86bd0802213c1cf81910f9205942c78833008e027425980c703a6141430485e700022da40b480e501ce04d40bb8076813b0274514880f146e10ca0b2c005104d041e1d483cb075215d43348763020e0edc5c188ef0a0e0914172877904ae07742f085e709660b7440789b302c909162ba824511ca104c212862b0f61041e477850707521d8c083821b05d608045af42eb848a239423b8b4485cb024c79284b0820f23bc2ec85dd0bc20ea43b186690bce07bc08383cb05bb0b7425941078aea01cc12b810685bb23bc28385d90bba17842f381230d5e2d7a083c0dd020e01240af81bd0772087215dc2e5043909ee05181d3062a19bc13d414b8bb2052a159c1910a0e013a119c1230295059630583190cca14a20a5c31b006e059a04ec5050c12179c5b4832300b60ae2021ce7702d1006e00d804304660272021c01b0086154404e82fb0231027600d8165013a010c0a584c10c8601fc25681af1732094e129835485072efc3e8419b83361f8453c401b8676006a0f2c39103ca13c200dc01b0c5a1f0c30982f30cea1f72087c73b0f6601f43b6401b8086154400d8283014607d4087833b0f6a19cc3fb428380860a0a0c0c2dd14f6125c3e2401b8296010c04e816505660aec262864305d62c842bb82830bd6006c051846d0302099c29c83f08577131432184a709e2133c1c042b38aa2052c0b2809d027a010c159810f0aa2060c15d82dd893a123c3e942bb86761ed45dc87d285671544021810f02ca129c0218551029605940cb861306761ed41c988f50fbd0a0e2a8811883070bac2bb8183121909c600283d083db127c24987d2833f39dc191416582ca1c8c0f68165046605940cf828706762e3439d419f83da067c2f48165013a128c198834d0d12028c10982051cde2dbc02b423386620bec1a641ed82ca1c8c0b2870e83771f9c24c87c2833f059419d87a706be3a620b6c12310e105962a8804306f2051e19d87e882330cc4420410f86761f1204ec043013a010c2a8855f06761d5204ec33b0139033e24c8894815b009400c8224813b1d4c2ac87f0811f21a419a875480870ef402182710296023c0b6810501fa08c406780ad013a128c1e540cf815a128c240859f08660f2a056c4d300fe00d42ca82b2811f09c402183bd011e05b404e81051332182402183bd02da041407e8231011e17a40538ee30c3e0d4408780cf0b610276304810501fa08c42f4839d074e117c1b183ff0bc602b411f8ee31dce0032047c0430bd209c4304814b011e051c04e845d08c611842f186231f22000c08c83ec813b010c138814b013a15dc26383a7023102763048043077a051c047814b0bd202741f680030bc6116c09880af1031051e1de80430a1a142c08d408f808611fc04783bd04e218240a58147020a059422f817d07aa08fc4a1831c82cb17a474f85e3013a14920a3c60900860ef423f808f0296))))) (q (q (q (ReplayFast.packedGroup 6 0x1ffa0a6c34b029a04ec62a434b99c604fc63242598fea0ca43cb4127824e09641a9434989a637e219ec7ff0fca1ea43fa87bb0cfa1dca19ac5bb08a50cce1f08636863b0c74001432b82a618ea191c7410fca1e7c1a487a8863b3bec1368064861f277459789f4861339441388548845f08dc303822f12010c1e3fd8aa109362be2182c82110010c063f3854f0fd10bf61c183ca85e324ec5888a3f0d4a28320dac75f036a1d82172c2e5125d0bae4fb8a2b15de1a6c49342e593fe2c143528a3085771894311800308660aea031c0631d2d0ade25d82b7004d039e28280e685bb3a2c3ec40bb94022b0405d8ade85270a4c0a8814118b50b561c1811a857b176c1c640b7816e0c241828d02816f0c1c6cf40b3816602da15dc41307d90ad6011801902110ace0518e970092393a146c607090a028c74b844910dd04563fb8a03022a2b0a11dca97091a2afa0f7c1ef091a2d5c56141ef96ae2a720ecce8b1591056e0ad834a839f17cc249861482c307bc4b3849312d504e61ab884711b904de09b823b041204c2097c12f0272183c0b0836f03b504e6194833b0f2e058409c871c82032c6400140fb820203ec10e40ab815607641784043808604220d7c643033a129c1c881af039d04be1948696825b08543b140a78aea135204bc12d025e0c8405381ab012d0a1e2f582fe83332fe40cc416f870a24a2054c5070151036e7a6803b802a05bc312861f007600f406d427b8bc20bf20c0c1810e4907260e480a284af2e8c39d81c7107d066639a88148313190c227416d82da123c24e87a282db1e8424b8a14822f0e342ed85488097394402583ba80db1a241b781b700d9041e11d83d880db06240b6811700da04e412b860f04bd01b632184a707960f4c083806d0aee130c1d281af033106f62f584410d161da407e822a8313045c0b6818905f600d62608643095a01fc2788b990069045e0de811702720554245824506521a5c10bc5af0d99045e08b815582721b0208bc48b02720ca434b81170d9a0e3c0aa416d82da06de304823d062e0c6c0db8217071105b60b6814284df108c24441c586c6071409842178c1208f418d87270246044a0b6c16d0732085a0f9c48b09f2031a0b6c2170e4e07cc15e850d05f208f4304816d0635098e1c283ce842f085c0f981390c1e0ca434b82630bde245430a426382721bcc1c786cd022d097e1948914842f07cc0dec139065206f436041f383e61c9c74b80a301fa07120f9c0d3042e097c1ec81370bc211142218105004e07140f9425f8476143410281f284770ebc1ce836302fa190210bc2170c1208f412f83170636128c1cb4217827208ec10b82578c2a17cc2fa833b0f2108ee245825f04ad07ce11d828d03e5097e304823d062e0c6c0db8389142e1d9c23f4257891616bc12b41558c0e11042d9815484af095c10b824484af0ca438989f9093e1e6a117c6850ece08ba0c4c4c103110916143826284370e6c0b542178882128c30385b31d2d083e251847e82bf0e141dd405980b229fc24e87d6820f00b408384a70c0e057c48c41bd837a126424f878e840f0b4c47841ef8932123c4bc41df8146082417c416985b608344058ef704dd057e1c2807a8117022c10740cd915223dc066413982d2057c34481388397082405141bd8f2a12744ea41bb834e24da0d8c5510141067640f82de832315dc26383a70809062e41d81ba8313181c25184410b661b7a0bbc595033905ae051820505f105a600d813901a63a6419d853482cb16e451d830c81a7028c069836d1cdd034e06980a282bf006c0e5415d81463a5c46c886e8293181c41340cd8af203320a1c3290e0d03262f480c88273006c0b041298c862c8208bc33b0f2d02a61d18abc811f05a40844055875a12b41ec80cf0886011e222807280370cec054801b00aa0cc40238555011d011e00d804700aa0cc41b787888153015404e801a813708f4413408f86de1e12039c217040e009a02ac01b00aa01cc0478465075a12b406788bb07aa00144a1831a811f1304266801a80e7011c039809b008e06c4039c84f008e006c30480730c462da40b580a9011e147c2828142811f179c0ef8b9480e7011c00d884f0a96087c105817702d6045c2b0808f0a0a058c1cf860902ca19a403983ef0b0a082c28286090bce097a08bc01b008e213c2a5816b0a0a058c1cf8669071e1f2408b81f504c20cf40e487710f7223c439f4117915a226404788f4818b0ea41e540a98c12209a047c08f111e125c3a5408f891e1274062407380360e3c3048055008e023c310862500e5023e00d85050c12179c326816901ca05243a588f50e9d01ce47e84f480ab011c00d80a900aa0eb4039808e80ab02a40238055013715842ac833d0ff1015602380a9037a04a4047801b01360014105827b0c1e12cc1e5839f0392069c1008055022e0c541ac81908253028c047c0470152062c047409b808e02a400d809b091601541d683d4819f05740af85e10271015609480550aaa033c459405580aa22da094c5610ab22bdc24c8a9e8137213c00d809b008e02a41d680738252086c0c4807305f607d40f785610ab20984425893311e229ba0f7c047015206c619d8244832306442aa82d51165064633688c28313128c2338ea701fa0aca094c15d0262141c284836280e72af403980e78bb2) (ReplayFast.packedGroup 6 0x6d40a684ef07c60d0a04bc267061a192c173405384c608d2028c1ad064500b606080a31d2e081410980f9045e05aa011c0c100461a240094023818205ac028816900a200b408b802302a20442016c39f014d008e0608369005a0144012828f022e008c09782df02a6014c1c7838307363d4c04b833f016a13f428b851b0a5a378c6d28ca70ad60a6449c409786d2380c6f581150a6218e2029c0c1005a014409782fb02a60da408b8025051e008c1bd8247012e0f8c2dc826d04d6014c0768281016a0cfa04bc36902a6025c19f80a1016a13f405b839309ce146a05bc9cf120e1a9453940979bc219845084023825e0bec0118901012e0c340518005018e04ac25980b6822f0304028812f05f606b4146824b0c36122c1d982cc822b02d451c40b7827e0d543ff40b5926a2c343528a0681432a942c58aa080a300b40508051016a04bc29e861b06cd02d61b480b509a6380205ac12f0c3602d2050c0c105f604bc0d6828d0c36028205ac53d0c79027e59d809e80a3014401680c10a160e6c0ac8b65012d028616680a105f60bcc19440a1892214d203dc1f50a31014634480c1005a01ec08b825f0c36008c01281a7071e0bec05b8369051e02840518e9703ea04ac07580b5022a0f4c13681a105ca0bac11d80510b0e37dc2d38db68343146c32b84fd03b207bc57a41159bf637f468183551bca14b408a40b5851a0b3429a849101690286011802500f6069c08b838f06d202dc00185eb079206840fa80a11ca205462f6863a8143202416480a0822f01ec1c3812f005a2d945cb832a80f7030417d80b7005a028c10a8159022e01ec0a88e8e80f7030405b80a30d1200b40ac83cf05f6085408b861b00f5056628582bd0a8505462ed85d90719045e097853d035a0da46f0868910b22d5c17840b785fa1a2405b40ed9bc214546c340539c0637a46c280531b4502de1c1802d071602dc5b283cf0c36030417d807b891601ea05bc0c1005a097c04bc38305f60e2c1868b97014612cc138407b89a60da42ce8e9701d60ca403d8de71be6377c7008cab0a5a16841fd8a6e80f7134c6ff402d818200b403d80970aee086c3bc4097818205ac060802d00f6025c2cc8e810c520e6c3bc409786d201ec0978599035a025c060821b0059025e06082fb02d6142c29184b3018e0d2203dc02d01822e2403d82e90bae044203dc0c1025e0bec1eb858314320c3a016c58301820abc03d802d0496044424585db0bb2180c74b80eb020605ac1c6838f016a0d2a016c07b06de0da4157800301820bec04b830b077600b41c285990bd618040d440b5851a1154166409781463a5c10980f9012e02dc2ed80af11fd025e118859880f71a24060815105f60abc2c180b500d6167404b80a3040a0854136802d07760e14097828f035a03b403d80c681db0da40ac8db319520a5c6d34097816a03040a88097055e0bec051800501da031c13d852302d503b605382fb02d60da4076812f035a37946ee8dfb1b3e14cc42c40ed8a16045a05bc38d02d502d60a883d2812f03040a882fb055e160c1e9806b0b3a0f2c1c780a303ea0854002802d07760e1404b80c7054201ee1a5807a812f0da404b80b71bda37c46fd80b5195102de0d8834c812f030417d83690dea025c74b80b701d60d1c19d80ec82b30da423d8ded1be237ec65483f702b10d3628e880882a31a240a8434788b227720a8c48b0b06030417d8e97025e03ac0d686390b861714229815086530a345df82cc855f10941f64095812a0aba191c58306410bbe0978153835a054a155ca3316120434581425f825e14f40d6866104bd0a361af8361135d06860d0827284bf04bc29e8a19140d054e5198a01160e0bbc0a94259848628420e2ca2109d6246a0a9ca33068e24c20a8c34d122103060e280c10d12028c10982aa818305440b880c0828713bc27688cc8183030409787a90f3e1d043bb87e481830d6c0e281510182028c1b484a705660a3409781af035a18c409f826d164503060a881c5014607d410a80c102a614d4191825f01db050c076825882a714d425382b3051a054c126c80116ae1fea0a9c32906ad03060e280a303ea085412680c1025e0de41b681530a6e2b2c42883c315490de6193891486db2b3455383c310a5093e127812a8643054c31c400f9bf636cc6cf8df1001e3792060c0c1101206b4190836112290c86076836c849b0714051821503ea0da40a884a705660a341268141825e166429e8dfd0282341a126c809014206c42cb41b58ffe1ea440085d10ee505460e280a3041a084c15580a3049a08340a8861b040a0a3c29a83790a6a0da426981b51d0a36a413e879a849b028c109820d038a0aac0a880a31d2e186c190861b09a60da40e9876504da09321b3c63b0bf217ec2fb89e2869717b431c415182a20a7e051820d01a50546051820d069605441be8367053d0df60518005061a160c09781ad0c7905460e981c506d20acc0a8814c86f33a2c3d1436d943e0f0c19389da86cf0cec0d6410782fa041a0d8c809036206b20e2c0a306ce3a5c07e8205038a0e741e543678146083406984a3095e0d6e097832b835a0caa1abc79d16ae1e621aacded1b4e15ac6fe434d954a0d1c50e4151825e06b209fc1511a0604fc63c41518282054462a434b825e1ea43cf82ef025e14d43b987a9068e)) (q (ReplayFast.packedGroup 6 0x245c5ab827d1619012e51989310fb62c1a021c2fb003f012c0538053003e028c0078e970426182c00a85770bd6010c15980710c4211a47c9812a80a7029c0258689006a005474b80eb0306031c044805306be114c5df85cb0389029e34480a70095030e13381288097003c01a85eb0b3214f4061860b00963a5c05181f5042a084c04b835f182e010a025c04b018700d405181f5042a14f404b83e1108902d615a80210281029e0c88014812f28e45198243147d022650e8a210b2628b2011c0230399012e14d8014803f04b400ac5eb002a022430f80a31d2e0bec344821501f2007c007860500960a5430280af0829007e00a80891d2e028c10a868905f6187c2f5800f003e182c02586f30025007e01a80890d12028c10a80151d2e03ac0fa82fb0c3e17ac00f8e6f00260634052809702ea190c0f94097812e032c0f1818105a60a7413c80c304860d645b34097866a2a8454d8243154d022600780890c0a3a3c2f58015001e0dbc74b82fb014603e404484ab0c0a10540028be50c42012c1e740939de63c9c0ca4089802a028c0fa8e9701d60dbc17d8035011216bc04940898916014c05380b480fb0cd4029c3db00a5005600a806d8d12028c74b8205012d00560078e9700da005405182130212038409c40718816003a036c01509460f2c74b80fd028d00b61d680ce802b003c2f58e97005a0dbc302806d17ca1884021801510e101b6007886b005b003c344806d0146085401a8e9703ea03ac03e81030f9a0ad419e82b307de0f84016800504da0c5406f85b8805b0f54038848b005901f61c7809280db00d43448e970f9a04140518205042a0cf408384d303a602dc0448c9900da01f41f083dd0c75024e04980b482070aac081851b0b8e13f422b8aa0820721641218b1114ea19cc55340a595362b0433f87f48127146c32b84fd1619022605b88391d0e210a036c92d16c2138a02cc4ad07a500d6344836f00da00d40448e970146081402c80970123028c1028091003e004c32186c9099e094a044c059014a04fc00780890c16016405285eb01263a5c07c80a30226034e2bb839b0ef20a9c31087a48127022402c80a5001e182c2bb819d01a6024c2f5811481a70eac03583ce81271024305809308263a5c010823702120374137408980b2029409f808901a50296007811705f600d402c80a501763a5c3e6801b0206043a0a3c39d0225043e0e9825719360cec08741038036028c0fa86870b2e1fdc24f8af4814b13040d7403580b2045c17d8035001e051c00d8245014a040a0a3c00f01db006c07641178bd6003c05181f5040a084c0a6814f1d2e051c2458059022e13140b582370c86182c1c886bb04b60f2c3118e50822f051c00d8116828f006c0a3414f801e053430580a3042607d400d80590bd6053c0d781158c4a04520a7c147022f045c0c540898c1e032c0c0816d0112066c2c5811e829b003c00d80a303ea17bc30a80890d0e066a0a3c6150b8217c428c88568283143c4a3413f85f6064209cc60b056611a429484888257099c2db412786be18f202cc06d001e016409380d301463a5c10280fd0c16006c2f58bf505aa0c7411041278146084c10281f501a6003c02c801b02fa3a5c046848b0ad2091428c84fd020707b40a3405980da034c245800f0bd6016430581030c3e067c0898e510795040e007801b014607d408181178d0e146427e833b0fed01662738058822b010c74b40598c1e066c02c82430301043607081230d7614a4234410390ae040c16b40ed81da1852081c10d0b12254447940ed8be217cc19d87d281a702ec00740c18b12254205dc01b0d8102de0e081c7108502d65838a6b16061a6456f40a78cea11641c98a5c814304e40f88097902e2374048c28b108d001e048839b000d02361ce836280c701640f14051894e1a4201cc105020d008e2de8026801f17ac0608023098a003c01c818901a500e601185eb001e04bc3218369014600e446a85d7022206b4033826d164100e674b800f0146084c01c8051004605c4306821501820bec2f5812f035a0da4075806304da2c8c311816b1ca20f2c24581ad066a014a031c067079e39443d783d280733a5c06085eb0046003c1b480a3041a014407c8039098a04bc0b881ad00c609b403381d702c9018e0bb85b88073131401c8b6302020bfa028c023001e129c0cb8023001e030426284a70722018c0518215068a12a409781ad042608340fa8e9705de03ac0288053011a10ec5ad83ca811b2ba43398a5c80a72a943368aa080a3129c379815f0d2100e62628b6307ca05cc35f400f8182014434480a3001e08540118171025e014c04682fb0072060448a869f03c500e601c80ba811b0144060802302e2003c74b812702d6111c25384850bda04bc29e863680a709341b0879e80a303040b58023001e01440978171035a14f41904051825e008c0b881ad06d2003c2cc853d004a129c3448dfd051e06d40a0814f00c6354a016ca55177e2922007c29f018205ac011808d018204bc0d680a30d120a2474b8103005a0dbc127836900a2003c18681b5000a04fa007c0970b06003c00283d2801f06b41b480a106f2137400740518d1203040518097005a008c046836f049e04bc0d6828906d217ac029800500a20c32050c7ff0f521fd408f877280a71314033827500a6) (ReplayFast.packedGroup 6 0x1ffc19b88c882d33a5c0934165809a05040fa80410066058628c84fd118a057e19b87fa8283028c09340dd8c12037209fc53d1bb100460e9801082730004184412d818e12cc0964131900e154c42641278066013410140798e8223c43dd82a300f20dd2019c60509e600ca047c1311d2e072c09c407b891a12d2019c605027e028c0fa8111028200cc19b87ed017a1faa019c13f0c0a00cc435804d1d2e028c104861b02720444747848b028201ec2ae8337024d01ee30280f70c42028c10c8e970bca02bc04784fb00f505063028111009a04fc0198e9701460824075886b1d1e186c2458139015e05044488bbf113902be30280f70c42186c0518e970bca02ba0a0c04d02820acc18c8359096a22944518587119e18e2057c22703be178c15f8385015d054605181d305660c6c00280b2828312d4447413f90d6181402680f5028204fc747861b091612d40a9414589c605145df413f90d60504026885f01ea1d1424d861b027d0506196804d01ea18140af8e8f0c36122c0a88b130281057e197874a82b30cdc3c2415582a221820a9c3370ef90546197874c828f1d541978868806718140268511006621ac08881470c3605340ae4131829a008409888d9029f3abc20a414d81463a5c07f80f9005610520a3c04d01ea1444111860505c6219c747861b0916051c0a0832f027d051e0a3855d05a236020a3c337065a1d720a0c4b50e9903d607a8337065a1e0207ac751065e2192019c1f5009a144405180f500660cbc19b81f5014618140268e8f0c36122c09fc4b510c10086010813982ce204420a40f581ea1d0c0fd875c826f24b43b981c3101904b62698e2a809b013430d804d02e201342b3800f0a22020e749848b026e04e4094812d02360c040414139825204b43f5817f0a0504b609684e306e6140a09bc32f05da1bc408f868112f104ce2c58636825b12d43ea412b865e25fa094c7ed024f12d43eb411f865e265208dc649132103c62c18b0a80d703ec49281150b122c2a026c041009a01ac078800f01f6003c08780b9121607545bd40f180820134035800f01f618bc08780b9087617dc31d8b7b06821a8a035c00f00d603c4020800f009a046c07d406b801e01ac020804d01f604542fb800f008218ec1ac83530ac602e2035c06b0082003c02680fb053618d408dc513022f1a6405c406b801e0104035411593020cbc3ec40fb8ff60cbc4d2406b81f618bc1978b770fb1013608a823d181e048c0fb806b079e013413941158082003c304823d062e0d646048609047a0c5c1ac8041065e0b72089c773065e237a087c2c30f95040e57f8acd124612d2080ca7f16ee286a07dc98116ee255a07ac1fd0e1503ce11e8c0e8083010400780a303ea006c19d83390d0e1d5a06ecc0f01ba1052078c29b0c69025e198809711a203042fe40e18c8e0bb206fc609061100be0328291005d036e3218579014608242f580f101ea13042b882d5089e0dac00140ab8c16028c1598eaf0635023625184410146012404686bb1cd63b9c1e6405d81f202aa021c3390085015e11b80570d76017408040d98c12128c220820f01fa121473581251dce135c1e6839d1cc5034e2c4883706e23ab2068c61506620582067c3311295030e16588f08107162447c8b56807b028c01e40778676020a01ec02d007a18b202fc33b06721d22022c33b00ed00f6051803d0083006c360848b042e113201ec03d0146011201fc5830b5500f6307800f097100ee22180d88033017c03040179dce036c100803f002e3b4c01e81310c4a177c020813316b203cc30f828f17762f0400c862308260fbc5e28b3d07f200ec5c5817b105e09f4412408980e20972016c02d011202d6016812f0146183c10180a788021c6c11e827301a20b9a052c3311449025e198896e805b025c0168154813f0cc41d04097814612f4307863502aa127419882ed0f0a1a643bf40918bc203ec26440898afa152a016c48b0059020e19c87528017020c005407f8aba1d6a03ec35d063501d67e3807e80e3003c2f5827e80db15d459140698ce62232017c201005e0ac2029c00f0bd608d40b3404b80861d6c4538495117100e644d8a9b0aba2a9a00ac015160d009609b8039004a012a01ac0350e99012e051820902350076105801c8087010c24f84930e99010e44e84970ea100d6247874a80473f1c27c401f80d222e4453848d1135007610e81ba802b2c342a988c8801f00540db800e802b007400a86031d1e00742558015803a0dbc00a85eb003e132c00782fb0ace181474b80a301d603e40fa856d082a099c0b58be51d1e166431486210916016c2de8411031e008c04f8bbf08a610ec03a82c704862ab2011c4d31bae0ddc6bb401f801e3a5c00f801d0c0a0dbc2f58be50c4202d200fc01d0c0a00542f580fd020a105411c8be51d1e18842318022803b005401a801f001e1a241b7804b0c16010c048801d162e14f44118b928097007c74b80eb06de1a2400a803500860bec00e80a4808701b400fc0150bd6007c021800f0146182c102804b01a60be2025c0a303ea0dbc01a853d024e025a021c043002a007c01a800f0d123a5c1b780a301d607d40258053018e01f2029c5771d2e03e405182870186175c20a404b8a7a012c51f893b1612047c588404b8a7a012c02982430e062c32029c09706be))) (q (q (ReplayFast.packedGroup 6 0x16242fb802917260c62014c62b0326048406a401389c606fc71f85e309f6004c01480e105da18dc2b785f70f1900a60148129020205140954029865e2cfc3e2807b0fa5009630d800104523a4c24584b5001b25ec19787d0800f18142f28007001a141474780f70c5218842a586bd00460c4402d807d057d008e302809a801b186c006801f023616242fb81d300460dcc31c402389a616646bb401f823e1fb200bc155065a054a008c31100b60afa006c61b1d26122c27184b50ae5001e00082290002095c0f48e928003000409385eb009a14440088007001a005c0ef84470c9e100c0438621098a0b0404240179d2e089c07f80f9014618242f580ad141e00ac6078317024a3b2c092860904d20d7423e82c5030e0bd2006c00700220004093800d1d2e028c10c8209046e00941598050801b001c0088001024e0134288815d0c12130434581bd08821da425086210046028c056802b0df20032003c0110c1200040938033009a0104288801705f6028c74b80f901fe05340fa820901d6009c040801f000e01d402c401f9192226c33980071119005e00886090002049c019804d0082005c74b80dd0146001400f82b30632005401f80290c3e14a40184029808200cc02c81270c120acc18c83591d2e028c0fa80dd000a0134014867300f100a62f588d50afe03242ae80290d261f6200fc127002e028c10c80111d2e037411f81070001005e093804d0a22005c0ae40158eb6005440340178022049c02685111d2e028c06e8105005500460008127006617ac02680410096182c02982fb01463a5c26280f901fe07d4075805d0412004403f801f0132059c03283171dca005a008c8c50486232c0c48167002101763058127006617ac02680410a220174015831706b201a402c80890c3e3a841708f1a8113144404488d5086e01d6471807880d3231433688c880a70134093804b00a602aa02ec5570071014e02681270002012c019804100a6036c05181f5003d014e000804b09421da4220868b09820134093860b0a22028c056807100561be431080230019012e0008033024e17ac02680410a22012c17d80a3011e07d42eb801f11aa014c01f80790ce6016619b87ca80a72324034889a80970004019804d008214440b481650aae01fc098875b114e1aac44d807500b1007e064801f017a00fa01cc00b05c604fa014c293028602ca00fc2431189005645386ab113500460088f270a522d8a008c249062a06ac0dc8b628003049c01c80a30412086474b8001046e004401985eb009a010400a801f016e00a407c80d7044e08ac20186f50b3e1894002804b04c201bc15680930575012e3ad88b909ee226a014c0b7003e00cc0208127000200e40518219041200542958e97046e11bc026830303a6042415982a9181e0014025826504c21dbc0a5861f1446014c6318c5318e231dc09d80288097074c3ad863f1172201c3998b8c802b049c01c80a30412086474b800103ea00cc02680410a22007c055816100fe005444d867300ba223200fc1270072028c1048e970002013404640018096049c01c80a30412086474b80330bd6013402080dd000a040c25980c7003e0004096826504c231cc1568c47026e035c11380de826f074c15982a918ce1bfc62f81790e8104b6019812700723a5c0518209009604b4081c2fb02d9012e0b28033009a010403f88a7009612d445c40d9954a2b2c03d8afc80f30cdc3dd4039816e049c0268511028202b401c860b00f23a5c06b81e7062e0c6c092801306d501e600880b702820134093851102ba00cc020803903ea0134017812700f23a5c050835080f30364130833700f1036640388831192056c457407f8aa6057a01cc041009a00cc093851100720bec0a680c70c12007c2a983e7096a2be201cc04d0a2223640208033024e00e42a9807f0c12105401580491d2d01fe1f38af91d121fea017c02f10b500fe19b87fe807318fc45c804b09c500be19b87728023049c01985eb009a0104288864500fe004417d80a31d2e0124064803903be00bc2ab89010dea193c3428f99000a00c2017c5eb0146182c0ef8447041207d417d803f0c9e100c311802e807f166429e8c3f1092394412c8e0c807307d4288802b044a07ac01c84b70aad00e6305831b05c6002c01c803f0d1903264658337100100e6602835d1ba60c141218306802301fc0198127009a010428880110aae032474b80eb01460124104823701b20ad401c82b304821a441ac848b119e18ea064c04d006614440088557024e3a5c0a088d9009200ac189401180fe182c0198127009a01040088e97014607d4104808d02a21d6c40080bd0ffd004603f812700660134020851100160b8c0b48011020607d446c804910e200ac11880c90d1a192c00b806e82070104026803305c6002c0e98d4b1b0218fc0fc813680230b8c005801080ff049c2f58033009a144405b85570c1201fc17d80a31d2e03e4113814d01ba12cc06380490412009c002813880ff049c0b580a304123a5c02680330a2202dc2ab804103a60374002816d09660acc08186ff00fd05b605180dd000a17ac1b184d30062069200fc8b9003e12d4453416b809a00cc05b85110aae049c74b80dd06ca050209fc599027d02de02681270146010401981f50d0e05aa008c1d30022352c05b824c82d7) (ReplayFast.packedGroup 6 0x2449b401585c60052002cee7000a3b9418b401580de0dc427480668023001c006800b01463a5c007804904160044027400d8016001c00780010c36005a005c007001e00340058015078a2d0c00c861f0c423e4421982e10a4100660068015000e002c5a18b6902de3a5a005c025000e003c00a83c505c6003430480dd0146001400c862100ca01bc07b800a80332da40b783ce8017006c0054015800e00540068609001e053400080af002d00560008007001e005c0068609004a03ac00c84e50ada00a4747848b00290066006800701ba08fc000800f002e17ac1b181a50c42078200ac337050500360068007001e005417d801906720cec01a40198146003c74b80f9029e006c2f68614801b001c00a80a31d2e03e4024800d003a001c007801501463a5c07c814f0c0a00340e483c5041602a400582e30072166429e800f01463a5c07c814f0c0a059c01b82551b350056003800f003e0f1400c8025005a07d410f8033002a006c010801d01fa017c02286c10086032c061806c8043006400a8021000e00542f7801b003e00b410f820b001e041c0218614802b00cc003801f005a087c0fa802500320f140078023003a03f400a40238032008a00ac02f002a01e419b80308067007c0128007075215ec00780e702c500c63a082cf11e10086076806301a6060200cc01f000e0094007860500320082016c0a3000d00a644f88b100f6224a012ce97000d007e003800d801e0004006801780ee22fc19b87f4801b003c302808f1d2e03f40a780a2801300340d34007800e00242b38202801300240038203003e186c00b80f10309007e0038867167e00fa008c5e70bc21774283860b026a009a006c167002100260128007800e003416d8009003e022c01482110f8e103410e82770792198a00fc007001a0334014400d800e00b400f800c805b0024006802d095200c431a80550a26043c33b80b88063001c47b800d801200b4254800c805b001c016801f006600b60038009005200b430d840d124a16a431a8513071e10ac1fe80b8805b001c47b80298002240c30d80088023182c30b4009800e002409e802d000e004400fc2110051004601680010012159c00f801b039e0042016c009000e04f40048567022a00b400480070422159c47b870d01b202e405f8634805b00242b3800c80531d8c016401f86fe2b02008c72f15e50026003800902e2004410888f7005a18d408a8513017e02e2008c00902e2003600089028013001c006821100120044016840d075a020401d4011800e23dc0064009800e00342be88a9042200243028be5081a23dc31587c71d1e0e3c2cc848b03ba21ac1e4802904ee159426988d705b20d6421480b1034606cc0758e8b0eca11643de400d8002020c4814009800e003400482110afa00b420681dd071e0eb40858011018e043c077845880231f1c2ec85dd0bc2084420683b10afa179c74983c9012a0a94335815701c60d3c074400d800e23dc004c0010c5a08a400682570012122c24a8e930fe9002600084e30451001e0048007000218b400884c50062007c32185751646129c0f28802803f00243078203000218b4018801f0232010400d80c10ded00c600485ef000218b400d800700621852008c0090082183c000862d000e206c0088635007a07d447882cb008e01b437b40478012010430780110c6a206c01e81f5040d00c6307820300aa027a008c01101760022008c009000218b43078203000e122c0088031013d0106198879280130024003856d040500fe0a3832d02b100de453888d115e02fc464402580021e0a004c009004a00dc00fc01f014d00de0128007001215b428980fb0062045c31a4031894e0312012c0090062001c32180250ada04540878439006e00ee31a85131c8a02e201bc5750ec60ea415340318012179c01880070ada01aa012c00900aa001a004c001000e05c428040078012001c10140238a7a0cca004c025014a009400d8037001215d401d860b00460774091831b045a0464128844c8077009401b8009007e17bc00d80d1075a1b2c06780910332138a004c0250bde00ec01b801b001218544dd848b012e11041d684cd08ce0efc5258631014204340ee403b804a00dc004801b00761bda01fc331004900262f386090e4e19a411e8505158a002405a403b8d822cfc0f64037804a00ce000862c804b001c2d48033004a001c01b857500460774091846906b203ec3368512806f001c00085008067001c0198025130200044cf80371686269443182ec806f1e2c24a83ad028a043a019c025000e00cc2ba81150bf200dc5a180fb0266144a01bc115075a031c17b810e8067000400383b4804b00cc0038001133e02744d289ab11be00044cf82d3004900ce0038033013a001c492811301f6144c36a861d0c5d00ce00083b480631824393823d014e1414562800981e60c5c039800901ca0a12012c5890b5a10ac4b283a90ec607d417682a3023a1aca011c401003f08f437a861900e5004e51b880e802300ec1e380470f7d001e30285e50002007c3c1861b01ee18a431080070a0a1af4008854a800f000400f87830c36181407b86210c5218ac747848b00c2159c07a80070bca004c20a814f006e08ca00fc61b0ace001c012886b0c0a3a3c2458be50c5618a40118eb10bca0774009811b003e)) (q (ReplayFast.packedGroup 3 0xc00684af0002092c0e8879d167e1e62006c00300021e3c00487950c3601ec3c8400982e2000a003c0010011000e00380028017000c00087750222180c43b877c80131c5c0044007801e001a004c775064a1d12003c00103b50016000812e800712e4000c0070bd6002c00280011d2e028c024800d0416188c3348149072a1af41ff8057034e000c25380128003001400580070002141402780a28003002c00385eb000a193c0078001002e00b401280490012082401382b70956198a004c007001e00140058025005a0124305807100560ae2002c0070016003474b83c50c16003c00885dd014601241058005002a) (q (ReplayFast.packedGroup 2 0x2c0038788800b00140b8800c800b00143c5400d800a1e2c30d877b0efa01ec3c04007800a1e2c008800d06b22cfc3c283610eea07fc0034011967e1e1425281d0801b3a2c3be4009864e000e0048001001a000c32e8945066e003c43a4003800600340008011065e0cdc30d8941001e21ca008ce89001b) (ReplayFast.packedGroup 1 0x10012001c0024001801e002c00183270001002e1928002800f0c7c0014001800216443a34005800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32436 : (runProg 6 (evenMask 217) (s32436,get4 s32436 0) p32436).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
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
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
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
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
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
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h46 h47 h54 h58 h63 h64 h69 h76 h87 h89 h94 h96 h99 h100 h104 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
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
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s32436 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4901 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z885,Z5497,Z885,Z885⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6516 u104 104),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3046 121),(R Z7795 u47 47),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z269,(R Z5111 u117 117),Z269,Z269⟩,⟨Z1046,Z5759,Z1046,Z1046⟩,⟨(R Z2237 u99 99),(R Z6879 u116 116),(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3428⟩,⟨⟨Z484,Z5263,Z484,Z484⟩,⟨(R (R Z1340 u92 92) u94 94),Z5854,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u57 Z2518 57),Z7247,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4306⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5388,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1674 1),(R Z6216 u104 104),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2821 u117 117),(R Z7520 u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4792 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4961,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z911,Z5557,Z911,Z911⟩,⟨(R u7 Z1996 7),(R (R Z6636 u99 99) u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3195 126),(R Z7838 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z315 7),Z5160,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5781,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2269,(R Z6985 u99 99),Z2269,Z2269⟩,Z3524⟩,⟨⟨Z531,(R (R Z5288 u109 109) u117 117),Z531,Z531⟩,⟨(R u28 Z1397 28),Z5984,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R Z2607 u116 116),(R (R Z7290 u47 47) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R Z4643 u109 109)⟩,⟨⟨(R u7 Z713 7),(R Z5408 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1743,Z6292,Z1743,Z1743⟩,⟨Z2884,(R Z7602 u47 47),Z2884,Z2884⟩,(R Z4816 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5038 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z964 u87 87),Z5710,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u121 Z2112 121),Z6723,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z341 7),(R Z5183 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),Z5805,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u126 Z2386 126),Z7064,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3690⟩,⟨⟨(R u28 Z556 28),Z5318,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1459,Z6056,Z1459,Z1459⟩,⟨Z2657,(R Z7437 u99 99),Z2657,Z2657⟩,(R Z4749 u76 76)⟩,⟨⟨(R u32 Z770 32),Z5454,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R Z1788 u36 36),Z6372,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2939 57),(R (R Z7715 u47 47) u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4861 u76 76)⟩⟩,⟨⟨⟨Z162,Z5079,Z162,Z162⟩,⟨(R u28 Z988 28),(R Z5734 u117 117),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2175,Z6780,Z2175,Z2175⟩,Z3373⟩,⟨⟨(R u65 Z422 65),Z5208,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R Z5828 u109 109) u117 117),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176),Z7191,(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176)⟩,(R Z4022 u76 76)⟩,⟨⟨Z620,(R Z5369 u117 117),Z620,Z620⟩,⟨(R u63 (R u32 Z1560 32) 63),Z6136,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨Z2684,(R (R Z7472 u99 99) u116 116),Z2684,Z2684⟩,(R Z4770 u76 76)⟩,⟨⟨(R u1 Z823 1),Z5474,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1893,(R Z6440 u47 47),Z1893,Z1893⟩,⟨(R u121 Z2961 121),Z7775,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4879 u76 76) u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4921,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z895,(R Z5503 u117 117),Z895,Z895⟩,⟨(R Z1971 u104 104),Z6572,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z3059 121),(R (R Z7809 u47 47) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z289,Z5141,Z289,Z289⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5765 u109 109),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R Z2241 u99 99),Z6911,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3449⟩,⟨⟨(R Z488 u76 76),Z5268,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u28 Z1349 28),Z5860,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u121 Z2542 121),Z7266,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4407 u117 117)⟩,⟨⟨Z680,(R (R Z5393 u109 109) u117 117),Z680,Z680⟩,⟨(R u65 Z1703 65),Z6236,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2830 63),(R Z7539 u99 99),(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z4796 u76 76)⟩⟩,⟨⟨⟨Z35,(R Z4975 u117 117),Z35,Z35⟩,⟨Z915,(R Z5564 u109 109),Z915,Z915⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z6656 u104 104),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u126 Z3201 126),(R (R (R Z7846 u47 47) u104 104) u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z5165 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1108,(R Z5789 u109 109),Z1108,Z1108⟩,⟨Z2274,Z7005,Z2274,Z2274⟩,Z3551⟩,⟨⟨(R Z541 u76 76),(R Z5294 u117 117),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z6008,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R Z2612 u116 116),Z7301,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4686⟩,⟨⟨(R u71 Z733 71),(R Z5413 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1750 100),Z6308,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7657 u47 47),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,(R Z4824 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5045,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z973,Z5715,Z973,Z973⟩,⟨(R u121 Z2125 121),Z6731,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3318⟩,⟨⟨(R u71 Z361 71),(R Z5188 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),(R Z5811 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2393 126),(R Z7092 u47 47),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3756⟩,⟨⟨(R u28 Z560 28),(R Z5323 u117 117),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6076 u99 99),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z7441 u47 47),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,(R Z4757 u76 76)⟩,⟨⟨Z780,Z5458,Z780,Z780⟩,⟨(R u100 Z1859 100),Z6386,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u57 Z2946 57),(R Z7721 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4865 u76 76)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z5083,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z999,Z5740,Z999,Z999⟩,⟨Z2186,(R Z6790 u47 47),Z2186,Z2186⟩,Z3382⟩,⟨⟨(R Z436 u89 89),(R Z5214 u109 109),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z5833 u109 109) u117 117),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2487,Z7198,Z2487,Z2487⟩,(R Z4042 u76 76)⟩,⟨⟨Z628,(R Z5374 u109 109),Z628,Z628⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),(R Z6152 u104 104),(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,⟨Z2732,(R Z7479 u104 104),Z2732,Z2732⟩,(R (R Z4776 u76 76) u109 109)⟩,⟨⟨(R u65 Z843 65),Z5479,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1919 u69 69) u109 109),Z6460,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7780 u99 99) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4884 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4942,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z903,(R Z5538 u117 117),Z903,Z903⟩,⟨Z1975,Z6588,Z1975,Z1975⟩,⟨(R u28 Z3080 28),(R Z7822 u99 99),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z293,Z5150,Z293,Z293⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z5770 u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z2246,Z6928,Z2246,Z2246⟩,Z3488⟩,⟨⟨(R Z492 u76 76),Z5275,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1386,(R Z5869 u117 117),Z1386,Z1386⟩,⟨Z2560,(R Z7274 u99 99),Z2560,Z2560⟩,(R Z4574 u117 117)⟩,⟨⟨(R Z699 u94 94),Z5398,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1717,Z6252,Z1717,Z1717⟩,⟨(R u63 Z2842 63),(R Z7557 u104 104),(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R Z4804 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5009,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z940,Z5574,Z940,Z940⟩,⟨(R Z2053 u36 36),(R (R Z6680 u47 47) u104 104),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u126 Z3207 126)⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),Z5172,(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨(R Z1126 u94 94),(R Z5793 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u100 Z2285 100),(R (R Z7020 u99 99) u116 116),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3644⟩,⟨⟨Z547,Z5301,Z547,Z547⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z6024 u116 116),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2621,(R Z7305 u116 116),Z2621,Z2621⟩,(R Z4733 u76 76)⟩,⟨⟨(R u71 Z742 71),Z5422,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1754 100),(R Z6332 u104 104),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2908,(R (R Z7680 u104 104) u116 116),Z2908,Z2908⟩,(R Z4852 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5052 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z977,(R Z5721 u117 117),Z977,Z977⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6749,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3325⟩,⟨⟨(R u71 Z366 71),Z5198,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1195,(R Z5818 u109 109),Z1195,Z1195⟩,⟨Z2434,(R Z7168 u116 116),Z2434,Z2434⟩,Z3854⟩,⟨⟨(R u28 Z566 28),Z5334,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R Z1495 u89 89) u94 94),Z6100,(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨Z2668,(R Z7458 u47 47),Z2668,Z2668⟩,(R Z4761 u76 76)⟩,⟨⟨(R Z806 u76 76),Z5464,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R u100 (R Z1868 u99 99) 100) u116 116),Z6400,(R (R u100 (R Z1868 u99 99) 100) u116 116),(R (R u100 (R Z1868 u99 99) 100) u116 116)⟩,⟨(R u121 Z2950 121),(R Z7726 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4870 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5091,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1019 u116 116),Z5745,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z2198,(R Z6832 u99 99),Z2198,Z2198⟩,Z3388⟩,⟨⟨Z453,Z5224,Z453,Z453⟩,⟨(R u57 Z1254 57),Z5840,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2501 u104 104),Z7211,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z4226⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R Z5378 u117 117),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6176,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7484 u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R Z4781 u76 76)⟩,⟨⟨(R u65 Z856 65),(R (R Z5484 u109 109) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),(R Z6476 u104 104),(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,⟨(R u57 Z3020 57),(R Z7787 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4889 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4948 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z907,(R Z5547 u117 117),Z907,Z907⟩,⟨(R u7 Z1984 7),(R Z6604 u99 99),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R (R Z7830 u47 47) u99 99) u116 116),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R Z297 u69 69),Z5154,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1082,Z5776,Z1082,Z1082⟩,⟨Z2254,(R Z6943 u47 47),Z2254,Z2254⟩,Z3505⟩,⟨⟨Z515,Z5282,Z515,Z515⟩,⟨(R (R Z1390 u89 89) u92 92),Z5968,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z7285 u104 104) u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R (R Z4634 u109 109) u117 117)⟩,⟨⟨(R Z704 u94 94),Z5403,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1735 u36 36),Z6272,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z7586 u116 116),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,(R Z4808 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5027,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z945,Z5579,Z945,Z945⟩,⟨(R u57 Z2086 57),(R Z6696 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u7 Z337 7),Z5176,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),Z5799,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),(R Z7031 u47 47),(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173)⟩,Z3651⟩,⟨⟨Z551,(R Z5308 u117 117),Z551,Z551⟩,⟨(R u32 (R u28 Z1412 28) 32),Z6040,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2631,(R (R Z7381 u99 99) u116 116),Z2631,Z2631⟩,(R Z4742 u76 76)⟩,⟨⟨(R u71 Z749 71),Z5426,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1758,Z6352,Z1758,Z1758⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7705 u99 99),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩,(R Z4856 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5066,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z982,(R Z5727 u109 109),Z982,Z982⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6761 u47 47),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3352⟩,⟨⟨(R u1 Z392 1),Z5203,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1220,(R Z5823 u109 109),Z1220,Z1220⟩,⟨(R Z2452 u127 127),(R Z7183 u104 104),(R Z2452 u127 127),(R Z2452 u127 127)⟩,(R Z3986 u76 76)⟩,⟨⟨Z606,Z5363,Z606,Z606⟩,⟨Z1553,Z6116,Z1553,Z1553⟩,⟨Z2675,(R Z7465 u47 47),Z2675,Z2675⟩,(R Z4765 u76 76)⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5469 u117 117),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1876,Z6420,Z1876,Z1876⟩,⟨(R u121 Z2955 121),(R Z7732 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4874 u76 76)⟩⟩,⟨⟨⟨Z247,(R Z5098 u117 117),Z247,Z247⟩,⟨Z1023,Z5755,Z1023,Z1023⟩,⟨Z2222,Z6852,Z2222,Z2222⟩,Z3422⟩,⟨⟨Z472,Z5259,Z472,Z472⟩,⟨(R u28 Z1302 28),Z5845,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2506 u104 104),(R Z7241 u99 99),(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z4286⟩,⟨⟨Z654,Z5383,Z654,Z654⟩,⟨(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),Z6192,(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160)⟩,⟨(R u126 Z2813 126),(R Z7488 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4788 u76 76)⟩,⟨⟨Z877,(R Z5490 u117 117),Z877,Z877⟩,⟨Z1931,Z6492,Z1931,Z1931⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7791 u47 47),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4895 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4905,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z891,(R Z5499 u117 117),Z891,Z891⟩,⟨Z1955,(R Z6524 u47 47),Z1955,Z1955⟩,⟨(R u121 Z3047 121),(R Z7796 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z270,Z5113,Z270,Z270⟩,⟨Z1047,(R Z5761 u109 109),Z1047,Z1047⟩,⟨Z2238,Z6897,Z2238,Z2238⟩,Z3430⟩,⟨⟨Z485,(R Z5264 u117 117),Z485,Z485⟩,⟨Z1341,Z5855,Z1341,Z1341⟩,⟨(R u57 Z2525 57),Z7261,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z4342⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5390 u109 109),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1692 65),(R Z6224 u47 47),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2825,(R Z7532 u99 99),Z2825,Z2825⟩,(R Z4793 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4962 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z912,(R Z5561 u109 109),Z912,Z912⟩,⟨(R u71 Z2018 71),(R (R Z6644 u47 47) u99 99),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3197 126),(R Z7841 u47 47),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z5161 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5783 u117 117),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u100 Z2270 100),(R Z6987 u104 104),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3525⟩,⟨⟨Z535,(R Z5289 u109 109),Z535,Z535⟩,⟨(R u28 Z1398 28),Z5988,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2608 u116 116),(R Z7292 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4654⟩,⟨⟨(R u7 Z716 7),Z5409,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1744,Z6296,Z1744,Z1744⟩,⟨Z2885,(R Z7603 u116 116),Z2885,Z2885⟩,(R Z4817 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5040,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z966 u87 87),Z5712,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u121 Z2117 121),Z6725,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u7 Z342 7),Z5184,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),(R Z5807 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u126 Z2388 126),Z7078,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3691⟩,⟨⟨Z557,(R Z5319 u109 109),Z557,Z557⟩,⟨Z1461,Z6060,Z1461,Z1461⟩,⟨(R (R Z2660 u99 99) u116 116),Z7438,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,(R Z4751 u76 76)⟩,⟨⟨Z771,Z5455,Z771,Z771⟩,⟨(R Z1789 u36 36),(R Z6376 u99 99),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u57 Z2940 57),(R (R Z7716 u99 99) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4862 u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5080 u109 109),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z989,Z5735,Z989,Z989⟩,⟨Z2177,Z6782,Z2177,Z2177⟩,Z3375⟩,⟨⟨(R u65 Z424 65),Z5211,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z5829 u109 109),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176),Z7193,(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176)⟩,(R Z4026 u76 76)⟩,⟨⟨Z621,Z5370,Z621,Z621⟩,⟨(R u63 Z1566 63),Z6140,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2690 u36 36),(R Z7473 u99 99),(R Z2690 u36 36),(R Z2690 u36 36)⟩,(R Z4773 u76 76)⟩,⟨⟨(R u1 Z828 1),Z5476,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1897,(R Z6444 u116 116),Z1897,Z1897⟩,⟨(R u121 (R Z2964 u89 89) 121),(R Z7776 u99 99),(R u121 (R Z2964 u89 89) 121),(R u121 (R Z2964 u89 89) 121)⟩,(R (R Z4880 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4927,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z899,(R Z5504 u117 117),Z899,Z899⟩,⟨(R Z1972 u104 104),(R Z6576 u99 99),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z3060 121),(R Z7812 u47 47),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z290,Z5145,Z290,Z290⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5766 u109 109),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2242,(R Z6912 u104 104),Z2242,Z2242⟩,Z3469⟩,⟨⟨(R Z489 u76 76),Z5270,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1352,(R Z5863 u117 117),Z1352,Z1352⟩,⟨(R u121 Z2547 121),(R Z7267 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4526⟩,⟨⟨Z683,(R Z5394 u109 109),Z683,Z683⟩,⟨(R u65 Z1704 65),Z6240,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2836 63),(R Z7541 u104 104),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4797 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5003,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z916,Z5566,Z916,Z916⟩,⟨Z2044,(R Z6664 u47 47),Z2044,Z2044⟩,⟨(R u126 Z3202 126),(R (R Z7849 u47 47) u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5168 u109 109) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1109,(R Z5790 u109 109),Z1109,Z1109⟩,⟨(R u100 Z2276 100),(R Z7006 u47 47),(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3613⟩,⟨⟨(R Z543 u76 76),Z5295,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u28 Z1403 28),(R Z6012 u104 104),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2613,(R Z7302 u104 104),Z2613,Z2613⟩,Z4702⟩,⟨⟨(R u71 Z736 71),Z5415,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1751 100),Z6316,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7658 u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,(R Z4849 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5048,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z974,(R Z5717 u109 109),Z974,Z974⟩,⟨(R Z2131 u109 109),Z6733,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3319⟩,⟨⟨(R u71 Z362 71),Z5190,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,(R Z5812 u117 117),Z1182,Z1182⟩,⟨(R u126 Z2394 126),(R (R Z7156 u99 99) u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3794⟩,⟨⟨(R u28 Z562 28),Z5324,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6080,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z7442 u116 116),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,(R Z4758 u76 76)⟩,⟨⟨Z788,Z5459,Z788,Z788⟩,⟨(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116),(R Z6390 u47 47),(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116)⟩,⟨(R u57 Z2947 57),Z7722,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4866 u76 76)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z5084 u117 117),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1002,Z5741,Z1002,Z1002⟩,⟨Z2187,(R Z6791 u116 116),Z2187,Z2187⟩,Z3384⟩,⟨⟨Z440,Z5215,Z440,Z440⟩,⟨(R u57 Z1239 57),(R Z5835 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2490,(R Z7199 u47 47),Z2490,Z2490⟩,(R Z4174 u117 117)⟩,⟨⟨Z631,Z5375,Z631,Z631⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),(R Z6160 u47 47),(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,⟨Z2735,(R (R Z7480 u47 47) u104 104),Z2735,Z2735⟩,(R Z4777 u76 76)⟩,⟨⟨(R u65 Z847 65),(R Z5481 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6464,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7781 u99 99),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4885 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4944 u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z904,Z5540,Z904,Z904⟩,⟨(R Z1976 u104 104),(R Z6592 u47 47),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u28 Z3091 28),(R (R (R Z7825 u99 99) u104 104) u116 116),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R Z294 u69 69),Z5151,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1076,Z5771,Z1076,Z1076⟩,⟨Z2248,Z6935,Z2248,Z2248⟩,Z3498⟩,⟨⟨Z493,(R Z5277 u109 109),Z493,Z493⟩,⟨Z1387,Z5956,Z1387,Z1387⟩,⟨Z2563,(R (R Z7276 u99 99) u116 116),Z2563,Z2563⟩,Z4582⟩,⟨⟨(R Z701 u94 94),(R Z5399 u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1729,Z6260,Z1729,Z1729⟩,⟨Z2848,(R (R Z7558 u47 47) u104 104),Z2848,Z2848⟩,(R (R Z4805 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5015,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z941,Z5575,Z941,Z941⟩,⟨Z2054,(R (R Z6684 u104 104) u116 116),Z2054,Z2054⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨Z334,Z5173,Z334,Z334⟩,⟨(R Z1127 u94 94),(R Z5794 u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2291 u76 76),(R Z7024 u47 47),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3645⟩,⟨⟨Z548,Z5304,Z548,Z548⟩,⟨(R u28 Z1409 28),Z6028,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2623,Z7306,Z2623,Z2623⟩,(R Z4734 u76 76)⟩,⟨⟨(R u71 Z745 71),(R Z5423 u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1755,(R Z6340 u47 47),Z1755,Z1755⟩,⟨Z2913,Z7701,Z2913,Z2913⟩,(R Z4853 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5054,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z978 28),Z5722,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6753,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3326⟩,⟨⟨(R u71 Z368 71),Z5199,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u32 Z1197 32),(R (R Z5819 u109 109) u117 117),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R Z2448 u109 109) u127 127),(R (R Z7170 u47 47) u116 116),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3866⟩,⟨⟨Z599,Z5335,Z599,Z599⟩,⟨(R (R Z1496 u89 89) u94 94),Z6104,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨Z2670,Z7460,Z2670,Z2670⟩,(R Z4762 u76 76)⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z5465 u109 109),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116),Z6404,(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116)⟩,⟨(R u121 Z2951 121),(R Z7728 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4871 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5093,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z5748 u117 117),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R (R Z2212 u47 47) u171 171),Z6835,(R (R Z2212 u47 47) u171 171),(R (R Z2212 u47 47) u171 171)⟩,Z3390⟩,⟨⟨Z456,Z5229,Z456,Z456⟩,⟨Z1288,Z5841,Z1288,Z1288⟩,⟨(R Z2502 u104 104),Z7223,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z4246⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z5379,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6180,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7485,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4782 u76 76)⟩,⟨⟨(R Z859 u89 89),(R Z5485 u109 109),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1924,Z6480,Z1924,Z1924⟩,⟨(R u57 Z3021 57),(R (R Z7788 u47 47) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4891 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4950,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,Z5548,Z908,Z908⟩,⟨(R u7 Z1987 7),(R Z6620 u47 47),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3121 u92 92) u116 116),(R (R Z7832 u99 99) u116 116),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R Z298 u69 69),Z5155,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1088,Z5777,Z1088,Z1088⟩,⟨Z2255,(R Z6944 u116 116),Z2255,Z2255⟩,Z3519⟩,⟨⟨Z517,Z5283,Z517,Z517⟩,⟨(R (R Z1391 u89 89) u92 92),Z5972,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7286 u104 104),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4638 u109 109)⟩,⟨⟨Z705,(R Z5404 u117 117),Z705,Z705⟩,⟨(R u100 Z1739 100),(R Z6276 u104 104),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z7587,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,(R (R Z4809 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5030 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z947,(R Z5581 u117 117),Z947,Z947⟩,⟨(R u57 Z2089 57),(R (R Z6704 u47 47) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u7 Z338 7),Z5178,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),Z5800,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),Z7033,(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173)⟩,Z3663⟩,⟨⟨(R u28 Z552 28),Z5310,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z6044,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2632,(R (R Z7390 u104 104) u116 116),Z2632,Z2632⟩,(R Z4745 u76 76)⟩,⟨⟨(R u71 Z751 71),(R Z5427 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1763,Z6356,Z1763,Z1763⟩,⟨(R Z2928 u104 104),(R Z7707 u104 104),(R Z2928 u104 104),(R Z2928 u104 104)⟩,(R Z4857 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5071,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z984 28),(R (R Z5728 u109 109) u117 117),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2164,(R Z6762 u116 116),Z2164,Z2164⟩,Z3353⟩,⟨⟨(R u1 Z398 1),(R Z5204 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1221,(R (R Z5824 u109 109) u117 117),Z1221,Z1221⟩,⟨(R (R Z2453 u109 109) u127 127),Z7184,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,(R Z3990 u76 76)⟩,⟨⟨Z609,Z5364,Z609,Z609⟩,⟨(R u32 Z1554 32),Z6120,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2677,(R (R Z7469 u99 99) u104 104),Z2677,Z2677⟩,(R Z4766 u76 76)⟩,⟨⟨Z811,Z5470,Z811,Z811⟩,⟨Z1879,(R Z6424 u99 99),Z1879,Z1879⟩,⟨(R u121 Z2956 121),(R Z7769 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4876 u76 76) u109 109)⟩⟩,⟨⟨⟨Z263,Z5100,Z263,Z263⟩,⟨Z1025,Z5756,Z1025,Z1025⟩,⟨Z2225,Z6857,Z2225,Z2225⟩,Z3424⟩,⟨⟨Z473,(R Z5260 u109 109),Z473,Z473⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),(R Z5847 u117 117),(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z1313 u30 30) u58 58) u154 154)⟩,⟨Z2507,(R Z7243 u104 104),Z2507,Z2507⟩,Z4294⟩,⟨⟨Z657,Z5384,Z657,Z657⟩,⟨Z1659,Z6200,Z1659,Z1659⟩,⟨(R u126 Z2815 126),Z7492,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4789 u76 76)⟩,⟨⟨Z879,Z5491,Z879,Z879⟩,⟨Z1937,Z6500,Z1937,Z1937⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7792 u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4896 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4914,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z892,Z5500,Z892,Z892⟩,⟨Z1957,(R Z6528 u116 116),Z1957,Z1957⟩,⟨(R u121 Z3048 121),(R (R Z7801 u99 99) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z287,Z5138,Z287,Z287⟩,⟨Z1049,(R Z5763 u109 109),Z1049,Z1049⟩,⟨(R Z2239 u99 99),Z6906,(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3443⟩,⟨⟨Z486,Z5265,Z486,Z486⟩,⟨(R u28 Z1346 28),(R Z5857 u117 117),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u121 Z2535 121),(R Z7262 u47 47),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4362⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5391 u109 109),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1694 65),(R Z6228 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2826,(R Z7537 u116 116),Z2826,Z2826⟩,(R Z4794 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4968,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z913,(R (R Z5562 u109 109) u117 117),Z913,Z913⟩,⟨(R u71 Z2019 71),(R (R Z6648 u99 99) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3198 126),(R (R Z7843 u47 47) u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z319 71),Z5162,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1103,(R Z5784 u117 117),Z1103,Z1103⟩,⟨Z2271,Z6988,Z2271,Z2271⟩,Z3545⟩,⟨⟨Z538,(R Z5290 u109 109),Z538,Z538⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5996,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R Z2610 u116 116),Z7296,(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R Z4658 u117 117)⟩,⟨⟨(R u7 Z719 7),Z5410,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1746,Z6300,Z1746,Z1746⟩,⟨Z2888,(R Z7653 u99 99),Z2888,Z2888⟩,(R (R Z4818 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5042,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z969 u87 87),(R Z5713 u117 117),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u121 Z2119 121),(R Z6726 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R u7 Z343 7),Z5185,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1146 7),Z5808,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2390 126),(R Z7079 u47 47),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3694⟩,⟨⟨(R u28 Z558 28),Z5320,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1464,Z6068,Z1464,Z1464⟩,⟨(R Z2661 u116 116),(R Z7439 u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4752 u76 76)⟩,⟨⟨(R u32 Z774 32),(R Z5456 u109 109),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R Z1790 u36 36),Z6380,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u57 Z2941 57),(R Z7717 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4863 u76 76)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5081,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u28 Z990 28),Z5736,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2183,Z6784,Z2183,Z2183⟩,Z3378⟩,⟨⟨(R u65 Z428 65),Z5212,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1231 u87 87),(R Z5830 u109 109),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176),(R Z7195 u99 99),(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176)⟩,(R Z4030 u76 76)⟩,⟨⟨Z623,Z5371,Z623,Z623⟩,⟨(R u63 Z1569 63),(R Z6144 u99 99),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2691 u36 36),(R Z7474 u104 104),(R Z2691 u36 36),(R Z2691 u36 36)⟩,(R Z4774 u76 76)⟩,⟨⟨(R u1 Z830 1),(R Z5477 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1898,Z6448,Z1898,Z1898⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7778 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4881 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4935,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z901,Z5506,Z901,Z901⟩,⟨(R Z1973 u104 104),Z6580,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z3069 u127 127),(R Z7817 u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z291,Z5146,Z291,Z291⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5768,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨Z2243,(R Z6915 u116 116),Z2243,Z2243⟩,Z3470⟩,⟨⟨(R Z490 u76 76),(R Z5273 u117 117),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1358,(R Z5864 u117 117),Z1358,Z1358⟩,⟨(R u121 Z2548 121),(R Z7270 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4546⟩,⟨⟨Z685,(R Z5395 u109 109),Z685,Z685⟩,⟨(R Z1706 u99 99),Z6244,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2837,Z7545,Z2837,Z2837⟩,(R Z4799 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5006,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,Z5570,Z917,Z917⟩,⟨(R Z2051 u36 36),(R Z6668 u116 116),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u126 Z3204 126),(R Z7851 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z5169 u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1114,(R Z5791 u109 109),Z1114,Z1114⟩,⟨(R u100 Z2279 100),(R Z7016 u99 99),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3632⟩,⟨⟨(R Z544 u76 76),Z5296,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z6016,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2619,Z7303,Z2619,Z2619⟩,(R Z4713 u117 117)⟩,⟨⟨(R u71 Z739 71),Z5420,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1752 100),(R Z6324 u99 99),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7659,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,(R Z4850 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5049,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z975 28),Z5718,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2145,Z6744,Z2145,Z2145⟩,Z3321⟩,⟨⟨(R u71 Z363 71),Z5193,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u32 Z1187 32),Z5814,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2396 u109 109),(R (R Z7164 u47 47) u104 104),(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3823⟩,⟨⟨(R u28 Z563 28),Z5325,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6084 u104 104),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R Z2665 u99 99),Z7443,(R Z2665 u99 99),(R Z2665 u99 99)⟩,(R Z4759 u76 76)⟩,⟨⟨Z799,(R Z5460 u117 117),Z799,Z799⟩,⟨(R (R u100 (R Z1866 u99 99) 100) u104 104),(R Z6392 u47 47),(R (R u100 (R Z1866 u99 99) 100) u104 104),(R (R u100 (R Z1866 u99 99) 100) u104 104)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7724 u47 47) u104 104),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,(R (R Z4868 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z5085,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1008,(R Z5743 u117 117),Z1008,Z1008⟩,⟨Z2188,Z6807,Z2188,Z2188⟩,Z3385⟩,⟨⟨Z450,(R Z5218 u117 117),Z450,Z450⟩,⟨(R u57 Z1242 57),Z5838,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2493,(R Z7200 u116 116),Z2493,Z2493⟩,Z4182⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z5376,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),Z6168,(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z7481 u104 104) u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4778 u76 76)⟩,⟨⟨(R u65 Z849 65),(R Z5482 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),(R Z6468 u99 99),(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,⟨Z3018,Z7783,Z3018,Z3018⟩,(R Z4886 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4945,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z905,Z5542,Z905,Z905⟩,⟨Z1977,(R Z6596 u116 116),Z1977,Z1977⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R Z7826 u99 99) u104 104),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z295 u69 69),Z5152,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1077,Z5772,Z1077,Z1077⟩,⟨Z2249,(R Z6941 u104 104),Z2249,Z2249⟩,Z3501⟩,⟨⟨Z503,Z5278,Z503,Z503⟩,⟨(R (R Z1388 u89 89) u92 92),Z5960,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨Z2576,(R Z7278 u104 104),Z2576,Z2576⟩,Z4594⟩,⟨⟨(R Z702 u94 94),Z5400,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1730,Z6264,Z1730,Z1730⟩,⟨Z2857,(R Z7561 u47 47),Z2857,Z2857⟩,(R Z4806 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5017 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z942,(R Z5577 u117 117),Z942,Z942⟩,⟨(R Z2055 u36 36),(R Z6688 u104 104),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u63 Z3229 63)⟩,⟨⟨(R u7 Z335 7),(R Z5174 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1128 u94 94),Z5796,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2313,(R Z7027 u104 104),Z2313,Z2313⟩,Z3647⟩,⟨⟨(R u28 Z549 28),Z5305,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1410 28),Z6032,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2626,Z7316,Z2626,Z2626⟩,(R Z4735 u76 76)⟩,⟨⟨(R u71 Z746 71),Z5424,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1756,(R Z6344 u116 116),Z1756,Z1756⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z7702 u47 47),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩,(R Z4854 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5062,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z979 28),Z5723,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R (R Z2160 u58 58) u170 170),Z6755,(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,Z3328⟩,⟨⟨Z387,(R Z5200 u109 109),Z387,Z387⟩,⟨(R u32 Z1200 32),(R Z5820 u109 109),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z7171 u47 47),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3868⟩,⟨⟨Z602,(R Z5336 u117 117),Z602,Z602⟩,⟨(R Z1497 u94 94),Z6108,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2671,(R Z7461 u99 99),Z2671,Z2671⟩,(R Z4763 u76 76)⟩,⟨⟨(R Z808 u96 96),Z5466,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z6408,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R u121 Z2952 121),(R (R Z7730 u47 47) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4872 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5095,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5750,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2216,(R Z6837 u116 116),Z2216,Z2216⟩,Z3412⟩,⟨⟨Z459,(R Z5231 u117 117),Z459,Z459⟩,⟨(R u28 Z1290 28),(R Z5843 u117 117),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R Z2504 u104 104),(R Z7236 u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z4270⟩,⟨⟨Z652,Z5380,Z652,Z652⟩,⟨(R u32 Z1614 32),Z6184,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u126 Z2809 126),(R (R Z7486 u47 47) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4784 u76 76)⟩,⟨⟨Z864,(R Z5486 u109 109),Z864,Z864⟩,⟨Z1925,(R Z6484 u47 47),Z1925,Z1925⟩,⟨(R u57 Z3022 57),(R (R Z7789 u104 104) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4892 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4952,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,Z5549,Z909,Z909⟩,⟨(R u7 Z1990 7),Z6628,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3123 u92 92) u116 116),(R (R Z7835 u104 104) u116 116),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u7 Z304 7),Z5158,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5779 u117 117),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2258,Z6955,Z2258,Z2258⟩,Z3521⟩,⟨⟨Z518,(R Z5285 u109 109),Z518,Z518⟩,⟨(R Z1393 u89 89),Z5976,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7288 u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R Z4641 u109 109)⟩,⟨⟨(R u7 Z707 7),Z5405,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1740 100),(R Z6284 u47 47),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z7597,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,(R Z4810 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5032 u109 109) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z952,(R Z5582 u117 117),Z952,Z952⟩,⟨(R u57 Z2095 57),(R Z6708 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u7 Z339 7),Z5180,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),Z5802,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7038,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3665⟩,⟨⟨Z553,Z5316,Z553,Z553⟩,⟨(R u28 Z1414 28),Z6048,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R Z2635 u179 179),(R Z7393 u116 116),(R Z2635 u179 179),(R Z2635 u179 179)⟩,(R Z4746 u76 76)⟩,⟨⟨Z754,Z5428,Z754,Z754⟩,⟨Z1779,Z6360,Z1779,Z1779⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z7709 u47 47),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩,(R Z4859 u76 76)⟩⟩,⟨⟨⟨Z141,Z5073,Z141,Z141⟩,⟨Z986,(R Z5730 u109 109),Z986,Z986⟩,⟨Z2166,Z6764,Z2166,Z2166⟩,Z3357⟩,⟨⟨(R u65 Z415 65),Z5205,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1224,(R Z5825 u109 109),Z1224,Z1224⟩,⟨Z2454,(R Z7186 u116 116),Z2454,Z2454⟩,(R Z4010 u76 76)⟩,⟨⟨Z615,(R Z5365 u109 109),Z615,Z615⟩,⟨(R u32 Z1555 32),Z6124,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2679,(R Z7470 u99 99),Z2679,Z2679⟩,(R Z4768 u76 76)⟩,⟨⟨(R u1 Z814 1),Z5471,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1885,Z6428,Z1885,Z1885⟩,⟨(R u121 Z2958 121),Z7772,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4877 u76 76) u109 109)⟩⟩,⟨⟨⟨Z267,(R Z5107 u109 109),Z267,Z267⟩,⟨Z1032,(R Z5757 u117 117),Z1032,Z1032⟩,⟨Z2228,(R Z6858 u104 104),Z2228,Z2228⟩,Z3425⟩,⟨⟨Z476,Z5261,Z476,Z476⟩,⟨(R (R (R Z1336 u89 89) u92 92) u94 94),(R Z5848 u117 117),(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R (R Z1336 u89 89) u92 92) u94 94)⟩,⟨(R u57 Z2509 57),Z7244,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4298 u117 117)⟩,⟨⟨Z663,(R Z5386 u117 117),Z663,Z663⟩,⟨(R u1 Z1663 1),(R Z6208 u99 99),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2816 126),Z7504,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4790 u76 76)⟩,⟨⟨Z882,(R Z5495 u117 117),Z882,Z882⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6508 u99 99),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3033 57),Z7793,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4898 u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4919,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z894,Z5501,Z894,Z894⟩,⟨Z1959,Z6532,Z1959,Z1959⟩,⟨(R u121 Z3058 121),Z7807,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z288,(R Z5140 u109 109),Z288,Z288⟩,⟨Z1054,(R (R Z5764 u109 109) u117 117),Z1054,Z1054⟩,⟨(R Z2240 u99 99),Z6909,(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3445⟩,⟨⟨(R Z487 u76 76),Z5266,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u28 Z1347 28),(R Z5858 u117 117),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u121 Z2541 121),Z7264,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4405 u117 117)⟩,⟨⟨Z679,(R Z5392 u109 109),Z679,Z679⟩,⟨(R u65 Z1695 65),Z6232,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2827 63),Z7538,(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R (R Z4795 u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4971 u109 109),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z914,(R Z5563 u109 109),Z914,Z914⟩,⟨(R u71 Z2023 71),(R Z6652 u99 99),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3200 126),(R (R Z7844 u104 104) u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z320 71),Z5163,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1105,Z5786,Z1105,Z1105⟩,⟨(R u100 Z2273 100),(R Z7002 u99 99),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3550⟩,⟨⟨(R Z540 u76 76),Z5292,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z6004 u99 99),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2611,Z7299,Z2611,Z2611⟩,Z4666⟩,⟨⟨(R u7 Z722 7),(R Z5412 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1749 100),Z6304,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2897,Z7656,Z2897,Z2897⟩,(R Z4820 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5044,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z970,Z5714,Z970,Z970⟩,⟨(R u121 Z2123 121),Z6727,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3317⟩,⟨⟨(R u7 Z344 7),(R Z5187 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),Z5809,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 Z2391 126),(R Z7080 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3696⟩,⟨⟨Z559,Z5321,Z559,Z559⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6072,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2662 u99 99) u116 116),Z7440,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,(R Z4753 u76 76)⟩,⟨⟨(R u32 Z777 32),Z5457,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1791,(R Z6384 u104 104),Z1791,Z1791⟩,⟨(R u57 Z2945 57),(R Z7718 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4864 u76 76) u117 117)⟩⟩,⟨⟨⟨(R Z166 u36 36),Z5082,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z997,Z5738,Z997,Z997⟩,⟨Z2185,Z6789,Z2185,Z2185⟩,Z3380⟩,⟨⟨(R u65 Z431 65),Z5213,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1232 u87 87) u96 96),(R (R Z5832 u109 109) u117 117),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z7197 u104 104),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,(R Z4038 u76 76)⟩,⟨⟨Z625,Z5373,Z625,Z625⟩,⟨Z1591,Z6148,Z1591,Z1591⟩,⟨Z2731,Z7478,Z2731,Z2731⟩,(R Z4775 u76 76)⟩,⟨⟨(R u65 Z840 65),Z5478,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1918 u109 109) u117 117),Z6452,(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7779 u47 47) u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4883 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4937,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z902,Z5537,Z902,Z902⟩,⟨(R Z1974 u104 104),(R Z6584 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3071,(R (R Z7818 u99 99) u104 104),Z3071,Z3071⟩⟩,⟨⟨Z292,Z5148,Z292,Z292⟩,⟨(R (R Z1074 u69 69) u117 117),Z5769,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2245,(R Z6925 u99 99),Z2245,Z2245⟩,Z3471⟩,⟨⟨Z491,Z5274,Z491,Z491⟩,⟨Z1384,Z5866,Z1384,Z1384⟩,⟨(R Z2556 u117 117),(R (R Z7273 u99 99) u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4562⟩,⟨⟨Z689,Z5397,Z689,Z689⟩,⟨Z1712,Z6248,Z1712,Z1712⟩,⟨(R u63 Z2840 63),Z7553,(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R Z4803 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5008 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z938,(R Z5573 u117 117),Z938,Z938⟩,⟨(R Z2052 u36 36),Z6672,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z3205 126),(R (R Z7852 u47 47) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z5170 u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1124 u94 94),(R (R Z5792 u109 109) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u100 Z2282 100),(R (R Z7017 u99 99) u104 104),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3642⟩,⟨⟨Z545,Z5300,Z545,Z545⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z6020 u47 47),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2620,(R Z7304 u47 47),Z2620,Z2620⟩,(R Z4714 u117 117)⟩,⟨⟨(R u71 Z740 71),Z5421,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1753 100),Z6328,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R Z7679 u47 47) u104 104),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,(R (R Z4851 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5051 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z976,Z5719,Z976,Z976⟩,⟨Z2151,Z6748,Z2151,Z2151⟩,Z3322⟩,⟨⟨(R u71 Z365 71),Z5197,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u32 Z1193 32),(R Z5817 u109 109),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2432,(R (R Z7165 u104 104) u116 116),Z2432,Z2432⟩,Z3824⟩,⟨⟨(R u28 Z565 28),(R Z5332 u109 109),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1487,(R Z6092 u47 47),Z1487,Z1487⟩,⟨Z2667,Z7457,Z2667,Z2667⟩,(R (R Z4760 u76 76) u109 109)⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5462,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116),(R Z6396 u116 116),(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116)⟩,⟨(R u121 Z2949 121),(R (R Z7725 u104 104) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4869 u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z5086,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5744,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2189,(R Z6816 u116 116),Z2189,Z2189⟩,Z3386⟩,⟨⟨Z452,Z5220,Z452,Z452⟩,⟨(R u57 Z1248 57),(R Z5839 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2499,Z7201,Z2499,Z2499⟩,Z4210⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z5377,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R (R Z1605 u87 87) u127 127),Z6172,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7482 u104 104),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R (R Z4780 u76 76) u117 117)⟩,⟨⟨(R u65 Z853 65),(R Z5483 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z6472,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7785 u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4887 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4946,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z906,Z5545,Z906,Z906⟩,⟨(R u7 Z1981 7),Z6600,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3118 u116 116),(R (R Z7828 u99 99) u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z296 u69 69),(R Z5153 u117 117),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1079,(R Z5775 u117 117),Z1079,Z1079⟩,⟨Z2252,Z6942,Z2252,Z2252⟩,Z3503⟩,⟨⟨Z514,(R Z5281 u117 117),Z514,Z514⟩,⟨(R (R Z1389 u89 89) u92 92),Z5964,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7281 u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R Z4622 u109 109)⟩,⟨⟨(R Z703 u94 94),Z5401,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1732,(R Z6268 u99 99),Z1732,Z1732⟩,⟨(R (R Z2872 u117 117) u127 127),Z7563,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4807 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5019,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,Z5578,Z943,Z943⟩,⟨Z2083,(R Z6692 u47 47),Z2083,Z2083⟩,(R (R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u7 Z336 7),Z5175,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),(R Z5798 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),(R (R Z7029 u104 104) u116 116),(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173)⟩,Z3649⟩,⟨⟨Z550,(R Z5307 u117 117),Z550,Z550⟩,⟨(R u32 (R u28 Z1411 28) 32),Z6036,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2630,(R Z7348 u104 104),Z2630,Z2630⟩,(R Z4740 u76 76)⟩,⟨⟨(R u71 Z748 71),Z5425,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1757,Z6348,Z1757,Z1757⟩,⟨(R Z2926 u116 116),Z7704,(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R (R Z4855 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5065 u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z980,(R Z5725 u109 109),Z980,Z980⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6760,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3351⟩,⟨⟨(R u1 Z389 1),Z5201,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1205,(R Z5821 u109 109),Z1205,Z1205⟩,⟨(R (R Z2451 u109 109) u127 127),Z7177,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,(R Z3978 u76 76)⟩,⟨⟨Z605,Z5338,Z605,Z605⟩,⟨(R (R Z1498 u89 89) u94 94),Z6112,(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,⟨Z2673,(R Z7463 u104 104),Z2673,Z2673⟩,(R (R Z4764 u76 76) u117 117)⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z5467,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1871,Z6416,Z1871,Z1871⟩,⟨(R u121 Z2954 121),(R Z7731 u47 47),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4873 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5096,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5754,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z2219,Z6838,Z2219,Z2219⟩,Z3413⟩,⟨⟨Z461,Z5258,Z461,Z461⟩,⟨(R u28 Z1291 28),Z5844,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2505 u104 104),Z7240,(R Z2505 u104 104),(R Z2505 u104 104)⟩,(R Z4282 u109 109)⟩,⟨⟨Z653,(R Z5382 u109 109),Z653,Z653⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6188,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u126 Z2812 126),(R Z7487 u47 47),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4785 u76 76)⟩,⟨⟨Z875,Z5488,Z875,Z875⟩,⟨Z1928,(R Z6488 u116 116),Z1928,Z1928⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7790 u104 104),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R (R Z4894 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4955,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z910,Z5556,Z910,Z910⟩,⟨(R u7 Z1993 7),(R Z6632 u99 99),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7837 u47 47),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),Z5159,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5780,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2261,(R Z6956 u47 47),Z2261,Z2261⟩,Z3522⟩,⟨⟨Z519,(R Z5287 u109 109),Z519,Z519⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5980,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2605,Z7289,Z2605,Z2605⟩,(R Z4642 u109 109)⟩,⟨⟨(R u7 Z710 7),Z5406,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1741 100),(R Z6288 u116 116),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2878,Z7601,Z2878,Z2878⟩,(R Z4811 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5036,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z958,Z5584,Z958,Z958⟩,⟨(R u57 Z2102 57),(R Z6712 u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z340 7),Z5181,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),(R Z5803 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2321 u47 47) u61 61) u173 173),(R Z7051 u116 116),(R (R (R Z2321 u47 47) u61 61) u173 173),(R (R (R Z2321 u47 47) u61 61) u173 173)⟩,Z3689⟩,⟨⟨(R u28 Z554 28),Z5317,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1447,Z6052,Z1447,Z1447⟩,⟨Z2652,Z7436,Z2652,Z2652⟩,(R Z4748 u76 76)⟩,⟨⟨Z758,Z5429,Z758,Z758⟩,⟨(R Z1787 u36 36),Z6368,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2930 u104 104) u116 116),(R (R Z7713 u99 99) u104 104),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩,(R (R Z4860 u76 76) u109 109)⟩⟩,⟨⟨⟨Z158,Z5078,Z158,Z158⟩,⟨(R u28 Z987 28),Z5733,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2171,Z6775,Z2171,Z2171⟩,Z3372⟩,⟨⟨(R u65 Z418 65),Z5206,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1227,(R Z5826 u109 109),Z1227,Z1227⟩,⟨Z2472,Z7187,Z2472,Z2472⟩,(R (R Z4018 u76 76) u109 109)⟩,⟨⟨Z618,Z5366,Z618,Z618⟩,⟨(R u63 (R u32 Z1557 32) 63),Z6128,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨Z2681,(R (R Z7471 u47 47) u99 99),Z2681,Z2681⟩,(R Z4769 u76 76)⟩,⟨⟨(R u1 Z817 1),(R Z5473 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1888,(R Z6432 u104 104),Z1888,Z1888⟩,⟨(R u121 Z2959 121),(R Z7773 u47 47),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4878 u76 76) u109 109)⟩⟩,⟨⟨⟨Z268,Z5109,Z268,Z268⟩,⟨Z1044,Z5758,Z1044,Z1044⟩,⟨(R Z2236 u99 99),(R Z6869 u104 104),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3427⟩,⟨⟨Z483,Z5262,Z483,Z483⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),Z5850,(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,⟨(R u57 Z2512 57),(R Z7246 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4302⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5387,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1672 1),Z6212,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2818 126),Z7508,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4791 u76 76) u109 109)⟩,⟨⟨Z884,Z5496,Z884,Z884⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6512,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3034 57),(R (R Z7794 u47 47) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4899 u76 76) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32436 ok32436)
