import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s27409 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8855256896282189807644) (lf 155653) (lf 155653)) (node (lf 24741897609229) (lf 8855355989767643299894) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076798001593970114710) (lf 2056376) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3408183) (lf 12349292570) (lf 3408183) (lf 3408183))) (node (node (lf 80999653353768227677749252) (lf 125351036878888) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015642841255) (lf 9150666030031676768320) (lf 105015642841255) (lf 105015642841255)) (node (lf 1876069) (lf 1130525564072607792) (lf 1876069) (lf 1876069)) (node (lf 3506547) (lf 828759099868315690) (lf 3506547) (lf 3506547))) (node (node (lf 30238650343447) (lf 1117019159478976552) (lf 30238650343447) (lf 30238650343447)) (node (lf 14295867589) (lf 14362165334) (lf 14295867589) (lf 14295867589)) (node (lf 16108085454) (lf 82472499068936) (lf 16108085454) (lf 16108085454)) (lf 94560953106456)) (node (node (lf 11476983971) (lf 1026920777309929524) (lf 11476983971) (lf 11476983971)) (node (lf 5302214727) (lf 1130496974353940492) (lf 5302214727) (lf 5302214727)) (node (lf 1121531563521802424) (lf 101164465651724) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1117010363385823256))) (node (node (node (lf 1597575) (lf 8412670146501176623132) (lf 1597575) (lf 1597575)) (node (lf 3288719399) (lf 12214550582) (lf 3288719399) (lf 3288719399)) (node (lf 16711885015) (lf 134702523777060) (lf 16711885015) (lf 16711885015)) (node (lf 3195211) (lf 11812012080) (lf 3195211) (lf 3195211))) (node (node (lf 647215) (lf 116553870164008) (lf 647215) (lf 647215)) (node (lf 532539) (lf 8855464088253328293964) (lf 532539) (lf 532539)) (node (lf 57731273252903) (lf 1130512370872401982) (lf 57731273252903) (lf 57731273252903)) (node (lf 85771235573788) (lf 1071953475720249392) (lf 85771235573788) (lf 85771235573788))) (node (node (lf 48929945346057) (lf 1116987273641361452) (lf 48929945346057) (lf 48929945346057)) (node (lf 15503777987) (lf 125359358771296) (lf 15503777987) (lf 15503777987)) (node (lf 974931) (lf 738665112659066888) (lf 974931) (lf 974931)) (lf 1026915279751708696)) (node (node (lf 125905692565637) (lf 12885426228) (lf 125905692565637) (lf 125905692565637)) (node (lf 101553901350691461298487312) (lf 1130494775867523092) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3178761) (lf 6272631656766815633428) (lf 3178761) (lf 3178761)) (lf 15435874328))) (node (node (node (lf 9463472261) (lf 8486511165991677591580) (lf 9463472261) (lf 9463472261)) (node (lf 91882494582086001678942224) (lf 1035940071326974010) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1008927826794610844) (lf 138001058676774) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3359063) (lf 828753601907441700) (lf 3359063) (lf 3359063))) (node (node (lf 5435957257) (lf 112156226453544) (lf 5435957257) (lf 5435957257)) (node (lf 106115691372703) (lf 14227816532) (lf 106115691372703) (lf 106115691372703)) (node (lf 62129454243941) (lf 138001997692998) (lf 62129454243941) (lf 62129454243941)) (node (lf 100064887128118) (lf 107759119499332) (lf 100064887128118) (lf 100064887128118))) (node (node (lf 1286173) (lf 8412580083304722071596) (lf 1286173) (lf 1286173)) (node (lf 58829979623499) (lf 136355548954736) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056403) (lf 972878683709308936) (lf 2056403) (lf 2056403)) (lf 1026920777309929496)) (node (node (lf 126456052375686) (lf 1080981565829988404) (lf 126456052375686) (lf 126456052375686)) (node (lf 1531270608053633044) (lf 1130494776001740822) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162391) (lf 101165002522644) (lf 3162391) (lf 3162391)) (lf 1116978477548240924))) (node (node (node (lf 9740061028098951421956) (lf 954857684640038952) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 12282388627) (lf 15301640250) (lf 12282388627) (lf 12282388627)) (node (lf 193520556769360) (lf 1130512369530224682) (lf 193520556769360) (lf 193520556769360)) (node (lf 3457381) (lf 1071946878650482724) (lf 3457381) (lf 3457381))) (node (node (lf 14161240211) (lf 14362001448) (lf 14161240211) (lf 14161240211)) (node (lf 14161584323) (lf 14227947604) (lf 14161584323) (lf 14161584323)) (node (lf 16175177957) (lf 1130534363252768862) (lf 16175177957) (lf 16175177957)) (lf 1106010)) (node (node (lf 6375858207) (lf 94565114265644) (lf 6375858207) (lf 6375858207)) (node (lf 44535388872717) (lf 1103489669972656136) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712130791) (lf 675616915288408076) (lf 16712130791) (lf 16712130791)) (lf 1026932871938015256)) (node (node (lf 58827026571307) (lf 868404) (lf 58827026571307) (lf 58827026571307)) (node (lf 48934106488855) (lf 1130500273828397082) (lf 48934106488855) (lf 48934106488855)) (node (lf 3309863) (lf 828752501456273430) (lf 3309863) (lf 3309863)) (lf 963856087936040988)))) (node (node (node (node (lf 286731) (lf 954848888547131420) (lf 286731) (lf 286731)) (node (lf 130304007577771) (lf 8412670160794827784246) (lf 130304007577771) (lf 130304007577771)) (node (lf 48934106603545) (lf 16845979722) (lf 48934106603545) (lf 48934106603545)) (node (lf 3547567) (lf 91270471270436) (lf 3547567) (lf 3547567))) (node (node (lf 95118293082253) (lf 426024) (lf 95118293082253) (lf 95118293082253)) (node (lf 9076626847213796245654) (lf 8486457149184428113996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1603338648727339044) (lf 138001461477438) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3424633) (lf 1071950177185366058) (lf 3424633) (lf 3424633))) (node (node (lf 10256777044239291965458) (lf 1117024657037197352) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 15369543813) (lf 123152416637018) (lf 15369543813) (lf 15369543813)) (node (lf 62129856913489) (lf 675614717875765256) (lf 62129856913489) (lf 62129856913489)) (lf 6040125464)) (node (node (lf 15235113123) (lf 112155286782004) (lf 15235113123) (lf 15235113123)) (node (lf 7449731143) (lf 1130507969470382092) (lf 7449731143) (lf 7449731143)) (node (lf 2007277) (lf 6051207677487115059220) (lf 2007277) (lf 2007277)) (lf 1026943867054456856))) (node (node (node (lf 1335443) (lf 9150539909450900865052) (lf 1335443) (lf 1335443)) (node (lf 4228243499) (lf 123157516910646) (lf 4228243499) (lf 4228243499)) (node (lf 1117015867454570708) (lf 1130511269615927332) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3391821) (lf 1507432) (lf 3391821) (lf 3391821))) (node (node (lf 1695889) (lf 126450682773544) (lf 1695889) (lf 1695889)) (node (lf 532533) (lf 1117004865827848268) (lf 532533) (lf 532533)) (node (lf 108203214755541699262988326) (lf 1130525565012131902) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 116557561364520) (lf 107764488405060) (lf 116557561364520) (lf 116557561364520))) (node (node (lf 1269787) (lf 7896026213243641315372) (lf 1269787) (lf 1269787)) (node (lf 8486466157489704943750) (lf 9150666047623862812768) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 679987) (lf 7969741112153366380552) (lf 679987) (lf 679987)) (lf 100059182432280)) (node (node (lf 125355869642884) (lf 1117004865827602484) (lf 125355869642884) (lf 125355869642884)) (node (lf 6107603027) (lf 134702523645972) (lf 6107603027) (lf 6107603027)) (node (lf 3326217) (lf 738671708118220820) (lf 3326217) (lf 3326217)) (lf 16107044888))) (node (node (node (lf 10000375941) (lf 125354795368476) (lf 10000375941) (lf 10000375941)) (node (lf 106114751766673) (lf 116555346772026) (lf 106114751766673) (lf 106114751766673)) (node (lf 12913148743045081579550) (lf 134701315129382) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3391835) (lf 828759099465662500) (lf 3391835) (lf 3391835))) (node (node (lf 11879456905) (lf 963886874261880872) (lf 11879456905) (lf 11879456905)) (node (lf 1581121) (lf 8855446078252865290324) (lf 1581121) (lf 1581121)) (node (lf 62129454243881) (lf 1130522267282505802) (lf 62129454243881) (lf 62129454243881)) (node (lf 9328869434) (lf 108858631127110) (lf 9328869434) (lf 9328869434))) (node (node (lf 121506572181645) (lf 7896125292435443646508) (lf 121506572181645) (lf 121506572181645)) (node (lf 99740291179273090748661770) (lf 1130485978969063432) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1728691) (lf 7969903241739952013320) (lf 1728691) (lf 1728691)) (lf 112155286781976)) (node (node (lf 57727112241189) (lf 737332) (lf 57727112241189) (lf 57727112241189)) (node (lf 117112149942421) (lf 1130507970141470742) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326231) (lf 7453367392674450538516) (lf 3326231) (lf 3326231)) (lf 7527046286976412385308))) (node (node (node (lf 79174032212100) (lf 1035922479140667432) (lf 79174032212100) (lf 79174032212100)) (node (lf 34638307680295) (lf 131948912394298) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101313240) (lf 1130525563669954602) (lf 15101313240) (lf 15101313240)) (node (lf 3408231) (lf 8781442903887011250214) (lf 3408231) (lf 3408231))) (node (node (lf 46731190542357) (lf 737320) (lf 46731190542357) (lf 46731190542357)) (node (lf 14161633475) (lf 1080981565830021206) (lf 14161633475) (lf 14161633475)) (node (lf 15906676909) (lf 6124949611188743929864) (lf 15906676909) (lf 15906676909)) (lf 774704900767711256)) (node (node (lf 12819095703) (lf 9150611975841031946284) (lf 12819095703) (lf 12819095703)) (node (lf 121509793800333) (lf 137997836746760) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577781943) (lf 130851279847436) (lf 16577781943) (lf 16577781943)) (lf 963886874261880856)) (node (node (lf 90068884478223274941366282) (lf 918834384642457654) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311441748119) (lf 1130512368456482842) (lf 119311441748119) (lf 119311441748119)) (node (lf 3522857) (lf 7305703369191469744150) (lf 3522857) (lf 3522857)) (lf 85769020932124)))) (node (node (node (node (lf 548899) (lf 10469457948) (lf 548899) (lf 548899)) (node (lf 130304007577741) (lf 116560447045686) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526963769429) (lf 2007144) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293509) (lf 118758262374436) (lf 3293509) (lf 3293509))) (node (node (lf 6346382602072256233604) (lf 963870381587218472) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 136352328261814) (lf 8855401037858544992332) (lf 136352328261814) (lf 136352328261814)) (node (lf 1099008066820260036) (lf 138002266783818) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3187075) (lf 101166881767472) (lf 3187075) (lf 3187075))) (node (node (lf 118209782210711) (lf 864785690750517292) (lf 118209782210711) (lf 118209782210711)) (node (lf 125908377182341) (lf 15435874394) (lf 125908377182341) (lf 125908377182341)) (node (lf 1657386792662138960) (lf 91268592222216) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 136347495235608)) (node (node (lf 29140078370853) (lf 126450682773556) (lf 29140078370853) (lf 29140078370853)) (node (lf 16040714443) (lf 137998105182220) (lf 16040714443) (lf 16040714443)) (node (lf 3187075) (lf 675621314945531924) (lf 3187075) (lf 3187075)) (lf 1117015860944044056))) (node (node (node (lf 1089541) (lf 8412679153700431380508) (lf 1089541) (lf 1089541)) (node (lf 7449600047) (lf 12214681654) (lf 7449600047) (lf 7449600047)) (node (lf 1558297154224275482) (lf 1103500666968145956) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244369) (lf 130855037943876) (lf 3244369) (lf 3244369))) (node (node (lf 1695879) (lf 475176) (lf 1695879) (lf 1695879)) (node (lf 434205) (lf 136353133035596) (lf 434205) (lf 434205)) (node (lf 135805726941383) (lf 1130512371275055172) (lf 135805726941383) (lf 135805726941383)) (node (lf 9328607284) (lf 972888582535184458) (lf 9328607284) (lf 9328607284))) (node (node (lf 85231410240267290920763402) (lf 954857684640153644) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14564237449) (lf 9150621013826612281444) (lf 14564237449) (lf 14564237449)) (node (lf 2007267) (lf 828755799051681800) (lf 2007267) (lf 2007267)) (lf 7113965592)) (node (node (lf 10847144907794660253730) (lf 1035944469373550644) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 14295916739) (lf 137998642053140) (lf 14295916739) (lf 14295916739)) (node (lf 3293453) (lf 6494001592850987663380) (lf 3293453) (lf 3293453)) (lf 819740897712603164))) (node (node (node (lf 13221666949) (lf 1080949679992946716) (lf 13221666949) (lf 13221666949)) (node (lf 105564995944592) (lf 1035945568885194810) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008928926440472734) (lf 134701315325990) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3318163) (lf 101166076461092) (lf 3318163) (lf 3318163))) (node (node (lf 1812127763) (lf 116555346772008) (lf 1812127763) (lf 1812127763)) (node (lf 12953567408) (lf 8855464092651374805076) (lf 12953567408) (lf 12953567408)) (node (lf 66527500738601) (lf 138003205521488) (lf 66527500738601) (lf 66527500738601)) (node (lf 112159514902604) (lf 1071967769371410506) (lf 112159514902604) (lf 112159514902604))) (node (node (lf 990878240020267148) (lf 8265096202707324796972) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 927853687049044106) (lf 1130493675550572552) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007253) (lf 999873891047030792) (lf 2007253) (lf 2007253)) (lf 123151745237016)) (node (node (lf 26940786647049) (lf 15033172020) (lf 26940786647049) (lf 26940786647049)) (node (lf 9003002018649834406084) (lf 1130525562327777302) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3244315) (lf 81370840432660) (lf 3244315) (lf 3244315)) (lf 8264916049926136627228))) (node (node (node (lf 614411) (lf 11543085096) (lf 614411) (lf 614411)) (node (lf 11437512784544503578646) (lf 16643981370) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7181475939) (lf 138001058758704) (lf 7181475939) (lf 7181475939)) (node (lf 3441003) (lf 7969903258232626429990) (lf 3441003) (lf 3441003))) (node (node (lf 117108525670533) (lf 1117015860944044072) (lf 117108525670533) (lf 117108525670533)) (node (lf 55531042021443) (lf 8855446079352376918102) (lf 55531042021443) (lf 55531042021443)) (node (lf 62129856929871) (lf 630578721601978376) (lf 62129856929871) (lf 62129856929871)) (lf 954848888546885656)) (node (node (lf 1335331) (lf 9150666019036560490540) (lf 1335331) (lf 1335331)) (node (lf 1062970472097464460) (lf 1130534357481406472) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1693419988264484952) (lf 828755799320117260) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 116555346771992)) (node (node (lf 11544125578) (lf 100062672142390) (lf 11544125578) (lf 11544125578)) (node (lf 135804250415255) (lf 137999044902938) (lf 135804250415255) (lf 135804250415255)) (node (lf 3178801) (lf 101165136936982) (lf 3178801) (lf 3178801)) (lf 7527091322972686172188)))) (node (node (node (node (lf 1335429) (lf 918820093004709916) (lf 1335429) (lf 1335429)) (node (lf 1062946280693907596) (lf 963870382929657910) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709622509781) (lf 1130494776941264932) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227975) (lf 12349390886) (lf 3227975) (lf 3227975))) (node (node (lf 7527046286980775231620) (lf 100062672109608) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228341803) (lf 13690945612) (lf 4228341803) (lf 4228341803)) (node (lf 1099008066820014244) (lf 138003608961118) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 85771235328024) (lf 972874282441506864) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 963870386419851398) (lf 1008900880973856812) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1468229558850871362) (lf 16643981402) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 132507124990128) (lf 9127657480) (lf 132507124990128) (lf 132507124990128)) (lf 918828887084204056)) (node (node (lf 55528894275589) (lf 475188) (lf 55528894275589) (lf 55528894275589)) (node (lf 1071978770998051014) (lf 1130485979774369812) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3318163) (lf 118757188632596) (lf 3318163) (lf 3318163)) (lf 1117018059967332376))) (node (node (node (lf 4630585349) (lf 85769021243420) (lf 4630585349) (lf 4630585349)) (node (lf 62126769446957) (lf 1116998268757737530) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101304989) (lf 1103475378334548006) (lf 15101304989) (lf 15101304989)) (node (lf 3424597) (lf 122060286967896) (lf 3424597) (lf 3424597))) (node (node (lf 1140957193) (lf 105560230330408) (lf 1140957193) (lf 1140957193)) (node (lf 96111964126363120197550110) (lf 8855401042256591503444) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1071983720075411622) (lf 134703462613062) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 425995) (lf 999917876880851032) (lf 425995) (lf 425995))) (node (node (lf 711654513434574986) (lf 94565114003500) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14497136776) (lf 9150666050922397696102) (lf 14497136776) (lf 14497136776)) (node (lf 2023651) (lf 792708308187611144) (lf 2023651) (lf 2023651)) (lf 918834384642424856)) (node (node (lf 127005875298467) (lf 14227767348) (lf 127005875298467) (lf 127005875298467)) (node (lf 963886882651390098) (lf 1130534358286712852) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3244303) (lf 6494019607249497178132) (lf 3244303) (lf 3244303)) (lf 1026906483658653724))) (node (node (node (lf 1368199) (lf 136349911810076) (lf 1368199) (lf 1368199)) (node (lf 1466419) (lf 131948912263226) (lf 1466419) (lf 1466419)) (node (lf 1843297) (lf 1130500274902138922) (lf 1843297) (lf 1843297)) (node (lf 3490145) (lf 999889283538616356) (lf 3490145) (lf 3490145))) (node (node (lf 14161191059) (lf 117653784674344) (lf 14161191059) (lf 14161191059)) (node (lf 5033730115) (lf 8855473099850629562452) (lf 5033730115) (lf 5033730115)) (node (lf 1630363545429098570) (lf 134706147213392) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 1117009264881107028) (lf 130849266532432) (lf 1117009264881107028) (lf 1117009264881107028))) (node (node (lf 4228112411) (lf 8412679162496524402732) (lf 4228112411) (lf 4228112411)) (node (lf 1679437) (lf 1103478674856214536) (lf 1679437) (lf 1679437)) (node (lf 8121147447) (lf 7453151215494289850380) (lf 8121147447) (lf 8121147447)) (lf 12885426200)) (node (node (lf 10920940892388331929636) (lf 1080990361923141684) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 9003002018649834291348) (lf 16845586458) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3309861) (lf 91269531746326) (lf 3309861) (lf 3309861)) (lf 94568469331996))) (node (node (node (lf 1663115) (lf 116553870114856) (lf 1663115) (lf 1663115)) (node (lf 105015777091735) (lf 12885639232) (lf 105015777091735) (lf 105015777091735)) (node (lf 15369789603) (lf 1130514568956166192) (lf 15369789603) (lf 15369789603)) (node (lf 3457393) (lf 91266445082662) (lf 3457393) (lf 3457393))) (node (node (lf 116558232961156) (lf 1117018059967332392) (lf 116558232961156) (lf 116558232961156)) (node (lf 14295802051) (lf 8855464093750886432854) (lf 14295802051) (lf 14295802051)) (node (lf 13503521126143398363182) (lf 6493920521460625080328) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 85769020735512)) (node (node (lf 11208532131) (lf 918834384642424884) (lf 11208532131) (lf 11208532131)) (node (lf 5436465227) (lf 16845471756) (lf 5436465227) (lf 5436465227)) (node (lf 136905775325369) (lf 792710507210866700) (lf 136905775325369) (lf 136905775325369)) (lf 1008923970718318616)) (node (node (lf 26941055131685) (lf 7896125297933001785398) (lf 26941055131685) (lf 26941055131685)) (node (lf 8191327264458147414166) (lf 16845684774) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3473717) (lf 82470352060438) (lf 3473717) (lf 3473717)) (lf 8264961085922410414108))))) (node (node (node (node (node (lf 286725) (lf 100066027552796) (lf 286725) (lf 286725)) (node (lf 26941055082509) (lf 9150503894947532996662) (lf 26941055082509) (lf 26941055082509)) (node (lf 1777753) (lf 16845881406) (lf 1777753) (lf 1777753)) (node (lf 3244351) (lf 118757591285786) (lf 3244351) (lf 3244351))) (node (node (lf 81000833945388945089052676) (lf 126450682724392) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015642742935) (lf 136352327729216) (lf 105015642742935) (lf 105015642742935)) (node (lf 57731139264549) (lf 134701986414640) (lf 57731139264549) (lf 57731139264549)) (node (lf 3252619) (lf 101166479114282) (lf 3252619) (lf 3252619))) (node (node (lf 47832447000599) (lf 15435874344) (lf 47832447000599) (lf 47832447000599)) (node (lf 15369609413) (lf 131955757547606) (lf 15369609413) (lf 15369609413)) (node (lf 131957436235982) (lf 6124994647185017716744) (lf 131957436235982) (lf 131957436235982)) (lf 3489988632)) (node (node (lf 12013854883) (lf 1035927976698888244) (lf 12013854883) (lf 12013854883)) (node (lf 6375989323) (lf 1103478675124649996) (lf 6375989323) (lf 6375989323)) (node (lf 136905573990584) (lf 101164465848332) (lf 136905573990584) (lf 136905573990584)) (lf 14362001432))) (node (node (node (lf 1204363) (lf 8486457122796149047324) (lf 1204363) (lf 1204363)) (node (lf 4228259887) (lf 8412724203990356328502) (lf 4228259887) (lf 4228259887)) (node (lf 15101272277) (lf 138001058660388) (lf 15101272277) (lf 15101272277)) (node (lf 3244363) (lf 12752191550) (lf 3244363) (lf 3244363))) (node (node (lf 9961593105864873607178) (lf 117653516009512) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 483381) (lf 9150611993433217990732) (lf 483381) (lf 483381)) (node (lf 61029808136231) (lf 1130514569895690302) (lf 61029808136231) (lf 61029808136231)) (node (lf 954848892238331932) (lf 104465953521726) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 48929945329673) (lf 11543150636) (lf 48929945329673) (lf 48929945329673)) (node (lf 14430101703) (lf 1035951066711900256) (lf 14430101703) (lf 14430101703)) (node (lf 974899) (lf 8781388844198808289288) (lf 974899) (lf 974899)) (lf 1035922479140667416)) (node (node (lf 94569074278532) (lf 954875276826345524) (lf 94569074278532) (lf 94569074278532)) (node (lf 12396716473473078771728) (lf 1130496974890811412) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3211529) (lf 6493992585651732906004) (lf 3211529) (lf 3211529)) (lf 136347495776280))) (node (node (node (lf 10000343173) (lf 8855446047466539712540) (lf 10000343173) (lf 10000343173)) (node (lf 91882494649641645491191824) (lf 112157300195386) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1826911) (lf 1130507971215212582) (lf 1826911) (lf 1826911)) (node (lf 3424599) (lf 7969741127546529169444) (lf 3424599) (lf 3424599))) (node (node (lf 5436219409) (lf 1035940071326973992) (lf 5436219409) (lf 5436219409)) (node (lf 12886466742) (lf 8412724220483030745172) (lf 12886466742) (lf 12886466742)) (node (lf 66527500755045) (lf 1130534361642156102) (lf 66527500755045) (lf 66527500755045)) (node (lf 112159514787898) (lf 1071964470836527172) (lf 112159514787898) (lf 112159514787898))) (node (node (lf 15944730714125) (lf 9150449846254446313516) (lf 15944730714125) (lf 15944730714125)) (node (lf 58829979639883) (lf 1103458883646619656) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056371) (lf 999900281473581064) (lf 2056371) (lf 2056371)) (lf 1035927976698888216)) (node (node (lf 1035927981061849222) (lf 1117010363385823284) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1531272257522401300) (lf 1130496975025029142) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3227927) (lf 972878684514615316) (lf 3227927) (lf 3227927)) (lf 10469310492))) (node (node (node (lf 1188963496839159812) (lf 963864884028997672) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 3557072917) (lf 126450951569466) (lf 3557072917) (lf 3557072917)) (node (lf 123710025212121) (lf 1130514568553513002) (lf 123710025212121) (lf 123710025212121)) (node (lf 3506533) (lf 828759099599880230) (lf 3506533) (lf 3506533))) (node (node (lf 7748434236364146507923) (lf 7114276904) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15235326147) (lf 9150666041026793046100) (lf 15235326147) (lf 15235326147)) (node (lf 16175177933) (lf 134706147213416) (lf 16175177933) (lf 16175177933)) (lf 15435874315)) (node (node (lf 10671579287) (lf 8412724198492798189612) (lf 10671579287) (lf 10671579287)) (node (lf 1495239061920104516) (lf 1130512367248523272) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16712130775) (lf 90169349013516) (lf 16712130775) (lf 16712130775)) (lf 1080976068271767576)) (node (node (lf 58827831877675) (lf 1117024657037197364) (lf 58827831877675) (lf 58827831877675)) (node (lf 52232641372183) (lf 138001058578458) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326247) (lf 7969732112650693017622) (lf 3326247) (lf 3326247)) (lf 1008892084880834588)))) (node (node (node (node (lf 548875) (lf 85767947239452) (lf 548875) (lf 548875)) (node (lf 95119232770189) (lf 8486457137089800208438) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526963769431) (lf 2056272) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178821) (lf 96768029491236) (lf 3178821) (lf 3178821))) (node (node (lf 112710479126669) (lf 100059450884136) (lf 112710479126669) (lf 112710479126669)) (node (lf 9076653868811560468630) (lf 954875278302806092) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1603336999258325028) (lf 134703329247300) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3449251) (lf 882806693846089776) (lf 3449251) (lf 3449251))) (node (node (lf 100615985488019) (lf 16107044904) (lf 100615985488019) (lf 100615985488019)) (node (lf 125908377247941) (lf 15301640282) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129856913457) (lf 84671522357256) (lf 62129856913457) (lf 62129856913457)) (lf 125351036780568)) (node (node (lf 8338730055520019054755) (lf 116553870164020) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449862223) (lf 1130511268005314572) (lf 7449862223) (lf 7449862223)) (node (lf 2007261) (lf 6124994653782087483412) (lf 2007261) (lf 2007261)) (lf 1035951066443415576))) (node (node (node (lf 1597587) (lf 116558702215196) (lf 1597587) (lf 1597587)) (node (lf 7449468971) (lf 125356540198966) (lf 7449468971) (lf 7449468971)) (node (lf 52232909840411) (lf 1130512369127571492) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457357) (lf 15973417070) (lf 3457357) (lf 3457357))) (node (node (lf 1302667) (lf 7114014760) (lf 1302667) (lf 1302667)) (node (lf 532525) (lf 13691076684) (lf 532525) (lf 532525)) (node (lf 131407143526599) (lf 134702925938750) (lf 131407143526599) (lf 131407143526599)) (node (lf 126450682626059) (lf 108864000032838) (lf 126450682626059) (lf 126450682626059))) (node (node (lf 50029725442067) (lf 8412535047308448284716) (lf 50029725442067) (lf 50029725442067)) (node (lf 14564253893) (lf 131956428636256) (lf 14564253893) (lf 14564253893)) (node (lf 1666396739890462770) (lf 8191102041038283653128) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 3892740120)) (node (node (lf 1368103) (lf 13690830900) (lf 1368103) (lf 1368103)) (node (lf 5704933395) (lf 1130507970007253012) (lf 5704933395) (lf 5704933395)) (node (lf 3178765) (lf 7969732111551181389844) (lf 3178765) (lf 3178765)) (lf 16643981336))) (node (node (node (lf 11074117765) (lf 1035913683316555804) (lf 11074117765) (lf 11074117765)) (node (lf 132504104607917) (lf 1080980466318344250) (lf 132504104607917) (lf 132504104607917)) (node (lf 123710025162959) (lf 137999850012710) (lf 123710025162959) (lf 123710025162959)) (node (lf 3440987) (lf 7969786163542802956324) (lf 3440987) (lf 3440987))) (node (node (lf 96766755176584) (lf 1008922871206674472) (lf 96766755176584) (lf 96766755176584)) (node (lf 4362592305) (lf 9150593983432754987092) (lf 4362592305) (lf 4362592305)) (node (lf 66527500754985) (lf 1130525565817438282) (lf 66527500754985) (lf 66527500754985)) (node (lf 9329000506) (lf 1071965570347958342) (lf 9329000506) (lf 9329000506))) (node (node (lf 86321998758028) (lf 9150503889449974857772) (lf 86321998758028) (lf 86321998758028)) (node (lf 99740291233317385855918090) (lf 1130488177992351752) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9224480056518695862450) (lf 972852292208951304) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 116553870163992)) (node (node (lf 26940786663433) (lf 1026943867054456884) (lf 26940786663433) (lf 26940786663433)) (node (lf 121510599237781) (lf 1130512368188047382) (lf 121510599237781) (lf 121510599237781)) (node (lf 3522841) (lf 882786896194338836) (lf 3522841) (lf 3522841)) (lf 7822194192156302082076))) (node (node (node (lf 106507) (lf 94565113888808) (lf 106507) (lf 106507)) (node (lf 34638307581975) (lf 868410) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101296856) (lf 134701583761450) (lf 15101296856) (lf 15101296856)) (node (lf 3457383) (lf 101166210678822) (lf 3457383) (lf 3457383))) (node (node (lf 46732801155093) (lf 1026943867054456872) (lf 46732801155093) (lf 46732801155093)) (node (lf 15235375299) (lf 14362034262) (lf 15235375299) (lf 15235375299)) (node (lf 15906480301) (lf 6493884492663606050824) (lf 15906480301) (lf 15906480301)) (lf 85765396856856)) (node (node (lf 14966579351) (lf 125355869110316) (lf 14966579351) (lf 14966579351)) (node (lf 1062970472097464516) (lf 1130525561388253192) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16577650871) (lf 738667311682322444) (lf 16577650871) (lf 16577650871)) (lf 1008922871206674456)) (node (node (lf 90068884532267570048622602) (lf 963870381587251254) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 122610110881991) (lf 1130514567479771162) (lf 122610110881991) (lf 122610110881991)) (node (lf 3195179) (lf 7969786155846221561878) (lf 3195179) (lf 3195179)) (lf 1080949679992504348)))) (node (node (node (node (lf 9518817198302440800260) (lf 864776897476165660) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 130303739076749) (lf 963870381855916086) (lf 130303739076749) (lf 130303739076749)) (node (lf 53332287332377) (lf 2056296) (lf 53332287332377) (lf 53332287332377)) (node (lf 3342661) (lf 122056797306916) (lf 3342661) (lf 3342661))) (node (node (lf 7526974222789667537028) (lf 1008906378532012072) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16644513974) (lf 117661435084876) (lf 16644513974) (lf 16644513974)) (node (lf 1099008066820260004) (lf 16443179088) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3219847) (lf 1071957878195994672) (lf 3219847) (lf 3219847))) (node (node (lf 819742003734659206) (lf 918828887084269612) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8412670172895966150788) (lf 131948912394330) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1657386792662138928) (lf 12349145096) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 327704)) (node (node (lf 55528357437477) (lf 7114014772) (lf 55528357437477) (lf 55528357437477)) (node (lf 14966972615) (lf 1130525561656688652) (lf 14966972615) (lf 14966972615)) (node (lf 3195139) (lf 90169885884436) (lf 3195139) (lf 3195139)) (lf 15033171992))) (node (node (node (lf 872488965) (lf 8486466129995403804700) (lf 872488965) (lf 872488965)) (node (lf 1450033) (lf 131953610063926) (lf 1450033) (lf 1450033)) (node (lf 1558295504352788506) (lf 1130525563267301412) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3342673) (lf 118760812511306) (lf 3342673) (lf 3342673))) (node (node (lf 1695903) (lf 918839882200645672) (lf 1695903) (lf 1695903)) (node (lf 368669) (lf 8265105231896812109908) (lf 368669) (lf 368669)) (node (lf 131407143297191) (lf 134703328591940) (lf 131407143297191) (lf 131407143297191)) (node (lf 112159514787892) (lf 111063023288394) (lf 112159514787892) (lf 112159514787892))) (node (node (lf 85232590831888008332066826) (lf 94564040261676) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14497136836) (lf 9150666049822886068324) (lf 14497136836) (lf 14497136836)) (node (lf 2007251) (lf 828759097586614280) (lf 2007251) (lf 2007251)) (lf 131948911951896)) (node (node (lf 10847144912192706764834) (lf 116555346772020) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 14295916691) (lf 1130525562193559572) (lf 14295916691) (lf 14295916691)) (node (lf 3326221) (lf 7969741118750436147220) (lf 3326221) (lf 3326221)) (lf 954848888546983964))) (node (node (node (lf 13221798021) (lf 10469851164) (lf 13221798021) (lf 13221798021)) (node (lf 131954281685164) (lf 14362001466) (lf 131954281685164) (lf 131954281685164)) (node (lf 123160269340830) (lf 137999850209318) (lf 123160269340830) (lf 123160269340830)) (node (lf 3375457) (lf 7969849213937586257956) (lf 3375457) (lf 3375457))) (node (node (lf 10134659219) (lf 1080980466318344232) (lf 10134659219) (lf 10134659219)) (node (lf 12953518256) (lf 9150611997831264501844) (lf 12953518256) (lf 12953518256)) (node (lf 66528037642281) (lf 138003608223824) (lf 66528037642281) (lf 66528037642281)) (node (lf 1117004867103031372) (lf 118754235842640) (lf 1117004867103031372) (lf 1117004867103031372))) (node (node (lf 120956816359564) (lf 8412670155297269645356) (lf 120956816359564) (lf 120956816359564)) (node (lf 113263389532298) (lf 1103473177297993736) (lf 113263389532298) (lf 113263389532298)) (node (lf 2023543) (lf 1071931485487693832) (lf 2023543) (lf 2023543)) (lf 7114014744)) (node (node (lf 57727649128485) (lf 1080989262411497524) (lf 57727649128485) (lf 57727649128485)) (node (lf 9003002018649834406036) (lf 134700241584150) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3277083) (lf 972858890352525332) (lf 3277083) (lf 3277083)) (lf 8412490002516081475612))) (node (node (node (lf 1155211) (lf 100059182432296) (lf 1155211) (lf 1155211)) (node (lf 11437512780695877238806) (lf 112163071557696) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 7181492323) (lf 1130507971886301232) (lf 7181492323) (lf 7181492323)) (node (lf 3457387) (lf 909818391173873702) (lf 3457387) (lf 3457387))) (node (node (lf 85771907383428) (lf 15033172008) (lf 85771907383428) (lf 85771907383428)) (node (lf 55531042086981) (lf 9150593984532266614870) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129856897103) (lf 81372987424776) (lf 62129856897103) (lf 62129856897103)) (lf 963856087935844376)) (node (node (lf 2617548835) (lf 131952938975276) (lf 2617548835) (lf 2617548835)) (node (lf 8707854107422429315212) (lf 1130484879725854732) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 206716307161192) (lf 7453250294686092181516) (lf 206716307161192) (lf 206716307161192)) (lf 1080980466318344216)) (node (node (lf 94569476931722) (lf 12214288438) (lf 94569476931722) (lf 94569476931722)) (node (lf 118211661586583) (lf 1130534358689366042) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244337) (lf 7453367393773962166294) (lf 3244337) (lf 3244337)) (lf 7822239228152575868956)))) (node (node (node (node (lf 1597573) (lf 112160655638556) (lf 1597573) (lf 1597573)) (node (lf 1062944631225090188) (lf 8855401025763917086774) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14564384981) (lf 1130496975964553252) (lf 14564384981) (lf 14564384981)) (node (lf 3260743) (lf 118758396592166) (lf 3260743) (lf 3260743))) (node (node (lf 253969) (lf 1080963973643681832) (lf 253969) (lf 253969)) (node (lf 4228341787) (lf 8486511192379956658252) (lf 4228341787) (lf 4228341787)) (node (lf 1892455) (lf 16443179112) (lf 1892455) (lf 1892455)) (node (lf 9328558104) (lf 8191327243009885143088) (lf 9328558104) (lf 9328558104))) (node (node (lf 7896026205551422750854) (lf 1026915279751774252) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1468229559387799623) (lf 8486529217773582450784) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 16175186096) (lf 6125057697579801018376) (lf 16175186096) (lf 16175186096)) (lf 954857684640038936)) (node (node (lf 88253503491431971867082756) (lf 1026926274868150324) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 62128917192781) (lf 16845537300) (lf 62128917192781) (lf 62128917192781)) (node (lf 3350935) (lf 122055723565076) (lf 3350935) (lf 3350935)) (lf 15301640216))) (node (node (node (lf 1409392645) (lf 1080949679992815644) (lf 1409392645) (lf 1409392645)) (node (lf 62126769446953) (lf 12885426234) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832804045) (lf 1130496976098770982) (lf 14832804045) (lf 14832804045)) (node (lf 3473749) (lf 14496366680) (lf 3473749) (lf 3473749))) (node (node (lf 3288473613) (lf 1080969471201902632) (lf 3288473613) (lf 3288473613)) (node (lf 11732417495893935505438) (lf 9150548947436481200212) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1108012517094375590) (lf 138001997496390) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 100064886734902) (lf 118759604682840) (lf 100064886734902) (lf 100064886734902))) (node (node (lf 86871888846986) (lf 1080958476085575724) (lf 86871888846986) (lf 86871888846986)) (node (lf 14497120392) (lf 136354877866086) (lf 14497120392) (lf 14497120392)) (node (lf 2023635) (lf 891813890416492552) (lf 2023635) (lf 2023635)) (lf 954863182198259736)) (node (node (lf 100066766635142) (lf 1008923970718318644) (lf 100066766635142) (lf 100066766635142)) (node (lf 48933972254741) (lf 1130488178931875862) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260687) (lf 7969786154746709934100) (lf 3260687) (lf 3260687)) (lf 1035913683047612444))) (node (node (node (lf 1630343) (lf 94561490010152) (lf 1630343) (lf 1630343)) (node (lf 3691421747) (lf 737338) (lf 3691421747) (lf 3691421747)) (node (lf 53332690018385) (lf 138001058709546) (lf 53332690018385) (lf 53332690018385)) (node (lf 3514795) (lf 90166933454884) (lf 3514795) (lf 3514795))) (node (node (lf 10403111059) (lf 1008923970718318632) (lf 10403111059) (lf 10403111059)) (node (lf 5033746499) (lf 9150621005030519259220) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545429098538) (lf 138004682096720) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 1117009265149542484) (lf 999917871512141912) (lf 1117009265149542484) (lf 1117009265149542484))) (node (node (lf 6375596059) (lf 8486466138791496826924) (lf 6375596059) (lf 6375596059)) (node (lf 44535388921925) (lf 1130500272620437512) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798679) (lf 666609716033650700) (lf 7986798679) (lf 7986798679)) (lf 954875276826345496)) (node (node (lf 10920940888539839889416) (lf 1117019159478976564) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1761367) (lf 1130493676758532122) (lf 1761367) (lf 1761367)) (node (lf 3162407) (lf 12349259798) (lf 3162407) (lf 3162407)) (lf 819740897712701468))) (node (node (node (lf 1155085) (lf 117653515960360) (lf 1155085) (lf 1155085)) (node (lf 101717107859607) (lf 1008911876761583680) (lf 101717107859607) (lf 101717107859607)) (node (lf 15504007363) (lf 134701986218032) (lf 15504007363) (lf 15504007363)) (node (lf 3482023) (lf 1071947978161913894) (lf 3482023) (lf 3482023))) (node (node (lf 116558702747780) (lf 15301640232) (lf 116558702747780) (lf 116558702747780)) (node (lf 15369543875) (lf 125358687682646) (lf 15369543875) (lf 15369543875)) (node (lf 132507192058063) (lf 828743704423596040) (lf 132507192058063) (lf 132507192058063)) (lf 1080949679992307736)) (node (node (lf 11476967587) (lf 954863182198259764) (lf 11476967587) (lf 11476967587)) (node (lf 5436465223) (lf 1103472078054785036) (lf 5436465223) (lf 5436465223)) (node (lf 136905708437720) (lf 882806691430170636) (lf 136905708437720) (lf 136905708437720)) (lf 1026938369496236056)) (node (node (lf 3288703019) (lf 8265060179407863906358) (lf 3288703019) (lf 3288703019)) (node (lf 9076798002144061571222) (lf 16845717546) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3506485) (lf 972859989864153110) (lf 3506485) (lf 3506485)) (lf 8412535038512355262492))))) (node (node (node (node (node (lf 548869) (lf 864776894657544220) (lf 548869) (lf 548869)) (node (lf 97318390292645) (lf 112162400469046) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332287348821) (lf 16845930564) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277119) (lf 972878684917268506) (lf 3277119) (lf 3277119))) (node (node (lf 81000834017446539126980612) (lf 131948911951912) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9076653869361651925158) (lf 8265096220299510841420) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 57731139018789) (lf 138000521297968) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375481) (lf 1071957877793341482) (lf 3375481) (lf 3375481))) (node (node (lf 10256632915856673923090) (lf 136347495776296) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 15369674949) (lf 136353804124246) (lf 15369674949) (lf 15369674949)) (node (lf 16040902862) (lf 6493929528659879837704) (lf 16040902862) (lf 16040902862)) (lf 116553870016536)) (node (node (lf 15235080355) (lf 1080963973643681844) (lf 15235080355) (lf 15235080355)) (node (lf 7449731147) (lf 1130500272888872972) (lf 7449731147) (lf 7449731147)) (node (lf 2056429) (lf 1071933684510949388) (lf 2056429) (lf 2056429)) (lf 136347495645208))) (node (node (node (lf 1335435) (lf 954848890023739420) (lf 1335435) (lf 1335435)) (node (lf 7449485359) (lf 8486511180285328752694) (lf 7449485359) (lf 7449485359)) (node (lf 16711885013) (lf 1130507971080994852) (lf 16711885013) (lf 16711885013)) (node (lf 3260747) (lf 13557497930) (lf 3260747) (lf 3260747))) (node (node (lf 1187979) (lf 6040272936) (lf 1187979) (lf 1187979)) (node (lf 483373) (lf 8855473095452583051340) (lf 483373) (lf 483373)) (node (lf 108203214782563847118798918) (lf 138001460625470) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 85771235835932) (lf 909834889216999492) (lf 85771235835932) (lf 85771235835932))) (node (node (lf 1261056275853262868) (lf 819749694074175532) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 15503843527) (lf 126458870415456) (lf 15503843527) (lf 15503843527)) (node (lf 811091) (lf 6494001586253917896712) (lf 811091) (lf 811091)) (lf 1116987273641295896)) (node (node (lf 125355869642914) (lf 963882476215304244) (lf 125355869642914) (lf 125355869642914)) (node (lf 1728595) (lf 1103478675661520916) (lf 1728595) (lf 1728595)) (node (lf 3227913) (lf 828752501322055700) (lf 3227913) (lf 3227913)) (lf 868376))) (node (node (node (lf 11074084997) (lf 123155772080156) (lf 11074084997) (lf 11074084997)) (node (lf 91882494649641645491159056) (lf 13690830906) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 53332690034775) (lf 1130512369261789222) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490135) (lf 747687705076613156) (lf 3490135) (lf 3490135))) (node (node (lf 9731940489) (lf 1117004865827602472) (lf 9731940489) (lf 9731940489)) (node (lf 12886466718) (lf 8486511196778003169364) (lf 12886466718) (lf 12886466718)) (node (lf 57731273498665) (lf 134703731048522) (lf 57731273498665) (lf 57731273498665)) (node (lf 116557561364538) (lf 909835983359918150) (lf 116557561364538) (lf 116557561364538))) (node (node (lf 1946378253) (lf 105564659515436) (lf 1946378253) (lf 1946378253)) (node (lf 58829979607107) (lf 1130480481410842632) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859795) (lf 101164197412872) (lf 1859795) (lf 1859795)) (lf 1080963973643681816)) (node (node (lf 26940786663461) (lf 14362001460) (lf 26940786663461) (lf 26940786663461)) (node (lf 119311307530437) (lf 1130500273559961622) (lf 119311307530437) (lf 119311307530437)) (node (lf 3277079) (lf 999900282278887444) (lf 3277079) (lf 3277079)) (lf 774704901304713244))) (node (node (node (lf 1188972292932182020) (lf 1008900880973791272) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 1387137825643986964) (lf 1080990361923141690) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709958095064) (lf 138000118448170) (lf 123709958095064) (lf 123709958095064)) (node (lf 3539301) (lf 8191147093527231856678) (lf 3539301) (lf 3539301))) (node (node (lf 1220629) (lf 131948912263208) (lf 1220629) (lf 1220629)) (node (lf 13624729795) (lf 131955623329876) (lf 13624729795) (lf 13624729795)) (node (lf 16175177901) (lf 138004682096744) (lf 16175177901) (lf 16175177901)) (lf 136348770959466)) (node (node (lf 12819095707) (lf 9150593961442522431532) (lf 12819095707) (lf 12819095707)) (node (lf 1495237412451287052) (lf 1130514566271811592) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16712130743) (lf 91268860657676) (lf 16712130743) (lf 16712130743)) (lf 1117004865827602456)) (node (node (lf 58827831894059) (lf 16107044916) (lf 58827831894059) (lf 58827831894059)) (node (lf 103367511432038939215151174) (lf 1130507970409906202) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3375401) (lf 738672809240461334) (lf 3375401) (lf 3375401)) (lf 1026906483658752028)))) (node (node (node (node (lf 286739) (lf 85769020981276) (lf 286739) (lf 286739)) (node (lf 97318390243469) (lf 954863183674900534) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287348761) (lf 16846094424) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195205) (lf 12349374500) (lf 3195205) (lf 3195205))) (node (node (lf 112711552835717) (lf 918834384642424872) (lf 112711552835717) (lf 112711552835717)) (node (lf 136902151184567) (lf 8855392030659290234956) (lf 136902151184567) (lf 136902151184567)) (node (lf 1603338648727093284) (lf 134703463465030) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3473785) (lf 909828291610361904) (lf 3473785) (lf 3473785))) (node (node (lf 118208171532435) (lf 16643981352) (lf 118208171532435) (lf 118208171532435)) (node (lf 117111747289221) (lf 126450951569498) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856716849) (lf 828747002958528520) (lf 62129856716849) (lf 62129856716849)) (lf 126450682626072)) (node (node (lf 1351717) (lf 117653516009524) (lf 1351717) (lf 1351717)) (node (lf 13893198023) (lf 1130512367516958732) (lf 13893198023) (lf 13893198023)) (node (lf 1941725) (lf 828744804740546580) (lf 1941725) (lf 1941725)) (lf 123152416636952))) (node (node (node (lf 1597603) (lf 963856088204754972) (lf 1597603) (lf 1597603)) (node (lf 4228243495) (lf 8855473083357955145782) (lf 4228243495) (lf 4228243495)) (node (lf 50033349713947) (lf 1130514568150859812) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178833) (lf 118760409858116) (lf 3178833) (lf 3178833))) (node (node (lf 1695883) (lf 131948912001064) (lf 1695883) (lf 1695883)) (node (lf 532509) (lf 9150666036628746534988) (lf 532509) (lf 532509)) (node (lf 131407143526567) (lf 138001460822078) (lf 131407143526567) (lf 131407143526567)) (node (lf 94567328546860) (lf 1071965575314260038) (lf 94567328546860) (lf 94567328546860))) (node (node (lf 50031738724379) (lf 100067101294636) (lf 50031738724379) (lf 50031738724379)) (node (lf 13356277897) (lf 136354475212896) (lf 13356277897) (lf 13356277897)) (node (lf 2023669) (lf 747672311913824264) (lf 2023669) (lf 2023669)) (lf 125351036878872)) (node (node (lf 56628540153895) (lf 963886874261880884) (lf 56628540153895) (lf 56628540153895)) (node (lf 6107619411) (lf 1130512368053829652) (lf 6107619411) (lf 6107619411)) (node (lf 3195149) (lf 8191093040436098662420) (lf 3195149) (lf 3195149)) (lf 774704900767809564))) (node (node (node (lf 13221601413) (lf 8855473069064303984668) (lf 13221601413) (lf 13221601413)) (node (lf 132503030833297) (lf 14227767354) (lf 132503030833297) (lf 132503030833297)) (node (lf 123710025162911) (lf 1130522264866586662) (lf 123710025162911) (lf 123710025162911)) (node (lf 3473755) (lf 792723701350400036) (lf 3473755) (lf 3473755))) (node (node (lf 1204243) (lf 1026937269984591912) (lf 1204243) (lf 1204243)) (node (lf 106115691389105) (lf 123159530176596) (lf 106115691389105) (lf 106115691389105)) (node (lf 66528037642341) (lf 134703731245130) (lf 66528037642341) (lf 66528037642341)) (node (lf 1105978) (lf 1071965570348154950) (lf 1105978) (lf 1105978))) (node (node (lf 120956816408724) (lf 112161729380396) (lf 120956816408724) (lf 120956816408724)) (node (lf 99740291233317385788735498) (lf 16845438984) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2040053) (lf 8191327221019652587528) (lf 2040053) (lf 2040053)) (lf 117653516009496)) (node (node (lf 57727649128487) (lf 1035951066443415604) (lf 57727649128487) (lf 57727649128487)) (node (lf 119311307415701) (lf 1130514567211335702) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162395) (lf 891794097059708948) (lf 3162395) (lf 3162395)) (lf 7895981168451274506268))) (node (node (node (lf 221195) (lf 1080958476085461032) (lf 221195) (lf 221195)) (node (lf 65425170161703) (lf 1117024657037197370) (lf 65425170161703) (lf 65425170161703)) (node (lf 1859683) (lf 1130534359763107882) (lf 1859683) (lf 1859683)) (node (lf 3342697) (lf 1071957877524906022) (lf 3342697) (lf 3342697))) (node (node (lf 46732801187861) (lf 1035951066443415592) (lf 46732801187861) (lf 46732801187861)) (node (lf 8338874188302428700867) (lf 8412724221582542372950) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1957999) (lf 828739306377019400) (lf 1957999) (lf 1957999)) (lf 819740897712504856)) (node (node (lf 14966841503) (lf 126455380754476) (lf 14966841503) (lf 14966841503)) (node (lf 990904631520952460) (lf 134699302060040) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1117028512710705334) (lf 6494001588452941152268) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 1026937269984591896)) (node (node (lf 90068884532267569981440010) (lf 100061598400566) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 122610110881943) (lf 137999044706330) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260715) (lf 8191147084731138834454) (lf 3260715) (lf 3260715)) (lf 1116978477548339228)))) (node (node (node (node (lf 1138821) (lf 7822338307344378200092) (lf 1138821) (lf 1138821)) (node (lf 792728653582860428) (lf 8265105215404137693238) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526426865689) (lf 16846274670) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162439) (lf 11006705700) (lf 3162439) (lf 3162439))) (node (node (lf 7527046280383705464964) (lf 1026920777309929512) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 136352328261814) (lf 1035940071327088716) (lf 136352328261814) (lf 136352328261814)) (node (lf 1099004218327990436) (lf 16845832272) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3416479) (lf 8191246178216592326704) (lf 3416479) (lf 3416479))) (node (node (lf 963857191810515078) (lf 954857684640104492) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1630279) (lf 868442) (lf 1630279) (lf 1630279)) (node (lf 1657386792259289136) (lf 118756383326216) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 94561490010136)) (node (node (lf 55528894308389) (lf 131948912001076) (lf 55528894308389) (lf 55528894308389)) (node (lf 16040714439) (lf 134699570495500) (lf 16040714439) (lf 16040714439)) (node (lf 3252619) (lf 91269397528596) (lf 3252619) (lf 3252619)) (lf 1035953265466703896))) (node (node (node (lf 1409359877) (lf 8855401011470265925660) (lf 1409359877) (lf 1409359877)) (node (lf 35737416605737) (lf 136351656640566) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101305045) (lf 134701181108260) (lf 15101305045) (lf 15101305045)) (node (lf 3375445) (lf 14496235600) (lf 3375445) (lf 3375445))) (node (node (lf 927828394321723526) (lf 1008911876090232872) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 1564735) (lf 8412679184486756958292) (lf 1564735) (lf 1564735)) (node (lf 1108016365720846534) (lf 1130534361507938372) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 116557561364532) (lf 118759604551760) (lf 116557561364532) (lf 116557561364532))) (node (node (lf 85232590957989897477251082) (lf 1008900880973905964) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 118760544960648) (lf 136354743648356) (lf 118760544960648) (lf 118760544960648)) (node (lf 2007219) (lf 7969786148149640167432) (lf 2007219) (lf 2007219)) (lf 136347495333912)) (node (node (lf 10847144912193109426215) (lf 1080980466318344244) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 14430134467) (lf 134700107366420) (lf 14430134467) (lf 14430134467)) (node (lf 3162383) (lf 8191102047635353419796) (lf 3162383) (lf 3162383)) (lf 963856087935942684))) (node (node (node (lf 1122439) (lf 9150666010240467468316) (lf 1122439) (lf 1122439)) (node (lf 131953275011216) (lf 126450683035706) (lf 131953275011216) (lf 131953275011216)) (node (lf 123160269275294) (lf 1130534359494672422) (lf 123160269275294) (lf 123160269275294)) (node (lf 3408225) (lf 882795693897973796) (lf 3408225) (lf 3408225))) (node (node (lf 10403094675) (lf 1117009263874179112) (lf 10403094675) (lf 10403094675)) (node (lf 1597507) (lf 125358553464916) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860028456) (lf 16442523728) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 1026937272333533268) (lf 1071975465952673872) (lf 1026937272333533268) (lf 1026937272333533268))) (node (node (lf 1302559) (lf 9150539918246993887276) (lf 1302559) (lf 1302559)) (node (lf 112163810721930) (lf 1130494775062216712) (lf 112163810721930) (lf 112163810721930)) (node (lf 8121147495) (lf 81373255860236) (lf 8121147495) (lf 8121147495)) (lf 131948912001048)) (node (node (lf 57727112224777) (lf 1117018059967332404) (lf 57727112224777) (lf 57727112224777)) (node (lf 9002984002601856041108) (lf 137998776467478) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293467) (lf 1071938082557460500) (lf 3293467) (lf 3293467)) (lf 8855211860285916020764))) (node (node (node (lf 1269899) (lf 3892740136) (lf 1269899) (lf 1269899)) (node (lf 101717107957911) (lf 8855392024062220468288) (lf 101717107957911) (lf 101717107957911)) (node (lf 15504023779) (lf 1103489672657010736) (lf 15504023779) (lf 15504023779)) (node (lf 3285391) (lf 8781559997477323096102) (lf 3285391) (lf 3285391))) (node (node (lf 954848892909928580) (lf 1035953265466703912) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11953868503918561476612) (lf 123159664394326) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 61030076833871) (lf 6051198663690790535176) (lf 61030076833871) (lf 61030076833871)) (lf 1026906483658555416)) (node (node (lf 2885984291) (lf 136350985551916) (lf 2885984291) (lf 2885984291)) (node (lf 1062970472097415308) (lf 1130485979237498892) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 206716307161176) (lf 828759097855049740) (lf 206716307161176) (lf 206716307161176)) (lf 1117009263874179096)) (node (node (lf 11476942986) (lf 864791191127326774) (lf 11476942986) (lf 11476942986)) (node (lf 122609976533143) (lf 16443015204) (lf 122609976533143) (lf 122609976533143)) (node (lf 3309873) (lf 882787995705966614) (lf 3309873) (lf 3309873)) (lf 7896026204447548293148)))) (node (node (node (node (lf 1204359) (lf 7896161312436369653788) (lf 1204359) (lf 1204359)) (node (lf 1062946280693858444) (lf 117659958689846) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 136903762043093) (lf 1103478676735262756) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293511) (lf 122056931524646) (lf 3293511) (lf 3293511))) (node (node (lf 385055) (lf 12214255656) (lf 385055) (lf 385055)) (node (lf 3959775259) (lf 123158993305676) (lf 3959775259) (lf 3959775259)) (node (lf 61029942616135) (lf 16845832296) (lf 61029942616135) (lf 61029942616135)) (node (lf 116557561364504) (lf 972874283515314224) (lf 116557561364504) (lf 116557561364504))) (node (node (lf 13745439023113) (lf 1035922479140732972) (lf 13745439023113) (lf 13745439023113)) (node (lf 12027736550504854511682) (lf 8855464099248444571744) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175169712) (lf 6493992579054663139336) (lf 16175169712) (lf 16175169712)) (lf 963864884028997656)) (node (node (lf 88255274378863047984037892) (lf 105560230330420) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12396644407632502292496) (lf 1103472078591655956) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3482023) (lf 9932963860) (lf 3482023) (lf 3482023)) (lf 1080990361923141656))) (node (node (node (lf 2483134469) (lf 10469720092) (lf 2483134469) (lf 2483134469)) (node (lf 62125695639569) (lf 954875276826345530) (lf 62125695639569) (lf 62125695639569)) (node (lf 14832803997) (lf 1103478676869480486) (lf 14832803997) (lf 14832803997)) (node (lf 3490133) (lf 14899019870) (lf 3490133) (lf 3490133))) (node (node (lf 5435957261) (lf 1116998268757737512) (lf 5435957261) (lf 5435957261)) (node (lf 11732417495893667069982) (lf 117661971955796) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1108016365720617126) (lf 1130525565549002822) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 918834388870463542) (lf 122058139566174) (lf 918834388870463542) (lf 918834388870463542))) (node (node (lf 85772310036618) (lf 1116987273641410604) (lf 85772310036618) (lf 85772310036618)) (node (lf 1663051) (lf 1117024657037197418) (lf 1663051) (lf 1663051)) (node (lf 2023603) (lf 909828288926007304) (lf 2023603) (lf 2023603)) (lf 963870381587218456)) (node (node (lf 126455045701766) (lf 1026938369496236084) (lf 126455045701766) (lf 126455045701766)) (node (lf 1531272257522516036) (lf 16845553686) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293455) (lf 792714905257377812) (lf 3293455) (lf 3293455)) (lf 85769020833820))) (node (node (node (lf 1122313) (lf 819749693805658152) (lf 1122313) (lf 1122313)) (node (lf 3959873587) (lf 15033172026) (lf 3959873587) (lf 3959873587)) (node (lf 1585320401457315920) (lf 1130507971483648042) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375461) (lf 8191327236412815376420) (lf 3375461) (lf 3375461))) (node (node (lf 12013723795) (lf 1026938369496236072) (lf 12013723795) (lf 12013723795)) (node (lf 13356277955) (lf 126458065109076) (lf 13356277955) (lf 13356277955)) (node (lf 1630363545428901930) (lf 1130534362850115672) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 117656804606038) (lf 1071975465952804952) (lf 117656804606038) (lf 117656804606038))) (node (node (lf 4228112407) (lf 8855401020266358947884) (lf 4228112407) (lf 4228112407)) (node (lf 44535388921869) (lf 138001058430984) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986798647) (lf 7231799293808627335180) (lf 7986798647) (lf 7986798647)) (lf 963882476215304216)) (node (node (lf 10920940892388331929608) (lf 15435874356) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 52232775721031) (lf 1130494776270176282) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227943) (lf 118757322850326) (lf 3227943) (lf 3227943)) (lf 918820090991247388))) (node (node (node (lf 24740152582149) (lf 6040223784) (lf 24740152582149) (lf 24740152582149)) (node (lf 135802102669479) (lf 8855473088855513284672) (lf 135802102669479) (lf 135802102669479)) (node (lf 15504007331) (lf 138000521101360) (lf 15504007331) (lf 15504007331)) (node (lf 3359091) (lf 8191327237512327004198) (lf 3359091) (lf 3359091))) (node (node (lf 1237015) (lf 126450951569448) (lf 1237015) (lf 1237015)) (node (lf 125907840311491) (lf 8855473100950141190230) (lf 125907840311491) (lf 125907840311491)) (node (lf 16108085478) (lf 8191020976244990836744) (lf 16108085478) (lf 16108085478)) (lf 1116978477548142616)) (node (node (lf 12013838499) (lf 963870381587218484) (lf 12013838499) (lf 12013838499)) (node (lf 6376005711) (lf 1130493675819008012) (lf 6376005711) (lf 6376005711)) (node (lf 136905708437688) (lf 891813890684928012) (lf 136905708437688) (lf 136905708437688)) (lf 1035945568885194776)) (node (node (lf 26941055131661) (lf 8412634131997808754742) (lf 26941055131661) (lf 26941055131661)) (node (lf 9076770979996205891734) (lf 16845766704) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3522869) (lf 90170288537626) (lf 3522869) (lf 3522869)) (lf 8486322014807327686684))))) (node (node (node (node (node (lf 155659) (lf 918820090991296540) (lf 155659) (lf 155659)) (node (lf 97318390292621) (lf 7896161326730020814902) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526426882133) (lf 16845946950) (lf 66526426882133) (lf 66526426882133)) (node (lf 3350935) (lf 101165405372442) (lf 3350935) (lf 3350935))) (node (node (lf 81000834017453136398098442) (lf 136347495333928) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 9076653869361651925142) (lf 8412670172889455689804) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1603338648727339076) (lf 1130534360165761072) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3408249) (lf 999892582744703018) (lf 3408249) (lf 3408249))) (node (node (lf 10256777031044749778962) (lf 868392) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 14295801989) (lf 1035951066443415642) (lf 14295801989) (lf 14295801989)) (node (lf 1974385) (lf 828744803935240200) (lf 1974385) (lf 1974385)) (lf 117653515862040)) (node (node (lf 12013887651) (lf 12214255668) (lf 12013887651) (lf 12013887651)) (node (lf 6375989319) (lf 138001058463756) (lf 6375989319) (lf 6375989319)) (node (lf 2056413) (lf 82473304375316) (lf 2056413) (lf 2056413)) (lf 737304))) (node (node (node (lf 1597579) (lf 8855392004271011168284) (lf 1597579) (lf 1597579)) (node (lf 3154468903) (lf 1008906379203444790) (lf 3154468903) (lf 3154468903)) (node (lf 16711950553) (lf 1103489671851704356) (lf 16711950553) (lf 16711950553)) (node (lf 3342667) (lf 14497022040) (lf 3342667) (lf 3342667))) (node (node (lf 1302673) (lf 123151745237032) (lf 1302673) (lf 1302673)) (node (lf 483357) (lf 9150621000632472748108) (lf 483357) (lf 483357)) (node (lf 108203214782563847118798886) (lf 1130522266477199422) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 116557292929064) (lf 107764488208452) (lf 116557292929064) (lf 116557292929064))) (node (node (lf 10330573011789929414664) (lf 7527091331768779194412) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 15503909063) (lf 15033253984) (lf 15503909063) (lf 15503909063)) (node (lf 811059) (lf 828753600028393480) (lf 811059) (lf 811059)) (lf 11543085080)) (node (node (lf 125355399856260) (lf 1035940071326974004) (lf 125355399856260) (lf 125355399856260)) (node (lf 5839167571) (lf 1130500273425743892) (lf 5839167571) (lf 5839167571)) (node (lf 3293449) (lf 7305649324896429572116) (lf 3293449) (lf 3293449)) (lf 1117024657037197336))) (node (node (node (lf 13221568645) (lf 8855464061865049227292) (lf 13221568645) (lf 13221568645)) (node (lf 91882494649641645356941328) (lf 963886874261880890) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 12913153249393756454942) (lf 1130514568285077542) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3359067) (lf 8781397866791225835556) (lf 3359067) (lf 3359067))) (node (node (lf 11879456909) (lf 13690830888) (lf 11879456909) (lf 11879456909)) (node (lf 12819284126) (lf 1008922871877861460) (lf 12819284126) (lf 12819284126)) (node (lf 66528037642343) (lf 138002265931850) (lf 66528037642343) (lf 66528037642343)) (node (lf 117657073008698) (lf 8781560015069509140550) (lf 117657073008698) (lf 117657073008698))) (node (node (lf 86322065875085) (lf 7822338316140471222316) (lf 86322065875085) (lf 86322065875085)) (node (lf 99739700883462732043010058) (lf 1130484879457419272) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859763) (lf 1071957875511640072) (lf 1859763) (lf 1859763)) (lf 12214255640)) (node (node (lf 22542605918217) (lf 136347495645236) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311307530389) (lf 138001058545686) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293463) (lf 101165002719252) (lf 3293463) (lf 3293463)) (lf 6715389547731715719196))) (node (node (node (lf 1188972293469052932) (lf 1026915279751708712) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1499191) (lf 15435874362) (lf 1499191) (lf 1499191)) (node (lf 15101313244) (lf 1130522265135022122) (lf 15101313244) (lf 15101313244)) (node (lf 3359079) (lf 792724800862027814) (lf 3359079) (lf 3359079))) (node (node (lf 29139004497941) (lf 136347495645224) (lf 29139004497941) (lf 29139004497941)) (node (lf 15235342531) (lf 117654858448982) (lf 15235342531) (lf 15235342531)) (node (lf 15906676941) (lf 76974940848136) (lf 15906676941) (lf 15906676941)) (lf 16644137080)) (node (node (lf 14966579355) (lf 8855464070661142249516) (lf 14966579355) (lf 14966579355)) (node (lf 112713566560397) (lf 134699301863432) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781975) (lf 118756651761676) (lf 16577781975) (lf 16577781975)) (lf 13690830872)) (node (node (lf 90067113590792198824411146) (lf 16643981364) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 103367511432038939215151126) (lf 1130511268944838682) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3408169) (lf 7969741119849947774998) (lf 3408169) (lf 3408169)) (lf 1035913683047710748)))) (node (node (node (node (lf 548883) (lf 1116978477548388380) (lf 548883) (lf 548883)) (node (lf 130304007577765) (lf 8855392018564662329398) (lf 130304007577765) (lf 130304007577765)) (node (lf 66526426882073) (lf 16846143582) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227973) (lf 108862657576996) (lf 3227973) (lf 3227973))) (node (node (lf 112711552966797) (lf 954863182198259752) (lf 112711552966797) (lf 112711552966797)) (node (lf 12886417590) (lf 116561923440716) (lf 12886417590) (lf 12886417590)) (node (lf 130307497435301) (lf 138001998348358) (lf 130307497435301) (lf 130307497435301)) (node (lf 3506553) (lf 101166881570864) (lf 3506553) (lf 3506553))) (node (node (lf 118209782145171) (lf 819749693805723692) (lf 118209782145171) (lf 118209782145171)) (node (lf 125907840311429) (lf 1080990361923141722) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454063665) (lf 90169080578056) (lf 62129454063665) (lf 62129454063665)) (lf 131948911853592)) (node (node (lf 55528894275619) (lf 123151745237044) (lf 55528894275619) (lf 55528894275619)) (node (lf 14966972619) (lf 134699570298892) (lf 14966972619) (lf 14966972619)) (node (lf 137455329968348) (lf 7969669061156398088212) (lf 137455329968348) (lf 137455329968348)) (lf 1080987063388209176))) (node (node (node (lf 7158066364012550996100) (lf 8265105201110486532124) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449468967) (lf 126456051843126) (lf 7449468967) (lf 7449468967)) (node (lf 1558297154224275530) (lf 134701180911652) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211601) (lf 13154189380) (lf 3211601) (lf 3211601))) (node (node (lf 1302663) (lf 136347495383080) (lf 1302663) (lf 1302663)) (node (lf 434221) (lf 131955086458956) (lf 434221) (lf 434221)) (node (lf 127008828350631) (lf 1130534361105285182) (lf 127008828350631) (lf 127008828350631)) (node (lf 94567328596012) (lf 111063023091786) (lf 94567328596012) (lf 94567328596012))) (node (node (lf 50031738740763) (lf 918828887084318764) (lf 50031738740763) (lf 50031738740763)) (node (lf 14564253833) (lf 8855473108646722584676) (lf 14564253833) (lf 14564253833)) (node (lf 2056437) (lf 8781397851398063046664) (lf 2056437) (lf 2056437)) (lf 126450682724376)) (node (node (lf 10846928735012546469922) (lf 1026937269984591924) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 14430150867) (lf 1130514567077117972) (lf 14430150867) (lf 14430150867)) (node (lf 3244301) (lf 738671709728833556) (lf 3244301) (lf 3244301)) (lf 85765396955164))) (node (node (node (lf 11074183301) (lf 126454307012636) (lf 11074183301) (lf 11074183301)) (node (lf 132504104607889) (lf 117653784674362) (lf 132504104607889) (lf 132504104607889)) (node (lf 123160269340878) (lf 1130525563401519142) (lf 123160269340878) (lf 123160269340878)) (node (lf 3277151) (lf 882806693040783396) (lf 3277151) (lf 3277151))) (node (node (lf 1543675923) (lf 1035944469373550632) (lf 1543675923) (lf 1543675923)) (node (lf 12953567416) (lf 8486529211176512684116) (lf 12953567416) (lf 12953567416)) (node (lf 62129454227497) (lf 1130534361910591562) (lf 62129454227497) (lf 62129454227497)) (node (lf 475147) (lf 999910174930747466) (lf 475147) (lf 475147))) (node (node (lf 120956816408716) (lf 7896161321232462676012) (lf 120956816408716) (lf 120956816408716)) (node (lf 927853687049044106) (lf 1103472077786349576) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007269) (lf 972852293282758664) (lf 2007269) (lf 2007269)) (lf 6040272920)) (node (node (lf 57727112241161) (lf 1080987063388209204) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510330671253) (lf 137998776270870) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195163) (lf 909808493958610964) (lf 3195163) (lf 3195163)) (lf 774704903854850076))) (node (node (node (lf 352267) (lf 1116987273641295912) (lf 352267) (lf 352267)) (node (lf 11437512784544503578662) (lf 16107044922) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6913040483) (lf 134702523875376) (lf 6913040483) (lf 6913040483)) (node (lf 3391851) (lf 7453376409769309945894) (lf 3391851) (lf 3391851))) (node (node (lf 117108525670547) (lf 123152416636968) (lf 117108525670547) (lf 117108525670547)) (node (lf 1613893) (lf 8486511197877514797142) (lf 1613893) (lf 1613893)) (node (lf 62129856929895) (lf 630578719991365640) (lf 62129856929895) (lf 62129856929895)) (lf 85765799510040)) (node (node (lf 999903581552459926) (lf 11543593004) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1062962225558880396) (lf 137997836943368) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2039929) (lf 747674510937079820) (lf 2039929) (lf 2039929)) (lf 1035944469373550616)) (node (node (lf 94569476931722) (lf 1035927976698921014) (lf 94569476931722) (lf 94569476931722)) (node (lf 119311441649815) (lf 1130525562596212762) (lf 119311441649815) (lf 119311441649815)) (node (lf 3309867) (lf 972878684648833046) (lf 3309867) (lf 3309867)) (lf 10469408796)))) (node (node (node (node (lf 1204357) (lf 8412634117704157593628) (lf 1204357) (lf 1204357)) (node (lf 1062946280693907620) (lf 8412679167994082541622) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526963769369) (lf 1103473179177041956) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211591) (lf 96768163708966) (lf 3211591) (lf 3211591))) (node (node (lf 7527046286980976582794) (lf 1035927976698888232) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16644571321) (lf 112157300310092) (lf 16644571321) (lf 16644571321)) (node (lf 9003074083391570215076) (lf 134704671424600) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3383707) (lf 7969903263730184568880) (lf 3383707) (lf 3383707))) (node (node (lf 963870385950048390) (lf 963864884029063212) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1468220762757849154) (lf 16107044954) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 16175186156) (lf 122054918258696) (lf 16175186156) (lf 16175186156)) (lf 94561892663320)) (node (node (lf 55528894341157) (lf 136347495383092) (lf 55528894341157) (lf 55528894341157)) (node (lf 16040845519) (lf 1130534357749841932) (lf 16040845519) (lf 16040845519)) (node (lf 3260675) (lf 12349243412) (lf 3260675) (lf 3260675)) (lf 1080989262411497496))) (node (node (node (lf 2483101701) (lf 117658213859356) (lf 2483101701) (lf 2483101701)) (node (lf 62125695672361) (lf 105560230330426) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101305037) (lf 1130534359360454692) (lf 15101305037) (lf 15101305037)) (node (lf 3391829) (lf 852048) (lf 3391829) (lf 3391829))) (node (node (lf 1187857) (lf 1035933474257109032) (lf 1187857) (lf 1187857)) (node (lf 35738356244535) (lf 8486466160781729382484) (lf 35738356244535) (lf 35738356244535)) (node (lf 1108016365720846502) (lf 1130514570432561222) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 1105972) (lf 12348883024) (lf 1105972) (lf 1105972))) (node (node (lf 85232590957989897410068490) (lf 1035922479140782124) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13289160840) (lf 1080990361923174502) (lf 13289160840) (lf 13289160840)) (node (lf 2056439) (lf 8191147077034557440008) (lf 2056439) (lf 2056439)) (lf 426008)) (node (node (lf 10847144912193109418018) (lf 1117009263874179124) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14430134419) (lf 137998642249748) (lf 14430134419) (lf 14430134419)) (node (lf 3211535) (lf 747678908983590932) (lf 3211535) (lf 3211535)) (lf 1008892084880736284))) (node (node (node (lf 1237127) (lf 131951865233436) (lf 1237127) (lf 1237127)) (node (lf 131954281685136) (lf 7114276922) (lf 131954281685136) (lf 131954281685136)) (node (lf 122609909481630) (lf 1103478677137915946) (lf 122609909481630) (lf 122609909481630)) (node (lf 3440993) (lf 7969885242734605287460) (lf 3440993) (lf 3440993))) (node (node (lf 12013707411) (lf 14227767336) (lf 12013707411) (lf 12013707411)) (node (lf 4765294659) (lf 1035944469642133588) (lf 4765294659) (lf 4765294659)) (node (lf 61030076604459) (lf 16845176912) (lf 61030076604459) (lf 61030076604459)) (node (lf 1026937272601968724) (lf 122052770775120) (lf 1026937272601968724) (lf 1026937272601968724))) (node (node (lf 2080595991) (lf 8265105209906579554348) (lf 2080595991) (lf 2080595991)) (node (lf 113263322349706) (lf 1130496974085505032) (lf 113263322349706) (lf 113263322349706)) (node (lf 8121147479) (lf 7231790286609372577804) (lf 8121147479) (lf 8121147479)) (lf 475160)) (node (node (lf 57727649128457) (lf 15301640244) (lf 57727649128457) (lf 57727649128457)) (node (lf 9003002017000365523092) (lf 1130534358420930582) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178789) (lf 90170020102166) (lf 3178789) (lf 3178789)) (lf 9150359765465805717532))) (node (node (node (lf 1400971) (lf 112155286732840) (lf 1400971) (lf 1400971)) (node (lf 105015777091751) (lf 117660629778496) (lf 105015777091751) (lf 105015777091751)) (node (lf 15369789635) (lf 1130512369932877872) (lf 15369789635) (lf 15369789635)) (node (lf 3309935) (lf 972868784883367974) (lf 3309935) (lf 3309935))) (node (node (lf 116558702747794) (lf 1080989262411497512) (lf 116558702747794) (lf 116558702747794)) (node (lf 11953940561512599404548) (lf 8486529212276024311894) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13503521126143666798638) (lf 6124985639985762959368) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 1035913683047514136)) (node (node (lf 2886000675) (lf 100059450884148) (lf 2886000675) (lf 2886000675)) (node (lf 1695823) (lf 1130488178260787212) (lf 1695823) (lf 1695823)) (node (lf 206716307046488) (lf 792710505600253964) (lf 206716307046488) (lf 206716307046488)) (lf 14227767320)) (node (node (lf 1417261) (lf 7822338321638029361206) (lf 1417261) (lf 1417261)) (node (lf 9076798002144061571270) (lf 16845668388) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3391797) (lf 909809593470238742) (lf 3391797) (lf 3391797)) (lf 819740900128636956)))) (node (node (node (node (lf 1335431) (lf 954848888949997596) (lf 1335431) (lf 1335431)) (node (lf 3288719403) (lf 1035927976699183158) (lf 3288719403) (lf 3288719403)) (node (lf 15101272279) (lf 1130500274499485732) (lf 15101272279) (lf 15101272279)) (node (lf 3342663) (lf 11140923430) (lf 3342663) (lf 3342663))) (node (node (lf 647199) (lf 112155286781992) (lf 647199) (lf 647199)) (node (lf 34638576050203) (lf 8486529206778466173004) (lf 34638576050203) (lf 34638576050203)) (node (lf 61029942616103) (lf 1130511271360757822) (lf 61029942616103) (lf 61029942616103)) (node (lf 85771235524636) (lf 8781623053369664536624) (lf 85771235524636) (lf 85771235524636))) (node (node (lf 48929945346069) (lf 1080958476085526572) (lf 48929945346069) (lf 48929945346069)) (node (lf 13893165251) (lf 9150612004428334268512) (lf 13893165251) (lf 13893165251)) (node (lf 974947) (lf 828752500516749320) (lf 974947) (lf 974947)) (lf 1008900880973791256)) (node (node (lf 125905692565667) (lf 1116998268757737524) (lf 125905692565667) (lf 125905692565667)) (node (lf 12396716465226540220432) (lf 1130493676355878932) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3514795) (lf 6125057704176870785044) (lf 3514795) (lf 3514795)) (lf 1117019159478976536))) (node (node (node (lf 4630618117) (lf 8412724189696705167388) (lf 4630618117) (lf 4630618117)) (node (lf 91880723694654925561987088) (lf 112156226453562) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14832738461) (lf 1130500274633703462) (lf 14832738461) (lf 14832738461)) (node (lf 3539285) (lf 6494001601647080685604) (lf 3539285) (lf 3539285))) (node (node (lf 3288473609) (lf 12885426216) (lf 3288473609) (lf 3288473609)) (node (lf 11732412989545260630046) (lf 1035944469373599828) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9076870067985174806694) (lf 134703462809670) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 100064886997046) (lf 130854232637544) (lf 100064886997046) (lf 100064886997046))) (node (node (lf 86871821664394) (lf 11543199788) (lf 86871821664394) (lf 86871821664394)) (node (lf 50032947060803) (lf 16643981418) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056419) (lf 101164197216264) (lf 2056419) (lf 2056419)) (lf 1008906378532012056)) (node (node (lf 1035927981061849222) (lf 1035945568885194804) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1531272257522515988) (lf 1130493676490096662) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3326223) (lf 909828289731313684) (lf 3326223) (lf 3326223)) (lf 1080949679992406044))) (node (node (node (lf 22541666230281) (lf 94561892663336) (lf 22541666230281) (lf 22541666230281)) (node (lf 12282388643) (lf 1117018059967332410) (lf 12282388643) (lf 12282388643)) (node (lf 193520556818520) (lf 1130511270018580522) (lf 193520556818520) (lf 193520556818520)) (node (lf 3391845) (lf 972867686445547556) (lf 3391845) (lf 3391845))) (node (node (lf 14161207443) (lf 1117010363385823272) (lf 14161207443) (lf 14161207443)) (node (lf 13624713411) (lf 1080980466318524500) (lf 13624713411) (lf 13624713411)) (node (lf 1630361895557480490) (lf 138003608305758) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 1035945568885194763) (lf 1071978764487688286) (lf 1035945568885194763) (lf 1035945568885194763))) (node (node (lf 6375596055) (lf 117659287601196) (lf 6375596055) (lf 6375596055)) (node (lf 42336231399437) (lf 1130507969201946632) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986667575) (lf 7453160222693544607756) (lf 7986667575) (lf 7986667575)) (lf 1008918473160097816)) (node (node (lf 1400875) (lf 131948912394292) (lf 1400875) (lf 1400875)) (node (lf 52232775720983) (lf 1130496975293464602) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260711) (lf 10067181590) (lf 3260711) (lf 3260711)) (lf 954848888547082268))) (node (node (node (lf 42334217805837) (lf 123151745187880) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802102669463) (lf 12885770304) (lf 135802102669463) (lf 135802102669463)) (node (lf 1035953273856082082) (lf 1103500667773452336) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391859) (lf 1071947978162110502) (lf 3391859) (lf 3391859))) (node (node (lf 30238247673875) (lf 1080990361923141672) (lf 30238247673875) (lf 30238247673875)) (node (lf 125908377182403) (lf 126458199326806) (lf 125908377182403) (lf 125908377182403)) (node (lf 131957436235982) (lf 666607518621007880) (lf 131957436235982) (lf 131957436235982)) (lf 10469212184)) (node (node (lf 15235063971) (lf 100061598367796) (lf 15235063971) (lf 15235063971)) (node (lf 7449747535) (lf 1130494775330652172) (lf 7449747535) (lf 7449747535)) (node (lf 1121531563521802424) (lf 909828289194442764) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1080981565829988376)) (node (node (lf 3020251173) (lf 8486421108292781178934) (lf 3020251173) (lf 3020251173)) (node (lf 9076798002144061472918) (lf 2007224) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3359031) (lf 91269800181786) (lf 3359031) (lf 3359031)) (lf 819740901202378780))))))
set_option maxRecDepth 524288 in
private def p27409 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3fb626b8c469fd707e45fc4fe986fe312a7f3c0a31f4a04227f2c3db07c6115c6274fe38186028a660c49f094633027f0c0b3058d3f7e5528cba9fbb055c5ec4fdb806a01827eccc47094632da7ebc6930b593d6e7ad82409fab099c7b04fd397ba2fac2518aa517d13f4665d83f519a53f3e2448f6d8a563db432e4fcd89de2c527e5c04b01213e8e7d185dc87eb0e4c1fa4f0b988e2d947db80bf1e153f262da86910b553f1e02680949f8b01cc02080909f87161c020804302a11646019859900ca06c42d080110b22185418c4f9d870a0e2465b459b8c3e028c2cd85be8b33176c2f085910b32168430e8f9c8b2b16547e0c5b901452c3e7ca82251f322f7c6308c6516ae0e242868b0f14ca04bc7dfc0a30b6a16e42c885950b4218647cecf9d00c93ef634186189f77082c0f84b3780de08947dd837f0a1a2cdc5878a6503c609042f885910b6a176c0518fb7025e2f727ddcc4b19763edc1c485e10b32187418c831b05b60f6c663838f08ad3ee60b881f49f6f05dc0d84fb585b60f8c18e4fb389460c627d8cf41005207d27d7c1af1ec205c40fa8c5887eb0fd422b4fad98f22a9463b4961954a32f21a5c35d0ec507e61a58f831ed630540fc896118b53ea62e18104970f03340688f7517bd25864b08c15069607e47c18fa9170d3eae03080010209090e12180a29f5307f42c28519192a14344b94961982a0d2c0fc8c7090d7010c03441f99f063dac02c8277058e06ec05580b302da0594016817906ae2ff45fd8c0912c207e40fe8b7c869701641a5817910d630027d3cfa501453e867d080a29f4b170c7d1c6830b713e862dd8f070209090e2de82430beb16642fa4f9f82ae056c5e84f9d800a0c627cdc4d717993e66036806f17bd3e5606180bf16d13d6602581a286970d2c16282c704ee0b4a2e9cbe102ae2f121a5c34b00b2029c5fb85d3037609dc7b38f948ba7174c5fe4c239eb216822e9cc1500e63e441a585d302da055402c81f910d6308c0618c0a9f2f0f8c0844c23845601bc61185f10b2216d464c838b0145308e11582410a1a32525e3c05910d709dc0dd45d380b206ec13b8c5a869716140398f91042e305400c802d10d6308c05380b302aa05b404a809106ae0d640a08bfb00523dd400c85851f22085c02c806f178e2fdc7cb8be1190231e4068838b0856135c1a585d302653e5e0e881f912c201a45b2496189ae25845ec8f478856303a611c059058e09dc7a3806918463e5663881d116b92f1e2c28f91042e3e54163827705062f1a7cac0291eea00b4059816d02d20d5c5e28bbf17762f345e881f909ae10ac4b0486b8b0a01cc7c88217182a21ac13b8871120e3e4c62d4f47814e3d1a7c9c1e3116121ae01680731f220b1c05983570b0a085c5fd8c0909ae21ac15288aa9f2306040fa4aed832a2bb27c7c2cd04ee0b0a7c6c26705923e1a7c5c3f702293e2611080a31eba16e416485950586177413381ae9edf3dbc2ed4f87847e3c240d74f858d22176a7c1c585043208747bfc0771efd3e0610e8f7f82f607d2779c359154a0d9c6618cb519b60dec16b8f7b19c20e3c22a845708b20f6c7794f7d8d2218527bdc37b02b6028c2da85b90b2216543168619073a111418b46258d2616da2e9c5d30cea18927bcc07502753d462a1853700ae01641448f509eef03140344f7582ca3d027b9c0d302253dc633a85de8b83041403085c11edf1a442d04f6d8d2e19f27b5c07703e13c0e03c8f029ed316642f04f67808201a2337c6950cdd3d9613c81128353178405185990b7906960d2801903513d7e03a8f5e9ec702747b0c177035d3d7e06d813e9ebb08fc7adc0a30be23d6634885b49eaf01240484f55870e0e0c7a9ccc3154a333a7a8c0af058d3d3e05382c69e9b01647a5c179037519e602c8179037916762ce86789e9303247a3c2d305893d1600d802d03453d0e2c385410a5e0c141e84f4180ea04fa777ceef08a93cfe29f8537096d3cf62a8830108760f420c1c183030a152a78ec43f1e393cee2a684250af53ce61df8f378c7a15d42cfc59f0d1d3cd634385f78d2a17da799c5650a9a0a342bf4f3182fe00ba31cc45f074e195c31c83be8bff1a5c2ff4f2f8552246a796c3a9077d3cae2b1854d084215ea31cc68b0c713ca631a86478d2e191a793c54d0af53c9631a86418d2e1902791c2d11e43093c05a4f1f805200ac23f41ef831207ba78ec08b029d3c6e2af840d02060f9a78cc53f0a623bb278bc54f092216341e84f15874e0ef2789c07702f607ba788c0551e1f03240344aa781ae03ca1a7c2e5069d2a9603c838d05ca0d5a550c0d301e52a7e54f8aa1098213345534aa1955a130c5524a9f95462a842638a9e9e1b03cc01481a69e170904784c5db0d2217c2783c6750b893c1605680b1005d05fe0be817f0a953c0e1c783569e03158c2274eff80b615ec2b0856306513bf628b8efb872e02d277cc0d9077116062b085809def01540344ef5886e0dd22c1c54d0b053bce18b839d1de318541ffc6910c590d3e03c838d069d0fe61ff853b07f13bbe2c3846a88a72d942158b6a889f114c059844e9ddb10fc2c744dd86821372775c57309123ba6343865f8d2a197a773c34108653b962ab840f0ae93b8e7718ac9080e2bc2771c40b08222ae21d8c3b1076600ba0e1c18103853b8622283ad085d) (q (ReplayFast.packedGroup 6 0x2f646098f710cfe0884113822f17fa2fec60a8f6b0496140233fc0cf17b201b40aa80b3015630041668bfd017e19fc60a85050a02126c28382450be61a0c2ee81b11f6e3eaa460c1f517f519fe5fe838b200a3e245fd4383819e409c2ea838317b117560b68c0287072fe460980fd204e303c1648bf9016602ac2c385430a6e16147b8828b0706175411082271efe31740fa8207005a2e241ab8ca506e2328c1ae842b1181175681580d10cfe06c42f086510c3a4194651842b0ba9419605980ab154a0d5c65082d507c60e1c18e467f8166126c2828caf093e32b22eac06d02aa175415681328b8f1a5433f852a870740ac068806d02aa41940d785e10ca216f42e3810907c632845528ca30706028c0608ca4a0cb02cc05585870b0a08841138c7318ba07d4103802d17120d5c652837119460d744464f7181a22fe42c385850586099c7b88c0908564194110822717fa2fec1038b7918160dc41ae88c0a0cb03447b88c09070601b40aa8fb90bc219442de90869ee3055405980ab154a0d5c603802d07c607d40848bfb0b8a089c7b88f60a04f0b245fc80fd019e150c29b82b504d60a2c510902720fe2f64829889d039e337a829c06d04d608b407e8155014e01748328c0d20a6171433a85df0bda3ee40e581c717fa41dc128909582ee0a7c848c1f703cd4196068806d20ca301c6058155014e03041bd80a31fce16d42dc83db0d221a0c227862d0bba11647dc83a30396141c12b8bfca0cb01b40aa8aa507d6302422783430682116460580c120c941fe15a80fd019e110c0b75073944241be15b8a5a990b073c642505d83ee3d5a822c29f057140ae055817102ee40aa81ec3db08b2113a7d3cc6d20be30da7aad04517c1033e8378bf90166418484881471eaa033a0a3c06f17f5033e8308bfb02ca3d7c0aa80ab210a033c82e8c03028e2e6c114803301aa028c09e85b502821a442d5903d0101033e842907f20e605940aa80cf0002407408282291f4d033e842909120fe41cc0b28155016602bc05580cf027a00a401580cd06ae04142e286750b76186c0518229045606f46518caf093612cc7da8ca0a12708a410f8c72819f05940aa9093210a033c05182291805033e83f907302aa16e434185c3020a033c0a3cb79028e2e6a849c14120ae40f60fb820117ee05e481e81a2a123059c607507f82ce41fc607508f8966141283fd06f20fe2fe2846c033006a2dfc0a38ba0a0ff02cc83f8f5587160df41c38f55211714142598cbaa0ff0594601906120fe2fea844c23118d941fe83f86190d0616e40aa806f0452421e05190858182302a83fd07f04ce02cc05780ab037600b4841c357181141fe830903120fe420626b8bfaa0ff41cc0598c150a0a126c7da84b3180d41f624d81bc857b0af428382c904ad3ee60558f61035e3eae7dc8bfa8b833eac32885e1035e003400185c09f57169c2e38faaa0f70e2c7aa506f982641bc7af81650a8614dc0d5828b11393e8e7d181b49827073c609507998122a94603507797f6417c5fb506fa0de41ca83ac1cf195941ce7af8bbca0e30b240fb8250a0df05941358c029eff31cc1358bc48c4b004c05186250b25307e60f8f7f18b141b68368bf2a0bf05ec82f506d853e31b2307c6830c1d41ae0bd82188c3f181c30f420780e6081c0f850699f92028a833c04b041605ec0d1506581460e741ff85b4a0c7316414f8c72a0c301dc7c8505f80ee08140f9505d823a2ef281dc27705a12f1e0bc8bc6981b40ec606505b809e403a82cc29f0261415e05c905696e700cc01a8b9f16e61dc45d350578102018c82acff30b5d414e0688104a0a30eb42228430a09f1114590504d82ca0b12825c3a90779277e4ef82a314d104ee03a858704a2029c063813b1e8203540a9503d80ea161c00b804f009640f2824c2a3127128de15182a9146d406e1be8383070e4002787cf4101aa3d7c80d8bbc8c6701540218f0e8bdf186418c45b38c66181c2d945b18bde19442d85047806600dc5bb904597b6031c1068250a0871fa47e5c2a310191dc603980c7041a3f2a398c7710e6226cc07487e88ee31dc407380eb10491dc63b880ed0df141060518c239846018a81fc017008240f60a9813ca0772ef40908b4ca073029c057886aa06f0b6c18b50358752105479c459f8b3e18f2818d03114d540ce16682c28c931a54324503185462782344c68b0d1140be5f28f5f179140b67af8be28c6f1a5431b502b83ea3172813c2c9204e29aa814c2cd17c5409e51882b714fd409628384fca04701d40f8502182ca0b1a80fc03900c93d7e0b18f5e828f01d40a3501d80ea00cc01a8b891756051e06a81470279406e08e8b9aa0332f7c26b8bea9e93029c7a4445388a62d2a80bc39b0682331a80ac585072e40227cbc21f044230ea5c3cc6918c22e1c0af8f96a027074460c501181aa3dd2807c17903453d5e05380ab1ead40365cd8bd902862de2805c2a71279402628e85009ecb015c0b48f64848713f4282850706ee090a7eecfdd1779401e15189229f27318c5528c609f1305dc7c48f93120d401603b81f103ea07dc0b88f88a0070e141c490019fbe331a7ffc177094606da7fecfa31ec13fee34185dc9ff32f0c5d18b571fef04740824ff5838a072c5a84ff38d0616927f8cb65154a2d8a7edc1cb1fb53fbe0b48279058d) (ReplayFast.packedGroup 6 0x3174630908f21111756857907902d605b40ba80cf01fa41847cc81550166028c2db86930b9e17ac82c8aa5211e2e2c2ea8131001a03440f68f9b17ad175683c8b8b053e175282ccbcb18c232840689058a15f42cc8579027a04e305285ac37919b542ce83c816d01fa418485790b32107422484150b3a0f242bc096814102ea033c07e90611f32055405380ab014616dc34985cf0bd618845c58c07154a30542ea8c091f72135c1a481eb06b201fc0fb809716f142c60ba8c06a0f3303c0ba842b20f142be0ba80fd016642868478c06a12f32846548aa50856328a848cf93085631a2841cc5d045632ba83ecc1504562fea82ecbc318d230161f18aea82eb425c60190a12106033c07e90611f32055484480a302ea3012224ca5b053e2f0c63483e308913016850908301fa02cc05780ab21522e6e83e835682eb03f48308bfb02ea033c07e90611f3242840aa90832112028c2db86930bd6173c14f8b9b026105d60ba80cf01fa41847cc90a102aa420c84480a30b6e1a4c2f585cf17160a7c09b8b9b801e00340f381f7215d2e2e07e8b73a0c22fea0bac141019e03f48308f99214205548419089014616dc34985eb059608cc09690b1180a05d4001803716e6306c5be905d03cd05d606780fd20c23e6485081552106422405185b50d2216842c3817508ce05ac5c58bbd173641c608e8062971705d422c80fd20c2033c7cc9083211242840aa80a30b6e1a4c2f5812d216230140a085b50d2218b405380ab1716302c5bc80930c070d641ce417581fa41840678f99210642248508155014616dc34985eb025a16e434190b1180a04ac0a085c30c0605ac22783db02ea2ef45cd8f57823a041a0bac0cf01fa41847cc8b7917f62fdc7ab8175212130165fd8bf702ea08040f34603825a180a5c5c0fd20c2420c84490a10596033c7cc8155014e02bc0288049170241c45c5460381fa41848419089056a428416580cf1f32055405980a7015e02ac60a8bfb181e41c43018c0505be0d5a858c0fd062a02bc29f853702f212d40de50af819e03f48308f99214205548419089014616ec33a86050b721a0c30c82cb014e02bc18c849b05730704128826705920ae2838c0a30b7619d430285b90d0618642db86930bd60b5c18c849b037a07040b8826703ce41c415c50ad803206f2855c3e3179942a607e9061019e429e818901917e5429626b834ca11308a4844507d8b721a0c30c82d5005a41f418c40f581ea4032851c26703754286841909f87120dec66d5083862a02cc055805d21060e041bd8cc721330d5c16f8336a107426405985050936033c07e90610156427c18c82d505b6420a84fcf9902aa186434185b9014642761148bfaa13710ac52d50999806425e16580fd20ff3e3c60042cb85962ff280dc4d703da07ac00682b302613ee6114829f001e004409b834503d93ece1f18a52859702cc2c2900905953eae0eb8fbe859703f40fc8c03059603f483081f9019e2f645fd82d1053e28ea165c0fd03f20b2c6014fa987c63f9a7cec6831f513e267ce8cc30702333a53fc00300c927d62c2851c82df424c1118c5c81fb2fe40b78c0f019e03f45ec43839f322f7c0bb81a881fb304c07e80b30706141424d815500da27d4842901b035127d6055817102ee230207ec0fd02d22fe41168c02870703f40b483830cff19fc1178231188519fe62a822d195d0e0e60a908501fa05a40b780cf0706313c6548bef0cfe31a414f89f5070a0e244b0c961199527d633f8c6902ee033c5f7806d02aa02cc05580a30b6e16e434986830bd618640f684d719962a941ab8cbd05aa3eca33fc0cf17de01b40aa80b3015607d4016817b06ae30cc66581c7006e0e148324383a10a03f40aa838b070619fc7c4806d014616e4341861913ea2fe47d58a7f0396071c60f4fab81563eaa53fc38b02aa01b405185bb0cea193c2dc86830bba05a416881a9035e128c1338fb914fe302421590729f73126c1c58155016602bc0558ca31942317421581f5005a0ca41ed844894ff01b41c58a7914fe10ac63c467f819e19fc5ec4383871642140678155016602ac7dc903117ba41fc7cc8bdf2032028c26b8aa506ae16e47e9838317d141fe0678155040e417c5bb8bdb00d600cc0e390658146414e2da86910b4201927dcc38b210a03f40aa80af015601b405185b90b761a0c33a86190bba193c33f89f517f230245fd9077085607d40e3844900523ee41ed8267022d411614d8a5a9ee3318c2158b1093eb02cc055833d06ae00b416a81f518763ecc7c9467fa10a02ac05980fd02d20e2c0aa806d0146180c1ab82d5154a16e4341861917f23ecc60346039806302414f84d70856295a0d4c1a9036103f607e8bbc8bdf135c14e8a5687070b5434185ee82df03f40b58bbc81fb05542a1853701fa2fe41c1867f056a08b4135828b1ee23e2482980b902de27d47dc8b790bba081c3418bfb0c0641120b7c2b501fa033c0b75053856a03f4067816f02aa09ac1168f711f1227d47dc85e10bba194434185a70c060ae414f9077205700dc0325027870a0e2483c49f584d63e2415a82d114f2414c4fa4f89819e2f627b8c0cf039e2fc40e381cb04d62ff483b829f13e519fe33f8c0294ff08bc05f80a30b6a16e434886830be2177412281b109de29fa33fc5d5181e0e0c5fc80cf0166))) (q (q (ReplayFast.packedGroup 6 0x113c22c81c10746099c15e419ba1ca08c40ac80871f7604ac874808702b208c403680a30b721a0c2e1819b0baf033c62283f507262f0422b80d107b60fac08381211899066e11880a300ee033c2c381f103ea07dc0b8817b21ce16d434885f10bae08c463b8c2b039600dc0cd82a9047d43a603b823100da056405185b90d06177418a82bb188e3f648748c78857701b405182bb21f230fa87dc45707b60c5a87cc0770b6a1a442d081f502f6306401b81d100c90aee03b80a30b721a0c30c84a3218607d463e8171217504ae03b806d0146021c067905f040e07c40fa81f702e204ac87b82bb196d43de2c390e78726115c8708454857716dc34985930b6a1a442d5806d18562e3401b82ba825701b405185b70d26164c2da86910b56439c01b90f5188e2dfc16d812aa1eb128c0e381a8a1cf16dc34985930b6a1a442d5806d185a2df416d8033025704ac0404fbb846201b40ac80a30b721a0c30c80cf18c630ec8738c6107ea0e4c7dd8bc2a1cf128c8618c64a1cb021c8728ccf216a31b403b8f9118aa0ad433f815900da028c2da86910b423e9c6438c37839630da7ddc45701a209ac1ed8fe6986f01dc0328033006e2e5c7dd8c369f4f16e434185dd18da01dc7c88c55056a19fc0678fa7038e05cc0fa81af003e00a4133826b02262f5a872c0cf072e115422c90e520c2423c2808c6121e6141c87386150d2218b41d18c64a1e743c465b8379197543c61c0837b198d43be111822d187d439606790e4a1db161480450eb988a318463b807721d307d40e581710361439e067839708ae0f6c81bd037181143961cb90e388ae11542c3853f0a6e141425d90e187d611aa86fc0d121b709ac7f350d78b0a143428c8a6ea15312745314f4b897e0cfe2518a62810f021c60742bba1ae020419f812b8256004a043d085010e42a485790db05763054115907b02b601b405185b50b7216f434886830ca218b430c86771e9607e46399097194a13de28682bf09ed3d2e854907b00da056c04390af21b60aec60a822b014616e434186190b6a1a44316829d1e962a945358c07057f01e430184ef057d180e03c86029e97329427ccf8f19290afe1d1839f088a0d6418b82d506a90aee0ad806d053e0aec458805f0ead0aee11481df20f6028c2da85b90b761a4434186750c5a186430282bf1e960aec86f85850a3213e463e50df94d62a9403c907b0b0a146453784ef0a1a31dc301c31906360b54222860306a93d2e83d8229014616ec33a86050b0a321c28c82bb09f329bc11d88b0857f41ec05185bd0ca219dc2dd86750c0a016486f82bf0576099c16490e100b2161427c850704ae031c7a5821b04a5437e83d80a30b7619d43028059154a330c66d82bf0576099c16490df21c3126c0e050df814616e434186190b6a1a443168079063242e416a850706ae02a412b50dd988a127462950dba152021c60a8537215e2a9429f84bf053a299c86ccb73180d434e65082c5059a323a80fc0cf1883310c62082c49ef7099c1634ef385be031c1ba4b7389462fe22cac0c119b5021e5b980872152305485780cf1de6165433f8225045e0b1461f8c41859a31022cac07903ea00b41aa835902f607c40fb8537154a14fc25f907b02b601b405185b50d2216ac86b90d306ce081c7bd4087810e42bc55290a920f6056c0368c6d187631741178ef30b2a170c06782c704ce2e1c5e18fef18b53dee2c3858506ea146404790d5025a29ac53384ef14dd32d662a8c87196a072c80f4087a15e42a4779808720c24244830908900f2319486480a91ef543268308c6520f601b40ad9089014616ec33a860518da161414d90cf0a32432462c50cfa0c2422415d82c90b0a145c12b4ef3817e02e40608c6518fa081c5c84087a1520ad433f8537215e2a9429f84bf00f241ec0ad806d0b0a028c2da86910b563bcc86781f103ea07dc016817b06aa0d64043812d14d6299c2778a6f0a32081c86990d780660212043c35903ee028c2da86910b5614dc29f84bf0b0a021c8698207011e146486ac85710a613bc42750d396fe2e345be90d18946071c7df50cfa15214dc8578aa50a7e12fc8488c3b09460a6c5334ef380f201b40678c6d03e207d40fb802d02f60d5461b83591de600dc0428b96a19b333c29f8537097e432e7ec8a66a1931434537505380ee3e440fa8c4702f608bc82950c79ec2072c64882cd18f13eae05f83811f553c260e582451e123d82862c1cf0351430e1bc82db063142c67b085db0b323f1e348849b0be242c427e4c3383ee3f1a165cf9103ea313c0bd822d059630ca860c1fb03cd3dee1a9835706b20b547bd50bf814616d434890bd8c5a0e7a85dc1cb035142e61be80c10746111418d50b7862e42ce1ed8114a15342a460750b18a0e0912854c585215e01e41c883530b0e0d5c16f8375004242a2857c42b181142a60678501016a031c28e507980ee07d4016839106ad417625d8504a0b307d46324f7b80da03047bd5053985a0b2e05181c7006e414a0bacce107c62f5a07ec5410a6e0c54200905c819f421407e80cf016605d41658be9154a423c854502786fe3f7a2eacf8f18b50b2e07e82cb0baa418483f8bfb1f37300c657c29f14b52e2e5e8842b179917560ba80fd016641e40b68b8b0baa42c4847902697172e2c114822b1942423c6574b8ba0c2) (ReplayFast.packedGroup 6 0x32b61bd807b00da0e4465182db19be430c2508cac99bf185c30c86930d0618842dc834701460d741138b89040e3172224c37b00da056466f867f014616dc34985cf1fa20f6c22480b100f6033c778444980da056405185bb0cea193c056807b089205d4165905f03ea0f8c5df817121ea2f027e8c5b90d0618642db86930b9e05641bd807b00da0c5c18d800f026e0a7c5b98fa69f1f16e43418619206d337e0ac837b00da337c051822d17f1337e1c880b106f601ec06785b70b721a4c34185cf0c32325418b831907b63bc45eacbd50942313c1f18bc097ab337c1f18bd49ef702c4778c11502b202b40368029019a07d409b8ca7853e2fea64ac2db181101ee842807a9923161428c8c4518ee072c286890a988332841fa83eb1792329c068815702422e060518fa5020d2cde06790e2961f04a47ee8c03010f0a0c163407b80f6021c067845708aa161c534c41f08d5066e1bd85010a0a141c24d819a8b5b01e41ab419b86363bc41d1407b8336021c2c28393072e305403d8ca11fa216b463b851903f2143462281cb121516b6067819b010e0e4c869807b8336021c1cb8c15072614fc29b807b194a16b463e81f9189612fc25185af8396240a2d6c0cf033601ec65282c5059a325203dc19b010e0e5c60a838f0b0a01ec2d685190b5e07e46518c7309ae143414e8a688b5f021c1cb85850b5a146460a807b04560e3c1c9837700da04a429f8537097e175426b85af014604bc53545d5819e31e46238fd903962cda2d7c5b90d0618642da86910c5a0b6c861831709460f6c61f844f0a1a40f22d6c19b010e0e3c2d685af19463e3c64845af8b5e021c1cb8c1519ba01ea2d7c29d00f516b60cd808700f60e3c06785ad0b5e328c16282cd192116be04383970a6e0e4c29f84bf0336305406784d714c6128c62045ad8336021c1cb8c1500f608ac1c7837700da033c09780a30b721a0c30c85dd203e05dc25190c3036e3dec651407b810e0e5c0cd807b0b5a41840fc8c5c8b5b021c1cb858500f6146460a838f07260ddc05681290a7e14dc25f812b03e207dc15d812f14ce128c86b8c3e857708bc03682bb18f2311c0e5850d1eb508be112822f187d04ae02e8c591876072c2518b0e80f7066c03d90610baa317203dc087072e30541c783930a7e14dc25f812b219601ec5bc820717f501ee2c3858500f60d741b88a448257066c043837700da033c097812d0b5e16b4095820718ba0b141668c5a8257021c1cb8c15071e0ddc5c0812b16fd16be0438397182a0e3c1bb8c63188e04ae117812a8b5b00cc16d835d010616bc2d686830d2618643178c4ca03709ac804c4d713e13f461c98cba833742140cd4f4b80b202d20f5ccc719b6135c0f54b919722081c6324ef58a7e14dc82e4cdd89ae29aa664c5cf0bd6406a0f5c3150a7e14dc7a58c4a8337021c06781eb067a0e3c22a819b1992175c7ef8cd18b0a0dfc8048f529993066c04380cf03d60e3c22a858507120dec66d90090baf01e41ab82df00420d4c2c280b5018e3bd20cdc1eb00f2021c1c78357019e11541a9835905aa115c1ed819b045201b40ac80a30b6a1a4431685b90d06186418b8459073a3f7a0f5c19b053e021c06781eb06ee43c42eb8cb707ea33248478ccf06fe331a664cbcd056a150c29b8c4705161d4e13589f28baf021c0cd81eb21e20a7c1bc8343019e0ddc22b8443019e32ec1f587531fa2048466841eb833608a40ac808700da033c05185b70b721a4c34185cf0bd6170c0f585d7203632dc1fa8393179a115c06883db07d6041c0908cc88baf07ac0cd822900da056405185b90d06170c2da86910c5a021c06790ad08ae0f6c66e90e50bae431486f8cb707ea2f32872c0cf08aa11648734cdd819e42b422b83db198643941f580d1020e048466e50e7a116140428383a2a18b021c0cd822900da056405185b90d06170c2db86930bd60a7c2eb817703da0d048624fd19fa22f3a872ccc307ea2f5a86fc15900da437a862d0ad014616d4348862d019e439486290f719854316282849b218a335a872c0cf215a115422c839ca15b0e4c1cb8cc2a13f0acc0f341eb833608a40368159014616dc34985cf0bd607ac604901b853e08a40ac806d203507ae0cd822900da056405185b50d2218b404380cf213e07ac66783970a0211542838cc7207b11641d141eb80b2066c114806d02b2028c2dc86830c3216dc34985eb0b9e16d4348862d053e021c0678fb9207a430c626831709360d641a0835d07b642b436581eb08ae07dc0548397012a2e5a84fc315010e14fc29b909f199e0e5c82e509f833608a40368159014616e434186190b6e1a4c2f585cf0b6a1a44316829f010e3ee481e80cf189a0c5c1a083db03da115c0bb839718a940f606790fb204f0e5c66d4c4d862e40f41ce419b810e066c19e8c4d21ca41e484f90271ea5439619e8f9306f63192626c38f00f20d5c01681f5019e0e3c22a845900f20d5c16a835306b20cf47c98c4d0c2a1a44316839d18c9066e872819b06fe0e14663419ba1ca08c40ac808700da033c05185b50b7216ec34886830cea18b430c85c30c0a066c8308c63057a31841fa83931786115c06883db07d6041c0908c66857b418416d8c4d057a319462c850d074640f418b4c4d819e43ea15ec2db20c2016411880a918ca430c18b849b07b6)) (q (ReplayFast.packedGroup 6 0x30fc63c8c1f05b600dc0e380650b421a4430a831707b60f8c08a8bc4984b02b406782c505920b2c0f881f70722028c2dc86830c3217745c982431eba126c0e590c3188d2e4e06782c704ce02b461f8c1f038e3eba165cc59187608840e580a3208a3f1c2da42b9872e02b4099807b00da0ae46278c811952072c1658c69070f0a7c45242b9872202b4099806d070e0ae40fa817b1726310c6398c250442072c01b9064972704cc036858521de175e0518b930936147427e4387872202a4056813300da424c05185b517261a4424d862d09fa141c1cf8c4106b2310c6518c7306ba0d6c0e58f5b171230cc64f42b9872204cc03d806d019e316462e8223014616dc7c7869307b60f8c2e78f7b178504ce067813305720ddc5878387211641ec60a83850bad0e1e587837707020e1c2ebccd3198e175c22a4b0f86ee0dec1bf83790c9e3d4c22a908f0bae32da15cc133019e2c3c15c4b9b99b613e61ca8cba85730ae409984f9173530ae1cb8cd297370ae4099906100f601b46528c5f18c90ae609980cf05722c3e0ac8b0e8bdf115c22a82bd883e0ff215cc2b920fe04ca15cc1330bde418403d82b918ce0af215cc2b9214204ca0cdc0cf08ae11541ed8459033517be15c813320c2016403d806d1856420c05185b70d2618846338c5d182a17bc65180791735319e099906100f6329c52d4c2b9856300a368c35d0da130ae09982b90a0a126c830831500f601b402e8c2b17f6028c14f8b930d92426215cc13320fe0ae2600c395191d17be16d90a486370c5c00782db02122f3215cc2b902664184600807b19620af662e8ca1182a2a942f78ca285733004099807b00da033c15c815902ae313460a8bc9071e328c16d901f0c461a0c30c831a857304cc8308c01210601ec03680a318ce16dc3498621057232a460a838f19460b6c80f42b982664184600908300da028c2dd86750c0a16e434186190b6e1a4c2f585cf18ce02a402c807b057a0a7c09b800f001a0c640f3849b03ee0ae215ed06118d20e3c2dd86750c0a16e434186190b6a1a4431690611f4e0af46314c67980204cc03d806d019e028c2dc86830c32319c64a831b8636322264ac443062a14dc2a08401180a2f22633c0a900f632bc86481328637016413d81bb038200a424d811b07b60c6a600c13320c201ec0368397072a31346008ca118c2317e14f8229014616dc34985cf0bd604d409b800d213d31360ac815b19513006600813320c2316c6448c4180f632ba600c391072e04cc830806d1802028c615d09d1805300609980591726126c0e0827b181e2ef41f18f8e972716e43418619192a0c625c6c4d718b504ce0998b73819e0b141668c00966f3e8c0514a5582b6303a224c2271ec104ce0998c0a888f128466b41338266111c1bb837b06fe0de459b8f52888f111c621813300f601b4067844908ae2cdc1ed867f182a310429f8537062a3bc2224c07b00da0e4c1cb838f1942305465184a305b6430c80f86170d261882223c133019e111c1bb837b06fe0de48718f52888f04cc0678587088e115c22a90e30cfe4384067845707b6438c0368159014616e43418619195a16dc34986210bd6173c2da86910c5a168422a8459188a330c1ce8359089232dc370c07906a5112603d806d16e60d748528b8d040e3182223c159026601ec0368393072e0e3c33f80a30b6a16dc2dc86910d261a0c31686210c32111c6228c4718aa0b6c7e88c4c888f01b40ac80a30b6e1a4c31085eb0b9e16d434885a10a6e0e5c29f8393097e0e3c058807b088e32dc6158b73068d111e0368159014616e434186190b6e1a4c2e7807b019e111c14f813714aa033400780d109460c5c8598bd6888f01b40ac80a30b721a0c30c8fa71f76128c82f8fbf2186071c616413380f601b422481330c9e111c6548c431942056c02d8aa519461b8433f8c15014616d42db86910d2616843108fb9203d1b8606785010a0a40f424d8c5d044e304a327c37d06f22582223c133089201ec067905d0cfe1b845fc806d02b2028c03d9075195e2a9402d85bb0cea193c2db86930c42056403d806d019e3e9c5c9844708b6317c829903d068e0e6c58b4c5f9f26319c1a3832b06b6317a83ac5b70d26173c2da86910b42056403d806d000a003c0328137038e0a7c83b46e18a7e14dc66184bf1622296c58a86e109de0a7c58b903d18c1417603d80cf1dea1404282805b093640f482e8caf187541760ac806d045a304e6099045814616d434885a100ca000c0d4503d80ee07c481bc24d016904ce224807b00da0ddc6588ca91942056c5528395194619fc60a80a30b6e1a4c2e78621203e003c09b82a70265407e852834718ba0d741038b889f73001483a8064996301ec8224b93999631a41a3820706ba2e4a615c22d015202b4036835906b60d746588b8d040e0134630909501292dce0ac806d000a3ee40328c61038e417c615444980f614fc29b831508923bd425f8b731886337c60a4b73862a112477a867f06f601b40ac8b7301453f46852835d1876081c5bf4fcd894233925b9c37b062a3bd42dc86830c3216d4348862d00f630545b9807906a60d5c1ac82d5073e3f3418c4b7386f632545b98318995b0c5418b831b05aa0b6c2d68fd9199d112618a807b0a7e14dc2248ca91886056c6568c151de312fc66fc4a31621) (ReplayFast.packedGroup 6 0xe441bb80ad019e056c5f58ccb188e0c6e7af813f179a03341358fa8848f000406785870636091c8308c6517be2c3c03a8f79027e03542e48f4b0ba7031c0a945c980022f7c7af8bc300ea033c09f80d51746047401a903107220e5c1ca816118d20ae42cdc34509f30f8c0318447862e0e1e7be85a0869b00040678be518ba01d47d842478636000406782471dea1414280805b062a126c81e8f9318ca30ec0388379045a43dc0998c12848f0c6c00080ad07220e5c1ca824705720584099822d05950c6e05c80c117210b2e03883770002028c2dc86830c32056c5f68c2b088e3d7c7da8bce857300040678be91f623182123c001019e2f747d88c3a82c300040678beb1f62318a0add031068204aa099c15d02c22f447af8bee825701c402f80a3093616d427e86910a0e42f202fc0710b36430a000c001017e030463e8b7300bd01ee6218c150a7e14dc25f8ca109462c3202fc001018202e405f807b18fa32945c8829f114a000403d805f0e9d00368398a78800304ac00680012006336a095c00d02660ddc876400d826601ec123800d02b604ac474424583960ae20adc00d048e000409980cf058e0b2c10f815b04ce01b4625828321da2f3c27c8c2b01a2055c7d4415b848e0b2c10f80cf001a0b1c13382c50592000403681cb1ec217842ed86510d2216f42f880a3048a056c2838c2b0a010b2e00682470002033c1638267058a0b2463280771f223dac0fa8c4b03ee05c40e582211f0d00360008ca518820034830800118c90a767f68c54826f07cc0fb8f5a801b04dc123800100f6312c0068ca4826f091c0008c4b18ca3294116807703ea07c40ac817103ee04da123c001026631f2000c13300020ddc1bd837f06f243b47a94087853e09ac4f6400d83960e1a000c13300f616140068519010e3054000850d11ca04ae0e58fea80030004099800d010e07e460a8c91045e01b409480cf187e04ac051815b0ba60fd4640412b819e16e434185dd0256316403b81f5058e307c0b88267038e06ba095caa518f201ec26b8c8511c5021e00680870266161428c807b025504de03680a30b721a0c2ee807b03963d7483781ae810f04cc2c2800d0a3201ec6398c87059604cc03b8f91187e077c118815900f601b40fa8c1f02e2071c0d48b1509de2c5a006c0010266033c00682c7010e43b413b8c00810f04cc04390ed019e0b1c133806d072e0e546228cbd039608840ad900501463ff4630400d800204cc03d806d048e0a7483090ed02de0e5c1ca8c4d19423184051829f0b6e1a4c2e785eb026e0034860429d8266161428e8001048e1404099807b00da02b41cb8395189a3114650822d0396028c2da85b90d221a0c2f885dd053a126c27e85071eb609140fb907303e2099c7b08c60853b31147db90ea848f04cc043cc77072a43b2000c13300f614fc29b8585062a021c28c800103f2305425f822319be30fa000c1330b0a021c28c807b00024184165812b84463052000c1330b0a021c28c800100f601b433f812b0146056460a822318e504ae33f85850a32033c2da85b90d221a0c2d086190bba32b41ed84570256088c0ba805707b6033c62a81750396019400181af04ce0462095c3150a6e14fc25f8c3f19be321a043c13321da0006099807b0b0a04ac830808703f21464165800102b2313460a8c5d071e143465184d71625000603d81330256418404381f90b0a1464165908300da028c2da85b70d221a4c2d085cf0bd6091c14e807b00da04dc52c8001001a019411b81e68597418c52d42478b0a146462c8c6d0447143458b40878256033c1cb8223189a021c7cf422387220e5c0959061062a04cc03d80cf0a6e150411182c5058e0b2413382770506100412382cb043e0aec57381e5149d0b2e099806d014616e434186190b860c6c15d8c99069a42aa15dcc8107c62f12123c31518d2318c5e182db170e0f8c2e4861f062d088e1c8813300da161411190930bad088e1c8812b20c204cc036858518ba316411185d682570c54099807b025214fc29b8585048e146425f822f025605640ad8c15162e14346398c3f19020aec251838f161a135c2ea42bb987e307c5c984a3038e1662095c133048e08bc03680cf014604ac2dc86830bba0aec1638c1504ce3ffc7f542bb8266091c117812b026608bc03d82bb059632bc62142cb80da072c82284a318290aee6578c72845f08bc60a412b8b0a04cc0568129048e04ac0f881f502f608740fb802d00da028c2da86910b4218b41658621057630dc62a462186aa0d641b3839f0a1a32d2095c3150a6e14fc25f85850a3204ac63642cb987e307c8688c86848f04cc0678397048e02740ad8c4d189e320416282c703960b2413382b9216231a215cc0ad03ea07c40b881f71f0d091e1cb813300da033c15c82c704ce091c6278c81039608840518ffd1849091e099824703be0b2c2d2cf97044e30fa165c247019e0ae41638267058a0b241c8813300da028c2dc86830c321774165834d218e311a1a6c06d014616e434186190b6e1a4c310807b05b6430c1a6849b0487090c0f18a5a859731e416d831718e20f8c7f78bc4848f033c15c82c505920e44056813300da0b2c0fa81f1005205ec0fb8c25186608846238c19006e074403285a10b4a1a4434186150be6430c123849b204930ce0588133019e)))) (q (q (q (ReplayFast.packedGroup 6 0x2fb215cc001000a0c6c09980ad0256033c33f82b917da3d7c09f8029019a03540fa8fdf210a175a18dc0ad000240c40679027071e2fb4663813f09ae00a482c42b98a6e04ac29f8315097e0014000854119b62fb46258cd309463d7c5e7840107c62bfa0adc5370a7e0c5425f84f9063500161bb80b1015a04ac00080cf0182001415c81330c064184844815b1ebe04fc01480cd01aa06f41cc833d154a3e4c5e58bad00de04740518605837616e41338f9c87330c941cc46038002001415c8133025619fc30142b9815a40c406790ad21ee0e3c15c84d7196d180e0608377015a033c0ad8f5f027e00a406680d503ea175c19e8aa51f2631145e58bad00de09ac08e8fa08baf0ddc818816100de028c2dc86830b86175426b8c47179a0afc5d745d597ae2ee415f8c5482c30ddc056805d02c230ec5e1807104d6028c7d28ff882b703041bb80ad000240c45f48bf3154a40645f5905f040e07c40388bdb16ee07dc051803706ba3f240424005816202b40959031019e056c7af813f005203540fa9089027606f424d8005071e16442e9c0c106ee02b402f816103372f345d780fd80de00d408e9040800b04ac0ad8f5f027602c405680cf027e00a40de81bb04ce126c0fa908901820ddc0008133033603f403780a30b6a16e434886830b42186418c80051e1e018a0cdc3150732000409980ad019e056c09f802903ea422406a80cd1ebe03041bb819b00de028c2da85b90d221a0c31686190b86180c5e88ff71765066e05680cf02b604fc01488c0827702b4067813f005207d406a80cd1ebe40c42a18537051604ec1c7819b0b2305745eb8bcd053b135c5e1419ba11203041bb9031033613e403780a30b721a0c2e1829d09462f5c5dc82bf84d63fda0cdc3150a6e14fc25f80c106ee017c623819b179904ee7af85430a6e0a2c18a853f097e02b4067813f005207d484480cd005603041bb8001206204cc1cc835506b20afc09d80fd00de028c2da86910c5a0e7c58884ef18290afe18a85370a7e12fc6708c4f17a2128c0cd413ba1120304818813b09f201bc05185b50b721a44341862d0c320e7415f844517ae436c62a44f998da128c61d413b862a14dc29f84bf2112030418d806f02750c6e61d8bc3033709ac517415b81820ddc054800120622fcc118815b20c23e645ef9019071e04cc05185bb0cea181414c90ce82b700045f98231062a03041bb90310a7e14dc25f8bdd0946066c80c838f02b62c420cdc00120be081c5ed8b77038e16420adc00117e62f7425183150a6e14fc25f823101820ddc099839917de1b8c09dc0a30b6a16e434886830c5a1864301412b8002033c2c3908502562f9403a8f79027e007406a819b000240bc5f28075019e04fc06a8bab023a40741bb8391072e0e546518ca919420b6c27c412b8002033c2c3812b0ba604ac0ad8001019e166c18d813b1dea175487b864e8277140400080cf00b2423c7a58f2117d2093409d45d582561404282849b02b6421400080cf0a8614dc77a805b21ee40f47908133001a0a2c7af8bdd17e208b40e783828637140418a831b1de9166e2c3858500ea01cc03c8b7706e21b445f5431b800201640678f4b1e42093409d8bd88257056c00085370a820e5c1ca859b02562fb46158f5f06362f3a2cdc001072e04cc1ca8377016202b484280cf05722fa403782291ebe04fc0518bcb019a03542dc8bad0d0604742e181050bae09ac622412b80020e5c1ca839102b614dc2a0812b17d6332c7af8bcd06371004602412b86364184000839702660ddc05880ad210a033c0958f5f027e00a406680d5037a126c861805f0c3608a433a8c6917862e8c2e283e31ead04ae038831b20c200041cb813306ee02a4056908504662f7c114812b00be028c1ac835b06ba126c2da8be716ee13f4348804d012a16841258bf1208e3d540ea8064863700041cb813307220ddc0569085019e166c623816117d6332c116806f0635166e000839702660ddc05680cf0b363d7c09f802903ea17541148621845a30ea2eac2db00e2421402f80a30b721a0c30c8bd5062d166e000839702660ddc8428bdd045a017c165c4a117e1056e8428001019e161c0ad8be500ea3de409f801d01aa066c000902f17ca01d4067813f01aa2eac08e901d20620ddc1c88397072a328c654859b1941056e8428001019e161c165815b0ba72fb4123c0751ef204fc00e80d50337174c05a415ba10a0b2c00080cf0b0e056c0cd908f17d201d47bc813f1e9603542e9419ba10a0b2c77a8aa502b61404282849b048e08a40378001019e438c099864f014616d4348862d0336304c623419b8a0e42148188341073d056e84282cb0a02141c282849b048e08a4037800106f6066c09980a302b616d42dc86910d0618b430c90b9073e2fbc665835900ea0d4a165c001072e04cc1ca839106ee02c40568247045201bc06780a30b721a0c2e182cb0bae17545f68c2b1ebe04fc5e780cd01aa187e1f18f571761175e00080cf17d23d7c09f8bcb0052033406a8bad023a428c08245d58002033c0ad8beb19963d7c09f8bcd019a03541f18f57175d0b2e123806f045200041cb813306ee028c2db86930b260e541c880ad0baa172462582cb198d175603780012062033c5f48c45196e04fc0bb8345019a035400980351759172600083970266) (ReplayFast.packedGroup 6 0x4fc0e580d507310026002806121de04ac5528079019e150c29b854100123d7c09f828b00560d5c09d838f179e312c669840104d60f8c50e4009a1de04ac19e800117e62f845ee8fd3071202fc0e590450b3200240d8412b954a0004067839120f216b401582df1e822f9c5f08be917ba2f7c01c80bf039601942d086910bb60b2c7db4061a06204ac030906105723d7c2c8812b00c2418415c8075019e04fc06a800506363d7c844815b026e2f345d78c63006a04740378c2301460ddc6688cc6826f04ac0309061057201d4067813f01aa001418d8f5f211201c409b81b5014504de8189061048616d434885a1026e135c0b08ba2826f16d434885a102c22ee2030c15b0256001433f81371ebe0d34002812b02b619fc09b8075019e04fc06a831b1ebe01841d58fac80c304ac33f800502b604dc7af85430a6e0a2c0cd8061036b0e1485a4061a04607dc0388075019e04fc06a80cd1ef2050418d8f5f014616d42dc86910d0616ac2d085c30baa09a40da908d17822e84040811d16fe01841059012836b01c405185b90d0617742da86910be216ac0fb9031039609047ae84ef20e606a40da8341000605cc1358085177e082c5ba4269978a2e9c15f8c3e833701d4067813f01aa03347af82bd05e904de00080cf17e60ae45f08beb17d22f740388385026e057409983f5177504de0e580bf00ee000481880a30b6a16e434886830b4217c42ee819b177609ac59b81af09de05c409b419b839602fc03b8001033600a40f981f7048214345f6419b819e016c089826714fe06ba0adc12b000a40c40ad906105723d7c18d8591057201d4067813f01aa3d7c84483151f1209a40cd8c6284d3422403880a30b6a1a442d090311ebe01d4067813f01aa09a4136c4d71829090e14e8bd682eb31e462c84d7190d056e09580050b263d7c1a68005025619fc2c98075019e04fc06a80cd005214dc7af831b062a15042ca85ef025619fc002859300ea3d7c18d80cf027e00a406680d50b2a0c547c4826d014616e434185c3063a04ac002867f0b263d7c1368075019e04fc06685430a6e0a2c18d83151f12056c121902303ee05d2136c5410a6e0c54200853f097e01c46678bcd19963f641f186de82eb072c18a85370a7e12fc0ba8f5d0946299c15b8b36848731e47bf8bc5057601c47f3415b8b2601d47af831b019e04fc01480cd01aa165418a8f890486056c1368c7900de05dc7ec90ba8b2b07d42eb4593862a14dc29f84bf00022fcc5ee84a3000216bc5f0439997960e645d643ab988e2f345d781cb073309ac08e85c0869b05745de431b817e2ff2121c2db070201c48778075019e04fc06a80cd1ebe028c2da85b70b721a4434986830b42164c2e185dd04860c6c18ecbc117423f947ab431b80ea033c09f80d5019a3d7c0bb8013006a2e9c5cc81cb04d63d82121c075019e04fc06a8f5f18b22e8c5e18243187504ae095800521d904ae0028001019e02b40588377072e0e54842813300be3d7c09f8029019a03540fa816f025631dc65b8bcb175a01c408e80a30b6a16e434886830b42170c7ed810521463112095c005015a033c02f813f005207d40b780d51ebe00041cb8133016204ac0de849b063505be849816f18b10c6e2e98cd718ca331c63e806f1f5509a68428ba31786058601a9070825702b4067800500be04fc01481f501aa03347af8001072e04cc842837721de058403780a30b6a1a442d08269025631e46238bcd04862eba134d08518962f3c5d88c7d048704747ed412b85b60ddc00290ef00020e5c0999085015a033c02f813f005207d47af80cd01aa058403780a30b721a0c30c85430a6e0a2c81885d30b920c5c24d907304860aea02fc00117b100160009031019e04ac0028be5205e305403a813f203a00ac06a8bab023a017c037822b09ae328c1ab8377071e4214654815f2081017e1a680058256033c2c38585000a017c8308247057201e41a983571de63d2a02fc0050002033c02f826900f22a941ab8be9005604fa134c05f025619fc00280cf048e09a217acbd718da31540ae826b0baa171433a85df1ec2073c67242bda10240c2136c001026601d4067813f01aa03347af8c6d19c21754037907b0b8a19d42dd8595014509a60009031019e2fa45f98bdd17d60ae402d8071070a417c103903d21ee2f6c5bb813302e6071c05c81a909de242a02fc12b0cfe001400080cf00be115c1ed82bd067a01e41a9835706b200b401582d505be3d045f38bf317ba3f4c01c8389063a185430b861d0d221a4c328860b0b26178417b82f503ea000481884711f322f7c0bb8fb71ffe004c0e781c704da09a41d58fce857b0014067805f08ae0f6c22a8315025619fc29b854106363d7c15e431b862a3e240008bf317ba2fac15c84a305b6417c18e8bdb0c3a05cc0e386510bc206c202fc537025614fc18a84bf0cfe001400080cf0266017c19e807906ae00ac16a8f4117e63f4c1c483190dc6186434185b9210d017e00280cf00be091c18d417580ea033c09f80cd1ebe00040998bd702ea315413585951fcd017e0958001026619fc00280cf048e030418a8f8900022fcc5ee8beb0946017a123c587048d0ae600090a6800b40c400282b920c20e645cd8c6509ae40021ccc0b102560c6c05680cf027e00a40de853f0a6e0c5425a431b8002)) (q (ReplayFast.packedGroup 6 0xd0c215824309ae0d140688c5519c242b40bb845707b6437c08485c50b8619d434185970bda174400981e7026200c403e81f7028202445cb413b826e021c8538537000214fc25f815b16be328c6218ca1182a015406484a309ae04ec03d415b8a6e021c29f84bf026e429c2a1812b05160a7c0ad8c47179a333c7ec826b13dd056e09b8087214e150c29b812b0516056a0b7c26b17962f5c121833e82b70a7c0ad816197f2057e1358bbc82b714dc29f84bf13e227bc26b8c551f9a330a0a3c00116aa2d2480d8b70826f021c85385430a6e04ac1458c5d18762f0c13580cf062a43dc09b413f88ae0fac7774137a1222882067c53f0a6e318425f84f9053627ba043c5430a6e04ac14580010b0e1614043903117ca2fac5a58bdd17be2eec5f68055019209ac0678395016a01cc09f859a819f2f745dd826b0a6e150407e8be908022fbc1f1829913d5021e0958137019e016c18a83950a0a021c1938456810f150c29b828b0b0e161404380c9016a01cc1b881471946425c65286d11711051e14f86bb0d921b2c3618b8b068209ac62340cf980603f406740878a8614dc145800116aa2d245af8453010d04de2a18537051600042c3858516ae31746318c3b17860154064826b026e0e5405a80730d821afc09fc37106821af209bcbc30a6e150407e8c61080231a41f1842b142504ae09b812b214d04ee531812d10963f0c034409d853e337404e8ce08257302409b8bfb02560fd4601829f0a6e14fc25f8c1509ae4364531413797b22fec02b8001026e3bd41fa813b16d6032405a801500022dac02b8068827742bc7cd413797f60e5c095cc03019f302404fcc0f013b0a7c84d409b80022d32030c53f0a6e318425f84f91ee1017e0208f76801300241148227188500263108c5c800b10ac64c4001819e00140308001058e0a0c004805f1fba04ec1c7824680bf00240008137000900260028001019e0b1c13b82c505a6017c00080cf20c2091c0ad813b072e3052000c0cf025601e4000813f00560d5c1c7813a800304ac03c800900c2026c04e80050002033c5ee8be1013e2f7c16282c703ea0b24133802d048a0d5a04fc00900022f845ee81cb02562a945f4833d00c2027c04d809d028e30547e985991f6d051e030809b013a00140678391058a0b1c28082c904ce141c784412b819e04ac03a813f005207d40958147182a056e8188bfb09ae30220a3c009202a04ee7af8061177a057c607412b8012018404d809d000a00040678bdd17c2072c09580771ed607d40fb82c5058e05c47c6412b839600045f580610136027400280cf05722f7c16282c70592099c7848f630a0e178428084fd0ca20e5424d861d17da430c5f440fd872e3bd2030c00500c2421407e812b026f04dc0fc412b80c2421407e80cf20c204ac0ad8247072241f2095c0cf000a421409d80fd80c201e40678009025604fc015835706ee0e4411780fc825701840048aa5000a000429f853717ba2fa45f081cb044204ac60a84bf0712128c1c186ab20090186842800500c2033c1638277058a41840a382d300be033c7bc800520220b148188587048e3c3c5fd8153045607940f08c150e9e1c5c1cb808f0496119c3a48755202e1d420a3c00500c2033c1638277058a051c169815b80ea033c09f80cd00520014163828320c201641238f0f17f60ddc03780a30c0a2ef20a3c00500c2033c09dc2c704ee00045f14061800a150c29b806100be3d7c18d8105a09a4084166828880c3001406785430a6e018416282c7020a01d47af813f051200a416681f50b4a2fea082c005019e0b140008bdd044240a45f04061819e018403a813f005207d408280092062017409d8c1502ea0e241c28fe909ea13c47c981cb1162078c785413b820a0ddc00490ec820b018407ec075019e04fc06680291ebe001416381f504ce3c3c5fd806f014616e434185c3020a2ef2030c00900022f845f58bdd00c20de45f64061839600045f58071000a033c05190050b722f7c34185dd1faa0b1a004c0050002033c2a18537058a0b1c166902d0511001660180050002033c0308079154a002402c906102de04dc07e809b013e04cc1c784570b5a0d4c1a683db05aa0d647af8be117d22fcc18b8bed0c2a0ffc0cd40fd954a01e419e8001019e14dc2c2854101fa3d4c7d68be91f2602fc7af813f00de00ac1ab835506ee0e3c1ac80a3197614644b084010b6a14341118691160618b422283a081fb2a9403c80cf0a6e15040ad813b1ef204fc18d802b019a03541ab835506ee0e3c1ac840102c203f40da8147014506d62da85b90d221a0c31685c303362f3c30f8cd2833714341cf40fd98da2f5c07e8bb882c305048188c81178a0aec5d38c591f6600d408e806f03c6415c4af808f170904ee00080cf17c22eec7cc8bf3017e0e2405185b50b7216f434886830ca218b430c8677027616b416a831707b60f8c22b8bee82b700040678f5f17c23e645f980bf0712028c2da85b90b7a1a4434186510c5a186433b813b0b5a00ac16a90b6827700045f9838917c202fc2c2838f17da14645f784f7044504de1c890ec8013018455280050002033c004809b013e04cc1c784570b5a0d341ed82d505be3d7c5f38be117d22f7401c81cb088e0192004c00521de01845528079067a000406780091f5a2fa462280bf1ebe) (ReplayFast.packedGroup 6 0x40cc096800500d2010400482c7016602ac1618f4f0b0e161477a8501065a092c0674069971a3052002c009002640cc5f180130b0e00240a7800520660b1c09680b30586316c26b8c150a02092c04e880b03c61f3a002c009058e05b48198004802700240348f51021203240098077010e07d202fc00517c5004e084800900d23d4402f80130b0e053c064886b201a410a02fc0091ea2017a009c0090a6e150c034828902d2004c1fa80fd21023052009cbd90b0e00240a78109019201a47a88013181e10ac07a86a48027002452a8109019214dc2a18069051205a47a88071016a0ddc5fc8c0f17f62de4113842b09ae30541ca80131816301c051835d05b616fc1a386070c4d00360068b16821304b4034c009059a0b1405380af01560424034409f8d221732034c009059a0b14053809b04a202bc7b3858500fa086a004c009013604d409580550b0e01a47bb80a7013d04d606a90391e8104ce0158312825b00045ae412b808601d42c3903e819f0dac04a409f82a63de2004cbd918060024604407b82f2069a004c009013641845fd829f00f6027c02c80690b0e029c05480ce80f7161c2c2804300823f0c023900d06e6202c4068341100d018619383fc8027302c05e8b7880132f640048c02801b13bc58840099812004c0558009001a150c29b812b02d60a2c03081f100f6082c5fc8bfd177a2fdc13581c5113901862a1853705162fe45fd8c15177a09ac030412b825a04aa009cc09002604b6004812c825f00f404d40f590d6403203dc0770b0a3e040f8401380120034877815900da04bc095809b00aa004c03980c5016a0e4c5fd829f026a03d42db86930bd601ec0bb8cc918a901ee13681ec80272fe4004800d025e161c5fd812b0a8614dc0098177053e43bc0ac806d072604cc34985b700f604d60f58cba82670a7c03685eb1992079c0fe8b96825f05d48318a6a801b0024006812d8b0a01dc0f881f502f6087400f80191eee026a006c00d0166140400489f4801b0034604412b8012026c01e858504322fec14f8bfd1e8e24cc0fe8b78801b00345fc40f586f23f8a01ec04100aa3dda006c009013643bc2c3800d007a0e5c067c45514d2115a01ec0c502b201b45fd829f02ee033c2db86930b9e17ac0f381f71f8a00f40a08135026203445c540cf981601ee1bc80a301862ff201ec041018a01cc02a85870a6e16142a08fc5012a05341b580d306620cb47c5400d8012161c2a185370b0a0dc40a7800d072e004e22a845708d60fb4145812a801b161410c8bfb053e303c215880b147e24cc03f8b78801300240558155001a2f945f58bdd00e208b400990a717e6417c10381f1070a2f6c5bb81f7007a033c03d80bd17d9033e1ae8bec80272f741168beb00e2055405980ab0a0a2fc45f6849b06f2004c82f820703ea2f6c5bb81710392033a009cbeb17da0de4059850509362fc45ee80011696055407a80bd00262dda07ac22d00022d2c1c181c900fa2f6a067c0bd035100360068c0280fb0114788401380823c42006cc09001202ac09781f5005200640f881f70b0e081c82f8537001a004c03681550a5e14fc2c2854100fa0dc428b84b709260cbc196857b07a2033c2c3814f01ea4352067c5850a2e336c5cb8ce506ba2a7a04ed0392019003660480090166140405380af015600042c385430a6e1614067828b025e081c0f881f506e2092c00c814f001a057c0348b54801b003404e812d100504be2a18537019e0a2c0048013025604bc14f8bf9014e02bc000813304d63d9c5a441338b0e161404e836b065a026a097c0a7015e00047b38b568257161c2c2837117f60a7c0b0809c819f002405380af0156033c084c1f5003201a404d40cf801205ac04fc09f17f502764f889ed068227a2009cc030012004c0598ef5199e3f6429b853f097e161c8668b11053e04b4631884f040e053a009c00901663bd429b853f097e161c2a180130516042404e8207029e058406790dd1982033e4f78a1f025a1ff204ec5370a7e12fc04e80cf188a30ec629829f09ae42a2084c5370a7e12fc2c38c5517ae330c1358ce5094227bc50f906d025a081c0a787fc819f09ac0b7829f178502760678061853e4022009c00901663bd4055816b02560274084806118d100260048001025e2d2a004c009000204bc5af400980da004c004807703e207dc103905f02b204bc000807d16c904be0048077021304240fa407d80022dc41c2807c82130324084412b8a6e14fc25f800116aa2dc45b1845319bd004e004807703ea000409580a9002604245a54013801204ac1ca80a900ee07d4000801302122d7a095c07703ea007c81e8500802701b4009800900ee07c40fb820720be43cc0958ef5015201dc08481f48257000403e8b648213007c043c01900d101f60008b5516d22d445a2822d007a0d7405e807ba0d20212004c53f0a6e002400990a702b2055c6268ca31886317460a8bc907ea135c25f8ca100f6128c0978a62802701f45f2815d0266004c5dd407d82b2055c6268bc900270fd407e40099f3204ac04390a7026e04ec60185430a6e0a2c14f8009188e1d4c5e64009853e0c542a18537051600240a380c90026042403e8a570486135c1358c5480fb0c5414f81470192004c09f807c82130e4c657807d88562e2c1358c4e80270a7c35d89ed13e2))) (q (q (ReplayFast.packedGroup 6 0x3d0420083e300021b72352c68d0aed1a8e2ab85748d43089c7db469f89ca163a34ec05501fa02c402c8055004216b434dc0050211041e0fa8684800f186c7de8f071f82001c083469988ea07b2348c5450a720ff225ec6911a5912e625e853909710da61b4858e8a5f13ac297462599e6339c0a18d0a820313840e140ff820203fc31245658aca0a340ad469781d60f0a34ac25b08de16ac2ae8f6c8d27365c08e8dda8d23071469c46538ca63c6a345ce1d1a2e073c71e46839b7a33e40e78db08d03072c0e38e488cff13a40da467d88ea12ea329c6410ca5169607585a48cf73bdc00c81ba8cef03e40798623887a0582194c39d065218c2307c60f0c4519d605485048ce7060c0dd466d85d6152a335c01901e506de11381b68ccf107c232466181aa3d02326c2470c99196e32d86610dea03ac410466181ce03b43b6465b8e5a1f9407489ae8cb3369c6d583e11b1119461d7856b0a95193e2128f3c8c8b149c132464388e2121a31ec43908cd148e26685230482122428f85270ae63cd413245238bf21a3413285230ae518e627e8c148c5f065413285f90bf6090413484890a4a0efa316c58d029e053402480948c5711d40e1462989de11cc26c462785f60c240174133802e04ca310c04d0131182e07282648c07182c30186ae8c3f03a42f041558842055230ec61d1ac20d6c6ae461d86ba0d7c6fa46198ac2056a305c2a50c15185e13483bc8c2b01cc011801500ea03e40a8461389c2163a306c3411dc1182e15186ac8c13108c0b04607848217e22edc07300ee092c2ed46058b1a08622f7c07300ea17ba301c2af0d6101862b380608bfb11c424445f189a615ca2f7c439029d175e17a85d68bdb133c24445eb868210ba2f4c4131e5917662ec85e90d3603b434e45e981d2039c35a45d98d321a7c07586a28baf175c2ec86a08baf0a9c2eb45e1874e10241df43e78abe040c20480e907ce3c941df45df8682137a2eec29f0c7d0bd60398023002a01d417a814a8bb7139410c43ed87020fb22ecc2a30d3d05562b181548baf0ac435845d58286359a2e9c181037917460268094830f061c0c4854a8b9f3b8420584450b9b192432a845e8077360c01d8dc68b9711c477545c99dd215ca2e2c35d06b6355a2e1c5130b3a1a322e0c04f01f101b60ab80d100d9020682a80808b7f014c01745bd88f6058e2b4854a8237058c06d811a8b7708442dcc0c7012916de21f808f02a516d62da85b7110e133c4ea45b789a6133444045b593c6221426889d28b632664157893e856b0ad416745af880a18e22d5c46f091116961d38405077d166e117865c8b3311bc7e740fb886a058207bc0fb002e03da2cbc54d1e4e165629b858e8b2715140e1459189c214722c0c53f0b1d15fe793853903d915f631b865f090e14941de457b8a9e163a297c08f06e914ae2b584008a330c1427cc3af02dd13de182817489eb0ebc0f044f18616066a25fc4071e7112c632a845c89570c1478b420785ee081c317449981e2057a24bc47908ee00ba24ac42308c9124e12582d08923092c28c4433875210ca229c0170345111e026809287ff3f5c30b43f5818202e405f8d7687db0b6c18c838700c90fae2a781a687b310e40a943d78082024a09cc16301b604e21eac4eb06e50f4e05485008227058c08943d1817a00fc1b0806a877712ac258854a875711fc2a54399887615442c7438980e605421c2c43d0b1d0e0e1c9800c86ef013c550437182d6044a1abc20f0b1d0d56272821a86a705b477d435188360ebc79e42d785ae0c5a008c1b100220c620f4c033017207a21a6c50709a90d262a6858e868f0b74006434584ce3f9a1a1c2130b1d0cfe7b7844886533fcc032431d808a3bda171c30309ce3c640e1426d84da07e20f4c0810b6207a2170c2e305c2152a18dc0431ded0bd607c82d5887a053a165c54d1dfd04c60278f0c800300042294085809e068a036c06d026101ae035808483d301bc0f4408180d60202038c0710691020e0358082857f0e6c1b142bd80ae21aa15dc68b0c850ae634a8628853f18242fe429d8c1217a214dc6090b9509de32d865884db196c32242698cb618f2123c67b0ce5091633d866a848719ec31542418cf619820fac69703e908be34b8666845b181c33642238c0e184a105c6510bb1081e349860c83f31a0429541f58cfa14aa0f7c07703dd07ce2a6858083e3013c553409980e6026204ac073012907b62a78492837701640dd41eb80f20d420f3c07906a906fe02c81be837b01640de41c180b207020f2c07703e507862a883d28227015c089411980ae046208dc0570235024e0398092812301cc048409780e6025a08bc057022d045602b81148387153c24841b58a9e12620d4c54f0929066e2a7849682eb15441ec416f8aa20f520b0c55107a1057e2a883d682b715342be41558a9a15fa09cc075027104f603a813c800b0cf4002414780ee07d209fc0011fe104ee2b08f26826f01640e1413580022daa084c00116c904160008b6281fb00045ad40f580022d52067c0011691028e0008b46813b00045a5408780022dba034c0571ee5017e1dd873a802713ac1b5400d80b60ca2002c0090a8614dc0028f5f02090016818800900260b1c05982c3000a3dac12585011e7e3054006800900260b1c0b6903300bd001681880090026) (ReplayFast.packedGroup 6 0x28ca26fc1df09bd316e21c846a89bf0cf426f4c59852e0a22574c3a9074e2ba262ac569096d2dae0cb8b6a98a710e45344c4f8ac22d5a626c0a908ad312e21e81e08da3159c2a5847b88f61b42623c40f0f251a963528488929f102c208894e89eb106c27a4c4591120abc43846a584821a92620cc410aed310e2b88c419dd217f23bcc415080e1de261fc6410d0907e62af825b03f1049e0e3812697f72fec595462f899e18ba61dc4cf04b603ac209862e986f3c7412a4ba792d60abc4eb4b7596ea0abc5d34b7596ea248a4afc2af12bd30ce2028b44977710fc5dd45cd881a17347704c2b823a37aa612c4ef13b91c0e0c98702984706b43a9499b88e61574277864d835a129a26cc64d09b1250601683b886c70d041b1428f851e25044cd428f85563cba0aac28f02a92f0e1d684451786414260fc51d00fa0cda60cca63091930561fd83fd07261152609c14d029e012407c4c0f80a6068a338c5550ce218a25dfc0df022d194e329845c8dc32efc770438f871e1b82605c3b50a95302600c802901f1301e1d684451e353016177904a98070d043144c01861206a25fec18d05de06d25fdc4ef16492fe61c781ea97ef1a3412284a694af11d452b4bf3825205322f4c0eb0bd12fa62b38be88e4b104c3924bf1864e0ce25f7c4750351295e1938a5697db138434c4beb89c206d25f4c3270975251e157894697cf090c31d4b8b855e25320b1c54f08ea058a5c4cb8b17112f9655283f697c72b3420b877697c315642aa8a2e97bf272422289c497bb134c444460d8c1a27125ecc4d30996276250cc09502a5284e50c89f90682284a5ebc0a908a10e2603a838897ab02a412a4bd1868212c2176c2ed005d184e2a786128fa70ebc21e87d2896311142588ee0979f0ebc3e943c58a760f147934bcd82523b9a5e5c46d09b129562738a54979305fc0d14bc589ce3bb25e1c64b05763c6a5e0c2df03cd2efe15d864a977b15645184bbb89c60d225dcc2af0f9921960cb819510c92e265c4899e976715a423e854a9763065c0ca886e975f248c5d6c2b30fdd2eae20d89c48dc71b8c3f6466d856219b25d3c19311112e8e270862a9743159c2a548eb832223aa35dc4e10d752e6e27085169733138c28b449189ca12422e4c5c90c85185e30b8662972f0bcc2194b0f961e15c25c9c0eb077d28de51b89e097170aa45c54b91855229ca5c6c2f30af92e2e157894297130aac4904b87970e251615482af12892e1e4918b85855626825bfc01b1ded1c9e496895f02061c9a5bcc0e90e6d2dde0c888cc8fbf245415987de8cf7032433d4b75832a21c23e4c2b10f912dce15987da96e308bc3424b6f84b615740fa4b6b832a21825b4c56905112d96236818d03d92d8e2b18f2692830abc4a04b5f82062d7631f829b02492d6e0cb892896af109c7934b478aaa2d1a5aacb4d0fbd19b615787d685d30ba43364b518d3212e436e8f4c8d7700b400d86ba969b0abc3e546bb85d60b7c35d4b4b8096024a4d9c233042d1bbe37789b294b329640f54b498c4e070a2d5c1950b552d1e2618572968b0bcc78a4b378666011c19c4b138752041a587c6870c923b82586c0ef005d126621d830d093112c632484b094730a8c51c4a3b854628ea52dc2a314b519c633886890be12b9e07587a69597096c1324aa786060082550c0eb20692a7e015801b01f129fe53c881185460ac44084a798fde0a9c4cc410788e615540834a6384d2198a52cc2eb05be070a0c4c18902f607b252bc56709692956181862a949f0bbc3154a3f8a520efa50fc2b1104d27d61c8850093e31a1c2bb46518562215a156c2b11091044e08982ac8213042432849ef81da03ac37f49ed8722145a4f5c3b70a9510ce1d484331e520ef24f4c3b7021e14aa4f1c57d0d0d267602981a69327030c85f44bf874e12fa4b0c0e92069239600d81a691c7092c28e48c19e6e0f0a435c2490439212e1508998902713bc56e40d1826a034225fc0ed0aae12fa156c7ef055a2682187c30f101306840cd480586060cda3f4c24b01391bbe15888248d3b1a1c2b846518fd20ab44ce4609932a0a9c3f5452f88161da21f3c2a30ddd0d160bd81a686530a8c1588808827b091c314413585623f2a089c2a905620a8c402410985520ac440941058ab2261a068c993054e1fa2067c0c1065102c62a88650815f0e9c1f3409d89c6147202dc4350c11008621f852e803f036c089401d827a00ac7bc80b30b5a05940044001803e051c00e80af1e823e6402b8055019e0274068805b020a008405885ad02120e0434e805901ea0884000813508ae0f6c0ab80091f2a0d14163482187361172406c42308d5202e07585e08bdb06542f647d3883605823b6c53b1e4d1d56213846a8ea713140c985e783b616ac32f85e68ea300a400b81a68e9f05e40df41b7808a403a0bbc177036d1d267598ebf09ae3a0a371c2b1056624822eac5d51c051b7e2ad855716751b762b4847509690f5e06283d68da311f401746cb83020792364c6c90d961f140ca87d28d9706440c987e48d931eb43dc81970f5d1b0e21c869e8d831024206840f1595041e08385728d7f10fc0a946bd8876057a35dc1a303351ad61dc854a8d630ab411f46af83861ab62a2815e8d5710ec1d7815e8003110c05880af00b6015c02a8021003a150429b80cf0b5a)) (q (ReplayFast.packedGroup 6 0x10ba6d8c1cf03ae36c26b2c20103fa368a6b1c4eb1dd9135601984d51cc608b42d44aed9ac637f40a18d9295cf073c0eb81d51c7d2b6e0a18d6495a313a410c40ab815a02ac22b4acf89ce070a55ac4e50691276e18083748af713a42bd480989d20c4440449d58436270e06380928db7153c36d496385e6190a475c07d05a51ca647589b68c071ca439d80ed0dd9176e2ed860291d70bcc4d440bf818202fc63d41b382e6071c0d9486585622072414c87f1396064c48c479f90ca23ac4b1479795da236a36dc20d0349015e02b8c108db305cc36bc22103610d9e1b383128ccf112c33346d5898e1e5a354cac5082e1dba353c411082a1e2a2ecc82901d61fb225ac411082a1e3a1c4c58b08d5015e02b85d9096a0e222ecc54d0aa22ad455d44b58a9e153425a89c301d61e0225ac4d1082a1dea1c4c54d0aa21c1c464841511bd015e201854f0d4e0e2425a84150e161334261870f00ae1c3225ac38908061a9c2a6888701d61c421c4c4030d4e153c2a68389098a134426785d900ae2b9c2da40578a5a14c419384b50a660fdc1cb83fd02d6162473380568bb315343cf80eb13b50e2620186a70a9e15341c489d501d61e621c4c4030d4e104420a84030d51015e02b80e50b16154405a83890bb11aa62c5854f08d61e22353c54f0a6214b42a685510b1214cc35386a90dae2b4c36a84cb09a62b3c7268e6915a11aa6298852d0a9a15442c48533098a13442678adb0db21b6c7638ae28d4f153c298852d0a9a15442c485330d4e233435488d5099a130c46988cf1d8f0c9c734c3fd096a0fdc0b58397016a399e28e80c9067139362a78551064e2b3a55ac54f0aa22ad426888c88f0f1e1c3c94d578ad20a2a326c55d0c990e162a883848afb15f434e471f855e1c7a690c4e9043932a627481ec897b32a4017425d835a0972115c22b097a3482115c22b0396071c726422b9c8a074473342278456089c10f8e688c1f10f46ab407185b201c430782f699af010466b4ec580a205822f5c3ad0bd53a462ac85f09ceb0e5c2804e7389ce06d2737c43d02bd398e05c806496632cc47288e91038a39aa598cb3103a607247314b319c9207347204b2f887605d2480c9011ce63b142518ed092032404737849d1ce92406250849f1d8d23d647a8b3111f22424260890091ff23e4443819710dd23de0c8819313a923d659788ff11ee131c47a4bc9979226040c8892a979306540c9890e91ff130c26688fe965f132c26884d3165d2ce60228bc896632ce459984c916612ce626284cf167135be0e58d6e84fb07040de827d03053b9e01480f2870313443df431981ae03ca16dc2db07020c62031c03300c53a5e151893a8e4f1c9c03f8a050ece040c5494e71808a069c0d1884189d2070a3fcc7f90f6e06b44204181830206ea732c04301f10e361c682e5001938d616f8bf887170e2c1bf845c9c07139410b4df581a6045a6f7c169023137ae31b880a88bf111422f4d779e2a167c3514d6786f20e7a6b0c435092935766ae871f08221c6a392c9550e4a25926aec417082a25426abc3b102c13526276849097cf0edc1fe4be59e062f9215fc405057e2f9c78a4d418946127c7554d398cbe18dc2468263078134de05f80648d9b0c14274862a8d6f1adc15186cc84bb09741374d33860a0402696c11d1a311ab627486ad033534ae2708d17860a18aa68ac187028d334625981bc87ab023c1ea4755886e1d52187c4eb061d13c627384f086df13a4668436d86de16341b64d0b808a3cc2673c65f091933961ad8e3499c3141428b4cdf9b86350408e8dee90d7051c10d4373811221aa03cc07300f20dca66ec10f051132a664f8ca899b714ec29e80e299af031404a42ff88ee0bfc0e142878a8e14e41434cd38ad212ea668c479033e07b20c4c189028d2a0e0a9814f01aa170215bc2b7150531ce23c8cc8981715ac60546df8dbe31ca542c417150909fe13f854a999f39446c182011d051a4e3498d1299970a8c52249eb8ace27aa664c4e103d9146e33a851a8d771aec0f54cc78cea0942661c0a904a1114e0148452998339c46a481cb1d2d0006000814f02a601d465780d52022014400482df005d24d61578934997b0a948034cbb996a366265bc24b043932d66ee8cb1823a3452657c02d00523d047ba80b3189b16b400449a185120a140b4811490972684154884a97232e444d54c13814e313251aca351e82304a51ac16518250ade53882b7146932162b48c9f0a951a066428d1f0d023902656c28901be152a654c56b13d5327e12f8ca887e30fc41f4854a926b0a8c49a4c85993e3212654c261005d329e282851a994b329473281d71a5532960e681cf1a6d328e29083bc994305a41624c9f83a207146934c999a8a3a440e58e6a992b15ac1db82610a95324621e83b1005e03bc0f04c8f854622c2644c887055222f2643c2a9135528ee51d8a4c8f0f1e1c2228782990b398c3408d329473014407c499f933e0aa41508996933f28e44cf4a3b854626e2295c1110a55268651d89a0990310e41a440d781ae03642a54c6d98da398c0e78d3287ab10fc1ea4c7d852e0a1263cc0d5029d31de044814e98e7155457f4c71854622ba636c1cd03ae349a634c4390b1d319e1c9833898cb1344436437187fa0dc41fb4c638672318659b8ef698bf155c5814c5d8ab2) (ReplayFast.packedGroup 6 0x21bc11c88bc80f705e40db807a9b9f029477b4d9b85be0c0c0f541b78dba06f2062d06100fa06dc022807b091e3bdc062821880f7011403d49658c6e25926c6c04b034d359615382a30fd9356e0908e1a87ff019465880351aa90b5e16b83ff07a1116e71b845b1c751cce4e2840713711bee3bc86fb01da1cca6a9c2b10f99264e1bf89929a5f35946aa4d2d9daa142c74c4d279ebe052a39ac4e90e6a0dbc3134b79876603ca0b3c1671ef12d261cd8514936f106c07b47358e6a070a3bacb791a4e20ac07389b881c7043c0714735892e06840da46fd86de2d2207dc3af01f5176637e85d901d2039c4db46fd8eea1bf407687349a37095c10a4d199b3a34b46ef4d158a8e0e8a685c54704c22d22542c41515092ca6594841315c530fe14b83a28a6b14f429a8c3e8c1319443044c3f8a86152468a43e58aae0eb42228571187e0f92674c55914390aee21e82ba802307340084cdf8846316a16bc37b05ad2e160fb8b8480c702e40314cb78496380a658c0331cc5146620d85188dbf15bc36f4cad89ca32da09fc4bb072a1402002c3971dea2a9400480050bae0c5409f816d0451015602a8d0a986709846564a69823e32c221bc43714d12ece12f8bb2980306940d3817b0c092eae0278f30974308346b64b51806e07546ad44fb89c213ec1928b508afb0bcc208857c93c7278c2bb4b4188de30cc2608a630d792c3627283848933139c18582ff0202151423c8e6f09322c3212ec55d04b92cb60de867908f207b258ac24f0b21195e272824b0cae32da065c5610cfa3d3434c40898112032a1a3c33b068e0ce22e1c5c30ae5203621a880c960b11d427843f7864e159c1d783f6957b11bc3264a9d85e62d14531848695332cec5a084ef167d266e1818100927b2af420a8782903711d45d0476f87fa034c1b8472f820609ca351c4c913350e8e1d182888d130a8c49e466b88161a8a32bc1a5034e139483542ed81e20f34176464b884603e22e7c54704c2097c31381008b9b1e0423f8f1f0cd516b61818e72896318746f9449d99d2127407480ed0e5d12763b780e71361117e2d6836c885f0d3c19a4151809e012c0a843cb8092024a15dc42f07960aec20d8b0485770f2c15d841d056227121e5c2bb079610ec21a83db089e117c54c8a9d088a1d9c4d580e71b35117e21a845f085e12741a08425165a1eac22285cc893b109458c445f885e109459f442f886a10bc5938b150f4a117c32b86891dca127222fc40308be127620d8b00885f0aec21784b106821272217c435057610bc15d85cf05622eaa2e7c5cf093912c621d82b11355127615889c8885f0ac44e842bb90a60aec4248471086a10ec40d883d068221142c68403083620dc1d68445096210bc1cd84ed0a2e215a15dc435084a216421d881b107a0d04422858d0836345c41b884f075a1114239842f0816155c1d68ee1088a192c34482bb0ae212741f2462d89ca18b2579c39b0a210bae17581e68c8b197c2fb864509112b9e5738e7f1cc2071c6a94ae79a3634bc0ea8e4695772b9c70a8d19038e387a471c4e511c51af61798486861b0c3435e4ab388ea300252dca5b1391259629083be8f230c9c33e47818056006c07947798ef203a407587ea8ef3209c07389b48d8325c44b2839b12951aa63608779082a105c55946a78d4e1aa23bcc6c115e61b042098aba8ed71114581452f8a5e1e443ba84050f011d7e0b38f408eb7337c3ad8d8d0246341a3adc121023e33ea297c52f0ef21daa297c4110a5d16fe3ad875f08221d9202cc0590b7d2cbe1808b2e9b9713a40cd4db18a7214ec25545958a5a16524c7c2a5131d361e03e851c9af3151c29c82849adf03dc3494d6d818e012c04a8eed0ee1303e0bc867904aa06946078ba29abb2a941b645bf82f216fa105c0391ab506760e38173006e356c0ce820b0b4d06ce0d98631806e35721d1c183037906be0238ef6802308841bd84a1074618c47de8ffb0021000e0e58317000606ba18bc1cb1a6d09fe13080df04fd001e00383169acf0e5400649938a1a264a6aecf6f00c908a602a80c9016901be03782291f8116fe17085be9ab7030403243a38186143c1d1462d89c618b26acc45b1c252b0e20a841715852e164a28b849a27389c68981211bb5309e09081231b0d2dee6178c2706c22dea392cd5d0e49349e5bc87768f9715ac1fd47c59a4e35643e580eb0f89356607380e91229349e38d86e901da1c522e2c5c51b9534966928dcf06be356a692c36106b63562038c35b00e1348e2a6824b052e2ffa668c39519a1347e2a7807a99a33344259802d00193476029831286cf01342a7855105be0d9a678c35b1acd2e062a682971751237620388dc873f16cc1cf4a21888a2882007cb81000e003c18b4ceb99d6394473581c71a8933ae67581cf0392347a675ce4103aa349a674c6f7104603ac3f34c99993233c467581cd19d133c60e781d71ad932666bc8d6f19e131b66368c9896f327bc5bc87ee9a3707240e78d2295cf2b9c70481cf1a1d2b9e0ea81c91a211a0e3418ae719fe072c6db4ae79b62073467b422b845634945738d1b045634945738d1c9a4b08ac0e981d50392349268dc1cd1a3536661cd84608bab17546cc42d580e601d416a4593860a164c02d44f7860a2f3a26cc435084613da1aac07300ee0d52217c34109b2))))) (q (q (q (ReplayFast.packedGroup 6 0xc1469982ff0a8a14fc29c8e6b1cdd0cce7a282eb9e3a318a09cc8b5055221fa06dc1390ade3bd419985d70b9e13842a781b503da0c142a2853f0a7227b417586af0b3e113c4f48c3f052e10a406980db1b86381475c8eb10f0e0e8421580eb158127a627081b5060a2c54214880599c2145c1ca8c628d5f27b427089e90ba90aee09c8ef509c215bc1f483051a660bfc5f585450a7e14e43578f1b05751abe2eb85cf0a9e1abc61f43e9827215bc77a84e1100a02a457783e90852318c18f8f1c87d3175c2e784e10ad60fa414b8f09021e1cd4661851c87d302a41918c630ad6138447185910a2e114c7a2867900fa0e44357851b07d22b12577c0a91dea13842b781b513da0c2417d8ef713d210a478e833893d302cc05485d7064639044f44ac58a9e175c0bf805580aa2ade313833693db13842eb81b518e6189a402cef502721752357c5d70b9e13844f68f09059a16422eac4e119c1167e357859f08161752357c411080e2bbc26588da8d3705b460a45d5958a132c465459f956e132c46441399dea1384315856917da126423a8d2b0bae173c2a7856f0272167c14b812d02c6311c7198429095e016406b80df089e1d6c3c38eb88b3f138431582fb061213ec5f68d2b0bae173c2a78b151dfa0b0462682d1092635b40d184530b8225446938d5682733bd4270862b0ad22fb424c8d2b0bae173c2b78139052e04b46238429095e389a09ccef509c218ac18484fb17da15a4695856f0666175c2e78b151dfa0b0447181a3027225443c884ae827313843158b15088e34ac07b830917da15a40d189510cfa355c193832b0272175437f882b0fde20dc2cf88448a371a6c2c84499865a01ec33e43ef81221dc428d4333933614e429f8545060616b452a85d70b9e153c59c8c3f09320fbc19d8333007a35721f7c3ef0851126627085d70d5e126478d43ef933611dc29c853f0a8a153c08783ef00aa201259cc99b0a7214fc2a285ad14aa13842a788e30a2e338459c839510093c766b385169e37034c079804f1e1d3c5e15887ba9e1715ac1d78eec93db175c4f6810100a6327c785828a93db151c4f64f0f8bae06d40f68f0d8622125a785c4e1165927b633c828a88bf117c4f6836c9e132cb41444c4788ea15a42a785d702c6325402c8c4718b118863108cd70675324617c8c909c8f175c2728e470a3925b64b682a514cd3c0e20d832318c53bbe7778c449dff1a9c26584c315861c2a77acef51cd13bf62eb80b49df70abc42f4ef589a222c64588ef385462222778c0a7015211525ebc0a717ad3bbe2688ba6857705bc15d815e9ddb15442a5858703c13ba6183833b008605d2772c07b066d3b861778f149dab232420588ca9da300f410d4ec78b1214721ddc58706420eec06f806a99a333446ab48bf855222fa25fc7830eee1cdc25f86fe9d8b085c6c682189d5f0fbc1444ea7821e03ca752cec503c1311e2a283f319a52eae5d5815e927b24f4203840f0eed2bd66238af5082e1e0a623c40b188d3a7e17c802e9d2b1efc15388ac9ce339c4578840f0f1d39c620b840b0efd39ae0778baa8963043c2584e6993ae29861518a6093a706e466944bd81de12f2423c8470562274a733c569096e334c731c3250a0138ce61989a09c5b0b0405a4dd7908e134c3dc46d18b1a05821dac3b50da136060728e6e81f7106407d4d7f859e0b1c0b6863c9af7023c21f814e9a1f0ebc3684ce59a1e38440908dd6933b38b46728e328d6f1adc4ce835d06b635ea4cecea506c235fa35bcd811d5e0d7c753466b85260b4a12bc2170436031c12b45a582fe267200fc01f0299167e2d2859f0cd5025e0638096897b1adc25e44b18d6e12c25d5c6b717551cd635b87348dfb1adc37e4d0b8d6e342a24cc6b709310bb635b82ec8b9f1adc2e7447b8d6e11ea368c6b70da1393635b8f22990b1adc64244978d6e125a307c6b70c1d324635b8c90993f1adc64f46278d6e189a723c6b7206d0d4e35b83529c831adc77e40b58d6e02d2017c6b7005d0ec635b83b08cd319bc3344b8d84f237ba30bc5250d7915f62758348890f0bcc2be851f0a42185c243469d971a1a724f8c41513e11a560ca84c50d2938fe275808f04352506014894093e32e344f84c558372315208ac0d3022917762ee8aca9c6339746a681c71cf9380e0e28b529bfb03a46fbc1ad1b2937ce2048f14985730ac6dd43179f0a168418b4d69898e35a26efc095029535de27483849ad3155427785c29abf101c6bb43cd879a28e25fbc46f17ed33a627785109817101c78a47d58faa0ac448f46af89ce0c2c21d86ae972f0c0c5674aa381c2053253acf270a7206a24abc43d02e912ae29c853b084a12aa4a8c47902f207b24a7c94f12ae101c4a84829882224523cfc79f10511a46284850f1d3d0e865ef89d080d710d41dc400f854624c2005c06b0741001e007800b000d187671883611ad112c62b583fd0d2215042a484b08b670d045cb423b918a2ab42678aa2846b08d411d8970873b155c674437986f20d741ce806b8b6601aa297c423086a05d225ec3b102bd12c660584bc895f1aa429744ad87c20f7c74a40c58c3a12c453a8d5e80f719e4062817900f612b4738407b895e01ec7a64a7586c237da257c679018a05e42578e7092130c140d348bd94ea0aa44da4239880e104446d41b79212) (q (ReplayFast.packedGroup 6 0x1b342b7813909d2051415084bf0c560bbc15f8b850b7623244da42bf8ade01ac77a813907022bbc27481450542295431582ef0d9a134c45a839d054622ac453889f11460afc452439d90f6278443f887710fa0afe1a082be8703001462284d311b10a8666f8293070104e677a800500d604e415084e90d86164c315847515de0bbc1ce88bd09f627921cec06b073a3bd426983d30aea1a1c31b870911ad04e60358ef5000a0a8427486c30d9a2bbc3158139117a2e1473882ef0b773cdc57441399dea01ac2b782950542134c09c8a550d9a2bbc11c84290b760e6c75a45bb90ee0aa445942a1800a0a822dcc6911a59136621c8c7907b110ce2c685850a96035c55143f7801e2454152898a801f0abc00743d389a6131c00288b707a61c3445d43d3883e295c19383d318c50e0621c8a5505a60e0434c8ab30b760f640a780d501f10e0654182ab06cb08342dc43199bde0b3a156c41b07ed0516002838110c20e044f082ad000a01ac2b785b514aa11d44ec831905661c3c269887910ee216c57784e910f618ac20382ef181621f431d8341048610cc0a283648633153c211843509b23d0c6d88ee906310e0600282b107021efc26384d30f750e0615882ad000a1eb421184351dd20e0433a8dd68f5b0ac400283811bae1c3c2698b388e1f0014035888115de13a45d64381899a0e0233ac4230aa2136423a8f431b620c62265c79d09961c3a156c005104e134c33a82ad0f5a21843668a4a8f5b2eac156c82709a6131c78b8675055a1b3448f46758cea2f744134675800a19d41588827099a134c002806b1086211c3d68aef097d211e0028dd6908701ac41384d305620abc3d885590aea1a1c31b82ad0fb213a431587b315de0bbc78a87b4855b209c26682ac904f001442388271086220436688609087211c413800511020ac436687be904f001441389b5108e01ac440867509d218ac57782ef1699209e423800500d6220415888271086200420885590aea1a1c31b867509d218ac57782ef1e2a20d25a6cd5f138127261588b4c8bd717ac4e4491f85620abc3ec47c78562247c3e34b3985621f0a3dfc7bf0996213244dc06b1672226a5d6c005175a27044da8861149e357a5d6c0050ca11aee15888008ceb218433a84c709a63c5a33ac00510c21aec2658674975700142b785b4908f001442384d11d292ba657483bc970b155c2ac8a1a9673132c516491b886a246a577c36f15d706ec3c84add883613e256dc30517d52b66183804f02e900160028ac991c6212a562c34112010fee1fd832b08012a966ca8adb1bfd29f655283368e1b105438647ad85620abc3d6494f929e1eb415787ae929f0ac44a74a4b8f5e253e159885a87df012c1f74005800a3114265896c8b6332f42d84925924a0a94151890e924b249415789769237159c193841b075e1dbc27a4005800a34ac7774005947e253c21c806b1236153c2708bed0b22145c31e8f4d000a163a48dca3f129e01ac2b782931afe246a508ca29082228424a7c06b1dde13845d18bed05de0c240d189510f22292c4a78999854a0abc4cc4a4b873a15d434386371476412c78a8aea928b029c05482c71c99246e4a28b85188a134448d4a3f932a248c15887d8932b0abc5d647918ace1e4248fc2af16e50e66275839891b3236448f82a5132927b62a88d0e93d32c2c2228afa92c30d040f1807f1ae524ee07b8d5491031f544b082b30fd51ee644082b10f710bf617e8ace9223031c1e546c38d86218242fc8bb09962b62150c945170a0a8448842ab8096013c0a942a185560a8442f84d3127521865ec886093b31ebc26987ea8d870aa436184d3099629f24b0c2af0fa9247648e82a5132123a615782a3126d12d625a8ac9082e1dca46cc2af1d2d1c2682587091be62362035c8b109a601ac4f284d300d60a8c53748c98546292a27dcc5f09f61ea407588c891a715d434386370bee28fc13248c98aea1a1c31b81c305de0f0a45dc8cf098e234a441c883034519f62b4867d1cc612da45bc4fb1192103c38244fb880e105427d48b590f20a8c450488388ea220a442c0d91471220e0dc8e6690c3220c26388848d5f00b435746d1835206d42a286d08d871b0c45d46fd89d21bf2383c0a704a91b7e38684c70e1d1b0e26388b68d77213415889d88d5f00ac00d8f4509d20aea33ac2b10f7d13ee3bf84d30e0d12fe77184d3047308e476a40db9dca06a2035c0db1dea13842c9806b0a9e175c39a80170a3a093477b856f11c60a5c09686c3097e1abc36f8674897f3bd427080db00d6238c2eb87350b26153c2b7862b0ad22fb427d84991c8e146c0858297025a1b0c6b784be8d5f138420f83b7021e1f2c2258ce08ceb19d435784cb16222b744b087a08d5f235c389896111d119d63e184cb109d146e20f8bf087772284152886080d73bd427080db0a2e14742eb85cf0776094466180c90cea138452a862b0ad22fb418482fb08a6068c35d89510a3619f40b18327065601ac23543bb9dea036c1dd88b10996299c15189dc87772c5427085170a3a175c2e7854f0c5615a45f684fb1dfa0bec1608c4d181e19f46ab83270776163a188c01706223c3c17f854f0bae070c2a2853f0a722eaa34dc41b0d360fea2cfc38d18c50fa605483468577175c31384970385036e77a84e10a9e175c15d80db07d2) (ReplayFast.packedGroup 6 0x39840e28e7e878715642b8868d048a1a1c31b83c320961f8c54a86a3152d1f8e2ac85710d1e09dc1318e45035a366458347d98b621aec3ea80050ab215c4343825b0fb20bbc6e5846d0b8e2c5c1d48ae48fb300142ac85710d0e18dc58b904b15c91f5656d87d511c61a423eacbed0d7600143ea825b055e0a8c4748933162624c23eac6bb0fa30abc82447c9860a2fba35dc6bb0b6213a44f0869913ca22a44ee47c389d2153c634872b8a7e32a237cc913054a2622368c40318b51aee348867191c616c2232c4e10a9e31a429f8cc8888f263c48c4107888e11940838bed18e606fc348856f0ce2092c65683d7056223443d84671888e1f1c232c465088f1a440838b1517d6111c6568bae88cb041c23286910da2041c00285590ae21a1c31b8beb11c60bbc39544658d22100c5f684e1162a2012083c4650d761b442328107143e26d2083c46513ca119415888510fd6096c002888109d220ec1d481070d322132232c4650df20ac4439897913c20ac43e4897f068222f433889828df31ffc3ed87f10f621f1c3fb8341117a19c43fe446588ca0ac436886f9000a15643e846f988ca0ac43e184650ab20ac43ea883915421be23eac465000a15642b982b10d1a0914351884f08ca0abc158847519521f623e8c5730d1a09144128b55117a208a232c7ef13c200142ac85730faa119443f88a905661f441778bef13b91f464f088a91abe1f443f38913134e2bbc4d247d193c21f8c3e88aef13751f9e34782770fcd21fe347827710fe21dc3f3c4111b3111964f08465111222a44678bef0fcd233e1538bef132122f6274869888cb1f544f0888911521fbc1778d5f0566277434c858d09d2245c20f8a5708ca14023eac6d113c221e43ef88a909d21a644d846bb8d7626123e7c2b10fe51f26159890e8e571f7c15882af0f911bae39582a70dd51f2682587ce8da30c143e484030da11f26182867f0f911f464e788a913991f2600288bd060a2b6c3e8894f17de15bc3e4829303822cc23e8c7c716e6243a3e4c2330ab215c4346859d0fa2233c15787d50a2a0e6c3e448cf93c22204454891c90ff233c43f48d185261a02467c2b10f6d23261498cea917b0c1421186d08fc722f43f148c18dd210543efc9c90fbd1ba646082b1055e1ba2460c71505661baa3e8c8bd0fa20abc3f148bd85660ac448c4465872e1192005c0bd001521f6208887c84af174c12b48ab8ad6152c1fe8279001119360a3889a89b7204c26d8a0d15ae193446847a5915224b23c7c4150f4908d60a68153009602520dbc235036d1e1603b8073014a346a013c025004e11fa10cc03d00fa08623b2c78506821d923c6c78d0f161e3c454873e846b08d4540823511550eae0bf83aa917723142678aac916f24142678b3c915f235456984cf15c509b62af826c86cb012c1b248ad958e0e6c54548238f66208c35187f28c530d0431448ab846e250a416c8930736223240fc8af14da133c52f4669905a20741d6881e8c5318a433486a291533a445b886a2914f22b445388ab115213ec44f48b59bde124a459c7431ac120b61d483a71059229631a85ff04e509b61368c068f8321bc15987c0847308e447888df080a23523a2c2370b851d0e6338346827b18ec1a0813c8e832b4c2098b1e8d6b34bc6d042e185c21ad204ac153012a029c7a0473b8e7a1cec3a287430e721d045a0873e891311bc252859b0911228e054850290272b944098ae090bf217c592489b93aa085a3d3c4c10f4d115e22b846890ab25c41598854910b413c585485b90b61d2a31cca990c7121f620a879290c32ca43d3485b90b6217c26089e890bf2c442228afe90b72c942608b20908f2f842b947bf87e60a22100c2010d810a866e982a11a9d18963df86248e9b1d344824843835a1bda1dac9eb076a00ba2e2cd250b8a372207acff501e9209e0e781bb1cf91efe57681c715491eb623a81630b0a070a3bcceb71d520d846c147738ee6072c61547739b6604746f3476b9dbe3a1c26b8ece8b7316e476e8e9d0a1a3b4a3a5c74b16551d36462834111cd1d2e3b58b168e1f3ab473684a11d7d0b1e16982cf0e0e0b1a23dc5bd08f63212386c5550d4d1c2629283c08c2f185c69c46fb80ee01cc10d44df88e2172426f85fc8dbf0bbc07289568d870abc4f04691800a15bc14a8e288ceb03c407784968b970ac436445bb855e1c822c9c0e91b8d15d637d87790ee513ee2778af289bf063417783d28997046408d8df5014e377a263c47316dd12fe4de82b11061121e208848687cb102c1f243c98792221225ec47d18a910a60b28f788003161c00042fd88ee0bf21e3c58510d501062c380410086054a176c3c705d9103e1128992880f10ec4ed40038442000a0d9c1c70365007e6fa801e87a738fc26f83d4873b172c4f0438189ce07b21b8c371080e10543a643718e96103c5234311811a01441ba42ff80a20c4a15fc567064e0ebc20d8370854304746fd408b81161afa0a2c4291d7504e61938567075e1dbc27c4005800a3bd41c0836f09d204e40a28861057e0bfc44d855910be0a8426542ff90c201ac26384d3112e156446786df054303ac20a88d317fa0a8215fc5d7060a10f417f8311097a00ba150c2bf1136217c15084ca857f01ac26384d3112e1b7c46782a18ab210544604139800a01ac1c08ef515de))) (q (q (ReplayFast.packedGroup 6 0x38e13080e28c8f13b452b46179e1a170a30ac95501da1f5a307cd551a5e080c6dc441988321c040ca87148be3098466e42e985d2079a2dfc41b077615c607883071cdd15666b289970562203a290c52112420a944cb4521855e1a220feca991b0a3a240fe8ea089cb061c44d44659ab2396220cc1970e05038e1db80e2882f02cc28243bb9922183a1cecf3d16f22cba1aac1050d210aae2da82af0791051643e8be2820b00140828145060229fc08280210b61083601e8a7c828b29fc08281450b6e023c21f814f01aa13ac51c8374829b138c78c4145829a15c42b7820d028a1a1c1aa8724828b120432f85fd0f3e051420883ba841b11c45ba86a4829b29fc2b782931afd041607a818d14fe0414201814d041a316c155851f0ae61a1c32286df19cd0aae7758559082e28a2106c105041a16fc07a818d0a4211c420c420d820a1b4453f414d873a03d2082c10508ca0532016c02d11c9053607a818d09c90416082848101ea29fc21c82ab034e06342f585770d0e191407283d9029a084c65783850ade29fc07a84810bd610e41498a83041a0b4a082c0f5031a041462189e08b7f15bc54285be8bd7069407a45238562200a20bceeb0d4a156420b87468a433bac352855914210e760c681050739139662089e089bb1934435411381ea044a1e0c2f3078103f607e86ea89b71cb415886f4895720fc15889ca888f245c15987e083c7065c03f8d6a828724d4223412b898a2af2023c4ab1e75010677b8041007a011400c83c70086161c2a0804702be2e7c3e281e5183630a400d858506ea079c6168b7d06be04ac5ed81431032078c40344d1875e1a6a176c0ef05d912560548f02890f097c68544678db62e8213ec27d05150d4e0a7901102a503d600280f5020e0d4c5308465991e0654151903114ba11c435284170ead1066593848715c10d4e2338cdf08ce10641a988c711ae241c4b1866304d21b44232435388ce106407a85b1032a0d4c24a8aaf151e148c0758766892b10e424a8ae115ca11c42fe85231dd6197407285210c8e05345e68ac0892b0bcc36889e288cf204407a441981ea041c53043e78546227a1d1c65f074503f615883e681eb16c408389d7111226ac2688a7901fa274424389b90e6e105c2bb86870d1e197c13b80f513ca20844f0864305de1f4c1d040f5849632dc6568b0d20c200f407a40fd94f2041c4eb888909a226ac2d8843913c21cdc1a989e513e226e407e8557138a106462d40fd89a217242f882ef0d0e03ec32489c5092a110c2f540f581ea03f21a9c4390bde1394249846706e60d4c248446585e6328c34e43c98792133463243c990ce134c4b343a385e6185a1aac573055e041212bc2f3091905163cf8193032a20a2085c8490562275a083c095117a1c3204ac6750e1a137412b8095020e042c002856f09fa12d435382970e55041e12b870d09d2042c00281071b9611e437c82330f19041e38680950ade042c12b8005020e153c18487851952051424b42578e1a042c04a81070a9e15bc66483550e6a14e412b84db095d095e085870d06aa1cd46648095020e00142a7856f028b14e41e48297021e05120c4c10f0745042e33a8cdf08ca0254083854f0ade1c3427486151b96151c29c847904ae0a5c1e481891af2042c4d0478d828e085a30ac6750e1a02542b784650872041c18486151952125c654853909d2153c14b83c904ae35e4085c10b05890de605e837888cb119433a470d812a2e1a356ca8f1e2a2a4a326c0490c9919d604a811289b7043c1e4c2970f1906260de856b0f1a32846bc4095820e1ab40c4847517de2acc34c8ca90b1a161417d83050ad211d42a78615190a327c1e48433012a05320c4c6ad03120c142d884e90df6136a2e1c5450cea39ba0c4c6ad000a16c4471818904661f0c2e186ad0b62238c0c487c30466001437cc5770d1a167437c4189831216c237cc6f90e1a0a8c5228b4914b91c364f08d6913b91be653782a313c9170e38686a7096a1be42e1478d8a8a14fc68a472b9d7e1be640984ef0f1d1ab651f84e90d5a1a64125823301a218246b486bb909e0a9c53346ad947e06262748189042d171e21e80f102a5160600482cd025915c63e889e089f736bc6de81d119fd0f0e2a7858103d9077e346859d07862362083c107130e0a8c4f941078d2215c408381df09d2171c00285590ae61a342ce85070d3213ea2e3c8e3121513ee77988a687870f0c15182af126a23a449c84fb125d0f0e4f084470df213ec48e4107820e153c21c83c30ae3077c62243c389d21cac2c741df820e077c35d83c309bb1cac6bb44db887a372c33a86ac87870abc151893e83bf0f0c3ea81070b6213a42a784db0e5631a400286990ab217c4346859d0d0e19bc40985c30a2208cc45682171152077c54484dd157d0f0e2d884e90d32041c2d884e90a9e1cac63483c3082210543ea878c89b71f541e18403020e316c25a43c38b620f0c6e5847508da1f6400285590ae21a3412286870cde13a43ea85c709b6204c0ef89b30b85171e00285590ae21a1c35d825b0b620f0c6e5846d0b8e11d42a784e9020e1cac3ec8c6907521f8c3f38a9711522a523f3c559000a15c434782771b311f8e58488a9160d0f0e17787d9020e16c4274854f0d7600142ac872b18d21f5434c836f09fa06fc1e188130b86) (ReplayFast.packedGroup 6 0x2e6a1a6c34d087228fa1a6c33f0156008c1c784e105ce05b4004861285cf304c72040ab8896008c2ea844d09c2390428e80c90a35008e05584e10a2e008c28d82e6867f0c0c52a843703de16b2173c0ad0a090aae2a7881a832f2f24439885d032e2252147cb7511f625ac0c889d682fb10640be4289864e159c15f841b17cd0946502839b146508b62ec893a840303a4073897a83fb278400285c883f706b470c41ef8b2201f42708101183e0b9c37c41ed9b5a36d40e38cfc83cb28cc51784ef146106266ad8d1082b305640c481a5052e39420c4cb75051d05fe43d8193122d05f6390872d03221c2a0acc2ab1711019e0ac87910312008c795854f04ce17c40968e190bae07b4714806b0d5e2cec25081e503de221c0bf8d7119da35f4224817d1f0a00bc2d08031009e019c28c8d5501d623520f7ce2902b23864795879100d62cec250849f0bae008c096856b0312153c0e78d3b1a8e0c8c0be86670a06173c757833a83cb05642f881890bae1abc1438f1282ff056401187911c5201ac7958e191676128424f8267090205fc69d8d311a8e0c8c22485e3045a0d34281417f9c52056470c8f2b0f2201ac59d849f04ce120426a81e50a0e13f4742417d8ad605f43df817e83db008c09681590312175c2f8856b0a9e012c24b86fd1e8a068c64f817f05120fc41f9833883cb0cfc65841598bae0792037c15900dd07962a781e508ea06240bc8aeb004604b464a8327156d079633c81898312008c5f68f2b03ca332423c81ed037e23220f6c18917d60c2466485ad020e3cac373849715622cfc5f68b3b08f214e42a2810f03da0c8c0de84011c6a0e5c3e041ed83122fb42ea41e58b5a041c79581e510de06244718c8883cb16b40838f2b055e221a0d4cc850ce506262d681071e56148479585ad00460dbc6548475037a041c4868a9909fa2b9a011c5d7031206a41848331065a07ec795854f035e0324149829700461b542c6846b05a23d943a341a983f606d42c684f70b5a19fc66b8f2b020e06a40f2831b02a619b20f2c47908ee041c05480c903ca07ac66b877301ee17642e2860f129506260fd81ef031206a45f78479037906260f7803d03fa07ec2d681071e560c2419881af0192348436581890b1a0b4c23581b71d1e392474082011ae906260f6869912a206240df41ef807a07f40fd85ad020e3cac3c882511dee06bc0d481b50cfe163427b804304aa2cc438888d510de221c07581ef0c1d094659d80a9019213fc598870f118a0cb41a786b683fb07ec5f5830904a23bda0fdc0451b9e07ec02281fd162a3bda16bc45b1c7907f60fd81fd04a303242c841fd83f61e9c02284970dfa09442c841df8aaa00140ef857283f71e9c0228ef7014a125c25881c30b1a13dc37e8f130f8601ec3c880a909fe01f401e8f2b100e07ec235877303fa00144608e3a83fb2a640fe87991db107ee40387a7008a3bdc05284970962070c2c684f70dfa3c4c3e1807b0f2202a427f807d007a3cac197841f0b8207ec54c81fd10063b620feca990d8207f430e87f683f70f6c002880503f600140e1858d02a61dd46e684a31b6d07ee7618ecd1b0a3a8474481fb05ad201e3d380451dee029424b86fd00f61e444b644b18f4e011477b80a5092e1bf41828a391dee029c01e8f41029628fa011c023005212c2387c70f1c31201673c8ed909463b22401ce7b09423b2a387cd410e1d1fde46284c915591fc601e86910fd72cec70c86b7118a06b450147c1958a2c623d3c03d00fa00a40a38ad108a51e660028b3b0f82132442a46d5836a07b418481af014a125a261c7dd0546201a041c37b06c2020a031c5a100c50e7e1cf86d50f310e7e26187a681b303dc07980d902c102f625a8860810702f41cf80828fcf41541e847e3976e2ed42c747b38a9e2f1209fc13f096d1c163d9887901ce1c123ecc53f09d20c0c0e14709891609a438447d591ea3afa3c9ca5514b11de66c18eb71a8a3af43bc803306fa002a1bcce771d32072c6a5403b9d6e00ec75983791b051d9e3b387a907361e4a35ac55517ee2d1a307c60f0d691f4600c8ee68f87125c567479f86ba360a3c7c1a5186a1b8e47f86e311ee2ec449046e391f223dc4b4466d8cda1b8a3a6c0f50e991d1631580cb8656032a269c4d30e891e3629385ec87030e04083454787ba0f8c6fd42878342067c017427d8a72151c13e82868f0b31c4443420786b633c416c82068ee7054c0a780d51cc91d1e77883f88e5710843724725893218aa38ac95316ee26ba386c053009a21aa381c2a9032a22e208ac169022910ae69e8d4308563432380c88515f51be678e83368817102c58744a9898a11bc25446f5864e159c3b746eb928205fa372c1170232005c0538ef6895b3a6c2568ded07ba37a236fccbb184e1b7c5348d008dbf309c67946db9cba3a6c0e28e7c8da3102420688ca84a7083c12942a190861bb208fc68305421b4408f81231a0a073468146d18ee634a40e68d3485430a8408f81231a110c2e449810311b505be3b6816e812b02541858e728d4f108c45946a580ee1d24372469d9dee01ec7a482848d3723d4043468983360ec402d46678cce189a33ac3050b86070a0c4c54f0a8a14fc23b856b193e06240174667837a17c20cdc4e908f2067c0cd43b18a8a20241d845f18ad617c2326c6670169)) (q (ReplayFast.packedGroup 6 0x25c0038833137e2bdc07381951b25001e7958083000e1f840248f3312fa06b403f81db012e024c36f805d073207045528cad138226f4262816b03ba08cc21482d082d73ccc4be85e5045e1a8c4f0411f898a179a003cf3301063cac02481db00fe025c04986df00ba047c23b80e7035a20c43a984c50f9a001c6568834823f364c0ca81c11bee285a04bc7370de61df43ae877b0122131465681e30e39024e08d8df5022e1b9401481bf0c4a20da03fcf270a7201fc7958ca9023d01fe041804701ee076c0248f2b012605ac04b844700fe20cc159895a80ff2ee4073807f1b3a1324548407f81ce35546ce807f099225720b5cf2b1e66024c22981170106011c07b84e11b0e1b7c0b540939e4e14dc041804703b615ec049800b0881024e795808301263c9c29c84e903860bec02381db1e661d3c04180f71e5601dc36f8119016600342818d9b0eea36541a28231137d0d1648081ad142501de27485390dca086403e807705a21bf48108cda83b7076c19ac4011e4d076e79580831e66076c09881a50ea213ac08b87e901221b7c02283450431076e041833503b603dc021839c83b73cac1b48f33066a01741cc81db01062cbc1f481d909c6027406484f087d312746c9439992fa26fc48b8c2313790da67998f2b066a01240e08083195a13ac048821d0c661d545978369056225f44df8dfd13590da63f0882f0fea207441a8c3b10610cd67998f2b009207040418335177e046c6fa864f0c4a1f843fa8833106219a434a433580920da47998f2b195a02440e08335181a0e621b4cf2b023f020c22d40499e56020c799803d023e0704024411f9e4e14e45cb862119520fa45a54049807a3cac0418f33009204c43a88771022e047c5a580a9194e1b7c048411f9e563ccc08b809d023e02463be877b098a145a024c03d1e56020c28d8091066a2cbc024839c866b3cac0418f3301ee1b7c39b873d0de61df43bd8769035a06540768d9e8123160c01e8f330a9a2e3408b8119002e00ac05380b30122003462684eb06d20cd228dc03d0106146c02689c30455146e01e833a8a2f1cdc39e877d0ef6001c3bf44f38e6e06543b042018c0608043f980eb0fb512c636f80fc8953134439b44a7849628fa23bc97d01ce1fd2226c49312f9104e4df808308ed0c7e23b89be853b14dc7934273832a0bcc13285f90bf60904384426f97f20fe2041cb63010508f615787228107020c793856115fd08c61518a5083b706542264083810612c4795895e83b30abc4ae892912b21324003411d97aa0d1a003c1ad04b6157423781950bda197433285ff045e0a7414f826f04e6129c25481d903b62b2c0ae823109e608f408e80068107020c2588f331e560c7c2748b03143a2bec580846f0bda166c351431f9e4e14dc795808309363ccc1c28c811e02070418f8a1b0e961dfc55c8af1035a104c73e431f89920b5c50a8205835a387a0a4c02d1a3a0cea041c49b1e663cac041858d038213fc18f824b116a145c1028149023e1e0a102c24b1e66126c2c681c10a2e08ac10286048a2f00f418e821c863f126c27f80830b1a3cac278831e89ff02a41278ca689e3126c77b801b05d50c7e24d80830b1a14741278f3303820c7c55d4333855e1c7218fc49b1e560cca041c49b1e66020c63180d59e4e14dc55a859517763cac799808301aa006c18f84d59dee0d1a06ac00d016618b47a0801701aa2862268c2a30ead12c65b189c4894708740228c00892f1d442e0449385621fd223ec2f318320f0223bc2b11065118e01e80450cad025e04b871c88b7111c1578d52889b06444ac442d95ea203449e42b7888a20f2136cbc3056e10b4136439f873e1e743ca84cd1675112e1d7876e831306246ec41c58896071470b81d31c3d07160e481c51c41112e7058e09039a3852224c40d0ca510de4f080050bf90fd65fd8b2281770fd406180bb19dd05d67a78ef681b303640ba441f85621bc220cc4c50e25105e38280e901d61eba205cd130d021c4a200c539172d07e613481f887ff0d0415b43f38e4a1a621f8c55708150376182868880670374019439788fa274a07dc0fb09a104e65618740814b106c09c4083814a251201fc03f01050df61be89d0840b081428e437d854629720f7cf2b03de16b21aec2fb0c550d361d785be867f133c0ca848d0c0e0992065c13b09c2032c5d142e781d6177434b41ef860629540f740b9835a070470c4081817202041ff42b78dc2301a13ac4f1020d024e04986f2849b138433a422d855e1c620b5c6f305661c72055c2a70dfd025e157873681270ac439b403b8e6e0abc38b403384ea045a011c7650f45002e19f80230b2202ac31e8459101a11a4213800b012e00cc116833f00461644055863d08b22034234842700160adc019c0051c51002e28381f7049a03dc0058107000a0d9403e803b17821de2005c0f703ee141c2ec8dc51b820df42eb8735002e00ac0498ef703ce08b467d8dbf00660d7400540ab804611a421380ab11c60a5a055c02308d2109c31e880d01ee02ac0b5866c856f21644ba807f156105ae0028d9c815726543e240238156008c27082e7072e0d340558023067e0e3c270854f016605b40b584930012145c6708bed17460adc2c7856908c612642438cd106710ade3488291056e388a1cbc0ab004613841738c4f082e) (ReplayFast.packedGroup 6 0x6b445240918ab60e9c1ed81950b56198c134880b0e76096c2cc402d9e660004006802d012200ac0a48aba805b3ccc048800707b6000401680c5023a0354006802b045602bc1ed822b1e8a0cec19c8347071a359c3bb80a9080a17441bc85b919820d2c64c40d581260df2062c36f0952001c049800d028600b401583db1e66113c71d80b3104e3532059c74b0992217a057c00d000e0f6c7998453022e170436f402d805a01de79385390202138400383db05f62c54175402d867600b416e8338805b0004006833b02923ccc0158313003206fc55d400d805a02cc006402d801a10f479983c518963a94016863302ea0b42016c00d078a312c077843d1d4a0be4006843d1e4e16542b085390a7a00b4015800707b63ccc1a3833901523c14048818b0456082406a8254805b003421e802d0eda05842478596805b0034059802d0002014c09d81a702f205ec0b8800d087a15340d281f7031a3ccc00383db003e0504049802b1e4e0f1429b85530b2a312c5868343041e01dc64c874309fa039417783db03ce02bc062876b1d0e354411381e8818b0f6c3a5885f0a8e0e84380833f0912096c0f240af90b6329203bc00d087a0694029813b1e4e14dc5868595041e069c0bc8f33000e0f6c00f809300560c741968bd700ee216c25681cd1c3901de04982d706f900360068077007a011403e8047180204c406c83c503c101de006833b015e024c015800707b63ccc79385370ac21d3c03b80470ea2045c36f87870d1501de09883cf091e0d22006c0af012600ac00383db1e66039c006878702de0cec3e88737007a18cc02180d9008e06ec2c684a30db605f4232871e801b039c0b780e7015e00ac00383db1e6637d43c087d100ee03f401e831b0c66010c05480d90276011c0dd800d0b1a08742e580c51c1e0f7470940fd808e001c1ed8f331bea00ac057807719ca03f40ca80930e0238c420684aa81fb1f4479981ba80ef024c03b800681cf024c00080af0056001c1ed8f3301ce0464048813b008e0c1c4e1811b01fa339409189d1074210347184123832a042a08dc3db023637d4312814702461bfa0a3c2b71089048e71881ed081a048c3fc8d1082330464799809082330464073cf33035e04ec06481c1038a00aa062c6db1bc60f8c72b40af800e0f6c227809388d616340b5857f1e66001c1ed81470dca00f402e8435087203dc6278001005611a42218c13035e3bdc00d838317f2039c07b80930e6e13cc0ca865b0b89024e07b8189032a02bc2e28093018902be3ee89a3015e25e20c4c0f70cb617144fe8817015e2a1a0b5c147000e0f6c18e80a70152115a0a3cc4f000e0f6c3a18468823308ac01540ed863a29d2073c6590402127432d81ad023d00063aa800707b6113c000409182760702000c00700021cdc03bc9d1081a0f6c1d08e3880031d5403b8001066a0692000c13b00ee024400080e7000e0f6c0a380ed0232138c5cc824f18c60bac1ca801b09a90466799858303820b3400385cb07b61c1c08c816b1b56394c7218de304d60802076c07701220004073809d000e03b40b5c1430dd1051e273857e81db00ac07681910f8a36ec0e98dd281db36ac72587c5046e15d2019cbbf0066152a049c103040101de00084eb012603b403b8091000e0f6c7998f270a722e5c3a88117096101de00383db1e6600f403e84a300ee3c9a076c4eb000e03b401e821d019206bc1ed8f270ac2167c01e836c81db13ac048800101ce001c1ed844f0afe00ac0038f331e4e15840a3865b01da131424e41478ac200ac00383db1e66051c0ca81c10e0207b20a3c00707b636b46d58787028710242068acc81db0f6c32d82010e6206542af825b08e217f4158865d0cd207d2049c4eb0b2d024600085b709a200ac07382e31e66001c000843f07b6007c04980eb159a10340484093834a0f6c0498dab1b120f7c2278dac80430e4c165400181ce03dc000800701da050c20684d0800315346b1808f00020082076c0e701ee10fc171802b053a03b42be8092825703dc090c03d0ee503b62a68e1101ee170422987510fb2358a073c76d1e79024e0ca8ba68057222459c8713000e00ac0498c5b0da1024e0038713005610f4206846b11e500ae01580471112235c00387131e660a8c04981031115024e0758b5d101500ae049802b07ce21da059c76d0c45025e08b88b501cd00ae049800707b63ccc04b8bbf1bea045c08c8c4b005602cc09981eb1339025e04b8ddc81cf005c2654097800e1c4c0818f331139024e2a6829d1ac63112048c0e5196a00f435f4083834a363c6d58103032d001e0038b6311c101fe157886280931af429283c0800f04ec0418f331e5601fc00381310ea2045c049809700921b7c39b404981263ccc0418f2b00fe001c04b8751022e04c436f80e700fe001c0d28083026201247958f330de6024407686570ed20c1c0b740e781263ccc0418f2b00fe001c0c6844d035a025c3a88117034a1d3c0988acb19ee36cc6c585f9024209143bd80911a9204aa04bc18d00ba11340d6811f097d024e7958412800f3cac041831f1e56020c79980e70926039c7998083000e1f4403f80491e56024c18d86330152329c0ec81470429024e0d68f330106001c3e881bf1e5601240ed807f012e024c0c440e79e562712003cf3301063cac02481db00fe)))) (q (q (q (ReplayFast.packedGroup 6 0x3aec19588411d521b2c0f580390e9201c4759409185e6065413985270a52122c53183c08107131424440558772153c375805480f303ac469407780ae2ea2034c39f017a3bfc09c84c11675017e471815b0c32159429c8e2905a6070470c806900fa32a402f81c91c1901a62b28e290c32238c034890311c618642b2815b0ac638a418c8069038238640e78d0709fa351c03b85091a7d01de57e8a2d02061e72034c1c11c32127c27e8e2a80bf242c47d84c11205014604783d8805f27844d487ed138e265c4b08920805310b42bb402781d62b3200bc0170d9d009621380008047105c389401785461ae2006c015001a0ab448d82bf0512043424a8454801b00540068025002e041401183050cd6092c54c84fd05261f5200bc02511c6008c182841b075e005c625810a802f13f4012800d00460c1400b8351002a15441e78027052623d475f8a9906ae03d2013c025001a00543354025801a267c00a8690801b106c00a800d02a9008e0138add004a013c20d87d306a200541d787810cee034c011834f04dd008e0aa829508360d4401180a50e9e055414a83510fe1009e20d8b63004a005414988eb0675008e68982950d22008c7124025802a00bc0aa8015014a2f3c2c6835115ba1f4c0148911043604dc017841b0f02009c1a78bf903d610bc01283f8804f24440898026805f00a456e841b04920c6c19d4029979e16343e9835115ba0054052841b042e087409b83d70796029c0348b630526102a013c2910fd5009605482bc802f106c00a83510b0e2f3c5e0800905862d8c7f08537075e150c29f8eed1e861bd42258505065a124434d4015875e15ac028808d002a0d4420d801705f2009429f8eed03ce00242b5802707f60ff41c9816d016604c2013c0530ad6043c04982790d39009600a855100a2023400b856b075e169200bcbcf15ba1f4c2c3804f0162173420d83af1d4e018200ac08d00a215ac1d78551002a005c0128073004e0f1c2a54017802a005c3e982f9075e15c401480ef012201dc2b58551005e017c2e98183052e1614768812c80bf024403b80510ad63164048807700a204442b582c518f9005e014841b075e017c0b08ea5002d017e01483510ad60ebc2a8858d0b0e01e2014c41b06a20234028856b075e154427a805f15ba3c2c625858d0b0e0c1c01486fb13da020a048c41b06a20234028856b075e154400a8091016202bc27a805f1896163404140af875e15ac0488015011a014405880270b9a0d340c2841b015e0a2c1fe87cb05820c8c059cc5b08a902be2a880910ad60d4402882e9075e005404680b1004e17341a68187196e061421e807702223d7c63b82bd015e0c8c05a40af86a203d4057409188360d44028856b075e161429f85870df63bb40b08ea51782005c00480ef06e60b043268c15057a024a00ac41b06a201442b583af0aa2018419382ad021e005429f8eed071e22ac00480911e920af200ac41b075e0184087835100a215ac2a885bd176602cc00a834d08f63a942c68078802b106c1d780610222043c1568015015a03cc6298454816713d456e858d060e1bec01740af89fa2cec54c870f12022b9c3a682968127024416f8be480f301e426e4091825a3d94004408d80a2023405883af055615ac2a88519060a1f4c048837701f609f2048c3050fa614641a88051011a02c423c84e909b902362c384f6802f005c079408388fe0eac03cc01909c901de20e856b1e4d014603b805104c2097c20d8add0fa6024c079407780a2098412f8077087613ac03c808d0d5600bc07982e507a901de028826104be0ebc04686ab01e6020c6bd405180a2097c1308e9f060a097c130805105ea03cc04884f480a3097c046805100a6013438680930b1a10740a98076811b0ebc275808d061a013c4354093875e3a942c6843d0e1a13e40f884dc812316340d386fa810709843af852b1e8101de089855880bf0be456e4029802e038c2b583b7021e059c1fd4017802e00a402f890901ed017e4db80f70602044c5b18558805b0a8c13283f701d61d5a015c30905f6327c2a7832708ea0e5c1da4021a0760b4a000c13b0001001e0bc8d8c800301dc0038093001a017c0a18f3307b600b4000802b0042032433d80c51c36113c71c80b310be02440d68a20804300b40418ef7015e006c0108b36815f3ccc01680831dee00640df801b000e00ac049805f001a050c18e807707b61b6c06a8d67015d0356016808318c102be2dc874a81073ccc003802b0126017c006814300ee0f6c5eb88a3038216e43a58edb1cfa073474d407780ee02bc016803d01aa32b40038093001a017c0a18f3307b61b9401584ff0636020c06c858d01ce13140a9849c81cf00b403b803d01aa32b45d340d9805a13fc77b801b000e0f6c17540af800e024c006805f02863ccc1ed802d0dca02bc0818dfa815f00b405780d588c60692057c0070126003402f8143005a00f40158f33195a2f2472f405f805a00f402e800d00563ccc39b80af09fe0c6c0d7831d018a32b40be85bb047a131408f8e5f1caa36bc0d6805e815f024c0008767015d03160d780ec815f3ccc00383db005a1b94049802b015e3b4c6fc83df07c23b5c764802117ae2dfa057c7a109921ea2048c9d1159a0e9c0488b1b15361e2c0ca80eb08f902462ad80910f12288c405825b0206) (ReplayFast.packedGroup 6 0x72c60b40a983a2380a053c07116b230740e38c3c802f026424d800700e214c429684b7097608ac4858017014e143c5b38c49185e02fc31886d8814f15342a7890b02b201c42c58589183a1b8c2f584cd13ea0dac057832b18fd005e2a780168133001c2a7854d11ea2db4628854d0a9e23d466a80711906072c485850d09fa338a003c0710a9e15342c481ab000e23d42e98b6d1906335404c80a7186a085c0e886e310da21a4433850d0d69029e038854f0b1205e405340998a9e07dc0d28098800f02c400380ad0a9e069400bc28f1869001e05980b10a9e12cc5b68cd519c6143448581d1193630d405c8007178e02a46598b951956005c5e940ad81622db405880ad197d005e1b0815d002d02b605980b1093601c42c48cd5066e02e410e8c3506ce00dc0568ccd070e430a059c0b100e2320a058c0b10a9a01c4149903b052d02c60388c6f093602c4059850b0a1e33642598cb9066e02d405cc0531a3d02d60eb8071017e153c2a68589185e00dc1f68cc506ce2e3c10e820307921b8a059c0b103ae242a058cb670a1e01c42c5854f0b12242c0e98b4f02f2347c00381a500a60dd45a18ec516c206041b0806b010d02be2a7854d0aa223d447c88cd064e2372056c1d11a6d02ae03881cf039a2d62054c0710a9e16240bc827b0302029e76281a4814b235417988c4813331ac0ff8c34812701ac14940878a9e153411d40719822021c2a7854d00d6024c69181a500e1024e2a680870a9e01ac2da82a3103d021e2a6829317fd01de2988be880eb153c2a6878e80e71b8c5ce40718dc62fd202cc49b017101560d68db68097107c39b404789c2164456481ef0096011c02a805915060f0a02ac05500e2159406585d480ab13840388565019607040008055036a0cc455d8ac9188901665648a3e80ab3cac03885650196011c5648453015a3d145cd83950b0e070400080550af2311402c8e1880e32b242708071165a25443158bed0612068a038c4e100e618ac23a807080e716445648cc7173501c62b0813b065612ea037c029108d019e291898680c71114224405992da06b4492404b86ca031c2e881b4805b152412c860b02bd000e23a8381000600b451f804b0a92097c2b881a28097345c2c684751a660c1452a87ad076608d40788882805b000c23a838100960a8c1b880290d0e17dc0c682a30c6e00b43ab852917260fda001c04b00521a1c23a82a30c6e1b3442082ef085a000c3638f150d89000e035856909d20fcc043847506ba018c366804b0546000c2a78c850dfa3be413f806b1a321d5a025c0590d9a2954025891308ea34cc4f28d170b1a10b413a80290d1e09dc4418ad900ce108c4e8404b88ea016469989e50d9a09d452a8d170b1a10b4014868f04ee220c56c804b0846274403382b30b8e130a033cbdf104101662d880290d0e18dc27489c50e6626e45278f14805300a402c80150b61018e0d0830f020d00ae015862a80b301640358577007201ac2bb840318b602ac20a82a7105500a6035802880b301ac0a285768073293420a8756802f005c207402f802e03fa005c077192d000e0058475005e210478981c30c320404001806b14aa01640dc807b00ce0d3c2598f5900c60b3c141905b0071019e23a80da80c706dc1298e8b1d023a347498d7506be135c554405988ea00bc080867c805f15a40ad82fb0006175c1848c9f0ad2153c23a802f072e01ac0058499025a058c24782bb01be035c01cc6930f5500be19280030bae15a42a7847500d60cac0f9800b093204b417d8309193e058c0338627097a01641428b6902d202d41438501162a2e22005c00300d6175c23a854f0ad2332430c8bef0d322acc17d8585190a002c195832d00ce189c0dc813e8017000c2eb8bef0d32161417d854f08ea2acc64f8ca90f9218640358a550ad20e5c66986270d96035c21982e9013200bc005900b0fad002e2ec8da503221e12001ca5508ea153c2b48c9d0006002c1cb8cd3007218645f7869915661f2465482fb0d96175c3138c9f01ae10cc6e3809905d200bc6678614807311d40058cd300f63aac0378039066d002e037832508ea002c19581010a01002e001806f14aa0d3c7598eb7193a15a423a854f096630cc0f9800b0dfa01cc3cf86d2801701c424d832d1a8a01bc2598e1904ce3adc06081b31ca2123c1828ebb03e60c9c1928c9d0a02002c35482391e2631b4741846702ee360c7c2806280e307cc001806f14aa0d3c7598eb709660c9c1908c9d08ea153c2b48bef1d520cec1ad80450da6327c719406f800615a436e84bd1d6e0c8423a84b714aa0d3c038832b065a01ba038ceb314aa11d44208ea90d960d6c3a48619155101be23a84b7193a153c0f9833b06121a940d4862700cf037c06b875b0f55000e0018a5700e1000e00184750702334c75580db007301ec6a2848f1d6e00e475983910f2500e6060837b00ce126c16d861b1f7a3c1c01c84870a6a0a0403a8e831d4601bc7034039860a327423a854f0ad2058c1708c9d04ce033406f80e101ae37c47038dc702ae3fda001c06700e213b452a8325064212cc70c8eb7085a12041338ebb06560cbc7548d4503d600e40608eb3040e0b641ad857705ee1a3430882230b3a3da42d480030a2501c623a838114aa12042b48ebf096e1b7403d83250642351475b837f085a)) (q (ReplayFast.packedGroup 6 0x191c579404f809e28ea03ec0290d0e0df451d804f00b700a4346859d000a27944f0805b00ef30945794075809a0512035c6711095016e66589aa809b16c453f80211095012627784d2808713a4577862b085a301200ac0151cd100e60838b05012900561aa806b00521a1c32f8039002a044c0c685fd026a10da00ac35500521a1c32f806b0092010c21e8075002a10dc32280e500b6084c0a94015802a15240c685410a7600e403b835500d6296c026856f00fa28dc1a082971d6501d600a8541070a012202dc01500920ebc21e835500521a1c324865f00d6296c1d285fd091a10dc177864505520394297807d14ee29ec2228056802b0d5403a80290d0e197c03580490072022408980150c460bbc3218a36802b01d40438015032a22fa00ac0490086005401c80890226023c07783cd00521a1c324804d13c2016c4e8860d14b5023e043804900720224089807500521a1c32f806b1cde0bbc321870313c102260c6808780d600a4343865f091a0bbc02485fd00ea10dc3228d81021101d601486870cbe01ac024803901ea063424682ef00ea39bc21b80e50c8901d603580290d0e197c01c80f5031a17f4068404d809a021c082404d80722e42024c355007228ec024804d190e01d2026c0290d0e197c03586bd0a3e0132024ca3b00521a1c31b865f00d6021c02482f30d7a095c28f826303f9021e01c80f5007201ac01486870cbe06342fe8aaa80fb00e407a4075947601ac01c8a7313e21d62026c0290d0e01ac17983a303f900e6026835500521a1c021807505461d5c009866f0cbe01ac526803901d6259426f8a6a80eb01341aa80290d0e01ac03a8645032a2ce203ac0130ee901361aa80290d0e197c21b818d0cde2784021847100d6190c17783d314f1010e5c3810500521a1c32f806b00862dd42fe4043808641244f04043970e04140148687055e197c5ba8436806b00d409785870b0a21ac657814e806b026c03e858705a200f41a9402180422a9c21c857b11c613a401280350d32041c31c4035804217bc06e84390af604bc54140218872008401e84d907b211ac021864a80430134168863d0872009404d80751cea0b4c2f78089006a021c01282d3064a12e40108292806b314c31e804d05a200d421c86a7011e0e4c19b81331469023e026808905a217bc716804d004a19aa043ce2d0525013601a804d0c7a0e3c2c0404d98b610e40268211029e296c09483d909b2083c1258025006a100c21180f5166a0f340478e2f010e3852047c8af116e16cc45d4087831a03d459a8729032a0292040c0e90c3e10245af407b88420002019c68303ae074c5e38cf4800f001c0194077800e0ba203ac0070d3d01ce0038d6280e3001c2a540698abe1cba030cb5b142d015e5f98430802716c42758407060210ec106801280a72dac38a4051855e1c6a027c0eb12ca234a026c0070b1d01161578926806b001c21c84eb00a2358c0478d7b062232bc0d3886a80630e9c0fc880a8037006c788401989c216b452a830305fa0fbc22f401789d200463a280008017030c2304007800e153c2c4800b008a06941f5817b0431002e005800700e2162c2a7854d0b120044198851d007a08741ba80750dc62dec04340118022005c02b83db01ca002c2a685510bb212bc003803d07b1005e005800700e2153c2a6858918621b8c01e821c8023001c2c58551025616240388011043a002c2a7854d00e5002e2a8800b002e1dd2005c00b0b16162400b80190fc6153404940178aa2001c2c58120802300f4003400b800e01c463780111936002c1978ec71926143c64d807118de001c2a785310a5a153447a890b0976074c03d8c208017325c64d800700e2153c2a685510a6612bc1ed800b1cca034c0308ec700d1004664d807118de324c00b8459000e153c2a6850f07120cbc1988c8d1916004470c807b184212140028b328033154407b4007800e005e0388ec6800f001c03880990936005c026801916b2315c61e80bf0d423e142d080710a9e15448158065183a00c401a875101f22e9200cc04d002e026424d800700e2153c2c480a9034a1d440fb8ec5003205c402780bf00ee312411086d71ff63e142f985a1047e0b24029407780e202fc2c4854f034a3b140b8801903ee1d44485849b0b161544287807705920204032803501f21f8a040c5a10b4e3e142fa86d7047e087c61c40778a9a1624038854f034a3b140b880190ea2126c02985a11f0a1b5c14b8e1880a71544032803501f22e02027c04d015a242a026c007009e014c026404f80e2001c03b4017800e01c400b804f00ef30f40558c82809f005c003804f00a7075c0e58c50809f005c003804d96a602ac5b64017802e419c0bd83eb00a6013c018854f034a07dc00380711216013405d80ad00ee31245c7822100ca02042d385f50d6101de2878cb30416168c7eb83d1172901360388c7b16b22e0c63a87e70415005e04c849b000e01c42a785310a5a15342a88589014e242c0548c7b16b2307461e803702e612ec00b8c8303ee087403b8b51033a0c842d084cd090a3e1445788df18ea06c4026832b01420c4c63f8359080a033a054c007014e242c05480ad96ce143c5b640a9800e029c48580a91892143c62840a98132001c053890b015200dc24d83170db102a6617850f1869029e05380a9169e) (ReplayFast.packedGroup 6 0x1ac5c9863f053e0a6c31a85ff04ca01ec0018005002e03dc00e82b1000200241468579008201243d887b90062040c241846d000e3642024c003000a0a3400e8001080618bc3fd80458206049c034404180060074158800108061ed43178830806f000c00e800108061c4c01b8041077e14a41d3862f00f61dea020c003003a1c4c00084030c760904014879a806f000c00a8037006a008c0028001051a100c2748a5b07523cb431a863f0c6e0a7c32a80410e8a1e82020c003000a0a34000840300761cfc6cc8738807700745658b6516dd00de0018005003a1c4c158828d0002100c00b80f70dda096c31784db0026070415086f7099236da011c02500050056001801d054601ec01d8003003a0abc002828d002a202c31a863f0bfe0a6c14f892d00060074000840304b6040c0348acb024e21c200ac95f003900160018565000a005400b8037093a008c02c8200806f005400b80f71b2d00ae158801c803f0a8c00e40158006011401582f50c3201ec012801f059e0b4c00a8141003a005c3838bd504aa08a405b80c70296296c54f8041022a11440f58085037a10ac70c8e0d038e00dc03285a1013e0a8c6ed806d1c01011602f80028057000c16785652041007e16782d3002a00d400f816504aa1984045401f85a600d461b80158006186400e807b0aca01240ad809711c6154c00f80150056013402880450479014600b80510039013600180470b760072022c0030002100c2378419153900ae199801c802b000c4718619008e00740e081a500562bfc00a81fb00fd005603080151ca100ae0018619038238644718047034a007400b802b032e394402280eb1b4a2a7c17f8e4f055e0bcc49540459416223c50484a1093e020a015c1a5003a005c015810300a6378200fc01d045a0074022801f055e2522022c0450039007e00e80170056251a00ec01f003a26aa00fc003009a007c02389d6803f000c4f0801f004a2744000840313ca0e6c5e88a5a809b005c4dc8003003e1cdc01289d10002100c5a286350c820134027cc0714b501360018565130d007e02189c4803b007401a804911b2007401a8923003a0b8c01a8ba70006013439b801d05c600d421f8043054a069443a85650326133c00f897702063792026c01d006a010c4c682a5122d01260018009177500d601a8072803b000c0218017003a1cdc07b804913ae011c2b28b970b5a11b43a789e1009a26b43f089c115fe21ec4be80e909920152026c017009a26c443c89b512f61324102404d8fde000c39b802513a2000420188890c3e020431d8983130a09142ad84c909de0134252404980061cdc00e8043002e29542b289bd135e1f940408980803b000c00e80170fd2159439b80f70fbe1fbc24081a5008603a4024817f1b2501260408986803b279439b801701ee012400e8889099e164c3f7404d81d2187c31f85af05360f8c092401d80061cdc021828d003a21ec3d7808110e5007639b87ef01d20072024c0171371010e03d80028083005c6044027804e274201cc003000215e45ab87b6805b017427d803303aa368a00ec01701ee133c6ce401b802e1dd2004c017005a03dc004877501450026001802d003a14dc0ad85870b0a005c07b80010a7e1594198803d03860dd4806800920663d3c7c186c90081002600482d10036079a016c587002e048404d4017802e000a015c55f0206096c6f58601056a09c2014c78d0c5d001630c8003800a0a8c0014019875a018a00bc4250001005644884c5142d004e2b28016801b069455d4003800629c2002c9e70007006400a8005001a000c04685b0800b005400c8a7f109600142ed824c800b296c0068015003229fc01c804d00521a1c1be843d0c92001400981510b62067c553802b07ca0eb41f88445062a015c19e82d501de0eec30b82ec8027296c006801500320134014868706fa19240949051002600ae1be805b05460abc529808d03be24da006c0191096013400a8005116215bc1828013020e063401585b111c6003403a856d00de1a1c2fb802d0562214c427804f10ad00b601a843d005a175c0cd85c3076201c2015c015003234ac366856f10960a4c1634019809a010c5668015003216c42748005005610b42bb86870c6e01ac52783bc8057006400a802b15de16c2021c049002a0134425802b003216c402184e90d320634471806718ba12d457280790f51019e274800515de2954315842d05de15dc34382b90c6e1ab41cd836314b5012600a804d005600642d8800513a226e420885770d0e18dc2748aef0c563b844e24043800a2ef42b986870c6e2b840218a5a803300644b6801900ce005455386ba8033019c015884b002a22c400c88e3154e182402780d080332f8400c807712de01244b940778d862f8402482a514dd006600c814d1335019e015804d109622c403388e312da2664002896f127e2534239806f0d0a17fc343866f14b6177c14c825d1259019e03a82a314ba28ec208800500de1a3c13b868d0b3a01dc03389df1b32290a033c06714dd01de5328d99148101d6002806f0d1a16744e889e513c201dc03389a680d70ea452d406791520944674404f9152019a024c0490f4900ae53f804d00d6212c00a80750b6200a43468687000a13a45538035020e06341be84a900fa000c02789e5010e1acc01540878b3a))) (q (q (ReplayFast.packedGroup 5 0x1c00b8005051a00743e78003003a096c0108017002a004c0038023159a00ac40a8a5b00f62e5c40e846d04d9008600380170fbe0d6401180170012004c220857a8027001c00b8013004200bc02540218006010c0098007002e008c5668005051a0074014802f00420ac43f9825b14b609b423886ee805f001c00b803507ed00a6003801715a9004e003801700262a3a010c007002e219400e4013800e005c56a8007002e008c566839b0025005600380170eed004e00984cf1c6d004e003801711ad001e00e800701d6002e268801c800f000c00e800108060ac400a8037000e13a40058029006a296c1d480211e5a18ec31a863f0c6e091c2ce829f0caa004c008802f10421114018807b15fd00c600184e90a0e001414684c900760794579402f89d2141c0178003000a0a3400e8a2516462b2c1a0818d19520fd45e5402f80060014146803b1806289a009c0030002100c796863f053e18d41d484e9000a0a3401789fb002600ec54d402f80060ea400e85e90c6a18fc31b829f0caa01ec001864109d2141c002828d0002100c008802f007627e4222825108b900be57f8c0713fd00460018005051a0042014c00309d200141468001005201ec3a28003000a0a3400e87fd15fe096c022880a8053000c002801701ee0dbc283828d093613240df80550ffe13bc27e8dd48017000c00e800b005e00a40188a5b00261ef42f483a90f76131c31a4031800613a400e803514b617a41d480130c6a18fc01888c2805f000c2748001080600bc0108a5b07523cb400986350c7e23b4018c29f007500be01c80048053002c1cd8a5b09d200742f483a90c7618d431f8243053e2b2c01d818d036a22f4177836311f9002e0018005051a00743d88021006a296c0098893111a22642f4813d112d001e0018037002a0074002828d0002100c0358b93000e008401a8029001620b40018035003a00042018b9311f601ec31f829f159600bc1cd88c6805f008400e8797006211c4477400b800600540038021006a007401b8001080601ac5c980290c6e195447d863b0b3a002c001807b006e01ac002828d113a000c00e800108062e4c31f829f1596120c01888e08017000c03d8005051a000400e8403002e374428885151bea2a7c24b82251bf20bfc72d830b1d8206640c78d990716002c178802f111900a6001863b0482000400e840300520104024807b15f60116001863f053e0074132829b0c6a17fc0008403008901260018005051a28aa020c003000a0a3400e825b1455001e001801d0002100c01b806b172618ec12082b1000a0a34003825b0f6200a43fd4007800600740008403006e) (ReplayFast.packedGroup 4 0x24253400d801e0034009c009000e194400e400d80060044023824b0019003e00b800901ee004400d8682801700242e5801c8013000c0128003001600d40048bbb000e2362005c003001e007400580eb00260044048801511c6011c5d3400f802e0054471800f003900560058003000e00141468a33002a18fc14f863500260044003801d002e096c00c8acd004e09cc0108b1c8033000c00a863f053e18d43208007002e007c00c8021800e00740758acb0546063446c84e9117a296c1d4803b14c9007e0018011003a005412d8013000e00840758273008a007a010c003002a18d43208007002e006603d804f1571005600a8018803f01ec57c40198006001c002828d003a005c50780eb0bc201ec50d40158006004c52d807b002e001c00a8acd15e2009c2f04015800e007400b85e915be0ffc55c40138006005c003801d00262a343b180eb0032178400a4019800600740038005051a280412d8763002e2a340758011008a005603d8a908027238c5c5801c80230074003890b0546238c77d4007800600a4004802100261ecc00a8007002e008c566801d003e228451e8a49055e0e6c49884e914b6004403d80190c522bfa014c003000e005c0118acd00020014004802100261ecc14689f70736100c52d807b141a2f4450340218006)) (q (ReplayFast.packedGroup 2 0x1c00e82b10f8e238c400400d801e000c000800d065e0014146872b007a01ec00b800901ee001c3ba80131aaa011c04e88e3051e06946c48da91b4e1c9c01f4011802e0024194801c801b005c004801d001a003c1948009003a27bc1688005002e002407b8011178e00b427d803319f1003e00480070c12) (ReplayFast.packedGroup 1 0x1096007415880110006004c003801d000a0034004800108060b9c37f40078006011c471800a800b000c002828d0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27409 : (runProg 6 (evenMask 217) (s27409,get4 s27409 0) p27409).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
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
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h16 h28 h30 h63 h64 h76 h80 h84 h87 h90 h93 h100 h104 h109 h116 h117 h127 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s27409 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4963,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1082,Z5461,Z1082,Z1082⟩,⟨Z2241,(R (R (R Z6312 u16 16) u28 28) u80 80),Z2241,Z2241⟩,⟨Z3574,(R (R (R Z7297 u16 16) u28 28) u80 80),Z3574,Z3574⟩⟩,⟨⟨Z268,(R (R Z5082 u84 84) u90 90),Z268,Z268⟩,⟨Z1378,Z5650,Z1378,Z1378⟩,⟨Z2560,Z6524,Z2560,Z2560⟩,⟨Z3840,(R Z7633 u28 28),Z3840,Z3840⟩⟩,⟨⟨Z499,(R Z5185 u84 84),Z499,Z499⟩,⟨(R u100 Z1749 100),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R Z6749 u16 16) u80 80),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,(R (R Z4751 u76 76) u84 84)⟩,⟨⟨(R u65 Z849 65),(R Z5321 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1990 7),Z6056,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3121 u116 116),(R (R Z6996 u28 28) u104 104),(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R Z4874 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5015,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1135 7),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2276 100),(R Z6362 u28 28),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3663,(R (R (R Z7442 u16 16) u80 80) u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z5105 u84 84) u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5740,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2623,Z6576,Z2623,Z2623⟩,⟨(R Z4068 u93 93),(R Z7732 u116 116),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩,⟨⟨Z555,(R Z5206 u90 90),Z555,Z555⟩,⟨(R u100 Z1794 100),(R (R Z5842 u63 63) u127 127),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u57 Z2940 57),(R Z6804 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4778 u76 76)⟩,⟨⟨Z909,(R (R (R Z5351 u63 63) u90 90) u127 127),Z909,Z909⟩,⟨Z2054,Z6120,Z2054,Z2054⟩,⟨Z3351,Z7083,Z3351,Z3351⟩,(R (R (R Z4897 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5037,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1205,(R Z5537 u93 93),Z1205,Z1205⟩,⟨(R Z2396 u109 109),(R Z6412 u28 28),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3716,(R Z7491 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5140 u84 84) u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1585,(R (R (R Z5767 u63 63) u109 109) u127 127),Z1585,Z1585⟩,⟨Z2667,(R Z6648 u116 116),Z2667,Z2667⟩,⟨(R Z4356 u117 117),(R (R Z7810 u104 104) u116 116),(R Z4356 u117 117),(R Z4356 u117 117)⟩⟩,⟨⟨Z652,Z5241,Z652,Z652⟩,⟨Z1879,(R (R Z5872 u63 63) u127 127),Z1879,Z1879⟩,⟨(R u121 Z2959 121),(R Z6844 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4807 u76 76)⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R Z5387 u90 90),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6184,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3422,(R (R Z7132 u28 28) u104 104),Z3422,Z3422⟩,(R Z4919 u84 84)⟩⟩,⟨⟨⟨(R Z162 u3 3),(R Z5063 u84 84),(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u121 Z1277 121),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6468,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3780,(R Z7566 u116 116),Z3780,Z3780⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1694 65),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2809 126),Z6708,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R (R Z4646 u63 63) u109 109) u127 127)⟩,⟨⟨(R u7 Z725 7),(R (R Z5288 u109 109) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1937,Z5998,Z1937,Z1937⟩,⟨(R u121 Z3046 121),(R Z6912 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4853 u76 76)⟩,⟨⟨Z1027,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1027,Z1027⟩,⟨Z2198,Z6252,Z2198,Z2198⟩,⟨Z3505,(R Z7205 u28 28),Z3505,Z3505⟩,(R Z4943 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4969 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1106,Z5467,Z1106,Z1106⟩,⟨Z2246,(R (R Z6328 u16 16) u80 80),Z2246,Z2246⟩,⟨Z3620,(R (R Z7398 u16 16) u80 80),Z3620,Z3620⟩⟩,⟨⟨Z287,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z287,Z287⟩,⟨Z1391,Z5712,Z1391,Z1391⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6536 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3860,(R Z7687 u116 116),Z3860,Z3860⟩⟩,⟨⟨(R Z519 u3 3),(R Z5190 u84 84),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u100 Z1754 100),(R (R Z5819 u109 109) u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2884,(R Z6762 u116 116),Z2884,Z2884⟩,(R (R (R Z4760 u76 76) u84 84) u109 109)⟩,⟨⟨(R u65 Z856 65),(R (R Z5329 u90 90) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1996 7),Z6068,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3204 126),Z7039,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4883 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5019,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1143 7),(R (R Z5493 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2291 u76 76),Z6372,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3672,(R (R (R (R Z7451 u16 16) u28 28) u80 80) u116 116),Z3672,Z3672⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5110 u84 84) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5748 u117 117),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2637,Z6592,Z2637,Z2637⟩,⟨(R Z4152 u84 84),(R (R Z7746 u28 28) u116 116),(R Z4152 u84 84),(R Z4152 u84 84)⟩⟩,⟨⟨Z599,Z5213,Z599,Z599⟩,⟨Z1817,Z5850,Z1817,Z1817⟩,⟨(R u57 Z2947 57),Z6814,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4784 u76 76) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5371 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u57 Z2089 57),(R Z6130 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3359,(R Z7090 u104 104),Z3359,Z3359⟩,(R (R (R Z4902 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5046 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1222,(R (R Z5547 u93 93) u117 117),Z1222,Z1222⟩,⟨(R Z2427 u63 63),(R Z6430 u104 104),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3735,(R Z7512 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u71 Z366 71),(R Z5148 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1606,Z5771,Z1606,Z1606⟩,⟨Z2673,Z6660,Z2673,Z2673⟩,⟨(R (R Z4392 u93 93) u109 109),(R (R Z7825 u104 104) u116 116),(R (R Z4392 u93 93) u109 109),(R (R Z4392 u93 93) u109 109)⟩⟩,⟨⟨Z696,Z5259,Z696,Z696⟩,⟨Z1894,Z5964,Z1894,Z1894⟩,⟨(R u121 Z2963 121),Z6870,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4815 u76 76) u93 93)⟩,⟨⟨Z974,(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),Z974,Z974⟩,⟨Z2171,Z6200,Z2171,Z2171⟩,⟨Z3430,Z7146,Z3430,Z3430⟩,Z4926⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5068 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1352,(R (R Z5581 u93 93) u117 117),Z1352,Z1352⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6484,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3786,Z7587,Z3786,Z3786⟩⟩,⟨⟨Z453,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),Z453,Z453⟩,⟨(R u65 Z1703 65),(R Z5793 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2816 126),Z6718,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4734 u76 76)⟩,⟨⟨(R u71 Z748 71),Z5301,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1968,(R Z6012 u104 104),Z1968,Z1968⟩,⟨(R u121 Z3059 121),(R (R Z6945 u16 16) u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4859 u76 76)⟩,⟨⟨Z1046,(R Z5420 u93 93),Z1046,Z1046⟩,⟨Z2219,Z6268,Z2219,Z2219⟩,⟨Z3515,Z7241,Z3515,Z3515⟩,(R (R Z4948 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1118,(R (R Z5472 u63 63) u127 127),Z1118,Z1118⟩,⟨Z2254,(R (R (R Z6342 u16 16) u80 80) u116 116),Z2254,Z2254⟩,⟨Z3639,(R (R Z7407 u16 16) u80 80),Z3639,Z3639⟩⟩,⟨⟨Z294,(R Z5093 u84 84),Z294,Z294⟩,⟨(R (R Z1442 u84 84) u90 90),Z5722,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2607 u116 116),(R Z6548 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3866,(R (R Z7695 u28 28) u116 116),Z3866,Z3866⟩⟩,⟨⟨Z538,(R Z5195 u90 90),Z538,Z538⟩,⟨Z1758,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1758,Z1758⟩,⟨(R (R Z2899 u54 54) u64 64),(R (R Z6780 u16 16) u80 80),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R (R Z4766 u76 76) u84 84)⟩,⟨⟨Z875,(R (R Z5335 u90 90) u93 93),Z875,Z875⟩,⟨(R u71 Z2019 71),(R Z6084 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3318,(R Z7051 u116 116),Z3318,Z3318⟩,(R Z4887 u76 76)⟩⟩,⟨⟨⟨Z35,Z5023,Z35,Z35⟩,⟨(R u7 Z1149 7),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6386,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3691,(R (R Z7467 u16 16) u80 80),Z3691,Z3691⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5752 u63 63) u127 127),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2656,Z6604,Z2656,Z2656⟩,⟨(R (R Z4260 u90 90) u93 93),(R Z7755 u28 28),(R (R Z4260 u90 90) u93 93),(R (R Z4260 u90 90) u93 93)⟩⟩,⟨⟨Z620,(R Z5225 u93 93),Z620,Z620⟩,⟨(R u100 Z1859 100),Z5855,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 Z2951 121),(R Z6819 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R Z4795 u76 76) u90 90) u117 117)⟩,⟨⟨(R Z940 u3 3),(R Z5377 u90 90),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u121 Z2117 121),(R Z6152 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3378,Z7096,Z3378,Z3378⟩,(R Z4906 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5051 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5554 u93 93),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R Z2449 u109 109),(R Z6442 u116 116),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3756,(R (R Z7529 u28 28) u116 116),Z3756,Z3756⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5153 u84 84) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5776,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2681,(R Z6676 u104 104),Z2681,Z2681⟩,⟨(R Z4524 u109 109),(R Z7842 u116 116),(R Z4524 u109 109),(R Z4524 u109 109)⟩⟩,⟨⟨(R Z703 u94 94),Z5270,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1920 u117 117),Z5976,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6881 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4819 u76 76) u93 93)⟩,⟨⟨Z982,(R (R (R Z5402 u63 63) u90 90) u127 127),Z982,Z982⟩,⟨Z2183,Z6224,Z2183,Z2183⟩,⟨Z3445,(R (R Z7165 u104 104) u116 116),Z3445,Z3445⟩,Z4930⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1364 u28 28),(R (R (R Z5586 u63 63) u93 93) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2512 57),(R Z6496 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3805,Z7619,Z3805,Z3805⟩⟩,⟨⟨Z484,(R Z5176 u84 84),Z484,Z484⟩,⟨Z1720,Z5799,Z1720,Z1720⟩,⟨Z2828,(R Z6729 u116 116),Z2828,Z2828⟩,(R Z4741 u76 76)⟩,⟨⟨Z811,Z5310,Z811,Z811⟩,⟨(R Z1974 u104 104),Z6028,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6972 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R (R Z4864 u76 76) u117 117)⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z5427 u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2225,(R Z6288 u116 116),Z2225,Z2225⟩,⟨Z3545,(R (R Z7255 u28 28) u116 116),Z3545,Z3545⟩,Z4955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5008 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1126 u94 94),(R Z5477 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2269,Z6352,Z2269,Z2269⟩,⟨Z3645,(R (R (R Z7413 u16 16) u28 28) u80 80),Z3645,Z3645⟩⟩,⟨⟨Z298,(R (R Z5098 u84 84) u117 117),Z298,Z298⟩,⟨(R u30 Z1449 30),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R Z2612 u116 116),(R Z6560 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨(R Z3976 u76 76),(R Z7723 u104 104),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨(R Z544 u76 76),(R Z5201 u90 90),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1788 u3 3) u36 36),(R (R (R Z5837 u63 63) u109 109) u127 127),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨(R (R Z2928 u104 104) u128 128),(R (R (R Z6791 u16 16) u80 80) u116 116),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R Z4773 u76 76)⟩,⟨⟨Z884,(R (R (R (R Z5339 u63 63) u90 90) u93 93) u127 127),Z884,Z884⟩,⟨(R Z2024 u104 104),Z6104,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3326,(R (R Z7078 u16 16) u80 80),Z3326,Z3326⟩,(R Z4892 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5032 u109 109) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1197,(R Z5519 u93 93),Z1197,Z1197⟩,⟨(R u126 Z2390 126),Z6402,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3710,(R (R Z7483 u16 16) u80 80),Z3710,Z3710⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5123 u84 84) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1574,Z5758,Z1574,Z1574⟩,⟨(R Z2662 u116 116),(R Z6634 u104 104),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨(R (R (R Z4311 u63 63) u90 90) u127 127),(R Z7763 u28 28),(R (R (R Z4311 u63 63) u90 90) u127 127),(R (R (R Z4311 u63 63) u90 90) u127 127)⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z5231 u93 93) u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z5866,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u121 Z2955 121),(R Z6837 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4802 u76 76)⟩,⟨⟨Z958,(R (R (R Z5381 u63 63) u90 90) u127 127),Z958,Z958⟩,⟨(R Z2131 u109 109),Z6168,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3385,Z7107,Z3385,Z3385⟩,(R Z4915 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5056 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1235,(R (R Z5563 u93 93) u109 109),Z1235,Z1235⟩,⟨Z2454,Z6452,Z2454,Z2454⟩,⟨Z3762,(R Z7558 u104 104),Z3762,Z3762⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5157 u84 84) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1666 1),Z5780,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6686 u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z4582,(R (R Z7848 u104 104) u116 116),Z4582,Z4582⟩⟩,⟨⟨(R u7 Z719 7),Z5279,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1924,Z5986,Z1924,Z1924⟩,⟨(R u57 Z3022 57),Z6895,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R (R Z4837 u63 63) u76 76) u127 127)⟩,⟨⟨(R Z992 u28 28),(R Z5409 u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2188,(R (R Z6236 u16 16) u80 80),Z2188,Z2188⟩,⟨Z3495,(R (R Z7189 u16 16) u80 80),Z3495,Z3495⟩,(R (R Z4936 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5078 u84 84) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1373,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1373,Z1373⟩,⟨(R u121 Z2542 121),Z6512,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3829,(R (R Z7625 u104 104) u116 116),Z3829,Z3829⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5181 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u100 Z1740 100),Z5804,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2850 u63 63),Z6737,(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R (R Z4747 u76 76) u117 117)⟩,⟨⟨(R u65 Z840 65),(R Z5316 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1981 7),(R (R Z6044 u16 16) u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3107,(R Z6990 u116 116),Z3107,Z3107⟩,(R Z4869 u76 76)⟩,⟨⟨Z1077,Z5455,Z1077,Z1077⟩,⟨Z2237,(R (R Z6300 u16 16) u80 80),Z2237,Z2237⟩,⟨Z3568,(R (R Z7285 u104 104) u116 116),Z3568,Z3568⟩,Z4959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4965 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1088,Z5462,Z1088,Z1088⟩,⟨Z2242,(R (R Z6316 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3609,(R (R Z7303 u16 16) u80 80),Z3609,Z3609⟩⟩,⟨⟨Z269,(R (R Z5083 u84 84) u90 90),Z269,Z269⟩,⟨Z1384,(R (R Z5652 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2564,(R Z6526 u116 116),Z2564,Z2564⟩,⟨Z3854,(R (R Z7650 u28 28) u116 116),Z3854,Z3854⟩⟩,⟨⟨Z503,(R (R (R Z5186 u63 63) u84 84) u127 127),Z503,Z503⟩,⟨(R u100 Z1750 100),(R (R Z5815 u63 63) u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6751,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,(R (R (R Z4752 u76 76) u84 84) u90 90)⟩,⟨⟨(R u65 Z851 65),(R Z5322 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1992 7),Z6058,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3123 u116 116) u128 128),(R (R Z6999 u28 28) u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R (R (R Z4875 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5016,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1137 7),Z5488,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2279 100),(R Z6364 u28 28),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3665,(R (R (R Z7444 u16 16) u28 28) u80 80),Z3665,Z3665⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z5106 u84 84) u93 93),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5741,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2632,Z6580,Z2632,Z2632⟩,⟨Z4084,(R (R Z7739 u28 28) u116 116),Z4084,Z4084⟩⟩,⟨⟨Z561,(R (R (R Z5207 u63 63) u90 90) u127 127),Z561,Z561⟩,⟨(R u100 Z1796 100),(R Z5843 u117 117),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u57 Z2941 57),Z6805,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4779 u76 76)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5363 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z2055 u36 36),Z6124,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3352,Z7084,Z3352,Z3352⟩,(R (R Z4899 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5039,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1206,(R (R Z5538 u93 93) u117 117),Z1206,Z1206⟩,⟨Z2401,Z6416,Z2401,Z2401⟩,⟨Z3719,Z7497,Z3719,Z3719⟩⟩,⟨⟨(R u7 Z344 7),(R Z5143 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5768,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2668,Z6652,Z2668,Z2668⟩,⟨(R Z4380 u93 93),(R Z7817 u116 116),(R Z4380 u93 93),(R Z4380 u93 93)⟩⟩,⟨⟨Z657,Z5245,Z657,Z657⟩,⟨Z1885,Z5954,Z1885,Z1885⟩,⟨(R u121 Z2960 121),(R Z6845 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4808 u76 76)⟩,⟨⟨(R Z969 u87 87),(R Z5388 u90 90),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6188,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3425,(R Z7133 u28 28),Z3425,Z3425⟩,(R (R (R Z4920 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),(R Z5064 u84 84),(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨(R u30 Z1305 30),(R (R Z5577 u93 93) u117 117),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2481,Z6472,Z2481,Z2481⟩,⟨Z3782,(R Z7578 u28 28),Z3782,Z3782⟩⟩,⟨⟨Z436,(R (R (R Z5168 u84 84) u109 109) u117 117),Z436,Z436⟩,⟨(R u65 Z1695 65),Z5786,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2812 126),(R Z6710 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4707 u63 63) u127 127)⟩,⟨⟨(R u71 Z742 71),Z5292,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6004,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z3047 121),(R (R Z6932 u16 16) u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4856 u76 76)⟩,⟨⟨Z1032,(R Z5415 u90 90),Z1032,Z1032⟩,⟨Z2207,(R Z6256 u28 28),Z2207,Z2207⟩,⟨Z3506,Z7211,Z3506,Z3506⟩,(R Z4945 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4971 u93 93) u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1108,Z5468,Z1108,Z1108⟩,⟨Z2248,(R (R (R Z6332 u16 16) u80 80) u104 104),Z2248,Z2248⟩,⟨Z3632,(R (R Z7400 u16 16) u80 80),Z3632,Z3632⟩⟩,⟨⟨Z288,(R (R Z5088 u84 84) u93 93),Z288,Z288⟩,⟨Z1393,(R Z5713 u117 117),Z1393,Z1393⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6538 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3861,(R Z7689 u28 28),Z3861,Z3861⟩⟩,⟨⟨Z531,(R (R (R Z5191 u63 63) u84 84) u127 127),Z531,Z531⟩,⟨Z1755,(R (R (R Z5827 u63 63) u109 109) u127 127),Z1755,Z1755⟩,⟨Z2885,(R (R Z6764 u16 16) u80 80),Z2885,Z2885⟩,(R (R Z4762 u76 76) u84 84)⟩,⟨⟨Z859,(R (R Z5330 u90 90) u93 93),Z859,Z859⟩,⟨(R u7 Z1997 7),Z6072,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3205 126),Z7040,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4884 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5020 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1145 7),(R (R Z5498 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2310,Z6376,Z2310,Z2310⟩,⟨Z3675,(R (R (R Z7452 u16 16) u28 28) u80 80),Z3675,Z3675⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2651,(R Z6594 u116 116),Z2651,Z2651⟩,⟨(R Z4171 u84 84),(R (R Z7752 u28 28) u116 116),(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩,⟨⟨Z606,Z5216,Z606,Z606⟩,⟨(R u100 Z1846 100),(R (R Z5851 u63 63) u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6815,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R (R Z4785 u76 76) u90 90) u93 93)⟩,⟨⟨Z917,(R (R (R Z5372 u63 63) u90 90) u127 127),Z917,Z917⟩,⟨(R u57 Z2093 57),Z6136,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3372,Z7091,Z3372,Z3372⟩,(R (R (R Z4903 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5047 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1223,(R Z5548 u93 93),Z1223,Z1223⟩,⟨Z2432,(R Z6432 u104 104),Z2432,Z2432⟩,⟨Z3737,Z7518,Z3737,Z3737⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z5150 u84 84),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u30 Z1608 30),Z5772,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2675,Z6664,Z2675,Z2675⟩,⟨(R (R Z4408 u93 93) u117 117),(R Z7826 u104 104),(R (R Z4408 u93 93) u117 117),(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5266,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1895,Z5968,Z1895,Z1895⟩,⟨(R u121 Z2964 121),(R Z6874 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4816 u76 76) u93 93)⟩,⟨⟨Z976,(R Z5397 u90 90),Z976,Z976⟩,⟨Z2175,Z6208,Z2175,Z2175⟩,⟨Z3439,(R Z7147 u104 104),Z3439,Z3439⟩,Z4927⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5069 u84 84) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1358,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z1358,Z1358⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z6486 u116 116),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3789,(R (R Z7595 u28 28) u116 116),Z3789,Z3789⟩⟩,⟨⟨Z456,(R Z5172 u84 84),Z456,Z456⟩,⟨(R u65 Z1704 65),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2818 126),Z6720,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4735 u76 76) u90 90)⟩,⟨⟨(R u71 Z749 71),(R (R Z5302 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1971 u104 104),Z6020,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z3060 121),(R Z6957 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4861 u76 76)⟩,⟨⟨Z1047,(R Z5422 u93 93),Z1047,Z1047⟩,⟨Z2220,Z6272,Z2220,Z2220⟩,⟨Z3519,Z7244,Z3519,Z3519⟩,(R Z4949 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z4987 u117 117),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1121,(R Z5473 u109 109),Z1121,Z1121⟩,⟨Z2255,(R (R (R Z6344 u16 16) u80 80) u116 116),Z2255,Z2255⟩,⟨Z3641,(R (R Z7408 u16 16) u80 80),Z3641,Z3641⟩⟩,⟨⟨Z295,(R Z5095 u84 84),Z295,Z295⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5724 u63 63) u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2608 u116 116),(R (R Z6550 u28 28) u104 104),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3868,(R Z7696 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R Z540 u76 76),(R Z5197 u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1763,(R (R Z5832 u109 109) u117 117),Z1763,Z1763⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R (R Z6783 u16 16) u28 28) u80 80),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127)⟩,⟨⟨Z877,(R (R (R Z5336 u90 90) u93 93) u117 117),Z877,Z877⟩,⟨(R u71 Z2021 71),Z6092,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3319,(R (R Z7068 u16 16) u80 80),Z3319,Z3319⟩,(R (R (R Z4888 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5024,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1182,(R (R Z5507 u63 63) u127 127),Z1182,Z1182⟩,⟨(R (R Z2320 u46 46) u61 61),Z6392,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3696,(R (R Z7475 u16 16) u80 80),Z3696,Z3696⟩⟩,⟨⟨(R u71 Z331 71),(R Z5116 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5754,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2658,(R Z6622 u116 116),Z2658,Z2658⟩,⟨(R Z4272 u90 90),(R (R Z7757 u28 28) u116 116),(R Z4272 u90 90),(R Z4272 u90 90)⟩⟩,⟨⟨Z621,(R (R Z5227 u93 93) u109 109),Z621,Z621⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z5860,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u121 Z2952 121),(R Z6829 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4796 u76 76) u90 90)⟩,⟨⟨(R Z941 u3 3),(R (R Z5378 u90 90) u117 117),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u121 Z2119 121),Z6160,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3380,Z7103,Z3380,Z3380⟩,(R Z4911 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1230 u84 84) u87 87),(R (R (R Z5558 u63 63) u93 93) u127 127),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6444 u116 116),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3758,Z7535,Z3758,Z3758⟩⟩,⟨⟨(R u65 Z415 65),(R Z5154 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5777,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2684,(R Z6680 u104 104),Z2684,Z2684⟩,⟨Z4548,(R (R Z7844 u104 104) u116 116),Z4548,Z4548⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5271,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5978,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z3018,(R Z6883 u116 116),Z3018,Z3018⟩,(R (R (R Z4822 u76 76) u93 93) u117 117)⟩,⟨⟨Z983,(R Z5405 u90 90),Z983,Z983⟩,⟨Z2185,(R Z6226 u116 116),Z2185,Z2185⟩,⟨Z3446,(R Z7168 u116 116),Z3446,Z3446⟩,Z4931⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5073 u84 84) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1365 u28 28),(R (R Z5607 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2518 57),Z6500,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3806,(R Z7621 u116 116),Z3806,Z3806⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z5177 u63 63) u84 84) u127 127),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1729,Z5800,Z1729,Z1729⟩,⟨Z2831,(R (R Z6733 u16 16) u80 80),Z2831,Z2831⟩,(R Z4742 u76 76)⟩,⟨⟨(R u1 Z814 1),(R (R Z5311 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1975,Z6032,Z1975,Z1975⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6976,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4865 u76 76)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5430 u63 63) u93 93) u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2230,Z6292,Z2230,Z2230⟩,⟨Z3547,Z7266,Z3547,Z3547⟩,Z4956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5011 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1127 u94 94),Z5478,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u100 Z2270 100),Z6356,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3647,(R (R Z7419 u16 16) u80 80),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z304 7),(R Z5099 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u30 Z1450 30),Z5733,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2613,(R (R Z6562 u28 28) u116 116),Z2613,Z2613⟩,⟨(R (R Z3988 u76 76) u90 90),Z7727,(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩,⟨⟨Z545,(R Z5202 u90 90),Z545,Z545⟩,⟨(R (R Z1790 u3 3) u36 36),Z5838,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6793,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,(R Z4774 u76 76)⟩,⟨⟨Z885,(R Z5346 u90 90),Z885,Z885⟩,⟨Z2044,(R (R Z6112 u16 16) u80 80),Z2044,Z2044⟩,⟨Z3328,(R (R Z7079 u16 16) u80 80),Z3328,Z3328⟩,(R (R (R Z4893 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5033 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1200,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1200,Z1200⟩,⟨(R u126 Z2391 126),Z6404,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3712,(R (R (R Z7484 u16 16) u80 80) u116 116),Z3712,Z3712⟩⟩,⟨⟨(R u7 Z337 7),(R Z5124 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1577 u63 63),Z5759,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2663 u116 116),(R Z6636 u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨(R Z4316 u93 93),(R (R Z7764 u28 28) u116 116),(R Z4316 u93 93),(R Z4316 u93 93)⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z5232 u93 93),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R Z5868 u63 63) u127 127),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R u121 Z2956 121),(R Z6841 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4803 u76 76)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z5383 u90 90),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2151,Z6172,Z2151,Z2151⟩,⟨Z3386,Z7124,Z3386,Z3386⟩,(R Z4916 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5057 u84 84) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1239 57),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2459,(R Z6456 u28 28),Z2459,Z2459⟩,⟨Z3763,(R (R Z7559 u104 104) u116 116),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z424 65),(R Z5158 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1672 1),Z5781,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6688 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4584,(R Z7849 u116 116),Z4584,Z4584⟩⟩,⟨⟨(R u7 Z720 7),Z5280,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1925,Z5988,Z1925,Z1925⟩,⟨(R u57 Z3032 57),(R Z6896 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4849 u76 76)⟩,⟨⟨(R Z994 u28 28),(R Z5410 u90 90),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2189,Z6240,Z2189,Z2189⟩,⟨Z3498,(R (R (R Z7192 u16 16) u28 28) u80 80),Z3498,Z3498⟩,(R Z4937 u90 90)⟩⟩,⟨⟨⟨Z247,(R (R Z5079 u84 84) u90 90),Z247,Z247⟩,⟨Z1375,(R Z5634 u117 117),Z1375,Z1375⟩,⟨(R u121 Z2547 121),(R Z6514 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3830,(R Z7626 u104 104),Z3830,Z3830⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z5182 u63 63) u84 84) u127 127),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u100 Z1741 100),(R (R Z5806 u63 63) u127 127),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2857,(R Z6738 u28 28),Z2857,Z2857⟩,(R Z4748 u76 76)⟩,⟨⟨(R u65 Z843 65),(R Z5317 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1984 7),Z6046,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6993 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R Z4870 u76 76)⟩,⟨⟨(R u30 Z1078 30),Z5457,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2238,(R (R Z6304 u16 16) u80 80),Z2238,Z2238⟩,⟨Z3569,(R Z7288 u116 116),Z3569,Z3569⟩,Z4960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4966 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1103,(R (R Z5463 u63 63) u127 127),Z1103,Z1103⟩,⟨Z2243,(R (R Z6320 u16 16) u80 80),Z2243,Z2243⟩,⟨Z3610,(R Z7358 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z270,(R (R Z5085 u84 84) u90 90),Z270,Z270⟩,⟨Z1389,Z5710,Z1389,Z1389⟩,⟨Z2576,(R Z6528 u116 116),Z2576,Z2576⟩,⟨Z3858,(R Z7651 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R Z514 u3 3),(R (R Z5188 u84 84) u117 117),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u100 Z1752 100),(R (R Z5816 u63 63) u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6753,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,(R (R Z4758 u76 76) u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z5324 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1993 7),Z6060,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3197 126),(R Z7036 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4881 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5017 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1139 7),Z5489,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2282 100),Z6368,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3666,(R (R (R Z7447 u16 16) u28 28) u80 80),Z3666,Z3666⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5744,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2634,(R Z6584 u104 104),Z2634,Z2634⟩,⟨(R Z4092 u109 109),(R Z7742 u28 28),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z5208 u93 93),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u100 Z1797 100),(R (R Z5846 u63 63) u127 127),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u57 Z2945 57),Z6807,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4782 u76 76)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5364 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2083,Z6126,Z2083,Z2083⟩,⟨Z3353,(R Z7085 u28 28),Z3353,Z3353⟩,(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5041 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1207,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1207,Z1207⟩,⟨Z2402,Z6424,Z2402,Z2402⟩,⟨Z3722,(R Z7499 u116 116),Z3722,Z3722⟩⟩,⟨⟨(R u71 Z361 71),(R Z5146 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z5769,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2670,(R Z6654 u104 104),Z2670,Z2670⟩,⟨(R Z4384 u93 93),(R Z7821 u116 116),(R Z4384 u93 93),(R Z4384 u93 93)⟩⟩,⟨⟨(R u30 Z660 30),(R (R Z5246 u63 63) u127 127),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1888,Z5956,Z1888,Z1888⟩,⟨(R u121 Z2961 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4810 u76 76)⟩,⟨⟨Z971,(R (R (R Z5389 u63 63) u90 90) u127 127),Z971,Z971⟩,⟨Z2164,Z6192,Z2164,Z2164⟩,⟨Z3427,(R Z7134 u28 28),Z3427,Z3427⟩,(R Z4921 u90 90)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),(R Z5066 u84 84),(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5578 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6476 u104 104),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3783,Z7585,Z3783,Z3783⟩⟩,⟨⟨Z440,(R (R Z5169 u84 84) u109 109),Z440,Z440⟩,⟨(R u65 Z1698 65),(R (R Z5787 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2813 126),(R Z6712 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4716 u117 117)⟩,⟨⟨(R u71 Z745 71),Z5296,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6008,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z3048 121),(R (R Z6933 u16 16) u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4857 u76 76)⟩,⟨⟨Z1038,(R (R (R Z5416 u63 63) u90 90) u127 127),Z1038,Z1038⟩,⟨Z2210,Z6260,Z2210,Z2210⟩,⟨Z3508,(R Z7213 u116 116),Z3508,Z3508⟩,(R Z4946 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4975 u93 93) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1114,(R Z5469 u117 117),Z1114,Z1114⟩,⟨Z2249,(R (R Z6336 u16 16) u80 80),Z2249,Z2249⟩,⟨Z3633,(R (R (R Z7401 u16 16) u28 28) u80 80),Z3633,Z3633⟩⟩,⟨⟨Z292,(R Z5091 u84 84),Z292,Z292⟩,⟨Z1427,Z5714,Z1427,Z1427⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6542 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3862,(R Z7691 u28 28),Z3862,Z3862⟩⟩,⟨⟨Z532,(R (R (R Z5192 u63 63) u84 84) u127 127),Z532,Z532⟩,⟨Z1756,(R (R Z5828 u109 109) u117 117),Z1756,Z1756⟩,⟨Z2888,(R Z6769 u28 28),Z2888,Z2888⟩,(R (R Z4763 u76 76) u84 84)⟩,⟨⟨Z864,(R (R Z5331 u90 90) u93 93),Z864,Z864⟩,⟨(R u71 Z2016 71),Z6076,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3207 126),(R Z7043 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R Z4885 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5021 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1146 7),Z5500,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2313,Z6380,Z2313,Z2313⟩,⟨Z3689,(R (R Z7464 u16 16) u80 80),Z3689,Z3689⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5112 u84 84) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5750,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2652,(R Z6596 u116 116),Z2652,Z2652⟩,⟨(R Z4192 u90 90),(R Z7753 u28 28),(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩,⟨⟨Z609,(R (R Z5221 u63 63) u127 127),Z609,Z609⟩,⟨(R u100 Z1848 100),(R (R Z5852 u63 63) u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2949 121),(R Z6816 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4793 u76 76) u90 90)⟩,⟨⟨Z926,(R Z5373 u90 90),Z926,Z926⟩,⟨(R u57 Z2095 57),Z6144,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3373,Z7092,Z3373,Z3373⟩,(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5048,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1224,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1224,Z1224⟩,⟨Z2434,Z6436,Z2434,Z2434⟩,⟨Z3738,(R Z7520 u116 116),Z3738,Z3738⟩⟩,⟨⟨Z387,(R Z5151 u84 84),Z387,Z387⟩,⟨Z1637,(R (R Z5773 u63 63) u127 127),Z1637,Z1637⟩,⟨Z2677,(R Z6666 u116 116),Z2677,Z2677⟩,⟨(R (R (R Z4418 u63 63) u93 93) u127 127),(R Z7832 u116 116),(R (R (R Z4418 u63 63) u93 93) u127 127),(R (R (R Z4418 u63 63) u93 93) u127 127)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5267 u63 63) u127 127),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1897,(R (R Z5972 u16 16) u80 80),Z1897,Z1897⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6878,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4817 u76 76) u93 93)⟩,⟨⟨Z977,(R Z5398 u90 90),Z977,Z977⟩,⟨Z2177,Z6212,Z2177,Z2177⟩,⟨Z3441,(R Z7156 u116 116),Z3441,Z3441⟩,Z4928⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5070 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1359,(R Z5584 u93 93),Z1359,Z1359⟩,⟨Z2507,Z6492,Z2507,Z2507⟩,⟨Z3800,(R Z7596 u28 28),Z3800,Z3800⟩⟩,⟨⟨Z459,(R Z5173 u84 84),Z459,Z459⟩,⟨Z1706,Z5796,Z1706,Z1706⟩,⟨Z2825,(R Z6721 u28 28),Z2825,Z2825⟩,(R Z4736 u76 76)⟩,⟨⟨(R u71 Z751 71),(R (R Z5306 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1972 u104 104),(R Z6022 u116 116),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z3069 u127 127),Z6960,(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R Z4862 u76 76)⟩,⟨⟨Z1049,(R (R Z5423 u93 93) u109 109),Z1049,Z1049⟩,⟨Z2222,(R Z6276 u104 104),Z2222,Z2222⟩,⟨Z3522,Z7245,Z3522,Z3522⟩,(R Z4950 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5002,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1123 u94 94),Z5474,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2258,(R (R Z6348 u16 16) u80 80),Z2258,Z2258⟩,⟨Z3642,(R (R (R Z7409 u16 16) u80 80) u116 116),Z3642,Z3642⟩⟩,⟨⟨Z296,(R Z5096 u84 84),Z296,Z296⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5727 u109 109),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2610 u116 116),(R (R Z6552 u28 28) u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3875,Z7715,Z3875,Z3875⟩⟩,⟨⟨(R Z541 u76 76),(R Z5198 u90 90),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1765,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z1765,Z1765⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z6789 u16 16) u80 80),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R (R Z4768 u76 76) u90 90)⟩,⟨⟨Z879,(R (R Z5337 u90 90) u93 93),Z879,Z879⟩,⟨(R u71 Z2022 71),(R Z6094 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3322,(R (R Z7069 u16 16) u80 80),Z3322,Z3322⟩,(R Z4889 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5026,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1193,(R (R Z5508 u63 63) u127 127),Z1193,Z1193⟩,⟨(R u126 Z2386 126),(R Z6394 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3707,(R (R (R Z7479 u16 16) u80 80) u104 104),Z3707,Z3707⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z5120 u84 84),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1553,Z5755,Z1553,Z1553⟩,⟨(R Z2660 u116 116),Z6628,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R Z4276 u90 90),(R (R Z7759 u28 28) u104 104),(R Z4276 u90 90),(R Z4276 u90 90)⟩⟩,⟨⟨Z623,(R Z5228 u93 93),Z623,Z623⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R Z5862 u63 63) u127 127),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u121 Z2953 121),Z6835,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4797 u76 76) u90 90)⟩,⟨⟨(R Z942 u3 3),(R Z5379 u90 90),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u121 Z2123 121),(R Z6162 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3382,Z7104,Z3382,Z3382⟩,(R Z4912 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5054,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1231 u84 84) u87 87),(R (R Z5561 u93 93) u109 109),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6448,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3759,(R Z7544 u116 116),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z418 65),(R Z5155 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1659,(R (R Z5778 u63 63) u127 127),Z1659,Z1659⟩,⟨(R Z2692 u36 36),(R (R Z6682 u104 104) u116 116),(R Z2692 u36 36),(R Z2692 u36 36)⟩,⟨Z4566,(R Z7845 u104 104),Z4566,Z4566⟩⟩,⟨⟨Z705,Z5275,Z705,Z705⟩,⟨(R (R Z1922 u109 109) u117 117),Z5980,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z3020 57),(R (R Z6886 u16 16) u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4823 u76 76) u93 93)⟩,⟨⟨Z986,(R Z5406 u90 90),Z986,Z986⟩,⟨Z2186,(R Z6228 u116 116),Z2186,Z2186⟩,⟨Z3447,(R Z7172 u116 116),Z3447,Z3447⟩,Z4934⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1370,Z5614,Z1370,Z1370⟩,⟨(R u121 Z2535 121),Z6502,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3823,Z7622,Z3823,Z3823⟩⟩,⟨⟨(R Z488 u76 76),(R Z5178 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1734 u36 36),(R (R Z5801 u63 63) u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2837,Z6734,Z2837,Z2837⟩,(R Z4745 u76 76)⟩,⟨⟨(R u1 Z817 1),(R (R Z5312 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1976 u104 104),Z6036,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6982 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4866 u76 76)⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5439 u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2233,(R (R Z6294 u16 16) u80 80),Z2233,Z2233⟩,⟨Z3550,(R Z7267 u104 104),Z3550,Z3550⟩,Z4957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5012,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1128 u94 94),(R (R Z5480 u63 63) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2271,Z6358,Z2271,Z2271⟩,⟨Z3649,(R (R Z7420 u16 16) u80 80),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u30 Z1455 30),(R (R Z5737 u63 63) u127 127),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2619,(R (R Z6564 u28 28) u116 116),Z2619,Z2619⟩,⟨(R Z4012 u76 76),(R Z7728 u116 116),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩,⟨⟨Z548,(R Z5203 u90 90),Z548,Z548⟩,⟨(R Z1791 u3 3),Z5840,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z6795,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,(R Z4775 u76 76)⟩,⟨⟨Z887,(R (R Z5348 u90 90) u117 117),Z887,Z887⟩,⟨(R Z2052 u36 36),Z6114,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3335,(R (R (R Z7080 u16 16) u80 80) u116 116),Z3335,Z3335⟩,(R Z4895 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1201,(R Z5532 u93 93),Z1201,Z1201⟩,⟨(R u126 Z2393 126),Z6406,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3713,(R (R (R Z7486 u16 16) u80 80) u116 116),Z3713,Z3713⟩⟩,⟨⟨(R u7 Z338 7),(R Z5125 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1578 u63 63),(R (R Z5760 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2664 u116 116),Z6644,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z4328,(R (R Z7766 u28 28) u116 116),Z4328,Z4328⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5233 u93 93),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1871,(R Z5869 u117 117),Z1871,Z1871⟩,⟨(R u121 Z2957 121),(R Z6842 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4804 u76 76)⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z5384 u90 90),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z6176 u16 16) u80 80),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3388,(R Z7126 u116 116),Z3388,Z3388⟩,(R (R Z4917 u84 84) u117 117)⟩⟩,⟨⟨⟨Z141,(R Z5058 u84 84),Z141,Z141⟩,⟨(R u57 Z1248 57),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6460,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3775,Z7561,Z3775,Z3775⟩⟩,⟨⟨(R u65 Z427 65),(R Z5159 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1689 65),(R (R Z5782 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6700,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z4590 u109 109),(R Z7851 u116 116),(R Z4590 u109 109),(R Z4590 u109 109)⟩⟩,⟨⟨(R u7 Z722 7),Z5282,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1928,(R Z5992 u28 28),Z1928,Z1928⟩,⟨(R u57 Z3033 57),Z6909,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4850 u76 76)⟩,⟨⟨(R Z995 u28 28),(R (R (R Z5411 u63 63) u90 90) u127 127),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z2194,Z6244,Z2194,Z2194⟩,⟨Z3501,(R (R Z7198 u16 16) u80 80),Z3501,Z3501⟩,(R Z4941 u90 90)⟩⟩,⟨⟨⟨Z259,(R (R (R Z5080 u84 84) u90 90) u109 109),Z259,Z259⟩,⟨Z1376,Z5644,Z1376,Z1376⟩,⟨(R u121 Z2548 121),(R Z6516 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3833,Z7627,Z3833,Z3833⟩⟩,⟨⟨Z493,(R (R Z5183 u84 84) u117 117),Z493,Z493⟩,⟨Z1744,Z5808,Z1744,Z1744⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6745,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,(R Z4749 u76 76)⟩,⟨⟨(R u65 Z845 65),(R Z5318 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1986 7),Z6048,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6994 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R Z4871 u76 76)⟩,⟨⟨Z1079,Z5458,Z1079,Z1079⟩,⟨Z2239,(R (R Z6308 u16 16) u80 80),Z2239,Z2239⟩,⟨Z3570,(R (R Z7293 u16 16) u80 80),Z3570,Z3570⟩,Z4961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4968 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1105,Z5464,Z1105,Z1105⟩,⟨Z2245,(R (R Z6324 u16 16) u80 80),Z2245,Z2245⟩,⟨Z3613,(R (R Z7360 u28 28) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z271,(R (R Z5086 u84 84) u90 90),Z271,Z271⟩,⟨Z1390,Z5711,Z1390,Z1390⟩,⟨(R (R Z2581 u54 54) u58 58),Z6532,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3859,(R Z7685 u116 116),Z3859,Z3859⟩⟩,⟨⟨(R Z515 u3 3),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u100 Z1753 100),(R Z5818 u109 109),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2878,(R Z6754 u28 28),Z2878,Z2878⟩,(R (R Z4759 u76 76) u84 84)⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1995 7),(R Z6064 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3198 126),(R (R Z7038 u16 16) u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R (R (R Z4882 u63 63) u76 76) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5018,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1141 7),(R Z5490 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2285 100),Z6370,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3670,(R (R (R Z7449 u16 16) u28 28) u80 80),Z3670,Z3670⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5108 u84 84) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5745,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2635,Z6588,Z2635,Z2635⟩,⟨(R Z4150 u84 84),(R (R Z7743 u28 28) u104 104),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩,⟨⟨(R Z570 u28 28),Z5211,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u100 Z1799 100),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u57 Z2946 57),(R Z6808 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4783 u63 63) u76 76) u127 127)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5368 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 Z2086 57),Z6128,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3357,Z7088,Z3357,Z3357⟩,(R Z4901 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5044,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1208,(R Z5542 u93 93),Z1208,Z1208⟩,⟨(R Z2425 u63 63),Z6428,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3733,Z7500,Z3733,Z3733⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5770 u117 117),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2671,(R Z6656 u104 104),Z2671,Z2671⟩,⟨(R Z4388 u93 93),Z7822,(R Z4388 u93 93),(R Z4388 u93 93)⟩⟩,⟨⟨Z683,Z5258,Z683,Z683⟩,⟨Z1893,Z5960,Z1893,Z1893⟩,⟨(R u121 Z2962 121),(R Z6847 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4812 u63 63) u76 76) u127 127)⟩,⟨⟨Z973,(R (R Z5395 u90 90) u109 109),Z973,Z973⟩,⟨Z2166,(R Z6196 u28 28),Z2166,Z2166⟩,⟨Z3428,(R (R Z7135 u28 28) u116 116),Z3428,Z3428⟩,Z4922⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u36 36),(R Z5067 u84 84),(R (R Z165 u3 3) u36 36),(R (R Z165 u3 3) u36 36)⟩,⟨Z1341,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1341,Z1341⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6480,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3784,(R Z7586 u116 116),Z3784,Z3784⟩⟩,⟨⟨Z452,(R (R Z5170 u84 84) u109 109),Z452,Z452⟩,⟨(R u65 Z1701 65),(R (R Z5792 u109 109) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2815 126),(R (R Z6716 u16 16) u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4732 u63 63) u127 127)⟩,⟨⟨(R u71 Z746 71),Z5300,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1957,(R Z6010 u104 104),Z1957,Z1957⟩,⟨(R u121 Z3058 121),(R (R Z6942 u16 16) u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R (R Z4858 u63 63) u76 76) u127 127)⟩,⟨⟨Z1044,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1044,Z1044⟩,⟨Z2212,Z6264,Z2212,Z2212⟩,⟨Z3509,Z7223,Z3509,Z3509⟩,(R Z4947 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4977 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1115,Z5470,Z1115,Z1115⟩,⟨Z2252,(R (R Z6340 u16 16) u80 80),Z2252,Z2252⟩,⟨Z3635,(R (R Z7404 u16 16) u80 80),Z3635,Z3635⟩⟩,⟨⟨Z293,(R Z5092 u84 84),Z293,Z293⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5716 u63 63) u127 127),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2605,(R Z6544 u28 28),Z2605,Z2605⟩,⟨Z3863,(R (R Z7692 u28 28) u104 104),Z3863,Z3863⟩⟩,⟨⟨Z535,(R Z5193 u90 90),Z535,Z535⟩,⟨Z1757,(R Z5829 u109 109),Z1757,Z1757⟩,⟨Z2897,(R (R Z6779 u16 16) u80 80),Z2897,Z2897⟩,(R (R Z4765 u76 76) u84 84)⟩,⟨⟨Z873,(R (R Z5333 u90 90) u93 93),Z873,Z873⟩,⟨(R u71 Z2018 71),(R Z6082 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7049,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,(R Z4886 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5022,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1148 7),(R (R Z5502 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6382 u104 104),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3690,(R (R (R Z7466 u16 16) u80 80) u116 116),Z3690,Z3690⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5113 u84 84) u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5751 u63 63) u127 127),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2655,Z6600,Z2655,Z2655⟩,⟨(R Z4200 u93 93),(R (R Z7754 u28 28) u104 104),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩,⟨⟨Z615,(R Z5224 u93 93),Z615,Z615⟩,⟨(R u100 Z1853 100),Z5854,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2950 121),Z6817,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4794 u76 76) u90 90)⟩,⟨⟨(R Z938 u3 3),(R Z5376 u90 90),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u121 Z2112 121),Z6148,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3375,(R Z7093 u116 116),Z3375,Z3375⟩,(R (R Z4905 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5050 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1228,(R (R Z5551 u93 93) u109 109),Z1228,Z1228⟩,⟨(R (R Z2448 u109 109) u127 127),Z6440,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3754,(R Z7523 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R u1 Z389 1),(R Z5152 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5774,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2679,Z6672,Z2679,Z2679⟩,⟨(R (R (R Z4419 u63 63) u93 93) u127 127),(R Z7840 u116 116),(R (R (R Z4419 u63 63) u93 93) u127 127),(R (R (R Z4419 u63 63) u93 93) u127 127)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5268,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R Z1919 u109 109),Z5974,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6879 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R (R Z4818 u76 76) u93 93) u109 109)⟩,⟨⟨Z980,(R Z5400 u90 90),Z980,Z980⟩,⟨Z2180,(R Z6216 u104 104),Z2180,Z2180⟩,⟨Z3443,(R Z7158 u104 104),Z3443,Z3443⟩,(R Z4929 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5071 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1363 u28 28),(R (R (R Z5585 u63 63) u93 93) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2509 57),(R Z6494 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3803,Z7612,Z3803,Z3803⟩⟩,⟨⟨Z473,(R (R Z5174 u84 84) u117 117),Z473,Z473⟩,⟨Z1712,Z5797,Z1712,Z1712⟩,⟨Z2826,(R Z6726 u104 104),Z2826,Z2826⟩,(R (R Z4737 u76 76) u93 93)⟩,⟨⟨(R Z754 u80 80),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1973 u104 104),(R Z6024 u116 116),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3071,(R Z6969 u116 116),Z3071,Z3071⟩,(R Z4863 u76 76)⟩,⟨⟨(R (R Z1072 u87 87) u117 117),(R Z5426 u93 93),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2224,Z6284,Z2224,Z2224⟩,⟨Z3524,(R Z7253 u28 28),Z3524,Z3524⟩,(R (R (R Z4951 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5006,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1124 u94 94),Z5475,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2261,Z6350,Z2261,Z2261⟩,⟨Z3644,(R (R Z7412 u16 16) u80 80),Z3644,Z3644⟩⟩,⟨⟨Z297,(R Z5097 u84 84),Z297,Z297⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5728 u109 109) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2611,(R Z6554 u28 28),Z2611,Z2611⟩,⟨Z3881,Z7719,Z3881,Z3881⟩⟩,⟨⟨(R Z543 u76 76),(R Z5199 u90 90),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1787 u3 3) u36 36),(R (R (R Z5836 u63 63) u109 109) u127 127),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R Z6790 u16 16) u80 80),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,(R (R Z4770 u76 76) u93 93)⟩,⟨⟨Z882,(R (R Z5338 u90 90) u93 93),Z882,Z882⟩,⟨(R u71 Z2023 71),Z6100,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3323,(R (R (R Z7072 u16 16) u28 28) u80 80),Z3323,Z3323⟩,(R Z4891 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5028 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1195,(R (R Z5517 u93 93) u117 117),Z1195,Z1195⟩,⟨(R u126 Z2388 126),Z6400,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3708,(R (R (R (R Z7481 u16 16) u80 80) u104 104) u116 116),Z3708,Z3708⟩⟩,⟨⟨Z334,(R Z5122 u84 84),Z334,Z334⟩,⟨Z1554,Z5756,Z1554,Z1554⟩,⟨(R Z2661 u116 116),Z6632,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨(R (R (R Z4310 u63 63) u90 90) u127 127),(R (R (R Z7761 u28 28) u104 104) u116 116),(R (R (R Z4310 u63 63) u90 90) u127 127),(R (R (R Z4310 u63 63) u90 90) u127 127)⟩⟩,⟨⟨Z625,(R Z5230 u93 93),Z625,Z625⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z5863 u117 117),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u121 Z2954 121),Z6836,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R (R Z4798 u63 63) u76 76) u90 90) u127 127)⟩,⟨⟨(R Z943 u3 3),(R Z5380 u90 90),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u121 Z2125 121),(R Z6164 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3384,(R Z7105 u116 116),Z3384,Z3384⟩,(R Z4914 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5055 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1233 u84 84) u87 87),(R (R (R Z5562 u93 93) u109 109) u117 117),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6450,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3760,Z7548,Z3760,Z3760⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1663 1),(R Z5779 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2735,(R (R Z6684 u104 104) u116 116),Z2735,Z2735⟩,⟨Z4568,(R (R Z7846 u104 104) u116 116),Z4568,Z4568⟩⟩,⟨⟨(R u7 Z716 7),Z5278,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5984,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z3021 57),Z6893,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R (R (R Z4825 u63 63) u76 76) u93 93) u127 127)⟩,⟨⟨Z989,(R (R (R Z5407 u63 63) u90 90) u127 127),Z989,Z989⟩,⟨Z2187,Z6232,Z2187,Z2187⟩,⟨Z3488,(R (R Z7188 u16 16) u80 80),Z3488,Z3488⟩,Z4935⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5077 u84 84) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1372,(R (R Z5624 u63 63) u127 127),Z1372,Z1372⟩,⟨(R u121 Z2541 121),Z6508,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3824,(R Z7623 u104 104),Z3824,Z3824⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5180 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1735 u36 36),Z5802,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2849 u63 63),Z6735,(R Z2849 u63 63),(R Z2849 u63 63)⟩,(R Z4746 u76 76)⟩,⟨⟨(R u1 Z823 1),(R (R Z5313 u90 90) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1977,Z6040,Z1977,Z1977⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6987 u104 104),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R (R (R Z4867 u63 63) u76 76) u127 127)⟩,⟨⟨Z1076,Z5454,Z1076,Z1076⟩,⟨Z2236,(R (R Z6296 u16 16) u80 80),Z2236,Z2236⟩,⟨Z3564,(R Z7278 u104 104),Z3564,Z3564⟩,(R Z4958 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5013 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1132 7),(R Z5483 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2273 100),Z6360,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3651,(R (R (R Z7421 u16 16) u80 80) u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z5104 u84 84) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1461,Z5738,Z1461,Z1461⟩,⟨Z2620,Z6572,Z2620,Z2620⟩,⟨(R Z4060 u90 90),Z7729,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩,⟨⟨Z550,(R Z5205 u90 90),Z550,Z550⟩,⟨(R u100 Z1792 100),Z5841,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u57 Z2939 57),(R Z6796 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4777 u76 76)⟩,⟨⟨Z897,(R Z5350 u90 90),Z897,Z897⟩,⟨(R Z2053 u36 36),Z6116,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3337,Z7082,Z3337,Z3337⟩,(R Z4896 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5036,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1203,(R (R Z5534 u93 93) u109 109),Z1203,Z1203⟩,⟨(R u126 Z2394 126),Z6408,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3715,Z7490,Z3715,Z3715⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1579 u63 63),(R Z5763 u109 109),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2665,(R Z6646 u116 116),Z2665,Z2665⟩,⟨(R Z4340 u109 109),(R (R Z7768 u28 28) u116 116),(R Z4340 u109 109),(R Z4340 u109 109)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R (R Z5234 u63 63) u93 93) u127 127),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1876,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1876,Z1876⟩,⟨(R u121 Z2958 121),(R (R Z6843 u28 28) u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4806 u76 76)⟩,⟨⟨(R Z967 u84 84),(R Z5385 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6180,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3390,(R Z7131 u28 28),Z3390,Z3390⟩,(R Z4918 u84 84)⟩⟩,⟨⟨⟨Z158,(R (R Z5059 u84 84) u93 93),Z158,Z158⟩,⟨(R u121 Z1276 121),(R Z5575 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6464,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3776,(R Z7562 u116 116),Z3776,Z3776⟩⟩,⟨⟨(R u65 Z428 65),(R Z5163 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1692 65),(R Z5783 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6704 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4603,(R Z7852 u116 116),Z4603,Z4603⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5284 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1931,Z5996,Z1931,Z1931⟩,⟨(R u57 Z3034 57),Z6911,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4852 u76 76)⟩,⟨⟨Z1023,(R (R Z5412 u90 90) u117 117),Z1023,Z1023⟩,⟨Z2196,Z6248,Z2196,Z2196⟩,⟨Z3503,(R (R (R Z7200 u16 16) u80 80) u116 116),Z3503,Z3503⟩,(R Z4942 u90 90)⟩⟩,⟨⟨⟨Z267,(R (R Z5081 u84 84) u90 90),Z267,Z267⟩,⟨Z1377,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1377,Z1377⟩,⟨(R Z2556 u117 117),Z6518,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3835,(R Z7632 u116 116),Z3835,Z3835⟩⟩,⟨⟨Z496,(R Z5184 u84 84),Z496,Z496⟩,⟨Z1746,(R (R Z5810 u63 63) u127 127),Z1746,Z1746⟩,⟨(R (R Z2874 u87 87) u117 117),(R Z6746 u116 116),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,(R (R (R Z4750 u63 63) u76 76) u127 127)⟩,⟨⟨(R u65 Z847 65),(R (R Z5319 u90 90) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1987 7),Z6052,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3120 u128 128),(R Z6995 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4873 u76 76)⟩,⟨⟨(R u30 Z1081 30),Z5459,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2240,(R (R (R Z6310 u16 16) u28 28) u80 80),Z2240,Z2240⟩,⟨Z3572,(R (R Z7294 u16 16) u80 80),Z3572,Z3572⟩,(R Z4962 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27409 ok27409)
