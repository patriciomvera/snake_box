import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s23933 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026943869403299936) (lf 90117) (lf 90117)) (node (lf 59926403915789) (lf 1144019866924793920) (lf 59926403915789) (lf 59926403915789)) (node (lf 48934106488855) (lf 7305793441184017317910) (lf 48934106488855) (lf 48934106488855)) (lf 3211535)) (node (node (lf 9664798852) (lf 136347495612440) (lf 9664798852) (lf 9664798852)) (node (lf 34638307581975) (lf 1103473177297993736) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 1071957878195994672) (lf 1826911) (lf 1826911)) (lf 3260743)) (node (node (lf 10403111059) (lf 126455380754476) (lf 10403111059) (lf 10403111059)) (node (lf 12953559225) (lf 855785093397463048) (lf 12953559225) (lf 12953559225)) (lf 1892581) (lf 3441021)) (node (node (lf 6375858207) (lf 8486367059599694495788) (lf 6375858207) (lf 6375858207)) (node (lf 12249124504285802479684) (lf 909828289194442764) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 8121147447) (lf 12885426183))) (node (node (node (lf 1204359) (lf 85766739034136) (lf 1204359) (lf 1204359)) (node (lf 8707709976289488486564) (lf 123151745466440) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53332287348761) (lf 7969885237237047148570) (lf 53332287348761) (lf 53332287348761)) (lf 3162395)) (node (node (lf 702640716170477700) (lf 136349911810076) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7010591510958326464662) (lf 1103503967784779846) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401457315920) (lf 1071964475802632260) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424597)) (node (node (lf 954848892909928580) (lf 123158187999296) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 14161633475) (lf 8191237149027105013768) (lf 14161633475) (lf 14161633475)) (lf 1941733) (lf 85771235328024)) (node (node (lf 11476967587) (lf 1116987273641639980) (lf 11476967587) (lf 11476967587)) (node (lf 16040730831) (lf 7305649324896429572116) (lf 16040730831) (lf 16040730831)) (lf 25233924214) (lf 17046683659))) (node (node (node (lf 2483134469) (lf 16643981336) (lf 2483134469) (lf 2483134469)) (node (lf 11879702699) (lf 1117019159478976584) (lf 11879702699) (lf 11879702699)) (node (lf 103972048137830297584074776) (lf 7969930278730879074340) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3375405)) (node (node (lf 1433739) (lf 9371810766343270563868) (lf 1433739) (lf 1433739)) (node (lf 172627486654490) (lf 7969660047360073564168) (lf 172627486654490) (lf 172627486654490)) (node (lf 15369789635) (lf 7453376426261984362564) (lf 15369789635) (lf 15369789635)) (lf 3457381)) (node (node (lf 48929945346057) (lf 125358553464916) (lf 48929945346057) (lf 48929945346057)) (node (lf 47833655337027) (lf 6272559594774731063308) (lf 47833655337027) (lf 47833655337027)) (lf 1144045712428351662) (lf 123154631229464)) (node (node (lf 125355869642914) (lf 1008906378532159542) (lf 125355869642914) (lf 125355869642914)) (node (lf 5839167571) (lf 7674737328758622568468) (lf 5839167571) (lf 5839167571)) (lf 1720444884563640382) (lf 1008906381149601846))) (node (node (node (lf 319495) (lf 116553870278680) (lf 319495) (lf 319495)) (node (lf 106114751783085) (lf 1144030862041235540) (lf 106114751783085) (lf 106114751783085)) (node (lf 122060556288154) (lf 7969930279830390702118) (lf 122060556288154) (lf 122060556288154)) (lf 3522871)) (node (node (lf 14026940557) (lf 1035913683047989276) (lf 14026940557) (lf 14026940557)) (node (lf 140200551833775) (lf 7969732104954111623176) (lf 140200551833775) (lf 140200551833775)) (lf 9003074083391570215076) (lf 3391859)) (node (node (lf 14832345243) (lf 126459138850916) (lf 14832345243) (lf 14832345243)) (node (lf 44535120453641) (lf 6125057699778824273932) (lf 44535120453641) (lf 44535120453641)) (lf 2007267) (lf 85770967367708)) (node (node (lf 1035927981531652230) (lf 9150620988537844842550) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12544182333624451366932) (lf 7674593214670058078230) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3350935) (lf 139647037456456)))) (node (node (node (node (lf 155659) (lf 1117015861950873696) (lf 155659) (lf 155659)) (node (lf 97318390292621) (lf 8486529200181396406336) (lf 97318390292621) (lf 97318390292621)) (node (lf 65427317907479) (lf 7969885235038023893014) (lf 65427317907479) (lf 65427317907479)) (lf 3326223)) (node (node (lf 352267) (lf 1117015860944044056) (lf 352267) (lf 352267)) (node (lf 1396180759362191382) (lf 1103500665089097736) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 12913153249393488019486) (lf 7674737344151785357360) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3424585)) (node (node (lf 14161240211) (lf 105565330604086) (lf 14161240211) (lf 14161240211)) (node (lf 1597507) (lf 972878683709308936) (lf 1597507) (lf 1597507)) (lf 59930564976683) (lf 3359103)) (node (node (lf 15101075601) (lf 954857684640268332) (lf 15101075601) (lf 15101075601)) (node (lf 5436465223) (lf 7305793435686459179020) (lf 5436465223) (lf 5436465223)) (lf 7986798679) (lf 704523))) (node (node (node (lf 1335435) (lf 85769020735512) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488437388) (lf 136347495612488) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53332287332425) (lf 7969759141945038684196) (lf 53332287332425) (lf 53332287332425)) (lf 3375389)) (node (node (lf 139275) (lf 9150359765465805717532) (lf 139275) (lf 139275)) (node (lf 9076653869361651826838) (lf 6272523563778688778248) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025179345) (lf 1071965575314260038) (lf 123710025179345) (lf 123710025179345)) (lf 3408215)) (node (node (lf 116558702747780) (lf 136352327729216) (lf 116558702747780) (lf 116558702747780)) (node (lf 5704851525) (lf 7969885227341442498568) (lf 5704851525) (lf 5704851525)) (lf 69826438324327) (lf 94567328481304)) (node (node (lf 12013854883) (lf 9371954890327439704108) (lf 12013854883) (lf 12013854883)) (node (lf 14966972615) (lf 7969759133148945661972) (lf 14966972615) (lf 14966972615)) (lf 16711884985) (lf 94567060389932))) (node (node (node (lf 10000343173) (lf 1026915279751708696) (lf 10000343173) (lf 10000343173)) (node (lf 11745452199) (lf 1144050653250650184) (lf 11745452199) (lf 11745452199)) (node (lf 136354476007636) (lf 855785095410728998) (lf 136354476007636) (lf 136354476007636)) (lf 3211569)) (node (node (lf 1695919) (lf 1026906483658915868) (lf 1695919) (lf 1695919)) (node (lf 12684992669) (lf 828744803935240200) (lf 12684992669) (lf 12684992669)) (node (lf 1035953273856082082) (lf 8781541999571487998020) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3359083)) (node (node (lf 1269787) (lf 139652204838996) (lf 1269787) (lf 1269787)) (node (lf 98531217785703672605851654) (lf 7231790286609372577804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1958097) (lf 139647305891864)) (node (node (lf 125355869642884) (lf 1116992771199664182) (lf 125355869642884) (lf 125355869642884)) (node (lf 14295916739) (lf 7969930269934786052116) (lf 14295916739) (lf 14295916739)) (lf 140204310257855) (lf 1116992772475125814))) (node (node (node (lf 1368199) (lf 7114129432) (lf 1368199) (lf 1368199)) (node (lf 12953460909) (lf 1117019159478976598) (lf 12953460909) (lf 12953460909)) (node (lf 6510321749) (lf 882806693443436586) (lf 6510321749) (lf 6510321749)) (lf 3473723)) (node (node (lf 1450129) (lf 8486511165991677591580) (lf 1450129) (lf 1450129)) (node (lf 1144019871287656622) (lf 7231871349203642138632) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 65427854647335) (lf 3375481)) (node (node (lf 10537312397) (lf 15435907174) (lf 10537312397) (lf 10537312397)) (node (lf 48933166948361) (lf 7453223273088327909388) (lf 48933166948361) (lf 48933166948361)) (lf 2023603) (lf 1008892087766876188)) (node (node (lf 90068884478223274941366282) (lf 1026926274868215872) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 117112149942421) (lf 7305703369191469744150) (lf 117112149942421) (lf 117112149942421)) (lf 3383707) (lf 1026937269984591883)))) (node (node (node (node (lf 548883) (lf 1117018059967332363) (lf 548883) (lf 548883)) (node (lf 130303739125901) (lf 1144019866924957760) (lf 130303739125901) (lf 130303739125901)) (node (lf 103367511432038939215052822) (lf 828753601236353050) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3162391)) (node (node (lf 1400971) (lf 100066027552796) (lf 1400971) (lf 1400971)) (node (lf 105015777091735) (lf 1103490770423824406) (lf 105015777091735) (lf 105015777091735)) (node (lf 140202833862863) (lf 891817192172601406) (lf 140202833862863) (lf 140202833862863)) (lf 3342667)) (node (node (lf 46731190542357) (lf 125356540198966) (lf 46731190542357) (lf 46731190542357)) (node (lf 5033746499) (lf 7305766411889671651336) (lf 5033746499) (lf 5033746499)) (lf 13355929156955920744490) (lf 3506559)) (node (node (lf 123158188490896) (lf 1035922479140896812) (lf 123158188490896) (lf 123158188490896)) (node (lf 6375989323) (lf 5682272796012252938260) (lf 6375989323) (lf 6375989323)) (lf 16712130791) (lf 15301640203))) (node (node (node (lf 1597603) (lf 12885426200) (lf 1597603) (lf 1597603)) (node (lf 4228259887) (lf 123152416637000) (lf 4228259887) (lf 4228259887)) (node (lf 48933972287513) (lf 891813892295540772) (lf 48933972287513) (lf 48933972287513)) (lf 3211559)) (node (node (lf 647179) (lf 8486322014807327686684) (lf 647179) (lf 647179)) (node (lf 136352328261814) (lf 7969624018563054534664) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305049) (lf 999913478834339920) (lf 15101305049) (lf 15101305049)) (lf 3342687)) (node (node (lf 84022336846697872777953286) (lf 15033172040) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 125908377182403) (lf 8191291192222633558024) (lf 125908377182403) (lf 125908377182403)) (lf 13503584176538181550126) (lf 9328721944)) (node (node (lf 1351717) (lf 9150620983040286703660) (lf 1351717) (lf 1351717)) (node (lf 53331750412361) (lf 855785094202769428) (lf 53331750412361) (lf 53331750412361)) (lf 2007277) (lf 94567328989228))) (node (node (node (lf 11074117765) (lf 100060390408216) (lf 11074117765) (lf 11074117765)) (node (lf 16040452263) (lf 1117009263874195540) (lf 16040452263) (lf 16040452263)) (node (lf 14967087307) (lf 936849888703545382) (lf 14967087307) (lf 14967087307)) (lf 3391797)) (node (node (lf 3288473613) (lf 954848888681562140) (lf 3288473613) (lf 3288473613)) (node (lf 8523358271) (lf 7969669054559328321544) (lf 8523358271) (lf 8523358271)) (node (lf 1603336999258325028) (lf 7674755370644922777670) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539307)) (node (node (lf 1286173) (lf 868438) (lf 1286173) (lf 1286173)) (node (lf 1035941177349128326) (lf 7969660049559096819724) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 15906513073) (lf 774704907143184412)) (node (node (lf 10847144912193109417990) (lf 8486457137089800208438) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1744981) (lf 7969687076654419230742) (lf 1744981) (lf 1744981)) (lf 140204243140798) (lf 1144019866924613643))) (node (node (node (lf 9739988966106397196292) (lf 1008922871206674456) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282388643) (lf 9371972933313251541088) (lf 12282388643) (lf 12282388643)) (node (lf 6241820701) (lf 7969849217236121141290) (lf 6241820701) (lf 6241820701)) (lf 3375425)) (node (node (lf 1543675923) (lf 1144000075715657756) (lf 1543675923) (lf 1543675923)) (node (lf 21475369022) (lf 8191102041038283653128) (lf 21475369022) (lf 21475369022)) (lf 16040911047) (lf 3473785)) (node (node (lf 14832345229) (lf 17046683754) (lf 14832345229) (lf 14832345229)) (node (lf 12175328513094792527882) (lf 828753600296828940) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1108019663920054450) (lf 1116978478823964700)) (node (node (lf 94569476931722) (lf 954868679890862144) (lf 94569476931722) (lf 94569476931722)) (node (lf 121510330671253) (lf 882806692101259286) (lf 121510330671253) (lf 121510330671253)) (lf 3260681) (lf 1144030862041055243)))) (node (node (node (node (lf 1138821) (lf 139647305891946) (lf 1138821) (lf 1138821)) (node (lf 130304007577741) (lf 1035944469373550664) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526426882133) (lf 7674611231267590848538) (lf 66526426882133) (lf 66526426882133)) (lf 3293463)) (node (node (lf 3020136461) (lf 10469687324) (lf 3020136461) (lf 3020136461)) (node (lf 100617327796375) (lf 1103490773510832196) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690018385) (lf 891820490707484740) (lf 53332690018385) (lf 53332690018385)) (lf 3244369)) (node (node (lf 83418980732527781374738436) (lf 139650191573046) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15235326147) (lf 7305793433487435923464) (lf 15235326147) (lf 15235326147)) (lf 7315742765) (lf 100064618266635)) (node (node (lf 2885984291) (lf 954857684774584364) (lf 2885984291) (lf 2885984291)) (node (lf 7449862223) (lf 7305586274501646270484) (lf 7449862223) (lf 7449862223)) (lf 16577781943) (lf 1138794))) (node (node (node (lf 1409359877) (lf 15033171992) (lf 1409359877) (lf 1409359877)) (node (lf 7449468971) (lf 125351439925320) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769369) (lf 7305793448880598712356) (lf 66526963769369) (lf 66526963769369)) (lf 3326247)) (node (node (lf 1187979) (lf 8265006121918684200988) (lf 1187979) (lf 1187979)) (node (lf 16644571321) (lf 7010429355525432049672) (lf 16644571321) (lf 16644571321)) (node (lf 1859683) (lf 7305793463174249873470) (lf 1859683) (lf 1859683)) (lf 3514795)) (node (node (lf 100065692762246) (lf 16643981384) (lf 100065692762246) (lf 100065692762246)) (node (lf 125357547602052) (lf 5534689831825006821388) (lf 125357547602052) (lf 125357547602052)) (lf 17114718415) (lf 9060401176)) (node (node (lf 6778363941) (lf 9372062976718496792620) (lf 6778363941) (lf 6778363941)) (node (lf 15101206735) (lf 972878684514615316) (lf 15101206735) (lf 15101206735)) (lf 134156258083004) (lf 100064618414134))) (node (node (node (lf 13221798021) (lf 1008911876090232856) (lf 13221798021) (lf 13221798021)) (node (lf 1369121227842879504) (lf 1008922871877861460) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14966939803) (lf 7969849215037097885734) (lf 14966939803) (lf 14966939803)) (lf 3522869)) (node (node (lf 5436219409) (lf 954848890023739420) (lf 5436219409) (lf 5436219409)) (node (lf 4228309023) (lf 7969687068957837836296) (lf 4228309023) (lf 4228309023)) (node (lf 15369789605) (lf 8191327255104513048646) (lf 15369789605) (lf 15369789605)) (lf 3309935)) (node (node (lf 10478164980977407000588) (lf 126458870415456) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 44535120453701) (lf 7305586270103599759372) (lf 44535120453701) (lf 44535120453701)) (lf 974931) (lf 85766739034123)) (node (node (lf 127005875364007) (lf 8412724203990356328502) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933972254741) (lf 7674584207470803320854) (lf 48933972254741) (lf 48933972254741)) (lf 3252619) (lf 123154362794056))) (node (node (node (lf 79174032212100) (lf 1117009263874179096) (lf 79174032212100) (lf 79174032212100)) (node (lf 2523156) (lf 9372063008604333998182) (lf 2523156) (lf 2523156)) (node (lf 1810589) (lf 8781623050071129653290) (lf 1810589) (lf 1810589)) (lf 3547567)) (node (node (lf 10134659219) (lf 116559775957036) (lf 10134659219) (lf 10134659219)) (node (lf 106115691389105) (lf 828759097586614280) (lf 106115691389105) (lf 106115691389105)) (lf 15503777959) (lf 3219847)) (node (node (lf 4228112411) (lf 7822284272944942678060) (lf 4228112411) (lf 4228112411)) (node (lf 5436432397) (lf 828759097855049740) (lf 5436432397) (lf 5436432397)) (lf 2023543) (lf 11543085067)) (node (node (lf 26941055131661) (lf 9371900858127027437632) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002017000365523092) (lf 999900282413105174) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195149) (lf 126452897726550))))) (node (node (node (node (node (lf 155653) (lf 1035951068658057312) (lf 155653) (lf 155653)) (node (lf 11068532857727317475340) (lf 8486511185782886891584) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232641470535) (lf 7674728322658879438870) (lf 52232641470535) (lf 52232641470535)) (lf 3244303)) (node (node (lf 1138699) (lf 139646433148952) (lf 1138699) (lf 1138699)) (node (lf 65424633159703) (lf 134702523547656) (lf 65424633159703) (lf 65424633159703)) (node (lf 69825498701911) (lf 7969849220534656024624) (lf 69825498701911) (lf 69825498701911)) (lf 3293511)) (node (node (lf 12013723795) (lf 11543593004) (lf 12013723795) (lf 12013723795)) (node (lf 12953559217) (lf 882806691161735176) (lf 12953559217) (lf 12953559217)) (lf 2040039) (lf 3473789)) (node (node (lf 12953297041) (lf 864785693569187884) (lf 12953297041) (lf 12953297041)) (node (lf 12249124504285399777292) (lf 936849886958714892) (lf 12249124504285399777292) (lf 12249124504285399777292)) (lf 8523800679) (lf 12885426187))) (node (node (node (lf 1335431) (lf 85767678558232) (lf 1335431) (lf 1335431)) (node (lf 8707655931444491223180) (lf 125351037157448) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 66526426882121) (lf 828753601907441700) (lf 66526426882121) (lf 66526426882121)) (lf 3195163)) (node (node (lf 774698310208405636) (lf 139648446742556) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9076653869361651925158) (lf 1103500669920936016) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585320401323098192) (lf 936857586492899398) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3490133)) (node (node (lf 116558702747794) (lf 125357211287616) (lf 116558702747794) (lf 116558702747794)) (node (lf 15235375299) (lf 8781532959386884407304) (lf 15235375299) (lf 15235375299)) (lf 1941677) (lf 1105944)) (node (node (lf 12013838499) (lf 8412724198492798189612) (lf 12013838499) (lf 12013838499)) (node (lf 13893198023) (lf 828753600833699860) (lf 13893198023) (lf 13893198023)) (lf 206716307161176) (lf 17046790270))) (node (node (node (lf 2483200005) (lf 17046683672) (lf 2483200005) (lf 2483200005)) (node (lf 11879702695) (lf 1144040757645852744) (lf 11879702695) (lf 11879702695)) (node (lf 136904298930389) (lf 8781587017975575740452) (lf 136904298930389) (lf 136904298930389)) (lf 3457325)) (node (node (lf 1695883) (lf 954848888547246108) (lf 1695883) (lf 1695883)) (node (lf 21072527386) (lf 8191020976244990836744) (lf 21072527386) (lf 21072527386)) (node (lf 15369789603) (lf 7674737355146901635140) (lf 15369789603) (lf 15369789603)) (lf 3506533)) (node (node (lf 48929945329673) (lf 126458065109076) (lf 48929945329673) (lf 48929945329673)) (node (lf 56630687899719) (lf 6493920523659648335884) (lf 56630687899719) (lf 56630687899719)) (lf 1958125) (lf 125351036649483)) (node (node (lf 1026915284114751620) (lf 1026920777310076982) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5839151171) (lf 7969885233938512265236) (lf 5839151171) (lf 5839151171)) (lf 1720444884563509310) (lf 1008906381418037302))) (node (node (node (lf 581639) (lf 5771952152) (lf 581639) (lf 581639)) (node (lf 11879702701) (lf 123152416637014) (lf 11879702701) (lf 11879702701)) (node (lf 120960373571738) (lf 828759099868315690) (lf 120960373571738) (lf 120960373571738)) (lf 3359035)) (node (node (lf 1187977) (lf 85769021210652) (lf 1187977) (lf 1187977)) (node (lf 105565935550638) (lf 8781388844198808289288) (lf 105565935550638) (lf 105565935550638)) (lf 1892455) (lf 3506547)) (node (node (lf 103914386186389) (lf 15301689444) (lf 103914386186389) (lf 103914386186389)) (node (lf 48933166964745) (lf 6272631652368769122316) (lf 48933166964745) (lf 48933166964745)) (lf 2007251) (lf 85767678558219)) (node (node (lf 8486322024707295297670) (lf 1116992771199942710) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12544200349672429617172) (lf 828755799991205910) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3449251) (lf 116557292945492)))) (node (node (node (node (lf 286731) (lf 1117015860944044043) (lf 286731) (lf 286731)) (node (lf 130304007577771) (lf 1026926275271098432) (lf 130304007577771) (lf 130304007577771)) (node (lf 103367511432038939215151174) (lf 7969930271034297679894) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3178773)) (node (node (lf 614411) (lf 1144039658134208536) (lf 614411) (lf 614411)) (node (lf 105015777091763) (lf 1103503963624030216) (lf 105015777091763) (lf 105015777091763)) (node (lf 12913288357932668928030) (lf 7969885249331675054128) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3457353)) (node (node (lf 1220629) (lf 12214403126) (lf 1220629) (lf 1220629)) (node (lf 4765294659) (lf 999900281473581064) (lf 4765294659) (lf 4765294659)) (lf 61030076604459) (lf 3383707)) (node (node (lf 12886179984) (lf 94563771940908) (lf 12886179984) (lf 12886179984)) (node (lf 6376005711) (lf 7674737324360576057356) (lf 6376005711) (lf 6376005711)) (lf 7986798647) (lf 15033491552))) (node (node (node (lf 1597579) (lf 1116978477548142616) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 139646433149000) (lf 1433647) (lf 1433647)) (node (lf 66526963769429) (lf 828759099465662500) (lf 66526963769429) (lf 66526963769429)) (lf 3440925)) (node (node (lf 253969) (lf 819740898920677404) (lf 253969) (lf 253969)) (node (lf 9076653868811560468630) (lf 828739306377019400) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321433) (lf 936859785516154954) (lf 15101321433) (lf 15101321433)) (lf 3178841)) (node (node (lf 30238650343447) (lf 139650862661696) (lf 30238650343447) (lf 30238650343447)) (node (lf 6778593349) (lf 8191246156226359771144) (lf 6778593349) (lf 6778593349)) (lf 61030076833871) (lf 100064886702104)) (node (node (lf 15235080355) (lf 1026915280154820652) (lf 15235080355) (lf 15235080355)) (node (lf 16040714439) (lf 828759098391920660) (lf 16040714439) (lf 16040714439)) (lf 1121531563521802424) (lf 94563771711499))) (node (node (node (lf 11074084997) (lf 1035922479140667416) (lf 11074084997) (lf 11074084997)) (node (lf 12819226795) (lf 1008922871206690900) (lf 12819226795) (lf 12819226795)) (node (lf 16644776148) (lf 882806693175001126) (lf 16644776148) (lf 16644776148)) (lf 3244337)) (node (node (lf 927837190414745734) (lf 85769021095964) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 105565801250972) (lf 7231799291609604079624) (lf 105565801250972) (lf 105565801250972)) (node (lf 1876069) (lf 7969930296323065118788) (lf 1876069) (lf 1876069)) (lf 3391851)) (node (node (lf 10404098780955983101962) (lf 15033172054) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 98531217821735768226848774) (lf 7305577262904345001996) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1958065) (lf 10469212171)) (node (node (lf 1368103) (lf 1144014369366540342) (lf 1368103) (lf 1368103)) (node (lf 14295916691) (lf 8191291198819703324692) (lf 14295916691) (lf 14295916691)) (lf 140203773386943) (lf 954868679756480523))) (node (node (node (lf 1630343) (lf 136347495497752) (lf 1630343) (lf 1630343)) (node (lf 11879686289) (lf 1144040757645852758) (lf 11879686289) (lf 11879686289)) (node (lf 794717) (lf 909828291207708714) (lf 794717) (lf 794717)) (lf 3506491)) (node (node (lf 1712273) (lf 1008892085552283676) (lf 1712273) (lf 1712273)) (node (lf 139650796011694) (lf 7305658325498614562824) (lf 139650796011694) (lf 139650796011694)) (lf 13208400242012121219142) (lf 3408249)) (node (node (lf 12684861589) (lf 136354877866086) (lf 12684861589) (lf 12684861589)) (node (lf 48933703852041) (lf 7674584201973245181964) (lf 48933703852041) (lf 48933703852041)) (lf 1859795) (lf 1026906483658555403)) (node (node (lf 783720904639398026) (lf 105560230395968) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510599237829) (lf 7674638250666331865110) (lf 121510599237829) (lf 121510599237829)) (lf 3178761) (lf 1035944471588290644)))) (node (node (node (node (lf 548899) (lf 1117019160485757030) (lf 548899) (lf 548899)) (node (lf 103915728511141) (lf 116554004594760) (lf 103915728511141) (lf 103915728511141)) (node (lf 1777753) (lf 828755800259641370) (lf 1777753) (lf 1777753)) (lf 3211543)) (node (node (lf 1663115) (lf 105563585773596) (lf 1663115) (lf 1663115)) (node (lf 101717107859607) (lf 1103500666028621846) (lf 101717107859607) (lf 101717107859607)) (node (lf 17114587343) (lf 936853188446388286) (lf 17114587343) (lf 17114587343)) (lf 3457357)) (node (node (lf 5704458261) (lf 126456051843126) (lf 5704458261) (lf 5704458261)) (node (lf 13356277955) (lf 7674701293364533772296) (lf 13356277955) (lf 13356277955)) (lf 1941613) (lf 3539327)) (node (node (lf 15033958544) (lf 94565114118188) (lf 15033958544) (lf 15033958544)) (node (lf 7449731147) (lf 6272568606372032331796) (lf 7449731147) (lf 7449731147)) (lf 16712130743) (lf 15436144742))) (node (node (node (lf 7158066364012550996100) (lf 589848) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449485359) (lf 1117015860944044104) (lf 7449485359) (lf 7449485359)) (node (lf 66526426865689) (lf 909828290805055524) (lf 66526426865689) (lf 66526426865689)) (lf 3227943)) (node (node (lf 385055) (lf 864776895194464284) (lf 385055) (lf 385055)) (node (lf 136352328261814) (lf 5534689829625983565832) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305041) (lf 999917876880851032) (lf 15101305041) (lf 15101305041)) (lf 3408225)) (node (node (lf 84023517438318590189256710) (lf 15301640264) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 125908377182341) (lf 8781587002582412951560) (lf 125908377182341) (lf 125908377182341)) (lf 17114718439) (lf 116557292929048)) (node (node (lf 3020202019) (lf 9371981911925203976236) (lf 3020202019) (lf 3020202019)) (node (lf 6510223433) (lf 882806691967041556) (lf 6510223433) (lf 6510223433)) (lf 1941725) (lf 1116987273641295883))) (node (node (node (lf 13221601413) (lf 100061329932312) (lf 13221601413) (lf 13221601413)) (node (lf 16040583343) (lf 1144030862041071700) (lf 16040583343) (lf 16040583343)) (node (lf 14967087259) (lf 972878685722574886) (lf 14967087259) (lf 14967087259)) (lf 3424565)) (node (node (lf 5435957261) (lf 8265096193911231774748) (lf 5435957261) (lf 5435957261)) (node (lf 69823350956087) (lf 8191029983444245594120) (lf 69823350956087) (lf 69823350956087)) (node (lf 13134568224772871192612) (lf 7969930297422576746566) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3162479)) (node (node (lf 15944730714125) (lf 16643981398) (lf 15944730714125) (lf 15944730714125)) (node (lf 126457193447558) (lf 8191020978444014092300) (lf 126457193447558) (lf 126457193447558)) (lf 1712305) (lf 819740903416971292)) (node (node (lf 88859811120685952352403462) (lf 1008906378532274230) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 51132995625029) (lf 6272631657866327261206) (lf 51132995625029) (lf 51132995625029)) (lf 140203706269886) (lf 116557561364552))) (node (node (node (lf 79791760533807327459983364) (lf 1026937269984591896) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12282388627) (lf 1117015860944126048) (lf 12282388627) (lf 12282388627)) (node (lf 761885) (lf 7305793452179133595690) (lf 761885) (lf 761885)) (lf 3408193)) (node (node (lf 1812111379) (lf 100067101294636) (lf 1812111379) (lf 1812111379)) (node (lf 175926223028272) (lf 7231889363602151653384) (lf 175926223028272) (lf 175926223028272)) (lf 16040911015) (lf 3506553)) (node (node (lf 103914386137229) (lf 139654620758136) (lf 103914386137229) (lf 103914386137229)) (node (lf 113263322349706) (lf 828755799320117260) (lf 113263322349706) (lf 113263322349706)) (lf 2040053) (lf 1144000075715018763)) (node (node (lf 95668988559498) (lf 8412670166292385923136) (lf 95668988559498) (lf 95668988559498)) (node (lf 9003002018649834406084) (lf 891813891356016662) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3293449) (lf 1144030862913814612)))) (node (node (node (node (lf 1204357) (lf 1144050654123114616) (lf 1204357) (lf 1204357)) (node (lf 103915460010125) (lf 116555346772040) (lf 103915460010125) (lf 103915460010125)) (node (lf 48934106603545) (lf 7969786158045244817434) (lf 48934106603545) (lf 48934106603545)) (lf 3326231)) (node (node (lf 80999653353768227677749252) (lf 123155772080156) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015642742935) (lf 1103500669115629636) (lf 105015642742935) (lf 105015642742935)) (node (lf 12986944728738600517712) (lf 909834889216999492) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3342673)) (node (node (lf 117108525670547) (lf 12885491776) (lf 117108525670547) (lf 117108525670547)) (node (lf 13624729795) (lf 7453367386077380771848) (lf 13624729795) (lf 13624729795)) (lf 893029) (lf 9060401163)) (node (node (lf 2886000675) (lf 954857686116761644) (lf 2886000675) (lf 2886000675)) (node (lf 14027448523) (lf 7969669061156398088212) (lf 14027448523) (lf 14027448523)) (lf 1144050661371723958) (lf 16644104312))) (node (node (node (lf 2483101701) (lf 15301640216) (lf 2483101701) (lf 2483101701)) (node (lf 4228243495) (lf 1117018059967332424) (lf 4228243495) (lf 4228243495)) (node (lf 66526426767385) (lf 7969876235535350530084) (lf 66526426767385) (lf 66526426767385)) (lf 3195179)) (node (node (lf 1187975) (lf 8412580074508629049372) (lf 1187975) (lf 1187975)) (node (lf 4228210715) (lf 7231790284410349322248) (lf 4228210715) (lf 4228210715)) (node (lf 6913040483) (lf 7674728344649111994430) (lf 6913040483) (lf 6913040483)) (lf 3375461)) (node (node (lf 12215050374) (lf 17046683720) (lf 12215050374) (lf 12215050374)) (node (lf 1026937276495052932) (lf 5682263784414951669772) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 17114718383) (lf 9328836632)) (node (node (lf 125905692565667) (lf 864791188845625398) (lf 125905692565667) (lf 125905692565667)) (node (lf 15101206673) (lf 999900282278887444) (lf 15101206673) (lf 15101206673)) (lf 2089087) (lf 954863185889493046))) (node (node (node (lf 1105927) (lf 1026926274868150296) (lf 1105927) (lf 1105927)) (node (lf 11215908654132681342992) (lf 9150593983432754987092) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14161633435) (lf 7305793449980110340134) (lf 14161633435) (lf 14161633435)) (lf 3359031)) (node (node (lf 9731940489) (lf 9150539909450900865052) (lf 9731940489) (lf 9731940489)) (node (lf 8523341879) (lf 6272631650169745866760) (lf 8523341879) (lf 8523341879)) (lf 15906676933) (lf 3342703)) (node (node (lf 10537361557) (lf 15033253984) (lf 10537361557) (lf 10537361557)) (node (lf 48933166964805) (lf 7674521151578461880332) (lf 48933166964805) (lf 48933166964805)) (lf 811091) (lf 954848891969896476)) (node (node (lf 819750800901554310) (lf 9150593966940080570422) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51132995510293) (lf 7969732112650693017622) (lf 51132995510293) (lf 51132995510293)) (lf 3260675) (lf 125353654517832))) (node (node (node (lf 79174032212100) (lf 1144030862041055256) (lf 79174032212100) (lf 79174032212100)) (node (lf 20669825044) (lf 1144050653250650218) (lf 20669825044) (lf 20669825044)) (node (lf 15101305045) (lf 882806693846089776) (lf 15101305045) (lf 15101305045)) (lf 3162439)) (node (node (lf 10403094675) (lf 11543429164) (lf 10403094675) (lf 10403094675)) (node (lf 12953575609) (lf 7305703361494888349704) (lf 12953575609) (lf 12953575609)) (lf 131407143526599) (lf 3375485)) (node (node (lf 6375596059) (lf 864785692227010604) (lf 6375596059) (lf 6375596059)) (node (lf 5033730061) (lf 7969786150348663422988) (lf 5033730061) (lf 5033730061)) (lf 8523817079) (lf 11543863340)) (node (node (lf 24741897609229) (lf 1026926274868330560) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002018649834291348) (lf 1071957876451164182) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3244301) (lf 9329000534))))) (node (node (node (node (node (lf 286725) (lf 123154362876000) (lf 286725) (lf 286725)) (node (lf 97318390292645) (lf 1008911876761583680) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232641470487) (lf 7969876227838769135638) (lf 52232641470487) (lf 52232641470487)) (lf 3260687)) (node (node (lf 106507) (lf 1026943867054456856) (lf 106507) (lf 106507)) (node (lf 1396180759832092710) (lf 1103489669972656136) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 53332690001951) (lf 7305793455477668479024) (lf 53332690001951) (lf 53332690001951)) (lf 3342663)) (node (node (lf 14161207443) (lf 136350985551916) (lf 14161207443) (lf 14161207443)) (node (lf 12953526449) (lf 891813890416492552) (lf 12953526449) (lf 12953526449)) (lf 2040037) (lf 3506557)) (node (node (lf 15100780689) (lf 9150449846254446313516) (lf 15100780689) (lf 15100780689)) (node (lf 1695823) (lf 972878683977744396) (lf 1695823) (lf 1695823)) (lf 8523800663) (lf 1105992))) (node (node (node (lf 1597575) (lf 1026906483658555416) (lf 1597575) (lf 1597575)) (node (lf 8707709976289488486540) (lf 126450683002952) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48934106505241) (lf 828755800930730020) (lf 48934106505241) (lf 48934106505241)) (lf 3277083)) (node (node (lf 774704907479523466) (lf 774704902646890524) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 9076653869361651925142) (lf 5460866824533992112136) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025212113) (lf 972886383511928902) (lf 123710025212113) (lf 123710025212113)) (lf 3539285)) (node (node (lf 116558232961156) (lf 126456722931776) (lf 116558232961156) (lf 116558232961156)) (node (lf 1613893) (lf 7453376393276635529224) (lf 1613893) (lf 1613893)) (lf 15906676909) (lf 1138712)) (node (node (lf 15235063971) (lf 1008900881645305900) (lf 15235063971) (lf 15235063971)) (node (lf 14966972619) (lf 7305658332095684329492) (lf 14966972619) (lf 14966972619)) (lf 25233924184) (lf 819749699509993516))) (node (node (node (lf 4630683653) (lf 94562832187416) (lf 4630683653) (lf 4630683653)) (node (lf 12819243183) (lf 136347495776328) (lf 12819243183) (lf 12819243183)) (node (lf 136354476007636) (lf 828755801064947750) (lf 136354476007636) (lf 136354476007636)) (lf 3522861)) (node (node (lf 1433735) (lf 85767678918684) (lf 1433735) (lf 1433735)) (node (lf 12953559213) (lf 8781316786604770230280) (lf 12953559213) (lf 12953559213)) (node (lf 15504007363) (lf 7969885260326791331908) (lf 15504007363) (lf 15504007363)) (lf 3539301)) (node (node (lf 1261056275853262868) (lf 14227947604) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 56630687948871) (lf 828743704692031500) (lf 56630687948871) (lf 56630687948871)) (lf 16040960209) (lf 9329000472)) (node (node (lf 125355399856260) (lf 1035927976699035702) (lf 125355399856260) (lf 125355399856260)) (node (lf 5839151123) (lf 8191246162823429537812) (lf 5839151123) (lf 5839151123)) (lf 1720444884026638398) (lf 1035927978913873974))) (node (node (node (lf 1122439) (lf 123151745351704) (lf 1122439) (lf 1122439)) (node (lf 12953460911) (lf 1117015860944044118) (lf 12953460911) (lf 12953460911)) (node (lf 122059885199514) (lf 7969786166841337839658) (lf 122059885199514) (lf 122059885199514)) (lf 3391803)) (node (node (lf 11879456905) (lf 1144000075715493916) (lf 11879456905) (lf 11879456905)) (node (lf 139650863194294) (lf 6494001586253917896712) (lf 139650863194294) (lf 139650863194294)) (lf 56631493189671) (lf 3539315)) (node (node (lf 103914386186381) (lf 136354743648356) (lf 103914386186381) (lf 103914386186381)) (node (lf 48933703852101) (lf 828752500785184780) (lf 48933703852101) (lf 48933703852101)) (lf 2023651) (lf 85771235803164)) (node (node (lf 1400875) (lf 954868679756546112) (lf 1400875) (lf 1400875)) (node (lf 119311307530437) (lf 7969759134248457289750) (lf 119311307530437) (lf 119311307530437)) (lf 3514795) (lf 116557561380948)))) (node (node (node (node (lf 548875) (lf 1144037459715145824) (lf 548875) (lf 548875)) (node (lf 103915460059301) (lf 9150620994035402981440) (lf 103915460059301) (lf 103915460059301)) (node (lf 103367511432038939215151126) (lf 6272631660065350516762) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195157)) (node (node (lf 1155211) (lf 139646433312792) (lf 1155211) (lf 1155211)) (node (lf 101717107957927) (lf 1103463281961631756) (lf 101717107957927) (lf 101717107957927)) (node (lf 12913288357382309134366) (lf 7969930285327948841008) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3490121)) (node (node (lf 5704425491) (lf 116560447045686) (lf 5704425491) (lf 5704425491)) (node (lf 5570601027) (lf 1071957875511640072) (lf 5570601027) (lf 5570601027)) (lf 13355938164705535475786) (lf 3408255)) (node (node (lf 15033663632) (lf 1008900880974020652) (lf 15033663632) (lf 15033663632)) (node (lf 7449747535) (lf 7969885229540465754124) (lf 7449747535) (lf 7449747535)) (lf 7986667575) (lf 15033171979))) (node (node (node (lf 1335443) (lf 11543085080) (lf 1335443) (lf 1335443)) (node (lf 3288719403) (lf 1026943867054456904) (lf 3288719403) (lf 3288719403)) (node (lf 53332287332377) (lf 7969786163542802956324) (lf 53332287332377) (lf 53332287332377)) (lf 3490077)) (node (node (lf 253963) (lf 7822239228152575868956) (lf 253963) (lf 253963)) (node (lf 136902151184567) (lf 7305541231908302716936) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101321425) (lf 972888582535184458) (lf 15101321425) (lf 15101321425)) (lf 3277145)) (node (node (lf 47830836387863) (lf 14227767368) (lf 47830836387863) (lf 47830836387863)) (node (lf 55531042054213) (lf 8781541966586139164680) (lf 55531042054213) (lf 55531042054213)) (lf 13503516619794991923246) (lf 105557411430411)) (node (node (lf 12013887651) (lf 9150611975841031946284) (lf 12013887651) (lf 12013887651)) (node (lf 16040845519) (lf 7305703368091958116372) (lf 16040845519) (lf 16040845519)) (lf 893021) (lf 94567328825388))) (node (node (node (lf 13221568645) (lf 94565113888792) (lf 13221568645) (lf 13221568645)) (node (lf 16040452267) (lf 1035944469373567060) (lf 16040452267) (lf 16040452267)) (node (lf 16644833497) (lf 891813892429758502) (lf 16644833497) (lf 16644833497)) (lf 3309873)) (node (node (lf 1187857) (lf 1116978477548503068) (lf 1187857) (lf 1187857)) (node (lf 1564735) (lf 7305586267904576503816) (lf 1564735) (lf 1564735)) (node (lf 1603340847750594628) (lf 8191291225207982391364) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3441003)) (node (node (lf 10537361555) (lf 15301640278) (lf 10537361555) (lf 10537361555)) (node (lf 98531217821735768159698950) (lf 7453151215494289850380) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1941713) (lf 10470121500)) (node (node (lf 10846928735012479320070) (lf 8265096208204882935862) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1728707) (lf 8191327227616722354196) (lf 1728707) (lf 1728707)) (lf 140204243271902) (lf 1008911876090232843))) (node (node (node (lf 40133852209157) (lf 139646433034264) (lf 40133852209157) (lf 40133852209157)) (node (lf 12953460881) (lf 139646433312854) (lf 12953460881) (lf 12953460881)) (node (lf 6510321693) (lf 936849888971980842) (lf 6510321693) (lf 6510321693)) (lf 3522875)) (node (node (lf 14027202705) (lf 9150593952646429409308) (lf 14027202705) (lf 14027202705)) (node (lf 1581121) (lf 7674593206973476683784) (lf 1581121) (lf 1581121)) (lf 15504007367) (lf 3424633)) (node (node (lf 14832345237) (lf 139653412798566) (lf 14832345237) (lf 14832345237)) (node (lf 12101460473106039095364) (lf 7969732107153134878732) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 1859763) (lf 85771235967004)) (node (node (lf 783720904639398026) (lf 1116998268757803072) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510599237781) (lf 7969786155846221561878) (lf 121510599237781) (lf 121510599237781)) (lf 3211529) (lf 116557561544788)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136347495776267) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390243469) (lf 1008922871206674504) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287348821) (lf 7305676349792728727578) (lf 53332287348821) (lf 53332287348821)) (lf 3227927)) (node (node (lf 1155085) (lf 10469572636) (lf 1155085) (lf 1155085)) (node (lf 135802102669479) (lf 134702523793446) (lf 135802102669479) (lf 135802102669479)) (node (lf 139653010940110) (lf 972881985465417790) (lf 139653010940110) (lf 139653010940110)) (lf 3490125)) (node (node (lf 5704491029) (lf 12214681654) (lf 5704491029) (lf 5704491029)) (node (lf 13624713411) (lf 7969849198544423469064) (lf 13624713411) (lf 13624713411)) (lf 7315742821) (lf 9059893259)) (node (node (lf 1335331) (lf 1116987273641525292) (lf 1335331) (lf 1335331)) (node (lf 6375989319) (lf 828744804740546580) (lf 6375989319) (lf 6375989319)) (lf 17114783975) (lf 15435874315))) (node (node (node (lf 1089541) (lf 14227767320) (lf 1089541) (lf 1089541)) (node (lf 3154468903) (lf 1144037459110920264) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769417) (lf 936849888569327652) (lf 66526963769417) (lf 66526963769417)) (lf 3260711)) (node (node (lf 647199) (lf 7822284264148849655836) (lf 647199) (lf 647199)) (node (lf 16644513974) (lf 6124985639985762959368) (lf 16644513974) (lf 16644513974)) (node (lf 15101272273) (lf 1071975470918910040) (lf 15101272273) (lf 15101272273)) (lf 3440993)) (node (node (lf 84023517546408279781031942) (lf 15435874376) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 125358554259650) (lf 8191327221019652587528) (lf 125358554259650) (lf 125358554259650)) (lf 16040911055) (lf 116553869885451)) (node (node (lf 6778298403) (lf 1116987273641803820) (lf 6778298403) (lf 6778298403)) (node (lf 53331750363153) (lf 891813891221798932) (lf 53331750363153) (lf 53331750363153)) (lf 1941693) (lf 1116987274916986924))) (node (node (node (lf 11074183301) (lf 105557948629016) (lf 11074183301) (lf 11074183301)) (node (lf 1450033) (lf 8412724220483030745172) (lf 1450033) (lf 1450033)) (node (lf 14967005387) (lf 999900283486847014) (lf 14967005387) (lf 14967005387)) (lf 3473717)) (node (node (lf 3288473609) (lf 8412670146501176623132) (lf 3288473609) (lf 3288473609)) (node (lf 69823350956063) (lf 6272586614173472079880) (lf 69823350956063) (lf 69823350956063)) (node (lf 1603340847750348836) (lf 8191291226307494019142) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3244399)) (node (node (lf 1279072873654468628) (lf 17046683734) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 126457663250566) (lf 8781316788803793485836) (lf 126457663250566) (lf 126457663250566)) (lf 130857723101360) (lf 864776894657298443)) (node (node (lf 127005338427555) (lf 1026920777310191670) (lf 127005338427555) (lf 127005338427555)) (node (lf 46734814781461) (lf 828752501456273430) (lf 46734814781461) (lf 46734814781461)) (lf 3187075) (lf 9060401224))) (node (node (node (lf 9740205138888510980100) (lf 1035944469373550616) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 100067571941522) (lf 1117018059967381604) (lf 100067571941522) (lf 100067571941522)) (node (lf 1843421) (lf 7674737340853250474026) (lf 1843421) (lf 1843421)) (lf 3440961)) (node (node (lf 5570207763) (lf 105564659515436) (lf 5570207763) (lf 5570207763)) (node (lf 106115691421881) (lf 7305676339897124077576) (lf 106115691421881) (lf 106115691421881)) (lf 16577781959) (lf 3539321)) (node (node (lf 8117414155484147122316) (lf 819749695013699628) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5436432453) (lf 7453250294686092181516) (lf 5436432453) (lf 5436432453)) (lf 2007269) (lf 1144000076588236828)) (node (node (lf 1417261) (lf 954868681233039424) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834406036) (lf 936849887629803542) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3326217) (lf 123154362794070)))) (node (node (node (node (lf 1335429) (lf 10469212184) (lf 1335429) (lf 1335429)) (node (lf 130303739076749) (lf 1117009263874179144) (lf 130303739076749) (lf 130303739076749)) (node (lf 53332287348809) (lf 936849887898239002) (lf 53332287348809) (lf 53332287348809)) (lf 3408153)) (node (node (lf 95118293082253) (lf 125354795368476) (lf 95118293082253) (lf 95118293082253)) (node (lf 135802505322647) (lf 1103496271203270726) (lf 135802505322647) (lf 135802505322647)) (node (lf 1585320401457348696) (lf 936856486981271620) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3375445)) (node (node (lf 117108525670533) (lf 116561118134336) (lf 117108525670533) (lf 117108525670533)) (node (lf 14161600707) (lf 7674728314962298044424) (lf 14161600707) (lf 14161600707)) (lf 7315693613) (lf 85770966892568)) (node (node (lf 6644097059) (lf 9150539918246993887276) (lf 6644097059) (lf 6644097059)) (node (lf 14027448519) (lf 7305604288900155785236) (lf 14027448519) (lf 14027448519)) (lf 2039929) (lf 16643981323))) (node (node (node (lf 4630585349) (lf 15435874328) (lf 4630585349) (lf 4630585349)) (node (lf 7449468967) (lf 1144039658134208584) (lf 7449468967) (lf 7449468967)) (node (lf 103971162662587912732344344) (lf 7674737337554715590692) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3309867)) (node (node (lf 1433745) (lf 8486367050803601473564) (lf 1433745) (lf 1433745)) (node (lf 21072691242) (lf 7305577260705321746440) (lf 21072691242) (lf 21072691242)) (node (lf 7181475939) (lf 7674737351848366751806) (lf 7181475939) (lf 7181475939)) (lf 3391845)) (node (node (lf 13745439023113) (lf 14227783764) (lf 13745439023113) (lf 13745439023113)) (node (lf 125358554259588) (lf 6051198665889813790732) (lf 125358554259588) (lf 125358554259588)) (lf 140203773452495) (lf 123154362794008)) (node (node (lf 125905692565637) (lf 954863182198407222) (lf 125905692565637) (lf 125905692565637)) (node (lf 123159329751184) (lf 7305793440084505690132) (lf 123159329751184) (lf 123159329751184)) (lf 69826438225983) (lf 100064618528822))) (node (node (node (lf 73735) (lf 105560230330392) (lf 73735) (lf 73735)) (node (lf 1369129474381430800) (lf 9150611997831264501844) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 122060556353738) (lf 7674737338654227218470) (lf 122060556353738) (lf 122060556353738)) (lf 3408183)) (node (node (lf 1187981) (lf 9371900838335818137628) (lf 1187981) (lf 1187981)) (node (lf 140200686117047) (lf 828752500516749320) (lf 140200686117047) (lf 140200686117047)) (lf 15906676901) (lf 3482023)) (node (node (lf 10537361549) (lf 136354475212896) (lf 10537361549) (lf 10537361549)) (node (lf 40136939708425) (lf 7969669056758351577100) (lf 40136939708425) (lf 40136939708425)) (lf 203417570787410) (lf 954848888546885643)) (node (node (lf 1035923583015338118) (lf 8486529194683838267446) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12544200349672429731908) (lf 828753600967917590) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3318163) (lf 9329000520))) (node (node (node (lf 79174032212100) (lf 123151745466392) (lf 79174032212100) (lf 79174032212100)) (node (lf 20669825044) (lf 1103463281693196296) (lf 20669825044) (lf 20669825044)) (node (lf 15101304989) (lf 891813893100847152) (lf 15101304989) (lf 15101304989)) (lf 3211591)) (node (node (lf 12013707411) (lf 123156845821996) (lf 12013707411) (lf 12013707411)) (node (lf 12953575601) (lf 7674638242969750470664) (lf 12953575601) (lf 12953575601)) (lf 135805726941383) (lf 3391869)) (node (node (lf 4228112407) (lf 8265006130714777223212) (lf 4228112407) (lf 4228112407)) (node (lf 5436383245) (lf 882806691430170636) (lf 5436383245) (lf 5436383245)) (lf 8121147495) (lf 12214919222)) (node (node (lf 59926403964965) (lf 105560230510656) (lf 59926403964965) (lf 59926403964965)) (node (lf 52232775721031) (lf 7305766419586253045782) (lf 52232775721031) (lf 52232775721031)) (lf 3293453) (lf 136348502523990))))) (node (node (node (node (node (lf 548869) (lf 123154631311456) (lf 548869) (lf 548869)) (node (lf 103915728511147) (lf 9150593972437638709312) (lf 103915728511147) (lf 103915728511147)) (node (lf 52232641372183) (lf 7674737329858134196246) (lf 52232641372183) (lf 52232641372183)) (lf 3293455)) (node (node (lf 221195) (lf 1035951066443415576) (lf 221195) (lf 221195)) (node (lf 1396180759832092694) (lf 1103490769484300296) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 69825498701855) (lf 7969876242132420296752) (lf 69825498701855) (lf 69825498701855)) (lf 3408201)) (node (node (lf 12013756563) (lf 139649520484396) (lf 12013756563) (lf 12013756563)) (node (lf 869299194305118384) (lf 936849886690279432) (lf 869299194305118384) (lf 869299194305118384)) (lf 16644882660) (lf 3539325)) (node (node (lf 15101075613) (lf 9371810775139363586092) (lf 15101075613) (lf 15101075613)) (node (lf 5436465227) (lf 1071957875780075532) (lf 5436465227) (lf 5436465227)) (lf 8523800631) (lf 1106006))) (node (node (node (lf 1204363) (lf 1035913683047514136) (lf 1204363) (lf 1204363)) (node (lf 8707709974640019669132) (lf 7114244168) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 66526426882073) (lf 7674611236765148987428) (lf 66526426882073) (lf 66526426882073)) (lf 3293467)) (node (node (lf 774704907278172292) (lf 7822194192156302082076) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9076626847213796245654) (lf 6051162634893771505672) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321437) (lf 999907981276201030) (lf 15101321437) (lf 15101321437)) (lf 3359063)) (node (node (lf 954848892909928580) (lf 12885770304) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 46734143692867) (lf 7674737322161552801800) (lf 46734143692867) (lf 46734143692867)) (lf 1957999) (lf 94560952975371)) (node (node (lf 11476983971) (lf 9150593961442522431532) (lf 11476983971) (lf 11476983971)) (node (lf 16040714443) (lf 828755799856988180) (lf 16040714443) (lf 16040714443)) (lf 16712130777) (lf 954857688331354156))) (node (node (node (lf 9463472261) (lf 954857684640038936) (lf 9463472261) (lf 9463472261)) (node (lf 16040468655) (lf 139646433312840) (lf 16040468655) (lf 16040468655)) (node (lf 15034163412) (lf 828759099599880230) (lf 15034163412) (lf 15034163412)) (lf 3178801)) (node (node (lf 1695879) (lf 1008892084880998428) (lf 1695879) (lf 1695879)) (node (lf 12953559197) (lf 6124994647185017716744) (lf 12953559197) (lf 12953559197)) (node (lf 15504007331) (lf 8191246189211708604484) (lf 15504007331) (lf 15504007331)) (lf 3457383)) (node (node (lf 1261056275853262856) (lf 136353669906516) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 98530627489893313900199942) (lf 7010429357724455305228) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16040960177) (lf 136348502523928)) (node (node (lf 1026915284114751620) (lf 100062672257078) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1745107) (lf 8781541973183208931348) (lf 1745107) (lf 1745107)) (lf 140204310388959) (lf 100064887128118))) (node (node (node (lf 1237127) (lf 125351037042712) (lf 1237127) (lf 1237127)) (node (lf 106114751766673) (lf 1144039658134208598) (lf 106114751766673) (lf 106114751766673)) (node (lf 1810525) (lf 855785095679164458) (lf 1810525) (lf 1810525)) (lf 3440955)) (node (node (lf 14026940553) (lf 8412724189696705167388) (lf 14026940553) (lf 14026940553)) (node (lf 139650863194286) (lf 828753600028393480) (lf 139650863194286) (lf 139650863194286)) (lf 61029808136231) (lf 3252619)) (node (node (lf 121506572230797) (lf 139653278580836) (lf 121506572230797) (lf 121506572230797)) (node (lf 44535120437257) (lf 7305649320498383061004) (lf 44535120437257) (lf 44535120437257)) (lf 2023635) (lf 1008892084880637963)) (node (node (lf 7181017131) (lf 105558888218688) (lf 7181017131) (lf 7181017131)) (node (lf 119311307530389) (lf 828759098526138390) (lf 119311307530389) (lf 119311307530389)) (lf 3547567) (lf 1008922874092453972)))) (node (node (node (node (lf 286739) (lf 1144037459110920203) (lf 286739) (lf 286739)) (node (lf 130303739125925) (lf 1116998268758081600) (lf 130303739125925) (lf 130303739125925)) (node (lf 103367511405016791359471638) (lf 7453223280784909303834) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3277077)) (node (node (lf 1269899) (lf 94568469331996) (lf 1269899) (lf 1269899)) (node (lf 105015777091751) (lf 1103489670912180246) (lf 105015777091751) (lf 105015777091751)) (node (lf 17114603743) (lf 882809992917844030) (lf 17114603743) (lf 17114603743)) (lf 3195211)) (node (node (lf 1946361877) (lf 123157516910646) (lf 1946361877) (lf 1946361877)) (node (lf 6644342851) (lf 7231979435594699227144) (lf 6644342851) (lf 6644342851)) (lf 13355938164705535475754) (lf 3441023)) (node (node (lf 15033958556) (lf 1026915279751938092) (lf 15033958556) (lf 15033958556)) (node (lf 5302214727) (lf 7969930265536739541004) (lf 5302214727) (lf 5302214727)) (lf 17114800375) (lf 15301640199))) (node (node (node (lf 1597587) (lf 12214255640) (lf 1597587) (lf 1597587)) (node (lf 3288719399) (lf 1035951066443415624) (lf 3288719399) (lf 3288719399)) (node (lf 66526426865737) (lf 882806693040783396) (lf 66526426865737) (lf 66526426865737)) (lf 3162407)) (node (node (lf 385035) (lf 8412535038512355262492) (lf 385035) (lf 385035)) (node (lf 12886417590) (lf 7674476113383164837896) (lf 12886417590) (lf 12886417590)) (node (lf 123709890961617) (lf 972891881070067792) (lf 123709890961617) (lf 123709890961617)) (lf 3318163)) (node (node (lf 47832447000599) (lf 704584) (lf 47832447000599) (lf 47832447000599)) (node (lf 6778691653) (lf 7969930263337716285448) (lf 6778691653) (lf 6778691653)) (lf 13503584176538449985582) (lf 9060286488)) (node (node (lf 15235113123) (lf 1035922479409578028) (lf 15235113123) (lf 15235113123)) (node (lf 1712209) (lf 7969786154746709934100) (lf 1712209) (lf 1712209)) (lf 25502253148) (lf 1035922481624170540))) (node (node (node (lf 10000375941) (lf 1116987273641295896) (lf 10000375941) (lf 10000375941)) (node (lf 12819226791) (lf 116555346788436) (lf 12819226791) (lf 12819226791)) (node (lf 136354476007636) (lf 909828290939273254) (lf 136354476007636) (lf 136354476007636)) (lf 3375413)) (node (node (lf 1140957193) (lf 1144000075715379228) (lf 1140957193) (lf 1140957193)) (node (lf 4362592311) (lf 7674521149379438624776) (lf 4362592311) (lf 4362592311)) (node (lf 1603340847750594596) (lf 8191327254005001420868) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3457387)) (node (node (lf 85772310036618) (lf 15435874390) (lf 85772310036618) (lf 85772310036618)) (node (lf 113263053914246) (lf 7674512144379207122956) (lf 113263053914246) (lf 113263053914246)) (lf 1941681) (lf 774704900767711243)) (node (node (lf 10847144907794593103878) (lf 8412670160794827784246) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728659) (lf 7305604289999667413014) (lf 1728659) (lf 1728659)) (lf 140204243271870) (lf 1116998270033264704))) (node (node (node (lf 40133852274697) (lf 116554004594712) (lf 40133852274697) (lf 40133852274697)) (node (lf 864788446912544912) (lf 1026943867457142880) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 761941) (lf 1071957877793341482) (lf 761941) (lf 761941)) (lf 3350935)) (node (node (lf 1204243) (lf 1026906484061798428) (lf 1204243) (lf 1204243)) (node (lf 175926223028272) (lf 7969741112153366380552) (lf 175926223028272) (lf 175926223028272)) (lf 15504007335) (lf 3449251)) (node (node (lf 12684861581) (lf 16643981418) (lf 12684861581) (lf 12684861581)) (node (lf 1663051) (lf 8781388846397831544844) (lf 1663051) (lf 1663051)) (lf 1728691) (lf 1116978477548142603)) (node (node (lf 95669055742090) (lf 1144019866924679232) (lf 95669055742090) (lf 95669055742090)) (node (lf 119311307415701) (lf 855785094336987158) (lf 119311307415701) (lf 119311307415701)) (lf 3227913) (lf 1117009263874179083)))) (node (node (node (node (lf 1106053) (lf 136348770959466) (lf 1106053) (lf 1106053)) (node (lf 103915728511117) (lf 1026937269984591944) (lf 103915728511117) (lf 103915728511117)) (node (lf 48934106603593) (lf 7453250302382673575962) (lf 48934106603593) (lf 48934106603593)) (lf 3277079)) (node (node (lf 24740957921293) (lf 116558702215196) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015642841239) (lf 134704134553680) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843297) (lf 1071961177267748926) (lf 1843297) (lf 1843297)) (lf 3178833)) (node (node (lf 5704425477) (lf 136351656640566) (lf 5704425477) (lf 5704425477)) (node (lf 14161584323) (lf 8191210127429340741640) (lf 14161584323) (lf 14161584323)) (lf 893035) (lf 1105931)) (node (node (lf 2617548835) (lf 1144008871808401452) (lf 2617548835) (lf 2617548835)) (node (lf 7449731143) (lf 7010438369321756573716) (lf 7449731143) (lf 7449731143)) (lf 17114783927) (lf 15436177510))) (node (node (node (lf 872488965) (lf 704536) (lf 872488965) (lf 872488965)) (node (lf 4228243499) (lf 1035953265466703944) (lf 4228243499) (lf 4228243499)) (node (lf 53332287234073) (lf 1071957877390688292) (lf 53332287234073) (lf 53332287234073)) (lf 3309863)) (node (node (lf 81605370723245044590002182) (lf 864776896133988380) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 136352328261814) (lf 828743704423596040) (lf 136352328261814) (lf 136352328261814)) (node (lf 1013431976714764496) (lf 1071978769453793374) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3490145)) (node (node (lf 10134634630) (lf 868424) (lf 10134634630) (lf 10134634630)) (node (lf 116561454579844) (lf 8781623031379431981064) (lf 116561454579844) (lf 116561454579844)) (lf 16040911023) (lf 116557561364504)) (node (node (lf 3020201989) (lf 1144008871808679980) (lf 3020201989) (lf 3020201989)) (node (lf 12396644407632502259728) (lf 936849887495585812) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1810621) (lf 1144008872681259052))) (node (node (node (lf 13221666949) (lf 105558888153112) (lf 13221666949) (lf 13221666949)) (node (lf 11215908654132681342992) (lf 8486511196778003169364) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14967005339) (lf 1071957877524906022) (lf 14967005339) (lf 14967005339)) (lf 3506485)) (node (node (lf 5435957257) (lf 8486457122796149047324) (lf 5435957257) (lf 5435957257)) (node (lf 4228309039) (lf 7305604282303086018568) (lf 4228309039) (lf 4228309039)) (node (lf 15369789637) (lf 8781587036667273412678) (lf 15369789637) (lf 15369789637)) (lf 3285391)) (node (node (lf 1279072873654468620) (lf 125359358771296) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1035941177349128326) (lf 828744804203675660) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 974947) (lf 85770967253020)) (node (node (lf 127005875298467) (lf 1116992771199778870) (lf 127005875298467) (lf 127005875298467)) (node (lf 51133264076821) (lf 7305649325995941199894) (lf 51133264076821) (lf 51133264076821)) (lf 3227907) (lf 9328836680))) (node (node (node (lf 9740205143287027277830) (lf 116555346771992) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 2523172) (lf 1144039658134257764) (lf 2523172) (lf 2523172)) (node (lf 1810645) (lf 8191327239711350259754) (lf 1810645) (lf 1810645)) (lf 3522881)) (node (node (lf 1812127763) (lf 11543314476) (lf 1812127763) (lf 1812127763)) (node (lf 12953575613) (lf 7969759126551875895304) (lf 12953575613) (lf 12953575613)) (lf 16577781927) (lf 3187075)) (node (node (lf 2080595991) (lf 864785691287486508) (lf 2080595991) (lf 2080595991)) (node (lf 7315529803) (lf 7969759128750899150860) (lf 7315529803) (lf 7315529803)) (lf 2007253) (lf 11543830572)) (node (node (lf 26941055131685) (lf 9150539929242110165056) (lf 26941055131685) (lf 26941055131685)) (node (lf 9002984002601856041108) (lf 972878684648833046) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3178765) (lf 123154631229526)))) (node (node (node (node (lf 1597573) (lf 774704900767711256) (lf 1597573) (lf 1597573)) (node (lf 6936768500368374268044) (lf 1144030862041055304) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 66526963769431) (lf 7305793443383040573466) (lf 66526963769431) (lf 66526963769431)) (lf 3490073)) (node (node (lf 6346382602072256233604) (lf 10469851164) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 135801968320663) (lf 1103500669249847366) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585320401457348688) (lf 972885284000301124) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391829)) (node (node (lf 85771907383428) (lf 12885606464) (lf 85771907383428) (lf 85771907383428)) (node (lf 15235342531) (lf 7969876220142187741192) (lf 15235342531) (lf 15235342531)) (lf 892973) (lf 85763786211339)) (node (node (lf 11208532131) (lf 9371900847131911159852) (lf 11208532131) (lf 11208532131)) (node (lf 14966989007) (lf 828752501322055700) (lf 14966989007) (lf 14966989007)) (lf 206716307161176) (lf 16644137080))) (node (node (node (lf 1409392645) (lf 868376) (lf 1409392645) (lf 1409392645)) (node (lf 7449600047) (lf 126450951569480) (lf 7449600047) (lf 7449600047)) (node (lf 103972048106303450790821912) (lf 7969885242734605287460) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3326251)) (node (node (lf 1695889) (lf 864776897476165660) (lf 1695889) (lf 1695889)) (node (lf 21072691226) (lf 7674512142180183867400) (lf 21072691226) (lf 21072691226)) (node (lf 7181492323) (lf 7969885257028256448574) (lf 7181492323) (lf 7181492323)) (lf 3424613)) (node (node (lf 48929945346069) (lf 123159530176596) (lf 48929945346069) (lf 48929945346069)) (node (lf 1630279) (lf 6124985642184786214924) (lf 1630279) (lf 1630279)) (lf 140203773452463) (lf 123151744958475)) (node (node (lf 94569074278532) (lf 100061330079798) (lf 94569074278532) (lf 94569074278532)) (node (lf 1728595) (lf 7969876226739257507860) (lf 1728595) (lf 1728595)) (lf 1720444884563640414) (lf 100064886964278))) (node (node (node (lf 188423) (lf 1116998268757737496) (lf 188423) (lf 188423)) (node (lf 1369129474381414416) (lf 9371972926716181774420) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 122060556353690) (lf 7969885243834116915238) (lf 122060556353690) (lf 122060556353690)) (lf 3424567)) (node (node (lf 11879456909) (lf 1008892084881113116) (lf 11879456909) (lf 11879456909)) (node (lf 140200686117039) (lf 7453223270889304653832) (lf 140200686117039) (lf 140200686117039)) (lf 15369543845) (lf 3359091)) (node (node (lf 12684861595) (lf 139653010145376) (lf 12684861595) (lf 12684861595)) (node (lf 48933703852103) (lf 6272586616372495335436) (lf 48933703852103) (lf 48933703852103)) (lf 2023669) (lf 954848892238331932)) (node (node (lf 1035927981061849222) (lf 1026920777712959542) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12544200349672429731860) (lf 7305658333195195957270) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3326211) (lf 136348770959432))) (node (node (node (lf 9664798854) (lf 7114244120) (lf 9664798854) (lf 9664798854)) (node (lf 1499191) (lf 1103464381204840456) (lf 1499191) (lf 1499191)) (node (lf 14832803997) (lf 936849889374634032) (lf 14832803997) (lf 14832803997)) (lf 3227975)) (node (node (lf 14161191059) (lf 125355869110316) (lf 14161191059) (lf 14161191059)) (node (lf 106115557171377) (lf 7969786148149640167432) (lf 106115557171377) (lf 106115557171377)) (lf 9076870067985174806694) (lf 3416479)) (node (node (lf 6375596055) (lf 8412580083304722071596) (lf 6375596055) (lf 6375596055)) (node (lf 6241787917) (lf 891813890684928012) (lf 6241787917) (lf 6241787917)) (lf 8121147479) (lf 12214255627)) (node (node (lf 26941055082509) (lf 1116998268757917760) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232775720983) (lf 7969849206241004863510) (lf 52232775720983) (lf 52232775720983)) (lf 3162383) (lf 139647305891926))))))
set_option maxRecDepth 524288 in
private def p23933 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19242fe825701360bb46fe40a1811a03740504e1989be0ce2051c08d03ea028a70bc4ab03190d5e03583569c2b16a42264e1389561252708cd110929383e2db83068d2319bc34846218dee1882706c08501a207fc020809a9c17023c7044e0180d23802678c09119e118161cf8554816f181405b4079808e019403c407d809601f2704c0ed026f0e7c065407b80ce01ec09b4081809a0202703c0cb004e04da307c6d70c1d38160fa82589c0716f44b64e0189e607726ffc67b0bd5177602e808b0bba37926fec1510315378e0348de29bbb0c446ee4d839b0602da6b2c2351ac937ee2398cf29bf319f4347c6f90d1d37de0488241019537d607480ca9be709ac0654df189be016419c4d85816e36140994def80d2090c0654deb82f2021c6f54ded850218626f5c0f71bd30a046d14607816e181c35786d90a6137961c3805d062237926f3c05d1bcb0d841a446038c0602da31ac635016d180e30185ef00e9378e27c83549bc312d41de46098c1202da6efc5030571377628583708bb301742ec45ff8bfe02da6b3cd67039d36362d482b28dc31bfc370855c9ae7017401d80708c6f17bc325461980ba18643578637039a003c0028d728c3301742f986191b19360e6c181d09bb707d41374dd98d5e18f26bac0911ae9373e0d08dce8273019c09c4dd7834208926eac0f91ba7019c09b46858cde1a1268ac1691a2937466da8d419a8209da2fbc5f7016d180630080b69b7b02446de4dcf812208140f84d7d833e35f26e6c05d019e026c0398dcb8bde17ea6acc0691ab1372612282e69b8f1c34332c6ff0cc9371613c86590cf21bd46da4dc38b520ae21a7c06b073a0c4c1a74dc18dda19d26dfc06501c601fa6dec1a7049207ca43bc6eb1b6920a6414810f02262362414c877022a20a26ddc5a11b7316bc37586ff0df936de03380f9027117962f286a29ab3090c6ac4db58af616826d9c2f11b5e19ca35ac6b509391bb637786ec9b63181c05b469f8dfe1a7a6d7c6ff0cca0afa6d6c5850906170a6aec2db057d351606e8d5c8e131c2c3848d449b570e8406545e181b6178203dc01b00f536a60258d009b4f0194073807e8c671b9c31945ef8dce17ba09dc0670275365e0308d969b4b0bb412e4da380be02dc6c281349b4309dc0d582be8cc71c2c3314d9f81d612d40c94d9d84ee366e6a085a09b3302340514049809234026cbc03900e117e637c85f89ac3358412c4cf38aba16bc67986de9adf17a46a246bb8aba35bc35d4d918df218ea6c1cd830c6535fe0308d908bef17fc37b85f68c5f03440ff82588bc30234023809e8bbb1a1405b85e10c11175631786370baa17742f586831afd19fe30180b68bb302dc2ff86030baa17642f5867f1aff35fc03a4d95861602dc1a486031b271b9c33f4d918336073a6c7c311080e0d326c6c071000604c26c5c04b19f9362604d82570bf21be43244d8781260e6c0654d819b0202da30ac6e70c29361630a8d838dce180a6c0c60509ea04c2326c5dd0c9935fe00383489abb02340b48d5c8c231bdc3084d5f80e202dc6af85ea9afb093c034828f03b5189636b86249af702340504d719ae218ba6bcc177026135de37b862e8c471be43114d75834207ca33dc6f70cf535b612282fd05cd18d66b6860680f3036c03c46178c2e1b5c31a4d73826201c43088d718dee17aa306c6f90c1935be38586de839302440e44d6d839a35ae2ee86369ad31c34365c6ff0d95359e31b80b70bba181a0e4c24b03dd07060e0801d039135960cd81cc9ac7095c6b0c0b70c8e357e37b85fe9abb013c04f4d5b817a0baa6acc19f03b5355e1f781249aab33a42cf4d5380d60c4c1a94d51803e353e01881be9a9b013467b45e98e1217a437dc6fb0b5d33ae2bd8cea8cc314cc2e745e78bce198269bc2bf0cc617a437485a0835734dc33141a9835206ac2b84d4b87be1a8c2d185e58bca1bca699c46b1a653526236849c9a8f15f42cf4d458af6170a696cd2d0cc5350e13c8d418dd6194637f86509a7f1bac2d146b58d6a178e2f186ed0b3d102e2c48343081534f62c98573055a16aa69dc5870b8519c6338865b8e16196a329c65305e2178c33a4d398e1234de385864e9a6b09e40d2c5af034a194a699c3b3093534c609782868c5718ac350c6ef0d4134be2c785ce8c3f179430f4d2d8e161ba232fc5e30cbe0a1a34ec69d0d4f1c2c3534d259a4a15c2695c62b1a531bbc329426584da09940654d278a8616e2692c02d005e1322691c58d084204bc2064d21858e16e20f5c24b03d5347e12481ec9a3b126c37686ef0d69346e20b8d1987820f7268bc057067908360d0820d03d5345607c811e9a270b142dc4d11817e0632687c06b069d01ee071807a9a1b1a0427ac6d70c2d0d461a884ed89da13d42b84d0b8186031c0194d098b5e1afc0d2c6ef0e01068e0d181a50ae1341e03583a3069d34162d4844e9a070eb40654d0181c633f267fc5730b1e16aa03ec06501ca01f267ec06500f933ee25985b899f301ac189835099ef0194073807a99eb160421c85a299e71c2c37d4cf1849a07ba677c6eb0d7b1bfc35e4ced8af613fc2938ceb8b421704674c6e919cf1c2c3844ce58afe109c2d14ce38b02168a670c3c9079600ca66fc2cf0579337620e83b319b5274e66e89bf086a274a66ec41f0846270266dc34306d9) (q (ReplayFast.packedGroup 6 0x6be28c81e70df6198c15e41ad835a06bc2b84f35811208b46d84f33833e0772798cd89059235ea6fcc38f06220d346fc83709e5f03dc6c24f2d81160e442ff4f2b81be08246cc4f29993e0d9c6574f2787560d5263ecc7d19223c9612282fd05c53c8e17886731e43194413b47098e121ba278fccef0b413c7625e84d29e370de41ba8b489e3336e46714f1796a2050459c4f15855e16aa789c0eb01ba2d3a788c05502493c3e122826e9e1b1adc3804e31808a38c2297c50b0a5d3c2e048824b01953c262918d989b0b017c6c24f0780b23c1626f81c49e0701640194f01845a06640fb81e89dff040409c4ee187463b8277ec24b05c53bee10c80df1b313be669486749def05b42dc4ce985b6338c67485c29deb12ec2674ef3878210541ef4eed87823bb2778c4831b5a3bbe24e86b70e213bb620a8dad07be1a843874eeb88f616e2774c47b07e53b9e07d814e824704a400d81229dcb0f1c1f94ee388863b62770c31b06ad3b7e29085b89dbb15cc19ec2c90a4616e219ac335003e0cf276dc6a30e013b6623b83c707e93a9e28a8ea69daf1a7c35e84cd0ab60f7276ac3c707f13b4e16882c09da30b4c1434ecf8dca1b3c2884ecd9d72199c69482789a9710646a54ecb8cca3ae2764c32507e53b1e35083de9d8b15ec2d14ec384960b9a760c6ed07be15642d14ebf89861304019415788da055a75ec3c708b937ce1318df29d7719b475cc08701120b0a75bc53b0a72061275ac53b01953ace6e082f0830b06140654eb1822a0562757c4191d493ab633186289d571bec33182c29d5309a42aa4ea7811602247504ea59b72168a0abc087010a055a751c39f0776032a750c4bd0a213a7e03086831b2635ac33f800b039d3a7604583930bfd3a6e04680dd01953a6600d81be9d2f014c6bd4e9580aa07121a4c3491bfe01d2686c0eb026d1b6e02f84070db6343409a4c87990e322c1b48c84990f0d741b18c869d2705f414081309d2303ec0ad814e9d1f053c084845c9d1b014c6cc4e8b85fa064a744c5470b7113f61cf849489f713ec27e8570899313242b84e8782a2063a742c47f0b710c7e18f831d0ae135c66b881ce9d0705c46bd4e81860616e273fc16f0b7139f61ce83569cf70ffc0994e798a72173273ac24501d239d273bcd71039939d617e826e834b069413d4e73895a064a738c02d023d39be17f85b89cdb09fc09d4e6b86d601cc734c5f50d360eda733c54f0b71399603380ca8aa315442dc4e638976134a730c2390cfd397e06483bc9cbb005c6bd4e5b809e35ea10ac0df00a2085272cc4b51a09395e1648523044d38261228e08842b08546cc4e5586160d1a729c0671b2d394623785ae852f0a7414b85709a07094c6814e4f87520d52726c3131c970ea46874e49873a343a723c16f02e2390a722c39d0779390e2a685b88437087410d85b89c8314140e04e3f8626343a71ec1c71c7700c419c4e398bfe18242f5868500ea38de00383469c6b15cc2dc4e33880e04d2718c3d90231388e71182e28c1f183c2ed4e2f84fe0b8a31dc0d5045a02240fc80370c7538b62e582ea9c5701446bd4e298346071a713c5df0c9d38962e582e69c47094c2e64e2185f60aba111c0471af5087e11185b5043d387e02880dd043638760b7809e9bd734242694de781ba36626eec25305c5373602880e11af5363e17682e29b1303846cc4d8386260cea6b3c5af0cee0bc218cc16f02e216e218bc319062e15c2385c051043a3662383c65b0c9d1c1638086b709351c0e117804181a201040ff86fc8dff03ac1de45698dc60aa669482768143013c0b480a085430a842b482a88dfb02146c446f780c2359a377c0611b050d4603583508bbb0e3c2ee45d580c61752373c08b1bb91b7611d8dea8db70e446c746d9810a373236bc3891bcd1b4e02a81be80eb017403a407180ba01c2039c05d00e501de02e8076839b01840e641e9811207a20a5c08702950d2603183488137021404d434780c60d1a1a6c06306990d2e031834a83a701840e941cf80c2073a0e8c06103a104d602f81348267017c099413180be04c21b8c08b06e11a2637786888d7f1bbc35f46b98dfe1bf22ebc6e70bad17fe37b85fe8cf31bdc36946778cf219da336c6790cd9196633c86588c8b19e432246b78d721ada351c6b90d451a5635c86948d1b1ae4346462d8d7218b2367c6dd0d9d1b1e36e86c68d271b74349468b8dba1a2a360c6dd0d81177e38585de8d931c2c364466f8cde1b6a358c66f0d611a6e337869a8d5f1abc36c46ad8dae1ab22d7c7070b5d1c0638285ae8dfb1bf42d746e58e0616ba371c7010b5d1576372855c8dbf1b8c2ae45df8dbe157200ac5df0029176e2ed80148baf175c00a4d6580c235926bcc0f700be35e26f1c39d1bc5347e0488d1e83d702440f5420d81220832053c08d014d076e03481da86e7024c1b941e380d2078a0efc06903bd077603481dc83c301a40f041f3812207ca0f6c09103d907be04881ee83e302440f843f58aee0fd203fc06500fd027e046809e814b023405244e18aea13821fdc57707f50fde2bb83f687e715dc1f943f98aee0fe22d5c5730b55053e047814e86a701ac1a9435580d60d52683c31b1a0d386e0738d8a809b01346804d9784a636aa321c6dd0c851be606a8d968c7b0b14110463b83d218ec31e86f90d5e) (ReplayFast.packedGroup 6 0x1f62397c73d0e5e107439c4bf99e862b423adcbf90eb63abc0338c0b055a3d0a3c9c3430f252c5e035806700ca2cd4569840116551ef615687bd05f62c5a7b5c0bb03252fe63ad806519622c2c3ad8cb100ce01ac6598ca717f20d8c20087d49963031c2d5858f09291d6e063875b092a32c27b4c1d30c2e04d27b2c021002e04927b0c13d17e932c62d480c701760ef46584f5781763d560c982c703192c5e033806515a60a0458b4bbb96162fe409e8bba8fc7044c3f14f5180d6329a7a3c6770e251d6e2d48f468e3b1d6c38e4f4f88f216e27a3c0c701760ef405d819300ce2fd47768f438e461e1c097877c9e5f005c01181c49ddb01a403382dd05413abe0638e0781760ef26b8c22f0ded17562ea81ce8ce319c41784d6f86160d6c1a34d69832e34c611e81ce9a470eac1ab4cf5817e064a64bc5970b9d31ae02f817f1b61319e1918570982708d40e94be389ce142c5cbc19b039e2e5c31c4ba783d218fc5cbc66f0a59235675985a4904b058c773467582220bc41ef86a10ce920661d3832306e5201e364864e8fff1ffc412811311a91ffe087811510e51c7638e81150e651d6e08781130eb51fee0338e068fe701a40ee802901951fb637586bd09991f9e2a18d2e8f9314cc2ca85cc8f4f146c3d347c79e9a09e23e1c6a50f6f196413d47b1897a13323d7c5591ea91eb62cb82dd0ba11e9e19584cc8edb117c7488ed88ecb14346b485be87ab156c1ea84d28ea711a4776475180a6029a3a6cca1161a0d74654474995ce312c1ae8c4c8e8b3114627850b18ad1ca676080828e4335c403a440d86ea312a041c7250e9a1d4c0c380830e421eb420685ab0e8a1ec2206c7510126023c22187a70e520f042068481096211823a2c0c3018216442c787af0a820bac3db852905b6325a390c725030e3d3c3a287650eda079c0488721025e2f8a3a2c7250e921f0c0f38093011e1fec55c847508c2118c3f68481077e10343a247c38182024463387c305d6163c25885aa8e930b6c55c84750126023c7a8846108c61ffc3f98481077e10343a447c3818202446338f5105d51dc623881110d39020e3a9818701061c943da877101321f0c0f388168f8702340488b728f7f0b34330c5950cc11eee0ff8b728f4b024c047847908c11d4e5cb8f608e9b024c04787a51e861d343e18ab90f7611a438086a30f7e1f1c779848108c211e408a87528f8f3d0c23484150ebf3c3424e474d81061f2439280c30126023c23a8f5108c2118c2b38e130b55020e3a68b9701063d0c3a98ab90f7611c43df80978afe3aba041cab90e9a020c3928b970f8e1d7c04b88070fce11cc0d782db1ea21fca403c1e70a3202340138019012211c47558b7302a604845d340978106025c40347758a3a1da62d78659093d025e3f6874d01062e5c3e3875f0126023c238851f1ea2118440c8f47012d1d7e3b4875f08de1db40d782db1ea21dd23e3c74d01062e5c23a87250ed20264046809116e6079c3e347e5865e1b7e36f87378d460f72395c08d004e0064047812502e9080635186de81071d340418ab90401127e0dc827684030804049808f093e119c234873719ea118423186e90fca12041df86a71a45127e24b872b0856127a395cd310a321fb224fcce30dd60b6628f86b88403125c3a982c70e55020e10080831ead025e2408d6e81073d3c392874d0b0211b4049808d01060244047851f0e021ae435b86eb19ea168c20f87fb08da079c0d78c1317c62dcc63582d905ae025c79783870722127a100c74d0e4a11b42158f650d460f440a8808d004e006408a812707be15642d18b4504021baa7b3c527059a173a7b2c6f30e02338c7a1474d9e9e1e9455c874c9ec711d47a84f61817206327afc65104f11d3639480270032024404787a7024a044c13c864f0cb61d343d64f5d84f2196437a85a29eb7023400c8091005207141134f59899e3d3636086549d830b14046809104d23d325c8c10f04f11cae7a187c30e562e447608f5795721eea79fc3930c0d33ae16d8cea8f8f119c3e3858108ee11d479f851f1d491c9639282b49ea3024c047848f08c13b06234842b0e021b8c3518ec09a631cdc3dd87e71b7233d2392c725172f0b1c5c9c08d004e00640478ab9024a11e40ba4b91811a023c085811302ea11fc3dd4ab98126023c3fbc4771ea11c9605c818d0e4a009c00c811f1dc51c963fb87250e561d4c3dd82790cae1a8c238869d0f7d1fde3fb810f022a1cda3fbc72102261d7a392c7f708de1c923fbc0270032047c7a78091011e1cdc13c864f0cb61f943a6c58d025e1fdc14347258e4a1d323fbcb9305762e423a0c58d1a611c960138019023e030405c8cfd1e9e024c0478f5708c2118c24083bf0e82123c1758725081a1ffc13c82db0cae2e5c55c86a302820f7a3a0c74104f2195c3518ef307be10b439d47418e8210343fb4f57817211d40c6469d8782106c1ef440d88e21634097841b0222103434e83de9eab0f7c7a9c2790cb21a927a8c3c708c53d3e01381389e9b148c1124f4b8a32079c161850f0d9e19a27a4c6e50d8213327a3c7c705b620627a2c0190052071232fc65f0e1d179e14385e70de93d0e28c87c69e831c1c1434f3f8fda10ac4034ec79d8e1b8a79ecedb07b93cee12481a703b93ce61218f329e6f2504195892c8403194435c820104f9))) (q (ReplayFast.packedGroup 6 0x1d6e010801708fa11ec090470387e21204034806700ca008c3ad87f91546201438187f5072a2a4457f8b2f15a22bbc06c822f06b2101c58f871b1a3a31ac5708d6b032e07341408b15096e02ec31a4a91890212dc39747f580d601942408067164e2ca4566849907fe12dc3fa470380d6019c548870306d62acc603470380d62f14240802319a6322c1b38cc51a3a2b0c25b870295231204011835d06c60d846658c8d1a3a310425b8b8e8ff3019c3fc8a9106ba0d8c5918a9f16622e6a54fc3f1162e2a460358067153e2a445988b98953f0fc4559806b17862a7c598400381aa08bc2ff8d850bd6000c0384ab387fe1e1a3fcc7f916423ddc72147f987e201ac0338065157a2acc560840706b62aec0328069156a01ac55e8025002e152419c8ac50a021fe258dc3010b711d6e3ad8553100b01ac4028b1b17860dac5e04b1b86c60d845e4480580d601944028abc8eb72c843ad4b17880e1e1a3fcc4e70ff12a8e0358b17153b2a741b18aa186c232ba54ecca5150b0dac651475b80d6399c3fe8a850aa61d6a3deca9f06d22a623adc4a506c20d741b18cca894b2a741b38a9887e31d6c5e58b1b0f7a2a841b0835d06c62a8c1f88ccf094a332a551c75b16361ef45508b211545366e0cd86f699b3008400b82c9023d335628e81b904fa33367a684d495470d741b18b231c862a8a591c7fd15352a8e1b1835d06c2009400b8aa319963d442dc4aa18eb62c6c3de806b00ce2a84591836b180e05043914b2380d6334c1b38b2319892f8e11a8d7e95432f2c3ad8b1b0f7a12b40358cd915420da41b58cc719aa0fc4598cb211c851ef658d875b00d601943de8b3116522c9c1b28b2316312cc60328b31165e0d645918b1e966301941af835b16462c72384c7091b692c8e1f88ad91643008400b816b023d2c5e0358065160a2c241af8b068f7b1d6c5e58b1b095a1ef2554c1ff1ac1027e05d8017013d2a2631981ce950b01ac0328a89150e0d6c5424a8b818a019401181f503da2a2c55381f715512bc66cd8278951707e40ff8ada8ffb009400b85770aea0cea3dec06b00ca2cd45858b2b06b62c843de83f1804a005c1f883368f7b01940358b2b166a0d7c5988b1700d22bc454580bb0e7210ec3fe87bd031605ac7214b1b97961d6c0328ccd163612a42578b0b00ca2a2c6e1854d1ee12c6e666875b00ca3dbc58d8b3106b23d945904b1b89562f2a579c38900ca3e0457982350a860ed45918be316353e0606280230a4607b27bbc021002e3dda7bfc0c50176008400b826f1ee23dde2bb81249edf3334032806b179612ac5954ccd979601ac666836706ba12d42558cd4999b1d6c6668bca9ecb0fbc7b24d57804a005c19b4ccd8042005c6ab806b199a0d842558cc6999b12d42558ccc8e0702ec035818d032605440b482ed0e062e325e2c06b00d2317c7b78c5c958730fc1b58c3c8eb71d6c3c58ac300d6019455e8f7717820dac5e184ab17893dde0358ac3178a12b45e54bcd9e62390a5e5c75b0f152b0e3ad878b15860d8c1b08bcb095a12ac5e44bcb979a12d45e54ac380ca2b0c7bb87b90e5e11345604f7780ca3dda0cec19d0bbd3df62cf8f7b8bbe1ba27bcc4010e713dde25584ad100b2b041af8abe90030c9425c84d71002201428a84cc9eeb1a046c984f50cfe0024099475b892e1d6a7b8c021002e16e4163811e9e8712f428a84ce85ff153c2dc82ff05713cbe34786309bdb12ec2664c61847637b25c7c06918c208bc05d818d032605440b482ed00822e3a68ec4df1d291d6e3dc875b07663472776c65104f934763dc879b0b4a11ac68e4edf994605ce1ae8c9c813f05cc04f40a38146096272ec4df1e5d2cde05d8e5c95b3009400b88258672204e2ba8ede8fd71c5c2ff47d58af616fa3adc435083a1ff231ac2fb03250ec61ac836106be01941d88eed163d0ed6063802506e50ec63dc8825088a009400b88250676137c280836106be0ec41da87b900ca3dc4570875b00ca01a457786350b963d0c3f588130b4a1bcc35b87d48c6b01a40328aef032e019c568805b162a05f4140823b0e2e18d2412cf7306c20d7c1d883b5018a019c03280230aee3bb47b88ad10eb616ec76c84770b72209456c808702ee2cdc2e581f3162a0aec57b4b3780d20194577805b166e3d0c11e86069a87350c2d24f73804a005c7a8c4db06713bb63dc844c8fc31c6c6c247d999622c123dcc7b91ed5194e32982788fab11a424e47c5802600141a447b98e7a1c8a3bec06516051d5e035875706c20d9c5de475780d6019455e835915751cf67b980670efa16a42d380690f720a9c2b782a1059a3bb4209873d018e12543e287d90faa1f846d6870d0e22199435b82bf1a9205243ab847f08bd1f167a8806506c22c2a3dcc77d0b521cf47b987b90f0a0d841b3806b00ce2fcc64c813d07de2ed23dcc7c50f723dd43ea47c58efa16a403580650f0e3dd428187c506862c127bac12f0efa16a4033806515913dce223877c99630d841b38c9897f314942dc477d8f0a0194397873d00ce3dc46588f6b1a7a2fe469e806b00d2019c1b08c0918be0bec65f82810ef93dc60358065166a0d8466c4f6f80d601a4032835f06d62baa713ce2704ed3db67a682769e8701ac0328b3709ce2ca23adc0c709291cf67b5875b0e5f1cbc39e87f5086e1f5239ec421084a) (q (ReplayFast.packedGroup 6 0x8bc3f546d380ce01ac5f98069189a016c1508c9104760a0438c8d8085e70bcc6e085a48c7701ac03783b5153e328c1d9878a876b011404f806700d601bc5f9813d153a329475784ad076a329a037c06f0c7618c6318809e894b02ec01280171af60cdc0a884a48c63042c01280170811028e3fe80bb002e3a0c5e6406f8c76027c02286d3007201ac03385a91cba1c8c09e806f17d22f5c3188bfd0dba2d6459b80a302ba03cc5e746dd80ce01ac034813d17be00e40878627832e08bc020871b05da17ec31981cd04fe0aca051c06700d601a45ef822f0176005c59b86dd0c4e193405146dd80ce01ac0a8815d179e05e40a5463180ce01ac0348bdf1cba2f5c0cb822f0b521ff405d8025002e0bec36e818b04fe05440e686310bf21c6c5ac8f51095d1c6e0ff809a8e2b05fc09846dd85f60aca31dc045013e01ac36e863b0b521134022806b013e1b7431d84b10b52042c76a844a8e0709fc6c646dd8a9a1b7237cc1870e391b7675784b300d61be458d86dc8df315dc72c87bc8dbb1b4c03580c500d2019c36e8c870f7a1c0c6048c5f027a03c437c85eb0c223a4c65f8eaf19f606746108e2f1af11c0e03580c7017601a4033814306d2300462d80f10df217ac30883bd00d6019c6008cfb095a06746638c1f02f639ea36ec4b51ed51b4e08583050aa6370c0358025002e102431dc63b06d60da4661463b998a0d9c66944af81763dac0c584b11cfd12961e8811889130b4438443b587fe1ce2022c06b00ca027c582804500d601942448b2900ce2b3407880c7017612bc1da83bd164d0ed67b5806500d6019c56682fb162205f40348aeb060a2bec1178281094a03641da8da30dba021456b815d15590ed6032806b070e0ed459245478b760ba2257c06b00ca12245948067159a16a407884a5030e0ae2252c06900d601945758067159a02ec70b818b031a2cac18282fb096a05fc57d8b11164e08bc06c828107161c6c6d1448980ca01ac0338acd027e1ce2022c09f00ca01ac0858025002e1224593804516520d9458c84099db20cda202c03f02a604620cec02102be053a090c025002e11ec19b404580ca01ac2448b270242019c5668b05150e0114097812d096212ac59585a9033a16e4291838b00d201ac0328aeb08121014117823d15f6151c5964405895e01a4035806515d6031402d80230cfe18cc20284a4895f0314035806500460224252c1ed15e9102605d806b00ca005c0698d99155910160cd823503a6138c2908506808b104c032806b09122c9c0908067159a12c42558b2b02fe1024202838b094a01ac0328b05150e1d1c022830f8b72067618082b8808b1c540358065008a3dcc58c404580ca01ac593809f00ce2b34078806915d6016c022859f0a9e1ba457d819d045e036433f85d7061e177a252c4430e6601ac0328025002e0cdc1948b1889130484032806b00ce2b3425684b516560ffc59443f18ad60fe2090c06500d62c14032806b0e5e3854594409f818e02ec04f83bd094a1224035806502422c145818359160d04863818e15013f1294244870307e201ac032809f02422c6455e84b5164e02841be8aac8243048431d8065095e2aec25a8a9915e62c72257c4b506160d641ca81210c76019402d86d30eae05fc2038a9901422abc2a78afd095e1a141a684e70a862cca257c085045e034430441218042005c257847b08fa0484369475780ce01945658359159d1b4e0328757157d18ee0328021002e15dc0928a7c813f1294244870307e201ac034806700ca2a045758ae7158e2ad4574840706b22bb4257863b0b6a3364369809f1efe1ea45458ae48c7701940348a811c851296381806b00d21e4c4128367094a313462e84b51c29129638184a5096a031c70384a58c7620941b3879309121c0c0358bc1094a1fd254ccb210b711fd659085b909621fd2369c5a90042005c011812505721b4c1f68d128c7720941b3879300d6008c54c863b0336065c2a68c75156630f254cc06b0a9a2f0231dc82506ce1e4c035854f0a9a322406280bb00d6005c011854d0a46150c1da81ed1b32334466b8c750c762e2a412c79309121c0c0358c99177a2a6470a8b21096220942dc4ab3841e1b4a412c06b00d2316c06280bb002e008c2a785230a860ed464281ed1b3233246608c731712066c31dc50b0c75201620387388f271c0c244835d06c21e4c2d4844d00ce201425a8c02900b2c5c1f8479386c2122438180c7017601ac6f08ede8913009400b8339091214043c987868913201438183f100d6009400b8ab315862f0424484971a0a3d5c1f58824891301ac0328abd158a019c5cc817f0716035c02d8aef0cfe182431986b1091201ac0338b9900d22e9401280170e4638640978ba1032e0732577c0bb00d6005c042808716962e74570c15d1af52b16034806b174a08bc11e8bad0a962f1a561cf650e052b060f38cde900b2014559c703153f12d475748058e0620147b28bb6900b2014032870306c23d9455b48058e0601ac7b28bb48ff3009400b83eb066d1d6e3ad8b0506d232623adc36306b62c0a381c703004a008400b875b08fa11ec19b8805024e1fe2548c57f0b4520160108017024e01ac0328805157a0da45de480586c60d6c55d475b9d5e1d6a3fcc06b00ca2b045e1835d177d1d6e38188050eb61fd605d816d0319) (ReplayFast.packedGroup 6 0x1bb46da479b8d7221da3c9c1150f860f8a3c8c58f0ba11e2e214842b082a28a23c3c429082a218a3bec57b1d491de66dc85a48eef15fc7524761883e3a923abc58719d11bf606886fc8db705fc36d45dd81ae17723a6c0e91d151d1e0708f088e7b09146fa46e7871e1b9a36cc0370db1081602c82048b63145478e431b8202374a169c2d31a750c3e2348ef2841b0384798411989de0462058c24b041902a63a680a9010a022c2918521016207045b440b18a42148c39e40af86e60f1c18a83f88153148c3a680850112148405480bf0e8e0dcc018801f016102a6054874d010a02242918521038202ba058c1c7015f1cf45b140a98a4616d42d985b1015e390c05440af803a007c0f680c906e502a667e8523015200c41b980c903dd02a6291830f0a421d3405480b1015e02140f681c7019209341b9831b0e7a2dac5b38b6f154e2d841b0875389ce17523a6c74d01ba148c2908d9900a2029439e808701160574607474d8ea602fc1b98031003e148c3a380a70a42071c3a647538a4602946cc801d003e01441b980c903da1d3604380890a421cf40ae8c0c8e8f02f405f81ed00620dca39ec79103721de239cc4bf1d9d1cce69582788e5f06e410145e58bca3392391c19f03b51a76089869c8e3b110c2d5471b85ba325a38cc24303c11be6016801b03891b760cf81de8da715bc153463b81c202922eac7c50ba918c60cd8c128c4f0154093461f88f60fd2306c5890afe161453c4547942e0454464423b822a1d4a111c1970476073206dc0db0445081610284df0342070a257c3c708bd10162638032876b15ec2a3433d89e2348a187c1a71a3d0bfe291826e828f03a40c5819304de048623e833c823315942b0856b0352090c0ee40c7883610842138a5a8147344c0c5409f8a361332022c57d09761fb42d040259ef61682011c4e71a61005e06380bb00ce011408c8017004a0d8c1b08c0b077a005c08c8045004600941b1806706c2302c1ae8c051ee604845498b1b0aa62fb40518b5d017633ec72e8bdb03fe062c1648776804b019c0328ad106be2b3c39784ad15a60ff43c3401780ce019408c8023008a009400b809f05fe051c53f8a9f061e0ed46824147818e02ec012801706ba051c1de8405061d0bfe04f8f56828f019c3fe8a8e813f12d408c809f004616a420987230f361e1c2bf859f0de6187c0a3409f808a04641878023013e00e41b085a900ce04843fe8e5d17b20bfc5f58f7301aa019c0348be1017616e4180818b095e05443138b5a861f019c3ab835d06c2300a08cc30f0232027c011810b1c2a16a4225847b1da9151e6aa85be894b065c6b84405866e0ed619c83eb09b616e2187c1190046355c1da844307d61ff401280170672136c18743b587d63d5c56c43b19e1a128a141c1bf09c1085e13f8efc826314c417c85468233046404f813d0e45046604f8119008a04fc7bc411980ca011408c8b2f06b218c458f41198232011406380bb077a01942568805166904660328045013e042c05d8631163e0d645978119032612cc25683fb166a101c3f1411982163abc25983fb0df103162b3856f055501be0af84608047027c032802300de031409e813f16110316037804500ce0194564836317ed01be04f802300ca0114033806f15920d8454f8f6080df027c01180450176019409e80c500de101c58584ab03261cf422640c580ca01143be8359153e2c1a037c023013e04f405d806f1ed6062c255812100ca2a0c0128017066e0ce41f284db0b72057c22f406f804a005c062833706720fac26d806e818b008c04f8187021e1d82037c023013e3d5c032813d150616e2011c0650046027c0338ac901e201bc5518b07008a0e241ac8b03026205fc203821715f20314309860d150602ec0128017066e0ce41e883eb09b6137c7408add008637f408c421780ca019c564806915ce08bc06c87e08263008c032804500de2c1c1ac8b031546104c0348ae700d6019c58584ab07621ee440481310f820a841668709101a172c2e48b0d054e139c2b684ff100504c63dc880900ca2c2c0338ac900d22b9c035828105062c04384859f101a1bac2e585c90d7a2c342738803100213fa062c02300ca01140378b0706b22c0c5518413013e019c56480f100d22b9c0358e931602016c58584ab07621ee44048709101a172c2e48b0d09ce200c27f856d10020a9c36087c10de20a0c2cf406f8046011406380bb00ca0ef425a84ad16122c2c1fe87388047008c06a80cf008a0d841ae806f18fe31ec0518b7880df154c01180cf008a0d8405d806b002e2a8c76f8a9717061fe42a785b9042e3872011c09f007201c42f6802300de027c022836100ce2fd4078860d007200940108017066e12941e88b83023210140a8814f183901be0228363018e02ec033806f1bc22fda037c04506c6031c05d8de1008a3abc25688051965016e0bf84070265008e022835d00d2312c1b08c9d0be619342f58d77018a01ac03280230a92154c3a68c7b09ce08cc12c8d7f03ea07b46344045818e02ec035804500de0ed402d8cb11bc2328a02dc3b5013e019c035806f17e6011409e801700462a7c65180d700b617ac6b98f051861016e0378045013e019c0358bf3027a03c41da8a9f1946035c31d84ab194e05fc1c586d3059a1844098827f18fa01ac0348c4d00b6)))) (q (q (ReplayFast.packedGroup 6 0x16e24d8c9a10906269a2dfc5bf07691d961388d7e8b7f12242df437793520ddc2df8489136a14a44d845bf98e6260a1bbc3b5136a26c42df89a7179212fc2c183770ec926a64d489b913662f5c2358b329b8302f405f85409a9f353c06e8e8c9aff09cc0194d71873e0ef23c2c0170f09283612881dc8e231c44430843914291c46219842b10c9171628b85688b7f16fc2e2858305a22832001c06100050dde38886b719ce11ac24d83770df5355e23f8d558592204a251c46b0766128a6a7c2c90a4215d43ea809d0325280e502852914050b0616885c31b8e0b02598c3bd0aa917a66a58a0f140e2834598846b0a2e17a26a5cdb50dd61994161485f93e2217a656c47f19c200cc08d83f4970b2e146568379195d31066a08ec48f0f1e1c6204d3984ea0c5a092c057024934c62c982a281fb03f407f8570854709cc1514d2b88f21172528c2770cb21bd45284d1f8afe25525d2c2b9098129462d08db5174927de2be8a6a8fab11f42dc470f8e1e1f52133c2c9013a099c112441b93ee106c2188417110527de529887b084a287a42fc85f13ed27c64f8841913e210cc42b441b9456106c43649ff94a2347c218841b1451217e4ff841b10bd29b6523842314d921be217843b10dd29e62c08a789a47348c21784191315348e4cc8423131120064008a1b0846293a4f8c9e5084627c2528ca5110f2109450e4d1f90d6105c4404d1d933a268420d884e999b333413b4d05897a1e9a677c1b91ba133a62c18a6899b312dc2a285cc99af12dc24881849867309461b850b186533460978bf6999f06e447c4ca78372329a5f8c5a917e1332675b85cc998f11fc1fa4bad975a3c62660c10b07e92eb62098bad07e9133e0dc84c58a2a133a202c4c5080932fe02c8e3c8e13120c3844a798372147471383bf0372160413b86550cb21b0437a84d314f2168a653cf6d0b61323628e85151369322e2378096991303641198d60990f16047be46df8b1a1b7a642c3c1166b145459a4c7d8a76060c0654c7b8372241a346c68d0d8531d677785c285a70b4c69c827698e714a44c04c69897a143a633cef904f11876328861c98bf34bc1d6879098bb0ecc38240158d62005262dc1131a6926ae28b89aa98833104509842110c121f643e8a210836219243ec417086221f2620c41d086e21ba0bacc0d00a605d25e6c3b3179930f602c8d4f066d2ff65fe84629617044c5854c21877e118a60fc3a506e530761948d1a982712042e84c0f8b0236ea4cdc51f0a2e266a606cde702e9302e00e8031066d302675285591e79301e2358a14962f145c28f89a493a310ac58b478b8b0215f44e840c7980e1e2c5f58879018e2942603cc09162e301a604ca4b14b6108c50a4c079466105c53244c19ba60a82141c031003e13041414c03874a0e9c57e4c01889a0fca5fec3a509292fae21c841f086a218a5f4c0b903252f865f08427087628825f0c865084621f25efc17501ba064a5ecc31506e52f5e28b851f136d2f3e20f843514552f3621b83b0979711ac3be4bc98a2e147c4da41bf877e20941fc41a3834606fa4d7c045135d2f1e2418d48978b0d0c61f4bc3883e10d45134ba183722e825e0c1b911f9037e06f8554977b06e44824bad821634d25d2c57d0afe29aa5d0c6e3171734a435f827b1716134a5cec73302b12e6e677859e97330c545c7c05706712bbe2908aee92ff14544bf4b8b864a042c1fc48ed88e611ac47648e788d6239a5c4c10b1db122e6235847311712dae239889a91cf11cc4734b6988d629c25b3c477078e01645b1c05507f12b662908ad896c3148c7544b5b8a2a3c7c3d84b598a3a1ae239bc7370d852cde0dc88f4966b0cbc79e4b338afa3a92598c5290b0616fa596c32f1dad2cae08987ae964b146c35c49d9885627624bfc51912fd2c8e7a983e29643162c2ef47e1897e14a43f04b1b9ea60c3a58bc419085e288258ac0e903152c360dc8d4119c52c2e7a9869c95fb163c2e64afb89762bd67ac8276899f133c32a8276899f12f436084ce95e7162c6dd4aef95b22bba578c32118cd06960dc81a495df2b941b94aed8a2a2bb256cc031003e2b62572c0c9017e2b92286c4bf0a521432576c32f15d712f47a4438381320e0a4d5c51b0a3e26aa574c56708bd2b9613787ec8e031c0434a838295b30c8c18a828295af0cdc2704ad388562b3e08a87ae91a711bc239846b11a52b3623988b48f6f1edc3624acb84aa0882563c4bd158b0cbc04f47af8f5e3d72561c57b0afe239255fc1151a6928062bf8a00957b15f42d04abb86e61fb61cd87ec956b146c6dd4ab3822a2bc2557c39b06e52ab62cb85d0954f045413c47398a2e1ce2551cedb07c52a7e08a87af153b145c7524a998a363a9254bc4830ebd2a4e1908372951f145c35c4a8b897a1454543cd09099d2a0e7568eb8950329fc516843b110929fe21a843910cd178e333857b0bc529f61628e3494f3104c76447b9859e1ee23b0c57f0ec120960858278901b044c13c48098a2a3a82012c4bf0afa0092402c2d11b6a200e69682bc8f53165427f470f8f521c3a400c419085e289a3fecd390b811e1e21687868f830f043e047f99e522c223fac01f03891fb61d385548f7b0f043de47eb84ce08a23f1c2c3035609da3f0c34309d51f1608a830e8f8304543dec57f1a951ee67598ce28f53) (q (ReplayFast.packedGroup 6 0x71a691c56b08be118c1918c1e9a3b348c68e41b7836e09da750c4730f352dde23987788e0f01645bb45878b0e1c1a32fc5870cbe34ea74cc51b14e9180e02e86029adf06a40ef477b8122023410f877a93ef13e467c4137829627dc03940e7872a35ba032c0e700ca04da745c0910492032a741c38f06220d1a733c2f70b7138ce0bf8e32895f11dc25746878d3e1a1a70ac477078e385272ec5231a25304e1668c129c3b035403a4e198b3a113270ac45f02920afa6e3c1131eb936ae2bf8f5c9b033d1c6bf4d4f88d61ae2695c51b0ec1348623f8d208d6b11a421586b487c711c41f14ce9989a101c62a4cdb8ca2177c35c8467037d0fc61f884e098d3145463447b18a2a1ec2659c4771dc931de0458f3e98e7017c6c04c71858e3bda633c05f1ee9318e1b3803d00e530f62c785cd04a61e4229fc5950a7e173a60ec46f183930b602b8336985303ac6d54c25831229b2603c10f1eb92f5e29c8eb4979f14ec2e94b85892239e25bdc2471be929b616f80ca94d7319c6bf4a5b97722c2409e8bf684c308a4113826103e51fae04e87ea8faf109c21d87d693ef188c2f649b588de301a4bcc39b0779201e2358760900b0b3c79147fd88fe204a028c0510efb0b2470e470f817a064a382c6ff0aa918362618b848bd318344fb441b84d626d2131c2270452098c0f9437789061c12028c50100a107f616887fd04ed01462ba85211c4e11e4028841303fa0ddc3ea8aef08350dde1bb89ff00a1106e1e38ed902c6118a1bbc05106ee106c2ba852103fa104c3ea8a6d02d6187c1df80251486108c535441b86ee106c028437783fa014420985210aea0ddc3ea816b1db116fe2568554891336d41dac6f506ff19dc6bf437780a2389c6da86f50cee0b066bf89f083fb01440fe8973179e257a0fece2709122f84028c501058225cc4838b7b1c4e0b044b98aef03fa11e402883b5064a0dfa160c37708f2389c57781fd05820c941dac3c708c6058c1fc42c19c4e2bbc1bb8479076a24141e38c7308c61204674814912521c3c160450f900e143a1dace2715de0ddc028857b1d8a1ba467383b518e6120472785c305a21df21dac5bf090231ca1bbce2706ee17a41da8a5a8bd33b1437a8677100a2b942f448059afe20121bbce2706ee24141dac929128e11bc1da480592f20ca44bb41fd8aea14843ea81fc86ef11e47138aef0af6168c37a86770dd61944402857b0b461bac34f86650b7e0ddc24084610d1705244d4437f86620d4c483851f0b4a1bc434586eb0d7225b449d837f12a92dee28f877908de25221bfccdb06860dfc5bd477d8af6168c378868b124a246c28f891f05721df466d834306fe2dfa5bdc2b916fd296e4ce8329132920162f482d1100a09da4bdc1f705dd17a672e846f12390dde4bc897708de346c4bd41fd83fa25cc5eb877908d6257a0fec50103fa0ddc23c8dc683fb389c0fe8489920a24a44ae846b076907f61bb83251c4e11e452d83c718e6118c240814909123b14378868b03fa17a2572cec50dd619441688d4f04ed296e713852115ca2f624bec51f0dc517a64bb898112fa33744bd43b592de0b440d74377876a25cc5bd83b51c4e2f2452d850108f214841bb856b0bd213840d885688bd330f4612437786ee2f2452d86fb0cc634ac2318481029217a43878ed2984b389c1da850106ee014426b8b8503e2111451a854b06ee3964733870f088a125463b8c7094b711bc2358a5a970b148470a4b7b9c4e2bba4d8ce590aa90dde4d883768f77318c3dd8c2496ef024c70c4a35946a31945bd81fb18592db62908554946b28d40fb81ff16ed28d65b681f9185126a616882be876b14042d283b513523a2c51a43b59d3211e45c283b51d0612221dacb851d3211e46598527076a3a0e240806e99673a6474184790a42155465984fd08c132ce74185210aaa389c28081490bd232cc4dc8e5f05cd32ce240844519652e162ba8e271d3211e47218051089e0ae45c24cb3857232ca74cce831d2714843f68e7e9d171bcc35b84a312bd09be05c80c104dd3a0e7138e591cfe11e429085750b72057c24a84609cff2b641b94e598192396273dc1e70579399e4dc8f0e9cbb147c3be4e59817e09ba71ec1a103e12cc605e80c9166138be0168e989c4f0b1c70ec5210aea3d3a70cc3150065385600e803115ad381e13482289bfb092c0f941e98a1607a2028c05102e237826f3c3bd16c1378616388129ba3374c1534c0188fe30026e3c3c7180133a63068ce89a9f36d437a8677100b0bbc0fb88048507093c0ee40519a9601441414c798aaa26ce12985408bd317a41bb42839a9e0a0c290857509c215ac23c89b302ba117a4d9c479183e26ca2f4c5e903fa079c50749b39366118a028c0511bcd31de63c85bd18ed35fe16882f08507352c6a78521050532d623c8d7e9967325465985bd196935fe1e7814d1afe370e60f84629aff11e4695845f06e60534685470784ee1c1c7684d4b8aea14840b882c90b71179e2bd85e71d892cce49c83b312b929862cc87650ae1291e28b8a60946b287c5238a43146a11a428c8b33149124ae48c82cf12552f362358bcc97d70b6c168890897c32fac5f04c73878e34aa5e5c2a7140704142b849b9817a0b9a4dacdc10aa91c3e0f3896e83fb36d438784890dd6280c6a5865104ee07f45e549b382ca) (ReplayFast.packedGroup 6 0x139c31c8d9b0d0a05ec7e28b5306223fde1d28b4c9ca73f7c7f68b41070a02fc7f78b4706962cfc0808b3b1c02009c1ce8e53073e2d2c5aa8b5309ce05ec6cd4fdf9fc62d3c6df8fdf15493f1605f86d71f893fd678980ca9fe7008401380cd1fc6032c1d08b4e9fe307cc5a04fef82022cec7ebc02d03e63f3a1a5c34b005a076a700cfef045600b40ed8fef1c022d5411f8fd69c033fbc115802d1c013fbe59f8235168208ac7f6c02d03e50a460c0813b05222d1a7ddc17f02f63eea7f5cdd316713fa601883529fcf16ec2984fe5871a08fc33f4fb3968e3ce60be8b3902f23eca36acf3903022d1c36a8245151a051a79cc3611fc60e5c0318239011217fc2f58fe51fce139c59f8f39167a00ec03a4fe7811208e41cb8fe306c217627f2cfe306c2138c2ec4d9586b236520f4c23903d1358604481f71ac13f8e06b8fd89e373c6c5a64fe18a922d527efc0d51fa53f7671f8b489fb703547eccdbf154935ce06a8d729faf3ee45a34fd589f207727e9c55316853f465a584e306a90e4e1cb83931696341c5a64fcf85762d027e6c553169d3f2e768808916813f2613f81da9f8f035c3014fc599fa2a927b4c0e916853cd62a48b4e83a7138c0e98b4f04922d041218b4304a22d5402f822b1e6a1abc29880c90b7616f45a984ad0929074e1248b410112090c5a1825116aa017c11580d9071a1824337852d0a62142c2de8b4d16a6116415d8b3a801f05f402f8281001219fc6d18633001e074a004c00900163da27e1c21f03ee23da14dcb3905362d1a7b8c22d0a5d280e0818a029b1f08b40fb8d8f1ee13f0620386969f7f0d841b18b4f09522d4211bc089046e19fa781cf1307120e1c1c68b4b169a2d542788ee0862f0c5c7814fbd82fa2d141498b389f772ce47d9c31b16753c76115822d045e08cc5a08b3f1e3a2d52780c0bf074e2d340408f1a83c718040318b4301b200ec03a85eb1aee078c59f822f032e2cbc0e68b5504fe0eb41d38b53169a3cb452ac17f02f6295459c41e38c022d0c06c803b00ea17d434d85f30c9a17ac33d83851e02138c7db8b55075a0e9c5a98b4d01163a0c2038b3903c60c6c14d8b3b168e05e47d94fb7968603641198f3b04b207dc5a04f01870a03646f28b4d074e2d54006c00d076d038e0718f13154a180401d86488dab0be45a2469782722ce233cc3051689192606b80748c7f03641db460186c20d64552804d169114be0fb8258890b376459f819f01b219e434b86d51b261abc1cb806306c20edc00684e31e763ccc5a0824f1e6a2d1c0be8b3903be0d2e1498b44801b0d841cb86d71bca0d2c0068b4d090a0c245a942d58a1608b40448f0103ee18fc6c8866f0c92180429782d504b52e9e11c8ba69c0709047db8b3f0ad6159c54983a707460e945aa8b4b09fe2d4c73c84e705ce380c5a34fb9851e2d127dbcf3b0a060ae45a24d9b8112366a70dcdd91c362d3a6eccb2f199736a45524b2f81b208f458fc3610ea51c8611780610dee35840ca819b03ea07ac5a047018002002c3904309983e11640178b3b02f205dc5a38b39053604e2006c30b16920034184823301b20e2403186091b621a6c3378dd9076e1c0429684e309ce2cfc6f88b3d1e023cec5a0470188d60c4418585170e01295677f8b3a8c0b032c5eb86051cf127464e88b1f06c2332a4e8c35906ba2cba453c71113a210ec21a88709093147c4244847886610e452a481f903e043c08988a6903f211c08a881e9f6b0dd45a64fb38462180a7d8c14f08bd3ebe02b81269cd7035c7354fad8832288a7d5cf3b1e72089a297c2390a5d319e6c28c67002300441a34fa9904e044c46b4107820e053a7d3cb3712453e961e0841907bd3dde08a8f769a5b338c6968cde9f47043c69a4e57811a024472b4bb1827a2ec27d0c0370df93d062c6812f1e813e7e23a84629f3b00ac00c83389f371e640f3877a9f3300c401782749f2f148c71a4f9588fe37827c9c51708e61ae27c8c7c70f612e6e5cd87b09f1f0b743944f8d8ae615dc2254f8b8a363aba31bc63704b93e262c08d9c97832f044ab4f878cf61aaa6ffcdff1d053e166dc8abc9ee714747b946bb8d7613327c1c5eb00e13e0625d8f489eff035c631470783421c1a575c51515d5295e52b843910e9221e2158433110d236e08988da83c704e401681e29efb045444a4f7b83ce0b0a565c2cf19be0bbc0f28aca9ef302741144f7788e234d2742c57705923a127bac2a71796374a7b9c1b91d5d3b5e76b8d3e9c77007471d4b7b875a2dea7b8c2571ae53dbe2bb84770b713db62d985b704493dae02b83f29ecb0b6c15e4f6180ae047a7acc0fb01fe117a7abc47f07f11d4e1cb87529ea709340f94f51873a0d527a3ca6d0ba13cfe07584b68fbb142c3ee4133806e026a07bc0f702653cc607e811e9e5303dc0a54f1f835a07b278ec1a71c01095e31b82569e1f0ce4017811e887b100421e4f0d806e01ca784cea51e0b16042bf89be9df30e6c5ec4ef7829e3bbe00d8eee9de7144c7524b5f8112021c5af4eef805e0ce269cc031005e34e2772c38d03fe322276fc089045a07dc6b14edb989a0a046484ed1834e09240ed4ecf801a004c37b4ec9862a307a144c05f00c20a2231ec5230c793ade23a848f08bd3ad612881e09d67044c7af4eaf9b3a155c57a4ead822a11c43d74ea980b2))) (q (ReplayFast.packedGroup 6 0x2d0c6fa82fd19e9053625580bd0192384c16f814d0321074e0ed80611672088c097827f03a62d1c12e8b4b00be380433f85ef05d202dc59f80611672017c700802d1b361bdc5a0819703d63bf459e8dcf03ea0bb46b18b4285d30d0c03b8fd88447074c5a3825d1696018459c840116a200245a982e908062d520e9c25d1696018459c80b7167e017c700828103a60d4433f85ef0c660d341a1822309ca332c59e434d9c0202dc3778b3e85d302dc59f825d1696380427386ef03b700245a9801303b62cea0e9c00916a6004c59d81d303b7022c30b41d3816e2cfc0308b3900be380433f863303a62d541268d651681074e12e8b4b1c02139c0e840b7816e09245a080891c02090c5a18fdb00c22ce402f824f168e05f4304869104a22d540048b530213004c59d825d169611643738b4c816f004c59d8109005e006c0108027005a2a340ed81dd09de2982011c021004e03347f180cb073e2d3a004c02d00122cfc011824f1f92002459f8023049e018459c817f04ba2d2c2038e0101de02dc6d1808909f502de01681d28047002459f802d168e008c05b8fdb1686090c0e9c6db09c6077205bcb4704ba2d2c07780611672008c719861500122cfc0bf840700be38046d18237168209241a8402380122cfc05b8b431fb609fc0308b3902fe00b40ef81d303b500260308b3900120a041748b4680130d345a1825d1696008c5aa84e706e2018459c817f080e380407786db0012368a174c34d168609745a5802316aa139c1b8848104fe2d1417c82e915fa0ada1b8c25d1696018459c80ef048209145a08b47050212947194023869a2d0c0308b3902fe09745a584071c0203bc1238ff306a2368c13f802286a300b40448ff0869b0d347ec413189ce04c21a6cfdb00c22ce40bf825d1696101c700802d0262139c5aa834d01123d4c5a0434d80c22ce4700817f168a09745a5840701de36146d18f1704fe0a045a382fb1b1904c674f8ecf0699004e098801316aa008401382471fe637d40098b5500c22ce40bb808704ba2d2c02f8e01070a0e9c1d683a10c122d345a98b4f0d0a0c442038601068d04c65a18fdb00c22ce40bb8e01010e017c1b886090d62142459f835105022d1c13f813100262d547168b5305d609745a580611672101c0bb85bb09190dc60308b390a122cfc1a88281168e09fc098801316aa09745a583951c5a2d4a1a8c13104ba2d2c010802706a22d0c1b88b471fb6004c5aa8061167205dc043825d169638040778da3080e10045a98b5108070eb42e58e1286e304c47eb4351870a0e247fa41318026100c5aa40138a122cfc0308b3902ee09745a58e0109ce0e5c009813116863f6c68182811c122d1a098c371002709745a58509167e139c0308b391512004c7ed86db1686008e1408b470c962d12009c25d16960e5c2848b3f09ce018459c8177010e017c7008db10c1235ac3428d0302622d0c1a88023154a004c002834d025e357a098c0611672142459f8d03168a0a045a3825d16960e5c0bb8e01010e017c6d886af1512139c0984d0384ba2d2c1cb8061167205dc70080870a122cfc27386ee951309745a583970a122cfc2738061167205dc0438e0104fe1bbc36dc25d1696018459c80ef0042009c0668fe301962d3c1cf839b16a61b6c5a64509805a14241278fb903b514265a382bb09f736f45a0425d80c22ce4017825d02fe392c5a9425d80c22ce427d8dfb167e2d141408b471a061424271827f1c02382412e8b430c970be4171425d9c023f6c681850909c6366c5a08061167213ec1408b4704fe09741768efc84bb3f6c390825d00162a243254e09848a092c5a18b411fb6366a6fdc4f90a11340e01783851a1d26ce5a38f0b168103b60308b390042009c70480ed168e37bc1408b3e8c4b0dd430bc45916991426017835289f700bc1a984fb07522d4c0308b39070a05fc1ce8b4f1fc638041d18b4d0116017c6d88d6b09c613e40e88b3e89f700bc68744e589ca01d2274ce1d09cb00140e644a58c2e18c205bc243005a3f22030c061016e2d540808b3b0807094c5a3824d1f9d02de0808b3b00c202dc5a18371848a2d1c1208fce816f02dc59f8b45052604ea1a8cfdb09ce129470d8b3c816f00bc05b838d072e2d3c7248b4a816f3f6c05b81011676021c7008061019200bc6878b4b09ce39b437740b780c2032405e8101167604140818e01005e008401380ab02f605e45a98b471a0636fc39e824f16aa2a945a18b3f016e2d2c3a98b2f1f7e35c45a740b7951a0d42030c105020600bc54680b700c20dc21a5cb4d09c63b82030c06116aa009c01080b701960d2c59f8e01019a36fc78983918c021d4c552406180c202dc7f78b47020a040c0178a8d1366138c27d8b4b07220dcc5a64391804e008405b80cb019a0d2c59f8e01071e36fc78986010baa2a92030c027004202dc06580cd1fde2d1c1a58b3f00c2040459d80871c0200bc01685cb16a605ec1b98b4d07223cb46d886471ad607cc5a08d6504fe0b8c176826504ba2d0a1b8c351169502de0808105016e2d2c1d483a308c902de7298b4f06962cfc7ef8fed1682066c1c2806102022cec0438e0101de3f145aa83ad074e2d4c5a6817b0c020c4405b867f0c121bdc3128d930d221394274814b1d060dc420185091bf53f160cd838502022cec700801b0046) (q (ReplayFast.packedGroup 6 0x3fac034c253151a05dc0bf8b3b16a6023c0658543033a114c2dc4061800e2cfc0cd8089071236fc5528361001e08bc7ed805d001217fc33f8e390bd618cc03b81cd025e3faa02fc007167e066c04483891b7e2a94007822f1fb601740048f390cfe18cc0e6802385023faa006c17d03d1001e0078fdb1b7e2a9402e800704560944124824f16aa2d045a38089001a2d3c1c6806116960d840118b3d033e121402f84e30a6214b42de850b16a62d3478383091b2a2d2202fcdbf154a003c7ed8007045609445aa8249168200345a7806116960d840118b3d04aa0e340448b4500be16a45b6850680c300345a78007019227dc27c8b491dc23ed2011c03b00ea17cc3268f70801b00346f18b4a801b00340118ef91699008e0038249168209445aa800d072e093c5a3800f1fb636fc552805d00460b5459e4023833e3c1a006cdbf154a2d241ae800d000e09245a0800f04aa008c36e8fc31679008e6df8aa516920d7401e800704a22d541cb8249168202241278b470456003c7ed8dbf154a3ef4301400d800e09445aa83970492003c7ed8dbf154a138c0ea800d169a3be45a4803d06160d741a4400d96aa2d0412a8dbf154a142c49b835d16923c1c59e821f03ee240a003c069000e2d3c6c38b4d004600345a54023800e2d3c034839d019600ac27c8e7c801b001c5a78069001a2d4c1cf8e8b01962d042a48118801b001c5a7800f1b7e2a94004802306c615245a88b55001a08cc7ed8dbf154a017474e8647046636946cf4023871e022c0038b4f001e3f6c6df8aa50a922d5411980ed0bb2180c271803b1e662cf2006c0b702fe1a5a003c00f00c22d2c01184e309e62d54119800d1fb636fc55281d3006a001c01e803b0dae2d2459e868309be067c3268e05038500361c48dbf154a0d847ed85eb0bea19ec34d800c804701845a5800f04aa36fc5528f33167a00ec0e985f30c9a3edc0ee81090fe5003e5a1800f00462cfc121806189f20182011cfd3169e3f8c5a1800f00d6069c5a281911bee008c1c283a907460eac59e8b53169a2d540cb808b1ad208f46b581e30ded06465a28fd3169e3f8c5a1800f00d6069c6df8aa500ba2d04044823517c618cc6b581db0322032c1c283a91b622d4c0f1c29118d62ce20c8cb4101261e5c0c88b4c83b72d040448fe31b7e2a9402e8247048a2d545a38fb31fc90646278811996aa142c3cc40239fa62d3c5a1800f00d637dc10283a31e35003e2a9800f16962d3c0118b41012237bc08c8b3e80472d2c0d38dbf154a2d3c0c88b4d1bca1a0c6b581e300462cfc31881db03d309fc09d8b3880472d2c0d38dbf154a2d3c0c88b4d1bca19f4347800f00461b9c5aa41e383222d345a58dbf154a2d3c1b0800f03c62cfc0118def0fba2d520f1c1a71b7e2a946f2867d1b22066c11a85dd0a962d547d981e9048a376a0edc3891b7e2a947f1805d168a0be45a38fb3050208dc31986308323003c0498def167e2d3c5a581198a9608b45aa400f9696069c6df8aa5151a0e140ed85b30b6e078c113854b0aa62d545a7822d167e04647d5822309ee14040c88b4d074a2d4c36a8b411c06003c2b841919b7e2a941b08fe31bca364c34c83b706ea125c5a4833508fe0642116c23d1b7e2a947f18b1e844f09a40f142239da2356411341e38cf239620edcb4b151a078c72c854f03b5078e2a781f5034e0e146df8aa5151a152c2a98b55169e16e4103821316822cf40cc86d5174e2d4c2858ff683b739bc5a241d386c219220d3c1a71f9906a67348648834f152c5aa81a7167e139c5a584e31dc22d341ba8d531691069e7e684e31e762d042a58b5504861fcc0d38b4b1b7e2a941b086d516a60e945a6850b126d069e1218060829b06a40ee413596962cfc0a68b3d026a2d545978fd8829b08bc0318fe3070a02fc0048dd916aa0e9c1d68b4d16a6022c18886011f7636c42ff867f1ad617ac6c983471f8209fc2728d8b154904d612a80c91e02078c552410996aa0eb45a980631fc60e140cf81a7167a2d041168d6101db295405bc17f03020a6a030cfe91fa9017e5a883631afa1b745a3829316723c5c200817d18cd008e12884f30fe50086189833c802700246e9400f851a2d12004c25d1696004c59d8009072a0e3c30b8b5280130084013800916a6003c0768b55075a032c789800f01da2d541a8800916a6008c0a680b7167e09745a580611672017c7008021004e36fc5bd8601154a2d0c71c81090d061a146b585f509d204ac03b410984ba2d2c300800916a605340098b3b1d06185a076c00f00122d4c0108013167603b45a18e0b169e09745a580b7167e008c7008dbf072103b612e8b4b016e2cfc0048b53001e00840138dbf1a1a2a945978b4e801f053405b8b3f00122d4c0098b3b00c22ce470080ef08b22d3404580ed001e2d541298b4702fa37a2007c0ed00262cec0048b5308b22d340a680b7167e09745a5806116723804273800f1bf22d1c285824b168103b6064814d00122d4c0308b3901de02ac7f18fdb169e2d0c0768247048204d45aa8b410c261a3c084414d816e2cfc0048b5304ba2d2c0a68fe31fb6008c5a78b43019203b4123824116aa2d0427386311e5e04220a6c25d1696018459c840116a202dc59f800916a6004c59d8021004e074c0be8b471b7e12ac2018aa516aa05346868b4f165e) (ReplayFast.packedGroup 6 0x70e1f78d16834f12d437f419f9c5e189a0cec0e90325066e09780b0832f0804187419584fa3d347a14191854a0a9c127814c82fb06e4790400b882a002a0b0c2d11b5905160e081c50a46375a09fc10f022622d209ac4bb0b121572098c595092214f42e6412d8afa367204ac09503f21eea095c31f1a1d046605e818a82133cdc0848329126504261978f3681db3ea408a810f10e9038e06e80a4819b11c43c940bb9c46174205bc2cf05b627ba05ac51b0a2e29da003c2c5000d02c608781450c3a09e2056c31f06a50246017801f023d01de4438a5680eb024c1d280ca80e316d4183406b97ea2edc09e8b0680d3296c0348b9502862b22034c141027e2ada033c5670ade0a92030c269060d017e4e88367165100f61e3857b1db20fe420983251735008e23881151645005e14383ff1a75004e16d812f084e179a007c1e71ec9003620c800b87820cbc23783dc80133acc3758ce4800f148c7b7400584a6032a001cd89003e2aba000c001000e03a478e8b428003001c7818001167e00345a2828f1c4100060068b4505f636fc5528001167a065c00380cd017a003400285eb1aee073413f8003002e2d0c6c78efd1681000e0008b3d032e00142f58d77039a2d140068007019a36fc552805d016e17fc17d8002800b000459e8dbf154a00ec00380bf1e2601840e9800f1691000600380bb1b7e2a9400480011e26002c2f580611692001431c86331ad61a14009808901162d043838b4c802736fc552800700262ce478980611692033402e867f18d602445a98e4d16960d8471b81d2800b001c0098dbf154a0004789800b0bd601845a48059000a00345a282fb1e2e1c0c0e640059b7e2a940308b49000e02ec05c8009032a001401981d306262d2a005c00d1b7e2a940098b3900022d1417d8007019a01740048a8d1aee000c2ff80b702ee07346b28b3b032a2d040a781eb0162058410785b8800702240058b41042e0732000c007019a005c5a1802305da18dc00380cd1b7e2a94038803d0002000a011c017168600340098b39000e02f46df8aa50046000c0bf8b531e2600f42f58d7700be2d2c5978e2516a9017e003801316723c4c0bf8b5302ee2cec05f80bb0172002402f86251691017e02c8313006606540e784e319f100f6003801316723c4c0bf8b53019a36fc5528c6300ee2d243008e4d1695000e00b8b4300262ce400380cd017e36fc552805d0bfe19fc6af80030bd618cc0028077039e0d0c7e8402380262ce400380cd1b7e2a9404480ad1682085c30c400f9c7e2d2a006c0071ed2001c0668dbf154a01740098b39168e05f4011867f0c6617fc2f580bf00ce2d240068b3f0502318437784e900be138c03681d3001d0036006801316722d1c0be8dbf154a017400380cd004617fc2f58067169202f4391803d1679019e0038dbf154a01847894023801a004c59c8b4700462cfc140877e80473f2c006cb47001a008c59f403d800e02fc01e40238046021c59d808b169a02245a08a8d1e762d142778599051a116c2b8402380262ce40be8007019a36fc552805d0bfe17ac02f802300c22d2202fcf13000d008e0098b3902fa36fc552805d000e03342ff85eb017e02ec05c8009151a2d14146829500462cf401ec0e313ee2d2a011c19f062d005e0748006801f33e45a5400d84fe004c59c8b4702fa001c06680bf1b7e2a9478980e9168600345a48e3f16960d840348001001639dc70e400d807a01841b386030bd6002c6bb81cc800f00345a58017000e0ea47dd8b52800f00345a5800f000e2cfc00b8013167205f45a3806b1e162d041178fdb004617ac2f98d770c9a2f8c12c852f09c607d459e8d5106ad008e02f8b4f001a2d2c6df8aa500c23f7200bc05f169e005c0068b4b001e001c59f822f1b7e2a947ed8023169200f41b386030e02022c1a54023801a2d2c189800d1696343c00b800d1696003c0038b3f1fb60e8c5a6808b06a6138c0118721168d018601e83670c91017e2a4800d1696019c02f8b4d16aa00345a5839d00d601d40308f0b1682142c0038b3f002e003c1178b9680eb017c5a6808b001a2d2c1ce801700d6003c0038b3f045e3f6c03a8d9b004626ca03ac00d1696019e2718f508047005c0078007167e08bc7ed800900461bba030cb47073a06045a98e4f095a198424a405f801a341c5a5401787262d540068b4b09e23c9a006c009001a02d400b400d801201d413f869700ce01d40068b471b7e2a940078007167e08bc02f8b4f00c23f6c2ea817f16a62d147df8634816f09fc004812b0d2d0246004812d1fd501d60038b3f00be2d3c0308dbf154a003c11781d10c7219bc0338fdb0a922d542ea836316a200246e98b3902fe2d4c1cf8fe71c25019e00480179ba6005a030c4e71fc1005e02f8b4f1fc201842718dbf154a003c0038b3f1672017c5a7822f1fb61d4c1cb813106c6005c6cd840716a22d045a984a9073e1254785866080c32ce40078007167e08bc6df8aa51fb601740308b5509ce0e5c09887950dee1bbc2ff8005025e3e0a030cf3500bf0cfc0078007167e08bc6df8aa51fb62cbc09a836107122d5402f8b410122093406580671672018438b806980ba17fc33f86031c7217ac319800500ee04bc0e6406182fa01a45a3405f800e2cfc6df8aa5001e2cbc5aa833f026a002402f8b4700c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1e1463e45478f0a3c2a2a2c7850e7910563c28df2880b1e1474d41858f0a06121eac7851d4509963c2826481971e1406541978f0a3382006c78519ad002e496800b080a003451384bd158a18e4362400d880a151c0068503125e0f04005800d032e0f5434684050a8a105431a8559147e271425e832f0dbd18d62238d3c8ab31014005800d07aa1a342ac45458a3628c42a28d3d08262cd22acc3c1097616243f2454594420cbc4e08a2f0782191a202c00b119211c43434197925a101423381970a8a065c202854788ce11d4341851b001610541e08f7d1d8d1016006800b032e0f543468683080a15165768a26880b146c20a83c102123cf21eac58f049215cc24787c9051a053c1e784a4851b123c75b8a9308c1065e511800d0a0628dc005828d145a162451c84bf0782151c0cb428d919211c44f4858f091e11d420285d11446104c16683c10cea219a005c92d001a0a34499893108d2140c28d86e30d7e1a8400581091bd90a363c2858f091e3d8c66440978ed2262a006c00d142e146c04b83d50baa0a343c287d3091e11d43e4867d14320eec1dc84bb14da3d1c2e985670abe286c29385451d6e344c0a48f4b13110f5604b851b030e0f5204bc51b143a025c2ea86b90dd6156450a80c70cf1156624784750f9228645798d47137a104c2cb8404812f28744f2851b1436025c1eac9b5051b285450e87611425025e3e9848f0d1e1f2434b8121143226f44c482cf157a079c401400d801a031c2378097051a28a46428a44801b1e14006848f1ec611d433e83bb077229b42a485d281bf18ec06f80a4851b146c2ac400b945e002c512400d851a11bc1ea851b051a11bc1ea86e31a521a847bb8635001a23321eaca3b1446151c3de428d851a26d434c86af136a031c19783d48d5f0a344da869908f2148c16485b9066a031c222832f15351a6651d8a2d1472145c3b08a22851b123c7b187c9012e1a3c0908697135611bc14646978f0a165c664468f8f0a3d8c247855f19910a3634786e30df61a84331828d13da1a4600689e6851b1a440f38cdf051a2722348ca45001a289a347c99513222bcc4ba4097947628e42378517012d0f56347851d0dc63cf455186bf03720f52347c995131a34ac4c54653821e194a346c47108d2231a343c8671616288a341c32f15d628c233ec48f089612da2acc6e31d4a1afc2ab8ac4851b00344df409f88de0cbc14685570ab21cdc04f422d845a34fa33cc6e30ebe1bb42408d470f922862337c1f31ea6092c2e74097812e288a325c51d0a2a264a323c4bb0b161aea300c1150c02000231eca1d065e28ea31cc6590c6918de2c78477088610163c2848f1ec610142e54635918a2a9c50945cb891e173222bc5cb08ad18ce0ad818a828f0bf40a346319406374a312c2c5044d18760908d988c3311dc76a4617859e25ec66f428d8a360a3230ac51b1f011826327865b04a504961f781248b2316442d54607892612ba301c57d0b02244a0d7ca39035e263a06cc47f07f503460688b8301b22de2068c0d101a631fa0fbc1f716c900ce1e783cd006510162e88405096d18063138faf09c117a62358b6a8bcf0eec2aa45e597622c022f1c3a706e517761ff80f68bb335042cf42ab9ba60aaa2eac47308de230a2e5cbe11466108443545bd837204b222bcbe1110228a421b8a6488a7115c773845307e916ce64689ad0a3229d2057c091015d105e24787c886db105c68d868706d9158625d87a68abb165c24785d08a7b04ac27f453185922282297c6510a1114b62e886b709023522284c6b30ce60bc4609849c8487077479d8243043d13ee017801f024d0a6e033824f053513e602c84df1b0513de399815489e33cfc0c544ef89de043c46d44ef90f2045441544e9859e359a272c10f14d5131e2b68190894b041c692814e892b16dc2da8d2309c112462f189a8891b0ed47624485829e118a22dc2db1b5908b628d822c880b03ac6cb4349805a0d22201c2c70fd50fe62388eb0846f11ec11b42918ac20a421f1c0cf1e190eae134863c81cf0ff407343118b3a0c42187c523061d0e8623b8ebc872f02145af439381c23a5a1c8c51d17410dc61398bca84c30b1413043518a46098a1a6c38d19110d2e2908ad68693006c65a43478b66336218fc51d0e5d0c462bd85e8861f0b14703430b839e27fa184c47115a50be606e8e9685d30374570429f823e048c02b8cb281ef05dc07b4299805e04e414c829f063d04ce0fc813285ab014c18a8338854f0344554429b8ace1b4a14ac1810b7a181a02fc05f13a20d8c1af835b1639017e02f829506d20d94593429599860dac58c405f80be3312149c7d919450a462b2856d01590a3e08e811b08090a36235832f08563b5a143c145045109f63468cdc84bb148c7424253859e1d02128c5330e3509262498e78847b148c13481451c0d08de22183f4846b110c6e980f9020a187a116c46f1659089e2ba8bf88447109c66842178976146c68487a6841f1abc296411188e204442f28fa4840b15dc775405f80be334a100cb671c510186162806083d704541f14045808a0c9455e86eb19b61ba20f4cc6f170e07e464041e38a2a14744c141db9d1e11820eac4c703e5074652984331105073e0e7842310dd073e0e784270866284a0e7c8610832218a0e6c78710fa285443884251495) (q (ReplayFast.packedGroup 6 0x12ec25e8a3e88b719445538a1688731604461822d11910b0e485801305850ffe09d8bf685a73b140be86e88587002c51e88cf0b02146c2398dba816f3eb450b4013802602dc16182d313a624c420f8a2308fe2f0c25e843914f2001c42242d385a63b14374817d1d8a1bac4e189c1000e25d42358b5885a7002c51e89cb161a001c4cb42c3816e1c4405b82c305a63b143748ce71262116c4974391945a116c51142d3801624ea161c0b70016272c2bd89c1137a1ad424189be816f061c009c2c3001602dc1c884f705a6215400989e685a71444246825d0a86211443181b90b0e0ffc16945438026262c0dc8f228a23219c0098a2289ef002c4f7886d0f72109c515439185860e4427b851113ca27c42c085a30dd61a7c34845118616123227bc581142e0b3c4334391801628f450f851b191628aa167c4331b8d0b0e00580b71396270c16182cf0aee048432542cf8a3626f464589be8587270438489be855304bc16d82a90e8105f616d8ce70cc605f469d42a98cba197c332817d89023852096c6af118502de04b80b71375025e16782d11395002e0058577012e163c096817d055a0b743d6871b18be19842a1854b0a5e383c1e384a508c602be0578c1e82fb05f40058097025a0aa423d844319fe0c0467f8e3505f61f9a154c931035f22544858833033624ba0bec00b0aee025c2c7825d03820f1c09d88f702fa24cc4858833125e24dc0dc812f03ce2f4a0bec1ad03e104b609686fb11ed04b6005809704ba04b431b858f0e06246c4988833125e146c36f412d8016097404b858f13d21cdc464812d145a288c433810f0842127a096c00b0c6e025e096817d119a025c4ca8a3b00161b5c52280990a3a12f40f38203035e190416186c9029214441b787f682fb04b404b899502fa28ec0058a450dae079c0d7847f058605241e3860708c62f6460041af897a147433386690d7e190c36784d3063e0dec28840978c12025a0bec12d1476025c005857708f639744ca851d0e2e1b5c0be8661148212ec1e38b8b0cce3dec522417d8aee11ec72e82cd0ddd04b60d7851b0b7a04b40d78097001605f430482a908da0e4423b86dc87231dd44ba42a9931a13dc0dc83c708ee052415484630d9a0dbc3838a3082fb025c09681af0016001c1c8817d114a1c0c3ba417d82fa11ac23f86dd878e2eb20bec3c702fa0c946004391800e27044ba83c708ee271c25e846b072116f636e809689ef26340dc84f70f7e368227bc98d0b7a28ba096c1af012e13dc36e800b0dce06e413b812d0c9e198c20b8a3f0e2e3dea373cf050aee11ec72e88a50e42104c60388448dbb0b7435841af835e145c51c452f8aee34820d7c0970a5e28b40d788c9145a11b47d18866835f18244c7800b08fe28e40f3846b1d5606bc0a482cd0cc228dc2be8739097e0dbc6108cf28c13001c005452f89ee2324511857f10ce1b9c60344f7830e025a0bec98d194e28c2022c4bb0afa011204bc833012e05f4743449f8a5e09e20bec09708e6025c005810f0e2e13da04bc097093e1c0c24f8097001618240be846b14651a660f38c6882fb097422b844d0d3205f433986eb19ca351c5128661059a0bc44f3469993162e246d54609893e025c2358a2c893f025c44a869904fe1824005857702421b744ca870114523d0424f46dd8d32182400585770242119c36e84271316289c25e8a788dbb1a64304800b0aee048467186eb0dd2199432d86dd161a25da36ec25319be262c0f38a268d331824005857702422ae4325848f0d2d192e4ba873303723502304c7db13d228ec5118ce50dd2123c32d869704a6270a04bc609031e002c12e80970c961a64397851d132a10e44c646998d3214744bb87b913291a664f487b91475192e04b8457001609743af8f191475025e005825d012e192c4c785191471025e22b800b0d32097435c86eb0ea6165c04b89ed0dba28ca04bcce5012d1a664f489c3145a165c36e46098d3209fc30488cd1192231478287648c13002c2bb873d0c12146c3b446098aee04843bb842713da2654304849e8eef1dd44c5476982421d7e13f875f1e1228a234cc699119a2324462857f0ecb109c54c46998e7a146c34c89c9137e109c3a946998e7a002c2bb81210b2e1d942e7853b0d311d9617086998eca104c34c87d70fbd1a6634b83d50d311d9604b875f8ed21ddc4ca473d801615dc09086e7131e147c39e47539e12272239eca3b0eee288a0cdc42103351c5e0a487168e6f002c464846d0c6e28b2399c9c910a233944df472f947629fc5164721878e3b647488eb6853f11ec76c848f1eb20a7a38bc3c71d6d1c1e0f388088e0711cc23588c68e0327b416789c88df724cc26789368def1bdc37d837906ea2df237dcc9b06fa2e0237bcb8319560dec64e44c99a7209d426446ef8dae3682376c32501b11b9e51d8867084e288a0dfc325037e321a36fc4210dbb1ae42844671859e19c43a046db9dfe2f7a095cf99025514f62b5856f0a791b5e0dc89948dab07fc47b46d3831219e235dc4930ba51ac633085068d5f233420c88c48d3311f400640338f0a00ca147c785051d01d63c28074862f1e1418b40058f0a0012302c7850c091a3e3c28ebe8d0f1e1453646838f0a309233ec785185119e63c28bd68ceb1e145bd46478f0a32b231cc785199118d63c287648ab3) (ReplayFast.packedGroup 6 0x18de26f85068c2f14a442144578c2e115c1ae83671979185e65d8b0f06c232e200ac83b002a2102307c39507162c9a27fc47f0669122e72484fe88af2c441ac8b1287af0f5c245443b88762b9a21cc13d17e50fc61f88456852710e414943f197c20fc22c3c47b1a251596629814117b914ae3ad830c89d721044178ceb1085122e6528aa1161110ee626836118a110ce19a805e883f02f40c644119a1e017a1a2cadf15c6142c56d4293908210944a9417385260d140b98b0687e30fc421b841d11010fc6444842514c90f5e1eb8b0706be2c121ebc36315090f162038ca88787393c7938afc861b0c3464f436d921a04bc49e434599620d6458142eb81920baa186cb0906ba3292146c6e50d820cb4266855b1e790a26194836c84a71f5c39d84230e6108b6199811d0c3105f6397817d08e622dc3f088bc802f165c23a848f0b96076c1d38373002e0a32111c3c7004a0c5423141bf93b2273a0dbc5231eb506d62358dba8303395c20a8f79019503d62db85b507e1010e23588de804b0f1c6e184ae8027120c699400980260094004858710d10096004843b084e289c009c013004a0024429842310a100960048013084e10ec4df40138b0216843758651004a004c004859d1a3a1464607804307ae09e2021c025106a004c0128009008610cc21385810b421bac332818080870024219891d004b00242c085a10dd619442098b8904f1004e0098009004a16042d086eb1f26208c2118820804b002421d8427002616042d086eb0ca22e4446240138012009400981b70b02168437a86770dd2196c37586650ca20b240a8827704f20a240d8804301ea149456540f590e60f5c28b8c0e8087010c2d086eb0d9612f47538b5b036a1b8407a830d0c1e38c20dbc1bf17c1004e00480130866109c49e40258b3a0024012885f036e06fe2bb8120836f216420f8856804b00242ce885f0027355c004843b002500260048915001220fc01280090b02167c374865b0dd619441298278804b06dc01285810b3e1bd433b86eb0cca194400482770c2e240a0dbc5810b3e1bac328880d001209744a24025924e0026004882f036e002428b81bf12121de42d286eb0cca23cc5728f7b12320524280869108d6009448783bf1d6d06fe4888f7311e506de00481b70b4a1bac3288b91112106de28b8009036e088c6ab86ef0ef106de00485a50dd61af44888d05121500561168834801300243dc85810b3e1bac32888311722224a004c1bf092e00242ce82230a0201442dd87b90b02167c37486a70cb61bc436386eb0ca220c43c0878311ea249448d891f04ee06cc0db84bf16420d0c1a283c30029088e23e8d54837f088c30f81be856f047408d868e8447002423f85010446386415b41e18e32078475a8b30856f16042cf86eb0ca21ba434884bf164218dc13c42238012355423381bf8b022a72004c7b9001104fe2368778801316042cf86eb0ca2002409f83c510b504fe2c0859f0dd6194400481bf04f204fc41841bf8446119c0df42238a2a1de2004c5810b3e1bac35e800912462cdc7a1400984460adc42d825d00110ade29182c90a2a08142b242238592167415b841110b627ec004847f0db6088a208c5810a2a36ec23381bf0ac9002600489fa844716742268222878b2e4445d4119823210120c0cac11331002600489f2802b04bc3a0840f08220f140c0801509150d1625f852b068a13aa39bc31d07e5004e2ce8012813f10ac04f4133819e04ca399c0eb1ce50d26017834887db05b41f68122812b095404a46db9b6e1b6a0dfc5a50dd6194435e84bd037e1ec2129c10f11c6094c45f453d8ace14f22c3c43b084621fa288c51106e63b9c2c3472f88e62302153c085054d1c8619287b087a712f45ad83d30bbd1b7623986dc8c3f11bc235893e879704e46db83cb0c3d1c5e01783728df711bc37d47118afe16044ea47098b0215f44ee470794be10cc44546fb88e6235a304c8470c111bbe235846f13990c1e15a83068dcf11cc23788dc873311bc566429587320a5236fc1e312fe282a36ec46b11d51b5e23784731159197e237865e8d9b11cc44e469192d2244c48086911249190632082208d93037411246b58a223b62357c51f0a2e264a242c47509091a460f38d2c8557165c155468d85c214ec64b465f88e6225a2b2c91d1916247a0c8c5650ada15ac2ba8dd50321197605e8e9685eb0bd42dc464b88d611cc47446419c56089231bc3bf19810bc66a48c1305e11826442842b10e5181e28d8d4e8b7b11d42dc45a380ce05322c3c4af074a14422a1c6191dee12ba288c3c708ee13de24280fb08c508f6162823c849715dc1e3857083ab092c0ea445b879a0f3c1b9814f08c110e6211843b106d0f7e28b851b14710e467b583f485b726ac35c42d3887628aa0e8c1d10832109c43d4201878e0802161c7ad075a1c6a142c4710f8108062bb820083970f0408a87c307bd05f623988b2816f356c0c64017805e053a009c90b0586004c169841302fa3b64327882480270b0c4858013039604b405b85d505b616041428b250cba1c3400b8a12850b21dc3288aa683970b0c48580131d8a1ba4673843903960e44142868d08da2852142c5811531072e76286eb0cca35740a486e90cb6160416d828503961d5c240845b08ea118422f8d07077e159c2b586e119da))) (q (ReplayFast.packedGroup 6 0x10c5bb88a280870c4428b88f1180e2232009c3110b3e1bac332808d008605f4009879b08ce0b0445c417d80ee1484046800f0b3a05f410280f5857203d2021c52109c205f404683110b3e1bc436380130f36197436e864b08e61f8402140138dea19dc37986b70a2e1d6c6bf851704d6004c502417d80ee0cc4046831105e21e6c23d83110b3e1bc436386eb0cca00940a48473062226a40be88be85e301dc198808d08f600940a485170922217460388be85a7113465942c18d16348a057c2b9015d04460888427084621b2088c2d3110501de007811100ee074600b88d280ef01dc1818517100101de181811100ee003c2cb808d085e169437986f50d6e19dc00b851714b20bc446c407788de003c08880770606005c18640778ef201dc29285a50dd61ba434f81d10afe0f0468c832509c212e42ef41118b3a044406382c0861b10ac20c851714c50b0618881110b421bcc35b86eb11a60b04752830d148e145c52c8bc711b10c364688f93149d0b0618881110b42234c75281d1061a1bcc35b82c0861b234c567851711e10b0628b8acf11d6004c46541d18a2e2b3c47141118622023408885a10dea19dc16081d084d7145c4fe411180ee0444188859f0dea19dc292808d04d6138424a84b902920c341ee83991afe1b9a1eecea5085e1244523430d88de167c3748ea5085e124421a83c10bbd09ae08885b7011a09ac1868399091a1b9a186c311011a3a94217848d148d09ae188846f064a167c375869f0cca3a941ee8d19085e0efc21a868b03d5044603b852504d61384148859d011a18341a880db0572112c1868110886b3ab4472426b80ee1494306843504d63a5c1a8443584521b9474b442f8a2e22fc56789f480ef167421a88d3018e10bc03b44358a4202342ba82cb0b7910be2d6899b0a2e147c595884c860736ec2bf857d11c22afc52642b781920b9a14fc56b056e3d5a057c56b098d02360578be1011902be007808d015e1c6c12986d2815f02340578be083231ad476c8cb3062a1442057c191053e02ba136c5750a423a02057c59d00a206441368501015d09b6046819108263a4c35a41918b3a0c2c046c00f04da0644046426d825a0c0c046826d03190c0e0468221860615d429085bc83d73e7c764845e8323152c38d408d8a02023209fc7030c31023609f8f95027e003c0468525058a088411480af0e360b0c1268404815f02bc2928260815f14942ba8586811b04fc007859d03d6064416e85970f5a0b0c70781c9015e10bc3d6871b031212ac0468678832306442908260832304fc2908e930dca10d207ac65b032203d221ac6b51c2e0e820f5c1eb1d2604fc2ce842f889a1ad2130c41f1a221bfc37041eb827e0c042908204827f07ac163813f0a4a352c114413f827e07ac007859d089e1484306805103e21a342cb8183011a18120f5c13f03d61494162826104410f2e15184c084c3183420f81f283d714842ce813f001e113c30681f104c207ac38d85e10ea218ec053801f067a017c44a892d061224c2130c75703d728d440f8d42827f098429081eb0aea1384261813f058a08846898f530966155209fc1eb001e138426181f1002e1d5c09f41eb83d60986163802283d7148460581eb058a098411041eb9816003c2ce81eb0d1a1c6c0f6844b011a1b4a0f5c751181607c409fc59d089628d440f8dc5120d003e0078e27001104b62ce8050804714842ba87d4801f008c00781ce8047003c0118897001204b41628501001e008c3c5859f0dd61944290857504f220a428b813f0b7a24fa096c501001e008c3c5889708e6167c4cd8db88047008c20c842f025a26fa011c00f025a1b5c28080230f5e045419488aa804707ac375859f0afa008c45841eb8d3e07ac448412d801e04b42c0859f0dd61944553869f1132307444a412d8b3a10bc0968581156503960728228801f128c28086030b421bac1e58435001d0f2e44a8f93126d003e25484a3001e0f2c32e44a98946145c49b83cb8a02180c1e585a08947003c44d890f0b0216843758f9312b50f2e37986b70945003e23d80090c4a003c004829f8a4215d423d8e80801f1404007847b102603d432d8603021615ac1f984131eb9003e2ce82b51b7e15d419984d7001e0a7c27583cb0b363cc4034400f8012167429080830826180c2cf86eb0ca219942548279001e043c275c4eb107a185c41f400f911e228c448800f113d12a63af84a9077215241dd86870ba51d7e36985548e0702442884465829e119232ec7030ef10e0e239838284c3098432e81f28eb735fc4f54757814a370406f47538af626ac6dd474188ea117a39ec421178d01de03b87788e77152402f408d811a28d43bd40779f0a01da208c411001504464968895125e20cc08889388e73228404c89048d77099474486ba8e63255c353c8071299060629181808c57248c490809f1239185628b8e98835b06b4337453f85be14fa2c6c32f0c29162e2c589d70b1227822c5c58b0b1a29a22a1c62b0ee112162a18eef090918f6353863c8b6b16d424a84e1011e1a3a38cc3a70b990a962cb8dd305491c5e38b814e839333c40e485ce83a7113476c403b8076074a377c557150d1b966e085e68dc315042aa46db884a3292365c13900d1150e76485428d4f0cac1948a5c8d232ff422f465b8a4213822f2c5e517dd) (q (ReplayFast.packedGroup 6 0x11ac5e0803d02fa31ea07ac26b01ea1de204ec4cb13563aba033c16b00ce15dc2ab859d0996027415c811b023a0fbc192810b08fe390c19c831307ae3e4449b411b823a340204ec11d038a14dc29a809c80cf155c265859d047a019c00a825d0381019e23f83f30792046c08e857705720af40eb81d90c8e342c05c8be919fa1fec3ea8067068e1ccc208423d8826042c6a141c5823a00547a281c1049207141478b6103ae122a04ec0151e8a070411e809d0195155e002800889d71c4c0b044c78372398a095c12b1a1d130e05e82e2872b141400540118c2219ec20383950022016a260cbeb125512e6255814f0e8112a65d48af7027a2f92251caf1155d125667a86fe81cb148c0724491921e04bc4a540e580f2039403f448d817a397a242c5930b5511f65bf8aab06c22e0a21ac05d00c62c12217ce4f1e4e1732213c59705ba0f2a211c4790d210af62b382bc852731341ca8c54844b3b0c6e4822480ef24e44b589530e720a4c03b44039ea20d5479389b085070a0c5068d2e85371b2432040678536019a1eec41d18e90f567278ee106a60c7422e43998b261c720d1c3c70aee2d9c0d1429f89ae0a7a0e3c1c71d522d8a1a8c99d022a22a20d2c51d03490cc679e855b1e910cbe2858c26862320e441b883d04fa20ca186c1b912050c262c985730b460a82183c32f10690c0e0dc882c854b00b413882a485e322a4087884e859f34c426042c186361a4215ec56b0ade3dd2155c46f0b1909f6195827d0ac109be28e826e852b1014112426f83722a1a033c2e700cd099e03a8718849300c43fa400583a216742658005002a09447a28269011a0b7c124852304d2181413381a10cdd00160e8859d099600541288f4504d202340c1818705d600146f34253899609460e0801484970ad403042058a36027c0d8825283a3027c0c8c1b11f15027e00a818f013e09bc10281d10496005c36e8191082616946a186eb02161af4128424b83a2146c69a826b02160c9430c41d1840a09bc0e8826f0a3608143bc8017114d081600a8205052a092c23982ab057a2b0c5ad42bd891223c214ac015040a0a54239872f117e15ec1558b5a852b146c3cd8a011b75081610282950495081628d83990f3623044fc820514210aae2398325065632cc30c8413021636ac462429589121b9a125c51b0f36092a137c015001109ae6dd85571e910946390861880e3174c03885be848b0fd41c88f0f07e5088e23b8222804b11dc01241cb847e0a5201ec4770079051e16e82aa816b11c40e540af848a051a00ac015015e02d4161871b058e11e42ac8ab90e5502d60068015015e167405a852304d23b04201808d05be1814124c5950a0d02d600a80b5015e1ca4116c1830cf102d600a80af016a020c116859504920752116c0150c0602bc23c80b5059a020c69b8149036a124c0eac1830d0d06d657485cc827f36bc37540b58106167404685cf0abe02d2098cbc10bb102d616384790d7502be0578015061e02d4161868d080902d600a80af07560c3c2ce800d016a17a409f81310a66180c55a41318b3a02d47688b6101c239140988506827f16740068015015e02d44ab889d0612001c4a041318cc207543d440b59d821b4c76082690a462d842f383b90d0e1ac2057c015001a02d4057813104a226ac2f48f731f0a2402098c015015e0b742ae40af815e02d400689ab0bd23dcc60788f2815f020c00a80af045902d6006809f13561cc2057c1310d06198204fc00d0d9a04fc44e894d0f82250200ac00d002a09ac0da809f015e02d44af897108d634d43bc8aeb021603d620986ec815f29c45b480ae813f09ac00a809f01e902be05a80ae84d7061c0dac1b5002a228c28d84730497347c6dd4205822a1f1c56341b5802a00344b340f5802a003412540af8ec2299a00ac0f5015e097400a80f5030e36d437582050af6146c0da4205927e11bc5924015815e001c07a8187001a18242bd859d12820b3c00a40f5840a02bc00680f50a3609aa07ac00701e909ae2f4879a827f0f1c3818485027d081613580af0a460b14102851b0cbe1e6a135c0af0a460b14006820501eb1ffc6e240af81ea02bc7b9890684a71bbc6dd40af81ea00341298cef015e23f2129c18719de146c750888e81eb003407a89668497297c2378a5f11161c1c59540f5801a03d42bd89ab0d9a36ea07ac18701e908b6006859d0a0d04b65e08276813f252404f895e81eb255c057c46b0ea50236163830680df1ffc0dc881e80873e6457840298a362122009c1b91201003e1638f4e801b140400985750a420034164825d0c1a0c641a8400d801e004c0968597001a1ff41a48ab9045a1a3c2da824b066218d2006c00d0c3e004c096800f0b2e09242ba85211e9e39fc02184810051010e23c806e805300342ce80c70b4a1bcc35b8779162e34cc357400d825a003c2cb80130d1a00a42098253001900a6009812d001e167404680af0b4a1bac332802301ea1a3423e8d55008600a4013826f03ba2e941668f9b0579010e19883330b2e1a342ba800d0c6a0f9402140af801e04b42cb8013011a15d42ce868d170a112c0068019005602e41a587fb015d003623e863907aa00320becf63091e18e2096c12d00270234009818e80ef0d0c5c64013801e005c009404389ae15c2009c0770026104c0c840138026) (ReplayFast.packedGroup 6 0x8421e858681ff04a4626809b01fe314a094c129069e3142094c34d0b1a013c72d409b8252314404d8c4b07de026c625804f0b1a3a5c616859b16e104a625a80aa809f2a54055812916e21634027861c826731140998c46825301240a880ab02b6061c6088587004205dc09484ad096a315462985dd0c26188c794412995ce033c02e808518a207b40e68389070e04a462641ed98a22b9c01085eb06f20f8c6278d07087507360bb80210c2217fc6bc822b05ae09fc1718c488353315c1198c468253341c62740db8b1a0df472d8b708157036c05581cd18a5036e22380ab804202ac62880db18a606a44328129189a07b418980ab18a2036c62984991c9631520f6c0ab18a204a42ab8c4c835316341b2836b18962b9c02b8cfc8253036c62980ab18a203fe1af80ff125d047e1c584991cd503fe200858681b702ac62883ef0167312c04dc37d013502ae2c680ab1ae20e82055c58d12f1026e0508b7080773e1c21f403786c610046ff83e2804316d457385e10b1a008462884b5031a054401d8b710b6a2b9c01b80cf004231442a4855318ae311c11980ab013617f4326825b05da367a055c1f503f207fc6228e3d1845028e091811f01fe0fca01dc03b02de05c40108c51152a390a01dc02118a2163403c8ae7031a12d46298565028607b45d14021804200ec03c8ae6807700ec0d480210b1a06342588c531cb615f201dc1a90042036c573820b0b1a06a40c581ef015602cc1768a950042036c0948c4d03ea028c10d8219188e095c01d41ef8352008406d8ae703de082e6a280a71746006c09e85de83df2a542c680210352036c57380d705da04a4626838900c6086c0518c230422086410541a9804216340b48ba303de2b9c09e8bdd0352064c0b88dd30276041421382c084530bb457380d7010e2a541148e671d02312462382311f8d08a6029858d0e16308c7468efb0422082e6238edf188906a60108169174607bc5738497007204a41d7843b189a035c1c481a883df01e40104129804201e409441ed809e3452094cae70aae008454a80a1174604f41538bdc807f16340404021807e1564625858d004215940408ae6804315646258021007e2f742c68a95009a2b9c09e8ba3015e3124094818b0c6605ac0b68c1103da16e2094c559189600fc5ee804d15ce04f45d183ef00ae07bc0c3812883df008401f8bdd152a16342ac8c4b009a2b9c09e8ba3015e31240c6815b18e230440f6c2bb188a090410581ee807f00842ac8c4b16e2034c2c68a951baa04ec6e9831b174600b40138c11007e0e340a9834d189a018c2768ae70286314c11a844d095631541bc817b189e08a4151829d189208fc12081ec85470a8c2e68d6c846b374c017801b0276169c16783710e9a135c11a833a89db374c00d85be869b2dc4123cd070ab908a612383a71cc900862ac8c4b0b1a020457385e10b1a15646258081075e2a540108bdd045210ec153c31302060d4c12fc13b057a13b2114c25f02a22dc42c68559189602045738037188e08a46118e0d1b961922114c5591896160462783151be1008612f858d0ab2312c0408ae7027a2e8c0ad816b182205dc1f78b71075e008421d822906690086573805d188e021401084f918ae3b946114229988e2dc426f84db184608a436a425f8b1a1564625808115ce097c629856502862e8c07c8f6084bf163470b8c5507161564625808115ce01746238b71010a0ebc12f843b0042315c119850f069a0a9c0fa8c2309be32fa287c17b0a1d097e01b80d30c9222542f985f50c9a1a6c31f84970132063c176825e8bc3314c2b281431baa2e8a2efcdd317b90e361c6838b18ae19d462a45bf8b1a33f22dbc07916e116d62c6807e8b470dd4628423f857631120f6c08503da3d4c0fa8c57013608fc2fb41038206374a2cdc379062a313a2ccc37d1895163605e80bf080a2dc42cc858d189d16660758c51017a02fc20285808b1b03ac62880bf06fa2f6462545879baa2f72287c17f0a1d00ee573803b184516061bc8b708afb050c5d1455d86f2313a2acc37d16e1155e6838c4b06ea313a28cc4591821143e608831b17b914360dc8af4850b1bac142800c893f225c087883489171a34161866f03920684202830e878b32dc1e28bfa886710cc005423d8a0208f43578db888fb3df4461810f10c111a623a84b688af01a4420442d803a39c2208c0891cc10f2665084e718950d1e61b8c8103fe2e1a191c18301950c865de8964861b06c400642b588d2044c216849e851f36040b041e78a32079c2878278850b06c4790427582d60b2a135c5170a1909860b98301060a16f413042638ce635fa11ec5a11b6a15f452141d98736069a0ebc2b512721ce423e41c581e21c520becb5705022dc208ec5d91081046e49482d112e503d633080930a4215d408d8031005e0c54191832109c203d428283a51cfe11442478d13082a04743468f331749047613a85710b8e1c1207ac52109c204740dd811b064200bc55685d30a923d4c2a5877d01ea036c7b68fb081eb148428281c50562002407a817d02e61c020e2c2c5053505f628280f508ae24e444a892f00120a14003892c8237046c1b9411d9aa239fc08dcc1f074e174a07ac5011dc100f62ab85990079027602c805304c5019e1248338807b097426589ab00ce0274265830d01ea)))) (q (q (ReplayFast.packedGroup 6 0x8c26f8da90a020854409821309b2141424783d51966014402f85d5047a018a011c505004501d625984ad0772116c3a0402380ea008c074807b0316008c2ba80af00a2123c2e9407b8a96008a03ac2210047008c03d800d00e901ee2908575060216f203ac023030e14044b5852100e201d42aa84b30c4a037c4b78973120a14a41a340758a02008c4b581870a4e01d412683ab12de22844208905097e043c0f340758046140403880750cfa148402d8541075a1fb40c381da80eb0304061854080e3062403886d30a7614e439487f3084d01c629085750aaa01c42598e668047148403a8555096a12b46d3800d00f6008c02882c904ea0ae42e685970276115a03dc52100ea179c0c54075801a140403985390a7601d43cf818480eb14840c583bb01ba0ae403a84e110321bda03ac50100e614e45ec818b0776016c24784f10742112a039c52100a21b940c54063932a233404c8a1d0a42180400d802f1c5e0d2a02dc4b1094e11a202bc03d013d013e4b58953068624e2023c8f30372244201fcc7b12cd00e6181883a806f23542d282cd0a5a1bca010c2690a460b1416185970d1a122c14a4011808e314401b80391a1e007c0108c4b0022313c2c68a9506f600fc5b840478022313c010840c8073008462580370022313c1ce85a2804300dc1898d0f067a354c54a80b30042040c12f4021806e0ea462a85b515ce0d3c62880d718ae0e14271805d0022313c045802117ba05fc0238039188e08cc0e58c7718e631242dd827f05d5011e2da8ae701ae315c0088c4f011631143a28239041e31aa01ccc57006e0ea462a85b515ce035c271805d0022313c045858d0072072c624403981920bf473a82ff040e08243e48224806f163401c818d006e2a5409d82bd00220c6c7cf4039806e013c5d1802102a2011c573803900b6374c059831b020a04ec6088057095612d462a8c51087605ec06b813680af163402b819280b7314c01b804f152a04ec15e8485198e0c2a02bc4270845011e03d8037809e2e8c5ee80f10022313c626838f0042163402d8c51006e312c1bd8b71008e1d2404d803b18a9011e0238cf6806f2f7402d8c51189a01cc01b8b70807712b46b8403780c600446278021007600dc629403b819e013c5d180f10022313c1c7808b0042163425a8d7100ae31540bf803b1b0901ce5ee805b18a22a54723839280b70044627837906ea2dc4625805305f20ba40b88c1100b6035c031c04d15cd016e0bb83af009e2e8c0088c4f189a0e3c031808b00420134573843b007201cc11481cd0bd500fe3a38e451af608343ea403b8aa615240d4401180760764628803f0042020462580ab15ce3dfc2f780d700ba00445b8803b0b1a016c5ee8dd3063604ec00d8c11010e034c0bd817918aa31241d2807505c2384a069c3890126163433f822b01960e9c62b8411046631147958c4680b70e2405980210102312c0558ae71efe17ac30885ef01ae01742c6805b18aa116403a8c110456021c0bb867e8167013c5d180ef01e2177a055c0110b6d026e02d84070c361a1472a408181022dc4008c01103b200ea040c0530b1a35ec7468315066e355c16a403b809e02045b8803b008e02ac04d8c4a815702ac0a880b31822036c62a817b009e2e8c0798c53004238c43058621029502ae0408b710076011c2c68d7a8077036c62a808116e2314c1b78a9515ce02ac06980d518a2311c6838215189a0d8c01d817102de154201dc3fd009e2e8c0108393013e312c1ec803b01cd036e06d801f183d036e7648c4b08aa013c5d180b3182203cc0408b7118a600842c68a951af60544718860b0c4205c41a48d23029605dc0bc8bdd18920a5c09c40d395ce035c05540b38b1a02045b880b31af6006c0a740b3810205745b8408198a6024c01085b515ce341c626836307c602042da836f0166116462a40b395ce033c055cc53189e013c5d18ae700720084055811f18a102ae2c6839b077a2b9c0558c53009e2e8c01c802118960da403985eb0cf6039c01f40ab95ce02ac61180210b1a154c2a48c4718ae03541198d730be61934317825916e207d474640ab809e163402c84df077202ac19a8f9d1c76065c0d383f481570ef423d833481370c54204403f9a0e3132008cc510b3200fc628802115ce02ac1f185eb0bea0de434d8c4f0126341c626801118aa1164040c09b182100460698389076e00840088bdd1ba6040404040ab98a2091c21d409b809e2e8c0a980f30bd617b431085f90296013c5d181530b1a05ec0bc8c5518920e942a38545026502061be8c4b009e2e8c60881530042163424b83b301022b9c36c81f5009e16346e98f55031a006c23c8c0c80af16347228d7119d1013e02780571896036c0598c4d073a343c0598c4d00ae026c02780ab063a3ba427d40db81b63142059c0571896026c62980ab092e00841ad80b307a237545ee8401087a1aac33d861100223a0c07b8c550a32313a059c0b318a20cfc0558dd517ba03e4256829281f3013c04d8c5300ae312c1ad80ab092e00842008e550d0213d435680f70882304404f80fb0c4d02ce059805781fe31440948c4d0136314c6a68ae706c6026c07f8c511a9a2b9c027839316e204a4626805718a600841f185eb0be2184435681ed07a2049c07c80fb17ba304420080f683db026c62980ab092e) (q (ReplayFast.packedGroup 6 0x3c42c88cff0a46018413486ff18f103e6078825d1a2103c62d5856701e211ec0c38505048903c607880f58ae6016c72e40f19b7e061c09180290b2234f409d80e300d200044138099109500a60798029127a14142d5810b0ace34f407840298b56042c2b38d3d01ea0fd41fb84670a0a3bbc02686cb005103d607a815101ef03cc24f40f581ea03cc0858ed9112d03d607985ab0216159c69e8187198e24fc41a836d08420ffa079c113008903c61fb8eef009a04e4034804481d3073c5f0801708263b640858dc50221039e5f6813d15fd03960ad812281bf05cc05240db878605ca06cc5230381035e20e837681a712ec13740c198060dca056c521001d028e05183fa8157044c24f4057888611ec1e380570996091477183c7088632cc0ad80c080af015c771810b08860114011894d01560aa469e8910815729ac4914057802e11cc45180570046259a02bc47b1dba110c65983251dc6042c00b8cd5120d0116022802901b220ec23588390a06034c41e4045805201142378834808b036441d80290b5a210402b80451079015e0558835108200a42d680d910763abc0d88056815711bc014c0ab005220d406f8841083220da014c0d91076037c420802910820364102883a815720dc06c883b0a3602ac41a8307066102ae05580e50ae6036c08580d91076039c41e80d7198e159c2b7825d015a00e40e08bc50149039e28180e4815702ac072c84101b220ec28d85690362027c01c825d106a0c1c60440df81b220ec281883d01bb085c05240ab81b220ec05585031079036e06c807510750366011850507e2210406c8841061a047206cc57f106d035e2218310815720dc05580d71071034e265846708de11cc41a881d078e110c11b8cb302160c9476e882d00721edc06940ab903a11cc10b80aa81af09f405240d58ac614f2069c51d098d033e28f8382807703ac01d40cd8c06162a060c47503d502ee16481808167043c2368154815f14144a040a5925e02ac4198097125a187c5854097925e02ac49888330842025c052847f015e246c16380b3127638d4289846b152d02ce057891b012e3e5400540af815624c423580a5125e20cc05589310ce2242c2c9828f1276002c04b8d5711ee108416c8508815702ac49d8023001502ae04b80a5030e20cc48d8a6b0216044c771892c812f20cc04b8895123602bc272893a812f225404b80ab1259025e04b80af127622540528443106624c4497810f0e7a3d7c3594097816624c40528d3d121622544198b910c9e198c32a86c10046140c499893509762c841df80bb012e23dc26383251dd2042204bc0af1276025c1d581e51ec902ee01183de8167029469e81ae812f025c057c3950149025e04b8895014a24ec057890b055a20cc272891a815f02bc0118931017624ba057c92f112a02bc0608935036209dc327893309762c841df8249125a02ec05989311dd22d9c19c40c18a06029205dc895033620ca057c895015711c44198b0b125d025e0528395127602bc0558096815f02941ca893b03622254496892f015e0e644198931021e1cf477686b2815f0294496892f0a0624d40578933112a06c448580b304ee12ec32a86c109a20c9465940b3925a02944198443033624c2057c505014902ae44a83d1014a06c42c985050b56104c08480cc812f16ec05280ab059a025c48d80611c8102ae44a81b1022a09ec32c80a50a0624d4497823b078224c409a80231265029605581b1126e145c49c80a50ad102ae49b8517127200340058933127612f42bd8db516b61bac374832519b60422052cf8b126611ac0118930813728cc524828f13d9020629481fc80f736a407240758a3634d2039c6991ece39ea00bc41700e63d8c2478697002d01ce039848f00ea163c05d407580e60024247847512d601ec04d85cb0102159c2af845d1d6e3b8426182e30192093c0c580750566057c0088e4309ce2f646518b7f06fa326204dc07b00e63772040c0730012123c23a85cb0ace157c22e8eb71dc23bfc77e84c31e4a0b8c06482b3031601d409083c503d2268203dcf63091e11d42e885d30ace14e429d845d1d6e061438b407582ba0462039cf63091e01cc3418189179e032a039c0bf019201cc24787ad08ea061c0ed80a507360e8c6018267096e159c25c801b1a0238bc04f81d680e7123c23a82c5044e01cc0c3807508ba01ec1d3814f0ba600b400d82e905fa37f437c821e80f7061c23a848f00e601d438b845c80eb0f3c0a74073891e11d475b807188c206d41e685e28053097401483031d5d018e28280508047008c02dc4b300b5008e280806304da204c18080710a42018c13680231b52061c3128d51157615d4717814f10260c0428284df0a0201cc1ab81db004a01d4130830b0956067c23e8bb880e7018c0118189030e38ac312852104da354455d88130602137c1dc86f680c715d42908063004636a40398cfb0a9212b425a84df0a0a06c4165805102d6036415c8e2f0b9a374c2bc830b00d20472039c5750242018c1dd818a80c71404282806300e61414011807b0aea148403185550a76086c09080810572008c26f86f6810303d400b82e280f7008c29080630aaa137c282857500f614e42dc8e7f1c3e0ae437b407b80c61404282807280c7008c282854b1026084c73a80630ba6014458a40638956) (ReplayFast.packedGroup 6 0x6f40d8850100461494019810f05a6111404d805f0aa6373424684fd03e63db40ed405f8836362c02f409b818e24bc04d8d411521043e1a98e4f005e1192080c1b114a102062c18080815b2014494400d8a0a1404011800d015a008c020818e815b0b243fe804e80831df4292804104d2008c688841f0dfe15542808540808302b40208505049501063be800705be0b140208dfd1aea1832066c00d0a0202b40d8859d019a3672056c02100d1025e14280fa80d31414056868d0a02040404b8f331c5e051c034410380be0292080c5210ada04042cb8501085e025c26f80a50b2e1cec295828b0b9d02b60118077089101a603b80230a0a111404b8e2f1b5201147888dd3057201a2053cd4101f5025e03b80230a0a1404006804f8c3e02944a389531666013c1444077814e068c2908077012e141401184e10ad630040c740978a0a140431b8023001a25ac0068325012e254c482895d08d63374344897c814f14842ca80770806165c004858f0ace008c5e48aef08ee118c1d08eff090217240f082b112ba013c5f98edb139202b42358c5c80ef01dc282802303a501de08185010a0a18dc0068d530a4214bc19980a707de01da081c5210a5e11dc1e3861909ee2b6428841019b52013427040fb81d2169207cc1c1013d03d6214828c8007000c2ed40e78006175a059c0031ac502c60118506815b276c4eb841d139102a62d48172812b000478a4089855a0b74044408b88860002044c58f054a0a0c1e540878f7602540fd8c2a810b124c132406d8c3e15a2001c0031d961bac2d0857f0f11000e00180851d9a01b43ae81130e3d01b6001808900da02143b98ecd02163ae433280170ece02a42c78ed9082611ac2844085811202a40458085010e02c440740879d9a005c087873e810b022c0438085015a005c073893e815b0224043808501ce1fc2036c003015a021c059806c811303d400180fb011203e43b1866d09d50226043808902ae18a43318ed281f7000c056808701671d5475c866b0c5a02cc39640f58152000c0568087010a03d43aa87cd1d7219ac31683f90f963b8c085847302b103d6043808905a23b4c33386bf0152000c07d876700461dac28180f50eb103ee329804481f3000c056808701123b4c3aa40a980061dbc07c880b01172a0c0ab40038f3a02b43c18003010e02243d08ed30cca098a001c0a9011602ac043808901f60e5c001807915aa02240438c190a063b8460a80ff86c2029207dc58f039102a62c780ab0392022c05484591806163c2b9808501121e4461e82e316e60a2c5788372815315cc0b28167015216e2045c0ab0b1e021c045808901f6072460b40fb815605742c7808b010a02240e48b7481eb15843ca40b19d9a042c77140ad815a061c05680fb01ea02c407f82c5020103fe04380850e9e1c9c07f87aa820315cc05485bc81ff150c1fc40f5815a03ec00084430e6a1d740878ecc8163000422180b101ea008c3f440f5810e02240dc87e2816303d405881870e3d03ee05680f981f220547538ebb0da103e6011881081eb021c04280e795060fe2056c087010a1e340568eb90cd219ac349862d01ce1dbc23683f902b202a43f7810b0c3203d42bb84771a261eca07ac3250116033a073ceb90cd21b3c07388111d4e2052073c2c70aea039a056c0ad01ea1d2c043808501123ae4334866b0c8618b418f80b30a0a1d0a07ac573058e039e0548f4e815b02a42b9800f015a1d3c1628f6f0eba1c7c058c80d03563ae2056c087015a11dc53e8727150602ca056c46d010e02145ce810f022a1cd2055c4791db901b63e880170f99019e5d58be7027a2be202cc06d014901062918269053500d602c84df00cd000602080010122144401a40419db200d607a8d3d000200d402080450cbe1a743528659015609e2020c045112e0db40584035808a00a407a400181ea01140008029884a0292000c0010ae602b2000c029058e011407a8d3d0ae60bb417d83050276060c0c3872501f20104000830f02e23b72000c1f502a215cc6d480fb01ce00d4558813d000205b476e40e79b52039c5d78c8302b63a5460d81a10576319201ac035045608bc118872318b100d637e8035028901060fa815117fe2fb4118804117b636a456880fb1f422d7207dc21d063101061188151008a01045ae807902d2057418c821117a20aec25440f98276054402281c101f22f6c5ff8bed046201045ae817102d23a341fd8109180903e64d5812f092211ac54b89190cf234ba07ac04501ea24f4497846f02260ca42188b2281eb03d423f89511dba378447d84cf129903d64978505129a140c4a780451132043c13c86550d82158206cc4dd01b103c6026804907f502de2828334805302dc01485ab0ace1644052804501e210c42128437127a3ba44a540f1977201242958f510ff102de28280f9126616446a98d3d19fe03c407f80f500c203ec27f80b681ff25340e083430db600e461840fb858a3e5a07cc0f109760c9401482790caa1b0426684d10362132c2c8804d014a354c1eb89ab058a3e5c18784ff072503c628285ab0ace03c407c80ff0052164407d81a512c103fe23383f30c3d03ee07885ab0af2164467f895912da24044a782c509063e5c03080a508ce0b341ee40f98b2203e44808505064a00a42c88cd512c103e6282833501f2))) (q (q (ReplayFast.packedGroup 6 0x2bea01bc505001e3e9c50489810a3a026c66640218016008400780690a0e005c044818e805700040c740218016008400b818e804b00540028025026900665e08568801700642c78095003200ac69780170016130c0c9402b803200dc2c78505001e00ac1e3847708c604440af812a806f163c01b80c08057005c2234025837209dc32a864f0d9e198c0394019801e00640068077002e013a00cc0050a3600640b5802b0082025c274809e8033001428d800f15f605b2007c66100320b742ca87c9004a0e7c094800e804b140c01285330a0205ac00280151e861b1432c86c30d2a16540e481c102c2029400b812d065611ac1d98381065e310a007c0250b2a198400c81c90a0614cc280801502d607047c7853f05ba1f2400b80650a9a003c01d81190102049c619403b814a11dc228833502ca11140218344804b00642818040803314cc00c8501004a148c281802b0aaa1f2400b8d7101c200141cf8595002a2a2c0d8821f023e36f406a402b802e187c12e8156804b377c281816b03821f2400b803b0a0605a461a401984aa1f2405280190a02021424984150a060584002816b0cc20b3400b8015065616c43628677097a37ac177846b02a90066061801701720ef40158d0f0a02023c01280190a0633f42228432807b003401e40c787660292041c523050d0106020805b8a46016c06d4041800e02940208005089e031c09881590246020c04640d781ae0292002c00512c904c60028130809f0014027416f800a0d420b6c00512d505ae00283208237001408d4169800a2cca0b3c00505e10596002863c82c300142d94159800a13ba0abc00511d905560028a0682a70014450414f800a22a20a6c00512b9052e0028972828f00143cf413f800a267209cc005134d04de0028984826b00143da4133800a268208ec00512a5042e0028904813f00144944097800a245a046c005128d00f60028614802b25bc002c097007a02340028967013e25042158c4103620054762408d807a025c04f808d0d4e09744d540158dd2339c04f8015129a0584491409f811a00f404f80970216248c01e80170912259a085c187013f00f404b8956807b064401e809f01f70b2408e403d84a6074409980fb0dd2042c01e8f73026a04dc28a83b5136d04de01e813302163dcc35c80fb0dd204d432886bd091209e44db899f07b61ec209ac1e3130e260c48e86b90af60f4a01ec03d0266194435e84cb13563dcc09a8325104a186209ac7b1135d042e099865109961674303810b04f104ce37580fa8217005c0858135000a03ec30c86eb064a1af4328866504ee04dc4d18a6f1ef60524099413783721ec44d2413594e6269c26789648267088c30c413182a214c408ec523023904be26b80a8808730e41b18c3a806f00dc021412b806e349a094c0370255049e01b84a2824300dc0a6400f806e003a08fc0370359047601b8f4e823300dc17a4115806e18c2088c0370949043e01b8298820300dc18b40fd806e3c7a07cc0371add03a601b80fc81b700dc68940cd806e3a02056c0371c8502a601b8570814f0d4c6a9873681370cac0524087865a0292041c32d066a2efa038c2ad084e01c404440379f1a00dc2ba8577066a042454d40378ae615dc185403388de316a004c5a9185d001600b800501f61bac30f8b24800b0014004800d00d1001607d86eb0066005c30f8087000a03a47564005800a005c041893f123a03a401b4087951e23ba019c0090066003404d403381360b240db8005002e148c3468083010e02ec05f80330c0a0b3412a80e905e618aa04dc0170c3e03ec375806905b5023604f80878362029a041c0170106165c004c0050011020e2c78595009d02062b781071f32370a005c5050102140c0008e4f0076002c6df80a90b1e00042b98e3b066a3bbc1f280890991020628180810a0a1e4417d8dbf15fa152406d800a81031e4400082f715fa15cc282833507d6349a038c4f30e35017e3dd808703ee2de2019c5d1075a173a002c0cd006601c402f8007000a171c100809e800b033400b871b000a2a0402f80cd0e3600143888007002e04c4066871b000a01c400b88e70066033438d80050e22167c37986b700be2ae4042848109360ebc779855480bf01c40668017013e06c402f8021000a1c4430485d880e3060c03882c7172600cc249859d0d0e032c346808c80e30b1c5c980850065017e066825080671eb400280cd002e00cc0a484af00be187c04f81b11f12277c45781bf153e273a019c033019a1eb4002801700e2157c2bc80e90106027c47381b101023a92041c4791cb901c63d68005019a005c2e885cd059a01c429c87a503a901c604f88e700e206c4040cf890a2e277a038c5af0cda0afa019c033019a1eb400280830f921c24116803300be05242e980e9059a04fc2cf405f88f201c422f4033819a03e2006c00d0362029c3be800d00460104282805f004614144768041001a06c42b480810066145c53940818a2e283a019c505001a06c413b86570d6e00cc26f802311da3c8c1668aad090212742098cb3018d017e47681b1015a17144f14033804601042828063001a06c4280805f00660dbc080896b11da09dc32a86590ca21b3c2d786730102145c53d408184d635fc507405f94a225ac40d881701021f3a019c0630a0a010400684df0376) (ReplayFast.packedGroup 6 0x46008802b006e0a040be837d00b500f601e8b00806f323c0328c90802f36fc00b402f80c62c0200bc02f002e0092017c4b50055005e01b802b008a005c0308b010bca013c0178c8e806f005c01a402b806e36fc00c8059006a00aa01bc053006d010602082a080570184015400180020ada02bc0010e1d001602b800480c30004260405f8732001202ec3090009016e5f8800480b333fc00240558002367a029c5930009014600089228087000448e404180020b9a01fc001031d00e62d48004806f16ac002403580020b92019c015078e01dc76c4029800a000401681dd05ce34c2006c003001900960228dbf004a01ac03980291a0e01bc017c125038600142d384d701d100a600280251b7e01ac03983ed0052110c25580e508c100a600080251b7e01ac03983ed088e063c1f3802782b6118a012c001000a36fc583805900ba0c6c6ea8dd302762edc0168027005e03bc08282730b26050c0548caf004a110c0c78cf50e1e06740a8847f1a1e101463f8bdf19462e0c164829f038e03f461a806d18da383447d81990bf601a40734025888e12ac258845e801b003c4b380450a3600944a48955005200344af846b018e0ec2006c005088611ec078895501361e8c281896d004600dc6628035187e31ec12e800c804b146c0194023802a029a010c001055d002e000891d0006252407b8a6a801302bc0024001800a00042d48005004200040058009088d002e010803902460064011800b156e2edc0128d531ea22ecc0278bb6804701346d3807f1a022ecc5db80bf003e01941ab8bb48017001400080230072008425a861f075e104c2828503001600fc02083b109061284359869f008634643e280871139010e47c851d12810106021889a804700141628021000212d430f80030072104c281826900c215241668f510082001429185030a0a008c14d81091e760f2464c403f800600e401f88a2808700140008413004224fc5e080b4807f00140008413004200fc05a8948807300140108001030e111a012cab701fe2ed2010c005000216a4012804300420be2012c039000a010c16285050a4609a4012808280730014021800100720fac05680050072022c0758f54807301440028043000201342818d53086a14140e0800307d60fbc1f2802101160bb42d380f902763844008803900a603440228085177602040338bc1007e183c2438aab045e07fc05940538a9e0332028c0050a06010c00080710b260f94010808b0a0a107c09080510ada3bbc6e84051800a38442c980a9020e12ba021cdbf0c320014010808b00023444281809106a616a437f80de804314bc2a68005000236fc2d485030042037c6838e4f07410086002847f058e38d4002800107de0f9423f82c7011616a426d854d1f2e153c0108dbf01b207c40ba807b0636017c01c80c711f901064a789591de225b201ecd531ea2323c0278c9280572c0464a8051008632446a98c8e804702dc00240198a06001200ac00508fe11ec015400f8a0a0012006c00d000a11ec04580170886140c28282451c763bbc2b3856f032e040404a80531ba6090c06289b903150036002847b08860fec0518ee9020610b46ea80a100aa159c28180950aa6090c10f8dfd0189001e047805a800b001400380030235001e001814b023a00640038005013d001e2c28d810b86120425781491b6500160068019000e05ac00a84c50009003628080410a0e003c0018023001a042c0a5811d029a05a428f80d680330234079803d0c3e006469a403d8046001401e8015008205ac0048194807b0234001814b013e00641bf8e50803300f428f8161003205bc0118139027e2c6c099408595ba2f5409e8b9e8073070403580391869020607f8439176901ee16a815d08c5018e6478063192101de5c783f280e72fd4657814100922c1a037cc9d160e018c651405b8126118a004c05b030e01cc0118159000201bc0e087ff02b20cd404d800880e7061c04580b10046022c02081c102d6001404d816702c201dc26a86c30d8a1a54322808b0046001404d804102c2038c00a80730132033c101850b16dd01de04585370a6a06240a380ca80e7022c020814f00460014267801480db2e0c63f81ff186901a61a080a480cb0d64052406386ba0292028c3630149013e1b380a480870da4052403b8862029201bc3430149009600e809c8043141471d40198006018a007c00300a1003623981528017253c47d80d31299000e0058003001a14144d5400b801a008412e8505066a0b24007801700f6002c1e184470205002e01282ed002e1252001c00b001a1414010800f002e000c00c893f04ba2f0409686550d82255c77a8958803302945e680448007003401080ab004a005c1e8861f001a02942c78505001e006407a8429006e0ad413f86b91a6a1b8c35486a111fe043408b81b312c21e3c4a6858907820d0c205840f1a36071419384f5000500de00b83d100d90036005800d00d20584005800d00d2003c0b68017000a12ec0b58ef5150e1b14235865902590036010825d011a0034002800f055605b2012c037004a003c0b680210076003412e80050556247201dc00b006e0094007816d026e01a400284bb0a3a1432012c0210082002c2cb868d00d20b0c0128322806f008407d800b00e21414491800b0a0a01c47d380370dbe)) (q (ReplayFast.packedGroup 4 0x2582000c0011285001600080050006006437d80ed00e90016001801912c1000e00680030b060014003804500121704759870c8013003c1688050800f0004004800380020aac001800b000e03ec66740078002010c002858303f9000e155800100062522000c017002211dc1e38001002a3b64003846308a6058c056400788ee0f1c000839107e6001c02983150c6a04bc019401588ee0f1c000876c8023000476c80190046012400a8010800b14a40078963055603744a2846b000a256a000c0390001005600783e9002a2e640138244802f00840004011800200e408140018006006c007801100be000419a8016800300641aa8353052200740878000802f00ac00d8019002e12d406f401d803200741aa40018022014c000801e8037006400d401f822a0a8200ec0110192000402e401b80360154015401b8022005c015844700a6015c00d802d006209c41a98dd101be0f94090401b83ba006c00880291ba5006e0208010802f004403f8d01017a007400d81dd1ba60102008c13b0032004400b8003006a018401e802e802f003c001802b066a0fbc022803500c21792008c017006e003c0018da7004a01e40268d01003a007c0ef807f017a02fc6ad80bb06ae00440238c3100ca30ba01bc00f00f2012c0e0807d0592051200bc017007d) (ReplayFast.packedGroup 1 0x1e00640018001008a001c0438005000600ec08980fb04f22c8c32a86570b5a1b0435183e10ab6004c26940078006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23933 : (runProg 6 (evenMask 217) (s23933,get4 s23933 0) p23933).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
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
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h20 h26 h28 h29 h30 h38 h64 h76 h79 h80 h84 h90 h93 h100 h102 h107 h109 h116 h117 h120 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s23933 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4650,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1095,(R Z5624 u107 107),Z1095,Z1095⟩,⟨Z2198,Z7265,Z2198,Z2198⟩,Z3384⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R Z4874 u76 76) u107 107),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1358,Z5978,Z1358,Z1358⟩,⟨Z2401,(R Z7696 u28 28),Z2401,Z2401⟩,Z3647⟩,⟨⟨(R u65 Z424 65),(R (R Z5068 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u80 Z1644 80),(R Z6839 u28 28),(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u120 (R u116 Z2693 116) 120),Z3876⟩,⟨⟨(R u7 Z725 7),Z5242,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u38 Z1945 38),(R Z6995 u28 28),(R u38 Z1945 38),(R u38 Z1945 38)⟩,(R u57 Z3022 57),(R (R Z4137 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4739 u76 76) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1124,(R (R Z5673 u100 100) u107 107),Z1124,Z1124⟩,⟨Z2249,Z7379,Z2249,Z2249⟩,Z3441⟩,⟨⟨(R Z295 u102 102),(R (R Z4919 u20 20) u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1388,Z6642,Z1388,Z1388⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z7747 u28 28),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3710⟩,⟨⟨(R Z488 u76 76),(R (R Z5120 u20 20) u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1703 65),Z6860,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 (R u120 Z2809 120) 126),(R Z3976 u76 76)⟩,⟨⟨(R u65 Z843 65),(R Z5283 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2013 71),Z7088,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4187 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1158 71),(R Z5700 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2267,Z7557,Z2267,Z2267⟩,Z3527⟩,⟨⟨(R u71 Z325 71),Z4990,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z6744,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R u121 Z2541 121),Z7797,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3780⟩,⟨⟨Z555,(R (R Z5151 u20 20) u84 84),Z555,Z555⟩,⟨Z1767,Z6889,Z1767,Z1767⟩,(R Z2877 u117 117),(R Z4024 u76 76)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5447 u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u57 Z2086 57),Z7153,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3233 u61 61) u64 64),Z4342⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4839 u76 76) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1210,(R Z5785 u117 117),Z1210,Z1210⟩,⟨(R (R u109 Z2345 109) u125 125),Z7623,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3579⟩,⟨⟨(R u71 Z364 71),(R Z5024 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1597,Z6802,Z1597,Z1597⟩,Z2611,Z3835⟩,⟨⟨(R u80 Z682 80),(R (R Z5178 u20 20) u84 84),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1825,Z6946,Z1825,Z1825⟩,(R u121 Z2951 121),(R Z4086 u107 107)⟩,⟨⟨(R Z968 u84 84),Z5501,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z2160 u58 58),Z7222,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3328,(R Z4510 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4666,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1105,Z5638,Z1105,Z1105⟩,⟨Z2208,Z7274,Z2208,Z2208⟩,Z3390⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4887 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1365 u25 25) u28 28),Z6014,(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨(R Z2423 u45 45),Z7713,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3654⟩,⟨⟨(R u65 Z431 65),(R (R Z5089 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1659,(R Z6844 u28 28),Z1659,Z1659⟩,Z2729,Z3880⟩,⟨⟨(R u80 Z804 80),(R Z5248 u100 100),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u7 Z1984 7),Z7009,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3032 57),(R (R (R Z4155 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4747 u76 76) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1128,(R (R Z5678 u100 100) u107 107),Z1128,Z1128⟩,⟨Z2253,Z7508,Z2253,Z2253⟩,Z3451⟩,⟨⟨(R u7 Z302 7),Z4935,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1392,Z6719,Z1392,Z1392⟩,⟨Z2485,(R Z7753 u28 28),Z2485,Z2485⟩,Z3718⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5125 u20 20) u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u38 Z1723 38),Z6865,(R u38 Z1723 38),(R u38 Z1723 38)⟩,Z2836,(R Z3984 u76 76)⟩,⟨⟨(R u65 Z851 65),Z5297,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2021 71),Z7114,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u116 Z3117 116),(R Z4218 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4778 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1167 71),(R Z5707 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z7588 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3546⟩,⟨⟨(R u71 Z332 71),(R Z4996 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u126 Z1546 126),(R Z6754 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2556 u117 117),Z7802,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3801⟩,⟨⟨Z599,(R (R Z5156 u20 20) u84 84),Z599,Z599⟩,⟨Z1788,Z6893,Z1788,Z1788⟩,(R u120 (R u116 Z2910 116) 120),(R Z4048 u76 76)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5452 u100 100),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z2117 121),Z7163,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3256,Z4364⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4845 u76 76) u100 100) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u120 Z1223 120),(R Z5809 u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u62 Z2360 62),(R Z7644 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3594⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z5037,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1604 u79 79),Z6810,(R Z1604 u79 79),(R Z1604 u79 79)⟩,Z2633,Z3858⟩,⟨⟨(R u80 Z689 80),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1833,Z6953,Z1833,Z1833⟩,(R u121 Z2957 121),Z4096⟩,⟨⟨Z1046,(R Z5592 u100 100),Z1046,Z1046⟩,⟨Z2171,Z7241,Z2171,Z2171⟩,Z3341,Z4567⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4687,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1112,(R Z5649 u117 117),Z1112,Z1112⟩,⟨Z2214,(R Z7322 u28 28),Z2214,Z2214⟩,Z3422⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4906 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1373,Z6206,Z1373,Z1373⟩,⟨Z2435,(R Z7734 u28 28),Z2435,Z2435⟩,Z3670⟩,⟨⟨Z453,(R (R Z5096 u20 20) u84 84),Z453,Z453⟩,⟨(R u1 Z1672 1),Z6849,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2744 u61 61),Z3885⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R Z5253 u100 100),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨(R u7 Z1992 7),Z7037,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3046 121),(R (R Z4167 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1137 7),(R (R Z5689 u100 100) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2257,(R Z7524 u28 28),Z2257,Z2257⟩,Z3500⟩,⟨⟨(R u7 Z310 7),Z4961,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6727,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u80 Z2493 80),(R Z7760 u28 28),(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3757⟩,⟨⟨Z514,(R (R (R Z5131 u20 20) u84 84) u100 100),Z514,Z514⟩,⟨Z1746,Z6875,Z1746,Z1746⟩,(R Z2850 u56 56),(R (R Z4004 u76 76) u100 100)⟩,⟨⟨Z864,Z5305,Z864,Z864⟩,⟨Z2035,(R Z7128 u28 28),Z2035,Z2035⟩,(R u126 Z3204 126),(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4801 u76 76) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1174 71),(R Z5759 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u109 Z2323 109),(R Z7592 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3564⟩,⟨⟨(R u7 Z337 7),(R Z5012 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u29 Z1557 29),Z6760,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7818,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3809⟩,⟨⟨Z652,(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),Z652,Z652⟩,⟨(R Z1814 u100 100),Z6897,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u120 Z2920 120),Z4056⟩,⟨⟨(R Z942 u20 20),Z5468,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2136,Z7184,Z2136,Z2136⟩,(R (R Z3260 u125 125) u128 128),Z4467⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4861 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u121 Z1276 121),Z5842,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2367 62),Z7656,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3614⟩,⟨⟨(R u1 Z389 1),(R Z5053 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6815,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R u116 Z2645 116),Z3862⟩,⟨⟨(R u80 Z693 80),(R (R (R Z5189 u20 20) u84 84) u117 117),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R Z1897 u45 45),(R Z6961 u28 28),(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R (R u121 Z2964 121) u125 125),Z4116⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5608 u107 107),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2180,(R Z7249 u28 28),Z2180,Z2180⟩,Z3355,Z4587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4720 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1118,(R Z5667 u100 100),Z1118,Z1118⟩,⟨Z2245,Z7338,Z2245,Z2245⟩,Z3428⟩,⟨⟨(R u38 Z267 38),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1381,Z6602,Z1381,Z1381⟩,⟨Z2459,(R Z7741 u28 28),Z2459,Z2459⟩,Z3691⟩,⟨⟨Z462,(R (R Z5101 u20 20) u84 84),Z462,Z462⟩,⟨(R u65 Z1695 65),Z6856,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u62 Z2781 62),Z3915⟩,⟨⟨(R u1 Z817 1),(R Z5268 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1997 7),Z7046,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3059 121),(R (R (R Z4176 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1145 7),(R (R Z5694 u100 100) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2261,Z7539,Z2261,Z2261⟩,Z3506⟩,⟨⟨(R u71 Z318 71),Z4984,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6739,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2507,Z7769,Z2507,Z2507⟩,Z3763⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z5136 u20 20) u84 84) u100 100),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6884,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u120 Z2859 120),(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u26 Z882 26),Z5312,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u120 Z2064 120),(R Z7133 u28 28),(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4831 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5770 u117 117),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u109 Z2336 109),Z7601,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3570⟩,⟨⟨(R u7 Z344 7),(R Z5017 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u29 Z1565 29),Z6775,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u116 Z2590 116),Z7827,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3824⟩,⟨⟨(R Z677 u30 30),(R (R Z5173 u20 20) u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1819,Z6910,Z1819,Z1819⟩,(R u57 Z2940 57),(R Z4075 u100 100)⟩,⟨⟨Z961,Z5488,Z961,Z961⟩,⟨Z2151,Z7210,Z2151,Z2151⟩,Z3322,(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4866 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z5868,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7684,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3620⟩,⟨⟨(R u65 Z415 65),(R (R Z5063 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1637,(R Z6829 u28 28),Z1637,Z1637⟩,(R u116 Z2649 116),Z3868⟩,⟨⟨(R u7 Z719 7),Z5237,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u38 Z1928 38),(R Z6982 u28 28),(R u38 Z1928 38),(R u38 Z1928 38)⟩,Z3018,(R (R Z4123 u20 20) u84 84)⟩,⟨⟨Z1079,Z5616,Z1079,Z1079⟩,⟨Z2187,(R Z7254 u28 28),Z2187,Z2187⟩,Z3373,(R Z4602 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4654,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1101 u30 30),Z5633,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2200,Z7267,Z2200,Z2200⟩,Z3385⟩,⟨⟨Z194,(R (R Z4875 u76 76) u107 107),Z194,Z194⟩,⟨Z1361,(R Z5990 u28 28),Z1361,Z1361⟩,⟨Z2407,Z7701,Z2407,Z2407⟩,Z3649⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u80 Z1646 80),(R Z6840 u28 28),(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R u120 (R u116 Z2697 116) 120),Z3877⟩,⟨⟨(R u80 Z798 80),(R Z5243 u117 117),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u38 Z1949 38),(R Z6996 u28 28),(R u38 Z1949 38),(R u38 Z1949 38)⟩,(R u57 Z3029 57),(R (R Z4139 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4742 u76 76) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1125,(R (R Z5674 u100 100) u107 107),Z1125,Z1125⟩,⟨Z2250,(R Z7491 u28 28),Z2250,Z2250⟩,Z3443⟩,⟨⟨(R Z296 u102 102),(R (R Z4920 u20 20) u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1389,Z6674,Z1389,Z1389⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z7749 u28 28),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3713⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5121 u20 20) u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u65 Z1704 65),Z6862,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 (R u120 Z2813 120) 126),(R (R (R Z3978 u20 20) u76 76) u84 84)⟩,⟨⟨(R u65 Z845 65),Z5292,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2016 71),(R Z7097 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4188 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4767 u20 20) u76 76) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1161 71),(R Z5701 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2280,Z7560,Z2280,Z2280⟩,Z3531⟩,⟨⟨(R u71 Z326 71),(R Z4992 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z6745,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨(R u121 Z2542 121),Z7798,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3782⟩,⟨⟨Z561,(R (R Z5152 u20 20) u84 84),Z561,Z561⟩,⟨Z1773,Z6890,Z1773,Z1773⟩,(R u120 (R u116 Z2905 116) 120),(R Z4027 u76 76)⟩,⟨⟨(R Z913 u84 84),(R Z5448 u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u57 Z2097 57),Z7154,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R Z3234 u61 61) u64 64),Z4344⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u120 Z1212 120),(R (R Z5798 u107 107) u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z7633 u28 28),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3589⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z5025 u107 107) u117 117),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1600 u79 79) u93 93),Z6805,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,Z2613,Z3840⟩,⟨⟨Z684,(R (R (R Z5179 u20 20) u84 84) u117 117),Z684,Z684⟩,⟨Z1827,Z6947,Z1827,Z1827⟩,(R u121 Z2952 121),(R Z4087 u107 107)⟩,⟨⟨Z969,(R Z5504 u117 117),Z969,Z969⟩,⟨(R Z2162 u58 58),(R Z7228 u28 28),(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3333,(R Z4554 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4667,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1106,(R Z5639 u117 117),Z1106,Z1106⟩,⟨Z2210,Z7283,Z2210,Z2210⟩,Z3412⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4893 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1368,Z6018,Z1368,Z1368⟩,⟨(R Z2425 u45 45),Z7714,(R Z2425 u45 45),(R Z2425 u45 45)⟩,Z3656⟩,⟨⟨Z440,(R (R (R Z5090 u20 20) u84 84) u100 100),Z440,Z440⟩,⟨(R u1 Z1663 1),(R Z6845 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2735,Z3881⟩,⟨⟨(R u80 (R (R Z805 u76 76) u79 79) 80),(R (R Z5249 u100 100) u107 107),(R u80 (R (R Z805 u76 76) u79 79) 80),(R u80 (R (R Z805 u76 76) u79 79) 80)⟩,⟨(R u7 Z1986 7),Z7017,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3033 57),(R (R Z4162 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4749 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,(R (R Z5679 u100 100) u107 107),Z1129,Z1129⟩,⟨Z2254,(R Z7512 u28 28),Z2254,Z2254⟩,Z3454⟩,⟨⟨(R u7 Z304 7),(R Z4954 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1393,(R Z6721 u28 28),Z1393,Z1393⟩,⟨(R u80 Z2487 80),(R Z7754 u28 28),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3725⟩,⟨⟨Z499,(R (R Z5126 u20 20) u84 84),Z499,Z499⟩,⟨(R u38 Z1724 38),Z6866,(R u38 Z1724 38),(R u38 Z1724 38)⟩,Z2837,(R Z3992 u76 76)⟩,⟨⟨(R u65 Z853 65),(R Z5299 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2022 71),(R Z7118 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z3120 u128 128),(R Z4219 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4779 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1169 71),(R Z5754 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z7589 u28 28),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,Z3547⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4998 u100 100) u117 117),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R Z1547 u90 90) u93 93),Z6756,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2560,Z7808,Z2560,Z2560⟩,Z3803⟩,⟨⟨(R Z621 u45 45),(R (R (R Z5158 u20 20) u84 84) u107 107),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1790,Z6894,Z1790,Z1790⟩,(R u120 (R u116 Z2911 116) 120),(R (R Z4051 u20 20) u84 84)⟩,⟨⟨Z917,(R Z5453 u100 100),Z917,Z917⟩,⟨(R u121 Z2119 121),Z7164,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3257,Z4431⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4847 u76 76) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u120 Z1224 120),(R Z5810 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z7646 u28 28),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,Z3595⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5038 u117 117),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R Z1605 u79 79) u93 93),Z6811,(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,(R Z2634 u52 52),Z3859⟩,⟨⟨(R u80 Z690 80),(R (R Z5185 u20 20) u84 84),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1836,Z6954,Z1836,Z1836⟩,(R u121 Z2961 121),Z4099⟩,⟨⟨(R Z1070 u93 93),(R (R Z5594 u100 100) u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2173,Z7243,Z2173,Z2173⟩,Z3351,Z4570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4702,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1113,(R (R Z5663 u100 100) u107 107),Z1113,Z1113⟩,⟨Z2242,(R Z7333 u28 28),Z2242,Z2242⟩,Z3424⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4908 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1375,Z6218,Z1375,Z1375⟩,⟨(R u109 Z2441 109),(R Z7736 u28 28),(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3675⟩,⟨⟨(R u26 Z456 26),(R (R Z5097 u20 20) u84 84),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u65 Z1689 65),Z6851,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2772,Z3886⟩,⟨⟨(R u80 (R (R Z809 u76 76) u79 79) 80),(R (R Z5254 u100 100) u117 117),(R u80 (R (R Z809 u76 76) u79 79) 80),(R u80 (R (R Z809 u76 76) u79 79) 80)⟩,⟨(R u7 Z1993 7),Z7041,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3048 121),(R (R Z4170 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R (R Z4756 u20 20) u76 76) u84 84) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1139 7),(R Z5691 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2258,(R Z7525 u28 28),Z2258,Z2258⟩,Z3501⟩,⟨⟨(R u7 Z314 7),(R Z4979 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6731,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u80 Z2495 80),(R Z7763 u28 28),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3759⟩,⟨⟨Z515,(R (R (R Z5132 u20 20) u84 84) u100 100),Z515,Z515⟩,⟨Z1758,Z6877,Z1758,Z1758⟩,(R u120 Z2856 120),(R Z4010 u76 76)⟩,⟨⟨(R u26 Z869 26),Z5306,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u38 Z2041 38),(R Z7129 u28 28),(R u38 Z2041 38),(R u38 Z2041 38)⟩,(R u126 Z3207 126),Z4247⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4804 u76 76) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1175 71),(R Z5760 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u109 Z2325 109),(R Z7593 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3566⟩,⟨⟨(R u7 Z338 7),Z5014,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1560,Z6761,Z1560,Z1560⟩,⟨(R Z2585 u58 58),Z7823,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3818⟩,⟨⟨Z657,(R (R (R Z5163 u20 20) u84 84) u107 107),Z657,Z657⟩,⟨(R (R Z1815 u100 100) u107 107),Z6898,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u120 (R u116 Z2923 116) 120),Z4064⟩,⟨⟨Z943,(R Z5474 u107 107),Z943,Z943⟩,⟨Z2141,Z7203,Z2141,Z2141⟩,(R (R Z3261 u125 125) u128 128),(R Z4476 u100 100)⟩⟩,⟨⟨⟨Z163,(R Z4862 u76 76),Z163,Z163⟩,⟨(R u121 Z1277 121),(R Z5848 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z7660,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3615⟩,⟨⟨(R u1 Z392 1),(R (R Z5058 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6821,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,(R u116 Z2646 116),Z3863⟩,⟨⟨Z695,(R (R Z5192 u20 20) u84 84),Z695,Z695⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z6972 u28 28),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,(R u126 (R u121 Z2992 121) 126),Z4119⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z5611,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2183,(R Z7250 u28 28),Z2183,Z2183⟩,Z3357,Z4588⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4732,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1119,(R (R Z5668 u100 100) u117 117),Z1119,Z1119⟩,⟨Z2246,Z7349,Z2246,Z2246⟩,Z3430⟩,⟨⟨Z268,(R (R Z4914 u20 20) u84 84),Z268,Z268⟩,⟨Z1384,Z6614,Z1384,Z1384⟩,⟨(R Z2475 u64 64),(R Z7742 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3696⟩,⟨⟨Z473,(R (R (R Z5115 u20 20) u84 84) u100 100),Z473,Z473⟩,⟨(R u65 Z1698 65),Z6857,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u62 (R u38 Z2789 38) 62),(R Z3939 u107 107)⟩,⟨⟨(R u1 Z823 1),(R Z5273 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2007 71),Z7049,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R Z3069 u107 107),(R (R Z4182 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1146 7),(R Z5696 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2262,Z7542,Z2262,Z2262⟩,Z3519⟩,⟨⟨(R u71 Z319 71),Z4985,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u29 Z1461 29),Z6740,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u57 Z2509 57),Z7771,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3775⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z5137 u20 20) u84 84) u100 100),(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨(R Z1762 u100 100),Z6885,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u120 Z2860 120),(R (R Z4016 u76 76) u107 107)⟩,⟨⟨Z897,(R Z5431 u100 100),Z897,Z897⟩,⟨(R u120 Z2076 120),(R Z7134 u28 28),(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3211,Z4332⟩⟩,⟨⟨⟨Z88,(R Z4832 u76 76),Z88,Z88⟩,⟨(R Z1206 u56 56),Z5772,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u109 Z2339 109),Z7605,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3572⟩,⟨⟨(R u71 Z361 71),Z5019,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u29 Z1566 29),Z6794,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u116 Z2598 116),Z3825⟩,⟨⟨(R u80 Z679 80),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1820,Z6912,Z1820,Z1820⟩,(R u57 Z2945 57),Z4082⟩,⟨⟨(R Z964 u84 84),Z5492,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2154,Z7211,Z2154,Z2154⟩,Z3323,(R Z4492 u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4867 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z5871 u117 117),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R u126 Z2386 126),(R Z7689 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3642⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u80 Z1638 80),Z6832,(R u80 Z1638 80),(R u80 Z1638 80)⟩,Z2651,Z3873⟩,⟨⟨(R u7 Z720 7),(R Z5238 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u38 Z1931 38),Z6988,(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u57 Z3019 57),(R (R Z4124 u20 20) u84 84)⟩,⟨⟨Z1082,(R Z5619 u107 107),Z1082,Z1082⟩,⟨Z2188,(R Z7256 u28 28),Z2188,Z2188⟩,Z3375,(R (R Z4608 u107 107) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4658 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1103,(R Z5634 u117 117),Z1103,Z1103⟩,⟨Z2202,Z7268,Z2202,Z2202⟩,Z3386⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4883 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1363 u25 25) u28 28),Z5998,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨Z2408,Z7705,Z2408,Z2408⟩,Z3651⟩,⟨⟨(R u65 Z428 65),(R (R Z5071 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u80 Z1649 80),(R Z6841 u28 28),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u120 (R u116 Z2703 116) 120),Z3878⟩,⟨⟨(R u80 Z799 80),Z5245,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1977,(R Z6997 u28 28),Z1977,Z1977⟩,(R u57 Z3030 57),(R (R (R Z4142 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4745 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1126,(R (R Z5675 u100 100) u107 107),Z1126,Z1126⟩,⟨Z2251,(R Z7502 u28 28),Z2251,Z2251⟩,Z3446⟩,⟨⟨(R Z297 u102 102),(R Z4925 u100 100),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1390,Z6713,Z1390,Z1390⟩,⟨Z2482,(R Z7750 u28 28),Z2482,Z2482⟩,Z3715⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5122 u20 20) u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1712,Z6863,Z1712,Z1712⟩,(R u126 Z2816 126),(R (R (R Z3980 u20 20) u76 76) u84 84)⟩,⟨⟨(R u65 Z847 65),(R Z5294 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2018 71),Z7100,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z4196⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4772 u76 76) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1163 71),(R (R Z5703 u100 100) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z7568 u28 28),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3534⟩,⟨⟨(R u71 Z328 71),(R (R Z4993 u100 100) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u126 Z1541 126),Z6747,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2547 121),Z7799,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3783⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R (R Z5153 u20 20) u84 84) u117 117),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1782,(R Z6891 u28 28),Z1782,Z1782⟩,(R u120 Z2907 120),(R (R Z4036 u76 76) u117 117)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5449 u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 Z2099 57),Z7155,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R (R Z3235 u61 61) u64 64),Z4350⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4842 u76 76) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u120 Z1217 120),(R Z5800 u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R u109 Z2347 109) u125 125),Z7639,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3591⟩,⟨⟨(R u71 Z366 71),(R Z5028 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1602 u79 79) u93 93),Z6807,(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,Z2629,Z3841⟩,⟨⟨Z686,(R (R Z5181 u20 20) u84 84),Z686,Z686⟩,⟨Z1829,(R Z6949 u28 28),Z1829,Z1829⟩,(R u121 Z2955 121),(R Z4088 u107 107)⟩,⟨⟨Z1023,(R Z5588 u100 100),Z1023,Z1023⟩,⟨Z2164,Z7234,Z2164,Z2164⟩,Z3337,(R Z4556 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4670,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1107,Z5645,Z1107,Z1107⟩,⟨Z2212,Z7308,Z2212,Z2212⟩,Z3413⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4900 u76 76) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1369,Z6030,Z1369,Z1369⟩,⟨(R Z2427 u45 45),Z7723,(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3658⟩,⟨⟨(R u26 Z450 26),(R (R Z5092 u20 20) u84 84),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u1 Z1668 1),(R Z6847 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R Z2740 u61 61),Z3882⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),(R Z5251 u100 100),(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨(R u7 Z1987 7),Z7018,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3034 57),(R (R Z4163 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1132 7),(R Z5687 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2255,Z7518,Z2255,Z2255⟩,Z3456⟩,⟨⟨(R u7 Z308 7),Z4956,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1427,Z6724,Z1427,Z1427⟩,⟨(R u80 Z2489 80),(R Z7755 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3729⟩,⟨⟨Z500,(R (R (R Z5128 u20 20) u84 84) u100 100),Z500,Z500⟩,⟨Z1726,Z6868,Z1726,Z1726⟩,(R Z2848 u56 56),(R Z3999 u76 76)⟩,⟨⟨(R u65 Z854 65),Z5301,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2023 71),Z7121,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u62 Z3191 62),(R Z4220 u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4780 u76 76) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1171 71),(R Z5756 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z7590 u28 28),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,Z3550⟩,⟨⟨Z334,(R Z5000 u100 100),Z334,Z334⟩,⟨Z1553,Z6757,Z1553,Z1553⟩,⟨(R (R Z2581 u52 52) u58 58),Z7809,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3805⟩,⟨⟨(R u109 Z632 109),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1791,Z6895,Z1791,Z1791⟩,(R u120 (R u116 Z2916 116) 120),(R (R Z4052 u20 20) u84 84)⟩,⟨⟨(R Z938 u20 20),Z5466,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7167,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R (R Z3258 u125 125) u128 128),Z4443⟩⟩,⟨⟨⟨Z156,(R (R Z4848 u76 76) u100 100),Z156,Z156⟩,⟨(R u120 Z1228 120),(R (R Z5813 u107 107) u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u62 Z2364 62),(R Z7647 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3596⟩,⟨⟨(R u71 Z370 71),Z5040,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1606,Z6813,Z1606,Z1606⟩,(R u116 Z2642 116),Z3860⟩,⟨⟨(R u80 Z691 80),(R (R Z5186 u20 20) u84 84),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R Z1839 u52 52),Z6955,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u121 Z2962 121),(R Z4108 u117 117)⟩,⟨⟨(R Z1072 u117 117),(R Z5596 u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2175,Z7244,Z2175,Z2175⟩,Z3352,(R Z4576 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4715 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1114,(R Z5665 u100 100),Z1114,Z1114⟩,⟨Z2243,Z7336,Z2243,Z2243⟩,Z3425⟩,⟨⟨Z247,(R (R (R Z4909 u20 20) u84 84) u100 100),Z247,Z247⟩,⟨Z1376,(R Z6410 u28 28),Z1376,Z1376⟩,⟨(R (R Z2452 u79 79) u107 107),(R Z7737 u28 28),(R (R Z2452 u79 79) u107 107),(R (R Z2452 u79 79) u107 107)⟩,Z3677⟩,⟨⟨(R u26 Z459 26),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u65 Z1692 65),Z6852,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u62 Z2777 62),(R Z3895 u76 76)⟩,⟨⟨Z811,(R Z5256 u100 100),Z811,Z811⟩,⟨(R u7 Z1995 7),(R Z7043 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3055 121),(R (R Z4171 u20 20) u84 84)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4758 u20 20) u76 76) u84 84),Z35,Z35⟩,⟨(R u7 Z1141 7),(R Z5692 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2259,(R Z7526 u28 28),Z2259,Z2259⟩,Z3503⟩,⟨⟨(R u7 Z315 7),Z4981,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6735,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u80 Z2498 80),(R Z7765 u28 28),(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3760⟩,⟨⟨Z519,(R (R (R Z5133 u20 20) u84 84) u100 100),Z519,Z519⟩,⟨(R (R Z1759 u100 100) u102 102),Z6878,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R u120 Z2857 120),(R Z4011 u76 76)⟩,⟨⟨(R u26 Z873 26),(R Z5308 u117 117),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z2048,(R Z7130 u28 28),Z2048,Z2048⟩,(R u126 Z3208 126),Z4248⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4826 u76 76) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1182,Z5768,Z1182,Z1182⟩,⟨(R u109 Z2332 109),(R Z7594 u28 28),(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3568⟩,⟨⟨(R u7 Z340 7),Z5015,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1563,Z6767,Z1563,Z1563⟩,⟨(R (R Z2586 u52 52) u58 58),Z7824,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3821⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R (R Z5164 u20 20) u84 84) u107 107),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6900,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R (R u120 Z2928 120) u128 128),Z4071⟩,⟨⟨Z956,(R Z5475 u107 107),Z956,Z956⟩,⟨Z2145,(R Z7205 u28 28),Z2145,Z2145⟩,Z3318,(R (R Z4478 u100 100) u107 107)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4863 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5858 u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7668,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3616⟩,⟨⟨(R u1 Z396 1),(R (R Z5060 u20 20) u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1633,Z6822,Z1633,Z1633⟩,(R u116 Z2647 116),Z3864⟩,⟨⟨Z703,(R Z5210 u100 100),Z703,Z703⟩,⟨(R u38 Z1925 38),Z6976,(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R u126 (R u121 Z2996 121) 126),Z4120⟩,⟨⟨Z1076,(R Z5613 u117 117),Z1076,Z1076⟩,⟨Z2185,(R Z7252 u28 28),Z2185,Z2185⟩,Z3359,(R Z4594 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1121,(R Z5670 u100 100),Z1121,Z1121⟩,⟨Z2247,(R Z7357 u28 28),Z2247,Z2247⟩,Z3433⟩,⟨⟨Z287,(R (R Z4915 u20 20) u84 84),Z287,Z287⟩,⟨Z1386,Z6634,Z1386,Z1386⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z7743 u28 28),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3707⟩,⟨⟨Z484,(R (R Z5117 u20 20) u84 84),Z484,Z484⟩,⟨(R u65 Z1700 65),Z6858,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u62 Z2790 62),(R Z3974 u76 76)⟩,⟨⟨(R u1 Z827 1),Z5275,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u71 Z2010 71),Z7061,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3071,(R (R Z4183 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1148 7),(R Z5697 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2264,Z7547,Z2264,Z2264⟩,Z3524⟩,⟨⟨(R u71 Z321 71),Z4986,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z6741,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨(R u57 Z2512 57),Z7777,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3776⟩,⟨⟨Z548,(R (R (R Z5148 u20 20) u84 84) u107 107),Z548,Z548⟩,⟨(R (R Z1764 u100 100) u102 102),Z6887,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,Z2868,(R Z4022 u76 76)⟩,⟨⟨Z909,(R Z5444 u100 100),Z909,Z909⟩,⟨(R (R Z2078 u100 100) u102 102),Z7145,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,Z3231,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4834 u76 76) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5777,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R u109 Z2342 109) u125 125),Z7613,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3574⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5020,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1586,(R Z6796 u28 28),Z1586,Z1586⟩,(R u116 Z2599 116),Z3830⟩,⟨⟨(R u80 Z680 80),(R (R Z5176 u20 20) u84 84),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1822,Z6913,Z1822,Z1822⟩,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z4083⟩,⟨⟨(R Z966 u84 84),Z5494,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2157 u58 58),(R Z7217 u28 28),(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3326,(R (R Z4500 u100 100) u117 117)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4869 u76 76) u107 107),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5958,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2390 126),(R Z7690 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3644⟩,⟨⟨(R u65 Z421 65),(R (R Z5066 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u80 Z1640 80),Z6834,(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2656,Z3874⟩,⟨⟨(R u7 Z722 7),Z5240,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u38 Z1937 38),(R Z6993 u28 28),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u57 Z3020 57),(R (R Z4130 u20 20) u84 84)⟩,⟨⟨Z1083,(R (R Z5621 u107 107) u117 117),Z1083,Z1083⟩,⟨Z2194,Z7258,Z2194,Z2194⟩,Z3378,(R Z4614 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4660 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1104,Z5636,Z1104,Z1104⟩,⟨Z2207,Z7273,Z2207,Z2207⟩,Z3388⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4884 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1364 u25 25) u28 28),Z6002,(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨Z2411,Z7708,Z2411,Z2411⟩,Z3653⟩,⟨⟨(R u65 Z430 65),(R (R Z5072 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1654 u128 128),(R Z6843 u28 28),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u116 (R (R Z2716 u84 84) u100 100) 116),Z3879⟩,⟨⟨(R u80 Z800 80),Z5246,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u7 Z1981 7),(R Z7000 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3031 57),(R (R (R Z4154 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4746 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1127,(R (R (R Z5676 u100 100) u107 107) u117 117),Z1127,Z1127⟩,⟨Z2252,Z7507,Z2252,Z2252⟩,Z3447⟩,⟨⟨(R Z298 u102 102),Z4927,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1391,Z6717,Z1391,Z1391⟩,⟨(R u80 Z2484 80),(R Z7751 u28 28),(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3716⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5123 u20 20) u84 84) u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1714,Z6864,Z1714,Z1714⟩,Z2825,(R Z3983 u76 76)⟩,⟨⟨(R u65 Z849 65),Z5296,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2019 71),(R Z7108 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u116 Z3105 116),Z4216⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4774 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1165 71),(R (R Z5704 u100 100) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z7578 u28 28),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,Z3545⟩,⟨⟨(R u71 Z329 71),(R Z4995 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u126 Z1542 126),Z6751,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2548 121),Z7800,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3789⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z5155 u20 20) u84 84),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1787,Z6892,Z1787,Z1787⟩,(R u120 Z2908 120),(R Z4042 u76 76)⟩,⟨⟨(R Z915 u90 90),(R (R Z5450 u100 100) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z7157,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z3254,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4843 u76 76) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1222,(R Z5806 u107 107),Z1222,Z1222⟩,⟨Z2348,(R Z7643 u28 28),Z2348,Z2348⟩,Z3593⟩,⟨⟨(R u71 Z367 71),Z5036,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1603 u79 79) u93 93),(R Z6808 u28 28),(R (R Z1603 u79 79) u93 93),(R (R Z1603 u79 79) u93 93)⟩,Z2632,Z3854⟩,⟨⟨Z687,(R (R Z5182 u20 20) u84 84),Z687,Z687⟩,⟨Z1831,Z6952,Z1831,Z1831⟩,(R u121 Z2956 121),Z4095⟩,⟨⟨(R u29 Z1032 29),(R (R Z5589 u100 100) u107 107),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z2166,(R Z7238 u28 28),Z2166,Z2166⟩,Z3339,Z4564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4671,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1109,(R Z5648 u117 117),Z1109,Z1109⟩,⟨Z2213,Z7314,Z2213,Z2213⟩,Z3417⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4904 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1372,Z6202,Z1372,Z1372⟩,⟨(R u109 Z2430 109),(R Z7733 u28 28),(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3663⟩,⟨⟨(R u26 Z452 26),(R (R Z5095 u20 20) u84 84),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u1 Z1669 1),Z6848,(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R Z2741 u61 61),Z3883⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),(R Z5252 u100 100),(R u80 (R (R Z807 u76 76) u79 79) 80),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨(R u7 Z1990 7),Z7027,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3045 121),(R (R Z4165 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1135 7),(R Z5688 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2256,(R Z7523 u28 28),Z2256,Z2256⟩,Z3498⟩,⟨⟨(R u7 Z309 7),Z4960,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6726,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2491,(R Z7759 u28 28),Z2491,Z2491⟩,Z3756⟩,⟨⟨Z503,(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107),Z503,Z503⟩,⟨(R u38 Z1729 38),Z6874,(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R Z2849 u56 56),(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R u65 Z856 65),(R Z5303 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2030,Z7124,Z2030,Z2030⟩,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z4236⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4782 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1172 71),(R (R Z5757 u107 107) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z7591 u28 28),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3563⟩,⟨⟨(R u7 Z335 7),(R Z5001 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u29 Z1554 29),Z6759,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2582 u52 52) u58 58),Z7812,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3806⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R (R Z5160 u20 20) u84 84) u107 107),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6896,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u120 (R u116 Z2917 116) 120),Z4055⟩,⟨⟨(R Z940 u20 20),Z5467,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7181,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R (R Z3259 u125 125) u128 128),Z4464⟩⟩,⟨⟨⟨Z159,(R (R Z4859 u76 76) u107 107),Z159,Z159⟩,⟨(R Z1229 u84 84),(R Z5839 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z7651 u28 28),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3613⟩,⟨⟨Z387,(R Z5043 u117 117),Z387,Z387⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6814,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u116 Z2643 116),Z3861⟩,⟨⟨(R u80 Z692 80),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1871,Z6958,Z1871,Z1871⟩,(R u121 Z2963 121),Z4115⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z5597 u100 100),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2177,(R Z7248 u28 28),Z2177,Z2177⟩,Z3353,Z4583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4716 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1116,(R Z5666 u100 100),Z1116,Z1116⟩,⟨Z2244,Z7337,Z2244,Z2244⟩,Z3427⟩,⟨⟨Z261,(R (R Z4911 u20 20) u84 84),Z261,Z261⟩,⟨Z1379,(R Z6550 u28 28),Z1379,Z1379⟩,⟨Z2454,(R Z7740 u28 28),Z2454,Z2454⟩,Z3689⟩,⟨⟨(R u26 Z460 26),(R (R Z5100 u20 20) u84 84),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u65 Z1694 65),Z6853,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u62 (R u38 Z2780 38) 62),(R (R Z3903 u20 20) u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z5257 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1996 7),Z7044,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3057 121),(R (R Z4172 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1143 7),(R Z5693 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2260,(R Z7530 u28 28),Z2260,Z2260⟩,Z3505⟩,⟨⟨(R u7 Z317 7),(R Z4982 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6738 u28 28),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2501 u128 128),(R Z7767 u28 28),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3762⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R (R Z5134 u20 20) u84 84) u100 100) u117 117),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6880,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u120 Z2858 120),(R Z4012 u76 76)⟩,⟨⟨(R u26 Z881 26),(R Z5309 u117 117),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R Z2055 u56 56),(R Z7132 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u126 Z3209 126),Z4252⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4829 u76 76) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1203 u20 20),Z5769,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u109 Z2334 109),(R Z7596 u28 28),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3569⟩,⟨⟨(R u7 Z341 7),Z5016,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u29 Z1564 29),Z6772,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u116 Z2589 116),Z7826,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3823⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z5172 u20 20) u84 84),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R Z1817 u107 107),(R Z6907 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u57 Z2939 57),(R Z4074 u100 100)⟩,⟨⟨Z958,(R Z5479 u107 107),Z958,Z958⟩,⟨Z2149,Z7208,Z2149,Z2149⟩,Z3321,(R (R Z4480 u100 100) u107 107)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4864 u76 76) u117 117),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z5859 u117 117),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7682,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3619⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5061 u20 20) u84 84) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u80 Z1635 80),Z6825,(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R u116 Z2648 116),Z3866⟩,⟨⟨(R u7 Z716 7),(R Z5235 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u38 Z1927 38),Z6978,(R u38 Z1927 38),(R u38 Z1927 38)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4122 u20 20) u84 84)⟩,⟨⟨Z1077,Z5615,Z1077,Z1077⟩,⟨Z2186,(R Z7253 u28 28),Z2186,Z2186⟩,Z3372,(R Z4596 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4734 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1123,(R Z5671 u100 100),Z1123,Z1123⟩,⟨Z2248,Z7370,Z2248,Z2248⟩,Z3437⟩,⟨⟨Z294,(R (R (R Z4917 u20 20) u84 84) u117 117),Z294,Z294⟩,⟨Z1387,Z6638,Z1387,Z1387⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z7744 u28 28),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3708⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z5118 u20 20) u84 84) u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1701 65),Z6859,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u62 (R u38 Z2792 38) 62),(R Z3975 u76 76)⟩,⟨⟨(R u65 Z840 65),Z5276,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2012 71),(R Z7085 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z4184 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1149 7),(R (R Z5698 u100 100) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2266,Z7548,Z2266,Z2266⟩,Z3525⟩,⟨⟨(R u71 Z322 71),(R Z4987 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),Z6743,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨(R u57 Z2518 57),Z7778,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3778⟩,⟨⟨Z550,(R (R Z5150 u20 20) u84 84),Z550,Z550⟩,⟨Z1765,Z6888,Z1765,Z1765⟩,Z2869,(R Z4023 u76 76)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5445 u100 100) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2083,Z7148,Z2083,Z2083⟩,(R (R Z3232 u61 61) u64 64),(R Z4336 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4836 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5778,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R (R u109 Z2344 109) u125 125),Z7614,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3575⟩,⟨⟨(R u71 Z363 71),(R Z5022 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1588,Z6800,Z1588,Z1588⟩,(R u116 Z2602 116),Z3833⟩,⟨⟨(R u80 Z681 80),(R (R Z5177 u20 20) u84 84),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1823,Z6920,Z1823,Z1823⟩,(R u121 Z2949 121),Z4084⟩,⟨⟨(R Z967 u84 84),(R Z5495 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2159 u58 58),Z7220,(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3327,(R Z4508 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z4872 u76 76) u107 107) u117 117),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1341,Z5962,Z1341,Z1341⟩,⟨(R u126 Z2393 126),(R Z7692 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3645⟩,⟨⟨(R u65 Z422 65),(R (R Z5067 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1643,Z6835,Z1643,Z1643⟩,Z2665,Z3875⟩,⟨⟨(R u7 Z723 7),Z5241,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u38 Z1939 38),(R Z6994 u28 28),(R u38 Z1939 38),(R u38 Z1939 38)⟩,(R u57 Z3021 57),(R (R Z4131 u20 20) u84 84)⟩,⟨⟨Z1088,(R Z5623 u107 107),Z1088,Z1088⟩,⟨Z2196,Z7261,Z2196,Z2196⟩,Z3382,(R Z4620 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23933 ok23933)
