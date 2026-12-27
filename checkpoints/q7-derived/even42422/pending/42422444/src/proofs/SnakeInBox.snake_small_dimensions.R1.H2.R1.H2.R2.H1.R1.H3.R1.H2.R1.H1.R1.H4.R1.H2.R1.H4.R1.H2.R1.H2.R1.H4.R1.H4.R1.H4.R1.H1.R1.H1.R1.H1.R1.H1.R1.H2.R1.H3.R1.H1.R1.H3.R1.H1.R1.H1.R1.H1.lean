import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s32640 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473791) (lf 792721500045443104) (lf 90117)) (node (lf 12013854883) (lf 12483280954) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 5771952180) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040911023) (lf 127554354970632) (lf 16040911023) (lf 16040911023))) (node (node (lf 1663115) (lf 1026906483658555399) (lf 127555698212902) (lf 1663115)) (node (lf 3288719399) (lf 1026906483658686492) (lf 3288719399) (lf 3288719399)) (node (lf 53331750363153) (lf 1026922976333332538) (lf 53331750363153) (lf 53331750363153)) (node (lf 958557) (lf 7010429357724455305228) (lf 958557) (lf 958557))) (node (node (lf 12013723795) (lf 1116992771199516683) (lf 118759604551760) (lf 12013723795)) (node (lf 105015642841255) (lf 5771788328) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332690034775) (lf 1117018059967332438) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326241) (lf 828744804740546580) (lf 3326241) (lf 3326241))) (node (node (lf 103914386137229) (lf 10469572636) (lf 103914386137229) (lf 103914386137229)) (node (lf 864796144299327646) (lf 102259413696556) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 130307766132901) (lf 882782497342062600) (lf 130307766132901) (lf 130307766132901)) (node (lf 3457357) (lf 101165136740374) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1138823) (lf 327691) (lf 6272640672762163413028) (lf 1138823)) (node (lf 125355399856260) (lf 16643981384) (lf 125355399856260) (lf 125355399856260)) (node (lf 12175202411205714526218) (lf 1008926169741606964) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 811059) (lf 882802288551657480) (lf 811059) (lf 811059))) (node (node (lf 253969) (lf 9060401192) (lf 1044957170481479718) (lf 253969)) (node (lf 12819226791) (lf 8043600157037493141532) (lf 12819226791) (lf 12819226791)) (node (lf 14564237461) (lf 981890277923422272) (lf 14564237461) (lf 14564237461)) (node (lf 3162371) (lf 828747003226963980) (lf 3162371) (lf 3162371))) (node (node (lf 10256632915856606773254) (lf 1116998268757737483) (lf 999906875724578884) (lf 10256632915856606773254)) (node (lf 16644513974) (lf 981886979388424232) (lf 16644513974) (lf 16644513974)) (node (lf 123160269275294) (lf 9150621013826612281444) (lf 123160269275294) (lf 123160269275294)) (node (lf 3391789) (lf 1044923084412551188) (lf 3391789) (lf 3391789))) (node (node (lf 6375858207) (lf 14630469672) (lf 6375858207) (lf 6375858207)) (node (lf 106115691323553) (lf 119852807815212) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608643239) (lf 909808493555515400) (lf 128108608643239) (lf 128108608643239)) (node (lf 3162463) (lf 6051252716781923729434) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1409392645) (lf 1105992) (lf 1044931881579446308) (lf 1409392645)) (node (lf 1035927981061849222) (lf 126458467762266) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928820162573) (lf 8264979114614571089974) (lf 59928820162573) (lf 59928820162573)) (node (lf 8121147479) (lf 972881979022753800) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695879) (lf 4832198667) (lf 1071957878195994672) (lf 1695879)) (node (lf 11879694480) (lf 1008892084880998428) (lf 11879694480) (lf 11879694480)) (node (lf 1777753) (lf 1117004865827602504) (lf 1777753) (lf 1777753)) (node (lf 3178765) (lf 1044925282898968588) (lf 3178765) (lf 3178765))) (node (node (lf 102815008792731) (lf 1035940073810214988) (lf 1071975465952673872) (lf 102815008792731)) (node (lf 855787295844221098) (lf 1026932871938015272) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 141302345490649) (lf 909804098797781004) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522871) (lf 81369229738004) (lf 3522871) (lf 3522871))) (node (node (lf 53328528777233) (lf 15435874348) (lf 53328528777233) (lf 53328528777233)) (node (lf 4765294659) (lf 1026940568519524396) (lf 4765294659) (lf 4765294659)) (node (lf 136355080093924) (lf 720660604922314760) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457383) (lf 7969741122048971030554) (lf 3457383) (lf 3457383)))) (node (node (node (lf 581639) (lf 15435874315) (lf 127554355331108) (lf 581639)) (node (lf 12550758563) (lf 864776894657396764) (lf 12550758563) (lf 12550758563)) (node (lf 7449747535) (lf 981884780365398070) (lf 7449747535) (lf 7449747535)) (node (lf 136905775456473) (lf 122052099571720) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10805715085) (lf 112155286732811) (lf 909831590682116158) (lf 10805715085)) (node (lf 1387172460461703188) (lf 100059182366760) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 104576584825607806998102042) (lf 1008918473160179788) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3227927) (lf 7969786150348663422988) (lf 3227927) (lf 3227927))) (node (node (lf 15944730714125) (lf 119855223881739) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576148527) (lf 5771788332) (lf 34638576148527) (lf 34638576148527)) (node (lf 15369789635) (lf 118759604838488) (lf 15369789635) (lf 15369789635)) (node (lf 3178821) (lf 6272631657866327261206) (lf 3178821) (lf 3178821))) (node (node (lf 1008894837821505680) (lf 105565330604086) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 97926681079912863791333380) (lf 1035927976698888244) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 893029) (lf 87965628104712) (lf 893029) (lf 893029)) (node (lf 3473785) (lf 84667764621338) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 155659) (lf 9060024331) (lf 101165807829024) (lf 155659)) (node (lf 8338730055520019054755) (lf 119859653066816) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 126450682888244) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315529777) (lf 855775192826560520) (lf 7315529777) (lf 7315529777))) (node (node (lf 80999653353768227677749252) (lf 85770967695388) (lf 882796791127900198) (lf 80999653353768227677749252)) (node (lf 4228243499) (lf 837755296490618908) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 918836587021303866) (lf 1728595) (lf 1728595)) (node (lf 2105533) (lf 666609716033650700) (lf 2105533) (lf 2105533))) (node (node (lf 7748434236364146507923) (lf 981886982677020730) (lf 7969876249829001691198) (lf 7748434236364146507923)) (node (lf 135802505322663) (lf 8456142888) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825498701903) (lf 8412724223781565628506) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227943) (lf 6125012668180596998164) (lf 3227943) (lf 3227943))) (node (node (lf 846763051944411276) (lf 125354795368476) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1581121) (lf 1008908577555300396) (lf 1581121) (lf 1581121)) (node (lf 1062977070778040484) (lf 972854491231649800) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3211601) (lf 7969849206241004863510) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1204363) (lf 425991) (lf 747687703466000420) (lf 1204363)) (node (lf 1368103) (lf 123158993305676) (lf 1368103) (lf 1368103)) (node (lf 13758980291) (lf 119855223881780) (lf 13758980291) (lf 13758980291)) (node (lf 2023635) (lf 999895880608120840) (lf 2023635) (lf 2023635))) (node (node (lf 647215) (lf 123151745089547) (lf 7969786166841337839658) (lf 647215)) (node (lf 26941189365801) (lf 7084387479601361141788) (lf 26941189365801) (lf 26941189365801)) (node (lf 14094467220) (lf 8043699256020504772672) (lf 14094467220) (lf 14094467220)) (node (lf 3318163) (lf 1044919785340747788) (lf 3318163) (lf 3318163))) (node (node (lf 100615985488019) (lf 5771952139) (lf 127556502814788) (lf 100615985488019)) (node (lf 34638576050203) (lf 981890277923356712) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018385) (lf 81371712356360) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522861) (lf 828753600833699860) (lf 3522861) (lf 3522861))) (node (node (lf 14966595743) (lf 16643981352) (lf 14966595743) (lf 14966595743)) (node (lf 106115557171361) (lf 8456306732) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407143526567) (lf 127553281097736) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342687) (lf 720660607472500762) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4630683653) (lf 13690830859) (lf 999900283352629284) (lf 4630683653)) (node (lf 22542605918217) (lf 126458870415456) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114897932) (lf 8043645207327418089526) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523800631) (lf 972885277557686280) (lf 8523800631) (lf 8523800631))) (node (node (lf 7600842271574581133446) (lf 5771722763) (lf 882802289357127728) (lf 7600842271574581133446)) (node (lf 1466419) (lf 8412634117704157593628) (lf 1466419) (lf 1466419)) (node (lf 66526963769417) (lf 126450683002952) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326221) (lf 1044926382410612748) (lf 3326221) (lf 3326221))) (node (node (lf 120409073885339) (lf 123151745466379) (lf 120409073885339) (lf 120409073885339)) (node (lf 855786745484361882) (lf 1008926169741606952) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140752589668568) (lf 765696607303057434) (lf 140752589668568) (lf 140752589668568)) (node (lf 3473723) (lf 972858889278717972) (lf 3473723) (lf 3473723))) (node (node (lf 10625756967207516225564) (lf 12482723892) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 5570617411) (lf 1035951066443415596) (lf 5570617411) (lf 5570617411)) (node (lf 16040960203) (lf 855768595756695560) (lf 16040960203) (lf 16040960203)) (node (lf 3408241) (lf 7453250302382673575962) (lf 3408241) (lf 3408241)))) (node (node (node (lf 9740061023700435124228) (lf 16643981323) (lf 828759099599880230) (lf 9740061023700435124228)) (node (lf 24741897609229) (lf 1008892084880736284) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 8412697182392592056374) (lf 7449862223) (lf 7449862223)) (node (lf 141303956054201) (lf 127557845057544) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1204243) (lf 125351036878859) (lf 1071961177267748926) (lf 1204243)) (node (lf 30239992635415) (lf 112155286667304) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410684874907) (lf 9150566957436944203852) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162395) (lf 999900281742016524) (lf 3162395) (lf 3162395))) (node (node (lf 51129505521677) (lf 123154363039840) (lf 51129505521677) (lf 51129505521677)) (node (lf 69823216672799) (lf 136347495333932) (lf 69823216672799) (lf 69823216672799)) (node (lf 15504007331) (lf 118755510911046) (lf 15504007331) (lf 15504007331)) (node (lf 3227975) (lf 1044925283570057238) (lf 3227975) (lf 3227975))) (node (node (lf 1008911880453062800) (lf 125356540198966) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15369609413) (lf 102260353220660) (lf 15369609413) (lf 15369609413)) (node (lf 7315693613) (lf 999887084514967560) (lf 7315693613) (lf 7315693613)) (node (lf 3219847) (lf 909811792493494298) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548883) (lf 9060401163) (lf 1044942876427452448) (lf 548883)) (node (lf 29140078370853) (lf 136352327729216) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933703852101) (lf 1008918473160097844) (lf 48933703852101) (lf 48933703852101)) (node (lf 1657385143260282928) (lf 972868784883023880) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 112710479126669) (lf 3489988619) (lf 91264834388006) (lf 112710479126669)) (node (lf 7449600047) (lf 981870486713958428) (lf 7449600047) (lf 7449600047)) (node (lf 1794259) (lf 8412697184591615311930) (lf 1794259) (lf 1794259)) (node (lf 14093884496544902529118) (lf 8781316788803793485836) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10182836931262867980292) (lf 105557948629003) (lf 127556100079678) (lf 10182836931262867980292)) (node (lf 9076653869361651925142) (lf 918834384642424872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 105785658228184424664121374) (lf 9150612001129799385178) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3424553) (lf 7969687075554907602964) (lf 3424553) (lf 3424553))) (node (node (lf 2214846487) (lf 360488) (lf 2214846487) (lf 2214846487)) (node (lf 1441187619047604256) (lf 105557948629036) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 56631493189671) (lf 720657306387382280) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424599) (lf 7969876227838769135638) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597587) (lf 12214919222) (lf 765702101304426532) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 14630469718) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8043708269824413548682) (lf 1117018059967332404) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1728691) (lf 12348604424) (lf 1728691) (lf 1728691))) (node (node (lf 1302673) (lf 9060728872) (lf 999900283755282474) (lf 1302673)) (node (lf 35737416605737) (lf 837755301054070812) (lf 35737416605737) (lf 35737416605737)) (node (lf 48934106488855) (lf 8486484164185122619456) (lf 48934106488855) (lf 48934106488855)) (node (lf 3547567) (lf 6272613637970259607564) (lf 3547567) (lf 3547567))) (node (node (lf 819742003734659206) (lf 112159246434380) (lf 122052099571782) (lf 819742003734659206)) (node (lf 11585104749883086422042) (lf 112155286896680) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332555800609) (lf 8254963720) (lf 53332555800609) (lf 53332555800609)) (node (lf 3309873) (lf 792714902975676436) (lf 3309873) (lf 3309873))) (node (node (lf 12819095703) (lf 12482723884) (lf 12819095703) (lf 12819095703)) (node (lf 141300197695649) (lf 1026932871938015276) (lf 141300197695649) (lf 141300197695649)) (node (lf 1071984270166999206) (lf 792716001010696200) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3514795) (lf 6493992588950267789338) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 14630469639) (lf 882795691616272420) (lf 11074183301)) (node (lf 1333091880732491784) (lf 136354743648356) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 129756131049668) (lf 1026920777310076982) (lf 129756131049668) (lf 129756131049668)) (node (lf 16712130743) (lf 118753161953288) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288473613) (lf 136347495268363) (lf 999895880608301104) (lf 3288473613)) (node (lf 3959873587) (lf 8265123215508996046876) (lf 3959873587) (lf 3959873587)) (node (lf 16644833497) (lf 1026940568519524424) (lf 16644833497) (lf 16644833497)) (node (lf 3260687) (lf 765688907164893196) (lf 3260687) (lf 3260687))) (node (node (lf 8043492070650799079562) (lf 9060728918) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105565801365660) (lf 1026943867054456872) (lf 105565801365660) (lf 105565801365660)) (node (lf 140752589619360) (lf 87968782614560) (lf 140752589619360) (lf 140752589619360)) (node (lf 3350935) (lf 6125012669280108625942) (lf 3350935) (lf 3350935))) (node (node (lf 106113677910173) (lf 704564) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235326147) (lf 125352782102572) (lf 15235326147) (lf 15235326147)) (node (lf 16040681643) (lf 999883785980035080) (lf 16040681643) (lf 16040681643)) (node (lf 3539313) (lf 7969786158045244817434) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1138699) (lf 85765396856843) (lf 1044931881713664038) (lf 1138699)) (node (lf 11068262641749675245580) (lf 85765396987932) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535523156041) (lf 8486511180285328752694) (lf 44535523156041) (lf 44535523156041)) (node (lf 1153058410315055288) (lf 5534689831825006821388) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1812127763) (lf 837769595577647158) (lf 999906881764573252) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 125351036813352) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 120410617757850) (lf 1026932873683042380) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293467) (lf 76971183226892) (lf 3293467) (lf 3293467))) (node (node (lf 88521223397517) (lf 125352782102539) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691405495) (lf 100060390408236) (lf 106115691405495) (lf 106115691405495)) (node (lf 13134604257418382426180) (lf 666609712007053320) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3457353) (lf 747680006884605974) (lf 3457353) (lf 3457353))) (node (node (lf 2886000675) (lf 12482838586) (lf 2886000675) (lf 2886000675)) (node (lf 1026932878448541828) (lf 105557948629044) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676941) (lf 792723697592205320) (lf 15906676941) (lf 15906676941)) (node (lf 3441021) (lf 828752502127362080) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1138821) (lf 10470088732) (lf 972865486348484640) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 14630469704) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12101460469257547055112) (lf 119852807929908) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 974899) (lf 882798990016725000) (lf 974899) (lf 974899))) (node (node (lf 918813498284261508) (lf 105562176487464) (lf 972868784883367974) (lf 918813498284261508)) (node (lf 16040468655) (lf 85770363109404) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 8486529196882861523002) (lf 14698569875) (lf 14698569875)) (node (lf 17249018081) (lf 7969669056758351577100) (lf 17249018081) (lf 17249018081))) (node (node (lf 10537312389) (lf 981890277923356683) (lf 1044953873557159998) (lf 10537312389)) (node (lf 136902151184567) (lf 864793387331960872) (lf 136902151184567) (lf 136902151184567)) (node (lf 123160269373646) (lf 9150612004428334268512) (lf 123160269373646) (lf 123160269373646)) (node (lf 3244331) (lf 828750302298767380) (lf 3244331) (lf 3244331))) (node (node (lf 4228112411) (lf 12885426216) (lf 4228112411) (lf 4228112411)) (node (lf 106115691421857) (lf 1116998268757737516) (lf 106115691421857) (lf 106115691421857)) (node (lf 13208400242012121219110) (lf 101165002031112) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391835) (lf 909809593470238742) (lf 3391835) (lf 3391835)))) (node (node (node (lf 872488965) (lf 12483387450) (lf 7010555471708161441828) (lf 872488965)) (node (lf 100617059360931) (lf 16643981398) (lf 100617059360931) (lf 100617059360931)) (node (lf 42336231399437) (lf 837769591081353270) (lf 42336231399437) (lf 42336231399437)) (node (lf 958517) (lf 122058139484168) (lf 958517) (lf 958517))) (node (node (lf 1433739) (lf 100059182366731) (lf 909828291610361904) (lf 1433739)) (node (lf 4362477609) (lf 8412580074508629049372) (lf 4362477609) (lf 4362477609)) (node (lf 65427317907479) (lf 981896874993221704) (lf 65427317907479) (lf 65427317907479)) (node (lf 3227913) (lf 1044923083875680268) (lf 3227913) (lf 3227913))) (node (node (lf 85232590831888008332066826) (lf 1008918475777507404) (lf 127558247759942) (lf 85232590831888008332066826)) (node (lf 105015911276715) (lf 8456306728) (lf 105015911276715) (lf 105015911276715)) (node (lf 12986944728738600517664) (lf 15570214920) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3473717) (lf 855765297758978068) (lf 3473717) (lf 3473717))) (node (node (lf 1318945) (lf 704556) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595480224) (lf 123151745466412) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 136904835916005) (lf 82468740972552) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457381) (lf 828753601236353050) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1105927) (lf 15033491552) (lf 127554355249188) (lf 1105927)) (node (lf 10994520702001000833034) (lf 16644030584) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1695823) (lf 8265060179407863906358) (lf 1695823) (lf 1695823)) (node (lf 1693419988264583256) (lf 111056043720712) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5435957257) (lf 102258474123275) (lf 1044953872617635888) (lf 5435957257)) (node (lf 12550824099) (lf 9150593952646429409308) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825608357357961290) (lf 1117015860944044104) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195157) (lf 1044928581433901068) (lf 3195157) (lf 3195157))) (node (node (lf 1286173) (lf 1026940568519524363) (lf 1286173) (lf 1286173)) (node (lf 69823350956091) (lf 125352782102568) (lf 69823350956091) (lf 69823350956091)) (node (lf 6778806307) (lf 101166210834470) (lf 6778806307) (lf 6778806307)) (node (lf 3473729) (lf 693636811356061718) (lf 3473729) (lf 3473729))) (node (node (lf 123705863938193) (lf 15435874356) (lf 123705863938193) (lf 123705863938193)) (node (lf 55530236715075) (lf 918834384642424884) (lf 55530236715075) (lf 55530236715075)) (node (lf 130857723052202) (lf 747685501624123400) (lf 130857723052202) (lf 130857723052202)) (node (lf 3375481) (lf 909828290133966874) (lf 3375481) (lf 3375481)))) (node (node (node (lf 614411) (lf 85766739034123) (lf 909828290939273254) (lf 614411)) (node (lf 11068532857727317475340) (lf 85766739165212) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436448841) (lf 864793387868880954) (lf 5436448841) (lf 5436448841)) (node (lf 1007707) (lf 6124985642184786214924) (lf 1007707) (lf 1007707))) (node (node (lf 10403094675) (lf 1008906381149601846) (lf 118759604551750) (lf 10403094675)) (node (lf 105015777091735) (lf 102258474123304) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510321741) (lf 119855223881814) (lf 6510321741) (lf 6510321741)) (node (lf 3178785) (lf 972854491232206860) (lf 3178785) (lf 3178785))) (node (node (lf 103914386186381) (lf 10469408796) (lf 103914386186381) (lf 103914386186381)) (node (lf 105015911309487) (lf 1026920777309929516) (lf 105015911309487) (lf 105015911309487)) (node (lf 13134604257418382180388) (lf 747674506507681800) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3244363) (lf 792716003158392854) (lf 3244363) (lf 3244363))) (node (node (lf 11476967587) (lf 123157785346106) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 1026926274868150324) (lf 56630687899719) (lf 56630687899719)) (node (lf 8523735119) (lf 90164651393032) (lf 8523735119) (lf 8523735119)) (node (lf 3359103) (lf 747685504442744864) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 7969786161343779700768) (lf 155653)) (node (lf 15235080355) (lf 12885491776) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 119852807815220) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407076245678) (lf 765703198936973320) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1155085) (lf 1026906483658555403) (lf 1071957877524906022) (lf 1155085)) (node (lf 4228259887) (lf 1035913683047645212) (lf 4228259887) (lf 4228259887)) (node (lf 5436416017) (lf 102263037689914) (lf 5436416017) (lf 5436416017)) (node (lf 893021) (lf 7231790286609372577804) (lf 893021) (lf 893021))) (node (node (lf 14161207443) (lf 100064014286859) (lf 122058139484240) (lf 14161207443)) (node (lf 105015642841239) (lf 119852807651368) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825498701915) (lf 125352782102614) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195173) (lf 675621312663830548) (lf 3195173) (lf 3195173))) (node (node (lf 720662262378037388) (lf 112160655638556) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 864796144299262110) (lf 918836583665713196) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 128108474179749) (lf 76970511663112) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490125) (lf 972878684648833046) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1204359) (lf 1138728) (lf 828753601907441700) (lf 1204359)) (node (lf 125355399856260) (lf 1032264) (lf 125355399856260) (lf 125355399856260)) (node (lf 12175256455500754599946) (lf 1026940568519524404) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 679987) (lf 96761721257992) (lf 679987) (lf 679987))) (node (node (lf 385041) (lf 5771689995) (lf 1071984265803972646) (lf 385041)) (node (lf 16040452263) (lf 8264961085922410414108) (lf 16040452263) (lf 16040452263)) (node (lf 14497235140) (lf 1026926274868215872) (lf 14497235140) (lf 14497235140)) (node (lf 3187075) (lf 693631313126834188) (lf 3187075) (lf 3187075))) (node (node (lf 10256777031044682629126) (lf 105561572507659) (lf 127556502732868) (lf 10256777031044682629126)) (node (lf 136352328261814) (lf 1008908577555300392) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610177917086) (lf 1117018060370149476) (lf 122610177917086) (lf 122610177917086)) (node (lf 3440941) (lf 738671707447132180) (lf 3440941) (lf 3440941))) (node (node (lf 10805829787) (lf 15033172008) (lf 10805829787) (lf 10805829787)) (node (lf 141300197744817) (lf 123151745351724) (lf 141300197744817) (lf 141300197744817)) (node (lf 135805726957799) (lf 81369229328392) (lf 135805726957799) (lf 135805726957799)) (node (lf 3244383) (lf 6125039693076896153626) (lf 3244383) (lf 3244383)))) (node (node (node (lf 2483134469) (lf 589835) (lf 101166076182564) (lf 2483134469)) (node (lf 1035927981531652230) (lf 136354072559706) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 100344827939109294114947140) (lf 864791188845625398) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8121147447) (lf 127556100014088) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433759) (lf 9328721964) (lf 855780690921766960) (lf 1433759)) (node (lf 105564995960976) (lf 1026906483658915868) (lf 105564995960976) (lf 105564995960976)) (node (lf 53332287348809) (lf 119852807929928) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195149) (lf 828753600296828940) (lf 3195149) (lf 3195149))) (node (node (lf 120407194837147) (lf 1117004865827602443) (lf 127558247759952) (lf 120407194837147)) (node (lf 855787295844221082) (lf 1035940071326973992) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123710025179297) (lf 81371712847892) (lf 123710025179297) (lf 123710025179297)) (node (lf 3359035) (lf 972858889278636052) (lf 3359035) (lf 3359035))) (node (node (lf 53330676293661) (lf 16643981356) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033730115) (lf 1117012562409111596) (lf 5033730115) (lf 5033730115)) (node (lf 16644907238) (lf 747682203089190920) (lf 16644907238) (lf 16644907238)) (node (lf 3285391) (lf 8191102050933888303130) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1237127) (lf 15436177510) (lf 1044957170347261988) (lf 1237127)) (node (lf 837765199679471754) (lf 85766739132444) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5302214727) (lf 1008906378532274230) (lf 5302214727) (lf 5302214727)) (node (lf 136905775456441) (lf 15569911816) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11879456909) (lf 5771788299) (lf 104465953325118) (lf 11879456909)) (node (lf 11363716796102272647188) (lf 102258474057768) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610245066955) (lf 8265123241897275113548) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277079) (lf 1044931879968833548) (lf 3277079) (lf 3277079))) (node (node (lf 51129237069845) (lf 1026943867054456843) (lf 51129237069845) (lf 51129237069845)) (node (lf 69823216705591) (lf 119852807651372) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789603) (lf 104461457031230) (lf 15369789603) (lf 15369789603)) (node (lf 3195205) (lf 6493992586751244533782) (lf 3195205) (lf 3195205))) (node (node (lf 1008911880453079196) (lf 12214403126) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13758931139) (lf 100064014286900) (lf 13758931139) (lf 13758931139)) (node (lf 893005) (lf 909815090625380360) (lf 893005) (lf 893005)) (node (lf 3506553) (lf 999883785980395546) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 286731) (lf 9060057099) (lf 882793492593016864) (lf 286731)) (node (lf 1351717) (lf 123158187999296) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 136347495497780) (lf 48933703852103) (lf 48933703852103)) (node (lf 202317522370640) (lf 882796790993436680) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 81000833945388945089052676) (lf 85770362912779) (lf 882796791798988838) (lf 81000833945388945089052676)) (node (lf 7449468971) (lf 864776894657495068) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 1008908577555529786) (lf 6107619411) (lf 6107619411)) (node (lf 1941693) (lf 7969660049559096819724) (lf 1941693) (lf 1941693))) (node (node (lf 1220629) (lf 1026922976333217803) (lf 104458973921342) (lf 1220629)) (node (lf 135802505322647) (lf 837769590141796392) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825364451415) (lf 8486511200076538052698) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260711) (lf 828747003763834900) (lf 3260711) (lf 3260711))) (node (node (lf 846764701413179532) (lf 126454307012636) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 35738356162593) (lf 1026922976333217836) (lf 35738356162593) (lf 35738356162593)) (node (lf 1062975421309026468) (lf 127552744161288) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3244369) (lf 8191210135125922136086) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335435) (lf 1105972) (lf 7969741127546529169444) (lf 1335435)) (node (lf 30239724216359) (lf 125358016593996) (lf 30239724216359) (lf 30239724216359)) (node (lf 14698520779) (lf 1026943867054456884) (lf 14698520779) (lf 14698520779)) (node (lf 2023603) (lf 127555160375304) (lf 2023603) (lf 2023603))) (node (node (lf 81605370723245044590002182) (lf 125351036780555) (lf 1044931881982099498) (lf 81605370723245044590002182)) (node (lf 3288719405) (lf 7527109337371195686940) (lf 3288719405) (lf 3288719405)) (node (lf 14497120404) (lf 8412634137495366893632) (lf 14497120404) (lf 14497120404)) (node (lf 3350935) (lf 8781343810401557757964) (lf 3350935) (lf 3350935))) (node (node (lf 86871553228934) (lf 119852807815179) (lf 1044953873959813188) (lf 86871553228934)) (node (lf 11585104751532957909034) (lf 1026926274868150312) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690018337) (lf 81372115009544) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178801) (lf 747678906701889556) (lf 3178801) (lf 3178801))) (node (node (lf 10671579287) (lf 1032232) (lf 10671579287) (lf 10671579287)) (node (lf 106115557105825) (lf 112155958018092) (lf 106115557105825) (lf 106115557105825)) (node (lf 135805726941351) (lf 693636807732150280) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408225) (lf 7969714100451206758426) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000375941) (lf 1106006) (lf 127555698196516) (lf 10000375941)) (node (lf 26940786663433) (lf 136354475212896) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886871749) (lf 918834384642572342) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986798679) (lf 999906875724562440) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187857) (lf 119852807585803) (lf 7969876242132420296752) (lf 1187857)) (node (lf 3691421747) (lf 8486421093999130017820) (lf 3691421747) (lf 3691421747)) (node (lf 1549291054346977352) (lf 136347495612488) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3162383) (lf 6494019602851450667020) (lf 3162383) (lf 3162383))) (node (node (lf 120409073901723) (lf 125351037157387) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953559227) (lf 1026940568519524392) (lf 12953559227) (lf 12953559227)) (node (lf 123709958062240) (lf 909811795379175450) (lf 123709958062240) (lf 123709958062240)) (node (lf 3506491) (lf 999880487445594132) (lf 3506491) (lf 3506491))) (node (node (lf 87046201075363972919820304) (lf 12885426228) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 6644359235) (lf 123153758814252) (lf 6644359235) (lf 6644359235)) (node (lf 16040960171) (lf 882790193923571720) (lf 16040960171) (lf 16040960171)) (node (lf 3441009) (lf 828759098794573850) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9740205138888510980100) (lf 16644137080) (lf 792724798580326438) (lf 9740205138888510980100)) (node (lf 59926403964965) (lf 1026906483658653724) (lf 59926403964965) (lf 59926403964965)) (node (lf 14966972619) (lf 8486484158687564480566) (lf 14966972619) (lf 14966972619)) (node (lf 136904835801273) (lf 1071975465952673800) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1543675923) (lf 125353654517812) (lf 107764488126532) (lf 1543675923)) (node (lf 34638307581975) (lf 5771722792) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060489244874) (lf 8412724216084984234060) (lf 122060489244874) (lf 122060489244874)) (node (lf 3195163) (lf 127555697999884) (lf 3195163) (lf 3195163))) (node (node (lf 51129237020685) (lf 123153758814219) (lf 51129237020685) (lf 51129237020685)) (node (lf 96111964126363120197550110) (lf 8456142892) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1859779) (lf 111058526797898) (lf 1859779) (lf 1859779)) (node (lf 3260743) (lf 6494001593950499291158) (lf 3260743) (lf 3260743))) (node (node (lf 1335331) (lf 136351656640566) (lf 1335331) (lf 1335331)) (node (lf 13758931077) (lf 981886979388424244) (lf 13758931077) (lf 13758931077)) (node (lf 7315497005) (lf 127554086502408) (lf 7315497005) (lf 7315497005)) (node (lf 3375485) (lf 999883785980477466) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 548899) (lf 123154362793995) (lf 87966299504672) (lf 548899)) (node (lf 55528357437477) (lf 12885934144) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120437257) (lf 1026932871938015284) (lf 44535120437257) (lf 44535120437257)) (node (lf 202317387923504) (lf 999890383049900040) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 112710479093893) (lf 9328558120) (lf 972868784883286054) (lf 112710479093893)) (node (lf 11879702699) (lf 1008892084880834588) (lf 11879702699) (lf 11879702699)) (node (lf 1728707) (lf 9150566947541339553850) (lf 1728707) (lf 1728707)) (node (lf 14093884496544902529086) (lf 6272568601973985820684) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1243008891726479364) (lf 918839882200645643) (lf 972881979022901310) (lf 1243008891726479364)) (node (lf 9076626847213796245654) (lf 981884780365135912) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 105785658228184424395685918) (lf 1026940570264436826) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3457321) (lf 1044919785877618708) (lf 3457321) (lf 3457321))) (node (node (lf 4228128799) (lf 426024) (lf 4228128799) (lf 4228128799)) (node (lf 175926222913568) (lf 918839882200645676) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029808136231) (lf 738671705165299720) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178841) (lf 82468741365782) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597603) (lf 12214951990) (lf 7453250307880231714852) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 15033172054) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 125352782102580) (lf 1679437) (lf 1679437)) (node (lf 135255098540210) (lf 111063023042568) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1433745) (lf 8456044555) (lf 855785096081817648) (lf 1433745)) (node (lf 3288703017) (lf 7527136358968959959068) (lf 3288703017) (lf 3288703017)) (node (lf 52232641470487) (lf 9150566950839874437184) (lf 52232641470487) (lf 52232641470487)) (node (lf 3383707) (lf 828750301761896460) (lf 3383707) (lf 3383707))) (node (node (lf 1269787) (lf 112155958018059) (lf 15569911878) (lf 1269787)) (node (lf 105016045559963) (lf 5771952168) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332555735073) (lf 111058526748680) (lf 53332555735073) (lf 53332555735073)) (node (lf 3375413) (lf 792714903646765076) (lf 3375413) (lf 3375413))) (node (node (lf 14966579351) (lf 12885426220) (lf 14966579351) (lf 14966579351)) (node (lf 141300197630113) (lf 1117004865827602476) (lf 141300197630113) (lf 141300197630113)) (node (lf 1108013067185963174) (lf 101165136265224) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3375461) (lf 738675005982015514) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221666949) (lf 14630838362) (lf 882795692287361060) (lf 13221666949)) (node (lf 1400875) (lf 15301853284) (lf 1400875) (lf 1400875)) (node (lf 129756131049612) (lf 100064014434358) (lf 129756131049612) (lf 129756131049612)) (node (lf 16577781943) (lf 122052099489800) (lf 16577781943) (lf 16577781943))) (node (node (lf 5435957261) (lf 8456077323) (lf 127555160555568) (lf 5435957261)) (node (lf 12550856883) (lf 8412697168098940895260) (lf 12550856883) (lf 12550856883)) (node (lf 1794139) (lf 1117012562409111624) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 7453250294686092181516) (lf 3293455) (lf 3293455))) (node (node (lf 8043618172539944263818) (lf 8456421387) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564735) (lf 123153758814248) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 90168208523300) (lf 1859683) (lf 1859683)) (node (lf 3375425) (lf 6272586621870053474326) (lf 3375425) (lf 3375425))) (node (node (lf 123705863954589) (lf 14630469684) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161633475) (lf 126452293746732) (lf 14161633475) (lf 14161633475)) (node (lf 15235375275) (lf 127553683800072) (lf 15235375275) (lf 15235375275)) (node (lf 3359091) (lf 8781442897289941483546) (lf 3359091) (lf 3359091)))) (node (node (node (lf 106507) (lf 819740897712504843) (lf 855785095410728998) (lf 106507)) (node (lf 11068532859376786292772) (lf 819740897712635932) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5436465229) (lf 1008906380545622070) (lf 5436465229) (lf 5436465229)) (node (lf 1121531562716496056) (lf 5682263784414951669772) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 3422740499) (lf 918834384642424843) (lf 127556503666756) (lf 3422740499)) (node (lf 101717107957927) (lf 136347495268392) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321755) (lf 1026940568519524438) (lf 6510321755) (lf 6510321755)) (node (lf 3326235) (lf 972854491232124940) (lf 3326235) (lf 3326235))) (node (node (lf 103914654638235) (lf 136347898544139) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691405487) (lf 918834384642424876) (lf 106115691405487) (lf 106115691405487)) (node (lf 13134604257418382426148) (lf 693631310173929480) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3490121) (lf 7969741119849947774998) (lf 3490121) (lf 3490121))) (node (node (lf 3422871587) (lf 112162668904506) (lf 3422871587) (lf 3422871587)) (node (lf 47833655337027) (lf 918839882200645684) (lf 47833655337027) (lf 47833655337027)) (node (lf 1957999) (lf 101166075904008) (lf 1957999) (lf 1957999)) (node (lf 3473789) (lf 1044925284241145888) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1204357) (lf 10470121500) (lf 127554086895648) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 15033172040) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12101460473106039078920) (lf 123151745466420) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1007715) (lf 93463186325512) (lf 1007715) (lf 1007715))) (node (node (lf 918820095555379338) (lf 105557411561483) (lf 999890383050244134) (lf 918820095555379338)) (node (lf 11745452199) (lf 6863008536317934354460) (lf 11745452199) (lf 11745452199)) (node (lf 14564352197) (lf 1026922978078392378) (lf 14564352197) (lf 14564352197)) (node (lf 17249018049) (lf 6051225687487578062860) (lf 17249018049) (lf 17249018049))) (node (node (lf 85771907383428) (lf 1008911878707740736) (lf 1044957172092092478) (lf 85771907383428)) (node (lf 12886417590) (lf 102259413696552) (lf 12886417590) (lf 12886417590)) (node (lf 1008928926708908190) (lf 1026943868799320160) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260715) (lf 720657308937617428) (lf 3260715) (lf 3260715))) (node (node (lf 6375596059) (lf 589864) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389105) (lf 105561572507692) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208400238163494748198) (lf 855765297221763080) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3440987) (lf 972859988790345750) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409359877) (lf 12886007872) (lf 792723699068698660) (lf 1409359877)) (node (lf 127005875298467) (lf 1032278) (lf 127005875298467) (lf 127005875298467)) (node (lf 51132727140421) (lf 7527109351664846848054) (lf 51132727140421) (lf 51132727140421)) (node (lf 2023543) (lf 15570763784) (lf 2023543) (lf 2023543))) (node (node (lf 1695883) (lf 102258474057735) (lf 101166881570864) (lf 1695883)) (node (lf 91880723694654925561987088) (lf 864776898818342940) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 65426780905495) (lf 1008918473160097864) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260681) (lf 6272631652368769122316) (lf 3260681) (lf 3260681))) (node (node (lf 85232590957989897477251082) (lf 1008918473160097803) (lf 130857453862982) (lf 85232590957989897477251082)) (node (lf 105015911276699) (lf 112155958018088) (lf 105015911276699) (lf 105015911276699)) (node (lf 12986944728738600452128) (lf 15570264072) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522869) (lf 882786895523250196) (lf 3522869) (lf 3522869))) (node (node (lf 35736342749213) (lf 14630469676) (lf 35736342749213) (lf 35736342749213)) (node (lf 9445602264933327044768) (lf 125351037157420) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136355080093924) (lf 972859988789870600) (lf 136355080093924) (lf 136355080093924)) (node (lf 3539301) (lf 7231871359099246788634) (lf 3539301) (lf 3539301)))) (node (node (node (lf 73735) (lf 15033171979) (lf 1044946175230820388) (lf 73735)) (node (lf 10994520702000933650442) (lf 85764860084252) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436465227) (lf 8412634131997808754742) (lf 5436465227) (lf 5436465227)) (node (lf 206716307161204) (lf 972888576092618760) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 3288604689) (lf 102263909990452) (lf 8781623053369664536624) (lf 3288604689)) (node (lf 12550824083) (lf 8486529180390187106332) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357961242) (lf 123153758814280) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227925) (lf 7010555458514021908492) (lf 3227925) (lf 3227925))) (node (node (lf 18143888236565) (lf 1117012562409111559) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823350956087) (lf 105557411659820) (lf 69823350956087) (lf 69823350956087)) (node (lf 6913024035) (lf 909820591472197674) (lf 6913024035) (lf 6913024035)) (node (lf 3506497) (lf 1044919786011836438) (lf 3506497) (lf 3506497))) (node (node (lf 123708011454621) (lf 16643981364) (lf 123708011454621) (lf 123708011454621)) (node (lf 55530505150531) (lf 100061329932340) (lf 55530505150531) (lf 55530505150531)) (node (lf 129757540335786) (lf 792721498568917000) (lf 129757540335786) (lf 129757540335786)) (node (lf 3408249) (lf 101165405175834) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1155211) (lf 85767678558219) (lf 101166210482214) (lf 1155211)) (node (lf 11068532859376786243596) (lf 918820090991181852) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6510223437) (lf 7527136375461634375738) (lf 6510223437) (lf 6510223437)) (node (lf 1007675) (lf 6272559594774731063308) (lf 1007675) (lf 1007675))) (node (node (lf 12013707411) (lf 1008906378532012043) (lf 122058139484230) (lf 12013707411)) (node (lf 101717107859607) (lf 105557411659816) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321693) (lf 1026943867054456918) (lf 6510321693) (lf 6510321693)) (node (lf 3211553) (lf 1044953870201716748) (lf 3211553) (lf 3211553))) (node (node (lf 88521223348365) (lf 100066027552796) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911309471) (lf 1035927976698888236) (lf 105015911309471) (lf 105015911309471)) (node (lf 128108474425541) (lf 765688905285599240) (lf 128108474425541) (lf 128108474425541)) (node (lf 3342667) (lf 7969786155846221561878) (lf 3342667) (lf 3342667))) (node (node (lf 12013838499) (lf 125356808634426) (lf 12013838499) (lf 12013838499)) (node (lf 56630687883331) (lf 1035933474257109044) (lf 56630687883331) (lf 56630687883331)) (node (lf 8523735087) (lf 90165322481672) (lf 8523735087) (lf 8523735087)) (node (lf 3383707) (lf 7969741125347505913888) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 286725) (lf 3539327) (lf 101165807747104) (lf 286725)) (node (lf 12013887651) (lf 112163071557696) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 123151745351732) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449976913) (lf 792724797103849480) (lf 7449976913) (lf 7449976913))) (node (node (lf 42334217707533) (lf 1116978478555529244) (lf 855775193363628070) (lf 42334217707533)) (node (lf 7449485359) (lf 85770363043868) (lf 7449485359) (lf 7449485359)) (node (lf 6510223377) (lf 8043699252721969889338) (lf 6510223377) (lf 6510223377)) (node (lf 1711434936395595868) (lf 666609715362562060) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 12013756563) (lf 864793387331960843) (lf 15570763856) (lf 12013756563)) (node (lf 100617327796375) (lf 123151745187880) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825498701911) (lf 126452293746774) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162407) (lf 675621313334919188) (lf 3162407) (lf 3162407))) (node (node (lf 846764701413228692) (lf 10469687324) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 864796144030826654) (lf 102260353220652) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 130307497435301) (lf 909804095508938760) (lf 130307497435301) (lf 130307497435301)) (node (lf 3539277) (lf 1071957876451164182) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1335431) (lf 1105964) (lf 7010510435711887654948) (lf 1335431)) (node (lf 125355399856260) (lf 13690912844) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410416455883) (lf 1035947767908483124) (lf 120410416455883) (lf 120410416455883)) (node (lf 111830139851395718072385586) (lf 96762392346632) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 253963) (lf 119852807553035) (lf 7010555475006696325162) (lf 253963)) (node (lf 16040583343) (lf 8412535038512355262492) (lf 16040583343) (lf 16040583343)) (node (lf 14497235092) (lf 1116998268757803072) (lf 14497235092) (lf 14497235092)) (node (lf 3195139) (lf 7453178237092054122508) (lf 3195139) (lf 3195139))) (node (node (lf 10256777044239291965446) (lf 5771952135) (lf 972885277557784644) (lf 10256777044239291965446)) (node (lf 16644571321) (lf 102263037575208) (lf 16644571321) (lf 16644571321)) (node (lf 1843297) (lf 76973665779720) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 738671708118220820) (lf 3457325) (lf 3457325))) (node (node (lf 10805829783) (lf 15301640232) (lf 10805829783) (lf 10805829783)) (node (lf 141300197744801) (lf 125351037042732) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407277777063) (lf 972858889278226440) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277151) (lf 6272613645666841002010) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630618117) (lf 1138760) (lf 101166076264484) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 14630764634) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827939109294114947084) (lf 7527136373262611120182) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523800679) (lf 107756837699592) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695903) (lf 112155286667275) (lf 1044939578966261808) (lf 1695903)) (node (lf 105564995960976) (lf 8043699236229295472668) (lf 105564995960976) (lf 105564995960976)) (node (lf 66526963769431) (lf 123151745466440) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244301) (lf 747674508655378444) (lf 3244301) (lf 3244301))) (node (node (lf 102814874558611) (lf 112158642372619) (lf 1044957173836922968) (lf 102814874558611)) (node (lf 855787295844155546) (lf 112158642372648) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 141302345490593) (lf 81372115501076) (lf 141302345490593) (lf 141302345490593)) (node (lf 3391803) (lf 127553281507348) (lf 3391803) (lf 3391803))) (node (node (lf 10625612834976808796176) (lf 1032236) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 6644342851) (lf 119855223881772) (lf 6644342851) (lf 6644342851)) (node (lf 16644907236) (lf 765696601867108360) (lf 16644907236) (lf 16644907236)) (node (lf 3309935) (lf 6494019610548032061466) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1368199) (lf 16643981319) (lf 1071984265669754916) (lf 1368199)) (node (lf 26941055131685) (lf 918820090991149084) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 100064014549046) (lf 6375989319) (lf 6375989319)) (node (lf 136905775325369) (lf 130849266335752) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11879587985) (lf 119855827861556) (lf 972881985465417790) (lf 11879587985)) (node (lf 1387172460461588500) (lf 105557411594280) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610245066907) (lf 8412697194487219961932) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293463) (lf 101164465651724) (lf 3293463) (lf 3293463))) (node (node (lf 18143888187405) (lf 1117015861950873696) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216705567) (lf 123151745187884) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892579) (lf 107760394567748) (lf 1892579) (lf 1892579)) (node (lf 3162439) (lf 738672806958759958) (lf 3162439) (lf 3162439))) (node (node (lf 8265006124671624773776) (lf 12214517814) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125907840311491) (lf 864793387331960884) (lf 125907840311491) (lf 125907840311491)) (node (lf 892973) (lf 87966299193352) (lf 892973) (lf 892973)) (node (lf 3539321) (lf 127553684160538) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548875) (lf 100064618266635) (lf 882793493264105504) (lf 548875)) (node (lf 29140078338083) (lf 125357211287616) (lf 29140078338083) (lf 29140078338083)) (node (lf 44535120453641) (lf 8456306740) (lf 44535120453641) (lf 44535120453641)) (node (lf 202317522370608) (lf 91264163037192) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 81000834017446539126980612) (lf 9060057128) (lf 7969876236634862157862) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 85766739230748) (lf 4228243495) (lf 4228243495)) (node (lf 5839151171) (lf 1026922976333447226) (lf 5839151171) (lf 5839151171)) (node (lf 17181802684) (lf 8191020978444014092300) (lf 17181802684) (lf 17181802684))) (node (node (lf 29139004465171) (lf 1116994970222805003) (lf 972881979022819390) (lf 29139004465171)) (node (lf 7010591510958326464662) (lf 864791188308672552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825364418639) (lf 9150593986731289870426) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309863) (lf 693635711173345300) (lf 3309863) (lf 3309863))) (node (node (lf 1302559) (lf 136349911810076) (lf 1302559) (lf 1302559)) (node (lf 175926223028272) (lf 1035930175722176556) (lf 175926223028272) (lf 175926223028272)) (node (lf 1062977070777794724) (lf 675621309442588680) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3342673) (lf 882787995034877974) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597579) (lf 425995) (lf 1044926384021225508) (lf 1597579)) (node (lf 56628540153895) (lf 136353133035596) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698537163) (lf 123153758814260) (lf 14698537163) (lf 14698537163)) (node (lf 1859795) (lf 104465953177608) (lf 1859795) (lf 1859795))) (node (node (lf 1187979) (lf 136348502523944) (lf 909828291207708714) (lf 1187979)) (node (lf 35737416622121) (lf 8043618171436002656284) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232775721031) (lf 105561572687936) (lf 52232775721031) (lf 52232775721031)) (node (lf 3449251) (lf 6051252709085342334988) (lf 3449251) (lf 3449251))) (node (node (lf 100065692762246) (lf 125351037042699) (lf 127556905418822) (lf 100065692762246)) (node (lf 11585104751532957909018) (lf 1116998268757737512) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332689952801) (lf 90168208162824) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211569) (lf 747678907372978196) (lf 3211569) (lf 3211569))) (node (node (lf 12819095707) (lf 426028) (lf 12819095707) (lf 12819095707)) (node (lf 106115288670369) (lf 981896874993221676) (lf 106115288670369) (lf 106115288670369)) (node (lf 1108016365787996386) (lf 738672804676943880) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3440993) (lf 1044923084815204378) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074117765) (lf 704523) (lf 855774093852000292) (lf 11074117765)) (node (lf 26940786647049) (lf 15033417824) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713566560397) (lf 100061330079798) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798647) (lf 127556502716424) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140957193) (lf 123151745122315) (lf 96762392526896) (lf 1140957193)) (node (lf 3959857203) (lf 9150503880653881835548) (lf 3959857203) (lf 3959857203)) (node (lf 12691900407449987498056) (lf 8456421448) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3211535) (lf 828755799320117260) (lf 3211535) (lf 3211535))) (node (node (lf 120409073868947) (lf 136348502523990) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107357) (lf 1117012562409111592) (lf 12685107357) (lf 12685107357)) (node (lf 1153045214564909216) (lf 84670247731226) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3522875) (lf 127553281589268) (lf 3522875) (lf 3522875))) (node (node (lf 10625756967207516225552) (lf 589876) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13624713411) (lf 1035953265466703916) (lf 13624713411) (lf 13624713411)) (node (lf 15906463915) (lf 84667093172232) (lf 15906463915) (lf 15906463915)) (node (lf 3457393) (lf 792718201510559770) (lf 3457393) (lf 3457393)))) (node (node (node (lf 79791760605864921497911300) (lf 1106046) (lf 792724799251415078) (lf 79791760605864921497911300)) (node (lf 26941055082509) (lf 1035913683047612444) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 9150566945342316298294) (lf 16040714443) (lf 16040714443)) (node (lf 1153058410315186392) (lf 127558247759880) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1812111379) (lf 136347495333899) (lf 107764488208452) (lf 1812111379)) (node (lf 65424633159703) (lf 119852807585832) (lf 65424633159703) (lf 65424633159703)) (node (lf 122060489244826) (lf 9150593979034708475980) (lf 122060489244826) (lf 122060489244826)) (node (lf 3244315) (lf 855760899712466956) (lf 3244315) (lf 3244315))) (node (node (lf 10478164980977407000588) (lf 1117018060974129252) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 96114251527134608588390430) (lf 837769590141796396) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1859747) (lf 118755510911056) (lf 1859747) (lf 1859747)) (node (lf 3293511) (lf 828753600967917590) (lf 3293511) (lf 3293511))) (node (node (lf 2617548835) (lf 12214845494) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 1035930175722176564) (lf 125907840311429) (lf 125907840311429)) (node (lf 1941733) (lf 747687700647411720) (lf 1941733) (lf 1941733)) (node (lf 3391869) (lf 1071941381092147226) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348502523915) (lf 972865486348402720) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 13690830920) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933166948361) (lf 1035940071326974004) (lf 48933166948361) (lf 48933166948361)) (node (lf 1007735) (lf 127554489204744) (lf 1007735) (lf 1007735))) (node (node (lf 702640716170477700) (lf 100059182333963) (lf 999890383050162214) (lf 702640716170477700)) (node (lf 11879702695) (lf 1026906483658752028) (lf 11879702695) (lf 11879702695)) (node (lf 1728659) (lf 981886981804605498) (lf 1728659) (lf 1728659)) (node (lf 14093884496544902398014) (lf 675616914617319436) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1243022085866012676) (lf 105562176667712) (lf 127556100161598) (lf 1243022085866012676)) (node (lf 9076653869361651826838) (lf 1008906378532012072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025195727) (lf 1035947769519194202) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162411) (lf 6051252713483388846100) (lf 3162411) (lf 3162411))) (node (node (lf 6375612447) (lf 12214255656) (lf 6375612447) (lf 6375612447)) (node (lf 106115691421881) (lf 981890277923356716) (lf 106115691421881) (lf 106115691421881)) (node (lf 65427854647335) (lf 747678904554258440) (lf 65427854647335) (lf 65427854647335)) (node (lf 3277145) (lf 972859988790263830) (lf 3277145) (lf 3277145)))) (node (node (node (lf 7158066364012550996100) (lf 12483354682) (lf 1044928583044513828) (lf 7158066364012550996100)) (node (lf 88859811120685952419553286) (lf 15301640278) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388921925) (lf 1117019159478976564) (lf 44535388921925) (lf 44535388921925)) (node (lf 991349) (lf 12348686344) (lf 991349) (lf 991349))) (node (node (lf 1695889) (lf 3490021387) (lf 882806693846089776) (lf 1695889)) (node (lf 4362477613) (lf 8043645193033766928412) (lf 4362477613) (lf 4362477613)) (node (lf 47834326425623) (lf 1026926276613275712) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178761) (lf 720652910891106316) (lf 3178761) (lf 3178761))) (node (node (lf 50031738724379) (lf 981896874993221643) (lf 999917870841004102) (lf 50031738724379)) (node (lf 103916399648939) (lf 125351037042728) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332287299617) (lf 111058929401864) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391797) (lf 101165002440724) (lf 3391797) (lf 3391797))) (node (node (lf 14966841503) (lf 589868) (lf 14966841503) (lf 14966841503)) (node (lf 7121298999747529801888) (lf 112158642372652) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1108016365787996326) (lf 882787994900283400) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3391845) (lf 7453223280784909303834) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221798021) (lf 14630469643) (lf 90165322760228) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 136354877866086) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062962225558880396) (lf 918834385313693750) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 136356019617974) (lf 15569829896) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 2214731785) (lf 100059182432267) (lf 972874282441506864) (lf 2214731785)) (node (lf 12282388643) (lf 9150566931048665137180) (lf 12282388643) (lf 12282388643)) (node (lf 52233044189211) (lf 119855223881800) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326223) (lf 7969759128750899150860) (lf 3326223) (lf 3326223))) (node (node (lf 8043618171440365453450) (lf 1008926169741606923) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738356244535) (lf 1035953265466703912) (lf 35738356244535) (lf 35738356244535)) (node (lf 6913040483) (lf 127554355683364) (lf 6913040483) (lf 6913040483)) (node (lf 3408193) (lf 693636810684973078) (lf 3408193) (lf 3408193))) (node (node (lf 123708011454623) (lf 15033172020) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235375299) (lf 136347898544172) (lf 15235375299) (lf 15235375299)) (node (lf 130857723248842) (lf 1071941381091704840) (lf 130857723248842) (lf 130857723248842)) (node (lf 3424627) (lf 855785094605422618) (lf 3424627) (lf 3424627)))) (node (node (node (lf 221195) (lf 837755296490422283) (lf 882806693175001126) (lf 221195)) (node (lf 90673421184014633310388236) (lf 837755296490553372) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5436465225) (lf 8486529194683838267446) (lf 5436465225) (lf 5436465225)) (node (lf 1153058409375531192) (lf 5903624713299868942348) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 5570224147) (lf 981884780365135883) (lf 111063023042630) (lf 5570224147)) (node (lf 101717107957911) (lf 8456077352) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241869901) (lf 1035947767908483158) (lf 6241869901) (lf 6241869901)) (node (lf 3490077) (lf 127552744636428) (lf 3490077) (lf 3490077))) (node (node (lf 86322065875085) (lf 10469310492) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691405471) (lf 981884780365135916) (lf 106115691405471) (lf 106115691405471)) (node (lf 13134604253569890156580) (lf 720652908340805640) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3162443) (lf 828759098526138390) (lf 3162443) (lf 3162443))) (node (node (lf 6644097059) (lf 12482953274) (lf 6644097059) (lf 6644097059)) (node (lf 47834058006599) (lf 105558888153140) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523735143) (lf 855774093314916360) (lf 8523735143) (lf 8523735143)) (node (lf 3506557) (lf 828753601639006240) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1335429) (lf 327687) (lf 1044953871543894048) (lf 1335429)) (node (lf 11074289796) (lf 15301640264) (lf 11074289796) (lf 11074289796)) (node (lf 1663051) (lf 125351037157428) (lf 1663051) (lf 1663051)) (node (lf 1007667) (lf 127554757672968) (lf 1007667) (lf 1007667))) (node (node (lf 918820095354028164) (lf 112159246352424) (lf 127554489548838) (lf 918820095354028164)) (node (lf 12819226795) (lf 7084369465202851627036) (lf 12819226795) (lf 12819226795)) (node (lf 14564352149) (lf 918839882200711232) (lf 14564352149) (lf 14564352149)) (node (lf 17248821441) (lf 6125012663782550487052) (lf 17248821441) (lf 17248821441))) (node (node (lf 1237015) (lf 1008911876090232843) (lf 107757508804676) (lf 1237015)) (node (lf 136352328261814) (lf 918836583665713192) (lf 136352328261814) (lf 136352328261814)) (node (lf 123160269373598) (lf 1035951068054077536) (lf 123160269373598) (lf 123160269373598)) (node (lf 3309867) (lf 720657309608706068) (lf 3309867) (lf 3309867))) (node (node (lf 4228112407) (lf 13690830888) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389089) (lf 112155286896684) (lf 106115691389089) (lf 106115691389089)) (node (lf 13208400242012120989734) (lf 882786895388639240) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3490139) (lf 999881586957221910) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483101701) (lf 12885426187) (lf 7969786163542802956324) (lf 2483101701)) (node (lf 819750800901554310) (lf 123159932829786) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388872717) (lf 837769592020877366) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523817079) (lf 104458302767112) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302663) (lf 102258474057739) (lf 972878686393663536) (lf 1302663)) (node (lf 105564995960976) (lf 918820090991411228) (lf 105564995960976) (lf 105564995960976)) (node (lf 103367511432038939215151174) (lf 1026932871938015304) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293449) (lf 7010501415318493364236) (lf 3293449) (lf 3293449))) (node (node (lf 85232590957989897410068490) (lf 1008918476045942860) (lf 999917870841004112) (lf 85232590957989897410068490)) (node (lf 105015911211163) (lf 981896874993221672) (lf 105015911211163) (lf 105015911211163)) (node (lf 12986944728738332016672) (lf 666609718516678668) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3359031) (lf 882786896194338836) (lf 3359031) (lf 3359031))) (node (node (lf 53328528793629) (lf 15033172012) (lf 53328528793629) (lf 53328528793629)) (node (lf 9445602263833815416992) (lf 8456421420) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 136355080093924) (lf 999881586956746760) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359079) (lf 747682205236772890) (lf 3359079) (lf 3359079)))) (node (node (node (lf 188423) (lf 15301927012) (lf 972867685371740196) (lf 188423)) (node (lf 11745452195) (lf 85765396955164) (lf 11745452195) (lf 11745452195)) (node (lf 5436465223) (lf 8486421108292781178934) (lf 5436465223) (lf 5436465223)) (node (lf 1693419988264583256) (lf 127556905418760) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5436088337) (lf 105557411659787) (lf 1044957171152568368) (lf 5436088337)) (node (lf 29140480991253) (lf 1026906485403975708) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825608357357895706) (lf 1117018059967332424) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162391) (lf 792710504929165324) (lf 3162391) (lf 3162391))) (node (node (lf 18143888236557) (lf 1117012562409111563) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823350956079) (lf 4832264236) (lf 69823350956079) (lf 69823350956079)) (node (lf 15504023779) (lf 101166881923120) (lf 15504023779) (lf 15504023779)) (node (lf 3522881) (lf 8781343815899115896854) (lf 3522881) (lf 3522881))) (node (node (lf 123708011454609) (lf 1032244) (lf 123708011454609) (lf 123708011454609)) (node (lf 55530505183301) (lf 981884780365135924) (lf 55530505183301) (lf 55530505183301)) (node (lf 130857051963562) (lf 101165807435784) (lf 130857051963562) (lf 130857051963562)) (node (lf 3424633) (lf 882790194058133530) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1269899) (lf 981870486713761803) (lf 972878685722574886) (lf 1269899)) (node (lf 1433647) (lf 981870486713892892) (lf 1433647) (lf 1433647)) (node (lf 5436448785) (lf 864793388808405050) (lf 5436448785) (lf 5436448785)) (node (lf 1007725) (lf 6493920523659648335884) (lf 1007725) (lf 1007725))) (node (node (lf 14161191059) (lf 1008906381418037302) (lf 15570763846) (lf 14161191059)) (node (lf 135802102669479) (lf 4832264232) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241755165) (lf 1035951066443415638) (lf 6241755165) (lf 6241755165)) (node (lf 3244321) (lf 1071984264059142156) (lf 3244321) (lf 3244321))) (node (node (lf 103914654638229) (lf 102265050841116) (lf 103914654638229) (lf 103914654638229)) (node (lf 7084410014100092207262) (lf 100064014286892) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 125909316706469) (lf 792710503452475400) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391821) (lf 8191147084731138834454) (lf 3391821) (lf 3391821))) (node (node (lf 15235063971) (lf 126456320278586) (lf 15235063971) (lf 15235063971)) (node (lf 98530627489893313900199942) (lf 105561572507700) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13503584176538181550126) (lf 972867685371379720) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3408255) (lf 1044926383752790048) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 548869) (lf 1105931) (lf 909828290536620064) (lf 548869)) (node (lf 15235113123) (lf 12885606464) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964805) (lf 125351037042740) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449747505) (lf 101166210138120) (lf 7449747505) (lf 7449747505))) (node (node (lf 42334217805837) (lf 1116978477548142603) (lf 7969849215037097885734) (lf 42334217805837)) (node (lf 3154468903) (lf 819740897712701468) (lf 3154468903) (lf 3154468903)) (node (lf 101553310987325458780586000) (lf 8412634134196832010298) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105581) (lf 7453151215494289850380) (lf 2105581) (lf 2105581))) (node (node (lf 14161240211) (lf 102259413696523) (lf 127557845844056) (lf 14161240211)) (node (lf 105015642742935) (lf 136347495333928) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690001951) (lf 136347898544214) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211559) (lf 6051225691885624573972) (lf 3211559) (lf 3211559))) (node (node (lf 846764701413228684) (lf 119857237147676) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 860289795624386718) (lf 981886979388424236) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1062977070778040516) (lf 76971182751752) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3178833) (lf 855766397270605846) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597575) (lf 360459) (lf 747687702794911780) (lf 1597575)) (node (lf 15302172804) (lf 119860458373196) (lf 15302172804) (lf 15302172804)) (node (lf 13893214411) (lf 1117012562409111604) (lf 13893214411) (lf 13893214411)) (node (lf 2023651) (lf 972874282441244680) (lf 2023651) (lf 2023651))) (node (node (lf 385055) (lf 123154362794024) (lf 792726997603581994) (lf 385055)) (node (lf 1450033) (lf 819740902544556060) (lf 1450033) (lf 1450033)) (node (lf 118761350267028) (lf 105561572573248) (lf 118761350267028) (lf 118761350267028)) (node (lf 3227907) (lf 7969687071156861091852) (lf 3227907) (lf 3227907))) (node (node (lf 84023517546408279781031942) (lf 9060401224) (lf 999906875724660804) (lf 84023517546408279781031942)) (node (lf 1531963) (lf 918839882200645672) (lf 1531963) (lf 1531963)) (node (lf 53332690051153) (lf 76974068432904) (lf 53332690051153) (lf 53332690051153)) (node (lf 3506477) (lf 1044925283435839508) (lf 3506477) (lf 3506477))) (node (node (lf 12819112095) (lf 15435874344) (lf 12819112095) (lf 12819112095)) (node (lf 106115557171377) (lf 136347495497772) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805324288167) (lf 999880487445102600) (lf 135805324288167) (lf 135805324288167)) (node (lf 3318163) (lf 828750302701420570) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 13691314252) (lf 972878685588357156) (lf 2483200005)) (node (lf 26940786663461) (lf 125359358771296) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344827939107644646129676) (lf 864791189785149494) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523800663) (lf 107757508788232) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695919) (lf 9060401196) (lf 882802288686039088) (lf 1695919)) (node (lf 12886352016) (lf 8265060165114212745244) (lf 12886352016) (lf 12886352016)) (node (lf 66526426882121) (lf 125351037157448) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260685) (lf 7969741114352389636108) (lf 3260685) (lf 3260685))) (node (node (lf 120407060603027) (lf 123154362794070) (lf 1071984269159415896) (lf 120407060603027)) (node (lf 846779546229620890) (lf 123151745466408) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 141302345441441) (lf 82471224475670) (lf 141302345441441) (lf 141302345441441)) (node (lf 3440955) (lf 909808493958610964) (lf 3440955) (lf 3440955))) (node (node (lf 10625756950164884652048) (lf 12214255668) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5033746499) (lf 1026943867054456876) (lf 5033746499) (lf 5033746499)) (node (lf 16040960227) (lf 101165404733448) (lf 16040960227) (lf 16040960227)) (node (lf 3375473) (lf 828755800259641370) (lf 3375473) (lf 3375473)))) (node (node (node (lf 40134926016521) (lf 16644104312) (lf 828755801064947750) (lf 40134926016521)) (node (lf 26941055131661) (lf 981870486713860124) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 8265123229802647207990) (lf 7449731143) (lf 7449731143)) (node (lf 141303956185273) (lf 999917870841004040) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 96767761850508) (lf 119852807651339) (lf 999903583229689918) (lf 96767761850508)) (node (lf 1499191) (lf 4832198696) (lf 1499191) (lf 1499191)) (node (lf 122610245001371) (lf 8486484170782192386124) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326231) (lf 972878683977744396) (lf 3326231) (lf 3326231))) (node (node (lf 51129505521685) (lf 1117015860944044043) (lf 51129505521685) (lf 51129505521685)) (node (lf 69823216672815) (lf 125351036878892) (lf 69823216672815) (lf 69823216672815)) (node (lf 15504007363) (lf 7852392518) (lf 15504007363) (lf 15504007363)) (node (lf 3211591) (lf 7969732112650693017622) (lf 3211591) (lf 3211591))) (node (node (lf 1008911880453079184) (lf 119858981978166) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15369543875) (lf 102259413696564) (lf 15369543875) (lf 15369543875)) (node (lf 7315693645) (lf 972865486348091400) (lf 7315693645) (lf 7315693645)) (node (lf 3187075) (lf 1071941381092065306) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286739) (lf 105562176487435) (lf 7969876233336327274528) (lf 286739)) (node (lf 55528894275619) (lf 126456722931776) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933166964745) (lf 981896874993221684) (lf 48933166964745) (lf 48933166964745)) (node (lf 1657385143260282928) (lf 91264834125832) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 86321394720901) (lf 2953117707) (lf 909818389160575014) (lf 86321394720901)) (node (lf 7449468967) (lf 918820090991247388) (lf 7449468967) (lf 7449468967)) (node (lf 5839151123) (lf 102263037804602) (lf 5839151123) (lf 5839151123)) (node (lf 69826438225983) (lf 1044916486805815308) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 29139004465157) (lf 102263037575179) (lf 999903577189695550) (lf 29139004465157)) (node (lf 9076653869361651925158) (lf 100060390408232) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 105784551419033653416149022) (lf 8486529214475047567450) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3408169) (lf 7453178241490100633620) (lf 3408169) (lf 3408169))) (node (node (lf 2214846491) (lf 10470015004) (lf 2214846491) (lf 2214846491)) (node (lf 175926223028256) (lf 102263037575212) (lf 175926223028256) (lf 175926223028256)) (node (lf 1892455) (lf 693635708220506120) (lf 1892455) (lf 1892455)) (node (lf 3359063) (lf 882787995705966614) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335443) (lf 1138740) (lf 7010528450110397169700) (lf 1335443)) (node (lf 30239724199971) (lf 13691240524) (lf 30239724199971) (lf 30239724199971)) (node (lf 14698504387) (lf 1035953265466703924) (lf 14698504387) (lf 14698504387)) (node (lf 1859763) (lf 107764488110088) (lf 1859763) (lf 1859763))) (node (node (lf 1187975) (lf 136347495235595) (lf 101166478917674) (lf 1187975)) (node (lf 3288719401) (lf 8412553052910864777244) (lf 3288719401) (lf 3288719401)) (node (lf 52232775720983) (lf 8265123235300205346880) (lf 52232775720983) (lf 52232775720983)) (node (lf 3482023) (lf 6125039685380314759180) (lf 3482023) (lf 3482023))) (node (node (lf 100066162565254) (lf 136347495497739) (lf 118753162035270) (lf 100066162565254)) (node (lf 11585104751532957843482) (lf 105561572507688) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332555800657) (lf 7852310536) (lf 53332555800657) (lf 53332555800657)) (node (lf 3244337) (lf 7453250299084138692628) (lf 3244337) (lf 3244337))) (node (node (lf 14966579355) (lf 12214255660) (lf 14966579355) (lf 14966579355)) (node (lf 141300197695665) (lf 1008918473160097836) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870068535266394278) (lf 747680004065902600) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490145) (lf 6272631660065350516762) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221601413) (lf 1138774) (lf 1044939578160955428) (lf 13221601413)) (node (lf 1333091880732508196) (lf 126459138850916) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 130305886822541) (lf 1008906378532159542) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712130791) (lf 5369282568) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214731789) (lf 125351036813323) (lf 972874282441424944) (lf 2214731789)) (node (lf 3557187603) (lf 1026906483659030556) (lf 3557187603) (lf 3557187603)) (node (lf 16711950553) (lf 1008926169741606984) (lf 16711950553) (lf 16711950553)) (node (lf 3244303) (lf 7010528436916257636364) (lf 3244303) (lf 3244303))) (node (node (lf 6862900449933387776138) (lf 136347495612427) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953559197) (lf 119855223881768) (lf 12953559197) (lf 12953559197)) (node (lf 140752589668512) (lf 792721503199559712) (lf 140752589668512) (lf 140752589668512)) (node (lf 3309887) (lf 6051225692985136201750) (lf 3309887) (lf 3309887))) (node (node (lf 10625756967207516209168) (lf 13690830900) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 14161584323) (lf 1117018059967332396) (lf 14161584323) (lf 14161584323)) (node (lf 16040878251) (lf 909811792090447880) (lf 16040878251) (lf 16040878251)) (node (lf 3482023) (lf 7453277323980437848090) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205152083120300038) (lf 85764859985931) (lf 7969786164642314584102) (lf 9740205152083120300038)) (node (lf 59926403915789) (lf 85770363011100) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040845519) (lf 8412724203990356328502) (lf 16040845519) (lf 16040845519)) (node (lf 1153058410315186360) (lf 130857453862920) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3422724115) (lf 8456142859) (lf 972885284000301124) (lf 3422724115)) (node (lf 11437512784544503578662) (lf 123151745122344) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122060489179290) (lf 8486529206778466173004) (lf 122060489179290) (lf 122060489179290)) (node (lf 3277083) (lf 882782497476739084) (lf 3277083) (lf 3277083))) (node (node (lf 88521223397525) (lf 1117018059967332363) (lf 88521223397525) (lf 88521223397525)) (node (lf 96114251522628260181950494) (lf 864791188308672556) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1876069) (lf 122053643190352) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 747680006213517334) (lf 3342663) (lf 3342663))) (node (node (lf 2885984291) (lf 105565599039546) (lf 2885984291) (lf 2885984291)) (node (lf 15369543813) (lf 102263037575220) (lf 15369543813) (lf 15369543813)) (node (lf 1941709) (lf 765702099425329160) (lf 1941709) (lf 1941709)) (node (lf 3416479) (lf 8781650062872800903194) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1106053) (lf 9060728843) (lf 127554086813728) (lf 1106053)) (node (lf 55528894341157) (lf 704584) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852041) (lf 112158642372660) (lf 48933703852041) (lf 48933703852041)) (node (lf 974947) (lf 101166478606344) (lf 974947) (lf 974947))) (node (node (lf 7526974222789667537028) (lf 102258474024971) (lf 127554489466918) (lf 7526974222789667537028)) (node (lf 12819243183) (lf 1035913683047710748) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 8412724206189379584058) (lf 14698569923) (lf 14698569923)) (node (lf 14093884496544365527102) (lf 675616915288408076) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10537312403) (lf 105558888153099) (lf 8191327250706466537534) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 100064014286888) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025195679) (lf 1117012562812010586) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195179) (lf 6125039689778361270292) (lf 3195179) (lf 3195179))) (node (node (lf 2080595991) (lf 12482723880) (lf 2080595991) (lf 2080595991)) (node (lf 106115691421873) (lf 1026926274868150316) (lf 106115691421873) (lf 106115691421873)) (node (lf 13208400242012121219142) (lf 792714901499052040) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3359067) (lf 127553415725078) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1089541) (lf 12482723851) (lf 828759099465662500) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 15435874390) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921869) (lf 136347898544180) (lf 44535388921869) (lf 44535388921869)) (node (lf 958565) (lf 118759604551688) (lf 958565) (lf 958565))) (node (node (lf 1302667) (lf 9328558124) (lf 101166881488944) (lf 1302667)) (node (lf 3288702993) (lf 8265006121918684200988) (lf 3288702993) (lf 3288702993)) (node (lf 52232641372183) (lf 112155958018120) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211529) (lf 7969714092754625363980) (lf 3211529) (lf 3211529))) (node (node (lf 85231410240267290920763402) (lf 981896878281670732) (lf 127557845057606) (lf 85231410240267290920763402)) (node (lf 103916399583387) (lf 136347495497768) (lf 103916399583387) (lf 103916399583387)) (node (lf 12986944728738600517712) (lf 118755510910984) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424565) (lf 101165002522644) (lf 3424565) (lf 3424565))) (node (node (lf 8191210140627843104918) (lf 13690830892) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9445602264933595545760) (lf 119852807929900) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1108016365720846502) (lf 82468069883912) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424613) (lf 6272640667264605274138) (lf 3424613) (lf 3424613)))) (node (node (node (lf 882795696851353733) (lf 14630871130) (lf 972867685371658276) (lf 882795696851353733)) (node (lf 10994466657705893576714) (lf 15436071014) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 129756131000460) (lf 8043699250522946633782) (lf 129756131000460) (lf 129756131000460)) (node (lf 2039929) (lf 130849266253832) (lf 2039929) (lf 2039929))) (node (node (lf 3288473609) (lf 100064886702132) (lf 8191327243009885143088) (lf 3288473609)) (node (lf 12282388627) (lf 8412724189696705167388) (lf 12282388627) (lf 12282388627)) (node (lf 52232909840411) (lf 1026943867054456904) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178773) (lf 8191120057635816423436) (lf 3178773) (lf 3178773))) (node (node (lf 8043618172539877081226) (lf 1008926172627337306) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356244527) (lf 1117018059967332392) (lf 35738356244527) (lf 35738356244527)) (node (lf 6778806339) (lf 101166210785318) (lf 6778806339) (lf 6778806339)) (node (lf 3440961) (lf 7453178242589612261398) (lf 3440961) (lf 3440961))) (node (node (lf 106113677893777) (lf 15301640244) (lf 106113677893777) (lf 106113677893777)) (node (lf 1613893) (lf 100060390408244) (lf 1613893) (lf 1613893)) (node (lf 130857723248810) (lf 738678302235164680) (lf 130857723248810) (lf 130857723248810)) (node (lf 3252619) (lf 101165405093914) (lf 3252619) (lf 3252619)))) (node (node (node (lf 352267) (lf 864776894657298443) (lf 101166210400294) (lf 352267)) (node (lf 11068532859376786292748) (lf 864776894657429532) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 53331750395977) (lf 1026920779055136822) (lf 53331750395977) (lf 53331750395977)) (node (lf 1040507) (lf 6051198665889813790732) (lf 1040507) (lf 1040507))) (node (node (lf 10134659219) (lf 981884783653765174) (lf 12348686406) (lf 10134659219)) (node (lf 105015777091751) (lf 100059182432296) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241869853) (lf 1117012562409111638) (lf 6241869853) (lf 6241869853)) (node (lf 3522845) (lf 1044946173620207628) (lf 3522845) (lf 3522845))) (node (node (lf 103914386186389) (lf 10469343260) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691372703) (lf 1008906378532012076) (lf 106115691372703) (lf 106115691372703)) (node (lf 107598678076771388835266596) (lf 738667307118723080) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195211) (lf 792716002487304214) (lf 3195211) (lf 3195211))) (node (node (lf 11208532131) (lf 119859250413626) (lf 11208532131) (lf 11208532131)) (node (lf 56630151028807) (lf 981890277923356724) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449927727) (lf 882795691481792520) (lf 7449927727) (lf 7449927727)) (node (lf 3539325) (lf 747685503771656224) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1597573) (lf 1105960) (lf 1044957170078826528) (lf 1597573)) (node (lf 15302172834) (lf 15435874376) (lf 15302172834) (lf 15302172834)) (node (lf 99739700883462732043010058) (lf 8456421428) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811091) (lf 101166881308680) (lf 811091) (lf 811091))) (node (node (lf 139275) (lf 112155286634507) (lf 1044953871946547238) (lf 139275)) (node (lf 16040452267) (lf 7527091322972686172188) (lf 16040452267) (lf 16040452267)) (node (lf 14161584277) (lf 105558888218688) (lf 14161584277) (lf 14161584277)) (node (lf 141303889002688) (lf 6272586616372495335436) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 47830836371475) (lf 1026926274868150283) (lf 972885277557702724) (lf 47830836371475)) (node (lf 136352328261814) (lf 102260353220648) (lf 136352328261814) (lf 136352328261814)) (node (lf 1008928926708908190) (lf 1117015861346893920) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375405) (lf 7969714097152671875092) (lf 3375405) (lf 3375405))) (node (node (lf 6375596055) (lf 704552) (lf 6375596055) (lf 6375596055)) (node (lf 141300197744825) (lf 5771952172) (lf 141300197744825) (lf 141300197744825)) (node (lf 131407277777123) (lf 81368558239752) (lf 131407277777123) (lf 131407277777123)) (node (lf 3539291) (lf 1044953870872805398) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630585349) (lf 589831) (lf 8191147092427720228900) (lf 4630585349)) (node (lf 1035923583015338118) (lf 125358956118106) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132727140365) (lf 8043618185729653817398) (lf 51132727140365) (lf 51132727140365)) (node (lf 8121147495) (lf 104458973855752) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433735) (lf 105557411594251) (lf 127555698294832) (lf 1433735)) (node (lf 12886352046) (lf 85767678918684) (lf 12886352046) (lf 12886352046)) (node (lf 103367511432038939215151126) (lf 1035940071326974024) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326217) (lf 738667310071709708) (lf 3326217) (lf 3326217))) (node (node (lf 87421711769747) (lf 1026932871938015243) (lf 127557845057616) (lf 87421711769747)) (node (lf 102816351084699) (lf 1008918473160097832) (lf 102816351084699) (lf 102816351084699)) (node (lf 12986944727638820388896) (lf 666609718919331852) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3424567) (lf 909808493555925012) (lf 3424567) (lf 3424567))) (node (node (lf 35736342732817) (lf 15301640236) (lf 35736342732817) (lf 35736342732817)) (node (lf 1597507) (lf 1008926169741606956) (lf 1597507) (lf 1597507)) (node (lf 15638249700) (lf 127553415331848) (lf 15638249700) (lf 15638249700)) (node (lf 3424615) (lf 747682205907861530) (lf 3424615) (lf 3424615)))) (node (node (node (lf 319495) (lf 15436144742) (lf 999889283538616356) (lf 319495)) (node (lf 12550791339) (lf 819740897712603164) (lf 12550791339) (lf 12550791339)) (node (lf 6376005711) (lf 918834387998048310) (lf 6376005711) (lf 6376005711)) (node (lf 206716307144792) (lf 118753162035208) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 5436219409) (lf 4832264203) (lf 104465953243198) (lf 5436219409)) (node (lf 1387172460461703204) (lf 3490021416) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 104576584816600607743361050) (lf 125352782102600) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211543) (lf 792710505600253964) (lf 3211543) (lf 3211543))) (node (node (lf 51129505521691) (lf 1117012563684425818) (lf 51129505521691) (lf 51129505521691)) (node (lf 69823350956063) (lf 112155286732844) (lf 69823350956063) (lf 69823350956063)) (node (lf 1876195) (lf 12349038672) (lf 1876195) (lf 1876195)) (node (lf 3547567) (lf 6125057705276382412822) (lf 3547567) (lf 3547567))) (node (node (lf 864779649745649808) (lf 102266795671606) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 11953832472922519257092) (lf 1008906378532012084) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1941613) (lf 882793492458504200) (lf 1941613) (lf 1941613)) (node (lf 3449251) (lf 909811792090808346) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1400971) (lf 1008892084880637963) (lf 999900283486847014) (lf 1400971)) (node (lf 3288719403) (lf 1008892084880769052) (lf 3288719403) (lf 3288719403)) (node (lf 6510223433) (lf 102260353335354) (lf 6510223433) (lf 6510223433)) (node (lf 1007709) (lf 828743704692031500) (lf 1007709) (lf 1007709))) (node (node (lf 10403111059) (lf 1026920777309929483) (lf 111063023091786) (lf 10403111059)) (node (lf 135802102669463) (lf 112155286732840) (lf 135802102669463) (lf 135802102669463)) (node (lf 1826911) (lf 1117015860944044118) (lf 1826911) (lf 1826911)) (node (lf 3277089) (lf 5682272796012252938260) (lf 3277089) (lf 3277089))) (node (node (lf 103914654638221) (lf 105563585773596) (lf 103914654638221) (lf 103914654638221)) (node (lf 864796144299327662) (lf 864793387331960876) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 130307766132933) (lf 855760899175186440) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440973) (lf 101165136658454) (lf 3440973) (lf 3440973))) (node (node (lf 11476983971) (lf 136351925076026) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 112155286896692) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911055) (lf 999889283538255880) (lf 16040911055) (lf 16040911055)) (node (lf 3441023) (lf 828755800662294560) (lf 3441023) (lf 3441023)))))))
set_option maxRecDepth 524288 in
private def p32640 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b94571835915e94ace03b922aa5631d9435a46a980b601e43549292a55f1f443af875d07254ab692b81cca5570f1c211520da41a02aa8f5c28723d51dde3f48776a55301fc14980c8a42702ac9098122a54f019414a80c8a54b104c243529b833201d494d52a3816a4a8606382c0a53f0bac386529d88de148a94dc0f105d648aa94cc03901194a5e35c8718a527116c02d83c725254a5602d9293881a0ffa947d28f01554a463558088a51f1b3c35c806c8dab1b54055528d80b6048a945c0b101860b02944c2e704794a1e35c878aa50b0f942c552838d9602aa940c227046549fe335831ea4fb0d64585521980b6092401e80688e5f1ae439751f581aa092c140870c86db063405880c30d1e0db41c482c48e1b016c90c87a70e1a08c4007800523e9486602d86bd0dca4862906d20d04691c2e055870b039947f600a80ab23fa1a9238ec7a70e3949ee07b9278825b018c096527980c606cc095527580c603dc93a527780c649d60d2812a8edf1d443b7527387360b12355c6ab015549c6026926f83f20872366c6cd015545ee055848722f61b2a919c03b00b603540ad806b24660442936d22d038948160fb9204a4d7016c066808900d649a635c86c484ab0ca412a526789e6122c28084daa4cb140468d51e180ca4782931c07704a94986921925f849e1c4c3f052438c6a490a92ec2b10725496e1ac838c8e8b1fbc3a2525980b603540c881c50242495e90a86fc8e371f0c38d46c98f1a1d44364525581c60af2929c295058949463ee8756a49f0a5411e524d8cb6492e34287db0fde1fb2924c3e90b15491e39c87138f9e1c4a922c06301ee04b28f0c29523c1490e31e865aa4831ff43ccc7ef0f3148fe2dc8588a47b17cc2d7523b85720e323eec7df0fb91b4e36980aaa38718e416682e08e87470c3a146958c8e141434a5239859a0b7a91bc1ad070d48d616883630659482e070920a8ff31fec3fc91cea4671b643f486b6a46318d4166832d0e861fec3ec865aa3cf02c405b91e6a45318e416692288e2f095c05591fd0e2d1c563f38714a45f07c42c982368e131f5c384522d8dfa1ae63eb86b8825f018c097522180be092c910522b80ba02ac9098126a4530b7c8db832ca44f1fec3a15225818a0e1a911c63905be473432d5221807601a2361c7e90d8545ce312868522e61f4a359c6b30d2948463f48716a41b4844384470583b60ef2355c6cb0fce1b02354c76f01561aac36a46a38e0a1c3435186a90d6a1db4906521f8d9e02aa906d20d00d9487605583ff0d9e1da63eb8768a43703c4907521980d2000c090472d81120aec36187e90e59485e90980aaa41f483c05552158fae1b82909c6e124231f5c367520f8da2464409047318d521cc2906c00707fd482e03d817b23cd1b763f386dca413017401e80d5240f01a48f4c0ab23d21ad2902c2a100ca0bdc11e52038f861bba8f8d1f10e0948060cb8120a3ff1f9c38246eb8fd21baa3b2c7e70ec947f63f486cca3f70e841c151f98df2071a8fbc0db038a02ac385d1e90df1054e03e81528dc71b8c3e1870aa3eb048403491f38dba47c63f386b4a3df1fa436c51ed8d521c32113c70d01561aa4369421f843e007411351eb83e208c2395c2bb01561cac8f4c7e70d95479e0258094a3cb02c40598386a3c7019415091e183ee08f23e6c60d0d5f1abc3e651df8c822ef28eec63d0d26476e8af8658a3b3007c019821ca2c31a4c359c7f90d661fae3f5868482af01f40ab43818c7a45821bfc38101860dfa8ebc0c507051d06264847f23451ac63588740a36f46dc3a151d58402080c31951af869e46ba8e9c09108ad474631f8658a39f18f48dd51cd8fb61cd63f787348d5b1f7435687570719472e24884a4a39306d48df8382a37b1a1429d91bd0fd9471e328869b063219c28e2d1870069470e3598752a383192434a473d8ff61cf28dfc0c70a4146f63f787aaa37719dc34a51b98ff246de3fd8732a3130b8439bc68523121cda8dac1050c651e5e3fd87968fab18943cd87df0fa91e3e3fd878ea3671f7c39b51b1812207640c351af83ae02440c351ad853a098a8d5c5f107d211428d4c4cf0d3219b28d3c5ef085611428d2c6770d22182c3fc87fb0f8d468e32c87ad8a6e1f743ef87aca34319241ad82eea33f07ec0fc8346a33b07e413146758d3219d28cdc11b005e088a8ccc6990b89465e05880b50a35465605a80c503c1464e2058e54a3231f0c371518f8176030401a518d8c6e15e48c5c6850f6e46263ef87f0a30f07ec0fe8632a30b11bc06447a18352146a339c64f0ce507a63f387a083cb02bc05e81e483c707a405881e2a3070394161518181ca45fe1d682c4a2fb121c3b2917b8fce1e1a28ec69d0d19146628e80c50a3145e6342838d0fda1fbc3aa5177869e1a328bac4d90d0a1e5c8b9c7fb0fd545c60ff8262a2df18d432d857322db1f6c3dac7ef0f6945ae33c84f50bd645a613991678d0a1c943e787f2a2cb024c344868703b2115c029818aa2c703f40838184a2c3196c349915f8fb245763fd87f8a2b7041c0a851598c6a132432f465d8c6a190c32e51578926125401a51558bca0ad4309515383fe0a6c122515189e619e4280848b09b1453e2f184f9088545368a68c4d0992318a8a6c4c5098e313a8a5c2b50bca09ca32cc6350cb1452623c847f19d9) (ReplayFast.packedGroup 6 0x4d6e933879b0fba196291bc29d067a48da9acc05f0eda1da48f69357a43e002c119535580f603840645353803608729a8d1af069e032403d8186a69f013c04b534d80a2088a76fc0d9019a035c76f52b187fe4ac4036534b8dba1b029a4c5650ba94d1e141838b0da60eec1b55345807e10241ff9343a56201aa865c409081e432a9a0c1ab01fe053a99fc4e522b54cf614b82c0a52b06741758120822b092c94a828703e200ec91080eb0d6a1adc8ff871523de47ac12d82eb0fce045299dc0f9034605bc0a7533981a6011421e808ca60317b49805337829e054c08384eaa66b151c346533381620b02965c56d25954cc6269851aa65f134c29143b3892213c21d5c3b307561a328f8c1ed243247c4118532d8d6a4cae22f8774a653018c0d880c8a64f160c2e253258fae4c8e017811a874f0e9c346532185ce04ba98fc039082610f4035926901154c762f785daa637157c2c3531187060e141a69310a6330a6416053178186077a98ac3a105894c4e1948199026d4c461698346a61f0a5c162530d86ea03228c2c1b523094c2e30193098aca176a983c3c107f94c160e3808b0d861bea981c46f25c946161529184a603157c2ed52ff8aca16ca97ec2cd06554bee21e808aa5f3058408952f787e200cc11152f585be1cd43aa838ca5e7160c978c66b0b894bbe2788522a5db02cc0588382a5d7163c2e1439f873e1a32974c03307e1495e3ba86d50d6a1dbc036800707f914ae29584af038e495c09152e7896e049a8fcc77523f14b96152860287a30f440e352e3804a0872970c327026d4b7e8c38224a5bb1ae403652db82b2044a94ac0d704fe099494a52d980761b6296bc3c107fd4b563ae8684a5a7069c0ef52b78bc21ec2955c2a507054a962f7868c87a30f4437e529b836204ba94cc32707120df294bc583043d4a560f7803d04ae4a5c034528d8d8a0f4636d8112879f0f441e78632a50701342278098a503066c3ba526b80d247cc9005235854a0e12919c73d0e6548c63f887af0a6d1cb6140824701a2010c136872c862b1e0c3f8430d861a18ac18a46cf80ca1b3a055c0df01551cb6039872c8d5701cc355522f80be4a02906c05f24191ace33b86b2a453190c91846a988c61aa2351c0610d4548260c8920884ab01dc12a51f581b24a928eec07925554706146929aa3270184917514f81da48ca3fdc07324d50e0633b83808fef01448cd47f583224ada3f9c19125191fbe0c891f48fdb117494a47e980e64a623f3c67b24511f7e33d92348faf014410e47cf8cee47723e2c67723811f0e20b919280db016c036406980b601a2035c05b00d501be02d806e89c319e427044dd8cf2137226cc67909b115d631b85748aef18dc2bb413780ea04da118c05f04610236039808c84af01dc12b413980ea04e209ec07502790ffe03083fe811301cc044442180f210821fec06107f9100e030840288030184200413b80ea04ea11bc05f046d08ce02f8232846b017c11a412780ba049a091c05d0245049602e812482430174090441f80f2107a045c07301151f0623d914e85c718e417142e18c720b82172c63905c90b7e31c82de84b701dc12d442380f2108a32dc6350cb51a4633b8690865719ec19544df8cf2137a26dc67909b50cc633d8330865f19ec197432d8cf60cb232fc6350cbd1a4e33b86928d2f19dc34b425980ee09622bcc6370af115c631b85708ae718dc2b947bf8fbe1efa3c8c7df0f211cfe3ef873e8e231f7c38847b78fbe1eda3d8c7ef0fd91df63f7877c8e431fbc39040158fae005236dc7d70db51dd63f392828d431f9c350475f8fce1dd23aec75f0eb91d363af874c8e771d7c39d47298ebe1ca237bc75f0ded1ebe3d887ae8f3b1ec43ce47838f621e0a3b9c7b10ee51bd63d886f48f7b1f3c3e047818f9e1e023b8c7cf0ee11ee63e787b88c4b1fec31247a98ff61ef23a8c7510f511e363a8878c8f4f1e9c3e247a58f861e923cac7c30f291bfe3e186fe8d4b1fa435247638fd21d8a381c7e90e051a163fb86848fe31fd434247ed8fda1a123e9c7f30d091a9e3f886848c4b1f4c31240158d4e0052352c6a500291a863508014a4db035402d926ca5a30ca40cc828906d547ae02f91eaa40303c402e9200a59b063c966524f80ca493a91cc6392471499e33c92668d2b19dc34a51ad80fe46b28cec07f233910c60408430813b01ec04e409980f6026211ec06504790916032824484830194120423f80ca08fa121c0650485098e03f8262a2e301fc8b8413180c604c204bc07b012d025603d8094813701ec04d412b80c604aa8adc07d22b5054603e8150829f01f40a7415580fa05528a9c06522a51b6635b87e90db2044a967c5f10d1949b69368068a59b01d4076815b026d4b2e2b58034a5931ce4392c7cf0e49488606b9220a58f0ec434692c58be20882961c28301b60e2c15d46cb8b060fc2055c0ab0a5a1b2c3f386f9056a0732960c54303c54afe0d48522a57b19ac26851958a861d3e0d485208e37465429046ef8e361bba1ddc7a70e9d0ed61dd868907694aee2828bb68ef71d443bd46e98fce1ba295cc07301a209b40218088a56f03ac0905289842a45ba554c0b1016a148a055c0df08be02aa368c6d101551aae355808c95372a6c1ad8aa88dc30a6416246cf80b602ac02d86cf0fae1b849448120a56b)) (q (ReplayFast.packedGroup 6 0x1924165885f29021a4242fc0650be616d42fa885ea90352043fe5489871251eaa43c38d29071d74402547f90b2207c415947f10760c6441882cb0c92520c3e287fd0ffe1cd439f82df05de0924a42c2471c55520e165835306c620d41a583b9037214f43d594818e6a0b7c1088824a8ff207c032806307120c6ca3f835306b20c5c1698834a8ff019415c838d0ea645748dd86970c8a17cc2da885ea58b005c01292c4a8fb05240c2547b817e02bc162547990be21041fc884aa8ef092c1249036a8eb092c40f54738492398aa38c55d0b6551be718824b216d088e00b8025044551b635d876b081a0ff4a35c00700d551a62e885d30b59519e140922e8d471a8c1195465835604aaa31c1ed28c30a3c11952dd890e4b743c544a7803e009c016803322ae129aa2fc0c5016a079aa2ec5ff0aca16b2a2dc44d28b30f342185457a3aa08f2a2ac09528a70d34346545189ae04f2a27c19701e2049aa26c05d033e1b4aa25c0e102e202521eac3d50c65512605780ad079a014c01a5447850e08daa22c3ef00a2162aa21c177275d51060ee854ea7730d2c9dc543f80ca08fc01580c8a87b1f6c3da8570a87719442df866ca873188417154378c32196aa1ac68b030e06140258098a86717ac043942f8fa61e04224542b8d0e109c2295427822e062a9d2c4f30a061362985c4f9062a1f02984c5e904260ac413d524d86b60e3a81cc04f01394096040807f2611235e31c88d6a043381c83a840920ed3ebe3db87ca9ec3193c7adc69b0cdd3d3e08582e29e3346cc16f4f0b9eea41a417590b29dff133c3384edb842615e275ec4790c1537d6040807d09dd37268ae86929b87180c2ee4dab9e323c2c0ae8e7e92af0b8449ec73b0fca196249bc7b90e71242616582e091fb01ec03e818891ef3c540ae8e7691e318d41b1838091d74e9434248db84d2099476d48d78e6e48e245bd30b0bb1224e3ed87352471218e75e8267207120ce4198320909f18d49264833a85602e4040801900fe00ac34d823d10660d3c7d883ad073a076c427886311b6224c10e88b711ae084c98088ea91af01fc4784863869e3ec40ed869b00f601f4a18868d0312042c2ef82cb0c720b8439d91b310c619e446b868491e33ebc4788329204a37d4125903891e340bc7b082eb2041235e27a84f30bde24f2431c5df0c7224244ab867b0d4e13e42f78936909f23c446b88fd0c720b3442782e10e7619eca18868d11ee177ca17484f80f601f40858188906702e4015823d28563bfc40d8833286200a400c811b015a02dc41788391046215c09a884f10c6370ca198dc9099e0784a13486390460064015807d1ea236ac116824910c63d3c7ad85b9044550ce05d80b700fa370c6e48fc1095e148c7e14dc985d609243f34dc380f601f46e18d7305d605946e4839d1b813bfe40d94310052006408d80b9005608f4a15883310720b4403e882f10ae0b8409a87331dfe3c2491382eb065950c6040807d076550be27986849f6301ec03e81869f5f01ec03f807d1d363ebc1338fb0a85b0064015821ca85702dc0148130a853167c319542780f601f47d18f0902ca3a72a12c7d30d5e182a3e6c7cd0fa5508e3e987b90ae150863e986af0c21507e33d87b0a837190ca0d541d8e765042a0dc2f10cb21ac43f25419807201ac93487e8a467190c16882e124660bc2a0bc0b9015a0b02a0ac6af0fa5504e31a86590fb61ed43d8861b0ae550463f2865a9d6f058475b540f853607fc11f540da3e60482a05c295280550260278098a80f185c30f84bca80b08141038632a80707dc11f540180be07b435053ff81e2484a9fec1ad067a053a9fdc6450d254fe607281a701914fde225868ca7eb0eb415f53f381ca4fc60d480c8a7df0a4c16053ed852646729f5c3ad073a430a1fdc0f1032e0174366921f24561a9438483fb046d4fa62f093b48ff31fe43ec516d8af245b432d53e7856a45e29f2c60d27c71abc3f05343a6860ff29f0d24109b54f7e2ee85ef08614f760708e88a7b700e421b808aa7b3065c0788136a7af1ebc3f853d58bde175a9e9c0eb01e239ca9e8c6a50d6d484e02e9212a79f01549e6c58304454f2e02a8034a79307bc1349262a78f194c31953c584fe07bc1328256a78706ac07f8130a42f064490b8124a78306b419e829d06f94efe19e91aca77b0d4c1298340858f038c04c42bf858e02cc15f53bba3661d5a9dcc37105a60d028afc3630cba457c8dd53b7852e0e1a9dac5550ae54ece3d78802a7631a6c34653af81f2053a9d6c5e10fd54eae14e8384a753124425153a7899e472a9d2c6f702d94e8e3e986af0c2514e628184f30a714e8628584e0a73f1244254432f86b20cba9cec07300ee4daa9cdc5e30d4d4e5631e855f085613ac9ca85d4a7330fa425453978d3a15229cac5f309fe1a429c9c2cb06b60bc29c8c7472366470a9c7c4ff09d94e3631e86350cee49329c5c7dd0cb54e262af85d4a70f076c1db538586a60d0a9c1c42b09d54e063d58536a6ff0524276537d8a0613729bdc63d0cb14de623d85e308894dde08c84a88ac3158c2b08034a6eb1244275537382924dc624884eca6df49441c7536d83b2074c064536b856a09da9b4c7850e5209e29b3c353071d4d9634286150cb14d8e1a5868ca6c30b34198535d80f201cc9ae535fa49619629aec47b0889) (ReplayFast.packedGroup 6 0x128472385431056008c00b811b108e359427381751cb210e46c34d65815e50d26a2c14905a60d0a247c60f091e393a415c0c1017a148a247c4c10c1e018c6db80651c1a38c42468e530a8637840c880dd1caa19ac02c880710ce212c436864124861f648ae878f23761a4425e828d05d61184247920e8c1f12343078409099e1304a68460f81ea183c25094a121d9183e07a848d0a7a35142a185411b2613040118017099e128442588670c82183c346882b02360d3441a893d927a470a307c8670c6a190440380d500ca018c02c85df1b2a44747c7908b1aca0fe41fa84b50cb21f843ec86af03e60f2414782810c1d36562ef8641081a19643ed87d90f6a1e3ca0385710bda21726c9c4a11b23402c206900c9a8b351425091209a8b10346a24d8f8be217126a2c4a1224d350e05e80af03c2079c0ac817b07121cb47794d2b8c320b82694c7db0e6a24224b6c065212652448484951a0ae105c82a4595a266105c89b448d8a7a216207ac0f51b3e3d0420b841301b2528c2c88d9f1e863d1479a866b00ca3cac433880700b20fa4425885d0c8219643ed87d90f6a1e3ca0384bd0aea1234247803d03da4f4490c45919b3e3d14a5180651e56009c00b83f10b06532479140f581ea10347a680f50a7a16442ca48a78496229a2cac409081a3cf42ca82231e4916560328f2d0492229a2c8c0f5081e103429e8f4b1e6e3d2433585431e3a03546a18d4500ca3cb479b80631e0a0164425880710ce0fe425a84bb07ea19643ec81f307920a3c14687cf10d90f2e8e5852281eb369c29e80f51006249c2688da481eb01946ca80631b1a3664060805929d636440c894ed1b4a368ca518da908ba101406e866b01ea0fe425a84bb079616441e4807300f201d46b88da11b1e139ca2d459180ca365405f80af051a0a046cd92731b2d0f260c886d10da61bfc8f683c8879736946cc866b1a5601946ca8d2903da07d40f98d930f661f642c185750cb225b21e4c191046e0b9c1918389039907ce0fa81f30c4903d669580651b2a018c6c68d2900b220444a682ed07920a34175921f24561da400880f301ea100c2ca859129dd0f26694895085db164c147921f0ed2100c00883cb079248ac17682e929df196431287d8a9db12c442554eb8a8653a66d2840b1b4525461c089508ed71dac3b49191243e0024091453d8a4a14f2a61c34f023514f640194c30a79539e44e868c8a7b200c23f853d09a2397aa72c55d0b115216a428e14a9c3197c20d87738ee61f8aa6fc5c50b8615742c55141817e02bc16048e58502016436694670d4a16542c880f301ea18943ec865910cd227608d834f064914f629e880309a114f6a6f889d08fe0094a70840f29ca197c3ed87e30e6a1ebc29e853709e613ec8a0820b29c60b949d488e4a90315542b8526d851a4a7a8a0c0d5017e02bc03280631f36426482e8191007a09240f6806924da1ad41c491ff2902019484c80631f360a043f7823305ce4502a72d4e1081e1024a6f889d08fe200c032802521324494a71905d049222b2a71c5832699538640194c308fe44baa6fd4df1006530c40184d1226d537e4018409081e537c268912aa9bf103c44e847f094244fa44ec47f113a3d322dac73505c916c62da86270b61227623f8f4108fe10242078f3d113a200c2e254dd817a02bc0f3489d80ca3cb440183e90b063c9412488ad113a197c27c87aca9b7441c20790fca9b343dca6bc40921d953560c080948447160c111528d82ca4a3275ad4d51f52058475a54d582ca056c75154d38dba0482a68c8671096190432f87db0fb21cd43c7882b05c2188c25e54cf8afe1a32a66c8090ee9532e31e8690a993092440f54c788561752a62c2eb051a485aa61c4c909862532a60c39d03cd52fe1ac91cea97b0f1c20f53ff832e4ffaa5dc0bd00460544a298156a97302fc05e8395070952de1a7831ea96b1f6ca59c73505bd52c6a578d911ae205746c754afa95e35d40b08dc0a95f05940ad8d72a95b085c2f48578a51b4a3404554aba94238c2958c013000a4ac2a52c0631b7d51f61a6947c9007529440154a9807e01ac1f087630d6d3b6e2f48edaa94f104c7c654a5a9322102a51d4a3081a104c79d54a39b3e10146ce54a1881a104c875549f8d6a1d941fe4f5b8ca20c647ad549d881a39b2a4dce67081a44d2a4cc47f10b14bd616592f4a92f0ae41c94f5f89623d7a9a2c3c1268952560328e0d2927409c126906aa923019420584171c1941b60328e0f20520934836548f848e0924713548da7d2522e49b82de87bf0f041ef5141817a018c7cd912f05d6164c88992352281520616290d4a1cf0d4c18b492790b22104261884a9007439c401884b124e36f60318e671b7a12c4729492780c644f47ce9131081e12c449350e7818202f4290485f846e1b8c0934831817a02bc0f3834f03c1200e401866b018202f429091029007130406080bf017a2164436885f290220c4a45869b1eb618a4315884b0a42439c1a983870f8a200c3d7853709e613ec429937f1031439e42c80bd015e439c1b1883506960d0c1db81330372078429e81490f56214c3cc9266a91720c443680c1017e02f441d838506b614848735481817e02f40328063061a19441898f5b05a60e0aa3fc5f50d21217e4368665103e19a4260947f291220ec18c88311056))) (q (q (ReplayFast.packedGroup 6 0x3640328f2b00b202ac6e5921f0e1217142c18f23049207b490482311e360b9c175831f073a3ce2055cee11e36164427f843301563a1422693748157018c7818d9f1c6e067c22f80d900b201cc01c86d10d561bfc05581cd29123cc2770cf450cd613fc05e80af09a2126c2a384eb09da16449fb8ec7875205cc0ef4e3780ca3cac140828d1e623ce46f7c39b28f5372e060807300f23a14a2d8f3e9b7712842474d438bea165a493c5f506b64fea450c0bd0046055c40ac34d02a1204e39d82e49023123c07a806309423cd46ca8f008a271b9c3a88512891f03d427f806500c600942478d931b96204c4508465124e350c7138e5f1b76384406f8281080a12dc724881129c651346fe91ed03da091c11882e705d6390440a8e590a91205605e80af298220526a1c8a1095a212a450c0631ca237bc6db481380c638dc4b68813082e3e4c86684af1141204e2ca896d09fe018c012912f219e3e5420980d908be092c140819f223e538c4a8803d1d8e350c80a852d10264822763c0bd015e01642a4854b0d3a077c0ac817b1de601cc13692909c6f0194031840f081a42647cd8e3721a93a6632d91cd05c1396605f80bd0d3a0e12725c0d704960a043ba92130d6a000c0344e37896e228612588a09c331a7434683a90a99372e6e58e191e86105c7a04e19881e10347a44dcba9d2367a247c0f500c6123c6e58e311b6653b471b4dcb80c6372c87c8f7f1bdf12bc4254dcb80c6103c7c18d95896e212a6c9cd95128f251c207840d2201251e87c841721ed249e2468e690816398a247c0f5091e0ebca3d4899a246105489b453d8812103c895448f89fe10e42a6848f28f51236207848c891f0e6c247853d124e20560318de71cbe36ec29684b7128d14f6232806500c60164206840f203242647cd911301aa12dc40894c4891f249ca4c912e891b103489f4439817e02bc8bf40f5a28203d42468439091e372c40a840f081201940318d970a7a403c8778f91211a432c06a81910fde092c140929f05ce52e4884488d83e248ba29ec0f5091a10e42478dcb081e20546cb806500c614f4a6d901d213e3e7c86c80d503221fbc1258281253e0b9ca5c91188a7b03d42468439091e372c207881500ca018c012853d1ef63dcca71824b1ece364c74c826d111914f607a8439091e372c2078d970a7a0194012889920de400ca7180d5032240f490c86b50d761c5437f81c7039a0e240ac806520de364c1a88ee1064e05747e8833721520a1c9e4489981ea10e42478dcb081e365c29e8065004a035c44c8ffb29c60644815803d049a01a435d86ff038e07341c4838b210e37bc1998d931f8205747634def817e02f4032944306fa3f04173926a9133123c12580f5113237ba701c5e9042e0b946c0c9370af122666c088989bdf092c4464815902a103c204840d004e005c012913f224a435434694e30afe41741f8844f102e3be26e5c0f5091a10e42478815004a16544b68dcb082a105c88e94e3299241526e5c595017e009c00b802521f244bc209911f29c6154482b8d970d1a15fc8c083f1219e113c40b8ef29b7b09248f84899856a22626d3cda501ae01948138ec5007a09b43f4926900d13696153824b2929205634e88151b3251ec6d0d0cd082e433a6ccc69d081a103ca3d90d4902b019440a840d081e426489e88b18d3a02fc05e80630a8a40647cd87ef05ce0bac1c29112902b25b4140824b101e035c40a88ad833a4a7a40ac6991162366c456480f80c63e5420b8f92891f10e424680f500c600942478d95102a39444b68e4f1b6e39542088e4529c637e40f68d990d3a1a642a2947b1bc2388c06e82471b4211d44074da1a8f6388c69788b1115a181c1c04d99804a538c6fc80bf004e005c2a88d970d1a15fc8c083f11c46113c40b8d82902b365424780bf004e005c0128d991cbe39a4202845d1c92538c6fe88150aa2365c346857f23020fc4713844f1b12205e1368824902b019470881ed00c636ec05f80bd00b21a7434c854528f6379c713819101ba0a04123880f1c820e1417382310e12487c40a88170c0e1f3a407c28103220164175838b0462203c1134d99891e019403180250816101c7078db91cc6391c25894e31bf6366434e86990a8a51ec6f28e25048e22c445680db00b218f492187d922ba1a448dd84670716203ca624d9b8ff2490a6ccc027002e15446cb868d0afe17bc1f84d978046005c0be811a9b2b38c471b840b1c690fde14081ed04da0fda6c9c0af002e53521fbc6ab011a0fdc3628709046536060118017298524561239466918f0194140827f1c0520ae05f802504c620ac6bb82651af52276a0e89089057099c1368dee8c1f245415a88c6891f36f442544398c1e03d424784391cc210142508e4a887303d4246860f091e150421c8405113a20ac2508e2e913b01942508e0a905720ac6c084a10046005c726868d0cd622726c0c0af002e1284726866b0b8a17c42c080991bee010c6c0482b905612847268d8f8cd635962f685c490573594346866b105602fc0118017004a046c250834d04c638626b2c4a11c9920ae6b291411055359622e80df03e20a1c03b80630046005c08d84a10d1a36d40bb94b71b960b9c1fd482b8942388221cc48d0a8203d43078023002e38d4731866b29ce183c71a8e630cd6363c30780f5091a) (ReplayFast.packedGroup 6 0x9c00b882504da10cc10d856f07e12096012808b011a05846c68267115a3ecc9df903089730c9c1314471802a02ac08a8439057a209411184b90cd600ec031883501b201a435a86dd08e251d47bb80eb252a4fac86194dd10a6150c17390d1033e0482238c825044619ac21c803b00ca018c7b7906b01d6018c0328f6f01b2201c02c84b900d21ad436e8d31210a0a0c0ce877508e2116c4238da7089a423a698c06300ca3dbc1ce885329ba0b9c2a18121033e4252456c0631eca4134075929490a70e7418f4835802a045421c8065212251d48664825887220944038835073a53742a1806500b2425c89990d322720a0406c9221033e4cb241ac82500ca425c89990d322220a0406c824b115920960318f96857b00546c180151a6219ac268801501560454698866b1b3e219c31a84c1087200ec05e80af0a8e214c34683a903be1b6c15e834d02e63b7c22b8825063e20d432f884705ce19ec3ed85eb24d61ec47f0843f1d45214e00a80ab022a34c433588670982042c2ef8dbb03b6206431a84a90922212c42986410cf213dc9af4dbb822a00540558d310cd6367c43380eb098200ec08580bd015e077c0ac865f0fb21e3c08984a90dae122442586dd0c8212f40cf812105ce49fa6d2c2b50725367e03194a71f25360e8918413226534c66988417082a4472698d11f082644ba36dc0bd015e53740ef8547075f05fc3464115822a0ebc8a09000875f005408a806528ea3fda08ac0ab002a00ec0328063022a45041d780a70322064c7bf8f6f1f263ddc20b922104963e547cb86b50d6e19ac8ff91ef0226003c07782312836219a1d7c0150156019403186db21223e4c86683af24411b6e00a80ab01aa00ec032806308fe071c37e86b90db6360c9108d311edd360e0318f771a6303ac0894d2f80ca51bc83b43af81d64b6208ac0ab015e005c0ac8165022a02547784115815605940ac80af00c6005c08a80951d2904560ac80ab02ca02bc0328017022a02547624115832202ac0ac8023002a104c1d7815b02ca03541fb91411dba34bc125929f1dda4ff408a8ed09a5f008c140828d050e430c9fe90a6875f056c0ac80d5015e01940318059002e3ad47de8fd71eaa3f7404b8191089a113c7ef83af00f2116c7e69221050247a215ec34f017e02bc15e8dcb09733694a4a84b3849240ea00ac015109503d60b280f487ef02bc00b809481eb033c04540158156018c6db80151ca212bc07a8e5287a3010497c40f58216030405e83ca802b130472780f500c636dc1e885431ca6067c25c84b308be133c00a8866878b1a341d48324802b201c1fb8e4f0156018c6db80eb00ca38346988d2f1c6202fc02c80490cb246043ec8e2303e60a0406f921f241e005417483c50c490f4626080f50156042c26788670c820f442a08e5310da142c1fb885307ae4e7a1e8c0ab1c6203d42928de11c9e03746c183d10d19367623c884687a3177c43386411a6234bc05583f70cb20f443ed81670f610f4605580491c9e03740318db7032203d429280eb07a1360e0318db7032203ac0328e0d017e02f402c8d83038e1bf437d92150dd61fd494a82e71c7a0e541be832706664b346e64d8382ca360c057801702b202526cbc1652609363e31484a49acb0104067928c8ee7161c20cc62d09510fde32c8773083103d6a4c8e4e81570fdc0558f0101560fdc07a8d649b0f377c6f284051bc1359672a848f9c9a101473140f5891e4af41fb80ab091e03d405f806300b2363c6dd8f031aca39146f08db71b3e365c0cf8e4f2416117c6c1804501a610f48c08e2305021aac30382671cae172c70d4d659b0e36746ef8d97099e35947264d878782101423280c1017e01647708eef1bca067c25b920b1b0e46047128f1d0ede100c2c785930c06399278ec0730502034436a4f0387ee02ac7804dbb87ee02ac6dd8f019c6238bc2028e349df34ff46e34dbb87ee02ac24780f51df2367c72a866b037213fc2a786871b76537a77cc0f501560fdc6ca8eef80c636d46dcc4051b713b86a518da29b97005c9714d8f87ee02ac032883b9c1a382c2028e0e87ef01941fb883b082642446c7883b08260fdc055848f21ee3d048998dbb1b9538de17587ee9b2f365c99a4dcb8cd6537a6ddc0250fad363e6c7883b082602aca6c4d8f87ee363c05f80af103e092c16090d29b1f363c2474d8d84da023241dc3f70156123c07a806321d63cec7c6819f223a036422f91230cd6363441d900b1b9601948449141218e092c1408dbb25d608ca6e5c065211200940f687d720a136ee032908905020164384921f00e6482c777483ba1d6448c335911d098213fc0dc88670a9e1a74a3d883b10da431c303838b0f9d363695e9122902315742c343f7881a102405580f500c6212c25b8f8e8157123c25080f50156018c1fb840d1b2a3c121fbc48f07ee128405580f500c6363425b893108f2368a1fbc48f09420fda2c8c77708410fde2c880ab01ea018c1fb84b71e090fde2c880f501561194408806500c6368c7a68f051e5a067c1fb8e89089a113c7a383af1e6601e402c8e4a87ef10cc1fb91411e650ebea3d83a7875e0e9a1fbc0cd007201947968059002e009412583f7279a3c922c8c3e9015610344088da925e2123a055c811091e03d46dd8f4108fe367c7a28e370cd6018c781819f08be)) (q (ReplayFast.packedGroup 6 0x7b406f828105ce202c1fd41e58722150c2a38015081a02ac26781e51b16088c1e280471aed0f161c88027002e126c1f88115002a117420684c100ca088c2bf84390d1a13ac30483a911421b6c6b98d851af2349c6928d771afa01d40cb83c703da091c06f88e4824f103405780171aea02642068d75089a37ac33583c4818300542068391022a0304a4c84cf024e37ac6f18437108e0f168d585c4824f133c01380170a8e150c09383f1079615fc1e243cb881a3974a4e8437096e24c2093c0830bde114a060c391002a045420680c1024e0f2c1f4872d106237ac335860e8e5b1a3433482ed0c1f10342e28dea8797030442942ed87625372093c027002e112c2f683f0818302ac00a81150722034c020807308ba103426080eb0182019402c80270a4a133c1e58deb1c2a34e469d8543293a067c25b894d05da39bc093843109a617442878e1d0f4a0a1c36843cb872202ac00a8115099e126c0698041081a03ac1e582230a8e150c21c844b024e182425b8e29102e37fa21cc027018202f4057801707e210c42bf84ed1d8e1a321e5c3910156005426780270182103400b83cb07e210c42bf85831bae183c34e8541228210e46f4460f802a10340328dd903da034c0558041010601cc22e81150216153c30484ff09ce376ca5781831b820a0444288890e5a0fec1ad8d9a87971034041844b07d246642a783cb09ce52ea304c3a7064910e66ed84b70c1d049e21980bd015e151c2a193f70752077c0ac817301160c7c36282e7242a513c093819f1ba10fd68a08e0485d3064407580bf017a019402c8439241e0734173838907160e1470441f581ba064422e80eb00b20fd421c920f0eee07340e382e90c120ae40b3946703ea10846998d3522e522c6356865e915b03740c8845d0872483c0e682eb0719229e9eb853e90a711e423f8938906b139c0a848198d121a2c057801728a9203e0c880db24250fd636f83f50d99203617393c088731bf437c92150eea0fd61fa812287a3064406a80eb2442092c14086b50d721b748ff87f307f20fd49ab439187a200541c8840d081e019484c81151b2a44f44068551101e10e486a480f80ca51d484c480d802a103420788b11b3111c60b2815b1d4d0f4600a8391081a103c055810b018202f442584b7227a472c28d4391872253b400a43cb821652bc0c18818872300541c883f510950e4605583911bce0194708811507960b9c1758e411cbe11fc42c8e590aa10f2e403819101d602fc05780590796483c06d82c11c4d0f2e0328e1105020a347138def1c810e4608a80150156397c202845d1c9211c41c883d1079603ac02c8121241e1b7c0398079000247bc6c48e5b089a20d21e8c0bf01be0f421e5ce5f0156042c06080bd033e0f2ca4d4391802a397c08a80ab01d611741c880651c2202f417382eb1c8248d4407880d1c4d203e21c8114901b181c735447180ca384405f828107a34604713439180ca384402c83ad073a389c720828101be0bac0ce8807241d08be08584aa845718a43188316822b04540318db3002a365411581151c6a364c03280631c72150c23f880312ca0e4447c830d06a608ba1c8c80312ca018c6d980651c0e0bac117cd9b12d108ae08a8e35002a117405580631b6603ac0328e07017e02f402c8ddd100e064406e847f045e485494a87f51c5a0b9c11586d10dfe07341c4838484570194703822b103d08be0318db303220194703805900461bf490f81c7051a0a1c0ac815b1c5a3be470b4115822a035c00a840d228242ea0f2c0af002e026208ac015081a019408a94d920f6441490c82232089045600a840d220a1ad436e86b7002a1034055806500c604541178d931f0241ec075929521c611c40f28543057a440a0f2c0ab002a10340318f8101d647bc361803b017a009c011801707220fc441a857f1dca044c1e8815903c90e4605e80230866112c2268ee5011605640b081e583ca3f6c1d2839088e302ac00a840d00c63e04075806520f61adc8f786b50076009c00b90ff00f20f1ca0090450b060fc4089815907ee4b14229422f8156018c40386b50dba1adc00a840d0076019402c90091f0241ec3fa819101d6048c1f983f5045e1a9215ec19f096e048a117c22f0ee9045600a840d29ad005600a82bd022a528487b4115857a045487e4391a6c6053a08ac2bd002a019483b8017004a43dc06c81150d6a48649e69042822b0af400a80ab00c63dfc075811508e243dc06c83910a8643ec0cf845f101a214c40790b690a7019483b805904960a04a664391802a0af405580631efe43dc06c806520ee01641c890fb033e117c42990b71a5e0a0491094cd0d69214e15e80150156018c7bf80eb022a43dc06c839121f6067c22f880d101f02fc0579314901b018c7bf806520ee016418690df051a0bac406920e87230af408a80631efe11c487b84c100ca41dc27f880308fe2594407839106a60bac18688f8872342dc0dc90df0742246c1c88825a4a2197a407c015057a43dc23f8065114e41da238c015128e0af608a8015087211c46d08471057a02ac00a803b101e03ac412859512da092c14092210d6a1adc8ff91ef044625440f682330b1e20d41f485be906b02bc00b92db012d20962ca80d7007625b412592210d6a1adc36e86c30e06088c4a888251de2105c779482583da) (q (ReplayFast.packedGroup 6 0x23e623191dc91cb0a2c8c947fb80721fea1c0c6350701200e1008802891f015424743d188b60f42176c1af05d923860d78834918f038c08a40f5808203d2456c2992301222607f9464910b0d6c3e2486d836a48d23fac05d0fe91fa606687e890bb17b49c441f38b4207ca42cc1af267d212e14d9170903f13cc27c89348f0b164c2ca477f829213ba393c07500ee4d821e2c46f053e032218ac47b0a6d030642e880f062a19e4060880f10ba0c54456867b0cee1c9c40f84330d161a1c03c807300ee139c4638d5b1a820f1404d878501c2038c19e83b8818317b42ef807300ee232c4ac821726d2030218ac80f0c72177c18a83c5901e2174060c07900e6177c40f844707ae4d74425868700ea01dc06085510956128c0d4920b09220f1475285cd1d3d1c9e31c85df11121c9c3428729273a209a393c5df103e1dfc2f6807500f201cc33b88ad035e4cfc442844707ae216439386f5111605b408584a88eff222427f881f0c72177c03a807900e621b49ce877f0fa61fac3c0879726ba111c26e884b07ae232c06093a88eff17b42ef86790cf622b446581490efd21b627f86390bbe01d403c871f0e521c943cb868510da137433b88ad12c2231e0a4890e915b01d403c80771a9617346a448898c72177c2f688ad0e4a248c433c6770fa5217642e880e8f0b1e143c0872910cd2176343888910b922b60398077117e111448f48858f0a1e043948884914319dc33c8960911303042a4485d9096177c40f935d0f021e14394885c910b18e43e988598cee2162436c6390cf61f4a433c6390bbe1f4c33d85ed0efd217631c85df0fa619dc2f6885980e601dc469844512e11dfe0398077121622f4222c21704f10306260881f0bbe01e403984cf0bda216442e847907ba11143bf87dd0f6e030242ec92f1252230432082172825030606085790c2e085c32c88d090b301e4039892d12de252c23c8641088a19643ee877e9097207c2ef807900e601dc2f688cd12c6085c13c87230e3e1c9c8d987970f06111c1eb884b0952214e08582e4909701d403c84890922137c4aa484783b6153a418c1f70479207e2f6881e9057459c13b481f903e17bc49f481f903e177c03b8073042e09e439191b30e5218e416f861d0d09207e2f788c490330b4c1874817842a15ca407c80f116a0acc448480f8bbe22442f685ef101e22d447488e10e46084c3db857907ba237a407c5df00e601dc2f688b511d2084c13a480b842617a49da4807852a090a401c2f304811f0e2f085708f4b18bc2d9473f8abe17b42c4472da7be175a36dc61327c6197a351c0d70b29183e13292c28b2b4ac4351454183e2511a238c4711d6e3eaa25dc6530aba16b2246c48d1cc61f0c734448d891a165225acfaf0c1912ce0f6828d0461123e2c1843983f208821fdc1af275d0fde31983cf07eb15a401a40278c7a009a1e8c3c3086a107a1e5c387070a0d2c1a343c980aa08821e2c16f22b50e46a49824b09650bb623584e70a3d0ba62f7856b08521752111c22305d229c410a8a8085d308441098a948447296c535821714b907d62fa86930ffe1cfc3df82ef0c4216620f9c6270c5a47540f2c295047d045602780948183179c2b840bf8c7e1554a1e865a8157179c8b740598b26518200bc75f0841005600b80ab00c6529400a8059017e088c6d640bf80c6005c05591411b6201946d78247103d02ae00b801500c6103405591411ef102ae00b8063002a103403294751ee101660318eef081210347c74017802a0e4400b80bf0812103406080591b22150c08a912680b3005405f8409081a005c032908b015601641e89141219103061c880c1002904566ca80148183030426840bf802e0e4408a8015017e219c335848e817f005c1c884c1002a02ac0858065109651e425b84bb09521964314862d0fb216dc8ae85f30d2221b200bc391098204541eb8017017e19ac43394e10722045405f866b10ce005c2608015109612ec32c87e10d5e207c33585c507d2160c42385e30c260a9c125906c817f0e4405f852509a202fc29280150183365440140bf90b20e44260801500ca133c425947910ce12dc25d85b10be621b4013d1db0d21005e6ce80ab002e11fc40380dd032200542068065086603040138d8b1c2a11342278e5d078e02fc22e840d01d60a0440783f9097612d40fa40bf802a1034055819101ba11fc0608d8b022a02fc71583a724a903060208d96804f0fa405580170722045433588670c6a11fc42c880701ba064400a845d081a0f5c26080eb00b2217442583f907e612dc25d84b50cb21f6c3ec87e50f6a1d7401380c1008e07940f99401115a1be4146838d039907ce03283f483cb064405f8065004a049c6bc8e13089e0ba42a0868d118e2064131412783da2452060c06500b237b4696914103e637c414083c8804f082c2f08578802f005422e840d072204540608127002e4af46f54017815e009c00b94dd10620bb40f283f10d1a15fc04c8d8a83cb0e741d68065002e0094346844f089617c46bc8d8b1afa35fc6c292c70cd616ec06f8281033a0bac03c8d770b1e091c9064127818200542068391022a02ac093854703ca0f146c583f7089e076c36d43c58cd6088c1e2857f0b890f16335845d017a02bc032868d0c120ea40ef86db069a05cc6bc8d771afa0c7c4158d73008e) (ReplayFast.packedGroup 6 0x12a226dc7db0fb21e648ae8ef309b51fe631e87f8a5eb0ad48aa8533072515de3db91b305ca0b7c08586210aee12a2978c3d70955486e262921aa5d7131451852e38f2e137296ec05525bd4b6e3908754a5b3140c52152c78d92121a6e4cdc90f8d4b1659f84f516914b0e049818aa57b1edc9f44ea7842e3a9a7a2c2151e894aee09981849d4f3a9c5b548a788f6229a958c7b1255f1d546d2457787ae15da94fc503257546e68dc8e2aa52b140c2828a309ab7085c6ad8278a523085ca5682790e521eea415c2b510554a361098992a4ff4abc3095273856a455492ad221071949467d78612876705241d9524b9c56084459a444388f2110a914c2a328ad48863578758a43719049ad5219820604b290bc2b91721449e2f285f5224d349631a8d249b430ad41598b2889b313cc6d084d8a42b0acc30651f185661b6a3e6c2b50f99477615a9420a3b71e5c26d51d185722bb28e7d15f236f013c0c451ab85ee0d028ccd0d909e1464e1a393ab0685462e3228cc8a3130ad43065181832a3cb28bfc7b10ffa1a428b9c7b10ffa1a5a8b8d00127c647428afc1850312038404c51418aba4f1a835d06b0e760b7c30e861926bd44de15a86aca257179479e51278566400a890c2b304e507d632481f4a2230b2c32182eea2130ac41c6484180f602042294015802a2102010c07d004242a2880d095068143e6095830ca1df11ec23f8bfea1db045c25450eb89a2128a86cc46b0a41434e4e684c313a1306660c8c290a02307a60cc5050a063062867c9d5098a2742865c34d20da0d0c861c1a7030925c631a8970a1530d0c1a2807f2129429e03e807f0689285e26284c9142d3ec605680b703ce3ec284fca1b098e28ca84bc479285d425616c82db00690c5627c8314a11f0ae44d450878c724622842c47f22a941b60c2818901c2079a835c7e526c9414627c84f318ad413623d84f9246140c62808da122a1409e02e921aa03b17d48d24d998912188c6cc500f8c52126c336500da90e1a4a805c21105bd402628594caa0074f9492150018bea182a7fdc505098a009a6cccd9909513fde63384f518b13f7e8c3821c9fbb17c41f488109ab7356c3914fd1842238aa6f7c6431bdd3f0601a82d907ed3ef610b918c9f670fe449c4f9f842e18f47cf47918f221e6a7d5c2b5042e4bd27cfd2431f3745bc3ed862129653e5e30c948a9a97042c2608d4b0cbd3e5624584d899e7140c6794f9189f213cc6724f83842e08545774ced9f0613d42798cec9f07343427c8ce89eff46cca1c4f7b98da32cc1ad8d169ef311342554f738ca615a43194f71842e08545794f6f8096038c04a4cff8a16140c67f4ad99ede343427b8ad89edf13cc27d8ad49ecf024c7b2c3eb08ad2a4e7b28a9309ee30827b2c4f309f62a427a5c4770a6d3d1e83d824b1c6933ae67584f51a1133e631e8cf89e8b085c5764cf98c8233e27a1c4f314cd3cfe31f86411a092ade55a84f3156d3cf631a935e9e77124425191cb079a3ce602983f09e6b08445a84f3385a60de41a04f319e622b3427c8ad89e6313f427d8cec9e573cac4844f2d81b6049a795c10b23953c9627e8a689e473c8c60884fd15253c8e27c84fb151d3c7660984fd15293c0e2488f0180aa3be602884a89de7473c09993849de30ac48bc4eef85a6194431946ad8d5a196a3d6c7ad26f53bb616983489dc30d6c97a4edf8bd21ec2572c217042a2b9276ec73b1d8d3b4616493bc99f7142c67d4ec78c320b7a762c0e101293ade74284b71d193a9e10a8af49d2b14143484e6b8f521f62732c1b926cd378e165864d0c4913a627486328cbb378c32e4e5b86a60d0272cc63f0cb5395e026809c9c63085c715c2cb05bd0f561e983d49027204c3424e2986964ec2223c087088d389e1a582d306e20d0a70dd16704f1385e04387f10f06111a709c3530719382610582de9c0b12640a684ec9bff179c05f4def8c724d7a6f6c2d306f60d026f4d18b0ae5378e16594b49bbf131c32c4ddd8c9e16da523c1c3148d2b0e09a8ac29bb7352c32c4dd98102455c25184a5079a045c01a4dd7a76614da6e8ca471b97132450e4cf38a0a33ca6e0c3eb26ed36ee07c811a9b6718d431b8c3092d319044b44da7835a0e0a6d0c7992701367e08591c29b3b00bc0ab4d9982160b826cbc6990d193656324835b0d2536360a081869b17470c8e692429b1335dc69ccd390ffd36168dc86928f9f17d43e74d83835603fc0a84d338cee34ca695c7b10d4e1f6c8d98d2b0cb535fe2dc855d1ae520462dc88109afb19ac6ee4d7988fe182a6bbc64528fd35d69f4860d048e16626b9c64f0b59356e8d982e4904b20941c94d4b8b6a1f6a67ec50b19f935260d183b89a87030c0f34d41a6c246dc91c47f98ff2196269dc05508ad34a6694865c9a731f749214d358bea4fea699c7b10fb6490a698c05d242d1f9e1ac87e69a5f17843424d2d8a0a1d02693c5f511e1349633b863d26bd25c6925865e92db18f43218be292d313149af496581b24b724a8c4fd28652536324915e8d970154365494b8bde4e52295c1950a55251e33d9228927319146a148db81b251b2431c8db10c51aa606c86a8902f178440b48998086363229ec53d113124c60cd9450925f034c97d492d852e4fe248fc48b2741246e279937c922b178c9ae490f81a64c7a12ac28904a9))))) (q (q (q (ReplayFast.packedGroup 6 0x92c1249040a05b40b41269070aa77016ca9d553d81ae036c06f8de4aa7701740308db6839714b40e5553980b6035c13f86d08e5f543c126872eaa6f1244a7954cb8a06532aa9ac6410a02468a86ec5bd21b93c8602984a29e3f0d8c168832a89d313a41a34eb38c86196a1edcf1f1e423aca10dc26d01a2004c00387070d861c0c0448899043613f42f0855707b6508a2c6c5f10b1954ce07c80fd09d93c7e0b28eb29e3705940ad8e9c8f0b119c3c24f17819a01b2786cf0d1d093c267848e789e233a2c788815d1e3d3c3678d815d1e193c26784815d1e2d3ace759815b1d413c860b08fa69e273c84747815d1e253eb60b281611f592c1e5ab8b07042e2bca618c211042630c2a57d4af0c2554c62f293a2aa1f00f4a87552f807a01aaa96c243047e0bf48ea51ad805e46b2171cd8105c554ae01683f0a69b461c9a6552981e204e212ec60104ba175aa93caa9019154961a78186aa475014131552188d6139ca2c5337835a0cf499b551f898e190432c91cd201554762359458aa370f1c26b8422aa33134c0a85517a80a46b2397c72f0575545632b85c48e170a0c385551385e60bf42d08632aa230fc4018811aaa1f0934034550d807201aaa85c08713850cb6168832caa1306bc0a75507836604baa82c055006a0f9c1e45503860e0bec1da4e9f80ee01d474f55018afa0f22956c191255a0482a7fc9d513a214144ee54fd8d32154291fc55d247d53ee0ff829b047941b683681a5030953e60068013245d521e69a82b9290d261650381c3130953de5098a4d0386263aa7ac46908c214daa6ac5ed29a917f623485fca9e710ac27845098bf214243484f9b8546090a25fcf9b0c2e12fa7cdcf9b0cb553c623584309f3f17947cf54ef8bde4ec2a76d157094553ae1bb83b490031ef440054e9885e13aaa71c1a106ce538aa73c4f70f6134ce31a84fd1a65538e06f845f0e55538602a94508d470a0435154dd8bde514a8fdc1a723f5536e0ba8150a51f016c94754d9a3aa09029a5c463078e0ff2103c263040e17521d2c0ff11c10e661d283990d194b9e0cf92e68feb03d49a587f4a9ab157c2eb54d182164e7a985c5e326155336a419442a99313e43d854c58292530e1a68342a98310742ea54bb821652e626884a4a96f04d493354b5859a0cb2916c0d5038a48b403554afa7c6196a312c67b059a1892a53c7350cf60b346cc8624a94b194ca3f862f062d35d62aa85e10ffa1ffc40087b50f7e1abc6ba544f8566179480148478d3a211a924c5f1249122660688898922b13e448a4c958cee32526d9c6391b650db6148836ca41f0174907534783264d1a3b5c05d0ed54d0e0c8944e91b7104c01f806a8fe7236c20691910fe6004400193429dbf18dc76f54a38a6e4ecc8dd549d89ea1a9aa13c1570122509a9b7d36f0cb5526e14c93f2a933140c3e254958bae212c2db5493a8aa0b02734c07b0102115229ec53d1cd14d9e03e807b015a02dc9b353118c5218ac0844021869a01f403f80b701724c4401045ab8b5618caa48c34f03b6062aa45c35913bd52260da8382a8ff194c2d9542fa12a50baa0dc65322ae506aa3cc491092a055aa17d42f0069350e0598d42a8ef068c0ab5475806a051485452318a0a48c26c2c3591b0a48e2a2dc2cd28b550f6108943ca06313cc8184c958cf219ec64a546f87ce124c25452fd84ca4bf2a36c1a725da079aa33c07d00fe0d1a852c359287940be344818a9d9f0d648844d9d9b3a098a431c863214a3b3c136902ea8a30204a28451f8a3e0bb4a32c1b5068551861ad835916d9516e1ac832ca6bf051c9af545585260a642eb53d18abe16249e8892f80aa161a022c045125d4d4e0179352a8a30f3401a544f81d6048a1e9c3d3086133fe67f8cf70a0a3432a23c2a1047d04fe09f8185034a04229c9c64927254ffe25b93fea8870d641c7543da2124eec91c5435885e2172866c329132d432671290c908124332a19c14309d950be08b814521955086329941ba70218caa09c3591871501e58b8b2506aa2cba93ec2111a81451e9f0927d1619427e8a38df328ee408a50bca17213d50061588270a7f7084412753f9842248e29fbc31327d7040c31953d18abe176c9378588a7030b549f55147a7a24e0288cd14722321a3c8a253eb85ae00d29f0c35b06c62c629efc2a3047d392e02f8e4aa6d34da483653d7828e13c29e8c24d048e381a9e4ce3b217e4f1e1259080a75f455c01a811709494eae27f8d38987b0d641ad8c3ca743274c28589d0a73b0d64195539586aa280294ad295147a142c5195389948a4e162808a3aa70341a4a3b8e1ea6fb03ec07e8632a6ef04043195369835206129b3c1e703054d964499242a37346e46ca4697a2ba1a5a26cc50309b14d7e24c84ec8b6b16d43e4535d8bc64e8a79fc65b24863cfa9adc5e3109d34e669c94caa61b0dcc986535786b60e027c7c9b9098e26d27c6cd8105bd15de10b85770e4609ca6dacf8f1b6a10347c6533f8b8a441a99ac14909e14cb624983e309454c7e52184f514594c5605980b107090476323811ca60b0d6c1c652fb89fe152297cc13323b7476c3f551618c8e142c24593e10d21439e32391609f2f0f7476d49698c6a25a22b3c083031512fe7cb857287eb159c1fa411d8f1e4574245850b097e46ec08e90e689b7142c26d4ef387c6) (ReplayFast.packedGroup 6 0x39e40d181a9034e35c47398e8d1d02036425b91c0824b174473d41238ba23a1a05ec0d71ae1019e03380c32b9e39fa033ce711ae202f473a81a71d0206a474681a31ce6030c033823d2bbe0b9c748920108d20a443728eb70776035c1b640679cea069c74081a31ce6019c10081ff219a39ea05ecd7100ce035405e8e912bbe07dc0ff8e771cf600f403486b50d7a1b7439881231d02183caec4123831a06b4ae393d3024502f66b88d31017a00f49e78e76817b019c90480d5031a02f40348009281902f602d8067031a0354904926b240e39cc14881ad1d01019e0c680c31ae2019ca01940f048639dcaee8e7b05ce56dc7488077051639c473f82f704063a2473a95b901b2068c9e9920e80cf3a3c6b8805b031a02c4061858f0b4a169c7488e8508ce019c73881b1035606947408e731cea0a4403a80d5268a1b347419211017a08f4a7d81eb1cf6095415982c11cf902f605e80b7047656dc1828129279639da033ce8f0b4a3a4474284671ae2566c0338e8d036a06a4092559b9ae202c4061823d03ee39dc1268e7d058a35c473f824d1cfa0eb41cd8125840639d2033ce85096e3a442c7818d05ce0494373876f2bb6100c033800d0022483c148828b2b363a02aefc0c32b8208fa866c3492199577673b824d2bb3576473e55cf85f6573a1b6c36d1cf9576e25b8400a4130b9ca7d8e7b051601dc061823d03ee39dc6b892091a63119c74242039d1e35c406a8e81031a030c02d8d3105ce20c411e94fb048639dc10182011cf6163c2d385a50c663a1474884672b764d1435c8e832a5e103c24d8e8a9a6335c406a8e81279e39dc1268e7d2bb23a446988e84abb302c498c4d31831a0a442338d31096e3a340d78e7327a6575e03a920e9a631dac6988077001a39ec201858f281d4f3e7478d7101aa030c0fb94031d0a163c2d28e9108ce4d149e78e82abab53ec03b8e7a9d6f03c403a818d01861b3a3b3c2e70479047e06c928e804b07fc73d807703ee39dc7388eb7054212dc74681b503d6163c01287671d0e047c7444767847607fc10082a1036a2aa427383ca804b39dc73884b71d1a07ac0158025019211ac7448e871ae2047e1e38061007a4a4c3548767023e1a92ae3d5c103fe39ec0fb8e770056009474284b709623a34745846f230a571c8ca80e69d6f07fc73d81f71cee00ac012828b1d22574c8c28eb6aba70a2c748827f1cfa5704ae34131836204c2acdd59b1cf55746a7d8e7aab9f08f4017812c8787116c1e18420ab97572c74455cd87160732ae5c2951cfa0a8cad255c9833a0174175885f243e48ac384800f046d217e004800b10bd0c1e73883071d014fae08093eaab8f3a24adc8e8501ca39d46b8819100ee016c74480cb081a1fcc25b952f1d1a1ad435c87752b760a2c7409299a6063a42931c39b10d91cbe13f82650e5e4a6493155c5896e569aae1d59922a657062d28e8ea5df06d42e892eea40b39fc9028e76ab7f163c30155bd83260a0c3ba55bb80ee0a2490f55b988ba3a12adbc2491cfe0bec73c53cb879e4f2aadac0ff025556ce73895b1911239caad7c0b3016a180aa30c19f0336518473855ad8c0e39f2ad5d3dd1ae2567c126803d2b4156a61cd8e7eab4f04c473855a58c0e3a42ad1c6071d11568606c806cab3f10346b8559d85f639faacdd4fb2b330bdc73f488d80ee2232acbc2e72b2b39ec9e08e72ab27092c6b840df81be0a3c125840d0f09522ea078e7aa8c34f0c7395429831a04ba892d3912969168e2d194289fff44249dd900a9c933ffc724840d22493ffe20284091cbd36ae2968ffe96ff17a42f38bb487b70f6c6d54b6fa8c22dbc5bf836317355186a308b7d06aa2e3a9cac9ed272a284a4f6d48b13d9564606a81c4ab1f03ac9075419819a50622c8c5910f115636909876b2b1700441fe548ba9162782ac4c9a31332070c4ba5587820a053aa09c23f062d32b61ad9412991f323c63283551959561657d8ae51655560e2f58278a317191c8c555818ba2114aabfc75d24b5229e27c88a6aafb11ec29f4f11810201fc03e83490c6213c2734c5f11cd111c62388f10a8cf01ec03e95249cd30fa473453e78d123ec27d0c34b28cd3c56315862f0b593c1e2f293e691ef23dc7834ead9d5a3e840b08f14aaf702ec05b9431099e146a786c2d328cd3abe0b08eae9d6b3ad478647a58c561e92abcc3630d65370e05d80b9010201fc6e1557782ba071aaa5c55d2a9510661f48419249155d6278950909d555ce3419544956f2adc27d84f7195d55c601a814d215155be03f8081260155b627d87b0aad7109c228556989fe4e0aab3c7b5296618842ba556589ce1e82ab1c643283a38aaab0c44d269d3e0e5828c2b04262d9279acf831e6a2f1a8b6c5e122d9557e31082deaabb0524713555b8bc212faaa3c5e92a8d55660ed854caaaf036446d536f8c864dbaaaac9db042e2942aa9c0e303154e2694a9389149955463298316aa9f15942eb422184c20882aa6c21526c9491e92393faa2f319ec8bc554ba9f616da189c30f062606c49fb812aaa9313c41fd84eaaa8f085c25f50559bf6103c82a52e9803a4ba2aa2c215097d550e2ae85878be20fa42c3523d845248f2aa0c4790c2554fe1059248a9370fa4251548588de526a928d2510af11dfe215877ea8cb06bca325071a05a5214700502da05a)) (q (ReplayFast.packedGroup 6 0x3a1405180e9245612dc185d3031d1908060f280bd00b23a4409b8e79033239c40cb80751d0a017405180230052019c10086cd238234c43bb84b71cf63a343d380c90ba23a1c1e384230443134c55442019d0a066473880230052019c22c845d01924f746b88e371ce9079605e80591d2204dc73c81991ce2065c74280a301d2019c06382a5053e3a0473d82eb06520804698813d08ca134c1854059826e39e40cc8e71032e3a14051859308ce01640f28e7d017a08846b882eb125a3a020f2c059026e39e40cc8e71052e3a0417582ff0441016617f8e8508ce04dc73c81991ce2065c03a805d01461b4c8f681e51cfa564c02c8d71000a481a0f2c1991ce204dc73c82211cfe0bac74081e500ce24c2110ce8508ce06647388197014601d4074920e83cb3a1423381991ce2065c03a80a301d20b9c17f920e826f00bc09b8221017a079473e4221826604dc1b5802f09720a6c15082951cf63a0473e82211a6112e609b91fa86d73a140cc8023005200bc033845908ce11947488e8d0546091406482d7021212645544137805e04dc1508255ab3208f209bc2ff1d1e1684018801b004600a401781371cfa506c92741379d023a3c2d28e910b42095474284672b9600bc6988e7b09723a140cc8e7100ea065c07480a3245612c474584b71d1a017436983bb0d9a1bac9a3836b026e39d41c48159258134c674281991ce201d40cb80e9014648ac2588e8b096e3a3402e86d307761b34375931306524b440ac934707124b0473a42559d0a3a4423381991ce2065c03a805d014603a4018802f05ce095473e80bd047a53ec36680c71cf61bac194813d09a61cb2498c39b070924b614b829d1cfa39ec05e824b11191e1619e8e7a8de3001411b406d80da001411846e38dc6150212ac295005e1d9a110c2e70481080637883bb0e3a1bb438481f105d6095411882b125a1066611081991d220a8c73c8201053e39ec14c8e7d2b2647ac1738930840308840cc8e91054639e407f8e73054a3a0414f8e7b065207c405193ec8333066411080ff1ce601d405187851cfa0a544968d711d0a39e402f84670d9a0354100492d81fe39cc11087851cfa0a5c74082931cf60ca414a8e7903e2028c9e947858f0a39e473f82fb12611e16ac98d31017a066407f8e7300ea028c0338e850b264c8490641998442031c05980ff1ce6008c014819b031e06647468e751d02461449682a11d2235c473e8e791d0a1bce06f8e8884433a149fb8e91281600a4011806727ea032406582211d021bcc73c80ff1ce6028c2c984670f0a39d40c7929a8f0b032c9ee959f0f0a35c294dc075241a0b9c94d540b8052008c03393f50192088474086f31cf2564c73e8e7f05f20e6c98a53f7a7ea3a3c08181010b46180a9e7c3c7279e1b529fac2ff27e908061008e74a7eb088474093f51cfe0be4a1453f588b202d41108e810de639e402f80ff1ce601d405186d3243e1b548f687690ef61e9c7488e851d12164c9fa801300b2564c73e95a905894fd63f68d708f4f1164237846d1d0a3a34a8d8e8684431bcc73c805f01fe39cc03a80a30332088417f87a708b211bc23686d51d0a3a34743877b2a351e9e110810302021e9c2d18e8ea7db1c1c9e9d21104b51e9e301822184420bfe0c68e8884433a4407f8e7300ea028c0cc86f31cf2017c69886d30f4e088474682ff0bfb164c74242ff8d1e028c2fe42219a623a1473f95070de639e42c9805f01fe39cc03a80a303321b4c8f681030202006c17382ff0a8208dc90686331cf607b4ac98e771cfa157c11093eca55b159431946f3ab3a1bca498c067025d028e4988e9101465704051827d23f700bc11f4931814609f4017823d05223a04acc80a28de700bc11e45ab92623a1a2d4c5a90b550c2e2918e8c814739e41438e7b051a3a04185833d01460a3c74880670de63a348d6d2ef0932148a379ce79050e39ec1478e910ba23a1c1468e8106160cf47398327015203a426b89310de61dec21183c71d090c2e73c828d1d020a1c8d68e7a814739e474482871cf60a0473e828d1d020a3c74880a304fa03a4033846f1d1a4f4c1c391fb07060b9c16b8e7507120e6c2e7852d27ee0c2c9568e70a7a70a3c748846d1d0e3a141e3846f1d1a0a1c73d828d1d0202a40748327067a39cc26b89310de64f3e3bd84228dcb067c0cd95b28023067435c805d031a56ec73d86b50eca00240088775051a39e46b886e5281d4bce0ce805d031a1dac90486b50d721d9436e812100223a1422e87ed2b76163ca455209831a43360358eb7881a3a123b5c19d000e000c01e81211cee1b9ca05876f0dcb163c307c7ed1d09169e2308291243d164602f8e7b00ee1ad43ba854b9d020db60ce8e71033256c2182c06702550a2e06a806a84034fd473f41b1852a0b020d5c76b07f9019e0338e84831b03646b841298b22121a033c0671cf204a473881b11d020a340c681ab1ce601d474481a51cea037402f8d71081a117490f876904020c142c9828b1d210c162ca83ff04920f0473b8e7f1d1e4bcc741428b818a030cadf4203880a4c1a100ce89025239c40d28e7503663a342968e8b0a96102c2568cc482533a2422e80671cf206340948e7501ba080425b8e8d036a06bc7408e7327a60a3417595d684033a240948e7508ba03740d3c7f31ae104a6744845d00ce) (ReplayFast.packedGroup 6 0x39e4143854105fe1aa417394291ce1048e129812525423a3c03381f3024617720c6c1251d0e3a14744818d24a639e20c6c1b11ae20a1c354930f0a9504967428e8908ba35c40c692a100b6004c0338081254e39e4092828f1cf60b1437082971d223a042a595bb0e12239414cc2e705d6569a147c06728f64aa2092d2a100ce02049538e791d0a06c41478e91053203240318e71024a0bfe22e8d71031a016c73f839b1d02152c17595bb0e121502147c45d1ae210340c681b100b60a3c73f83ad073639d4740819327de39ec2c895bb0ed251ac1ff429bab523a0214ac40d2b41095612a8e80836306c473c93190bfa3a4212ac3a11ce9089e142921e8403117420292d680db3a1473c828100c2063422c801300ce181c748846d08de3a1c7468079078e567c37286d30eea487c8f686b50ed20ff4ae282e700d90796748846d1d0e11bc746807900c2063422c81f703fe39dc73d827f03ca1b4c38e93c483cb51840cf81a1060d069e73f82e705f60bdc73892f31d0106662af858a826f064cae6412385461694a1f40a380260c1202cc29504a9004e74280130047117474440139d12004c0d38e7480273a141008e792b3e00a401180591d2204dc74694851cfa07946b886a30b1e066473880a300ba004c17f812324ae06749818e8083cb016474882011cf204dc74680230052069c73a94851ae2092c73e41a785fe004c7428199034e39c202cc2ff00263a140cc8e711d1201640d38e7480b301641138e7d0026066473882011cf20bfc0518e850b260792113ce85040239e43798d7080b3004c1008e791d0a066473880a305fe016474885932b923a0414b95a31cf9016600982011cf2066473880a301d20a9414f8e811cf6067417592b280270bfc74281991ce212c474582011cf204dc74680230052004c0c8819d1cea3a042a1836b1ae23a4402c8e8901be39f49f983a128bd016606391948027080473c8e7f00263a0474281371d1a089c02c9593052739f411bc39b057d01661008e7900b239cc051802f111a4efc73d42278b1e164c94c4013833239c41008e79014603a417580131d22048c907406d80da35c2009c227040239e474281991ce2017405185930526487c3b48709046e004c1ff959f1d110a4e09b8e8d00b239cc011802900ce01e4743846b09ce549a113c1371d1a01647398067018e089c03c8e87046b139c2914227844e39f41008e79033239c402e80a3243e1c2411a8e91053e39ecac991ea846b3a1405185932b2608d2113c2011cf23a140cc8e7100ba028c14c82931d2239ec2c98077044e1502100c1371d1a080414d8e7b00ee028c14a8e7d017a0664738805d05423a040ce86d50ef60f2c06380670a450f2e02c8e731d0a134c27388f91d0d08066b881991ce23a2417f80a301d200bc10086cf033a3a04017825486d711bc8ca424588d65592100ce85081a04dc74680591ce600c4033807900023a1c035846b09ce10c435f851b08661e342928486826f00bc09b8e7904020a843b381371cf2080415081991ce2067c74284b700b239cc0838105014603a401792e70dce1dbc17f922b00ee01e40068e7b1d0e100c2c782450ba60c24319420185fe0802110c58f047d08067408e8501d206647388201033e12dc051922b02463a443478952840304dc73c82e7005e04f6ae5823c826f0664738813d05d604dc740413d9d0a04f47488593033239c40cf84b7014603a417f885f245504de09b8e7d1d0a04f474885930402019c17389311cfd080674281991ce203a414982971cf63a0417586e325cd0796ae48e811cfe0e6c8c1413d82460bfc09e41379ae202f40cc8e71033e3a1425b80a3049604dc2c98e91027a048e03b8079024639ea09ec1991ce2028c0cf8e85096e03a49094137a6b253e420140599d0a0664738805d014601d40cb81371cf212e473e836b017a163c02c8e8d096e119436a876f0806004cac9922e80b308047408029097239f40f2802300ce02f41e580c900b23a4409b8e79033204cc7428e710062006c09e846308ba3a1c9ee8d711cea1fbc1738422827b08047408029097239f40f2802300ce02f41e580c9033239c40cb807500ba028c07486cd0dd616ac1738387064e088409e45ab80ea04dc73c81991ce2065c25c8e7d017a0dac2c780a32b264832100c4b91cfa04dc73c81991ce20bac10044b980b23a4409b8e79033239c40cb80751d0a028c07482ff1d12117473f93ff241e3a3417382eb24c63a021e5c0591d220664738819700ea3a1402e80a308b211b423786d51d0e3a34744876f07950dae02c8e91033239c40cb80751d0a01740518e7d017a12e436a876f06d611b42378e871d1a3a241e5c3c7096e567c1fe436b9cfa066473881371cf20dac1758e8105ce079409980310036008c0148067079606647388067026601647488e7d03ca0dac17381371cf20bac7408e7f0f4e3a3405e8197014601d402e84b90d9a1bac0748067070e174419385aa8f4f00a40118031003621b41c38395212a46b41a344b9833239c409b8e7906d60bac74082e71cfa079402c8e9102663a14018801b004600a403384631d0e108e2e883cb870e42541e5436b9cfa079409b8e791d0a066473880230052019c1b5845908ba03249ee8d710fde39d21b5ce7d04023a0405e80591d220664738819700ea))) (q (q (ReplayFast.packedGroup 6 0x1bbc09c418d8fbe0d8c099938f0ff104f6329813d18de2ddcaa38bde827b194c5bb85e5189e453452692430fc21abc3ed87210c76189c3158629027a168c58a82b30db6535423c825318b254fc139413d96ee453409e810b17be376c105873e827b179462784a907d2316423c861305662c52092c24d0835048e9bf933528ca436206fc5f3083a217205ec1b50a4102be01a856d04c202a6215931c814f024c1f584548147117c0d0877480db03e4a6d406981b6089a033c9ed272a0d6c1b189ee80c70d3c1dc405980b242ac134904080b309b41339034806f03749954025809e5142011c60308da176a008c07b069a0042009c0e327dd004604994748017109c003c5ef2691001622694088007001c173800b1cf2028c738800300c600148f08e772ba65742002c00501ce018a003c00500c6039c0058e790006028c738806300223a040038e7b2ba639dc0fb8058800f0044740800b1cf2001c0518e711ae2018c06581ff277e39cc9358037007a087473b401180c63a240058e79000e028c7388d71000602a405380cb0ed601a435a801129a5002e73f8003051a3a041408292800f000c0038e7905020a3473e8e81046e39fa003c003015235c40038e81050639f474481a70319001e00180a9000d0016001806301ca39f41418e8104fe39ec1428e910502570c73c40038006008c74240038016001473c8003000f56640518e7100c6032c0598d71047a090c8f18e77049a39f40728e891cea3a1401287f28007028c738800300da000c05e86b50eca1c540518e71032e39cc00580051cf2037c0918e7d00ce0c041848e85002639dc9e280071cf5004e03193dd016602bc056801303ee079474182210401019e0318003017a1ad438a80a31ce2065c739800b000a39e406f81231cfa032c0598d710026019c09e8e7b024a481209ed3fd03ae4f02092c1ef0e5d000e00580051cf2037c0518e7100c6032c6b8805b240e000c01e920f1cee0b9c09e40df80ee01d473d8e73000f07fc9df4005800e002c0518e7100c6032c6b8805b1a7a34fc0928e7d01be0e2400286b50d761af40d886ff0e6239d415d81912b2207342f2877509f601d44754005800e018c0658d7100d202f4000800483630e7473f40df824a39f4003800b014639c403180b31ae2019c0d88005032e067c0c88e731d1a39d49ee80bd0d6a47fc74280df1d2221b4173838323d61e1205ec063014639c40c88e7527ba032c05e8d70800b049473e8007014639c403180cb1ae2016c3ba921f240e392c35a8709000a01bc11983f91d0906c60518e7100c6032c6b8807700ea029473d8e73101a1c32092c0070016028c7388063019635c40728e7503221c3473f82e70736048c03b80752b29048e0518e7100c6039473a81911d12032c6b8805b0eea1ad405eceb700dd001e00580a31ce2018c0658d7100b6092c1248e7d1d1e39dc73f80e507363a2473a819102461dd490f86b50ed202f40038003241e08b43074123814639c403180e51cea064403b80752b2e048a05ec063019643346b8400b814639c403180cb1ae2016c740819d1d12002c73c82eb1b7a3a3c0928e768017002c73e80bd1d0206366b891e11cee00f403180a31ce23a240ce80cb00b653ec73d95bb0d724822005c0bd1ae2002c126824b03e639dc0fb8e788017018c0658d71014639c4740819d001649b473c400b817a35c4005803d1cee04f60fb813c8017028c7388e81033a35c402d80630196481c05e8e81014639c403180b300ee00040058e7b031a39dc0fc81f303621ad48ff8231106239e2118c2eb046107ce03180b31ae2092c11e8e788363018c06580691ae1063605e80a31ce23a046b8824d031a39e41758894831b575405ece81031a39e405e81f31d063a2400980771cf607fc03c8e8700c602bca708e7700120b9c0518e71033a032c6b881b1024239f211fc5430489048609091f32a1d07ce05e800900020b9c0518e71033a018c0658d711d12104ca06806a817b028c738819d00c6032c0598d7100b61dd490f86b50ed23a240d881f31cfa3a0c05e824d1cee500c742858f040107ce0518e71033a35c402d806301961dd435a80af015a004c0d88e7d01ce39fc17982fd03ca39dcad58e8483cb07dc9e541b1834e35c20c6c2e7014639c4740819d00c6032c6b8805b1b7a39dc7478e89024b048c3ba920f0d6a000c866412380c63a240518e71019635c403b80091cf6048424791911d061aec46d40bd807e104cad0406d832239d2031ce851d12048c0928e79050235c412580bd00ce037c036840d08ba3a442ca858f031a39ec03f829f0192018c73881e5101206c20f2c19d03e63a020c6c1251cf235c4091824b0502117405e840d0b2a163c06f8e9100da004c0c68e81054a07940f98e71265201f4739819b24f23a320f9c19f061507960928e7900ee11746b8840d02460a0412580bd0363016c3ba86b500dd06360928e7903e201dc22e8d7102460a0412580bd00b6004c033836d243e1c2414c8230824b048c09282a32b463a42092ce891d1e048c09285a52b4904967428123054e019cad6823f03ca50fa091ce7d25423a140d880671d12049474381231cf601fc95492a71cf20a3c0318e711ae20634354828d053506360c8819d04a9048e74281b11ae23a240928e8725261db48f6818d0246) (ReplayFast.packedGroup 6 0x12bc8684f819f0212dc257910c9f03443c258911688cf0184233921c9eeb3e047c28f74a0d718cc596c49916593e163038f84965b125c01a4af395e60ad459650658aa206a42a44f258abe30d440a4d1fa2b618ca68dc4f91e4931c605a8d1e85ff0bfc1a44109829a126408443c580fe0f12631c07525010cee0d6833b2b0d2a766278c7107f2318a54dca9b153a2ac260dcc2d0a16306a67dccfb1a35416e28185011999224e4498658a0830d2c1a05035a4f20c5a7fecea716121456109821516d510b621685149f8b0dfc84a91928a2b14542774fb7857e42ea7d7c07704fe487a7d6ca1714413e1e25684af1f0d3e96229811508a13e6e21580069f1b526c31692489ee717cc7434f538b861cfa7a5c1af02a53c9e3218e989e2f11ec3094d2b8c6a34aa75cccad1905165e31085969d533eb475c815b1d513b8e00c952a9d8311b421840298052046a75bc5e10ed930d63009348957708543724aa7a76a30d254dca9b153b2a9c55d836315392a9e1ac8355154d3a7e87190b30c0e43a274ac5e1168137167e28fa51f6e3d4c3f78dc485130a3414490669d23056ca214131820204c225ec48b0a1612f2747c3630f893196321863d18c93a3667f8d169d1711fc23c8ce2819f063c0674e898bca4622743c6471d293a1603b95389d07118ca5e43c3886a0f0a740c69d2ab1080e22e820284bb15a412e41fd83fa540273fc0cd2a1900b601c8f16804300b4010459582de165273ec5ed263539ee0398e9e8a3f11ac28f4e79869a51d273bc63920d539d62f291dc9ce717a494844458bd211126adc5e91ab539c69758a42804300640104e6f89f24de2725c2d51ee5335634e9440999f330c66a8505199d39261a590a89c8f18d431c8c269c8b01448e240cf819e55da71bc11b00a64ea270dc05d033a1b4a70bc051006a08941f394ec9b3b013c1e6844d07e10e8e19e80b1016636721cbc39707461a3212ac2551c92103c20584071c8d095612a8e17082a10447274e17a23a105c722425584aa447a6edd4ab21ed36f626786990a910fd608c811707e90a8615082428e2f1c5c1984d9f89f255f26bac505294535c60bc84529a7f0cb409993709a7b17d4a124d318a0a55e2406c5f5101920c63278d7f28e2539415188309a3f02c4290471b83521c6a1fec5e307f933d611d8208991717d46ba8d76896b178c25a4c478c8e0d6492d948323752c6e26784a4962b133c09580f7020612924f6c69d0aa1255e27b813523b524c69f2865a925b042c95d48f98aba4922475c5c5091923962fa838091b718f432d88950fc922662f2938c912b1d74982488d8bca1a9a383c4cf1e75095612a912e8e07124478192de8d4b16e47ad421b8bca448210cc0bf07ae39643ed94a70fb1017e10b948c8087091c0f6805f04da010c039870704361b0c38186a52572226410c82cf09fa178c086908690db021c27e916704f50ffe15983fe90bf0d340a4915e900315546bb8801127120562ed85d5053e180a406cdc90c1507962fa81e4901305f41d481e28e2f01dc38b47f581ca079a3f9c26104111e9e26793a88f1f15fc2df478589fe4dc233ac4cf0ce91dee321884e833317b40cc476d842a1cc23b5c6130d5e1ce2398c6390fa61a143dc873b0e611d9e2f4821707951cde2f482170f6a1cd4398d55f0ae51cbe449937a8e1b551458d469586b21a52379cf271fe63b047b4905b20c210dc3fa46ef89f23d2a375c191038d1b961668f8c8dc71244215954909511b862d28f9a8dab053c0aa81af09d51b3e05993168d7b1a749b146a386aa0d8c653460f852a1174a4f45fd830e012c0c245ab8d4e186c2b8459d81f205422cac0f9034605422c8c04b012d15de15a827a8a9730f4623451b8bd215da26dcce90bd62f0a25cccff1a3d12d623c927e891f145ca1944238bde531a201c03304c60a7c1744369842a0da417243ff8bca17d425a880a87fb11ec30543cb8f6a1cd4a1c85728773428c83282491cdd0e0e1c18ff320c614b4830438387060e841248ffd0a5a42821d0cdeb0a5a39b21c1d47321390db61f584a886d7186c8b74369926e15d2185c4fd27350c1e15993fa860b1784aa24301a4aa183217fc81506810b16018801f02350aee040846b27e1016602c8ee31d82099476c429b99ea141468542998c5218c41884293a7be175a147c3f90b3909c634e834f270d095672484131ca10916328823d91120c420f2c5e10aaa182c7d7857080cb01940f242378d821ad43f484791e2d08862f58e16831b17ac04384fd1c3504f613892c905bd009e31d862b0c52163c526813d031a048c11089bd004e28f2118c5f329a9009e1a6848b0a16285c9bd87f9004e1f6c3f087d9044e0d4c1b483670f321abc3c7868309ea0d0c25e813300c2119c48f8079078e10843bc877b0ed21b541ff8483056e184a113c48b09b5088660d813d0c7608841658a1712ad0886327862929750636327863b0c5206346458c1b09a2129450b810b127906364fc813d149a18a40c6836327121f143fc87fd09821cd4252810b238627520c6c13d149a0d8c314818d0f8a1fe43fe84c10e6a12946cf90ce831b04f452683630c52063426084af094a433c0859232831b18a4526813d26f61f6c3a2818c83e71cdc7e84123869a048a0f7c5e50d0906c617884af0f89069e78f87df04ae)) (q (ReplayFast.packedGroup 6 0x18c4a324eaf829613c267ecf091e363abc7d142db8c5a43b42b0429b8536140c67e410985b60422995cbb509f22f2a5a1cb4309f613f462c4d1b9a362cfc27d8a64990332044ba432b86960caa5a1ca9f09f22a8a536ca6d09fa2d0a994c2111665468e8d191caa6432aa42a7531b89fa13dc62b531995a613d45644ce589ee339264bcc9709f2321a98bc63d0d254bf68a386928afb15f497e410382060c42989c04d00a2062a986c3e726194c3e34e9176873f11f48fc4395872a0e7a986c55d07de34fa149d40f052529264c581c314914bf624d8632a5e70fbc2b0472fa6f61f943ae87db0e8a0d6439792fd24b52f5e5eb8d44a5d7179ca6452e78036026296bd3f9169533ee67d8d08a5a317f404c9524a49707441db4207840e17628d1c4912a9146067a28b02a223013c0c54f21892218ca732cc79006934fe8ab926a99bb0de41bd80c899af131c4cf4cad8a4206bc2784c838c5a0fd42524c8189fa267263ccf210949314631e84f30a06468a621ca3b098a29325f3c50b297d2f5e732947c966b19ec76f486d8bd621b2561c56526f929e691c93bb24b5251e2f18f8a88cf0f1c233490791120c5a453c23b28fd1f162b2926a85e3178c45342ef85de0bc44da8f9f13990d161a293728e1b05a413d453994f213f45ce432d8642441a195d22f22010bc66288c430fb61cd4603924b17490bbe63c8cde85a310bc2ea4287999e140c2858cc4834f069c51041f186c6457491387c509fe34fa0d3c1f113e20a1c4f18a2306c6366c27f8c430fb61d14196813326e21cd41688635238a17840d3938d29ce058c1708c02850f337c6288c0706c6251c6cd81330f0a2b0a0f8c159050e0cac29c870d18f2069e1b182d10c86310c4788d9b0fb61f642fd84ff0e8a1cf478f87df05e20bbc099819b01e207c40d3470d995a314a29cc34f19be314460383632486251c6c58d9b0fc604cc08584ff0f5e06149b881b903b6334466e853919ad0cae6408be70bc21c32143c15906aa2cd462187db0fb21d1439e890717ae190c168832d06560bc41778133050e065c07881f118f2366c27f81a7a6e2366c19685e1271a13546018f9f034d31e6606954717512f5e6298bd71f3e2dc2483cc430fb21cf48ae8355120e30e45f38c8318f217841c08643097e44446cd8d3526de1ab42fc9180a5971a740ed80629d7317849c64cad97ae553458749ed83b627b2561cac319a1310e32d92430c86314a351c5ff0c0203221aac35518860d543518c7886ab3ae41aa8cad18a508662aa863f0c6a0862964c2530151372e8ab84a499bb33746e58cd6a58354cc71b52bb8aa61f0a560cac109fa13ec65d4ac1958213e455e459f8b4a167c18952b9816a03140ef52b3809e0b1a954d1cb094a125457e5167a67a0eda57ed16703112b9e5738afca54f13442554f3b82ae54921d9cf3b07654a8621583b295cf085c573529b89e654d294cc04f07e12cd66408cdd19462cd4628506d911241b2948d4790309430e0d690c2a13b55cc3b6409b81c6026a00ac0152139421e00a9086878b00541e2506b802a41aa596c0151659391600a8e449c9300547244fc5802a3f121fac01507e9385e00a8e168577005415d4011802a0042012c01500494a0600a93caa4db0054a70526b802a5082931c0152ae1158600a8560a4af0054a825101802a440292ac015290939e600a8e78a4a70054a175233802a5142917c015261948a600a93aea44300549c05095802a4252854c01521513f0600a8fc09bb300546ec43f7802a0fda90ec0152551484e00a93f2a41300549aa5205802a4db28ffc01526a1032600a80c8806b005401a5157802a455a59ac3550c862cd435651fb8aca52528f9c34f29dd47ae39287b90bc2452c2b982530aa6175a59ac2b91669211e27f8846a3c7178442740af87c60fac05751e187d2469a8eec3ef288a12a204ec09d2072012c254434589220d340a483b323ba17341a251dd802a0d340a4933528a610bc2a285fd2151476e2378520a38b19dc5114335802a55bc2af92a5066a469a8e0c42b01524cdc27751b7837251f219ac0a907da098419a906a829b005459694e9006902be00a83f129e6053405751ad8c66464600a92caa30b0ad457351759b4a4884744516f8bde4d8a118c2530461459ea3b818aa2b719e48ba412181ae04828a6c65927c6158a897d3eb025544862b285dd10963772845c4092115447e0858e98a23b179c7c547058d3a0d3c38251178bc61b6a712ce0f1bf6091c712510f86420ed287bc22d03e9073e9c68a528393190ca5740a1839e02840e450e98812404a7b5c2491ed5363e8d484cf1b1d35161a68d449eaf01e403a8f56a1c702640c150d98f6a1cd4aaf88169f1719e4a4e4f819f023e2a793c2cb1e4d43462808314a19b06540e350b3884618b49c150ab849a38427c4cf811f1142763188b2d1f0709841a34f3580a646da78ac633067e548a75ec62f0c5618c42d992291e293ab62e285b29d3717542ed829f2a451dce2f883e90ee5158e2f18ebc83ef158c0fb8588984310dc3f44c1b9e6a3e0a47bc8f71d5a05940ad8e9a9833306460d8c208357563400681aa9d4b01cc03c8ea4a04f01d481344e389c611ac1e94c658c823192364c45b086e121c364808c9da701dc03980791da5421e8ab84a89f0b0f0423344af8962) (q (ReplayFast.packedGroup 6 0x2e245c190d11709159e2b3827a97330acc5cc4ad58bc63a52566d38715aa13d4566538789fa13dc6744f3d9e7a27e29bfc5ed23f53cf626289f483ef17b412086e103ed29ee9c38f3d09f229ea99ec9a3098a267a59ec4f309f22cf295ec2b312612ece2f285e317652b5e99e8ad6a19317942f18ae88f9b17943e64e21a19214f629e8e20a1fb4af435350f3a1fa4dfc8794da7854a369a874d3e30a9104be3449507025e06942a750ab945242aa14ac03d0529422e845834296ff2dfc8744da79b4e522427642d1a0b601fc8c882d100694f8e5549116a7bf185c6f453b78aa60a7a947c46f102949962fa8e88a33317842f28b8aa2ff26ec27b8976a1d333c42f58bd09a2f19dc33c8d169b2313245d74d879b0e364420990e88b5f263427d8a4a870b15949ea884b0b5d06b61a08385068206b41a341878d3e48140c34155892a05528afcd3318f545262f285e1179d445e83281df0aa1171e2b685c6a20b51541614dc38bca17844df4d1da786541c9b84c358aca30d48ce85da98f734741b1835b18f5347661d83591889323e6e184a88b8f46442e3807f20b530f68af8c3d15f931f652a85f514b130f604c80b102ad125e0a48497085e13c22e7d45f2329100e2b584031a29171e8c885cf0b8e02e468e454b991e152c1b18c3d18f933fe33b917e85370a6c67f429f8bde4c7414f85d494c745245314f0b856a3c2a6e1c62d1b86455a746d1131c8210348864ce389f6338a6f4c6371bd129260188e8c941f292450750db8b4a175a689d2651a253a362179574901b19144064d1d8ad6416c8c786029a2b10a498e4d07a33213b2682c5e50bc617845d8429b853634542808d0499ff0a6c68e44b999fe12e474685011a0d39768c880229c5f17bc0114cfd8bde21048c84cd99c5e312a4c7c363131d2cfe67e94b09673135c72e498b845a262a29ec413081a431a208c53d167210542088e629673393420b9128966f11fc23c8b3e966326a426489a294c7330423d8cd885032cc459b8a631a662ce2119d46304660a0486d50ab942a11ec50d4cfd91ee092467e509389fa3b7a848cdbf05d63852845c88906193eb62f78454945311fc23c8a288dc353ec37094d49c5f11ec6274db7a116381a6dacdb51c5e36da6dcca391486142c52c4db79b7236da772cee51f5942362518e6922ad335e66b89a89dcb285c8824e0b9c1a101c705411f823e4a3c0668ee4930726044c6898308f2445a845d077081a41ea011c0230bad41be0729492853f0a7c131505b8bae17640409190a05740aca478dfd049640f2815d06f215640aa821cdfd20ba103482b4e11a08610348224e0f9c22383c2058e0c9c23103c20b9090999f333c7084e1f9c22424c206909899b742dc85a84091c3d20ee845883a999f4234204909283c302cc06181e0850f0a1c667905b19b5422e8458413081a4222845d08b21214cce01d80390005388671084051c4538d606a81cc9c5f104c2048f929bb7376c71794d71c69441652584c3147138ee71d9105081a43f2717d4a1080a38ba912c0c72449379e0da80bd018e0e1a1dbc23b06250a5e1de83b7276e0a5c9994d7d9bd635f46f342db9cd20fa416d4e6b9cd6196a65dccbb27bb13e427a84fd15a132ee3418cbb158a4e1c27b8ce2a7a7273c27a89d2981f131c51a4a8f951e13f460753cba79613f427a8a7ca79729ec27b8bac95572aac27e84f515592aae64284f715552ace9e58ca909ee2aca643cc8709fa2aba9e8ca9909ee30a2386c68324ba0ac4108870c958f13dc27a8ac6969329a427b8b48a40f13448e551f7849a481a748d45b1d22470a828c20b04f12a7e98d8a9f09ea2a827fbcaa309ee319a6cfd0511fed16ae32d87db0fba1ed42d5431588f6178c1fe8d9f062a184ca7a8285032a47da9e5c4fd09ea2ad29c7c4f9109d338673c938f00692b5e68484f715ad32ee65d84c9098e338265dccb7098a32ea9e0c6570b854eee06e91f8951f2a3c27a8a909bc7122c6f1458d8be2537c2c653af842a38aa9cdc533292d441e2de9106a72b046408b8560a71f05148618fc4a70f13ec4b84ae595ca56149c0c21316b54dfe2048e3aa6f31b3c904536d89f21dea871c12f2786491405881a521c504fe096812f020204fa876c1671b492b168768ac4a6b30fe487e4a479312291c50646258c7218920d3c657034d12f632384bc99171914645436b8c2a0daa94dc4c52535072e06e81caa5df1784a404ea580ea3a92098c30302613bce2498ef28363191c0d84245863209122d5c6370b55481e02d9206844313f4110526388de4bba418c5b91061183e206860e86d719f41b5510181b656f201bc195006d3c4678892629bc718e46f141cb832a072a46bc67b11ad429e2f693d08aaf429c88043d987b2155c2b84c0f89ee303a9aac4d104a933ae7c88ceaa29b17cc8a65351893e18ca9a3c09300ad4cf627984fb15a54cde53984fb16ed225615a8894a6330ad492d523583b6524407c9524a33f0d8c5f4519389f239da56eccf109fa2b727d1c14923253c6e0969245092a12924abc48b0a16255a672d31909fa3392532cf1b1f462992876c4f3158d3e8e27a8a669e3713f427b8b3c94d729ac27e8b40954b316c27e8aa49c6f03e471b4f09931213f45154cfba33e06b491a4cf399e633ea757c1450069052e0a58eaf09de) (ReplayFast.packedGroup 6 0x49604d80430bda4c3c1758657024a2c5c5858b0d15ee1cbc57041b184c2494a04dc22103320f5c2f681b10136010c32b869f28a60722110c2210c8606c432d819907ae026c8648b3d271a0c72119c3ef07ce48a401a84a1028a473a110c043036206641eb809b04420726321865b0fb61d1411981c9063b2d4c0978b4484672c8c0978b1c84430d3c0cc956f0292125c79a9095002a048a0d8c0430bda4c3c18e822101360c7c11982cb0c86196c3ec873d22ba1f6c3a287dd0c6a432463d93e1039206c458f431f808617b498782ea863b010c2f6930f2ade066408482210982026c321865b0fb61cd479582338c86196c3f2875d15f62b7c57c93191611088611985ed00864c3c0cc86430cb21f6c3a287dd013618d41f782eb2192438c11081c918f50bae0cc83ef07ce55bc1a6829d19c21284914429d8abe3222119c6430cb217b4021930f2ade0664084873f0fb2026c32b837f07de0c7c871822103e20afc3708af51e162cba110c657063e0dfc39f809b057e1b8458c8f0b15c5072647882311e3d0426987834d0292125c79a90a9002a123c7e2409b8392190c02186570c6a1cfc0cc86e107ae170c092865b0fb61f7439a8fd1013604242a58221099204bc5ce4221977e3e2c5d741098abe04240978bad176a2e740eec47f18a104260138ba3175e45342db409b8cae010c0928a170392190c32d87db0e6a3f443f187af0fc21dc43ec81990cae010c092873f0b860f5c3708109025e2ed45ce847f01361a0c44e81f10a7e042c8db8b98821306641f783e7004e2f2c08481f1171104962f6930f024907260e48657024b1cfc37082bf024907262f68043261e433c32180430bda4c3c32d873f0dc20a040e487e10ee206641eb812f01362ffa0e4c29d180904be3f086af0fb61df41fe41258642427a04dc47f08361b6c126824b2051010e021812504420a9c31a809b09924714560812f189633649ae412f89922b048e2854b0ef5026e021812f024a088404d82a7039207745bb8c591546313c1088479010e3afa0eec4c10c86196c3ed87351fa20bac33f41c992a207745ef854f03910496021831d070e04bc092851704650e1e092812f008617941c341258086049409743878cbe47341c3467f8cfe13248e28ac10ef62dc233fca7f16ee2ebc27e8643113a1dec085867923962efa119c65f0fb61cd41c3867f046611fc6b6889512e119fe53f8b7717462ebc27e8def08f235b22a7c47921de301228bc5170982197c3ed8735070e08cc23f854f0cfe22565a1864314f5153e260865712e20c846af4517808629fc5d784fd271a2f2a1c3c2111fa22d0c73b431d80860bac34185e30bca2dcc5d58b9d0c8634b45da42eb8bc617945d741258cbe0a0479187e10ee208cc4b8829d03320f5c30a90ef295e04946a9429d96ca304423c91f08503178c2f28b5e83bb178c608412f8086432468d8657064204bc59891c50ef62c3a097d0c91a3625c41198b371abd010e09784c100861a741109417254615242a8906503ba495490e94d48443195c190873f0dc2427c86489ab133a34cc4ba412f8cae0c84021869d0abe06642f69039112a197c3f086af025e0a9c8379455058218342a785510be6128418e885c825f197c3f086af0fb61d143ec80430bda195c39f85c30d7a22540cc83e707ae1b841908635213e0a044c1812f29aa4c042f985ff0ac610c45888b4503e22c72097c67f0bda1af434e868d0dc2094c537812f04420ed491b829d26e2145c1c342218bda55bc0ea81dd07321a8c6db8f7510ba3a7c175841d14be2b841108b1094df2ac454f8f1f1555260e9c689710cf62c9218ecaa909ce0c724a8cc1109922ffa44ac5e30bca26da2a5c5e30bca36445ce431d87b6260a134d1c51a6e35a42068d6c8467471456089708087111c47c80428213157cab79095191241aa021c73f0dc20afc32b831d213e195c864828119ae066402184a1112a197c3ec915d21920fbc1f383d70abe55bc68e8c6514de217420e823319120422119cc810a95010e32b84470e7e1b8432f87db0e8a1cd40cc83ef20720afc18e858f0c6a411c6b0907d04d242f477381ed12a2010c1194a6f83320fbc22385f312a24bf44d54895888e23e444a495183320f9c39f855f2ade425464491570b45225639f81990dc2195c18e82bf07ae427c32b863521920a044a89243271a1f9454f8ab3112a4f2a4a8c2bf168a2bd45378a9b08f22542644c2d9270d31ee5a28f8b169d2dbe1089562953719e46ae8da115d91f0621584232b5e3e92223d3c10e7d0ff63e080df07f909be27e844684d30dfc0cc90391ac2411c77390e516de2a6c63d826904de021c60b897118be3224484816326c14e1e39f86e10fe546aea0791aa94c313f4530533d8bce17a45b94aa5a4861f6431e8677154a34144274aa599ca321c0f88aa4a2bf18f433b9243109e1f6c99e8edf0bce2ba263dcb6f153631ec2f5915ea67b2bc42f58b40956329bc27b8b4e8a9719643ed877d109e349433d8ab1171e111c64443558a96131c1aa4b998bca178c5c14af397322bca96dc6330412455a848d0911c85388e99e89a89c1b0e4470682471c4504260848034a58b15942db4b9985722e6295ec4270191434613992db221109d615982748b1b179495e43e587ca1632163c04d058d2cf659e92c49d2b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1452559ca5d00262accab984fd15152ace2f38a5d2a8a29742f380132702018a52eca5d15fe551c5744a5d8bce010c52e84bf156613f41114ab38bce4e342d583dd162e47143bd4a5d955613f452e4aab8bce16ac1ee938d181924e6ab182cb26ae4e4c982835b110a46842fc819f1e5a4dba2d5c6350b56185c30a94228aab490c3f086af0f7a155405f9001080a24e2552c5551bc52a8e1698f20953719dc3534a49aa8e2f2a4f0c5551f65260e60a84fd152d25462f485e716bd23f669586150c3a3a6244ec4a518f2544425147f38ada1fca44ac4911491211e9ee8ac48ee30fa4846436b8bda0daa11cc56904711cbe2798ac68cff15ac68a45c18bc641321e5c6471a6108de01c8236829b37d40a643b7832e409a1b5c0c71e49089e3238d74824b4b048e540ef8426018a055c2b310d9015e31e867726b5004e02180ef0026015c5bf95472a8a2bd2031c36b27be213a02bc9dd002703bc092804301563e7c00983b700ae2ba45d7954d1706389caae8133044d015e02180131f3e015c44e8aee80af010c1db8d0500263e7c92187e30f5e1f6c3da863d2ae6553410a9289079615e42a9861f02160f5c9cf84ab0982015c74a8b8680af12a4314834f11fa4e7c92187db0f321df41b893b91c4e050429f813304c208a4a07908724c20a9c02b808302e2023c03186a30d0e175420e84df1cde2efa1dbc0131306341444a4227975a486c5d540139f3e490c3ed83b71a0a089c574954d042a2e0c1e583712772042c96580132921089e1a78f9f13223e7c92187db0f6a55ccaa68215079615e408583d707ba4e7c2548ba1173e2e043188226876f3e7c1db8ae91a0a1cba1dbcf9f0bce0edc6998a5a876f179c7cf872e815703bc0218125139e264c4d692430fb61ed431e821310163e5c05585530cae30242e286530566513c91e926081df010c0778a52844318643e48735201503be09280430cee18f492187db0e421cd411089bf076e34144eb884f01de254410893f90b8103be92187db0e6a010c32b89a505ce171407743b7937e194c92187db0e6a18f433b8d05109e29ac78e8ce520160b24138c5651e410886092804304e21dc40218d0524861f6c39a87210c7a19dc17383b712a2088410893f9109e170633f8c968443304c1108c2a876f195c02185c124861f6c39a8847076e03be0ed834f02b20e24108900b05ca3fcc077810b030a222470092591ed1211e92187e10d5e30bc603812f18251dc6021812504e2490c3ed87350e4218f433b8d05109e29ac78e821127f2321c33fd3b904a6086a138d2430fc21abc5e68bb1174a04be2fa8562824b09c402186350cfe04bc56a89e10cee490c3ed81250cee2bbc574936d15c104be02182710cfe04bc5bf85150ee2211c3fc95470fc2305c35785b6908f551c616477186d64cac3988b6a825f010c138867f0ee23e7c4e7863d0cfe490c3ed8735025e3e7c33b938f13a91dc602182710cfe490c3ed8735025e19dc3b8909d16bd1dc602182710cfe490c3ed8735025e18f433b938f183612fc5b2467f8cfe25444f0467f908e490c3ed87350cfe1dc45d8467fa4861f6c39a863d0cee19fc2f5938f183630ac7158c6e8cff2f1c27c8a5e8b6f0acc78b42718cfe010c4f08657064209c42db4a7b926e52b233fc67f0086195c53d8515064217148254a7b8cfe010c423cc3318ee2dbc5e847f98cb6551c4b6467f8cae19fc190827193da09c426087f88cff211c02186570cfe084c19095152095211e32b8a7b1f1e0c8413887f986a6211c3fc4a7ba4861f6c39a8043137e04bc3974a6f856609ea52fcd05271904967cf81251609278657a8b592a8e2c224c1cd1b22bd25465a88b41113b13e48af4895a71a5514791477198263f4462d45b795aa490c3ed86770b6e264439b8aff21262972397d5450dc34e34364ca7109fa2d7a33fcaa50b6e177c35e45b79e124e321dbcb55108e3622097c5e9267a179c9d78b5e8087111c09780430cae0c94329855d2ade066498682d5076d167ea18849124d5153e2f991fa8a97178c5da453f85a6241c1a1451781a61b22221c5630886123e2f994c0883719e45e243fda3560c5a1cbd12f06210e1e06391d686ff0e447068df886ab4a44254431d8c5a4e54254430f894a31e46dd429da5ce08ca14bc1db069e4b4211cc2d519e908ce0ed92351e7504be0978a1703320f9cab7804307de48842af85ed0466111c3298d3f26a200bc67a823b04c20a5c11c8397074e0c3a14bc34f187908e6223812f008606642af83e72ade0fbc9108d3f046633d41308c9524d6126c11d8cbb205643244c1423383320f9cab7804307de48842489141088d072611c8022825f066439f80430abe0fbcab783e70bda195c09783ef2ade0f9c91085ed0d7a170c329859f26fd04be2e183952442194c69f926b005e08ec24d90351c310496a648afe8137076c34e834f052d010e021809b033204940e483d70c6a08cc18e829d0fb604bc33d8d8b02160d541bf8d9f0f610dfe32b920686ab18f434185e318b2312c3a0850518a90c7e27c93a2853b310461c829d22b104be639812f18bd0c76921865f05d731cc2648c52846725b4119865a853b30ec0978c4084672f640978bde844313e49c641c9833255bc1a6829d0465049602185ed261e0bac04d812518ca27841aa91371f1d) (ReplayFast.packedGroup 6 0x1f643ed85ef18ca3a6ca02842b20b608bc2f98d3918321cdc2d5414380c6519c247856f06a60dcc0a180af06ea15942aa82eb016a46bc1d187db0cfe1cb42f9838113ba1cdc4e2414386e60d4c632806328ce123c1a78657244a47946f3839502160fd40a182eb0fb61cd43a2822f1b36306439b8485253e2e22117cc95045e0a5c8f18f2709e630a21cac185218651e4a5c437380c6519c247834f0cae19541ca85ef06e61cf49618185246e051472e473d822e04648c88e2f04c20ce4395d15723590e5632b865506a6018c247834f0ade48946f385ef08060e5497282eb21661cac39e92372a2e061424e910711ca310a39ec5ef0bb21cb4316856d1b8213446ec472b8fb627643a287350e6e12145c642eba486197c32d864305d51b8e17493d50d93098401a45558d46155233ec42b266916ae33b929f0ad515562f793d50baa097c95e45098856108c3bf814b23b50c565c488bb16da466445e8b8f062a2e320a1c5ef0856108c0a186a31029050e215814309dd123e2b78222890b470c49694b4862b490c3ec915d0c7a14246c485f522e21f3c0d08931090a0d9c395429d8fc61ebc3f086af0fb61df448a8314852f2924616425b8b5639e20abc297053a055a117c48f17c5088e10f801282c710ac8d140afa86202ba077cec90b263bd2031c0ef00c6058c1119547138a018c0778163044619dc32180ef0cb6551c3f2875d1e4e08bc2f0877b02ce49344d9422faa8e190c32d87e50eba1f6439e915d0cfa29da111c6430cb61f943ae8223045e2ff45b5865b0fc21abc3ed87b50bde3a242aa85f30856108c3648450845f190c32d87e50eba1f648ae85e1271a13dc1178885260a365427f82b50be642cc5b1422f97ee10ac2489375043213fc2b28d7717f5088e5458a99260a0ad453841638446551c5be82232a8e08bc0318eb909ee2dd412d842b092213ac2b284ff02c508beaa38a728447018c31b896d17c62a1c32d86770bc21f643ee86a722ba13dc117856504451b261eb92ba8cfb2a144378927127116ae13085568aab196caa387db27a21552057c491015e469a2aad5471dbe19e461443058cfa1a0c8f140ef8aaa16ac077954717962a142f084fb060916ae2aa80ef00c618dc6168a9916d61fe42f284fb0fb655b42d5867907ae469c61445558aaa018c07785ef0d7a018c4b68bef0cf6196c8f187db27a21ed4248842b0dc655d41eb802f276e1f0a2b5cbc916ee2ee45528bbe8aab03bc2478ea72ac5123eaa38b7c88fb17cc0034473a996123c9d241cf9fee13ec23e40ef81de490c3ed8735039e11cc75c8a93275e14e65a484fb1e85145628a84f309ee29fa28acbbf09f629f2239c1cf01de11ca23ec4f3154111ce75c93371f3e2a4a0e7c063039e15940f841cf80c610ac2f792430fb245743ed87b50c7a1f0431685530ad615b49c184ff23760d4c75c86830ae20f5c3718fad09520d2c0258f1082c7490c3ec915d0446551c6bb8b7a81df19dc92187db0c6e17843d8806301de159410681cf09ee096c0b184732a8e26c2239c1f117d5096e031822f2a8e07c45ba422f97ba07c62488218839f018c0e7816303e1086621193830be64eaa0f8ca751f3e2a220b1d2430fb61d144788f1f0be6094c9ea40ef8cee490c3ed86370bc21ec403187450e6a083407784f7043207c4484954702c61f7c4d841f1a4861f641178c2503e22fb2117c56f0aaa069a10cd2430fb2457403182232a8e2dec10c8b6c84472f745f08d77092255a2106c5ef0d7903be0e7856f041a551c077420d952e349c54441cf94e63e7c54340ef94e629c4111956280c715bc03180bf0416556a031c5e101de2f6432180bf041645b41eb80bf0416018c5478f0323364e7a077c0bf0416179c25f85e7017e082c03184fd153202fc10585e724861f6c3da857907ba12fc54640bf817e010c0e78add039e010c05f801301de32ac6098ac924861f943ae87db0e422ec43868a6a839f03bc02180bf19e2010c52f40ef817e010c0e78add045e010c05f81cf1e3a13f456786410cb61f943ae87e10d5e1f6c39088811106178c077832715020ad48aa8e891b4a1ab421f847d08e617ec0c9827b26d61b4c106871d04b5073e02180bf0bc6073a138c2d90fe508be0098043017e2ae42f18d33196903be3ec915d0fb61d1454a8acf155e516c5f394bf02661e1456940bf817e273caa389b6817f03bc11782d30bce145427e84f50d92551c29c80bf05a629f4541865304e114e6aa383dd0a711b2627e85e715322a3c92187db0f6a1b2405f85711306154c3298f208d930f7454645159556179c182c5ab07ae23f4085939f2a8e4e3420d8a60845f08bc4a885e72a8a0c143648a990a2a13f4031495192a2179caa38a5d0cf6298427e8a5a94c3551c9c691df109d297653a8d33171d254611785e7060a2c24364c5e70c7a4e341ac91370d910c165448d3317dd08be009822f0bce55145458be509fa19ec427864117e908be0098b190cf629842f385ab12e20f5c2608afb045e23f2077ca5d01de55cc5608ab317b2190c32d87e50eba305c1ad910916bd03be5598a5d060a190c32d87db0e6a4ebc5af895101dd0c161828bd895832acc52e8013188a190c5f9941d275d2ace56084fd0bce29745599545150e2a64921835b0fca1d748848a709583179c52e8063271a)) (q (ReplayFast.packedGroup 6 0x40ec207903c83cf34140f38da5071e0e4ca4b841b15d62bb457a8353256a2a04574850b298618dc27a92f883cf34143aa87b503ce18dc2b885790c3624b43d884f505fe23f457442ff842e3b6c57f41e7950212d451541b19a0a47140d88ba5194632f46688c071b4a13d431c92d4836318dc49c85790f761edc3ae81b1193a251c65041b1a92e46141c941ad96462c7c2498495092218c431686292352517c0f187a1035a19b425586870d124aa40c481410266079c05982ff0be606c421885db04c24a04246828720c6306c49c8f9119be33448b08cc6836318a433686872352124c3168f670ff216cc11d81b085ff18b46b941ad8c5246a424984910c5a126c2d985ad035a517c2d981e308ae10c42ed82ff069a212a17fc4570d1a19a454741ad854618a48d4863103c6125424886870d1619bc0c48afd0346172c17f82f703592c8e58f85b91646126c73e4b238c5218b42dc85b3092a18c433684ab0d0e019491f4b1f8176124495f8dbd016e02b40f3435182fa0d4258ec75d0e761d347484b17863619441924b11a66601aa587c505188d224e4d489971126264a586c633230e0414936406f81aa01ba585c2a32a5a16a42d282f31d792c263438456960b1214ac28bf904222e5a573c3f5095124e649c8ae695f337043e24af79c6638e426b8dc695832b046798d0295e3178487e4ae58bde1f02571d4650a452b8615c8a7886d74c041b5919c95bb55fc3e84ad58d3a4b3a409c63910250a4e21e917d040103460688fae8393503c0e48292959f082c564d24900852b1e22d843523e9119636e8765096e1194ac582bc958b00fc035955701aa3fe2560ccf31a2512be25790d6952b0acc15c89b2895f12bc7be84ad1eed0e4654a83911582091c70684b11b5d2b066fc84b11b590e461c8824d04963d7a54aca9509623d8c7b58db095733e1c7c04985930a28ca559d147280d2abe82790c5049a390a53bc2b914ed2aae71e840b1c7d2a9615890d09317262c4bd4a73831629cc0c44a998fea030c8c14a9787aa10c254ace0d2075295e5118a5707f228ea397c1190e5d2a3e28c90ab2712440a545c5ed14c12a26aaa89c2950f19046ef4a838b7219ba540c2b9056a2bc24b4c991056a26623bdcd191a42348c68091490ef51eb6a079447068118161f68198894f0b1425344c58cee25a47fd84c50c0a1eb2539c1a30fe9040e081863292a319444a84a718bda4c3a535c20b0331298e80085271aed29862af802294bf12447818fde94bb157c2114a498bca17d45244a5b8bca2926a0a9214942f14144c1c537276635da44ad2f306390d0e24885ed0abe3c8444a91dd244108f6169823d06850f262b2884b21b5089611283c91df125b631b92ea92a31a6477f4939842a084c5ae492da3023d141098b6291fb08545af46558caa264410a89ac91e353cc9c19341035e561c18848eb88564e0c27786290c5a18c444491c1062109161698371048a389a1dec6870d160ef2472c25d26e922ee08b91ac9103046479a84a8908f146425c8a631dca134489e4377869e0ddc92548018c6e17843bd47f9a65a48a41f5811909551fce23c92508fbf372474447cf8cee48c23e1c6771a791e1628288008ef7192c2fa877a8eff1074818477b8a0a33fa1e2d383084602a4a798c71035e0f12270d3dd09c11cf633b8d55186e085c5ea472f87d64d1a396c5ef270610ac12e441b8cee106a33ec97509ee268232ac217251916ae33b89c913a225e44ab89d28ad734944ee439785a60dc49dc8e270282051487c940f0ca615941cb4143842e050a284c42b053d1386423872f19c5081e2138206828718dc0a1449d8bd23ef2247c5f323d512162b78ae485870b0c8c1955288e706bc11a440383aa53aa1cac37110310dd62f783e3085211420d8c34d004242540d881ac86e7024c69d42ef804e15bc32b832305de171471d43558d46002a18ac4a103150c160a2834685d7125c20142978c5a46440a394f284bb4a3c2ea422f869a19f43168508834f4d7c0a641438d4e3dfc6f4409b8bde55aa013c063004e076c247834f0ade4a941d8865709a2285c99f40278cae009c34e8063091e5374190809a804f018c1a7848f034e519c32b8143004e096c24983e321d5069e08c92c2804f3194031848f069e195c2b785ef05d61f84357822f031609742b282971b3a069c2ed884b004e18a475640278aca17bc00385f31d36009c1828d78852f08bc32b92a684bb018c1a7848f045e06140c582eb0fb61ed42f786570ade195412e83d71b3a4aec74d8815018a51e212ec063069e123c117818502664b0c17587d922ba1f6c3cc87450bde0e246478355095212ac9cf856d0186031424484c1192a008c40a8253083a097414b87370ad64d842398b86852f30646c484e1184909763a28c650ade277418284bf0e6e08549b08314845f195c2b7822f094223ac0d3422f891e100c03194670232045c01a85ef045e09749228143052e124428c8373036e05d422b43738bde51e4ab591fe852f195c875422f891e100c03194670232045c01a91910216050c63286570ade0a5c248849d0a3208bc1ca849f06e6030c062860306e90e5679e8d8b219d0dd62de911886e7123c031810b022e0464a339191080600d414b85ef0286195ca3c91af08a2109c0649455221d0a5e32b865505d6) (ReplayFast.packedGroup 6 0xae40e646db8be635fa12ec42b0bde09742778d7125490dae1b5873e8c77084485245318562084434187db0c761f921b5c42b06d514be29885330a5e2092298c6830db614c493f473d965a4f5c01a4147828e1264a79414d9c0a469c2af80a904c20fb40a6472d856a3b82383cd6524b9192610882b10d061f243e8863b8e421cd43ae827b20160b9492e82cf1ac91736327866c8b9711fc81845bd8bca3f4410887390e4a29ba2aac5eb0a7f18e435344bd8422086a25cd1510f2212f225ac639283d0f4e06a91f886e33a341b88aaa8497426486a824b1cbd0a8e2d282a328050e461c8902a87732ae47c443b18a0a375c743439789ce53c21cac01d26450dc620b840f22150c367078e1e860f134c28c429b8cb61f7431a884f111a152a123c5ef1f49023e123808f048a3d4c9dc8261011e091c2af85ed053618a41e9429b86960b4c3d68371096a0e52123c2470696023c1b882450b7a087c00985ef060e412c35e85ad0c52189c31d872d0cb614643ed90630f6a0a6c9f48ac0860f091c10f80130bde091404785bd06964ee413082d30f5a0dc4183830d074e41c432a89a4860f2224713424786964ee413082d3011e1eb41b88245060e12d43148627072e1a3435e83a707620ee4aae85190972091c7a99313043911563028648848f16f410f90dd2142418c1238b06877311542de821f07721f0428c84b91512418a22acf5307a7477410e43b99e622ecc2de821f1b661dec39e86a70f6e26a4383876d154d0e5e047834b2772098416987ad048a17b42e5821f0b7a0ee2183c37106960b4c845408f8ca61594047830711fa4ee413082d31f42389c1b8834b0c66041c1cb821f002617bc952823d07620f4c0a880b11f490f4e2f791572586024c24f8454872f194c1b8834b10ba429c2d2853e811f091447e83070aca194c9dc826105a63e8471383970d0e1a74319808f07a60f5608c915687a7127c083815123ce1154423408f9c4e0b4c3298397060e1a1c9a4869d048a23f468b93b904a60dc40478d8315b20c5c2d290a71b664524342872913521c1c10d89c2811f389c16985650ca618cc183868726924ee41308fa10696050435181d70316023c8ab439786960dc471387cd11fa159432982d31a3e0dc447e93b904be0e5c96581db26420b021cbc34b06e2389c3e683070aca0b4c7d083970bde15540488452872f091447e8846860f4ee41a585cd0d1a4ee42e6841d11fa15943298e27026609841698fa106e2091434e863307aa12240838035072e360c0a8822b018a08a41e9892512521f6c3f087990e260c1c26f8a63127222645df4307952614e4183851494c7137c49c8e711a4a17944dd4939978a2d3c1838c289253490c621865e924b12e456c8a431eca013447c8db32292456a1cbce2705a615943298633020e4ee41308fa107aa00d434e8245072e04641d8902f009e4a9a383c70718623dc45b448fd8aca194c5514817a5b229621dccc7d077226a23e6d28b1a911c1e5ab8c31179d0f9632b83e500851a56aa594d48c3718d430d466f8bca4852324c5f10ac24a1473c461b8d0a3b7442746118c9e2a0a2c6c2b104223b822b8d4cd0d2908261048c00896b0d2c2d64265856608b49238fd08413099464f84b5198e15c4104869b0bda45da104c571199a332c5cf82091992490c3ec915d0fc21abc2fa838106a6462c1328c9f0bca24c49c68a63054e4b2c6624571957e08246648ccd0bea462c25a8cc70c7247145998b9f0b1a084452d80ab199613ec27b8cb7198a330c1f487a684cb33341048cc90bea0824664826506a6521c59942658ae246e4626826518fe0b4c31c91c5173e0ad42f28e8922ea1f343e48721229609ec129816906820d3455f45ad85a646ac29f4571a6522e7a132c20923160b341ac85711b0a1a4c3fe88050e8a1d749ce925b04ca2e7a2b8c2090bea332225acccd0412332459983ff173d106e10a8ae086cf17a490a420996662e7c6008367198e17a410485f30e6e1f2490a4367841217cc60083670b722ccc6658b9f044317942c6822124290d9e5cf8ccd16660d9c2f28c010c72194c10485f3238a0acc108944f19961a9464f8a7918fe0b4caa18cb701562afc1a6841b090b3c1c9de9168883713e48d48cc486cf08242f98929124a47146268b9f0bca2ccc1598c010c7208447e887390e661cec39286af22ba09ec66686490d261a44342861106ce068422f843f0a4e034c8bd42098412332c6008b9f0836551c663441b98022e7ca6a82530836194c9628b3304520844159821b27f61c44391441b98022e7c626841b0fb61cd47e88b32883708246658eb318990bfe986819884132e7c5998c011afe331c143825304110a1e10a821b0e4646cc3db900b0c42205a104cb33180235fc6638565238a4f542ee8cb71d6e13d427c8cc30e0e33120ffc40d1621079e54084848363410c82a8417081637e20d6c1ad03c6133c34c849121d106b60d6849102b206c425584cf0cd6517c3d08ddb050e38e47749103121e43c20d8c2bf16462c7c24981b122ae0fc410f81ad0c6218b40f385a503fe4f520f3cddd041217bcac041b19646126c02a83eb07ae12443188489037206c40f3841b160a0bfa20dcd050836121659582b3172d106e31b84850af21edc20d82b31b42251c593441b97263e2c5ca42ff9be2))) (q (q (ReplayFast.packedGroup 6 0x41dc07380e320d241ec22e81c51eda064402d838b22021be40518e34838b00540809278827704ec83a80ad016a02cc9099069016248247618e07002a18ac3188db720f639fc35a871504b210cc21b9079079a0e5c7dc81c50ff6058479480fb00a600d4722820520464f1483341c5802a02cc056826d04ce408c83381fb00aa4254131413b815a02d4059921320d202c49048ec31c0e005431586311b6e41ec065843d02763ee4487941902c209b4794902301f6014472292df077e15bca54413b816202cc05a92091d8641ec21e80ad242641a47038db701ea506209bc4d3026d03d600a862f0c5618c4059826701e904de1e8907881eb3c5483340379c0e36dc73f806f1d86038c9e4401581ea3b0c83d80e320d21ddc83d907708ba03d476181c520ea013c09d907d1c0e03847fa80e320d200dc6db8137051601bc00093c706520054839432980b6064c880877a826f41ec07a8ec3038a41d4027813b20fa03847fa853501c641a401b80cb0d761bfc8408015026e41ca00ac0b5016202b455480bd25ca15442d186890d3a4aac2728014838b03d476180d1006d03d61949075038a02b405a8037016603d47fa921320d2381c6db907b1cfe506435a82670ebe419c30390830ba20f0c83c4329838a02b405a8037016603d47fa921320d2381c12ccdb7283209b4133902320ce015421c8583210108de22d9078838b02b405a8037016603d47fa921320d241ec3bb8433006e41ec21b9079087a41d41e683971f72547427180ad016a02cc07a8ff5242641a47038db70ba21724833827f04ce071412c87190e2a1ae411b8a810d96427a0e2c327065241cc1cc8da681eb381c01c813b20fa00dc6db907b0a6a0a2c35b86bb0d7e1b0c37f878d019e3ee41ab907501ea10cc21b81c481eb36dc83d80cb016203d404584871e52116c49443579c0e04ec83e80391b6e0a2c35f878d0d6e1b0c83d8535006e02c421e8045158e03d449c4293906a3ca20f5c59d1f7104ee0f59077006e02d407391951fe9039e7618e07007241ec22e8db7019606e441280e70d8a1bb437e87790f160a9c73f86b5052641d409d8487019e10cc21b82af9f720716a909078827701cc83d845d00c2032c6ab85250a66465c26982af086e110483c84e71f7205740c781c502761dd41ab9178855f032c05880f501163a0c49c42939cfe1adc3b18039087a0f7a0f5c0371b6e032c70380d120ea07ac035803b0f5907ae35a803701c2034483a8ff501c641a483d907708ba01846db8607210642040f590732606126c2d141eb86a60e2c88083b5122103460708ff501c641a4703907b20ee11740308db7019600fc9a2806b0b1e1ad435c875f0c0e420c9819073032656ec1e1843f20cd028e2928c70806f00dc83b907b20fe11ec0519079016202cc05a907b0a5a3fd49048ec301ca41a40688267108d034605880b3016a41ec2968ff524123b0c703803900b60394834845f1b6e032c3f486c50ed21ae4540802d052a0abc35585070406100483a858f0b0616fa051d07b0a5a3fd40729069016202cc05a92091d86381c22f8db7078e10dc0518c210d8a1b043b4875f2696140420f40a3a0f610dc6db84210ef21ae4159802c806f41ec83f845f1b6e41dc3548ec305263fd40728e0720d200e401b9079086e028c28b82a912c900de70380e520d200dc83d845f1b6e032c06884870f121b0c44c87e881a303948348e0700e6018483d845f1b6e032c0588433087a174483a906704fe0344908871d0d9a51340cd8f6d2b6a3ee2068c26704fe0f340308257278a07ac811926d150603440cd819f1f7203fc7b64a838d721b2c54047eda4ea3db2149c07300c241ec22f80cb032a0a4c90f87a3904a381a149c2931c0d10fe2e890788527065401b85f320f6117c6db80cb016a355c6ac88250f161e8c2438433086e10fc220843d20f241d4a2c85d109a60a2428890e70a1d04a62509074806f41ec22f8db7019600dc83c83c7086e04a201bd0830fda41a40728061006e1fb483480e51fea0654703907b08be36dc06580b50bee17ec1499075104a1e2c3d184870a2210cc537c4d328b120966db86b91cfd00de7fa807320f636dc01b86b510491fb6303907a8d5341dc83f907b01c641a43f686a90eef181c84146a9a0f2381c83d907f0eee1aa483a4777958e1e243bb83c28d5341e40708ff5032a038c8348e0720f629bc833827f15061aa2537c04f20f2038c703907b14de0a5421c8583214d0a56703909f052a408a537d07b0d6a1d945419292908f181c42348fd8ba2420a3f6c0e11fea0654071906900c241ec22f8db7019629bc24386070866420484185d120ce09fc7d788fd0ed21fb247ec0e320d20184065800d07821b3483a9211009e23f23f6d07b01c641a430390831c0e1fb4541c58f2b5d29be0708ff51c0e41ec6db80cb14de038c834828504fe211e423908295034f1c0164a6f80b61e2c3c386b9006e00040354a6398c622247dc40a39c0e00e402d906900e641ec22f8db7019602cc21b8517090e25941338787213e419c63180a3233a3ee419e907292733ca4494c83520f124962098e0691fb0f342e883f120ce160c9e29022906b05640ae8fb901f220d244cc267108f174483348259cfe381a3e6cfb90f8322247b647ad89423ca23c8c63727591dee37c80d70a6a) (ReplayFast.packedGroup 6 0x3ee413e8075032e487a012c0391e5203a407580248147101422e82bd096e1b9c3b793068083015c01c8f2901463b0c83b907b0082034c0b281611fea3ee47038db716221ad40658f6d08ca08fc83f40cb81fe49da051c0150009015e02b80a320fd015e01c80571d863de427180390949028e83d8e0701b2028a02bc0570117033c7fa405780723ca402b8fb902c2010202bc0cb20fe139c703907d20ee103c23580cd00723ca483d804102b205ac1d287a11eda12c422e80391e520054292805720fe139c15d854511c23d2c13e8031035653c40ce92a5066641ca02bc4b108ba067c232808b0f0e1e4c24380570999033e01c8f2902ca0102065ce07019a028e83e80391e52381c01d907b082e01ac35d87950a5241dc25684ca808300e479480a31c0e41ec06980391e52010404190770db207fa051c0eb01da1f32045c0eb096e144c15e4089896e1f02034c0391e5206cc0d481af1eda3fd47dc815b0dd500fe01f828a807341ec83b8039011241f201cce0720ee41ec22e8129007201a429280a32aae4a1c8fa406f8dfa1ae4aab8e06807301bc83a80391d8605ec7fa81751f72063c03481590a4a381c01f80d5038e1bf435c902100d501be70380391d8605ec7fa81751f72063c034852502b241ec06e81c70e021e3437e86b903020054045806f2a5e408c9418d9701960b1c99393c8819710cc2268237090d022e067907a807301a40ac8525011641d470380cb1fea41ec01c80cf882e033a01cc0cd1cfe00e435d907f0dfe4332067c4a120f9032e0ac806902de074c0ed8fb90fda381c066805b00e641ec06780cb08ba41da067ce070d6a36dc73f40cb832e1b74374877524024f6413e836105ce0c9c1be907281170564703890f20f500e606e80391cfe1adc35d86c30dfe022c9ed80cf08660aba051c015086610f42c88ec280d301a483b408d80a601f40b780f91f820fea034c06920fa41ec044c40b041212b4258907f24f63db2034c06908660222034d07b094241d44928e07007e01a4aab4089a15641ea034c6b70ec60f7c83b4037823603f4251402d88da17dc8414025a4ee3db200ac0371d86381c0719069004a41fc0168ff520f636dc0658069002a419a034c05b032a14b422f8e851f5e1bfc35c81cd057201ba00ac0371d86381c02d80e320d2009483f802d1fea065483d852d08be0054317862b0c62032c059820504c63c5419c8fb920e601d41c5870a806f009483f802d1fea41ec296845f1b6e032c03484870f121b0c01b808b0072381a01bc0891e5200b47fa8037016205640ae81ea80d341ec21e806920e9022683d802520fe00b47fa852d08be36dc065804102ca011483a8069258e022a034c03720f602d4219843728b241e2016c02520fe005405a80b1016648240728ec320d200b479480690dda022413380f520ce3ee40cd820504c6058407692e0811301a436280b1016602d49048ec31c0e00e401b907b01964ce4610808d20ea41e4219945880d302c405980b524121e8c761402d806e009483f80150b2a3ee40cd8069005a07ec10e402d816202cc05a92091d8601cc703803901ca41a483d802520fe117c6db909f204600b408f826d0d6e0a1413f86c32106419c610843e80d3039483480b1016602d49048ec31c0e36dc83d805100a6427c8119075005a09b49349338806f00942699371006e056483d802520fe117c00a80b1020a0cec0a79073067e068483380691d86038c0708e0720d23fd4742852d07161bfc71a4069802a00dc0ac833b20e60414058814f067e419c012907f034241ec22f80cb1c0e016c41295ba806f41ec012907f08be00546db80cb006e3b0c0348ff501ca381c83480a301a23db4044952901ce3ee2044c03900b601cc37692030d721b1c368802d05520222073c0e520d2381c6db80f50ff5034608092768147009483f80150336067c0d08fb91eda41cc18193c280d341ec012907f08be0054065852d032a01a483981311eda028c28787510e02071a051c02520fe12dc83b4045887a4b1c0224069804a41fc0ca907b0a5a00dc76180cb038e009483f819520f614b4039845f1b6e032c37c870103d21e3428884870d1e10dc84190790ba20a243ba806120ed00de83d802520fe117c00a80cb01c6038470390691fea016c01b813120e60e2c14181cb14c61be201bd07b004a41fc0708ff50a5a36dc0658f6d0dd61be42329076804b00546db907b019604ec7fa80a3004a41d47038ac5007e1ad435b86bb0dd21b0c37f80e71f7200dc022922d038e3b0c29280e3232e41a4269838b027241cc0788068806f00dc761813b1fea039c7dc815b1e52012c00a80fb01a2046a073c02520ea36dc09d8e07158a1ad43af80d1002a41ec058810502a2238409b4037804a41d46db813b1c0e2b1435a875f01a23fd400a907b0162057401b8fb920f204140a884d307a103460ac802520ea41ec703890f01a23b0a012c0251c0d028e0c9819120e601a60988f6c806f0594149402582763fd40e28f6d0322016c00a907b019641dc22e80e701c6013c83480370d723ebc833820500d201e403a90791f7204140124069802a04ec7fa907701ce038c834805b038a3db40c8907b08ba032c02780370d723ebc83382050c62028c839806921064efc9314037802a41ec14a803703f64f32051c13b1fea)) (q (ReplayFast.packedGroup 6 0x11e44e7932d04aa01bc95f93a709220234a79406f93ba275c4c984ff1916276441780b506a901ae00389cd08fe11e44ea89cf00d3133c1f48254800f27744e88647000e275c035813913aa53fc0a889d8800f264c4ee800713b2322c0f293a129fe0f5c3d34007823e17844ee89d10c8e01a44ea94ff21a646942f98f9b000e1dfc4e94069823e05844c985e113ba1a640ba89cb00d20ae430987c70fa245743ae925b24762724037808913a505d626785e10c6e27748f986bd02c616aa08fc56f023d05862b785ef023d0546869813f942e1a0c80e40fd81fa264a09dc25d15c9047e08f89ce8273193c2dc91a9139a3f744e789d508ee434c27c89d113ba04de36d83b080d71a64267806b13b204a62dc85cc80d72744323806b293612449d089ad0bca4072035c9d10c8e273c2f192fb203901a600989db099e272c094806900d504a633b89dc80d7004c4ed85e10c6e1a143ae8393037253f2009c65713ba276c09489cb24861f6c3da89ad002601ac4ec413182ee53ca009c9ad0ade009c92187db011e272459a85650ca604c49e98703002504c62f781f113a613dc2798979261e2752094c9ad13b618f42f48677105a20a492187db0fc21f94357875d0252273c849896d056a3a242fc85fb226e52bc6d2835f073d04a64d689db0c7a0e2409889d90aca490c3ec915d0fc21abc3ed87450bd219dc42785ef05de3a242f981290bae3e6c4e4825313a652fc26a832e8263276c92187e10d5e26b493289ca8253490c3f2875d0fb245743ed863d0cee20b441489ad0bd23b7c09489cf0262274c27b84f32742366c15a94af1b4a17e42fd835f277504c631e806f226d04a64d68edf05a620bc219909327a625e41a68149092e2f5c2488881068e045c364411f939a264c4eb804108f20f742f39251056626b2088c08f004d04060888101139904464e689cf0bc627444bc84fd098e15aa080c1110fc21abc0804111950e2742080c9cf08f2178c309806913960564414838914e2433c4ea865f09f20a7207ec657135a0acc4e685f107d2376c3048e2081f7014499240f5925e1622078c243281e3bb2076c4fd0bd61a9a073ca2d2a16263206eccdd1dd903667fe8b5917a2084461940418caa010206ad22f208103469968e64819f491490c813e819b161c1f48e690639025e12994d4811712440a381f11b824642044c4f728a625e2037c5ef06a6022404589c706b6272c037834b0c5a147421189d11ee62752045c9d10c8e022c4ed8491012d022e4e8864705a610ac2f78651019a18b42b2938329e613fc444808a819b191c21585ef0152108c2f98e870d22275427f8d97066e13ba044c35313920d641b189cb138e03344ed91f30ca20c6404488eb0532126493c40cd93a2191c21585ef012e18b405484230be63a1c69c89d509fe4c3c277884b268208aa04bc42b0bde4e0ca79821909fe222431786270aca022e34883170be6503c2ec4089a3e60c64478406f8bde023c71489db004e252c4eb406b9016264a034c2b91325016e31f8e6b0b31015e31c81f2807f179431c821114b608c48b44039857e087c01d803f00ae016caa38039056a0acc57d405b807600fc2f0805700b6087c15f8325206e0ae425f8b5a80b712fc56f40578caa00fa024cb0104262d82020c9bf13ae08444d2403f83ce0afc19285c5217d00b638787550f9209441279497071a183430980d5051a064c2fc85a7005a1c24378403b857e087c5798a8900730c9481b401b8d161a1c8b383bc802f26447838998802b381c00a8db700723ca401d801b20f241dc1e3846320f6036400b806a802b41ec219801b20f2005421b84351d86502483a402d80b647a4145402580b6105406a91e9007d005e00b86b4803f32b428c401b80363b0c012808a803741dc01c8f29004a3fd40348fb902b6063c076807500ae007c00d907b0866010483a8081002a355c6ac804904fa03240da802d20e50126202845d0782018406e80490eea487c8fe91f90dae1d843b4853302220f84100820f15e101a600f847300af006c83d804120ea101422e80251fea037421980391e5241fc03781950a5a071c243815b0f163ee43b480890405007e00d907b008241d4202845d004a3fd406e843300723ca4235842520fe01bc0ca852d038e121c0ac815b0f0e3ee42328d831ed9006e0128ff5008241d401c8f29002a41ec06e801f018a1164235846d20ee41fc0379083032a14b40e3815902b6025c7dc8e070036555c9a281510d6a134c0f485f50a21007e83b8e0720f6117402090750782018402b801f09fe00947fa80dd00723ca4024841d1aae3564aab93450d6a1d9437482030c9601a4292853305da3ee403a80ed031e056c8a78139259a1a847ca848b059a156c3ea4069a0f6010483a95570d761bfc22e8061003e00947fa80dd010200e4794801500d2032413e80cd046a3ee2066c075031e056c1e9401f804a3fd483d80dd002a41fc0ca852d00de071c0ac8097003e10c40208039273d01be020806f20e9015e020892520e900b614888fd0511009683d9077008241d470395570d6a1d9435c80d900b6015c10080251eda032c0d28fb900ea00b40cd907f08d64652016c45d0102005490f827d005a0322012c45d00ae009402090751c0e555c35a86dd0d72036402d8015057a41fc2a182ed0576) (q (ReplayFast.packedGroup 6 0x99e05589ff04c61f648ae8a0104ce27dc248894a84cf10cc2f6826713f227fc4fa82630fb245743ed87991402142c80485f310ba10747ca84f712fa4c3c07789b113de14c4009426793fe27d426382630fc61ebc50085051ff61bbc23f85f313e64a6c52e89f684c7280492189fe84b30964009425d8c864e2a128c5e107ba1fca09cc655015615bc6e189b9027215e41eb84cf04a904e612889c101de1954055856f1b861a643d987bb0f6a1edc8ae873b0f9248e44d889c50cee191c09c85f304ba26dcaa0818f048a05444d7425d8c723e6ca6e917f0d4d04e609c869084a31954055856f1b864ed43d987a9137227844e240ab802609440168a210156287412cd54501dd07962af8ac88157157c0168a21159e00b4510956313c6288c31e936513e2023c501819b1369017e8d987dd286e0b7a016d1c5005a004c31c81e513c609144f882cd04a226d402f855f0bda03bc9d8821120160acc1a788d70e722604392886d09ee086c50a92c91431017e01689b503ca278c12289f104a2004c16691c5143a085c02f873705be1cc450f87c90e7215943dc872501de086c12980aa84a317944da41e585ce004c8e280ef136a1794132805704223f441598a1f0e7215943dc87250d5e09cc12980ab03562872055c2b30bca0d9c76d86130be610ec9ea8a14805b280c009802d0596288c1ad80ef1ffe26d2016c2510d12280c4da82b513c619440098639108620fc8e28a2303ca27c41a680ef1302084401680ab143a285419a8a1909ee00fa128ca03136a0ad42f289e30ca2004c421883f238a288c0f289f105a603bc0168a1d0bda094450f85f5007e19bc3248d9709f2286a128c5ed0abe004c31c8845238a16e491f881101ea429c8ec935300ca49bc27485b10aae28642f98d9706a6094450d402d84220ad42f283ff0e6e00b20f2c1e514450946279850322e508fe7c68042846f179c27c876c846b427c077416180a60b1408d8f390af64df209cc4ff1b7903be4d581eb002e208c07786870d32268c27d84f909e625d44ce89a10922469c0a3842b1b820f8c67e88e5263a1cf4327940481df07ac00b806901de267427c84f5134626849d3804102160582077c139046a07ac00b85ef046e268c11f80ef0cf908fe0098069261e53740208999031e29e44cb423783d6005c41184fb09e625d44d091f305d6124457c831a8273269c09c89a3046e267a09cc1eb00d226944d3801310422074267899b0b7e50ec6c78411132a0f5c0858e03027108d60f58069133e08d44d38237134616fc33a423780d226943c283f9133508d60f580170c9e159433884cf134613e4279899d1342086624883c483d726a400b8683002601a44d28041097d058600982e5126e01a44d285e70af20f744cd415f8bd21cc200bc15f1332004c03489a5135619dc00b897502ca264200bc069134a17844d5867702be01a44d286370d4e1f4c8d9872502c2265c1a68999002601a44d286371322010400b914b1da20b7a0b0c0130082235a0afc9ab0cee05844d4801300d2269431b8991008217a4342873b02be38c44ca415f802609140af416180d2269475c89aa82bf235c4cb406982be01bc34e80691352266c66b899f0c8217b49b1823482bf26ac034899b133e0c940af89a70b864d620afc99f00d226a44cd8a870fca1d740b089950ca6057a0b0c999031e4c120afc069064a266433b89a91336335c0b0815f06a6063c458416180d226a44cd8cd7133e190411a415f9332267c54387e50eba08f4169834d062226440c782bf12ea22246d281eb02be3f2a034c9ab00de05844ce8069133505864cf806f0bc6191c34c84cf133611e40b0901d134e193c2dc91a882c34bec037c99f134626ac282867702c201bc4cd80130c7204fc4d3855d0b72161c10c413f88fe191c282813e843317044ce41619336268c261899e80df388c4d4801313460584105821900de267210cc9a90026197c3ed8735043108d600989a9132e224c49e820b02161064021421990a60fa4953420f8abe161a080c1a3020103567d080d4840b17ac13742038ad2229a005c5ff001500f601e91f6840319e44ab41ff8bc616da0fdc5e526d507ce2b285c683e3194c11e41eb8bca25c20f4c5ed28a503be24880ef29e5079ea6a8253229507964da8a030c76266a0e9d2390c4a082c2a98ac8839b070c2b841cb88f60c7a0e3c34f2761071614b83c4833f19342fa819e836b38446f941ab8bda20c20cfc35b0fbd066e32d87db0fc21c843578197a29608c4744416b8d120b0a0b4c6390bca1fc20b2c1970bd2085c15a827b0c7205a4172816502d64ac20b4c73b0e6a1a143aa81691b49065e10b85e90c721c8c394872523661d6417282df1b4a18740b3868483274ea46a5939e83230acc15a8b2e831f2a544b441818bc2085417141759e6e19ac7a44161808613447c6415187ba179c10a8d81275d04e697787b50f921ecc8ae85e10bea34d40f28d77124e538c306411f8bea400a077d3a7099e38da069c0ef1df901160698044820305c49bc40fda02e40442048dea811b18e40094089929a27ea037c5e3232501ae91c8012806f12aca2280368027001c4ed801313ae040400389db002603f44eb4007800e01ac4ea847f139901ae4c9806b13ae001c4ee84cf0d3236f483294fd09fe322c4ec864f139a) (ReplayFast.packedGroup 6 0x28d2043c1b3010e0544029811b0c9e2b0a043c15103661a6c327866d0b721fdc08580130412471c04381c713ca28d416581810812105482b408783661a6c327866d002616e404341c79bfa37dc2038df88383454c40182a1208106f64c7897a836728dc8e389e5045a471c0b189e504120c348a98803054228ec820837106c602320d5c585043d056e10f80ab145201046fd9053082a41720a8c15b0d360544336864f146d05468f981508093021c0248c1c810f085404341518412056c8e38a370b72004c4f28a2502a228d20adc15b238e06aa0d7c677149106ae4f282651371056e0ad8c1f0d3619b431591c717b608b42c785f521ee0d4c1b18be92082530ca6291530282428c94e8e81183242820adc163238e2f6c116858f02b6454c40182a1183e41048cf81f482b7471c5ed822d0b1e16fc10481c70afe056a0b1cd93015505762da866e82b7333c7058415081e42220a7c5e500ad03ce8e38f1a81d32c5c8d4408784222eea030c99b0566485a02ed07101dd00b64bb89b3038626f2012d23913f1003e27d85050c8e19dc292802d0bc611ec0b185f50bf217ec03085c10d661fac3f883cb237a130c1b292270dea1e0c0e0891500ba05641938025010e05747f593411f3a386c907871d001e03cc12b8330804b11240128e6080bb05641938c7100ba148423580e902ba11240128f851c9d03a6074814f26823fa42338fe0829f3e642338f9281d312c49078fe101d2053a02ec433035e06cc0ad8f5900ba563c907816d001e03cc043871682b705640ad815d076e3c142c88e9680c300b42f1847b02c617ec2fc85250356146426981cd038206f403080bd0a42358c0d781b306c635341db8d4680c311ac6b58d6700f201849e741cd8a4a06ac016847b02b21c6c6a841ab805a11ec2828d6e82c7141432391a4805b058c01685ef09f60c9c2828647044e07342b2864f035618dc2f0820119fd06ae0b18227039a193c01685650bde06ac27d8327143a11fc26183b1040317cc9ea85d51bba0f24a3441cd839a06ac52786370bc208045204227805a0564292842b04322b94316938318e2091a10cc5650431058e01681cd035604d42928a550aca086409a84fb0a0a089c3d58a510c6e1784100816319a5089e09a84fb0cee1e6406694b71a2107360d584fb100204fc50e41ab805a06ac1ac8363026a13ec2828525015611fc09f84c3076214dc2f987ab0f3252dc0e6822714ba35fc28c8c6b0632440a113ca550be20c9c52e8c6d0ca647ea0e6c5f3039a297465941cd8be629746bf8cb0835713ec0988227028711fc055402d82860734016414389f619dc0a18bff13363adc50e414389f6141433b847f098614dc3d580cd1826341425a413789861f3a016c14309f6056401681ab193a11fc2618136835700b435281aa828728b409ac4fb0a0a1312016c505026a32fc6c4802d198104d613184fb026a0c9c28286470cee1d0423f813f0986089c4a08a550a6e0d8c3d58c5d019a19441a18cee826b098c29284e1026a050a131cacb027e2af209ac505026a52dc8b087990bea1eac65f816388fe058a0e2c64f0d29058e26185368287339c65c813f898604fa080c10102e24ae2046c01301de04e44fd8a010cee3adc04689f9107213cc27c84fb13ee27cc4be84911b82071209cc08d13f2050c4f984f908f6178c00986390272130450087cf13e9050e0a18fdd034d050e4fe808d13f228041318a010272130404689f90156191423f901d0d06260a09cc1a7002604e44f7869b238e277c0b189fb028619b407785b913fa09944d84143811a27e40d380ab08fe099c0a18a010c9e27f44fa84c31305099e04689f91402098e28289f482c7050c0098a010cee3adc0774143834e04e44f7808d13f213e427d89f323e625f209cc9f5071202344fc80ef057202ac23f84c3057e4352098c4c30155033631b92b6811b098c05581a70d3228042f7813913f6157c046868313ea191c098897d14e227bc4d8813b056a03344fb83d70a1620448e989fd220a14f480e4131834e13dc09889f6819b27d40d38699015604ec4fb84f712fa29c406683e913de16e415a89fd057e0fe4863413b8abe0dac2dc813a811b04e44fd826307d204e44fd8263034e17bc0468a010cee20444fe85f501de296c4d841398026280433b81a70272085c0b185e90286463408583d7099e12aa0b1c01304c604e410b85ef034e28040b183d7099e04c425589f713ea042c27b86470a161d9c4be87fd23e60b9434889ef091e1ce209cc139034d058e00994ad0f761cec394875d042e098c21981a7026227dc27b897d23e627bc70182df01de0b3c38393088263133c34c92a5274e1244098816284c7004c05581a713e6098c4fd83dd04ce13d44fb93a71362042c701426793e602ac13189fb07ba004c5008677093a26c2131c9f3015611e42f181a70d322804267854913ea13fc32391a5203a17cc6bf89fc834f27fc0d389fb04b3178412c41a78156098c3f086af0fb61e644fa8a0104ce27cc2b185f310ba10740d389f70a1613d47ca41a793fe010c13187e10d5e27cc2b185f329aa07e4129885d0fb6280409789fd041617b42af877d0cee18d441c94351e0634fc1688d1d2a96069c2739311022e25f40c689b0834f27cc2b185f305a2178c0d3953312fa4e7c27e83d70885))))) (q (q (q (ReplayFast.packedGroup 6 0x23d4473806d05963ffc452409180e601dc279809f0122234c477863901831794415409f89e601d403c89031172092446a409186b601d403c891b24825262036c8f506b62582026d0e1200e0e2c85c4031848201b413082d30ca201c4026925300621caa026c09100da1944120834d009a062404f833d1dde08f42b285ac809b0904048806d05a619440918207069a01dc049804f009a12ac0cc90cb11120cf418886690d1a03043408b3d103e23344aa8c1b12760ae48b5409f848202440368651069a062c0c481ad067a08f432885ac81230904036826105a6194403883d5023222ea036c24105a61944091834d02b2027c004807300ee0d1c6f6834104020bdc17c809100da16547698e931d62147c76b852b1daa19a433594dd152e5174069409184820d34169834102463ccc038807300ee056c8ec821f0bda157ca6a9301036211b4a6e8cdd02d602441138eca82b709041a682d30682048c10082f7068e0514328807102b6464496d415b84820d3416983410246080417c8ded0ca20b9c00480a500e601dc0ad8e931d76090c3fa8ecb024235ea121ced325862a5c23694d50081056e049804f0332216c40f80c10d1a19a40ad420185a60d341a3807900e601dc8568ecd0a3e05c48588077048625ac1008954824709040388122840f090445f891d04ae246495089130bd613e446e86391246081c48a4257923a22fc46e84f30cf201d403c8923049305a43ce891a8483092403a8077011a090419783590e8a1d541c688210562209a120c07500ee09044694249917e241403a80770491095603b872103f5092646e8d41048f084444d42439b5642ba120c8ef24fa22ca113c827056a20f210ccfef1f86164c7f1420980e20324173807500ee39ec7e3920901c60be417b8dc4840f1e0443342018a1625220b6c13b02d9078674e85931d4505b603a807300ee05b446e880f116a365c1a688d903f61c7c913832f11dd05b626781e11b2e03040b68d970d3208042f68207041210cc27a83b312b1082634c92a5127d081e34c807500f201cc03b856f088a537438f83b30f2e081c4998935123e2512103c07300ee111439187b709ea24ac7cb88a4840317b4a6e88c5076613d4465416d899e05b41008905040a1c943ac86991b4a06e42a8420580e601dc0fd41e1869a07820b6c07500f2232445e872702da1d2c085879d274e232c48f88d2840301d403980770e4e35043a482110e4a07ec44d41e180e601dc41e8827106e1c9c3a4813f8e4a07ea09dc13b027e071e2678086827f23b409f888711a201cc03b8201038e0d2c48687270e921c943c0844512de07840cc85e520a1080606085ef09fa250a0e3c51d027504fe45788d1027629c44b78077050e23b209dc13b027e071c4b9813b027e071c476895d00ea01e448d879b0f3e46cc3a68727121a023c48088d103eb3f4445741c780ea215427980c1038e2134933879f0e9a1c9c7148836838f021c260807911c6172c46f416da7221c9a09fc13b12ce25544a4807500f2004c09f824513f21c9c3a5879d123e25aa09fc8fb1152004c03985bd119904ee0b6885b02760d2c34d868d018213e42f78848827720dc03a80770276004c6a081c7119904ee34d813b11de203c4719177001e21c209dc69b00ea01dc39382cd1a821d1c3a491b30f6e1e048e1891502164e7c1eb81f5111e266c44f88a3295a47cc09d8219116604fc0078ada83eb402c10a88c50276233a069c86103ea01cc03b8ed90ba2034a0fac07900e63bda0b6c16d110e23b446888af00ea01cc03b82110b7a2404aae8d41121905b6476896709f625cc33b807500e618e446881f50d0a1fc437b87290f0605b40f094d083eb179446841e187ae01e40398077088a25bc10283e91285071e10888a88383195c01c4123869a124424b81490246220484a40c7818e081a0dec56f007106ceaa380128053006401440bb8026470c04640b980fe020405c80bb116d06c62eb8ec10bb506066ed80aa82a700d47d8811a81f718fc32d87db0fc21cd43de859705bd021e07980fb0362021c34d81290081021e09280870d361e3c8bb4125891a02aa07dc087069e1a6c10f80fb0946161434640fb843e021c34d86290cda16048bb4087810e03cc94b808701e61a6c80780fb0949021e04380f384aa02aa043d1c70d3606cc04380f303ea04940e380ef271242ac82f8e610492426a079c807249e04a4974408782c607d4092869b01e608041048663010e04a40c04087a38e058c04381c7036603bca6c82430542070424f80b3018607841dc8153269e4e2404684af037a52c412688f684131a6c8e3866d201e193c1208395094908060778087238e3c6c1c841f787ae1b920fac1c703ea124428c41f5839a021c8e39507038e06cc077869b18f2129408d81f526a6080444e8391025207da100d28b1a0d07d60e38518839b216418741c7a72e058c0e683a9276217b48e381b302c607341d681c713da021c78d80ef113a18b424884e3043e4a741c894fb0bb9073634d8550838f1a6c83241b3a3e606cc1ca81c70ee201447c641c7a3e606cc3fb8180836306c405541b389560fa410f8181815601040d8415194f638c201bd49b07d217c43168036810f03bc8e38013010e054410a89e50596178416f87390f724bc42bc415183661a6c327866d0b72) (ReplayFast.packedGroup 6 0x481463e85fd0b3d00d64c68677002618e44e182b523c228b44368211135100c6ab692ae801b26a41ac8013001a28b457094870836082c52a88f914a100362f18359057248ec3ac86af2a8202aa004c2130bd20ac43ae87291d9e0e3413993bd0119000e345844f0629000601880010fb6048a000c001024600c2000c0010e420244039807703f622d2000c7450e42024403980770e4e00040fd88bc80031e6439a872100ea01e403980770002000c004820b05ca0b7c0858623273e003409e827902b224d2006c07500f2231409d88ca8013000c00080310fba1e6439a87210c6a01cc03b8043017e3664004815b088a231488e88ca80130d34038939f0292125c08c8117212a3e0c01a40038002024401887dd0e420e2431a807100e601dc1eb8003008602fc1a6814b088a23142f38dff1f16218446585650292125c9b98f35212a167ca328fa280070f5c01887350e4201c410581fd00aa0b9416f8e2b02160b24ab380030bda0f9c004814d11822324263800d0132395c1a6885f239e096c1d181b0801b160c03980c11df63bac25d80d305fa15f2004c8f3027a22e2001c8cf027a24fa000c00100060fa410f40038e6a0244000820b05ca042c16f86230e4201cc03b939f000600244659401114900263cc872100ea01e4039807709be1a0c27b827910dd000e25484950c5a3bcc2f78091071201c41a68373210e1b8c12d8cfb01360d342f7807104b6474c66e40018e6a00041f581991b320024215872f0f321c8403a807900e601dc00140098e6a0fac6cc85ef0f321c8403a807900e601dc0538fad00964e7c001c009088a232c001886e801301d403c89591106000e27b84de80030dd40388735012205ac3f087bd0e421ed4039807701fe188402d82610002106484383d70012000c16e8575027d0026038805b04c2421c8ab807500f201342268f0f05ba3ed2000c07102d6016c130803522ae0b2c00480a500ea01e4085811701f203dc17294f302da482c04a8f6f23ce02d40008f571b9e04847e7400181ee03e4018800d000201d42e885d3089a2b249be81890ca6148c43081f50432028c0f08fed1eba3f9c6ea8fd3096e093430740a38c321884051859a83eb024403a82fd06123e9c7ea838b1f95028e004807504323d447dd80a31f7d07862c98dcd1f523d543f78fcc82db01c4130803501f202441c480310cae01d40398ea51d4217442e983231d5634fc9be886105fa078202dc2cb0c4200c4038816d040207d473d80f9232200d4564805b03110806038807500f201dc7e4931d01f246420fac071084e11340cc818900b600d408b80f9012a479c1a480b3041106260fa803082db0b2c310803100e210640b68189089a421c02d81f585de23fa0c4c07900ee40cc16e8f2e82db01cc03b8ebb05ba000a02dc03100e200bc138856d04721b8c11488610be6016a07fc09100621cd41c4865705c2042c20c8038809b01c41308035089a013412f85ef066e0cf40a280ff022a05b43e281890c4e0ff20c4c0b50c061752026c09100ea01e47ec944b067a0514463804c82db02441c480310cae0c8a0b5c63105920b840858ef306da42520adc07500f224fc09d895882b31a0c26f414d80e60954048414b8e4202440398077027f07ec467413d80e601dcac1413b89ea137a048c0310122048e32d80310c7a19044a940c180f201cc03b8ef70ba23b62048c0c1012200c40138123119e22e42af8ac90fb61cd41058e2b1169048e09185e50062009c3ed87450e4201cc03b872704ee09e4159820b027604f409f85ef085622ac44b84470696052c00586bd0a42053209fc7210bca01dc039827904161d143938031004e1df439a80bf00860d3c47f890b127e24240a48915021606140ed8962827b00c40f28958827700c43ed87dd0c6a19e44a387b109e604ec021893e827704f42af813a827b242c106896282772b2401841238062009c3ed88e91122157c2f2872100622b3c091409181821f6c390807300ee04ec4488091116904ee3ed808f0e8a1c9c3908897117a1794108812380e601dc13a40c191ba22fc2f2807300ee03043ed8721048e09e2060c0310cb6190448b4031827600c441e40918bca0acc13b4031904e00c441080c10122004a060c2110025024631c82b500e601dc0fd87250eb20e4c39191b3027a0b9430e81670121027e3a1925a806300c44388031111600c4060887d00e604ec43b886f00ee07ec38f8797013d03060188073027621dc437807703f61c7c913872710ea1c8c8d980c110d212449d3810b121221cc7778d5b0abe220a060c031027621dc43f886f00e601dc43c81fb0e521f44842409f80ea01e448f887a80db18dc6974031806201e403a80c10e3e1e5c036809f12b901b606087250eb21c7c913813b00622484468806d00ea01dc4b9832f121a0ad47098344818300c4468813b040a248204fc94f123e25ca036c03111a200c4476803112ce01b44ae84f30cf204ec4908639012301cc03b80c080db00c403a807711da01b44868d41042222ba036c03111da18e409d892100da24044b3822f1a8a250c4b983530bd613e433b8ef1115d01b601888ed00622344018813b124201cc03b81f5027e1ce2018c13b02da00c4103806d12d6233447d801306b60b2c7ff88a880db081c091803100da2284048406d9196)) (q (ReplayFast.packedGroup 6 0x3ad4a588471081e266a069c0f524dd028e2f280a280c34f2c04c404580c2194c069808f0aba2b2432b82d30c66124c79085ed036249bc02280f480c3034c2ae8587011e195c022c3250cae011403040d3802601e43ed87350aba2b2410592390ca617b461a91fb0ba20b94085946f14be06c41f485870956034c1e484c101be2e1c0268b2081bf01e43ed8735041648e402880790fb22e1408e8b8e81a718c41648f4f095102a62f2854a814701e43ed86350f624e3433c8a4480f3490c32d8641183e2ef4921865b0c82197c26095471a06014411f405f86de0eec04840518416017c39187cb032e4764105804d0bda017c3ff87cb0bca026406f805129aa17cc306860b05560adc03c930f165e028c98b82d3069a396a03cd4d50be6157c2f6820b00be1ffc17380a903622ac406983e90b0e4c5c69c858f0b4a068422f899b00f220ea054d4d50be6157c10580a91e06167c536899b01f611e41fc8b3a80a31794105804d01be17b404c926f24e2014402a80e7032617b422b8a6481cf4c3c051834d0d1a062c2a384aa81bf47642f6820b0132037c9378f030a720dcc59e40df8416017c3e594d50be6182c98080df08562cdc4cd40df8abe17b432b81b107d24d544cd40d38abe17b40d880c18cae029e2af80a58b86161a051cb2f26ca2c62026c22100be17cc391804c8133186c30a861d24450006000958e807b000401e4097800247f204ac001024d024600086d280f300049064077800248aa030c6530aba0182032c19117360ae457a406185a60c4a022c653011e0b4c2e282bf008a018403b806480c3171403085a1159101de047818e80cb50b403240618b8a01840478af3057e171432982d3047655bc17f8065a6a6019466d4045808a01866058ba70bca194c047899b057e0184108903700ee16e465280790be6025c10885e522962a9439183530e22206411493fa80f30c04860835305462062022c08f05a601e450e9141008a30345ae80910bca2a349c684fd09ee2ffc8f08c02808b01e450e808f238a266c03b82bf00c202545d48ca7044208442f2861b206e017c29785830e461d5c3e590b50aee1c348aa84610089025604792430fb61f843f287210e261d7404a835324760e045c885f3009b0134a6a40958aba0b4c3298819020608a42d2824f27f6082c461804303320fb43714091869a3c346068bf116ba490c31e82b50bca1f94801875d0be60e4c1c694d5033606e41a982610416458c22a804280f3195c04781bc80ef0afc03090be809713e423d85e51cea1f4c02585f30e4a082c0f34075aa9e2952039c63908fe01c6159953080db1844343923e80b728240e18a3c80af39443358e54809b094c25e403f9b4247445ca403b869a365a018c0430c0a0b6c56440178bca070c018400d809a082c0098017011a0b3478c803b14a217b40068a2d007e178c0098017011a19ec29f400d807629441f491a71486015c39d800d131a005c04684f7002619ec31c81ef1385015e026820b0026005c01a404d801a263401d8a510abe015c27e804c80af015c01d8a5103320f5c0068013002e023433d863907d202ac51680e7212d015e2f289c2809b4924516400d8026005c046867b001a28b44e18a5900ae17940b484b50f3a1ff4026400d801a284401d8a5114e2292c0098017011a0b3433d85ed0c72178c01f86a723663824025c47b0bc606641eb930b01be509200bca59007629442f68017145a00fc2f18013001a284404789eb0c722a6c8d981eb1fa2270a00bc00d14220d2c01d8a5115aa005c02b85ae802f0034508808f13d6296433b89c30bca005c009403b94b2000433b85e1002618e44328071131a01cc01d804b00da033454d873b0f921ff43db82e500b6043c0868cff0d26068405583d9284a37a4306848308ea156414191fc809700ec038898d009628b42f0800d1422004c27b85af14861a748b791a703ee0232039c071131a012c51685ef0bc215bc00986390be631f47cd93491486107427b8a9b0f6e2a244c68a4309ee178400986390ae6187c6dc915a80e3012c51686770bc2015c06687910ffa1e5c026405b9d8e004a026c0570bde003450880130c724c3c525804d1486205c6bb8a5500b612248ad8a39083a11f4743405b801a28442f7930f149621ac02688171aee29542b28a4300ae370402d85f305d2175457c841d13d6137474794990266069c1a98e4880b73a1c51c404d8bde013202bc5ef001a28449878a4b09e6290c026c42b028e12440538cfd0789012e2b789c3151207ac1598251144100fe0068a1109fa13e44c6930f149500ee7b88012806b48e4046400d806a00340098639263e290c33c8a2d0bc61ec43e481eb05725504510401780ae26a2006c017011a003452c40178712005c52883e9064a060200bc9c3056a15bc54480170bde004c4358a590e5a27ac01d825304c2146c7b3915680770b4c00b85ef069a296401a886b06820d1c1a981451ece0e340f986e31b721d4c2f98696802f00d4521898d09ee19e40098389007629444e1801715e600fa01dc0351486263427b867900263adc4d4403594b200d41c4803a806b00340d38389006a012c34f81e88097423c01a800d034e004c43585ed009627ac0848a6b1dc1012e01a800d034e28e43238497029210b42af834d10d635141a98379201a) (ReplayFast.packedGroup 6 0x34346768e4710ce1abc0ff8b4c80b7291400b834d1786004426d8ce912b617b405584791c8e309c02d8a550bea1914097901d0f8620343e487cb034233b41a987210f7e4c3c6598f7b033e0d74169834119ee094c286828f229612f40fd84b3010a04ea02dcbc31c8e004467480ab08f217b468b8017069a016c1a98b4d00e233b4987832503e23dea02dcbc3015617b4723801119d211e468b8017169a49cc0388cb3261e33b2008c0111a22157c00b8bc30be229144af805f0b16026c105805b1926018465991d300c631b43968c2680c70d341698cdd0682530c12f81410191018600b805b19260d340088d1101562f0c2f28ad5011e34346368c2708fe2d34159876b1fa1016e0088d1100be17c42af858b041602ac00b8bc300b60d3c56a8d0d08fe309c2f28b4d05661dac91c405b802234442f8855f00be162c1058bc300b6291202fc01107d2344202dc05b184d004602f801080b732cc15a8a788023004464987fd0f9217845228677002e2f0c613821700b648e407387390bde1ee403985730c163a2430b8cb30d22149c9878d0c80b72f0c1298c27050e2d32008c7c912be005c1a6805b0d0e018c00880610106024c2268bc300ea19fc98e9095060a07ca03ac3d704a639cc61340618022016c3438017069a257c2298061285601d412f80c9028203340c34075948a016c3438017002250ac2298061178617842b7895f00e63a243068cb3054e033406a8059019218bc2dd86010bad01865e1842900b61a1c522895f002e01d4130807300c101d61a680750d3e459475791b080eb0d348d781d7028a51240c54011948a2f0c03a8261014617cc2fa82e914aa002c00840cd869a07446c6401180b61a1c4af80171612474c0088cdd06a648bc6368cb31f56309a051c05b0d0e257c00b8e8919662c248e98451012610a4213922f01ed01d602d8687148a257c00b867f00e63a246598b0923a611440498427065501ce2f985f500e9018e02d8687002e0dcc02d8687002e0d343e4856f12be2f0c21c867f212a0d1c0a2905b0be601861b38b4c80bf309c0b48b4c80b7537400b403788f202aa00bc9bb006e016c00b800d00be28fc00986390d3217940308a27099e04a40558a4108f21f0c522406180b6005c006805f147e215c26783e929363e342558495072a385a01bc05f147e005c02d800d130e13f42678037144d017e0768a09148a19dc2b78987002603bc0ac816522fd016e02d806300f21f6c32b801302d207aa02dc013130e28fc076863500b602fc105805f00f21f6c3f287dd0e6a1d7417282df0c3a05341858061013243b4654405f80b602fc105814d00864c6c04c405b99f20fa402d8a4524861f6c3ec87351b32074c046405b99f203b41938a0910a226ec2f282b50cb6010ca5789310d5a1f944f3846105221d740228393148206fc0dd811f00bd012e93c8548802f04fc5228677002e2b4453e8a67152218e40768ab5042204f4569804b015600fe03986492109005e07680a3002e2e540518017177e028c00b8a45038613ec01f83930eb61ebc055847f253e14ea01fc0ed007d005e52280130bca19dc0768639002e016c55b93dd09c213ec0b28d090be20fa44088d0b024e192429c405b8cee016a00bccb3002e343202dc5e50c721ec43aa80ed00b6369450440a380f21f743ed80ed0c6a291433b80a301fe057c0668ab70a2a059456b40cd819a22345e040ff95222b4caa38a7c814729140518bbf14fa04d45db40a3948a01e43f2875d0fc21abc07680ff156a2b4497a80a281ff03fc33b80790fb618d42f2956c81ff15bc03c87e10d5e32bc2f2812702d503b6009814f0296291433b814700f21f7472380ff017e082c9b2808f190a2ab40768b8682db55345c340ff829e052c0a3816d0abe03fc2c3416d828e023c0098147029e052c03c87db0e6a05b45e092d7192105b6009814f029624b4aad4155811e194c2f79025070a4bfc2f986011a720e0427f835319aa1a8c16081d50806540c0db8155161505ae68580451a1105a610a90d882bf2d8c0d98c2282b701147a941599d6e28fa0a7c147038e09145228a3d011a28c40078986829729145e18c2702962b345a68211029e29542e183ff0bea34440ae810b0ee5053e0a58acd17862d3415985e5184e051c329808f19264fe439c85ef0d5e153c306414b969a2f0c2f28e47153646cc613814727f2023c6494147828e052c006414d8bca178c5d6414b829629140a680ab0c7a19dc0098043039e319c5ba84c9225505360a580ab029a2a440218aa0829b052c52281471c8e053c5ee8b75029a17c435e8c61187e0b34a8f8b12829b179433b80bf153e053462b414f8296010c009414d841611e40c682312849052e0318a3e828f021c267813f948a004c51e8677130e279c27d80ef029e26ea09ec5e10572436475b87550f924e6c309413ba3da0242093c5f52311048e337823104350136108804c81a717b42af8657088e170c069412180fe020498e411d85b23e0a087c0ef21563d1c85d410d8cf2539a084c34f03ae509c8d741039836009207fc0450b8503ee2f1809881d3195c1964025804a004a06dc0e90ce902566ca888508d20d6c165875d0e761ac41c6838f1c56468406d81950129010e16586432ac6082c021911f083103de1a6825a81cf085c0af40df967e))) (q (q (ReplayFast.packedGroup 6 0xa942ab406183ba001a01bc04501de096401b806100de2d9c8938c2e80c300dc030806f008203bc022825926ca558c038912716f2023c5c5407198ea023c64c406f80de0114060406f817e082c037803701de011479f87e10d5e1f6c39080710502048c3704071817e082c01b80ef26ca01bc2f6867700c2011479f87e10d5e1f6c39087dd0c6a048cab1807101f60c2c27c8a7f0d7a29d2038cb83011e2dca01bc06101de011479f87e10d5e1f6c39a872100d602fc03780a90416048c5428b6b006e2ed2035c04501de096432b80270b86023c107807318660b3464d406181de011479f87e50eba1f8435787db0e6a1c8432b8039088e082c091807100ca2a145cd8b6b17a60e4c03582df05ca18fc5be861d02ce018414d407181de011479f87db0e42195c01c87e10d5e111c105812300e2178c4db80450cae029c01c407181de011479f87db0e42195c01c87e10d5e111c10581230abe4e3405293cb09223c0493794d50be6183453b82b909fa2e4a035c22d24be3962022c06b008a005a035c04500de195c02285c500e2159403582d50bde0b4c16480790fb61cd4077829f007201cc215930f02a901c60388565024201ac16b82d50c62195c26880d080e709645e8900b186501c6022806e80d70114035806f8cae088c01c406b8aca194c02282590cae01bc6e88f2100d6171428c84d1228901be2b280450cae00e42e2806f011e080c284406f8bde01e43f086af0ca6011407782590cae00e42e2808f261e0e140aa85f30cde2f42035c04504b22b02022c045004d01a68ec83e480c7195c03581a680c3195c1f480ab008a170c19290f280bf4e7c003405b95ce18ca02ac4eb000d01469b88006801300242be404d80aa4bda021c09f28b500fe1e78f3880770bcc3d2403789fa0262013c017004e195c05580370b060c8471d40378cae02ac1908dda804f079400b401b9e024b7a00bc1c1004e02ac607802714a6005c01d8007004e004c9bd87db0e6a1d1401f8e2b0036177c35e80370a16022201bcbbb006e323200dc03b004e4dec3ed80070c6a04344c480130076005c013937b0fb61f7401f80070c6a3e2c515810d01560d3c0678d2902160d3c0ed81850266001c1c489ed009a36d400d8d86807f009c4f4403b8cae009c01d81a7007e27a41b18a52807f088c01d80430fb6004c32b803f026654da026d30f03b6000a021c0270156303c6328658807f1d14a5a81a6807702bc111401b8cba34a402380eb022647bc36f86fb2686486c0504017804e195c6e885c509a203a2008ce3b0155001e0038a09007e005c00880870982006c05589e7002628f416580ef007628fc10a938929661eac377403b8022021c00d8017007e28f427c8433098200ec522403f838e004200bca27002247cc00b401b8156004400b803f0d363d6c18c801b22ee15fc6ed401b947e087c496801b007e004418c80170d360ddc12280430e0a08cc07181568087004401f831901563a2c822401b925a004401f8319048a291400b869b06ee0d3c08493b10036076c28c9295209100fe0038a088077004451e8a31144e11ec50b83b1148217cc0e2400987ce0fbc91040078012001c008400b842a04f2004ca45137600240058a3f13ce16340344009937600ec5138017042e03bc1588a791dc202344f3834d05a600243dd8f97015500ee4dd8011002e17bc01f803b008500fe4dd8a3d007e002c51f89e705960d6c7ff806e808702341ac943d01dd00fe4dd82170cee04f40774031826e02aa005c9bb148a010c01f8d090016343c5a585f50c7206bc33784f90c91002e021803f0bca0ad452286770712005c15f8b4b043e08445708c91069a0b4c0188ceb00162b8c560903e807f02ac0288a45007e0d4c939804d2a863a2a01fc051148a0ad433b80110ca20e2400b82bf218a0d6401f834d1e1a0b4ca6183411cfa1cfc0a28261250101465228677002216e4055804d06a601441ac803f8bca0ad431c89f91642072c01f4051802216e4328801705a617b42af81c9120e530a026c5e5056a49cc180847f0bea342a021c011148a28fc02185b90bca0ad400b8069148208442fa812715c245d40ae87c9027206e40858721069a159a021c0110712036a018c211056218e4242401180620044021804d16262ca43218b0304ba1ffc5228927012a5042026c011008600c40268c491d661f6c39a803117ee3f445ca404d948a0044026804324861f6c3f087210d5e01445ba819704222f72028c2b911b60042026c0310071010e4dd80110062010c018803900222fdc0268b28808700e403c87e10d5e1f6c39081970416056a018c011006229140218aed1f3e2c0a021c011006215bc5228111036605b40af403180c2005c02d8011002600c45c3808f16ea017cab1403180b6005c0088013148a490c3ed87e10e421abc0188043041601440918b1280c3004c00b805b002229149b2805f841600c202dc05b1922023c6348bc116960044522863d0cb61f6c39a8fd11845016e6118b4b002229145e0821126c900de1358f1e80232f0c02d8c6d0022309c01b8d1119d238c439c87b901560f74a56405b80b6023c01b803880b7324c613801119d200dc68885e701560f7455d8b4c806f004467480371786005c02f8a7119660ad4522805b19262b748aa405f948a2f0c00884db19d2) (ReplayFast.packedGroup 6 0x2ec029857b07ce18ccab79220812702bc03280cf01261284894404984960e441bf8049034d06ae2c1934c834f022c6fd41a38be216fa0d0c06502420304731913f011644ca031c06520c2033c82e400d80c6003206bc0d700190296052800c802b0054507419f802a0e1a0cec01525a5066e00a8d4282a700540a94199802a29ca094c1290019040600a8100805b00540164197801a00540d64193802a2c5a0c8c01506a1063e00a946c831b005454c4189802a2aca0c3c951001905d600a898482db00549b3416b802a41b20b4c015222d059e00a8a4682cb4484006415f906200320aecdbd0019056e58a800c82b300543674067802a019a0abc0152b11055600a93e6829f46a4006414d802a53da010c0150041052e00a92ec8293005498a4147802a517a0a0c01526d104fe00a90ca827b00547d8413ba01e003209cceef001904de6ee800c826b365c006412fa8760032096c0152391049e339800c824719b400641218cce003208fc69900190476331800c8237194400641138c9e0032088c01506f9043e00a81de821b00540f14103802a2812075c0151419039e00a897e81b7005450540d98b72003206ac015057d033e335800c818319a400640bb802a0c6a057c00d1e9a05d47a0808b1b4502ae00a85ce813f005450340978d16115a039c015020501b601b80d5014d003e00a897f001e282a035c44f075d019600a818f1f6d018600a800d00e60afc032806b006e025c1ca87d700c201b452b90b680c3003400a809b0946133c33581e329ee018204dc015162e12841f481610249025e006801500e60afc032806b006e2c6c9cc8a4d03c653dc0448d4f012d01ce035809b014e00dc63c889d023603e4039409b801a005426781e329ee036410f8ff10cd63fca035c00d013600dc04f8b1b00e22934077806b0026294c11b8a2e813f003400a80a7006e017c58d80c92732019415f809f0cca19ac048873e813f42ac85d409b802a0034085803701361a6426784a301b6003400a83d701de284c00989c50562380c1088a530252160c15f8a572075026e08580710026293405d89c5236601ac51784f90aa901c600a80708133133c006409785e228ba044ca3b02622932043c015257206a49974081812a0dfa023cea91e25005600680470112021c00a866b0cca0c6403b4047810200340438089002a38a40d5866b0e7e011a040c00d002a0c6404380890cd6199424d883329b2020402e8091a6a6461c92b4081802a0e9c2f6800d010e0054335821f008f0104060401581120054023903907d200442df800d01ce3d8200ac00d010e022424d80110cc2039c2df857b07ce0fbc3198015244201f404080c92af602ba00ac00d0112021c00880e70b7e0fa4330849b038e5364087800d010e022400886610936039ca6c80150b7e15ec319878f1c521284023928b0756561c1ed898b01dd02260068057010e19ac0c0405780ae024c8944057813e393404d8e54808f00340438091012e011c26080990126026c0448056812744cc0498e628133393404c9128813f022404cc08f2245025e00680870cd602460c08047801a0d3c9d8800d008e021c089866502223d6c03bc49b0155011e2f6800d00ee011c04381130cca126c0888f5b29b2024400d902d01dd02460068113010e12841a783ad021901de00680870226199424d81111eb653641cd839d000603bc83885850099011e00680870226199424d81111eb60d3c06784a1038e13042f6953b29b2047404894051c2a36a46df90911cc6390c11280eb153a11740ce828d1c02026403b804703da027c04b4091aa76047470a8da91b7e42447318e431c3a03ac54e845d033a0a3404c809100ee47b40418540823b015c00641138022044600680e70f1d04360c5800325650426006864f0b7251c207fc0ff270a293207fc50b01fd041671690e50116437a081c16f03c503fe2818a3281fb004c020881281f744c489e808b1cc103d6a7e800c819301f4064407380e601e2035c0f501ee11bc0354043988e010c27f850b0266014207bc03700e6007c07ac073014103b606191be81d31b5403c40e7810e19ac2dc801681c7022c80940d79afa379404a8de0815f02bc57b808f21f63f5c26b90f4800f01bc00340d59e72128a069c1a32a3103461e784a6819b0f8c91083f68193020403c4071869a3ec4037803700f20474440807124a502be05790fe818f48649bb812c81833804830808f20b102fe7368b391ba502e680d9017011e37aa057d10309ae3f6a02ac05500f20414a8440ab9d7a4ab2054c1310761029e01b84a4814b071c06d40a383524cc2050c03700a9027e1f980aa813710140554099890202aa04ac40b0155024e20480aa811f1034055408b881e02aa044c4130155021620b80aa81070fe4055400789da001a03cc4f1000d01d6212800680e710ac0034071885e001a037c149000d01ae2f780c6807b035c01e40698aba194c0134063a00a19ac80a406181fa02aa022c4110155005e10f80ab008206d2006c017001900e69af8006806f1244003402785a618ca00bc0270cae011401c80790fb61cd400b8037044617bc03580b9261e02ac045810309920182022c0790fb61cd400b855f1592082c0314017808a005c04781c0808b00dc1a680450cae17b42af806901a6170c53094d501ea)) (q (ReplayFast.packedGroup 6 0x4600184ff02ba27e40098a4d01c200ba002c0bf000627e40098a4d005e0c1c0028010805f027c5a38359287a2ee2008c0bf001f03fc006c3070013450c736808f2271001603b804c80071494004800d00ee00141838003001e00bc80f8143002100be29280fe802313cc29281750026053431c80a9006217cc2fa85df26920052007c525060e01dc260841d017205d40a6848b0972136404783a0800700cc0068057001a00cc03b801709361284004800f0a4a0014183811b00d6006c00f80ef0706024c1e78011009e05e41f880030d19007e18380ff00cd004608d801b05ce060c02088890de5003e019800d000a13cc0048525083a005c005813300ae010401a80ff25c61cca005c4a10306015c6ce4005801a01dc0048033023600dc06480050142005c077808d002619ec030800b007202441c18093012a475431980cf246622541ac83eb011603aa005c00d00ee0024046867b00c203bc05c852502ea00440074005806600dc00680770012149408d812d01da02e4002814d0026055c33b801f00f203a402a8889005e0c5c057855d0015007e292800d00ee002405c800502ae05d40a68017094231c4176808d0022039cab0804680230ae45874005801a149400b84a118e2002400882ed000a060a008c00d006601dc2928037002e03b4064811b003e4a8c23780ef012241c40b280ae801b1494006813121a6022404680ef013e0b341ac8fff13710036039803300120044035811b024600dc05384a302160124134800d0a5a14cc07d846b00f20334042868d0bbe03f2008c07300d6046c0918525006e032405384a318f2042c024800d0a5a04a405e80ed003e49ec1e69221062e004405740738a4a017e18380d6801314940a3874f0012035c03940098a4a00cc0778077021a00ec0cd811b002e128424d816d015e063483880090035017603b810d0076066c08d803700a2028405780cb02de05cc0b8831700be06643178b0d00b9033e05c91150a5a446a066c0f902ee1b52060c045002d02fe03580990aa102ee02c802c811708dc081406b811601ac09240b3a81e1772008d5130021026e04d8010815f54b4008409785f6004204ac2f70021024e1798010811704840084087823a004203bc0cf002101ae0608010808b01141f4806b02fa01da042c0110242533a03bc0110bda1a34090812480d70044092811d02c1011601d8044809b057407080fa808b16fc092403b8022044c01d80cf01b201140358ee3009a01dc0b0803f07ea02ec1798137115a02040774077802200ec06c804500d64ba477180cf094a01dc6e5406b802200ec06780f2808b004401d8121019e00cc0358045010a05bc08b811901e60044090868d019e4cb4089844b093e392c03c80cd231e054c05b932f02b90216008803b0242011434680cf021a057404380f3039a00dc2258078808b004401d80cf024201ac019920b265a1a2c04b88411eca127c3e2403b814a043408980450d160d348fd8011014a00cc0228085007604340bf8809032e16a2042c11325fd0116052810d027a044c022808507ea16ca042c0a5021a0114019809305a60214045409380660294086818f02d65292045c1130aca065c0134045802200cc17980450226005c24d92ac810b05ec080813e80cf019c8a14035806a004a022c045006501ce053807300a1011608d8123023e04340aa804504061fe2022c11b0246047c086815519061a2404280450022046c01d9350810b12ac25291cf02e2065a035c4ab094a0fac0cb806b1d8901de027819680cb0034071400b82ce002c75b84fb01cd015e00880cf023639f439f956f001100ce05d8010802f004407980cf00ad004601981870022019406c801680cf02fc047912d2272135c7f2403380ce00cc032c065002216fc1f4818080cf019c084821f01a9019ea7d803300ca019c2d285a127a9019e0c0811300ee058a032d0ab00c900ce04c8162805f041c8da4023805e008c04280951c7900be71f910b0116444a011ce41011e443200ec033003a008c2f685ef07e203ca011c06704c20074015802f232202bc0114067824a024c07a8067015e16fc2f88f8d03f20074015802f0ac2008e059802280cf0074019802b00ce488408d802f01e64ba42b0810526a2029a082c0b50162039699880d781fe03ea033c0b30162044405d8067020902be06b823b003a00cc0159221016200bc057812b2aa102be06b823b015e03640a5821f04e1035e05d8162801b035c042808f0019035606a82348127024c09240af824e080c05d4093812603cc05a80b101ca160c2bf8f8d026a05740ec80ae826b0074015802f0ac203cc05a80b30e9e04d4053805126760984545413594de205207dc0fb025304a472980951ccd04a6042808f2269039604985be81c314042858a4c812703cc07080e5016600cc017802b003a044c06c83f1012612947259405230e515c7e0810b0322052404080490312050c43185ef026a2bba049c49f032d02060498081205502be9978395014d024e125837f01163892024c065032602bc0d081a7012603cc09181ad0176127c2d182f52a2606ac09480d5009106b603280af034e02ec0c981a10126048c079849f2a26069c2b28136834f024c07980af00ca064c0d080930246069c2df40e39bca038c80c4049809203ba0d3c123093e) (q (ReplayFast.packedGroup 5 0x44c09184a1002d002e0038001069a00340c2811700160002006c001028a002e00582d30065002e03580090006044c0918001069a053c09e8007000a016c250911107ed00260048003014900260048003001d00260048007000602e40ba8015010644cc00580f72155002e00680a10012001c00180750015003600480070006003423780b902ea053400a80830bea44ea006c00901ee001c001800b817205d400a8083215644ca004c0710001001e002800100160d340068099002e1284004800700de0502004c00d0132051c00180a301fe0022006c0050019002e002800b001b128c02284a4801702640864005800601ac09d8016800701dc0358033000a000c00e800b0076005c0608dcb07de04ba005c0170066000c0058077003a001400082d3010e127c02983cf24520032005c077000602d4058806b014e15440724003800201ac00194530016004408b8119002e0014000803305a6021c24f857f07ee068c01f401180020d34035945300660b4c03b80870956062c1e7857f089e4a62005c00100d6000ca2980770076002c3c784aa801701dc0604003800200cc169808700060e54005803b033a043c0ac81a52825002e001810b006601dc000800b002e01941eb849f0136004c0ab81670272154c1b4400d80ee31e401984a3000204e42bd808705a60344002806b0f8a04ba005c07700d605a2001c077014e002c0e6800301ad002e000803300160dec06182d3010e003401d81a501e20c5a006c07709560004019800b252e001406280dd27de129424a80a700d6003404b804b00ee01940408156801b0004019837b00ee01ac0db8169060d002e03b80a700d6043c2a8805e800b0004019807700fa00ac03f801900f602b405b80211dda0874014810f012a037c40d400380ee129424a80a700d60734069854c8003000c0198005001a02fc4fc8a4d0022005c00084ff025a28cc06d864700d6046c091801313f200dc1ac8c4723760a9c3fe88050e6a1d1458e802528b6082c0998aaf00f2002c5344001817202fc00982e700a200240998889032a03bc51980db0a1a0d6402187e7224a54f4156803d000236fa008c003001a02fc52689f9000a01dc008812d00460d6406d4011806e01dc63c84a3014e01ac02880a11b7605dc1e680850d1a112c036400d800a003403b80c1014d0036019811b00d6053c091818f01560172002c03302360044002814f001900160178033000a00ec03b80c1094a01343168495035204ac997819f08de11ac018402f8066001401d806b005e02642a490650182056c99784a5033e11bc235862d006302cc115402f800627e4009802f1499) (ReplayFast.packedGroup 3 0x3c9458003000e0024089814f001e02e4009801707ae02c4006800b000a000408a8015005a016400881670aca51a410b8151004e031c379400f800a003400784a90012044c001954300d64b7400581230982053c00380b902ce004c016821700c641640478e00801f0014005809d000a000c0048113029e000400a800f0aca517412f94690a423c5400f80a0802b001400684a90012044c000801b00d216140af400f800a003425480090226001c001800100224ba42b280b9004e16cc927800e80230024002800100d200ca007c00b00060024089814f0175003603580090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32640 : (runProg 6 (evenMask 217) (s32640,get4 s32640 0) p32640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [57] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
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
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h52 h56 h64 h68 h76 h84 h86 h90 h99 h100 h104 h106 h107 h110 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32640 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3884,(R Z7437 u99 99),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4825 u12 12) u76 76) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1790,Z1790⟩,⟨(R u117 Z2864 117),(R (R Z6804 u52 52) u68 68),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4097,(R (R Z7595 u28 28) u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),(R Z4931 u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2048,(R Z5526 u100 100),Z2048,Z2048⟩,⟨(R u62 Z3189 62),Z6892,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4363,(R (R Z7759 u28 28) u104 104),(R u65 Z427 65)⟩,⟨Z1378,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1378,Z1378⟩,⟨Z2402,(R Z5805 u107 107),Z2402,Z2402⟩,⟨Z3475,(R Z7043 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z695,(R (R (R Z4739 u12 12) u76 76) u100 100),Z695,Z695⟩,⟨(R Z1602 u127 127),(R (R Z5223 u86 86) u100 100),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2599,(R Z6723 u68 68),Z2599,Z2599⟩,⟨Z3675,(R (R Z7252 u28 28) u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z3979 u12 12) u76 76) u84 84),Z7489,(R u65 Z24 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R (R Z4847 u12 12) u76 76) u100 100),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z1894 u53 53),(R Z5390 u90 90),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z2946 57),(R Z6831 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4154 u84 84) u107 107),(R Z7630 u52 52),(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),Z4958,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u106 Z2177 106),(R Z5590 u100 100),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3317,(R Z6922 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z514 u12 12),Z4463,(R Z7800 u99 99),(R Z514 u12 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5107 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2452 u107 107) u127 127),Z5855,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3528,(R Z7080 u52 52),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1640,(R (R Z5250 u86 86) u100 100),Z1640,Z1640⟩,⟨Z2643,(R Z6742 u68 68),Z2643,Z2643⟩,⟨Z3750,Z7293,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4002 u12 12) u76 76) u100 100),(R Z7520 u52 52),(R u1 Z40 1)⟩,⟨(R Z967 u84 84),(R (R Z4878 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1940,Z5424,Z1940,Z1940⟩,⟨(R u57 Z3021 57),(R Z6852 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4207 u86 86) u100 100),(R Z7696 u28 28),(R u71 Z329 71)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R Z4995 u100 100),(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨Z2242,(R Z5661 u100 100),Z2242,Z2242⟩,⟨Z3372,(R Z6957 u52 52),Z3372,Z3372⟩⟩,⟨⟨Z628,Z4536,(R Z7845 u104 104),Z628⟩,⟨(R Z1495 u125 125),(R Z5142 u84 84),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2486,Z6079,Z2486,Z2486⟩,⟨Z3579,(R (R Z7153 u99 99) u104 104),Z3579,Z3579⟩⟩,⟨⟨Z773,(R (R (R Z4779 u12 12) u76 76) u86 86),Z773,Z773⟩,⟨(R u1 Z1663 1),(R Z5286 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z6764 u68 68),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3789,Z7328,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4031 u12 12) u76 76),(R (R Z7559 u52 52) u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1067 117),(R Z4908 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1987 7),(R Z5473 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3105,(R (R Z6875 u68 68) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u71 Z362 71),(R Z4271 u90 90),(R Z7735 u28 28),(R u71 Z362 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5058 u84 84) u86 86),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2321,(R Z5718 u107 107),Z2321,Z2321⟩,⟨Z3425,Z6988,Z3425,Z3425⟩⟩,⟨⟨Z657,(R Z4647 u127 127),Z657,Z657⟩,⟨Z1564,(R (R (R Z5199 u86 86) u90 90) u107 107),Z1564,Z1564⟩,⟨(R u121 Z2541 121),(R Z6555 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3632,Z7203,Z3632,Z3632⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4800 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1735,(R Z5322 u90 90),Z1735,Z1735⟩,⟨(R u62 (R u56 Z2783 56) 62),(R (R Z6786 u68 68) u99 99),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3862,(R (R Z7378 u99 99) u104 104),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3903 u84 84),(R (R Z7448 u28 28) u104 104),(R u1 Z12 1)⟩,⟨Z859,(R (R Z4830 u12 12) u76 76),Z859,Z859⟩,⟨Z1822,(R (R Z5358 u90 90) u100 100),Z1822,Z1822⟩,⟨(R u56 Z2894 56),(R Z6809 u68 68),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨Z268,(R Z4118 u127 127),(R Z7605 u99 99),Z268⟩,⟨(R u7 Z1143 7),(R Z4938 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,(R Z5541 u127 127),Z2083,Z2083⟩,⟨(R u126 Z3203 126),(R Z6896 u104 104),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z436,Z4392,Z7772,Z436⟩,⟨Z1385,(R (R (R Z5087 u84 84) u90 90) u127 127),Z1385,Z1385⟩,⟨Z2409,Z5817,Z2409,Z2409⟩,⟨Z3501,Z7055,Z3501,Z3501⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4745 u12 12) u76 76),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1606,(R Z5228 u86 86),Z1606,Z1606⟩,⟨(R Z2608 u122 122),(R Z6727 u68 68),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3690,Z7261,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z3985 u12 12) u76 76) u90 90),(R Z7496 u104 104),(R u65 Z28 65)⟩,⟨Z917,(R (R Z4852 u12 12) u76 76),Z917,Z917⟩,⟨(R u117 Z1903 117),(R (R Z5396 u90 90) u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2956 121),(R Z6836 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4163 u84 84),Z7639,(R u7 Z316 7)⟩,⟨Z1183,Z4966,Z1183,Z1183⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5600,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3326,(R Z6930 u52 52),Z3326,Z3326⟩⟩,⟨⟨Z531,(R (R Z4479 u100 100) u107 107),(R (R Z7810 u52 52) u104 104),Z531⟩,⟨Z1461,(R Z5119 u84 84),Z1461,Z1461⟩,⟨Z2459,(R Z5957 u68 68),Z2459,Z2459⟩,⟨Z3534,(R Z7097 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1644,(R (R (R Z5257 u86 86) u100 100) u127 127),Z1644,Z1644⟩,⟨Z2652,(R (R Z6746 u52 52) u68 68),Z2652,Z2652⟩,⟨Z3757,(R Z7300 u99 99),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4007 u12 12) u76 76),(R Z7528 u28 28),(R u1 Z44 1)⟩,⟨Z973,(R (R Z4884 u12 12) u76 76),Z973,Z973⟩,⟨Z1950,Z5435,Z1950,Z1950⟩,⟨(R u57 Z3031 57),(R Z6859 u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4219 u86 86) u107 107),(R Z7707 u104 104),(R u71 Z333 71)⟩,⟨Z1235,Z5006,Z1235,Z1235⟩,⟨Z2259,(R (R Z5675 u100 100) u107 107),Z2259,Z2259⟩,⟨Z3380,(R Z6969 u52 52),Z3380,Z3380⟩⟩,⟨⟨Z635,(R Z4595 u107 107),Z635,Z635⟩,⟨(R Z1499 u125 125),(R Z5165 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2501 u104 104) u110 110),Z6247,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3594,(R Z7163 u104 104),Z3594,Z3594⟩⟩,⟨⟨(R Z781 u12 12),(R (R (R Z4785 u12 12) u76 76) u90 90),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u1 Z1674 1),(R Z5293 u86 86),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u117 Z2748 117),(R Z6770 u68 68),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3827,Z7337,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4043 u12 12) u76 76),(R Z7578 u28 28),(R Z162 u12 12)⟩,⟨Z1082,(R Z4914 u84 84),Z1082,Z1082⟩,⟨(R u7 Z1997 7),Z5482,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3116,(R (R Z6879 u52 52) u68 68),Z3116,Z3116⟩⟩,⟨⟨Z387,(R Z4291 u90 90),(R Z7740 u28 28),Z387⟩,⟨Z1355,(R (R Z5062 u84 84) u86 86),Z1355,Z1355⟩,⟨Z2339,Z5730,Z2339,Z2339⟩,⟨Z3441,(R Z6998 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z667,(R Z4670 u127 127),Z667,Z667⟩,⟨Z1572,(R (R Z5206 u86 86) u90 90),Z1572,Z1572⟩,⟨(R u121 Z2548 121),(R Z6639 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3645,(R Z7213 u52 52),Z3645,Z3645⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4807 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u106 Z1755 106),(R (R Z5331 u90 90) u107 107),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u62 Z2790 62),(R Z6790 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3868,(R Z7383 u104 104),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3939 u107 107),(R Z7466 u52 52),(R u1 Z16 1)⟩,⟨Z875,(R (R Z4836 u12 12) u76 76),Z875,Z875⟩,⟨Z1829,(R Z5366 u90 90),Z1829,Z1829⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z6814 u68 68),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z288,(R (R Z4127 u84 84) u90 90),(R (R Z7613 u99 99) u104 104),Z288⟩,⟨(R u7 Z1149 7),(R Z4944 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5560,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R Z3232 u64 64),Z6900,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4423 u100 100),(R (R Z7780 u52 52) u99 99),(R Z461 u12 12)⟩,⟨Z1390,(R Z5091 u84 84),Z1390,Z1390⟩,⟨Z2425,Z5826,Z2425,Z2425⟩,⟨Z3510,Z7064,Z3510,Z3510⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R (R Z4751 u12 12) u76 76) u84 84) u86 86),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5235 u86 86) u100 100),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2629,(R Z6733 u68 68),Z2629,Z2629⟩,⟨Z3719,Z7268,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3990 u12 12) u76 76),(R Z7505 u99 99),(R u65 Z32 65)⟩,⟨Z938,(R (R (R Z4868 u12 12) u76 76) u107 107),Z938,Z938⟩,⟨Z1919,(R Z5406 u90 90),Z1919,Z1919⟩,⟨(R u121 Z2963 121),(R (R (R Z6841 u28 28) u68 68) u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4186 u84 84) u127 127),(R Z7649 u28 28),(R u71 Z320 71)⟩,⟨Z1193,(R Z4978 u127 127),Z1193,Z1193⟩,⟨Z2198,Z5627,Z2198,Z2198⟩,⟨Z3339,Z6934,Z3339,Z3339⟩⟩,⟨⟨(R Z545 u107 107),(R Z4518 u107 107),(R (R Z7824 u99 99) u104 104),(R Z545 u107 107)⟩,⟨(R Z1472 u30 30),(R (R Z5127 u84 84) u100 100),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2467,(R (R Z6003 u68 68) u99 99),Z2467,Z2467⟩,⟨Z3550,(R Z7121 u99 99),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4770 u12 12) u76 76) u86 86),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1651,(R Z5262 u86 86),Z1651,Z1651⟩,⟨(R Z2662 u99 99),(R Z6753 u68 68),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3763,Z7309,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4017 u12 12) u76 76),(R Z7539 u99 99),(R u65 Z69 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z4892 u12 12) u76 76),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5448 u100 100),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u121 Z3048 121),(R (R Z6865 u68 68) u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4247 u86 86),(R Z7715 u99 99),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),Z5029,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z5681 u100 100),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3386,(R Z6975 u99 99),Z3386,Z3386⟩⟩,⟨⟨Z647,(R (R Z4618 u107 107) u127 127),Z647,Z647⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5172 u84 84),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R (R Z2506 u104 104) u110 110),(R Z6329 u104 104),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨Z3613,Z7175,Z3613,Z3613⟩⟩,⟨⟨Z787,(R (R (R (R Z4790 u12 12) u76 76) u90 90) u107 107),Z787,Z787⟩,⟨(R u65 Z1695 65),(R (R Z5302 u86 86) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u117 Z2761 117),(R Z6776 u68 68),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3832,Z7349,Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z194,(R Z4059 u90 90),(R Z7586 u52 52),Z194⟩,⟨(R Z1097 u30 30),(R (R Z4921 u86 86) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2031,Z5489,Z2031,Z2031⟩,⟨(R Z3120 u122 122),Z6884,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u1 Z398 1),Z4316,(R Z7745 u28 28),(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),(R (R Z5067 u84 84) u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5742 u127 127),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3447,(R (R Z7017 u99 99) u104 104),Z3447,Z3447⟩⟩,⟨⟨Z680,(R Z4691 u127 127),Z680,Z680⟩,⟨Z1580,(R (R Z5210 u86 86) u100 100),Z1580,Z1580⟩,⟨(R Z2581 u52 52),(R Z6713 u68 68),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3656,(R Z7222 u104 104),Z3656,Z3656⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4814 u12 12) u76 76) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1761 u100 100),(R (R Z5340 u90 90) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 Z2815 126),(R Z6795 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3876,(R Z7401 u28 28),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3974 u12 12) u76 76),(R Z7479 u104 104),(R u65 Z20 65)⟩,⟨Z885,(R (R (R Z4841 u12 12) u76 76) u100 100),Z885,Z885⟩,⟨(R Z1842 u52 52),(R (R Z5382 u90 90) u107 107),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u57 Z2941 57),(R Z6821 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4138 u84 84),(R Z7623 u104 104),(R Z296 u86 86)⟩,⟨(R u71 Z1165 71),(R (R Z4951 u90 90) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),Z5572,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3302 126),Z6913,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u106 Z484 106),Z4439,(R Z7792 u52 52),(R u106 Z484 106)⟩,⟨Z1427,(R Z5102 u84 84),Z1427,Z1427⟩,⟨(R (R Z2448 u107 107) u127 127),Z5841,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3521,(R Z7072 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1635,(R Z5245 u86 86),Z1635,Z1635⟩,⟨(R Z2635 u52 52),(R (R Z6738 u28 28) u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3735,(R Z7278 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3996 u12 12) u76 76),Z7513,(R u1 Z36 1)⟩,⟨Z954,(R (R (R Z4874 u12 12) u76 76) u107 107),Z954,Z954⟩,⟨Z1931,(R Z5419 u100 100),Z1931,Z1931⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6845 u28 28) u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4195 u86 86),(R Z7691 u28 28),(R u71 Z325 71)⟩,⟨(R u56 Z1200 56),Z4985,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2208,(R Z5655 u100 100),Z2208,Z2208⟩,⟨Z3353,(R Z6944 u52 52),Z3353,Z3353⟩⟩,⟨⟨Z621,Z4526,(R (R Z7830 u52 52) u99 99),Z621⟩,⟨Z1484,(R (R (R Z5137 u84 84) u100 100) u127 127),Z1484,Z1484⟩,⟨(R Z2477 u64 64),(R (R Z6021 u52 52) u68 68),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3568,(R Z7138 u99 99),Z3568,Z3568⟩⟩,⟨⟨Z758,(R (R (R (R Z4775 u12 12) u76 76) u86 86) u107 107),Z758,Z758⟩,⟨Z1656,(R (R Z5278 u86 86) u107 107),Z1656,Z1656⟩,⟨Z2694,(R (R Z6759 u68 68) u104 104),Z2694,Z2694⟩,⟨Z3780,(R Z7322 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4022 u12 12) u76 76),(R (R Z7550 u52 52) u99 99),Z88⟩,⟨(R Z1047 u53 53),(R (R (R Z4903 u12 12) u76 76) u127 127),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1977,Z5457,Z1977,Z1977⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z6869 u68 68) u104 104),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4259 u90 90),(R Z7728 u52 52),(R u7 Z341 7)⟩,⟨(R u121 Z1279 121),Z5040,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2316,(R Z5691 u100 100),Z2316,Z2316⟩,⟨Z3413,(R Z6980 u52 52),Z3413,Z3413⟩⟩,⟨⟨Z652,Z4627,Z652,Z652⟩,⟨Z1557,(R (R Z5182 u84 84) u127 127),Z1557,Z1557⟩,⟨(R u57 Z2516 57),(R Z6411 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3617,(R Z7183 u104 104),Z3617,Z3617⟩⟩,⟨⟨Z799,(R (R (R Z4794 u12 12) u76 76) u90 90),Z799,Z799⟩,⟨Z1715,(R Z5316 u90 90),Z1715,Z1715⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6780 u68 68),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,⟨Z3858,(R Z7356 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4075 u100 100),(R Z7591 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1101 u30 30),(R (R Z4925 u86 86) u100 100),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u56 Z2042 56),(R Z5509 u100 100),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6888,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4342,(R (R Z7750 u28 28) u99 99),(R u65 Z418 65)⟩,⟨Z1373,(R (R Z5074 u84 84) u90 90),Z1373,Z1373⟩,⟨(R u62 Z2362 62),(R (R Z5795 u107 107) u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3469,(R Z7027 u104 104),Z3469,Z3469⟩⟩,⟨⟨Z686,(R (R (R Z4735 u12 12) u76 76) u90 90),Z686,Z686⟩,⟨Z1590,(R Z5216 u86 86),Z1590,Z1590⟩,⟨(R Z2586 u52 52),(R Z6718 u68 68),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3665,(R Z7243 u104 104),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4819 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,(R Z5346 u90 90),Z1773,Z1773⟩,⟨(R u56 Z2833 56),(R (R Z6799 u68 68) u99 99),(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨Z3880,(R Z7418 u104 104),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,Z7440,(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R (R (R Z4826 u12 12) u76 76) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1791,(R (R Z5355 u90 90) u100 100),Z1791,Z1791⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6806 u68 68),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z247,Z4099,(R Z7596 u28 28),Z247⟩,⟨(R u7 Z1137 7),(R Z4932 u86 86),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u56 Z2049 56),(R (R Z5531 u100 100) u127 127),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u62 Z3191 62),Z6893,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4367 u127 127),(R (R Z7760 u28 28) u104 104),(R u65 Z428 65)⟩,⟨Z1379,(R (R Z5080 u84 84) u90 90),Z1379,Z1379⟩,⟨Z2404,(R (R Z5806 u107 107) u127 127),Z2404,Z2404⟩,⟨Z3489,(R Z7046 u99 99),Z3489,Z3489⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4740 u12 12) u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1603 u127 127),(R Z5224 u86 86),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2602,(R (R Z6724 u68 68) u99 99),Z2602,Z2602⟩,⟨Z3677,(R Z7253 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z3980 u12 12) u76 76) u84 84),(R Z7491 u28 28),(R u65 Z25 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R (R Z4848 u12 12) u76 76) u100 100) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1897 u53 53),(R Z5391 u90 90),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2947 57),(R (R Z6832 u68 68) u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4155 u84 84) u107 107),(R Z7632 u52 52),(R u7 Z305 7)⟩,⟨(R u71 Z1174 71),Z4959,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z5592 u100 100),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3318,(R Z6925 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R Z515 u12 12),(R Z4467 u127 127),(R (R Z7801 u52 52) u99 99),(R Z515 u12 12)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5108 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z5862 u127 127),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3530,(R Z7088 u99 99),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1641,(R (R Z5251 u86 86) u100 100),Z1641,Z1641⟩,⟨Z2644,(R (R Z6743 u68 68) u104 104),Z2644,Z2644⟩,⟨Z3753,Z7294,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4003 u12 12) u76 76) u100 100),(R (R Z7524 u28 28) u99 99),(R u1 Z41 1)⟩,⟨(R Z968 u84 84),(R (R Z4881 u12 12) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1945,(R Z5431 u100 100),Z1945,Z1945⟩,⟨(R u57 Z3022 57),(R (R Z6854 u52 52) u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4208 u86 86) u100 100),(R Z7698 u99 99),(R u71 Z330 71)⟩,⟨(R (R Z1232 u86 86) u120 120),(R Z4996 u100 100),(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨Z2247,(R (R Z5672 u100 100) u107 107),Z2247,Z2247⟩,⟨Z3373,(R Z6961 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z629,Z4547,(R (R Z7846 u52 52) u104 104),Z629⟩,⟨(R Z1496 u125 125),(R Z5143 u84 84),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2487,(R Z6149 u104 104),Z2487,Z2487⟩,⟨Z3589,(R Z7154 u99 99),Z3589,Z3589⟩⟩,⟨⟨Z774,(R (R (R Z4782 u12 12) u76 76) u86 86),Z774,Z774⟩,⟨(R u1 Z1666 1),(R Z5290 u86 86),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z6766 u68 68),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3823,Z7329,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4032 u12 12) u76 76),(R Z7564 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1070 u86 86),(R (R Z4909 u84 84) u100 100),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u7 Z1990 7),(R Z5474 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3106,(R (R (R Z6876 u52 52) u68 68) u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4279 u90 90) u107 107),(R (R Z7736 u28 28) u104 104),(R u71 Z363 71)⟩,⟨(R Z1312 u28 28),(R (R Z5059 u84 84) u86 86),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2332,Z5725,Z2332,Z2332⟩,⟨Z3427,(R Z6990 u52 52),Z3427,Z3427⟩⟩,⟨⟨Z659,Z4651,Z659,Z659⟩,⟨Z1566,(R (R Z5200 u86 86) u90 90),Z1566,Z1566⟩,⟨(R u121 Z2542 121),(R Z6581 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3633,Z7204,Z3633,Z3633⟩⟩,⟨⟨(R Z807 u76 76),(R (R (R Z4801 u12 12) u76 76) u100 100),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u106 Z1743 106),(R (R Z5326 u90 90) u127 127),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6787 u68 68),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3863,(R Z7380 u99 99),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3907 u86 86),(R Z7461 u99 99),(R u1 Z13 1)⟩,⟨Z864,(R (R Z4831 u12 12) u76 76),Z864,Z864⟩,⟨Z1823,(R (R Z5361 u90 90) u100 100),Z1823,Z1823⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z6810 u68 68),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨Z269,(R Z4119 u127 127),(R Z7607 u104 104),Z269⟩,⟨(R u7 Z1145 7),(R Z4939 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),(R Z5552 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3208 126),Z6897,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z440,Z4399,(R (R Z7777 u99 99) u104 104),Z440⟩,⟨Z1386,(R Z5088 u84 84),Z1386,Z1386⟩,⟨Z2413,Z5818,Z2413,Z2413⟩,⟨Z3503,(R Z7058 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z4746 u12 12) u76 76),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1614,(R Z5229 u86 86),Z1614,Z1614⟩,⟨(R Z2611 u122 122),(R (R Z6729 u52 52) u68 68),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3691,Z7262,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z3986 u12 12) u76 76) u90 90),Z7497,(R u65 Z29 65)⟩,⟨Z922,(R (R Z4853 u12 12) u76 76),Z922,Z922⟩,⟨(R u117 Z1905 117),(R Z5397 u90 90),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2957 121),(R (R Z6837 u52 52) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4167 u84 84),(R Z7641 u52 52),(R u7 Z317 7)⟩,⟨(R u56 Z1186 56),Z4968,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z5602,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3328,Z6931,Z3328,Z3328⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4483 u100 100),(R Z7813 u52 52),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1469 u30 30),(R Z5121 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2461,(R Z5959 u68 68),Z2461,Z2461⟩,⟨Z3545,(R Z7100 u99 99),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1646,(R (R Z5259 u86 86) u107 107),Z1646,Z1646⟩,⟨Z2657,(R Z6748 u68 68),Z2657,Z2657⟩,⟨Z3759,Z7303,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4014 u12 12) u76 76) u107 107),(R (R Z7529 u28 28) u52 52),(R u65 Z66 65)⟩,⟨Z976,(R (R Z4887 u12 12) u76 76),Z976,Z976⟩,⟨Z1956,(R Z5443 u100 100),Z1956,Z1956⟩,⟨(R u57 Z3032 57),(R Z6860 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z334,(R Z4223 u86 86),Z7708,Z334⟩,⟨(R u57 Z1239 57),Z5007,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2264 u12 12) u42 42),(R (R Z5678 u100 100) u107 107),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3382,Z6971,Z3382,Z3382⟩⟩,⟨⟨Z641,(R Z4599 u107 107),Z641,Z641⟩,⟨(R u126 Z1530 126),(R Z5166 u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2502 u104 104) u110 110),Z6271,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3595,(R Z7164 u104 104),Z3595,Z3595⟩⟩,⟨⟨Z782,(R (R (R Z4786 u12 12) u76 76) u90 90),Z782,Z782⟩,⟨(R u1 Z1675 1),(R (R Z5297 u86 86) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u117 Z2749 117),(R Z6771 u68 68),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3828,(R Z7343 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4044 u12 12) u76 76),(R Z7581 u99 99),(R Z163 u12 12)⟩,⟨Z1083,(R Z4915 u84 84),Z1083,Z1083⟩,⟨(R u71 Z2018 71),Z5483,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3117,(R Z6880 u68 68),Z3117,Z3117⟩⟩,⟨⟨(R u1 Z389 1),(R Z4292 u90 90),(R (R Z7741 u28 28) u99 99),(R u1 Z389 1)⟩,⟨Z1358,(R (R (R Z5064 u84 84) u86 86) u107 107),Z1358,Z1358⟩,⟨(R (R Z2342 u110 110) u125 125),Z5732,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3443,(R (R Z6999 u28 28) u52 52),Z3443,Z3443⟩⟩,⟨⟨Z670,(R Z4671 u127 127),Z670,Z670⟩,⟨Z1574,(R (R (R Z5207 u86 86) u90 90) u127 127),Z1574,Z1574⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6653 u104 104),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3647,Z7216,Z3647,Z3647⟩⟩,⟨⟨Z811,(R (R Z4811 u12 12) u76 76),Z811,Z811⟩,⟨(R u106 Z1756 106),(R Z5332 u90 90),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u62 Z2792 62),(R (R Z6791 u52 52) u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3873,(R Z7389 u104 104),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3947,(R (R Z7469 u99 99) u104 104),(R u1 Z17 1)⟩,⟨Z877,(R (R (R Z4837 u12 12) u76 76) u127 127),Z877,Z877⟩,⟨Z1831,(R Z5367 u90 90),Z1831,Z1831⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z6815 u68 68),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨Z291,(R (R Z4128 u84 84) u90 90),(R Z7614 u99 99),Z291⟩,⟨(R u71 Z1158 71),(R Z4945 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5564,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3233 u64 64),Z6905,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z4427,(R Z7787 u104 104),(R (R Z462 u12 12) u42 42)⟩,⟨Z1391,(R Z5094 u84 84),Z1391,Z1391⟩,⟨Z2426,(R Z5827 u127 127),Z2426,Z2426⟩,⟨Z3512,(R Z7066 u52 52),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5236 u86 86),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2632,(R Z6734 u68 68),Z2632,Z2632⟩,⟨Z3725,(R (R Z7273 u99 99) u104 104),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3992 u12 12) u76 76),Z7506,(R u65 Z33 65)⟩,⟨Z940,(R (R (R Z4869 u12 12) u76 76) u107 107),Z940,Z940⟩,⟨Z1924,(R (R Z5407 u90 90) u127 127),Z1924,Z1924⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z6842 u28 28) u68 68),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4187 u84 84) u127 127),(R Z7688 u28 28),(R u71 Z321 71)⟩,⟨(R u56 Z1195 56),Z4980,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2202,Z5630,Z2202,Z2202⟩,⟨Z3341,(R Z6936 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z599,(R Z4519 u107 107),(R (R (R Z7825 u52 52) u99 99) u104 104),Z599⟩,⟨Z1476,(R (R (R Z5129 u84 84) u100 100) u107 107),Z1476,Z1476⟩,⟨Z2469,(R Z6005 u68 68),Z2469,Z2469⟩,⟨Z3563,(R Z7123 u104 104),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4771 u12 12) u76 76) u86 86),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1652,(R Z5266 u86 86),Z1652,Z1652⟩,⟨(R Z2663 u99 99),(R (R Z6754 u28 28) u68 68),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3775,(R Z7313 u99 99),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4018 u12 12) u76 76),(R Z7541 u104 104),(R u65 Z70 65)⟩,⟨Z1023,(R (R (R Z4893 u12 12) u76 76) u127 127),Z1023,Z1023⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z5453 u100 100) u127 127),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u121 Z3059 121),(R (R Z6866 u68 68) u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4251 u86 86) u127 127),(R (R Z7716 u52 52) u99 99),(R u7 Z338 7)⟩,⟨(R u121 Z1274 121),Z5030,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2295,(R Z5685 u100 100),Z2295,Z2295⟩,⟨Z3388,Z6976,Z3388,Z3388⟩⟩,⟨⟨Z649,(R (R Z4619 u107 107) u127 127),Z649,Z649⟩,⟨Z1553,(R (R Z5177 u84 84) u127 127),Z1553,Z1553⟩,⟨Z2507,(R Z6383 u104 104),Z2507,Z2507⟩,⟨Z3614,Z7176,Z3614,Z3614⟩⟩,⟨⟨Z788,(R (R (R Z4791 u12 12) u76 76) u90 90),Z788,Z788⟩,⟨(R u65 Z1703 65),(R (R Z5306 u86 86) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2764 117),(R (R Z6777 u52 52) u68 68),(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3833,Z7352,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4063,(R Z7588 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1098 u30 30),(R Z4922 u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u56 Z2033 56),(R Z5493 u127 127),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R Z3121 u122 122),Z6885,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u1 Z401 1),Z4327,(R (R Z7746 u28 28) u52 52),(R u1 Z401 1)⟩,⟨Z1369,(R (R Z5071 u84 84) u86 86),Z1369,Z1369⟩,⟨(R u62 Z2351 62),(R Z5790 u107 107),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3449,(R Z7018 u99 99),Z3449,Z3449⟩⟩,⟨⟨Z681,(R Z4731 u127 127),Z681,Z681⟩,⟨Z1581,(R Z5211 u86 86),Z1581,Z1581⟩,⟨(R Z2582 u52 52),(R Z6715 u68 68),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3658,Z7223,Z3658,Z3658⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4815 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1767,(R Z5341 u90 90),Z1767,Z1767⟩,⟨Z2825,(R (R Z6796 u28 28) u68 68),Z2825,Z2825⟩,⟨Z3877,(R Z7409 u52 52),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3976 u12 12) u76 76),(R (R Z7481 u52 52) u104 104),(R u65 Z21 65)⟩,⟨Z887,(R (R (R Z4842 u12 12) u76 76) u100 100),Z887,Z887⟩,⟨(R Z1844 u52 52),(R (R Z5383 u90 90) u107 107),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u57 Z2942 57),(R (R Z6822 u68 68) u99 99),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4139 u84 84),(R Z7624 u104 104),(R Z297 u86 86)⟩,⟨(R u71 Z1167 71),Z4952,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u106 Z2164 106),(R Z5576 u127 127),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u126 Z3303 126),Z6918,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4442,(R Z7794 u52 52),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5103 u84 84) u100 100),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2449 u107 107),(R Z5842 u127 127),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3522,(R Z7075 u99 99),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z4756 u12 12) u76 76) u84 84) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1637,(R (R Z5246 u86 86) u127 127),Z1637,Z1637⟩,⟨(R Z2637 u52 52),(R Z6739 u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3737,(R Z7283 u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3998 u12 12) u76 76),(R Z7515 u99 99),(R u1 Z37 1)⟩,⟨Z958,(R (R (R (R Z4875 u12 12) u76 76) u107 107) u127 127),Z958,Z958⟩,⟨Z1935,Z5420,Z1935,Z1935⟩,⟨Z3018,(R (R (R Z6846 u28 28) u52 52) u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z326 71),(R Z4197 u86 86),(R (R Z7692 u28 28) u104 104),(R u71 Z326 71)⟩,⟨Z1203,(R Z4990 u127 127),Z1203,Z1203⟩,⟨Z2209,(R Z5656 u100 100),Z2209,Z2209⟩,⟨Z3355,Z6947,Z3355,Z3355⟩⟩,⟨⟨Z623,Z4527,(R (R Z7832 u52 52) u99 99),Z623⟩,⟨Z1485,(R (R Z5139 u84 84) u107 107),Z1485,Z1485⟩,⟨(R Z2478 u64 64),(R (R Z6023 u52 52) u68 68),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3570,(R Z7145 u99 99),Z3570,Z3570⟩⟩,⟨⟨Z761,(R (R (R Z4776 u12 12) u76 76) u86 86),Z761,Z761⟩,⟨Z1657,(R (R Z5279 u86 86) u107 107),Z1657,Z1657⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z6760 u68 68),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3783,Z7324,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4023 u12 12) u76 76),(R Z7555 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1049 u53 53),(R (R Z4904 u84 84) u86 86),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1981 7),Z5458,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6870 u68 68),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4260 u90 90),Z7729,(R u7 Z342 7)⟩,⟨(R u121 Z1280 121),Z5042,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2318,(R (R Z5692 u100 100) u127 127),Z2318,Z2318⟩,⟨Z3415,Z6983,Z3415,Z3415⟩⟩,⟨⟨Z653,Z4641,Z653,Z653⟩,⟨Z1560,(R (R Z5195 u86 86) u90 90),Z1560,Z1560⟩,⟨(R u57 Z2522 57),Z6471,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3618,(R Z7186 u52 52),Z3618,Z3618⟩⟩,⟨⟨Z800,(R (R (R Z4797 u12 12) u76 76) u90 90),Z800,Z800⟩,⟨Z1718,(R (R Z5318 u90 90) u107 107),Z1718,Z1718⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6782 u68 68),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,⟨Z3859,(R (R Z7357 u28 28) u104 104),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4087 u107 107),(R (R Z7592 u28 28) u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1102 u30 30),(R Z4926 u86 86),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u56 Z2044 56),Z5510,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6889,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4343,(R (R Z7751 u28 28) u99 99),(R u65 Z421 65)⟩,⟨Z1375,(R (R Z5075 u84 84) u90 90),Z1375,Z1375⟩,⟨(R u62 Z2364 62),(R Z5796 u107 107),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3470,(R Z7032 u52 52),Z3470,Z3470⟩⟩,⟨⟨Z689,(R (R Z4736 u12 12) u76 76),Z689,Z689⟩,⟨Z1591,(R Z5217 u86 86),Z1591,Z1591⟩,⟨Z2589,(R Z6719 u68 68),Z2589,Z2589⟩,⟨Z3670,Z7244,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4820 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1779,(R Z5347 u90 90),Z1779,Z1779⟩,⟨(R u56 Z2834 56),(R (R Z6801 u68 68) u104 104),(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3881,Z7419,Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3886,(R (R Z7446 u28 28) u99 99),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R (R Z4827 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,(R (R Z5356 u90 90) u100 100),Z1819,Z1819⟩,⟨(R u56 Z2881 56),(R Z6807 u68 68),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z263,Z4114,(R Z7598 u99 99),Z263⟩,⟨(R u7 Z1139 7),(R (R Z4936 u86 86) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u56 Z2050 56),Z5534,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6894 u99 99),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4371,(R (R (R Z7761 u28 28) u52 52) u104 104),(R u65 Z430 65)⟩,⟨Z1381,(R (R Z5081 u84 84) u90 90),Z1381,Z1381⟩,⟨Z2407,(R (R Z5810 u107 107) u127 127),Z2407,Z2407⟩,⟨Z3498,(R Z7048 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R Z701 u110 110),(R (R (R Z4742 u12 12) u76 76) u107 107),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1604 u127 127),(R (R Z5226 u86 86) u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2605,(R Z6725 u68 68),Z2605,Z2605⟩,⟨Z3679,(R Z7256 u28 28),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z3982 u12 12) u76 76) u86 86),Z7492,(R u65 Z26 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R (R Z4850 u12 12) u76 76) u107 107),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1899,(R Z5392 u90 90),Z1899,Z1899⟩,⟨(R u57 Z2948 57),(R (R Z6834 u68 68) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4159 u84 84),Z7634,(R u7 Z308 7)⟩,⟨(R u71 Z1175 71),Z4960,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z5596 u100 100),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3319,Z6926,Z3319,Z3319⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4477 u100 100) u107 107),(R Z7808 u104 104),(R Z518 u12 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5114 u84 84) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2454,(R Z5953 u68 68),Z2454,Z2454⟩,⟨Z3531,(R Z7090 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1642,(R (R Z5252 u86 86) u100 100),Z1642,Z1642⟩,⟨Z2646,(R Z6744 u68 68),Z2646,Z2646⟩,⟨Z3754,Z7295,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4004 u12 12) u76 76) u100 100),(R (R Z7526 u28 28) u104 104),(R u1 Z42 1)⟩,⟨Z969,(R (R (R Z4882 u12 12) u76 76) u127 127),Z969,Z969⟩,⟨Z1948,Z5432,Z1948,Z1948⟩,⟨(R u57 Z3029 57),(R (R Z6856 u68 68) u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4211 u86 86),(R Z7703 u52 52),(R u71 Z331 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5004,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2248,(R (R Z5673 u100 100) u107 107),Z2248,Z2248⟩,⟨Z3375,(R Z6964 u99 99),Z3375,Z3375⟩⟩,⟨⟨Z631,(R Z4551 u127 127),(R Z7849 u52 52),Z631⟩,⟨(R Z1497 u125 125),(R (R Z5147 u84 84) u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2490,(R Z6151 u104 104),Z2490,Z2490⟩,⟨Z3591,(R (R Z7156 u52 52) u99 99),Z3591,Z3591⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R (R Z4783 u12 12) u76 76) u86 86) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1669 1),(R (R Z5291 u86 86) u127 127),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z6767 u68 68),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3824,Z7332,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4041 u12 12) u76 76),(R Z7566 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R Z4910 u84 84),Z1077,Z1077⟩,⟨(R u7 Z1995 7),(R (R Z5480 u107 107) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3107,(R (R Z6877 u68 68) u104 104),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z368 71),(R Z4282 u90 90),(R Z7737 u28 28),(R u71 Z368 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5060 u84 84) u86 86),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2334,Z5726,Z2334,Z2334⟩,⟨Z3428,(R (R Z6996 u28 28) u104 104),Z3428,Z3428⟩⟩,⟨⟨Z663,Z4666,Z663,Z663⟩,⟨Z1569,(R (R Z5201 u86 86) u90 90),Z1569,Z1569⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6611 u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3642,(R Z7208 u99 99),Z3642,Z3642⟩⟩,⟨⟨Z808,(R (R (R Z4804 u12 12) u76 76) u107 107),Z808,Z808⟩,⟨Z1744,(R Z5327 u90 90),Z1744,Z1744⟩,⟨(R u62 (R u56 Z2787 56) 62),(R (R Z6788 u68 68) u104 104),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3864,(R (R Z7381 u52 52) u99 99),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3915,(R Z7463 u104 104),(R u1 Z14 1)⟩,⟨Z869,(R (R Z4832 u12 12) u76 76),Z869,Z869⟩,⟨Z1825,(R (R (R Z5362 u90 90) u100 100) u127 127),Z1825,Z1825⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R Z6811 u68 68) u99 99),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨Z270,(R (R Z4122 u84 84) u86 86),Z7608,Z270⟩,⟨(R u7 Z1146 7),(R (R Z4940 u90 90) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2097 57),(R Z5553 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z6898,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z446,Z4415,(R Z7778 u99 99),Z446⟩,⟨Z1388,(R Z5089 u84 84),Z1388,Z1388⟩,⟨Z2418,Z5821,Z2418,Z2418⟩,⟨Z3505,(R Z7061 u99 99),Z3505,Z3505⟩⟩,⟨⟨Z705,(R (R Z4749 u12 12) u76 76),Z705,Z705⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5230 u86 86),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2612 u122 122),(R Z6731 u68 68),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3696,(R Z7265 u99 99),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z3987 u12 12) u76 76) u90 90),(R Z7499 u52 52),(R u65 Z30 65)⟩,⟨Z926,(R (R Z4857 u12 12) u76 76),Z926,Z926⟩,⟨(R u117 Z1911 117),(R (R Z5402 u90 90) u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2961 121),(R (R Z6839 u28 28) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4182 u84 84),(R Z7646 u28 28),(R u71 Z318 71)⟩,⟨Z1187,Z4971,Z1187,Z1187⟩,⟨Z2194,(R (R Z5624 u107 107) u127 127),Z2194,Z2194⟩,⟨Z3333,Z6932,Z3333,Z3333⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4491 u100 100),(R (R Z7821 u52 52) u99 99),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1470 u30 30),(R Z5125 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2463,(R Z5975 u68 68),Z2463,Z2463⟩,⟨Z3546,(R Z7102 u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z4768 u12 12) u76 76) u86 86) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1649,(R Z5260 u86 86),Z1649,Z1649⟩,⟨(R Z2660 u99 99),(R Z6750 u68 68),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3760,(R Z7305 u52 52),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4015 u12 12) u76 76) u107 107),(R Z7532 u99 99),(R u65 Z67 65)⟩,⟨Z982,(R (R (R Z4888 u12 12) u76 76) u127 127),Z982,Z982⟩,⟨Z1957,(R (R Z5445 u100 100) u107 107),Z1957,Z1957⟩,⟨(R u57 Z3033 57),(R (R Z6861 u52 52) u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4227 u86 86),(R (R Z7713 u99 99) u104 104),(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),Z5010,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2267 u12 12),(R (R (R Z5679 u100 100) u107 107) u127 127),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3384,(R Z6972 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z644,(R Z4614 u107 107),Z644,Z644⟩,⟨(R u126 Z1536 126),(R Z5170 u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2503 u110 110),(R Z6273 u104 104),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3596,(R (R Z7165 u52 52) u104 104),Z3596,Z3596⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R (R Z4787 u12 12) u76 76) u90 90) u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1692 65),(R Z5298 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2755 117),(R (R Z6772 u68 68) u99 99),(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨Z3829,(R Z7346 u99 99),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z164,(R (R (R Z4046 u12 12) u76 76) u127 127),(R Z7583 u104 104),Z164⟩,⟨Z1088,(R Z4916 u84 84),Z1088,Z1088⟩,⟨(R u71 Z2019 71),Z5486,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3118 u122 122),(R (R Z6881 u52 52) u68 68),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4307 u90 90),(R (R Z7743 u28 28) u104 104),(R u1 Z392 1)⟩,⟨Z1361,(R (R Z5065 u84 84) u86 86),Z1361,Z1361⟩,⟨(R (R Z2344 u110 110) u125 125),Z5736,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3445,(R Z7002 u99 99),Z3445,Z3445⟩⟩,⟨⟨(R Z677 u30 30),Z4686,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1578,(R Z5208 u86 86),Z1578,Z1578⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6675 u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3649,(R Z7217 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4812 u12 12) u76 76) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,(R Z5335 u90 90),Z1757,Z1757⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z6793 u68 68),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,⟨Z3874,(R Z7391 u104 104),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3967,(R Z7470 u99 99),(R u1 Z18 1)⟩,⟨Z879,(R (R (R Z4838 u12 12) u76 76) u100 100),Z879,Z879⟩,⟨Z1833,(R Z5368 u90 90),Z1833,Z1833⟩,⟨(R u57 Z2938 57),(R (R Z6816 u52 52) u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4131 u84 84),(R Z7615 u99 99),(R Z294 u86 86)⟩,⟨(R u71 Z1161 71),(R Z4946 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5565 u127 127),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z3234 u64 64),(R Z6910 u99 99),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z464 u12 12) u42 42),(R Z4434 u107 107),(R (R Z7789 u52 52) u104 104),(R (R Z464 u12 12) u42 42)⟩,⟨Z1392,(R Z5095 u84 84),Z1392,Z1392⟩,⟨Z2429,(R Z5831 u127 127),Z2429,Z2429⟩,⟨Z3517,Z7068,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1633,(R Z5239 u86 86),Z1633,Z1633⟩,⟨Z2633,(R Z6735 u68 68),Z2633,Z2633⟩,⟨Z3729,(R Z7274 u99 99),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3994 u12 12) u76 76),(R Z7510 u52 52),(R u65 Z34 65)⟩,⟨Z942,(R (R (R Z4870 u12 12) u76 76) u107 107),Z942,Z942⟩,⟨Z1925,(R Z5410 u90 90),Z1925,Z1925⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4191 u86 86) u90 90),(R Z7689 u28 28),(R u71 Z322 71)⟩,⟨(R u56 Z1197 56),Z4983,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2204,(R Z5642 u127 127),Z2204,Z2204⟩,⟨Z3351,(R Z6939 u99 99),Z3351,Z3351⟩⟩,⟨⟨Z609,Z4523,(R Z7827 u99 99),Z609⟩,⟨Z1478,(R (R Z5132 u84 84) u100 100),Z1478,Z1478⟩,⟨Z2472,(R Z6007 u68 68),Z2472,Z2472⟩,⟨Z3564,(R (R Z7130 u28 28) u99 99),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R (R Z4772 u12 12) u76 76) u86 86) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1653,(R (R Z5267 u86 86) u127 127),Z1653,Z1653⟩,⟨(R Z2664 u99 99),(R Z6756 u68 68),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3776,Z7314,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4019 u12 12) u76 76),(R (R Z7547 u99 99) u104 104),(R u65 Z71 65)⟩,⟨Z1044,(R (R Z4896 u12 12) u76 76),Z1044,Z1044⟩,⟨(R Z1975 u110 110),(R Z5455 u107 107),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R (R Z6867 u52 52) u68 68) u99 99),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4255 u90 90),(R Z7723 u104 104),(R u7 Z339 7)⟩,⟨(R u121 Z1276 121),Z5034,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2299,(R (R Z5686 u100 100) u127 127),Z2299,Z2299⟩,⟨Z3390,Z6978,Z3390,Z3390⟩⟩,⟨⟨Z650,Z4623,Z650,Z650⟩,⟨Z1554,(R Z5178 u84 84),Z1554,Z1554⟩,⟨(R u57 Z2509 57),(R Z6395 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3615,(R Z7181 u99 99),Z3615,Z3615⟩⟩,⟨⟨Z794,(R (R (R Z4792 u12 12) u76 76) u90 90),Z794,Z794⟩,⟨(R u65 Z1704 65),(R (R Z5312 u86 86) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6778 u68 68),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,⟨Z3837,(R Z7353 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4067,(R Z7589 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1099,(R Z4923 u86 86),Z1099,Z1099⟩,⟨(R u56 Z2036 56),Z5494,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R Z3123 u122 122),Z6886,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u1 Z402 1),Z4339,(R (R Z7748 u28 28) u99 99),(R u1 Z402 1)⟩,⟨Z1370,(R (R (R Z5072 u84 84) u86 86) u127 127),Z1370,Z1370⟩,⟨(R u62 Z2356 62),(R Z5791 u107 107),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3456,(R (R Z7020 u52 52) u99 99),Z3456,Z3456⟩⟩,⟨⟨Z683,(R (R (R Z4733 u12 12) u76 76) u84 84),Z683,Z683⟩,⟨Z1582,(R Z5214 u86 86),Z1582,Z1582⟩,⟨(R Z2584 u52 52),(R Z6716 u68 68),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3661,(R Z7238 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4817 u12 12) u76 76) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1770,(R (R Z5343 u90 90) u107 107),Z1770,Z1770⟩,⟨(R u56 Z2830 56),(R Z6797 u68 68),(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3878,(R Z7413 u28 28),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3977 u12 12) u76 76) u84 84),(R Z7484 u52 52),(R u65 Z22 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z4843 u12 12) u76 76) u100 100),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1871,(R (R Z5384 u90 90) u107 107),Z1871,Z1871⟩,⟨(R u57 Z2944 57),(R (R Z6827 u52 52) u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4146 u84 84),(R (R Z7625 u52 52) u104 104),(R Z298 u86 86)⟩,⟨(R u71 Z1169 71),Z4953,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u106 Z2166 106),(R Z5587 u100 100),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u126 Z3306 126),Z6919,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z493,Z4443,(R (R Z7798 u99 99) u104 104),Z493⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5104 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z5846 u127 127),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3524,(R Z7077 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1638,(R (R Z5247 u86 86) u100 100),Z1638,Z1638⟩,⟨(R Z2638 u52 52),(R Z6740 u68 68),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3739,(R Z7284 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3999 u12 12) u76 76),Z7518,(R u1 Z38 1)⟩,⟨(R Z964 u84 84),(R (R Z4876 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1937,(R Z5422 u107 107),Z1937,Z1937⟩,⟨(R u57 Z3019 57),(R (R Z6849 u68 68) u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4199 u86 86),(R Z7693 u28 28),(R u71 Z327 71)⟩,⟨(R (R Z1229 u84 84) u86 86),(R Z4991 u100 100),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨Z2210,(R Z5657 u100 100),Z2210,Z2210⟩,⟨Z3357,Z6950,Z3357,Z3357⟩⟩,⟨⟨Z625,Z4528,(R Z7843 u104 104),Z625⟩,⟨Z1487,(R Z5140 u84 84),Z1487,Z1487⟩,⟨(R Z2479 u64 64),Z6029,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3572,(R Z7147 u104 104),Z3572,Z3572⟩⟩,⟨⟨Z762,(R (R (R Z4777 u12 12) u76 76) u86 86),Z762,Z762⟩,⟨Z1658,(R (R (R Z5284 u86 86) u107 107) u127 127),Z1658,Z1658⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6761 u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3784,(R Z7325 u99 99),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4026 u12 12) u76 76),(R Z7557 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1062 117),(R (R Z4905 u84 84) u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1984 7),Z5459,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6872 u52 52) u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4263 u90 90),(R Z7730 u52 52),(R u7 Z343 7)⟩,⟨Z1296,(R Z5046 u127 127),Z1296,Z1296⟩,⟨Z2319,(R Z5696 u100 100),Z2319,Z2319⟩,⟨Z3422,(R Z6985 u99 99),Z3422,Z3422⟩⟩,⟨⟨Z654,Z4643,Z654,Z654⟩,⟨Z1562,(R (R (R Z5196 u86 86) u90 90) u100 100),Z1562,Z1562⟩,⟨(R u121 Z2535 121),(R Z6495 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3619,Z7187,Z3619,Z3619⟩⟩,⟨⟨Z804,(R (R (R (R Z4798 u12 12) u76 76) u90 90) u127 127),Z804,Z804⟩,⟨Z1724,(R Z5319 u90 90),Z1724,Z1724⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z6783 u28 28) u68 68),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3860,(R Z7370 u99 99),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4091,(R Z7593 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,(R Z4929 u86 86),Z1129,Z1129⟩,⟨(R u56 Z2046 56),(R Z5512 u107 107),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u62 Z3181 62),Z6890,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4344,(R (R (R Z7752 u28 28) u52 52) u99 99),(R u65 Z422 65)⟩,⟨Z1376,(R (R (R Z5076 u84 84) u90 90) u100 100),Z1376,Z1376⟩,⟨(R u62 Z2368 62),(R Z5797 u107 107),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3471,(R Z7036 u52 52),Z3471,Z3471⟩⟩,⟨⟨Z690,(R (R Z4737 u12 12) u76 76),Z690,Z690⟩,⟨Z1600,(R (R Z5221 u86 86) u127 127),Z1600,Z1600⟩,⟨Z2596,(R Z6720 u68 68),Z2596,Z2596⟩,⟨Z3672,Z7245,Z3672,Z3672⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4821 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1787,(R (R Z5351 u90 90) u127 127),Z1787,Z1787⟩,⟨(R Z2851 u53 53),(R Z6802 u68 68),(R Z2851 u53 53),(R Z2851 u53 53)⟩,⟨Z3882,(R Z7421 u52 52),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3895 u12 12) u76 76),(R Z7447 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R (R (R Z4829 u12 12) u76 76) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1820,(R (R Z5357 u90 90) u100 100),Z1820,Z1820⟩,⟨(R u56 Z2888 56),(R (R Z6808 u28 28) u68 68),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z267,Z4115,Z7601,Z267⟩,⟨(R u7 Z1141 7),(R Z4937 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2052,Z5536,Z2052,Z2052⟩,⟨(R u126 Z3201 126),Z6895,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4375 u100 100),(R (R Z7764 u28 28) u52 52),(R u65 Z431 65)⟩,⟨Z1384,(R (R Z5086 u84 84) u90 90),Z1384,Z1384⟩,⟨Z2408,(R (R Z5816 u107 107) u127 127),Z2408,Z2408⟩,⟨Z3500,Z7054,Z3500,Z3500⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4743 u12 12) u76 76),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1605 u127 127),(R Z5227 u86 86),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2607 u122 122),(R (R Z6726 u68 68) u104 104),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3689,(R Z7258 u99 99),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z3983 u12 12) u76 76) u86 86),(R Z7494 u99 99),(R u65 Z27 65)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R (R Z4851 u12 12) u76 76),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨(R u117 Z1900 117),(R Z5395 u90 90),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2955 121),(R Z6835 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4162 u84 84),(R Z7636 u99 99),(R u7 Z314 7)⟩,⟨Z1182,(R Z4965 u127 127),Z1182,Z1182⟩,⟨(R (R u106 Z2186 106) u122 122),(R (R Z5597 u100 100) u127 127),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3321,Z6928,Z3321,Z3321⟩⟩,⟨⟨Z519,(R (R Z4478 u100 100) u107 107),(R Z7809 u104 104),Z519⟩,⟨Z1447,(R Z5116 u84 84),Z1447,Z1447⟩,⟨Z2456,(R Z5955 u68 68),Z2456,Z2456⟩,⟨Z3533,(R Z7093 u52 52),Z3533,Z3533⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1643,(R (R Z5256 u86 86) u100 100),Z1643,Z1643⟩,⟨Z2648,(R Z6745 u68 68),Z2648,Z2648⟩,⟨Z3756,(R Z7297 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4006 u12 12) u76 76),(R Z7527 u28 28),(R u1 Z43 1)⟩,⟨Z971,(R (R Z4883 u12 12) u76 76),Z971,Z971⟩,⟨Z1949,(R Z5434 u107 107),Z1949,Z1949⟩,⟨(R u57 Z3030 57),(R (R Z6858 u68 68) u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4218 u86 86) u107 107),(R Z7705 u99 99),(R u71 Z332 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),Z5005,(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,⟨Z2250,(R (R Z5674 u100 100) u107 107),Z2250,Z2250⟩,⟨Z3376,Z6967,Z3376,Z3376⟩⟩,⟨⟨Z632,(R Z4594 u107 107),(R Z7851 u52 52),Z632⟩,⟨(R Z1498 u125 125),(R (R Z5158 u84 84) u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2499,(R Z6213 u104 104),Z2499,Z2499⟩,⟨Z3593,(R Z7158 u104 104),Z3593,Z3593⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4784 u12 12) u76 76) u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1672 1),(R Z5292 u86 86),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u117 Z2746 117),(R (R Z6769 u28 28) u68 68),(R u117 Z2746 117),(R u117 Z2746 117)⟩,⟨Z3826,(R Z7333 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4042 u12 12) u76 76),(R Z7568 u28 28),Z160⟩,⟨Z1079,(R Z4913 u84 84),Z1079,Z1079⟩,⟨(R u7 Z1996 7),Z5481,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3115,(R Z6878 u68 68),Z3115,Z3115⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R Z4283 u90 90),(R Z7738 u28 28),(R (R Z386 u68 68) u104 104)⟩,⟨Z1341,(R (R (R Z5061 u84 84) u86 86) u100 100),Z1341,Z1341⟩,⟨Z2336,Z5727,Z2336,Z2336⟩,⟨Z3430,(R Z6997 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z665,Z4667,Z665,Z665⟩,⟨Z1571,(R (R Z5202 u86 86) u90 90),Z1571,Z1571⟩,⟨(R u121 Z2547 121),(R (R Z6633 u99 99) u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3644,Z7211,Z3644,Z3644⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4805 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u106 Z1746 106),(R (R Z5328 u90 90) u100 100),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u62 Z2789 62),(R Z6789 u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3866,(R Z7382 u99 99),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3923,Z7464,(R u1 Z15 1)⟩,⟨Z873,(R (R Z4833 u12 12) u76 76),Z873,Z873⟩,⟨Z1827,(R Z5365 u90 90),Z1827,Z1827⟩,⟨(R u56 (R Z2901 u52 52) 56),(R (R Z6813 u68 68) u104 104),(R u56 (R Z2901 u52 52) 56),(R u56 (R Z2901 u52 52) 56)⟩⟩,⟨⟨Z284,(R (R Z4123 u84 84) u86 86),(R Z7612 u99 99),Z284⟩,⟨(R u7 Z1148 7),(R Z4941 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2099 57),(R (R Z5558 u107 107) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3231,(R Z6899 u52 52),Z3231,Z3231⟩⟩,⟨⟨Z457,(R Z4419 u127 127),(R Z7779 u99 99),Z457⟩,⟨Z1389,(R (R Z5090 u84 84) u100 100),Z1389,Z1389⟩,⟨Z2423,Z5823,Z2423,Z2423⟩,⟨Z3509,Z7062,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4750 u12 12) u76 76) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5234 u86 86) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R Z6732 u68 68),Z2613,Z2613⟩,⟨Z3716,(R Z7267 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z3988 u12 12) u76 76) u90 90),Z7503,(R u65 Z31 65)⟩,⟨Z928,(R (R (R Z4858 u12 12) u76 76) u127 127),Z928,Z928⟩,⟨(R u117 Z1914 117),(R Z5403 u90 90),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2962 121),(R (R Z6840 u28 28) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4183 u84 84),(R (R Z7647 u28 28) u104 104),(R u71 Z319 71)⟩,⟨(R u56 Z1189 56),Z4973,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2196,Z5625,Z2196,Z2196⟩,⟨Z3335,Z6933,Z3335,Z3335⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4507 u100 100),(R (R Z7823 u99 99) u104 104),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1471 u30 30),(R (R Z5126 u84 84) u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2465,(R (R Z6001 u68 68) u99 99),Z2465,Z2465⟩,⟨Z3547,Z7112,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4769 u12 12) u76 76) u86 86),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1650,(R Z5261 u86 86),Z1650,Z1650⟩,⟨Z2661,(R Z6751 u68 68),Z2661,Z2661⟩,⟨Z3762,Z7308,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4016 u12 12) u76 76) u107 107),(R Z7537 u52 52),(R u65 Z68 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z4889 u12 12) u76 76),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1969,(R Z5447 u100 100),Z1969,Z1969⟩,⟨(R u121 Z3046 121),(R (R (R Z6864 u68 68) u99 99) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4231 u86 86),(R Z7714 u99 99),(R u7 Z336 7)⟩,⟨(R u57 Z1245 57),(R Z5023 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u106 Z2280 106),(R Z5680 u100 100),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3385,Z6973,Z3385,Z3385⟩⟩,⟨⟨Z646,(R Z4615 u107 107),Z646,Z646⟩,⟨(R u126 Z1542 126),(R (R Z5171 u84 84) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2504 u104 104) u110 110),Z6305,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3611,Z7174,Z3611,Z3611⟩⟩,⟨⟨(R Z784 u12 12),(R (R (R Z4788 u12 12) u76 76) u90 90),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u65 Z1694 65),(R Z5301 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2758 117),(R Z6773 u68 68),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3830,Z7347,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4055 u86 86),Z7584,(R Z166 u12 12)⟩,⟨Z1095,(R (R Z4920 u84 84) u127 127),Z1095,Z1095⟩,⟨(R u71 Z2023 71),Z5488,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3119 u122 122),(R (R Z6883 u52 52) u68 68),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4311 u90 90) u127 127),(R Z7744 u28 28),(R u1 Z395 1)⟩,⟨(R Z1363 u28 28),(R (R Z5066 u84 84) u86 86),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5738,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3446,(R Z7009 u99 99),Z3446,Z3446⟩⟩,⟨⟨Z679,Z4687,Z679,Z679⟩,⟨Z1579,(R Z5209 u86 86),Z1579,Z1579⟩,⟨Z2560,(R Z6677 u104 104),Z2560,Z2560⟩,⟨Z3651,(R Z7220 u99 99),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4813 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 Z1758 106),(R (R Z5339 u90 90) u127 127),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6794 u68 68),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,⟨Z3875,Z7396,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3971 u127 127),(R (R Z7472 u52 52) u99 99),(R u65 Z19 65)⟩,⟨Z882,(R (R (R (R Z4840 u12 12) u76 76) u100 100) u107 107),Z882,Z882⟩,⟨Z1836,(R (R Z5372 u90 90) u127 127),Z1836,Z1836⟩,⟨(R u57 Z2939 57),(R (R Z6819 u28 28) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z295,(R Z4135 u84 84),(R (R Z7616 u52 52) u99 99),Z295⟩,⟨(R u71 Z1163 71),(R Z4947 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),Z5566,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3235 u64 64),(R Z6912 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4435 u107 107),Z7791,(R u106 Z473 106)⟩,⟨Z1393,(R (R Z5101 u84 84) u127 127),Z1393,Z1393⟩,⟨Z2431,(R Z5837 u127 127),Z2431,Z2431⟩,⟨Z3519,Z7069,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1634,(R Z5241 u86 86),Z1634,Z1634⟩,⟨(R Z2634 u52 52),(R Z6737 u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3733,(R (R Z7276 u52 52) u99 99),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3995 u12 12) u76 76),(R Z7512 u28 28),Z35⟩,⟨Z943,(R (R (R Z4871 u12 12) u76 76) u107 107),Z943,Z943⟩,⟨Z1928,(R (R Z5417 u90 90) u127 127),Z1928,Z1928⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6844 u28 28) u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4192 u86 86) u90 90),(R (R Z7690 u28 28) u99 99),(R u71 Z324 71)⟩,⟨(R u56 Z1198 56),Z4984,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2207,(R (R Z5654 u100 100) u107 107),Z2207,Z2207⟩,⟨Z3352,Z6942,Z3352,Z3352⟩⟩,⟨⟨Z620,Z4524,(R (R Z7828 u52 52) u99 99),Z620⟩,⟨Z1481,(R (R Z5136 u84 84) u100 100),Z1481,Z1481⟩,⟨(R Z2475 u64 64),(R Z6015 u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3566,(R (R Z7132 u28 28) u104 104),Z3566,Z3566⟩⟩,⟨⟨Z754,(R (R (R Z4773 u12 12) u76 76) u86 86),Z754,Z754⟩,⟨Z1655,(R (R Z5277 u86 86) u107 107),Z1655,Z1655⟩,⟨(R Z2665 u99 99),(R (R Z6757 u68 68) u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3778,Z7320,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4020 u12 12) u76 76),(R Z7548 u99 99),(R Z87 u68 68)⟩,⟨(R Z1046 u53 53),(R (R (R Z4897 u12 12) u76 76) u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R Z1976 u104 104) u110 110),Z5456,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3071,(R (R Z6868 u68 68) u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z340 7),(R Z4256 u90 90),Z7727,(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),Z5036,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2310,(R Z5687 u100 100),Z2310,Z2310⟩,⟨Z3412,Z6979,Z3412,Z3412⟩⟩,⟨⟨Z651,Z4624,Z651,Z651⟩,⟨Z1555,(R Z5181 u84 84),Z1555,Z1555⟩,⟨(R u57 Z2515 57),(R Z6409 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3616,Z7182,Z3616,Z3616⟩⟩,⟨⟨Z798,(R (R (R Z4793 u12 12) u76 76) u90 90),Z798,Z798⟩,⟨Z1712,(R (R Z5315 u90 90) u100 100),Z1712,Z1712⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6779 u68 68),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,⟨Z3854,(R (R Z7355 u28 28) u99 99),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4071,(R (R Z7590 u28 28) u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1100 u30 30),(R Z4924 u86 86),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2041,(R Z5498 u127 127),Z2041,Z2041⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6887,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4340,(R (R (R Z7749 u28 28) u99 99) u104 104),(R u65 Z415 65)⟩,⟨Z1372,(R (R Z5073 u84 84) u90 90),Z1372,Z1372⟩,⟨(R u62 Z2358 62),(R Z5794 u107 107),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3458,(R Z7025 u52 52),Z3458,Z3458⟩⟩,⟨⟨Z684,(R (R (R Z4734 u12 12) u76 76) u86 86),Z684,Z684⟩,⟨Z1585,(R Z5215 u86 86),Z1585,Z1585⟩,⟨Z2585,(R Z6717 u68 68),Z2585,Z2585⟩,⟨Z3663,(R Z7241 u99 99),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4818 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1771,(R Z5344 u90 90),Z1771,Z1771⟩,⟨(R u56 Z2832 56),(R Z6798 u68 68),(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3879,(R Z7416 u99 99),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3978 u12 12) u76 76) u84 84),(R Z7486 u52 52),(R u65 Z23 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z4844 u12 12) u76 76) u100 100),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z1893,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1893,Z1893⟩,⟨(R u57 Z2945 57),(R (R Z6829 u28 28) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4147 u84 84),(R Z7628 u52 52),(R u7 Z302 7)⟩,⟨(R u71 Z1171 71),Z4955,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u106 Z2171 106),(R (R Z5589 u100 100) u107 107),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6920,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z506,Z4447,(R Z7799 u99 99),Z506⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5106 u84 84) u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2451 u127 127),(R Z5852 u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3527,Z7078,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1639,(R (R (R Z5249 u86 86) u100 100) u107 107),Z1639,Z1639⟩,⟨Z2640,(R (R Z6741 u68 68) u99 99),Z2640,Z2640⟩,⟨Z3741,(R Z7288 u52 52),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4001 u12 12) u76 76) u100 100),Z7519,(R u1 Z39 1)⟩,⟨(R Z966 u84 84),(R (R Z4877 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1939,Z5423,Z1939,Z1939⟩,⟨(R u57 Z3020 57),(R (R Z6851 u68 68) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4203 u86 86),(R (R Z7695 u28 28) u52 52),(R u71 Z328 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R Z4993 u100 100) u107 107),(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,⟨Z2212,(R Z5658 u100 100),Z2212,Z2212⟩,⟨Z3359,(R Z6954 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z626,Z4531,(R (R Z7844 u52 52) u104 104),Z626⟩,⟨Z1490,(R Z5141 u84 84),Z1490,Z1490⟩,⟨(R Z2480 u64 64),Z6031,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3575,(R Z7152 u99 99),Z3575,Z3575⟩⟩,⟨⟨Z772,(R (R (R Z4778 u12 12) u76 76) u86 86),Z772,Z772⟩,⟨Z1659,(R Z5285 u86 86),Z1659,Z1659⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R Z6762 u52 52) u68 68),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3787,(R Z7327 u104 104),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4030 u12 12) u76 76),(R Z7558 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1064 117),(R Z4906 u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1986 7),(R Z5463 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z6874 u68 68) u104 104),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4267 u90 90) u100 100),(R (R Z7734 u28 28) u99 99),(R u7 Z344 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5057 u84 84) u86 86) u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2320,(R (R Z5697 u100 100) u127 127),Z2320,Z2320⟩,⟨Z3424,(R Z6987 u104 104),Z3424,Z3424⟩⟩,⟨⟨Z656,Z4644,Z656,Z656⟩,⟨Z1563,(R (R Z5197 u86 86) u90 90),Z1563,Z1563⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6551 u28 28) u104 104),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3620,Z7202,Z3620,Z3620⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4799 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1734 u42 42),(R Z5320 u90 90),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2772,(R Z6785 u68 68),Z2772,Z2772⟩,⟨Z3861,(R Z7377 u99 99),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4095,(R Z7594 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),(R Z4930 u86 86),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2047 56),(R (R Z5523 u100 100) u107 107),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 Z3182 62),(R Z6891 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4347,(R (R Z7754 u28 28) u104 104),(R u65 Z424 65)⟩,⟨Z1377,(R (R Z5077 u84 84) u90 90),Z1377,Z1377⟩,⟨Z2401,(R Z5800 u107 107),Z2401,Z2401⟩,⟨Z3472,Z7037,Z3472,Z3472⟩⟩,⟨⟨Z692,(R (R Z4738 u12 12) u76 76),Z692,Z692⟩,⟨(R Z1601 u127 127),(R Z5222 u86 86),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2598,(R Z6722 u68 68),Z2598,Z2598⟩,⟨Z3674,(R (R Z7250 u28 28) u99 99),Z3674,Z3674⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4824 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,(R (R Z5352 u90 90) u100 100),Z1788,Z1788⟩,⟨(R u117 Z2863 117),(R Z6803 u68 68),(R u117 Z2863 117),(R u117 Z2863 117)⟩,⟨Z3883,(R Z7424 u28 28),Z3883,Z3883⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32640 ok32640)
