import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s29244 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15704342539) (lf 972886377069412422) (lf 90117)) (node (lf 88858040197222780681601030) (lf 125355869110316) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698569875) (lf 8486511196778003169364) (lf 14698569875) (lf 14698569875)) (node (lf 3318163) (lf 972870983906312200) (lf 3318163) (lf 3318163))) (node (node (lf 1155085) (lf 1144037459715145824) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 16643981370) (lf 12819226791) (lf 12819226791)) (node (lf 14698504347) (lf 666609718919331852) (lf 14698504347) (lf 14698504347)) (node (lf 3391789) (lf 765688907835981836) (lf 3391789) (lf 3391789))) (node (node (lf 116558702747794) (lf 116554004594712) (lf 116558702747794) (lf 116558702747794)) (node (lf 140200686117047) (lf 7822284278442500816950) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892455) (lf 1130507970812559392) (lf 1892455) (lf 1892455)) (node (lf 3506533) (lf 7231862349700968775702) (lf 3506533) (lf 3506533))) (node (node (lf 6936696433977169445004) (lf 8412697168098940895260) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 44535120453701) (lf 1144042956669141050) (lf 44535120453701) (lf 44535120453701)) (node (lf 9224480056518695862450) (lf 108859503542342) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 123154631229464) (lf 101166076264484) (lf 123154631229464) (lf 123154631229464)))) (node (node (node (lf 1335431) (lf 9060286522) (lf 1335431) (lf 1335431)) (node (lf 162730472669192) (lf 8265006130714777223212) (lf 162730472669192) (lf 162730472669192)) (node (lf 9003002018649834406084) (lf 8634112174264247173210) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326221) (lf 108857020432392) (lf 3326221) (lf 3326221))) (node (node (lf 647215) (lf 1144000075715018776) (lf 647215) (lf 647215)) (node (lf 65424633159703) (lf 15301640264) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101305045) (lf 1130514566540247052) (lf 15101305045) (lf 15101305045)) (node (lf 3375425) (lf 675621313334919188) (lf 3375425) (lf 3375425))) (node (node (lf 18143619768341) (lf 1008892084880736284) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691389089) (lf 9371900852629469298742) (lf 106115691389089) (lf 106115691389089)) (node (lf 2040039) (lf 134702523793446) (lf 2040039) (lf 2040039)) (node (lf 3391859) (lf 7969876227838769135638) (lf 3391859) (lf 3391859))) (node (node (lf 53330676293657) (lf 1116987273641295912) (lf 53330676293657) (lf 53330676293657)) (node (lf 6107521091) (lf 8486484164185122619456) (lf 6107521091) (lf 6107521091)) (node (lf 7986798647) (lf 972854491231649800) (lf 7986798647) (lf 7986798647)) (node (lf 1008892087498440732) (lf 882806693175001126) (lf 1008892087498440732) (lf 1008892087498440732)))) (node (node (node (lf 2483200005) (lf 123154631229512) (lf 2483200005) (lf 2483200005)) (node (lf 1053937981793255562) (lf 8634058105779951190060) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 53332287348809) (lf 134704670924888) (lf 53332287348809) (lf 53332287348809)) (node (lf 3424537) (lf 7305577262904345001996) (lf 3424537) (lf 3424537))) (node (node (lf 2214731785) (lf 12885426200) (lf 2214731785) (lf 2214731785)) (node (lf 7010591510958326464662) (lf 15435874390) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401323098144) (lf 1130488178931875862) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3195211) (lf 720657309608706068) (lf 3195211) (lf 3195211))) (node (node (lf 50031738724379) (lf 128653330300956) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161600707) (lf 1116998268757737530) (lf 14161600707) (lf 14161600707)) (node (lf 893029) (lf 1103490771766001706) (lf 893029) (lf 893029)) (node (lf 3441021) (lf 7969759136447480545306) (lf 3441021) (lf 3441021))) (node (node (lf 2885984291) (lf 864791188308672552) (lf 2885984291) (lf 2885984291)) (node (lf 6241787917) (lf 1144030862041055304) (lf 6241787917) (lf 6241787917)) (node (lf 16711884985) (lf 101165136265224) (lf 16711884985) (lf 16711884985)) (node (lf 128651921014824) (lf 7969885246033140170794) (lf 128651921014824) (lf 128651921014824)))) (node (node (node (lf 22541666230281) (lf 126453166162006) (lf 22541666230281) (lf 22541666230281)) (node (lf 11611185293) (lf 119858981978166) (lf 11611185293) (lf 11611185293)) (node (lf 136904298930389) (lf 138001460477960) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162407) (lf 7969687071156861091852) (lf 3162407) (lf 3162407))) (node (node (lf 12013707411) (lf 116553870163992) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957843482) (lf 128658162139236) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15772475619) (lf 1130493676758532122) (lf 15772475619) (lf 15772475619)) (node (lf 3490135) (lf 101165002522644) (lf 3490135) (lf 3490135))) (node (node (lf 18143888187405) (lf 9371810766343270563868) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026937276495052932) (lf 1117009263874179130) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 679987) (lf 16845832272) (lf 679987) (lf 679987)) (node (lf 126452897726475) (lf 101165807829024) (lf 126452897726475) (lf 126452897726475))) (node (node (lf 8338730055520019054755) (lf 1144030862041055272) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436465225) (lf 1053967664244621384) (lf 5436465225) (lf 5436465225)) (node (lf 2007229) (lf 909815090625380360) (lf 2007229) (lf 2007229)) (node (lf 1138746) (lf 111063023337546) (lf 1138746) (lf 1138746))))) (node (node (node (node (lf 155659) (lf 17046757502) (lf 155659) (lf 155659)) (node (lf 88859811120685952352403462) (lf 139649520484396) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 102762974726248130400632900) (lf 9150621005030519259220) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3547567) (lf 111063023042568) (lf 3547567) (lf 3547567))) (node (node (lf 95118293082253) (lf 1117021359777448042) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417361) (lf 12885606464) (lf 1417361) (lf 1417361)) (node (lf 6241869909) (lf 1103472078054785036) (lf 6241869909) (lf 6241869909)) (node (lf 3408183) (lf 909828289194442764) (lf 3408183) (lf 3408183))) (node (node (lf 47830433718291) (lf 123151745466392) (lf 47830433718291) (lf 47830433718291)) (node (lf 139650863194294) (lf 9150449851752004452406) (lf 139650863194294) (lf 139650863194294)) (node (lf 61029808136231) (lf 1130522264463933472) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457383) (lf 828753600967917590) (lf 3457383) (lf 3457383))) (node (node (lf 8117414155484147122316) (lf 8634085118581622439964) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535120453641) (lf 981890277923422272) (lf 44535120453641) (lf 44535120453641)) (node (lf 2040053) (lf 134703462858822) (lf 2040053) (lf 2040053)) (node (lf 136348502523928) (lf 7969849213937586257956) (lf 136348502523928) (lf 136348502523928)))) (node (node (node (lf 1597579) (lf 126453166161978) (lf 1597579) (lf 1597579)) (node (lf 58827831877675) (lf 94563771940908) (lf 58827831877675) (lf 58827831877675)) (node (lf 9003002018649834291348) (lf 9372063002007264231514) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260687) (lf 972888576092618760) (lf 3260687) (lf 3260687))) (node (node (lf 1433745) (lf 5771690008) (lf 1433745) (lf 1433745)) (node (lf 105015777091763) (lf 17046683720) (lf 105015777091763) (lf 105015777091763)) (node (lf 17114603739) (lf 137998105427980) (lf 17114603739) (lf 17114603739)) (node (lf 3522881) (lf 6272586620770541846548) (lf 3522881) (lf 3522881))) (node (node (lf 48930482233367) (lf 94568469331996) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953559201) (lf 1116992771199778870) (lf 12953559201) (lf 12953559201)) (node (lf 61030076604459) (lf 1103489671985922086) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375481) (lf 6051252716781923729434) (lf 3375481) (lf 3375481))) (node (node (lf 87046201075363972919787536) (lf 12885426216) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 129207314768067) (lf 8634112159970596012096) (lf 129207314768067) (lf 129207314768067)) (node (lf 16712130743) (lf 738671705165299720) (lf 16712130743) (lf 16712130743)) (node (lf 1116978477548142599) (lf 972878685722574886) (lf 1116978477548142599) (lf 1116978477548142599)))) (node (node (node (lf 13221601413) (lf 116557561380948) (lf 13221601413) (lf 13221601413)) (node (lf 59926403915789) (lf 8634103141776224976940) (lf 59926403915789) (lf 59926403915789)) (node (lf 48934106505241) (lf 81372115009544) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244315) (lf 666609718046916620) (lf 3244315) (lf 3244315))) (node (node (lf 1187981) (lf 14630469656) (lf 1187981) (lf 1187981)) (node (lf 9076653869361651826838) (lf 123159932829786) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305049) (lf 134702523662358) (lf 15101305049) (lf 15101305049)) (node (lf 3539277) (lf 738671708118220820) (lf 3539277) (lf 3539277))) (node (node (lf 85232590957989897477251082) (lf 819740898920677404) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8338874188302428700867) (lf 123151745351738) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69826438291535) (lf 1103500667370799146) (lf 69826438291535) (lf 69826438291535)) (node (lf 3359103) (lf 891797393983979546) (lf 3359103) (lf 3359103))) (node (node (lf 6644097059) (lf 128649974464552) (lf 6644097059) (lf 6644097059)) (node (lf 12249124504285399777292) (lf 126450683002952) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 1007723) (lf 82468740972552) (lf 1007723) (lf 1007723)) (node (lf 94567328710700) (lf 104465953325118) (lf 94567328710700) (lf 94567328710700)))) (node (node (node (lf 79791760533807327459983364) (lf 139647305891926) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 128655075131446) (lf 1433647) (lf 1433647)) (node (lf 16644776148) (lf 134703462531080) (lf 16644776148) (lf 16644776148)) (node (lf 3309863) (lf 828750301761896460) (lf 3309863) (lf 3309863))) (node (node (lf 14161207443) (lf 105557948629016) (lf 14161207443) (lf 14161207443)) (node (lf 12684992669) (lf 136354877866086) (lf 12684992669) (lf 12684992669)) (node (lf 15772442787) (lf 134702523695130) (lf 15772442787) (lf 15772442787)) (node (lf 3473755) (lf 891794095449096212) (lf 3473755) (lf 3473755))) (node (node (lf 103914654638235) (lf 1008892084880998428) (lf 103914654638235) (lf 103914654638235)) (node (lf 47834058006599) (lf 139646433148986) (lf 47834058006599) (lf 47834058006599)) (node (lf 2007267) (lf 1130512370872401982) (lf 2007267) (lf 2007267)) (node (lf 94567060045848) (lf 882793493264105504) (lf 94567060045848) (lf 94567060045848))) (node (node (lf 10773096719422698307588) (lf 1117015860944044072) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 53331750363153) (lf 1144040757645852744) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826975227967) (lf 101166075904008) (lf 69826975227967) (lf 69826975227967)) (node (lf 14228217940) (lf 7305793463174249873470) (lf 14228217940) (lf 14228217940))))) (node (node (node (node (lf 548899) (lf 100064618528822) (lf 548899) (lf 548899)) (node (lf 1035923583015338118) (lf 94563771826220) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119311307530389) (lf 1117015860944044118) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227913) (lf 891817184522125320) (lf 3227913) (lf 3227913))) (node (node (lf 774698310208405636) (lf 819740897712504856) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3959873587) (lf 126456722931776) (lf 3959873587) (lf 3959873587)) (node (lf 794717) (lf 1130496974353940492) (lf 794717) (lf 794717)) (node (lf 3391803) (lf 882782498147827724) (lf 3391803) (lf 3391803))) (node (node (lf 47830836371475) (lf 1144040757645852696) (lf 47830836371475) (lf 47830836371475)) (node (lf 1581121) (lf 1026920777310076982) (lf 1581121) (lf 1581121)) (node (lf 15504007367) (lf 1103490771363348516) (lf 15504007367) (lf 15504007367)) (node (lf 3457387) (lf 855785094336987158) (lf 3457387) (lf 3457387))) (node (node (lf 4228128799) (lf 9371981903129110954012) (lf 4228128799) (lf 4228128799)) (node (lf 48933166948361) (lf 1144019866924679232) (lf 48933166948361) (lf 48933166948361)) (node (lf 8523817079) (lf 16442572880) (lf 8523817079) (lf 8523817079)) (node (lf 10470121500) (lf 7969885242734605287460) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 7158066364012550996100) (lf 105562176553024) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532267570048622602) (lf 1144008871808401452) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12618104419557713788998) (lf 9372063005305799114848) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3195157) (lf 5682263784414951669772) (lf 3195157) (lf 3195157))) (node (node (lf 1433735) (lf 94561892663320) (lf 1433735) (lf 1433735)) (node (lf 101717107859607) (lf 125358553464916) (lf 101717107859607) (lf 101717107859607)) (node (lf 17047486682) (lf 1130493676355878932) (lf 17047486682) (lf 17047486682)) (node (lf 3227975) (lf 693635711844433940) (lf 3227975) (lf 3227975))) (node (node (lf 48929945329673) (lf 105563585773596) (lf 48929945329673) (lf 48929945329673)) (node (lf 5033746499) (lf 9371981917422762115126) (lf 5033746499) (lf 5033746499)) (node (lf 129207851638955) (lf 134701315129382) (lf 129207851638955) (lf 129207851638955)) (node (lf 3473785) (lf 7010483408616565243930) (lf 3473785) (lf 3473785))) (node (node (lf 123708011454621) (lf 14630469672) (lf 123708011454621) (lf 123708011454621)) (node (lf 8634058124478159274122) (lf 9372062987713613070400) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1144050661371723958) (lf 882786895388639240) (lf 1144050661371723958) (lf 1144050661371723958)) (node (lf 1138728) (lf 7969876236634862157862) (lf 1138728) (lf 1138728)))) (node (node (node (lf 1105927) (lf 1035944471588290644) (lf 1105927) (lf 1105927)) (node (lf 1351139264859242508) (lf 9150638997438796218412) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 53332287332377) (lf 137999044263944) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178785) (lf 675616915288408076) (lf 3178785) (lf 3178785))) (node (node (lf 1812111379) (lf 15704342552) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261814) (lf 136354072559706) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709823844512) (lf 1103489670912180246) (lf 123709823844512) (lf 123709823844512)) (node (lf 3375445) (lf 747678907372978196) (lf 3375445) (lf 3375445))) (node (node (lf 981870491076804746) (lf 85766739279900) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 6778593349) (lf 136347495497786) (lf 6778593349) (lf 6778593349)) (node (lf 1007735) (lf 138001461477438) (lf 1007735) (lf 1007735)) (node (lf 3473791) (lf 7305649331493499338784) (lf 3473791) (lf 3473791))) (node (node (lf 11476967587) (lf 116553870278696) (lf 11476967587) (lf 11476967587)) (node (lf 5436465223) (lf 1026940568519524424) (lf 5436465223) (lf 5436465223)) (node (lf 2056427) (lf 101165404733448) (lf 2056427) (lf 2056427)) (node (lf 1026915282369413164) (lf 909834889216999492) (lf 1026915282369413164) (lf 1026915282369413164)))) (node (node (node (lf 106507) (lf 1144034161448697946) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 589882) (lf 4228243495) (lf 4228243495)) (node (lf 51133398212635) (lf 138002265882632) (lf 51133398212635) (lf 51133398212635)) (node (lf 3424553) (lf 7969714092754625363980) (lf 3424553) (lf 3424553))) (node (node (lf 46731190542357) (lf 1116998268757737496) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738356244527) (lf 139654620758136) (lf 35738356244527) (lf 35738356244527)) (node (lf 13134604257418382426148) (lf 1130514567479771162) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3408225) (lf 5903651740395191353366) (lf 3408225) (lf 3408225))) (node (node (lf 121506572230797) (lf 8265096193911231774748) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217785703672605851654) (lf 1035951066443415610) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023635) (lf 138001460871230) (lf 2023635) (lf 2023635)) (node (lf 100064618266648) (lf 6272640672762163413028) (lf 100064618266648) (lf 100064618266648))) (node (node (lf 94569074278532) (lf 100067101294636) (lf 94569074278532) (lf 94569074278532)) (node (lf 6107603027) (lf 981901273039814740) (lf 6107603027) (lf 6107603027)) (node (lf 17114783935) (lf 972867685371379720) (lf 17114783935) (lf 17114783935)) (node (lf 14630838362) (lf 891820483728162884) (lf 14630838362) (lf 14630838362))))) (node (node (node (node (lf 1204357) (lf 1026920779927552054) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 1144008871808286764) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510599237829) (lf 1117021358502264918) (lf 121510599237829) (lf 121510599237829)) (node (lf 3178765) (lf 891820483057057800) (lf 3178765) (lf 3178765))) (node (node (lf 385041) (lf 981870486713761816) (lf 385041) (lf 385041)) (node (lf 1499191) (lf 14227767368) (lf 1499191) (lf 1499191)) (node (lf 761885) (lf 1103489670241091596) (lf 761885) (lf 761885)) (node (lf 3211583) (lf 5682272796012252938260) (lf 3211583) (lf 3211583))) (node (node (lf 100065692762246) (lf 864776894657396764) (lf 100065692762246) (lf 100065692762246)) (node (lf 21475368992) (lf 1144014369366540342) (lf 21475368992) (lf 21475368992)) (node (lf 15503777959) (lf 1103500666968145956) (lf 15503777959) (lf 15503777959)) (node (lf 3309935) (lf 972878684648833046) (lf 3309935) (lf 3309935))) (node (node (lf 1318945) (lf 11543085096) (lf 1318945) (lf 1318945)) (node (lf 12101460473106039095304) (lf 9371900858127027437632) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 8523800679) (lf 693631310173929480) (lf 8523800679) (lf 8523800679)) (node (lf 85771235688476) (lf 828755801064947750) (lf 85771235688476) (lf 85771235688476)))) (node (node (node (lf 2483101701) (lf 116557561364552) (lf 2483101701) (lf 2483101701)) (node (lf 783720904639398026) (lf 9150539918246993887276) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 53332287348821) (lf 9372063010803357253738) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211543) (lf 6272559594774731063308) (lf 3211543) (lf 3211543))) (node (node (lf 1187857) (lf 1035922479140667416) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 139652204838996) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843297) (lf 81371712847892) (lf 1843297) (lf 1843297)) (node (lf 3408201) (lf 6272613642368306118676) (lf 3408201) (lf 3408201))) (node (node (lf 10330573015638421454856) (lf 119857237147676) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 13624713411) (lf 954868679756480570) (lf 13624713411) (lf 13624713411)) (node (lf 1126029114627145898) (lf 134702523826218) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3219847) (lf 828752501724708890) (lf 3219847) (lf 3219847))) (node (node (lf 1008911880453062800) (lf 15704342568) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5033730061) (lf 1026937269984591944) (lf 5033730061) (lf 5033730061)) (node (lf 1693419988264583256) (lf 972858889278226440) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 9060401192) (lf 855785095679164458) (lf 9060401192) (lf 9060401192)))) (node (node (node (lf 581639) (lf 123154362794070) (lf 581639) (lf 581639)) (node (lf 103915460059301) (lf 105565330604086) (lf 103915460059301) (lf 103915460059301)) (node (lf 66526963769417) (lf 137999849668616) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293473) (lf 828747003226963980) (lf 3293473) (lf 3293473))) (node (node (lf 3422740499) (lf 864791188308672536) (lf 3422740499) (lf 3422740499)) (node (lf 16644571321) (lf 128657893703776) (lf 16644571321) (lf 16644571321)) (node (lf 7181492323) (lf 1130522263792844822) (lf 7181492323) (lf 7181492323)) (node (lf 3490133) (lf 7969759133148945661972) (lf 3490133) (lf 3490133))) (node (node (lf 1286173) (lf 864776896133988380) (lf 1286173) (lf 1286173)) (node (lf 125908377182341) (lf 1008922871206674490) (lf 125908377182341) (lf 125908377182341)) (node (lf 1007715) (lf 108864000188486) (lf 1007715) (lf 1007715)) (node (lf 9060024331) (lf 7969741125347505913888) (lf 9060024331) (lf 9060024331))) (node (node (lf 12013854883) (lf 136347495497768) (lf 12013854883) (lf 12013854883)) (node (lf 7449731143) (lf 1053965465221333064) (lf 7449731143) (lf 7449731143)) (node (lf 1711434936395595868) (lf 972862187813158920) (lf 1711434936395595868) (lf 1711434936395595868)) (node (lf 1144008872681259052) (lf 108863999836230) (lf 1144008872681259052) (lf 1144008872681259052)))) (node (node (node (lf 1155211) (lf 1053965467167572064) (lf 1155211) (lf 1155211)) (node (lf 1433767) (lf 15033172026) (lf 1433767) (lf 1433767)) (node (lf 14832853195) (lf 138003205521416) (lf 14832853195) (lf 14832853195)) (node (lf 3244331) (lf 7305658327697637818380) (lf 3244331) (lf 3244331))) (node (node (lf 117108525670547) (lf 123151745351704) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638576148511) (lf 1035927976698921014) (lf 34638576148511) (lf 34638576148511)) (node (lf 15369789637) (lf 1130496975696117792) (lf 15369789637) (lf 15369789637)) (node (lf 3375461) (lf 7305631311597431685142) (lf 3375461) (lf 3375461))) (node (node (lf 103914654638221) (lf 9371900838335818137628) (lf 103914654638221) (lf 103914654638221)) (node (lf 1035941177349128326) (lf 1053968763756265530) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056371) (lf 1103500669115629636) (lf 2056371) (lf 2056371)) (node (lf 9060401176) (lf 855785095276511268) (lf 9060401176) (lf 9060401176))) (node (node (lf 125355869642884) (lf 116559775957036) (lf 125355869642884) (lf 125355869642884)) (node (lf 14698586323) (lf 8265123246295321624660) (lf 14698586323) (lf 14698586323)) (node (lf 3195139) (lf 891803990382395400) (lf 3195139) (lf 3195139)) (node (lf 15301959780) (lf 7969903274725300846660) (lf 15301959780) (lf 15301959780)))))) (node (node (node (node (node (lf 155653) (lf 15704612970) (lf 108859033780294) (lf 155653)) (node (lf 88859811084653856798556166) (lf 126455380754476) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981901281160872082) (lf 9150593983432754987092) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3350935) (lf 104465953177608) (lf 3350935) (lf 3350935))) (node (node (lf 24740957921293) (lf 1053967666459263076) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433773) (lf 17046683706) (lf 1433773) (lf 1433773)) (node (lf 9224362949183415074970) (lf 1130484879725854732) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3457325) (lf 855785093665898508) (lf 3457325) (lf 3457325))) (node (node (lf 116558232961156) (lf 1008922871206674456) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200686117039) (lf 864791189785149494) (lf 140200686117039) (lf 140200686117039)) (node (lf 61029808365639) (lf 1103490771094913056) (lf 61029808365639) (lf 61029808365639)) (node (lf 3539301) (lf 7453223278585886048278) (lf 3539301) (lf 3539301))) (node (node (lf 8117288054694580748428) (lf 9150566931048665137180) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 48933166964805) (lf 1144050653250650170) (lf 48933166964805) (lf 48933166964805)) (node (lf 991349) (lf 134703462613062) (lf 991349) (lf 991349)) (node (lf 125353386082328) (lf 972878685588357156) (lf 125353386082328) (lf 125353386082328)))) (node (node (node (lf 1597575) (lf 119856096297018) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 8486367059599694495788) (lf 1400875) (lf 1400875)) (node (lf 9003002018649834406036) (lf 9371981937213971415130) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3162383) (lf 972886377069330440) (lf 3162383) (lf 3162383))) (node (node (lf 81605370723245044590002182) (lf 327704) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512784544503578662) (lf 15435874376) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101304989) (lf 76973666336780) (lf 15101304989) (lf 15101304989)) (node (lf 3408193) (lf 7969669061156398088212) (lf 3408193) (lf 3408193))) (node (node (lf 13745439023113) (lf 1053928081825529884) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575585) (lf 1008906378532274230) (lf 12953575585) (lf 12953575585)) (node (lf 2040037) (lf 101166210834470) (lf 2040037) (lf 2040037)) (node (lf 3424627) (lf 891795194960723990) (lf 3424627) (lf 3424627))) (node (node (lf 87045020344130017658339344) (lf 1144008871808172072) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 7181393995) (lf 8634085138372831739968) (lf 7181393995) (lf 7181393995)) (node (lf 7986667575) (lf 675621309442588680) (lf 7986667575) (lf 7986667575)) (node (lf 1008892087766876188) (lf 891813892429758502) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 4630683653) (lf 128652189450312) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 9150566939844758159404) (lf 1417261) (lf 1417261)) (node (lf 66526963769431) (lf 134699569741832) (lf 66526963769431) (lf 66526963769431)) (node (lf 3522841) (lf 7453151215494289850380) (lf 3522841) (lf 3522841))) (node (node (lf 5435957257) (lf 589848) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925158) (lf 15704342614) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585320401323032608) (lf 1130491477466808342) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3391821) (lf 7969714097152671875092) (lf 3391821) (lf 3391821))) (node (node (lf 50031738740763) (lf 136349911810076) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235342531) (lf 116553870278714) (lf 15235342531) (lf 15235342531)) (node (lf 7315693613) (lf 1130512369530224682) (lf 7315693613) (lf 7315693613)) (node (lf 3473789) (lf 891813891624452122) (lf 3473789) (lf 3473789))) (node (node (lf 3422855203) (lf 105557411708968) (lf 3422855203) (lf 3422855203)) (node (lf 7315529741) (lf 119852807929928) (lf 7315529741) (lf 7315529741)) (node (lf 1121531563521802424) (lf 882787994900283400) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 136348502523944) (lf 7969903260431649685546) (lf 136348502523944) (lf 136348502523944)))) (node (node (node (lf 40134926016521) (lf 128652189450326) (lf 40134926016521) (lf 40134926016521)) (node (lf 12684992653) (lf 123157516910646) (lf 12684992653) (lf 12684992653)) (node (lf 136354476007636) (lf 134703328296968) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211559) (lf 6051252709085342334988) (lf 3211559) (lf 3211559))) (node (node (lf 14161191059) (lf 126450682773528) (lf 14161191059) (lf 14161191059)) (node (lf 11585104749883086422042) (lf 136354743648356) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15504007363) (lf 1130494776270176282) (lf 15504007363) (lf 15504007363)) (node (lf 3359067) (lf 972878684514615316) (lf 3359067) (lf 3359067))) (node (node (lf 10478164982626875818004) (lf 954848888547246108) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1026937276495052932) (lf 1144030862041055290) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 111830139851395718072385586) (lf 134704671424600) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 85770966892568) (lf 972878685319921696) (lf 85770966892568) (lf 85770966892568))) (node (node (lf 1351717) (lf 136347495612456) (lf 1351717) (lf 1351717)) (node (lf 53331750412361) (lf 1117018059967332424) (lf 53331750412361) (lf 53331750412361)) (node (lf 1810621) (lf 87966299193352) (lf 1810621) (lf 1810621)) (node (lf 1105992) (lf 118759604551760) (lf 1105992) (lf 1105992))))) (node (node (node (node (lf 286731) (lf 100064886734902) (lf 286731) (lf 286731)) (node (lf 127005875298467) (lf 819749695013699628) (lf 127005875298467) (lf 127005875298467)) (node (lf 102762974726248130400632852) (lf 9150639019429028773972) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3383707) (lf 12348686344) (lf 3383707) (lf 3383707))) (node (node (lf 95118293049477) (lf 1144042957541720170) (lf 95118293049477) (lf 95118293049477)) (node (lf 1581201) (lf 119859653066816) (lf 1581201) (lf 1581201)) (node (lf 761947) (lf 1130493675819008012) (lf 761947) (lf 761947)) (node (lf 3424567) (lf 101164465651724) (lf 3424567) (lf 3424567))) (node (node (lf 30238650343447) (lf 136347495612440) (lf 30238650343447) (lf 30238650343447)) (node (lf 139650863194286) (lf 954863182198407222) (lf 139650863194286) (lf 139650863194286)) (node (lf 13208400242012121219142) (lf 134702523777060) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3359083) (lf 747680006884605974) (lf 3359083) (lf 3359083))) (node (node (lf 8117414157133615890572) (lf 9150593952646429409308) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 48933166964745) (lf 1008911876090298432) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007269) (lf 138001997742150) (lf 2007269) (lf 2007269)) (node (lf 139647037456408) (lf 7305793448880598712356) (lf 139647037456408) (lf 139647037456408)))) (node (node (node (lf 1335443) (lf 128649974464519) (lf 1335443) (lf 1335443)) (node (lf 58827831894059) (lf 1008900880974020652) (lf 58827831894059) (lf 58827831894059)) (node (lf 48934106488855) (lf 9150621011627589025888) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293455) (lf 118753162035208) (lf 3293455) (lf 3293455))) (node (node (lf 1695889) (lf 123151745089560) (lf 1695889) (lf 1695889)) (node (lf 101717107957927) (lf 14227783764) (lf 101717107957927) (lf 101717107957927)) (node (lf 17114603727) (lf 1130485979774369812) (lf 17114603727) (lf 17114603727)) (node (lf 3547567) (lf 828747003763834900) (lf 3547567) (lf 3547567))) (node (node (lf 48929945346057) (lf 774704902646890524) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953526433) (lf 1144014369366655030) (lf 12953526433) (lf 12953526433)) (node (lf 109412288176133265261609034) (lf 1103490771497566246) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3408249) (lf 6125039693076896153626) (lf 3408249) (lf 3408249))) (node (node (lf 87046201075363972785569808) (lf 589864) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 981897982089117834) (lf 9371981922920320254016) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17114783975) (lf 747678904554258440) (lf 17114783975) (lf 17114783975)) (node (lf 1116978478823964700) (lf 101166210727974) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 11074183301) (lf 981901276328181844) (lf 11074183301) (lf 11074183301)) (node (lf 1351139264859291684) (lf 9150611975841031946284) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 66526426882073) (lf 137998641561608) (lf 66526426882073) (lf 66526426882073)) (node (lf 3277083) (lf 5682272791614206427148) (lf 3277083) (lf 3277083))) (node (node (lf 1319057) (lf 15033171992) (lf 1319057) (lf 1319057)) (node (lf 9076653868811560468630) (lf 125358956118106) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304993) (lf 101165137092630) (lf 15101304993) (lf 15101304993)) (node (lf 3178833) (lf 7969732111551181389844) (lf 3178833) (lf 3178833))) (node (node (lf 85232590957989897410068490) (lf 7822239228152575868956) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1613893) (lf 125351037042746) (lf 1613893) (lf 1613893)) (node (lf 13503516619794991923246) (lf 134701583810602) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3383707) (lf 7969903251635556663322) (lf 3383707) (lf 3383707))) (node (node (lf 3422904355) (lf 1008911876090232872) (lf 3422904355) (lf 3422904355)) (node (lf 12249124504285802430476) (lf 128649974693960) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 1007707) (lf 972859988789870600) (lf 1007707) (lf 1007707)) (node (lf 954857688331354156) (lf 972881985465417790) (lf 954857688331354156) (lf 954857688331354156)))) (node (node (node (lf 79791760605864921497911300) (lf 1008926172627337306) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154468903) (lf 136351656640566) (lf 3154468903) (lf 3154468903)) (node (lf 16644833497) (lf 108859906113544) (lf 16644833497) (lf 16644833497)) (node (lf 3326247) (lf 7010483400919983849484) (lf 3326247) (lf 3326247))) (node (node (lf 14161240211) (lf 105558888153112) (lf 14161240211) (lf 14161240211)) (node (lf 105565801250972) (lf 139653412798566) (lf 105565801250972) (lf 105565801250972)) (node (lf 8634112179769926238370) (lf 138001058578458) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3490139) (lf 7969885233938512265236) (lf 3490139) (lf 3490139))) (node (node (lf 121506840682651) (lf 1116978477548503068) (lf 121506840682651) (lf 121506840682651)) (node (lf 56630687899719) (lf 1035947767908483130) (lf 56630687899719) (lf 56630687899719)) (node (lf 2007219) (lf 1130514569895690302) (lf 2007219) (lf 2007219)) (node (lf 94567328481304) (lf 891800692518862880) (lf 94567328481304) (lf 94567328481304))) (node (node (lf 88255274378863047984037892) (lf 1117019159478976552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12396644407632502259728) (lf 1117021358502264904) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1720444884832141422) (lf 882795691481792520) (lf 1720444884832141422) (lf 1720444884832141422)) (node (lf 1106006) (lf 891817185193279550) (lf 1106006) (lf 1106006))))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064886964278) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 1035922479140782124) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510330785989) (lf 1144037459110920278) (lf 121510330785989) (lf 121510330785989)) (node (lf 3260681) (lf 909831583300042760) (lf 3260681) (lf 3260681))) (node (node (lf 774704907479523466) (lf 85766739034136) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12282388643) (lf 128655746220096) (lf 12282388643) (lf 12282388643)) (node (lf 6510321693) (lf 134702523580428) (lf 6510321693) (lf 6510321693)) (node (lf 3440955) (lf 7969876222341210996748) (lf 3440955) (lf 3440955))) (node (node (lf 84022336846697872777953286) (lf 1144042956669141016) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 21475369022) (lf 1035927976699035702) (lf 21475369022) (lf 21475369022)) (node (lf 15504007335) (lf 1130512369127571492) (lf 15504007335) (lf 15504007335)) (node (lf 3162479) (lf 882806692101259286) (lf 3162479) (lf 3162479))) (node (node (lf 2080595991) (lf 9150638988642703196188) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852041) (lf 954868679890862144) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121147495) (lf 16845226064) (lf 8121147495) (lf 8121147495)) (node (lf 819740903416971292) (lf 7969903257133114802212) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 1089541) (lf 105562176667712) (lf 1089541) (lf 1089541)) (node (lf 90068884532267569981440010) (lf 954857684774584364) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12618104419557713788950) (lf 9371999957110039068772) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3227925) (lf 5903624713299868942348) (lf 3227925) (lf 3227925))) (node (node (lf 1695879) (lf 864785690750451736) (lf 1695879) (lf 1695879)) (node (lf 135802102669479) (lf 126458065109076) (lf 135802102669479) (lf 135802102669479)) (node (lf 139653010899150) (lf 134702523645972) (lf 139653010899150) (lf 139653010899150)) (node (lf 3260743) (lf 7969687075554907602964) (lf 3260743) (lf 3260743))) (node (node (lf 48930482233353) (lf 10469572636) (lf 48930482233353) (lf 48930482233353)) (node (lf 5570617411) (lf 9371999931821271629878) (lf 5570617411) (lf 5570617411)) (node (lf 137454725906634) (lf 137999850012710) (lf 137454725906634) (lf 137454725906634)) (node (lf 3506553) (lf 7305631313796454940698) (lf 3506553) (lf 3506553))) (node (node (lf 105563922071696) (lf 15033172008) (lf 105563922071696) (lf 105563922071696)) (node (lf 5436432453) (lf 116554004594760) (lf 5436432453) (lf 5436432453)) (node (lf 2039929) (lf 891794094777597960) (lf 2039929) (lf 2039929)) (node (lf 100064618266664) (lf 891803991053746214) (lf 100064618266664) (lf 100064618266664)))) (node (node (node (lf 73735) (lf 1053958870366240852) (lf 73735) (lf 73735)) (node (lf 11611234469) (lf 9371999926323713490988) (lf 11611234469) (lf 11611234469)) (node (lf 66526426865737) (lf 137999446966280) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211553) (lf 6051225687487578062860) (lf 3211553) (lf 3211553))) (node (node (lf 3422724115) (lf 16643981336) (lf 3422724115) (lf 3422724115)) (node (lf 136352328261814) (lf 139652607492186) (lf 136352328261814) (lf 136352328261814)) (node (lf 1859683) (lf 1103490770423824406) (lf 1859683) (lf 1859683)) (node (lf 3391829) (lf 828755799856988180) (lf 3391829) (lf 3391829))) (node (node (lf 119857237680266) (lf 954848888547131420) (lf 119857237680266) (lf 119857237680266)) (node (lf 55531042054213) (lf 139646433034298) (lf 55531042054213) (lf 55531042054213)) (node (lf 974947) (lf 134703329247300) (lf 974947) (lf 974947)) (node (lf 3506559) (lf 7969732118148251156512) (lf 3506559) (lf 3506559))) (node (node (lf 12013838499) (lf 5771952168) (lf 12013838499) (lf 12013838499)) (node (lf 7449747535) (lf 1053962166686400584) (lf 7449747535) (lf 7449747535)) (node (lf 2056411) (lf 855768595756695560) (lf 2056411) (lf 2056411)) (node (lf 1035922481624170540) (lf 107764488208452) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 221195) (lf 1026943869403299936) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 14227767354) (lf 7449468967) (lf 7449468967)) (node (lf 50033349713947) (lf 16442327048) (lf 50033349713947) (lf 50033349713947)) (node (lf 3457321) (lf 828752500785184780) (lf 3457321) (lf 3457321))) (node (node (lf 10182728842672787832836) (lf 1144019866924613656) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 69823350956091) (lf 100060390441014) (lf 69823350956091) (lf 69823350956091)) (node (lf 13134604253569890156580) (lf 137999044706330) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3440993) (lf 828747003898052630) (lf 3440993) (lf 3440993))) (node (node (lf 88521223348365) (lf 8486457122796149047324) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217821735768226848774) (lf 1053965465221333050) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2023603) (lf 1103490773510832196) (lf 2023603) (lf 2023603)) (node (lf 9060286488) (lf 828753601907441700) (lf 9060286488) (lf 9060286488))) (node (node (lf 125355869642914) (lf 11543199788) (lf 125355869642914) (lf 125355869642914)) (node (lf 5704933395) (lf 1008922871206690900) (lf 5704933395) (lf 5704933395)) (node (lf 140204511772862) (lf 765703198936973320) (lf 140204511772862) (lf 140204511772862)) (node (lf 14630871130) (lf 7969885260326791331908) (lf 14630871130) (lf 14630871130))))) (node (node (node (node (lf 1335429) (lf 1035927978913873974) (lf 1335429) (lf 1335429)) (node (lf 162730472685604) (lf 864785691287486508) (lf 162730472685604) (lf 162730472685604)) (node (lf 121510599237781) (lf 1144050653250650198) (lf 121510599237781) (lf 121510599237781)) (node (lf 3195149) (lf 107757508788232) (lf 3195149) (lf 3195149))) (node (node (lf 647185) (lf 1035913683047514136) (lf 647185) (lf 647185)) (node (lf 34638307680279) (lf 704584) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101305051) (lf 891789699885613068) (lf 15101305051) (lf 15101305051)) (node (lf 3277119) (lf 5903633724897170210836) (lf 3277119) (lf 3277119))) (node (node (lf 10134634630) (lf 85766739132444) (lf 10134634630) (lf 10134634630)) (node (lf 106115691421881) (lf 8265096208204882935862) (lf 106115691421881) (lf 106115691421881)) (node (lf 1108012517094375590) (lf 137999716040740) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3342703) (lf 101165136986134) (lf 3342703) (lf 3342703))) (node (node (lf 35736342732825) (lf 864785690750451752) (lf 35736342732825) (lf 35736342732825)) (node (lf 12101460473106039078920) (lf 1008911876090413120) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 8523800663) (lf 720652908340805640) (lf 8523800663) (lf 8523800663)) (node (lf 954848892238331932) (lf 7231889380094826070054) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 4630585349) (lf 9060401224) (lf 4630585349) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 9371900847131911159852) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48934106603593) (lf 137998105485324) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227927) (lf 828743704692031500) (lf 3227927) (lf 3227927))) (node (node (lf 1140957193) (lf 1144008871808172056) (lf 1140957193) (lf 1140957193)) (node (lf 105015642742935) (lf 14630469718) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332555735073) (lf 81372115501076) (lf 53332555735073) (lf 53332555735073)) (node (lf 3424585) (lf 828750302298767380) (lf 3424585) (lf 3424585))) (node (node (lf 10330573015638421438472) (lf 123155772080156) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 14161584323) (lf 105558888153146) (lf 14161584323) (lf 14161584323)) (node (lf 7315742821) (lf 138001058709546) (lf 7315742821) (lf 7315742821)) (node (lf 3375485) (lf 7969732114849716273178) (lf 3375485) (lf 3375485))) (node (node (lf 123158188531856) (lf 16643981352) (lf 123158188531856) (lf 123158188531856)) (node (lf 6241738765) (lf 1035944469373550664) (lf 6241738765) (lf 6241738765)) (node (lf 206716307144792) (lf 81371242594312) (lf 206716307144792) (lf 206716307144792)) (node (lf 119855827861544) (lf 891813892698193962) (lf 119855827861544) (lf 119855827861544)))) (node (node (node (lf 1237127) (lf 123154631229526) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 12214403126) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287234073) (lf 138000118136840) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326241) (lf 7010456379322219577356) (lf 3326241) (lf 3326241))) (node (node (lf 5570224147) (lf 100061329932312) (lf 5570224147) (lf 5570224147)) (node (lf 34638576050203) (lf 136354475212896) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772459235) (lf 134700241633302) (lf 15772459235) (lf 15772459235)) (node (lf 3539285) (lf 855785094202769428) (lf 3539285) (lf 3539285))) (node (node (lf 18143888236565) (lf 8486367050803601473564) (lf 18143888236565) (lf 18143888236565)) (node (lf 125358554259650) (lf 1026937269984591930) (lf 125358554259650) (lf 125358554259650)) (node (lf 1007699) (lf 138001998348358) (lf 1007699) (lf 1007699)) (node (lf 9328607239) (lf 7969759139746015428640) (lf 9328607239) (lf 9328607239))) (node (node (lf 15235080355) (lf 139646433034280) (lf 15235080355) (lf 15235080355)) (node (lf 13893198023) (lf 1117015860944044104) (lf 13893198023) (lf 13893198023)) (node (lf 2056413) (lf 101165807435784) (lf 2056413) (lf 2056413)) (node (lf 12214919222) (lf 972886383511928902) (lf 12214919222) (lf 12214919222)))) (node (node (node (lf 1269899) (lf 1053965467436007520) (lf 1269899) (lf 1269899)) (node (lf 1564847) (lf 15301640250) (lf 1564847) (lf 1564847)) (node (lf 14832853147) (lf 16845225992) (lf 14832853147) (lf 14832853147)) (node (lf 3260715) (lf 828755799320117260) (lf 3260715) (lf 3260715))) (node (node (lf 117108525670533) (lf 125351037042712) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823216705591) (lf 1053942375476838454) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789605) (lf 134702523744288) (lf 15369789605) (lf 15369789605)) (node (lf 3391845) (lf 720658409120333846) (lf 3391845) (lf 3391845))) (node (node (lf 121506840682637) (lf 1116978477548617756) (lf 121506840682637) (lf 121506840682637)) (node (lf 126457193447558) (lf 1117019159478976570) (lf 126457193447558) (lf 126457193447558)) (node (lf 1859795) (lf 134703328641092) (lf 1859795) (lf 1859795)) (node (lf 9328836632) (lf 882806693040783396) (lf 9328836632) (lf 9328836632))) (node (node (lf 1368103) (lf 11543429164) (lf 1368103) (lf 1368103)) (node (lf 14295916739) (lf 8412697198885266473044) (lf 14295916739) (lf 14295916739)) (node (lf 3227907) (lf 91264834125832) (lf 3227907) (lf 3227907)) (node (lf 15435874315) (lf 972885277557784644) (lf 15435874315) (lf 15435874315)))))) (node (node (node (node (node (lf 286725) (lf 16644104312) (lf 972886378545872966) (lf 286725)) (node (lf 88859811120682653817520134) (lf 128654404042796) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1744981) (lf 9371954912317672259668) (lf 1744981) (lf 1744981)) (node (lf 3449251) (lf 107764488110088) (lf 3449251) (lf 3449251))) (node (node (lf 3020136461) (lf 1117018060974129252) (lf 3020136461) (lf 3020136461)) (node (lf 1581231) (lf 12885491776) (lf 1581231) (lf 1581231)) (node (lf 1810525) (lf 1130488178260787212) (lf 1810525) (lf 1810525)) (node (lf 3522861) (lf 882806691430170636) (lf 3522861) (lf 3522861))) (node (node (lf 954848892909928580) (lf 1035944469373550616) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 140200551833775) (lf 8486367065097252634678) (lf 140200551833775) (lf 140200551833775)) (node (lf 61029808365607) (lf 1130514567882424352) (lf 61029808365607) (lf 61029808365607)) (node (lf 3359079) (lf 738672807629848598) (lf 3359079) (lf 3359079))) (node (node (lf 8117414157133615939732) (lf 8412724189696705167388) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 40136939708425) (lf 954868679756546112) (lf 40136939708425) (lf 40136939708425)) (node (lf 958565) (lf 138001997496390) (lf 958565) (lf 958565)) (node (lf 126452897726488) (lf 101166076510244) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 1204363) (lf 125353654517818) (lf 1204363) (lf 1204363)) (node (lf 32438747504683) (lf 8633941012189639344172) (lf 32438747504683) (lf 32438747504683)) (node (lf 9002984002601856041108) (lf 9150639022727563657306) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3211535) (lf 108859033698312) (lf 3211535) (lf 3211535))) (node (node (lf 1187979) (lf 105557411561496) (lf 1187979) (lf 1187979)) (node (lf 11437512784544503578646) (lf 15704342600) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832803997) (lf 134699570298892) (lf 14832803997) (lf 14832803997)) (node (lf 3440961) (lf 6051225691885624573972) (lf 3440961) (lf 3440961))) (node (node (lf 48929945346069) (lf 1116978477548240924) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953559225) (lf 1026920777310191670) (lf 12953559225) (lf 12953559225)) (node (lf 16644882660) (lf 138001058676774) (lf 16644882660) (lf 16644882660)) (node (lf 3506547) (lf 7969885235038023893014) (lf 3506547) (lf 3506547))) (node (node (lf 87046200935750735069642768) (lf 12214255656) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 99740291233317385788735498) (lf 9150593972437638709312) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17114800375) (lf 693635708220506120) (lf 17114800375) (lf 17114800375)) (node (lf 1026906486276390940) (lf 909828290939273254) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 10000375941) (lf 136348502523976) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 8634085127377715462188) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332287348761) (lf 137998104625160) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162395) (lf 666609716033650700) (lf 3162395) (lf 3162395))) (node (node (lf 5436088337) (lf 14227767320) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651925142) (lf 16643981398) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585320401054597152) (lf 1103473178237517846) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3457357) (lf 7231862348601457147924) (lf 3457357) (lf 3457357))) (node (node (lf 85231410240267290920763402) (lf 139648446742556) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161633475) (lf 5771952186) (lf 14161633475) (lf 14161633475)) (node (lf 892973) (lf 1130514568553513002) (lf 892973) (lf 892973)) (node (lf 3506557) (lf 101165405175834) (lf 3506557) (lf 3506557))) (node (node (lf 2886000675) (lf 4832313384) (lf 2886000675) (lf 2886000675)) (node (lf 6241689613) (lf 123151745466440) (lf 6241689613) (lf 6241689613)) (node (lf 2056315) (lf 891795194289242120) (lf 2056315) (lf 2056315)) (node (lf 11543863340) (lf 882809992917844030) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 40134926082057) (lf 136348502523990) (lf 40134926082057) (lf 40134926082057)) (node (lf 103915460010125) (lf 125356540198966) (lf 103915460010125) (lf 103915460010125)) (node (lf 15034163412) (lf 138001863180296) (lf 15034163412) (lf 15034163412)) (node (lf 3227943) (lf 6125039685380314759180) (lf 3227943) (lf 3227943))) (node (node (lf 10403111059) (lf 128649974464536) (lf 10403111059) (lf 10403111059)) (node (lf 12953559213) (lf 139653278580836) (lf 12953559213) (lf 12953559213)) (node (lf 15504007331) (lf 765696606900404250) (lf 15504007331) (lf 15504007331)) (node (lf 3391835) (lf 7305793440084505690132) (lf 3391835) (lf 3391835))) (node (node (lf 88521223397525) (lf 85767678918684) (lf 88521223397525) (lf 88521223397525)) (node (lf 125358554259588) (lf 128649974693946) (lf 125358554259588) (lf 125358554259588)) (node (lf 2023669) (lf 16443179118) (lf 2023669) (lf 2023669)) (node (lf 85771235328024) (lf 101165808074784) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 55528088969251) (lf 1117012562409111592) (lf 55528088969251) (lf 55528088969251)) (node (lf 6510223433) (lf 1053968763756265544) (lf 6510223433) (lf 6510223433)) (node (lf 137455329837244) (lf 972865486348091400) (lf 137455329837244) (lf 137455329837244)) (node (lf 1138760) (lf 12348932176) (lf 1138760) (lf 1138760))))) (node (node (node (node (lf 286739) (lf 100064618414134) (lf 286739) (lf 286739)) (node (lf 127005875364007) (lf 9150404810258172526636) (lf 127005875364007) (lf 127005875364007)) (node (lf 102762974726248130400518164) (lf 9372062998708729348180) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3178761) (lf 118759604551688) (lf 3178761) (lf 3178761))) (node (node (lf 6346382602072256233604) (lf 85764591550488) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105564794618000) (lf 123158187999296) (lf 105564794618000) (lf 105564794618000)) (node (lf 6241869853) (lf 1130494775330652172) (lf 6241869853) (lf 6241869853)) (node (lf 3522871) (lf 972878683977744396) (lf 3522871) (lf 3522871))) (node (node (lf 47830836387863) (lf 1053965465221333016) (lf 47830836387863) (lf 47830836387863)) (node (lf 1144019871287656622) (lf 981884780365283382) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 13208400242012121219110) (lf 138001058660388) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391851) (lf 7969741119849947774998) (lf 3391851) (lf 3391851))) (node (node (lf 2214846491) (lf 9371954881531346681884) (lf 2214846491) (lf 2214846491)) (node (lf 48933703852101) (lf 1053947873035092032) (lf 48933703852101) (lf 48933703852101)) (node (lf 2007253) (lf 138002265931850) (lf 2007253) (lf 2007253)) (node (lf 139647305891864) (lf 7969876235535350530084) (lf 139647305891864) (lf 139647305891864)))) (node (node (node (lf 1597587) (lf 128652189450298) (lf 1597587) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 1053936877918814252) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 47834326425623) (lf 9371981940512506298464) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326223) (lf 118754638495752) (lf 3326223) (lf 3326223))) (node (node (lf 1433739) (lf 136347495235608) (lf 1433739) (lf 1433739)) (node (lf 105015777091751) (lf 119860995244116) (lf 105015777091751) (lf 105015777091751)) (node (lf 17114554575) (lf 1130488178797658132) (lf 17114554575) (lf 17114554575)) (node (lf 3162439) (lf 7010456383720266088468) (lf 3162439) (lf 3162439))) (node (node (lf 18143619751945) (lf 100066027552796) (lf 18143619751945) (lf 18143619751945)) (node (lf 869299194305118368) (lf 8486511180285328752694) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 109412288176133265261609002) (lf 1130512369261789222) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3424633) (lf 6272613645666841002010) (lf 3424633) (lf 3424633))) (node (node (lf 106113677893777) (lf 14227767336) (lf 106113677893777) (lf 106113677893777)) (node (lf 1053955576127045770) (lf 9150639008433912496192) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17114783927) (lf 765693303332175880) (lf 17114783927) (lf 17114783927)) (node (lf 94567328481320) (lf 7305793449980110340134) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 13221666949) (lf 1008922874092453972) (lf 13221666949) (lf 13221666949)) (node (lf 1351139264859291660) (lf 9371972904725949218860) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 53332287332425) (lf 134700240912392) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293467) (lf 828744804203675660) (lf 3293467) (lf 3293467))) (node (node (lf 1204243) (lf 15301640216) (lf 1204243) (lf 1204243)) (node (lf 136902151184567) (lf 126458467762266) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101272225) (lf 138001058545686) (lf 15101272225) (lf 15101272225)) (node (lf 3244369) (lf 828753600833699860) (lf 3244369) (lf 3244369))) (node (node (lf 120407060603027) (lf 8264961085922410414108) (lf 120407060603027) (lf 120407060603027)) (node (lf 4899512387) (lf 126450682888250) (lf 4899512387) (lf 4899512387)) (node (lf 13503584176538181550126) (lf 138000118693930) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3408255) (lf 828752502127362080) (lf 3408255) (lf 3408255))) (node (node (lf 6644129827) (lf 1035933474257109032) (lf 6644129827) (lf 6644129827)) (node (lf 1695823) (lf 136347495612488) (lf 1695823) (lf 1695823)) (node (lf 1007675) (lf 720660604922314760) (lf 1007675) (lf 1007675)) (node (lf 94567328825388) (lf 104465953570878) (lf 94567328825388) (lf 94567328825388)))) (node (node (node (lf 79791760605869320014209030) (lf 1053962168901124186) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 4228243499) (lf 139650191573046) (lf 4228243499) (lf 4228243499)) (node (lf 136354476007636) (lf 138001997414408) (lf 136354476007636) (lf 136354476007636)) (node (lf 3375401) (lf 7305631306099873546252) (lf 3375401) (lf 3375401))) (node (node (lf 7748434236364146507923) (lf 1035933474257109016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564735) (lf 136355146301546) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 1130507970409906202) (lf 1876069) (lf 1876069)) (node (lf 3539291) (lf 972858889278717972) (lf 3539291) (lf 3539291))) (node (node (lf 103914386186389) (lf 1144000075715379228) (lf 103914386186389) (lf 103914386186389)) (node (lf 56630687883331) (lf 1053962166686400570) (lf 56630687883331) (lf 56630687883331)) (node (lf 2056439) (lf 138001460625470) (lf 2056439) (lf 2056439)) (node (lf 1105944) (lf 7969885240535582031904) (lf 1105944) (lf 1105944))) (node (node (lf 125905692565667) (lf 1117021358502264872) (lf 125905692565667) (lf 125905692565667)) (node (lf 1728595) (lf 1144042956669141064) (lf 1728595) (lf 1728595)) (node (lf 14093884496544902529086) (lf 891802890870751240) (lf 14093884496544902529086) (lf 14093884496544902529086)) (node (lf 704523) (lf 7969885257028256448574) (lf 704523) (lf 704523))))) (node (node (node (node (lf 1106053) (lf 981884783653765174) (lf 1106053) (lf 1106053)) (node (lf 1035927981531652230) (lf 1053936877918699564) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121510330785941) (lf 1117019159478976598) (lf 121510330785941) (lf 121510330785941)) (node (lf 3293449) (lf 104458973855752) (lf 3293449) (lf 3293449))) (node (node (lf 774704907278172292) (lf 954848888546885656) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12282388627) (lf 136352327729216) (lf 12282388627) (lf 12282388627)) (node (lf 761941) (lf 138001058463756) (lf 761941) (lf 761941)) (node (lf 3506491) (lf 891789697402585100) (lf 3506491) (lf 3506491))) (node (node (lf 84023517438318590189256710) (lf 1144050653250650136) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 175926223028256) (lf 1053942375476953142) (lf 175926223028256) (lf 175926223028256)) (node (lf 16577781959) (lf 1130514568150859812) (lf 16577781959) (lf 16577781959)) (node (lf 3244399) (lf 891813891356016662) (lf 3244399) (lf 3244399))) (node (node (lf 4228112411) (lf 9371999917527620468764) (lf 4228112411) (lf 4228112411)) (node (lf 12101460473106039095364) (lf 8265096213702441074752) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 8121147479) (lf 666609712007053320) (lf 8121147479) (lf 8121147479)) (node (lf 85766739034119) (lf 972867685371740196) (lf 85766739034119) (lf 85766739034119)))) (node (node (node (lf 872488965) (lf 1008911878707740736) (lf 872488965) (lf 872488965)) (node (lf 129204361732267) (lf 8412670155297269645356) (lf 129204361732267) (lf 129204361732267)) (node (lf 12618104419557713690646) (lf 9371999958209550696550) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3277077) (lf 6051198665889813790732) (lf 3277077) (lf 3277077))) (node (node (lf 1695919) (lf 94562832187416) (lf 1695919) (lf 1695919)) (node (lf 105015642841255) (lf 128657088397396) (lf 105015642841255) (lf 105015642841255)) (node (lf 17047486670) (lf 138001058529300) (lf 17047486670) (lf 17047486670)) (node (lf 3293511) (lf 6051252713483388846100) (lf 3293511) (lf 3293511))) (node (node (lf 10330573015638421454868) (lf 116558702215196) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 6644359235) (lf 9372062982216054931510) (lf 6644359235) (lf 6644359235)) (node (lf 137454725906602) (lf 134701315375142) (lf 137454725906602) (lf 137454725906602)) (node (lf 3539321) (lf 720660608143589402) (lf 3539321) (lf 3539321))) (node (node (lf 123156108116112) (lf 15301640232) (lf 123156108116112) (lf 123156108116112)) (node (lf 5436432397) (lf 981901273039798344) (lf 5436432397) (lf 5436432397)) (node (lf 1693419988264583256) (lf 909808493555515400) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 9328607272) (lf 7969885243834116915238) (lf 9328607272) (lf 9328607272)))) (node (node (node (lf 188423) (lf 1144030862913814612) (lf 188423) (lf 188423)) (node (lf 12684992683) (lf 9372062976718496792620) (lf 12684992683) (lf 12684992683)) (node (lf 48933972287513) (lf 134701180551176) (lf 48933972287513) (lf 48933972287513)) (node (lf 3244321) (lf 6125012663782550487052) (lf 3244321) (lf 3244321))) (node (node (lf 5570207763) (lf 17046683672) (lf 5570207763) (lf 5570207763)) (node (lf 16644513974) (lf 125359358771296) (lf 16644513974) (lf 16644513974)) (node (lf 6913040483) (lf 1130514567211335702) (lf 6913040483) (lf 6913040483)) (node (lf 3424597) (lf 7453250299084138692628) (lf 3424597) (lf 3424597))) (node (node (lf 981870491076804746) (lf 864776895194464284) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 6778691653) (lf 116554004594746) (lf 6778691653) (lf 6778691653)) (node (lf 974931) (lf 108864000139334) (lf 974931) (lf 974931)) (node (lf 3539327) (lf 828753601639006240) (lf 3539327) (lf 3539327))) (node (node (lf 15235063971) (lf 125351037042728) (lf 15235063971) (lf 15235063971)) (node (lf 5302214727) (lf 1117012562409111624) (lf 5302214727) (lf 5302214727)) (node (lf 1007725) (lf 891797393312530440) (lf 1007725) (lf 1007725)) (node (lf 1053936880133685292) (lf 972885284000301124) (lf 1053936880133685292) (lf 1053936880133685292)))) (node (node (node (lf 352267) (lf 1026943869671735392) (lf 352267) (lf 352267)) (node (lf 7449600047) (lf 704570) (lf 7449600047) (lf 7449600047)) (node (lf 12765696388745191374922) (lf 16844980232) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3522857) (lf 738667312084975628) (lf 3522857) (lf 3522857))) (node (node (lf 83418980732527781374738436) (lf 116553870278680) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 69823350956087) (lf 954863182198292534) (lf 69823350956087) (lf 69823350956087)) (node (lf 107598678076771388835266596) (lf 1130522264061280282) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490145) (lf 7453178242589612261398) (lf 3490145) (lf 3490145))) (node (node (lf 103914654638229) (lf 8634031075386093895708) (lf 103914654638229) (lf 103914654638229)) (node (lf 98531217821735768159698950) (lf 1144037459110920250) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056419) (lf 1130512371275055172) (lf 2056419) (lf 2056419)) (node (lf 116557292929048) (lf 7969741127546529169444) (lf 116557292929048) (lf 116557292929048))) (node (node (lf 1026915284114751620) (lf 105564659515436) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6107619411) (lf 1053958868151484500) (lf 6107619411) (lf 6107619411)) (node (lf 3162371) (lf 101166210138120) (lf 3162371) (lf 3162371)) (node (lf 15033491552) (lf 891820485741428804) (lf 15033491552) (lf 15033491552))))) (node (node (node (node (lf 1597573) (lf 1053942377691824182) (lf 1597573) (lf 1597573)) (node (lf 1333088032240467976) (lf 7822284272944942678060) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 119311307415701) (lf 9150593986731289870426) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244301) (lf 972885277557686280) (lf 3244301) (lf 3244301))) (node (node (lf 385055) (lf 1053928081825431576) (lf 385055) (lf 385055)) (node (lf 30239992635415) (lf 14630469704) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832853205) (lf 1103490769752735756) (lf 14832853205) (lf 14832853205)) (node (lf 3309887) (lf 828744804740546580) (lf 3309887) (lf 3309887))) (node (node (lf 12215050374) (lf 954848888546983964) (lf 12215050374) (lf 12215050374)) (node (lf 12953575613) (lf 8486457137089800208438) (lf 12953575613) (lf 12953575613)) (node (lf 1892581) (lf 1130496976098770982) (lf 1892581) (lf 1892581)) (node (lf 3482023) (lf 7305793441184017317910) (lf 3482023) (lf 3482023))) (node (node (lf 53328528777241) (lf 954857684640038952) (lf 53328528777241) (lf 53328528777241)) (node (lf 1663051) (lf 1116998268757917760) (lf 1663051) (lf 1663051)) (node (lf 8523800631) (lf 101164465094664) (lf 8523800631) (lf 8523800631)) (node (lf 85771235803164) (lf 7969759143044550311974) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 1409392645) (lf 9328836680) (lf 1409392645) (lf 1409392645)) (node (lf 1053937981860438154) (lf 1035922479141011500) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 66526426882133) (lf 137999716098084) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277079) (lf 7010429357724455305228) (lf 3277079) (lf 3277079))) (node (node (lf 2214731789) (lf 12214255640) (lf 2214731789) (lf 2214731789)) (node (lf 135802505322647) (lf 15033172054) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287299617) (lf 972858891627593748) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457353) (lf 7010483405318030360596) (lf 3457353) (lf 3457353))) (node (node (lf 1269787) (lf 125354795368476) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 1035933474257109050) (lf 15235326147) (lf 15235326147)) (node (lf 893035) (lf 1130507971483648042) (lf 893035) (lf 893035)) (node (lf 3391869) (lf 828753601236353050) (lf 3391869) (lf 3391869))) (node (node (lf 1335331) (lf 17046683688) (lf 1335331) (lf 1335331)) (node (lf 7315529797) (lf 1053958868151468104) (lf 7315529797) (lf 7315529797)) (node (lf 16712130777) (lf 693636807732150280) (lf 16712130777) (lf 16712130777)) (node (lf 123154362794024) (lf 909828291207708714) (lf 123154362794024) (lf 123154362794024)))) (node (node (node (lf 1368199) (lf 125353654517846) (lf 1368199) (lf 1368199)) (node (lf 103915460059277) (lf 116560447045686) (lf 103915460059277) (lf 103915460059277)) (node (lf 66526963769369) (lf 16443179016) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195173) (lf 7305604284502109274124) (lf 3195173) (lf 3195173))) (node (node (lf 10134659219) (lf 1144014369366392856) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957909034) (lf 139653010145376) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15369789635) (lf 137998776516630) (lf 15369789635) (lf 15369789635)) (node (lf 3359063) (lf 882806691967041556) (lf 3359063) (lf 3359063))) (node (node (lf 18143888236557) (lf 8633941003393546321948) (lf 18143888236557) (lf 18143888236557)) (node (lf 116561454579844) (lf 1035944469373550650) (lf 116561454579844) (lf 116561454579844)) (node (lf 811091) (lf 138002266783818) (lf 811091) (lf 811091)) (node (lf 9060401163) (lf 855785095008075808) (lf 9060401163) (lf 9060401163))) (node (node (lf 12013887651) (lf 1026937269984591912) (lf 12013887651) (lf 12013887651)) (node (lf 1695947) (lf 1144037459110920264) (lf 1695947) (lf 1695947)) (node (lf 2056381) (lf 882793492458504200) (lf 2056381) (lf 2056381)) (node (lf 12214951990) (lf 111063023091786) (lf 12214951990) (lf 12214951990)))) (node (node (node (lf 1400971) (lf 1117015861950873696) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 15435874362) (lf 11745452199) (lf 11745452199)) (node (lf 14698569931) (lf 666609718516678668) (lf 14698569931) (lf 14698569931)) (node (lf 3309867) (lf 7231889365801174908940) (lf 3309867) (lf 3309867))) (node (node (lf 85771907383428) (lf 126450682888216) (lf 85771907383428) (lf 85771907383428)) (node (lf 96111964126363120197550110) (lf 1116992771199549494) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369543845) (lf 101165808181280) (lf 15369543845) (lf 15369543845)) (node (lf 3424613) (lf 7969714098252183502870) (lf 3424613) (lf 3424613))) (node (node (lf 103914386137229) (lf 1144000075715493916) (lf 103914386137229) (lf 103914386137229)) (node (lf 126457663250566) (lf 1144040757645852730) (lf 126457663250566) (lf 126457663250566)) (node (lf 1859763) (lf 138001863524420) (lf 1859763) (lf 1859763)) (node (lf 119856096296984) (lf 891813892295540772) (lf 119856096296984) (lf 119856096296984))) (node (node (lf 30239724216359) (lf 119858310889516) (lf 30239724216359) (lf 30239724216359)) (node (lf 14295916691) (lf 9150566961834990714964) (lf 14295916691) (lf 14295916691)) (node (lf 3252619) (lf 972868784883023880) (lf 3252619) (lf 3252619)) (node (lf 15704342535) (lf 909835981749305414) (lf 15704342535) (lf 15704342535)))))) (node (node (node (node (node (lf 548869) (lf 16644137080) (lf 548869) (lf 548869)) (node (lf 88859811120685952419553286) (lf 136350985551916) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933972254741) (lf 9150611997831264501844) (lf 48933972254741) (lf 48933972254741)) (node (lf 3514795) (lf 108863999754248) (lf 3514795) (lf 3514795))) (node (node (lf 80999653353768227677749252) (lf 1117019160485757030) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1581229) (lf 116561118134336) (lf 1581229) (lf 1581229)) (node (lf 6510321755) (lf 1130491476795719692) (lf 6510321755) (lf 6510321755)) (node (lf 3359031) (lf 891813890684928012) (lf 3359031) (lf 3359031))) (node (node (lf 116558702747780) (lf 1117009263874179096) (lf 116558702747780) (lf 116558702747780)) (node (lf 105565935550638) (lf 8633941017687197483062) (lf 105565935550638) (lf 105565935550638)) (node (lf 65428391780423) (lf 137999447359520) (lf 65428391780423) (lf 65428391780423)) (node (lf 3408231) (lf 7969732112650693017622) (lf 3408231) (lf 3408231))) (node (node (lf 8117414157133615939724) (lf 8486511165991677591580) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 48933703852103) (lf 105558888218688) (lf 48933703852103) (lf 48933703852103)) (node (lf 958549) (lf 1103500669249847366) (lf 958549) (lf 958549)) (node (lf 128652189450264) (lf 7305766427282834440228) (lf 128652189450264) (lf 128652189450264)))) (node (node (node (lf 1335435) (lf 126452897726522) (lf 1335435) (lf 1335435)) (node (lf 58827026571307) (lf 954857684640268332) (lf 58827026571307) (lf 58827026571307)) (node (lf 9003002017000365523092) (lf 9371999951612480929882) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244303) (lf 111056043720712) (lf 3244303) (lf 3244303))) (node (node (lf 1187975) (lf 4832165912) (lf 1187975) (lf 1187975)) (node (lf 11437512780695877238806) (lf 16643981384) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101288655) (lf 137998105182220) (lf 15101288655) (lf 15101288655)) (node (lf 3506497) (lf 6125012668180596998164) (lf 3506497) (lf 3506497))) (node (node (lf 18143619768329) (lf 1144000075715117084) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115557171361) (lf 1035927976699150390) (lf 106115557171361) (lf 106115557171361)) (node (lf 1925227) (lf 1130507971215212582) (lf 1925227) (lf 1925227)) (node (lf 3252619) (lf 972859988790345750) (lf 3252619) (lf 3252619))) (node (node (lf 87046201075363972919820304) (lf 475176) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 129207314800843) (lf 8634103152771341254720) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712130791) (lf 720657306387382280) (lf 16712130791) (lf 16712130791)) (node (lf 1053928084040663068) (lf 101166210482214) (lf 1053928084040663068) (lf 1053928084040663068)))) (node (node (node (lf 11074117765) (lf 139647037456456) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964941) (lf 9150593961442522431532) (lf 59926403964941) (lf 59926403964941)) (node (lf 66526426882121) (lf 81371712356360) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195163) (lf 7969660049559096819724) (lf 3195163) (lf 3195163))) (node (node (lf 10805715085) (lf 704536) (lf 10805715085) (lf 10805715085)) (node (lf 9076626847213796245654) (lf 17046683734) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12986944727638820388896) (lf 1130496975025029142) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3490125) (lf 7305649324896429572116) (lf 3490125) (lf 3490125))) (node (node (lf 85232590831888008332066826) (lf 7084369465202851627036) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235375299) (lf 119852807815226) (lf 15235375299) (lf 15235375299)) (node (lf 69826438324327) (lf 138000118448170) (lf 69826438324327) (lf 69826438324327)) (node (lf 3539325) (lf 972878684917268506) (lf 3539325) (lf 3539325))) (node (node (lf 3422871587) (lf 126450682773544) (lf 3422871587) (lf 3422871587)) (node (lf 12249124504285802479684) (lf 125351037157448) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1040507) (lf 909809593067159560) (lf 1040507) (lf 1040507)) (node (lf 94567328596012) (lf 891817192172601406) (lf 94567328596012) (lf 94567328596012)))) (node (node (node (lf 79790579942186610048679940) (lf 139647037456470) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 846771849111306380) (lf 126456051843126) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 136354476007636) (lf 108859503460360) (lf 136354476007636) (lf 136354476007636)) (node (lf 3260711) (lf 6272613637970259607564) (lf 3260711) (lf 3260711))) (node (node (lf 12013723795) (lf 139646432919576) (lf 12013723795) (lf 12013723795)) (node (lf 12953559197) (lf 128658296356966) (lf 12953559197) (lf 12953559197)) (node (lf 15772442819) (lf 1130496975293464602) (lf 15772442819) (lf 15772442819)) (node (lf 3440987) (lf 882786896194338836) (lf 3440987) (lf 3440987))) (node (node (lf 88521223397517) (lf 981870486714122268) (lf 88521223397517) (lf 88521223397517)) (node (lf 1630279) (lf 136347495612474) (lf 1630279) (lf 1630279)) (node (lf 2056437) (lf 16845832302) (lf 2056437) (lf 2056437)) (node (lf 9060024344) (lf 7305793446681575456800) (lf 9060024344) (lf 9060024344))) (node (node (lf 55528357437477) (lf 1144034160575987752) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436416017) (lf 1117019159478976584) (lf 5436416017) (lf 5436416017)) (node (lf 2089087) (lf 747687700647411720) (lf 2089087) (lf 2089087)) (node (lf 14228185172) (lf 118759604731992) (lf 14228185172) (lf 14228185172))))) (node (node (node (node (lf 548883) (lf 954863185889493046) (lf 548883) (lf 548883)) (node (lf 819750800901554310) (lf 94562832302124) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119311307530437) (lf 1117012562409111638) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211529) (lf 12348932104) (lf 3211529) (lf 3211529))) (node (node (lf 702640716170477700) (lf 10469212184) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1466419) (lf 125357211287616) (lf 1466419) (lf 1466419)) (node (lf 6510321749) (lf 765688910319009804) (lf 6510321749) (lf 6510321749)) (node (lf 3359035) (lf 7305793435686459179020) (lf 3359035) (lf 3359035))) (node (node (lf 47832447000599) (lf 1117015860944044056) (lf 47832447000599) (lf 47832447000599)) (node (lf 139650796011694) (lf 1008906378532159542) (lf 139650796011694) (lf 139650796011694)) (node (lf 13208400238163494748198) (lf 1103489671851704356) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3441003) (lf 828755799991205910) (lf 3441003) (lf 3441003))) (node (node (lf 2214846487) (lf 9150620974244193681436) (lf 2214846487) (lf 2214846487)) (node (lf 44535120437257) (lf 1116998268757803072) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023543) (lf 138002266177610) (lf 2023543) (lf 2023543)) (node (lf 774704907143184412) (lf 891802891542118436) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 1597603) (lf 136348770959418) (lf 1597603) (lf 1597603)) (node (lf 90068884478223274941366282) (lf 1116987273641525292) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 65426780905495) (lf 9371999954911015813216) (lf 65426780905495) (lf 65426780905495)) (node (lf 3178773) (lf 5534689831825006821388) (lf 3178773) (lf 3178773))) (node (node (lf 1695883) (lf 11543085080) (lf 1695883) (lf 1695883)) (node (lf 105015777091735) (lf 123159530176596) (lf 105015777091735) (lf 105015777091735)) (node (lf 15034171598) (lf 1130491477332590612) (lf 15034171598) (lf 15034171598)) (node (lf 3211591) (lf 7305604288900155785236) (lf 3211591) (lf 3211591))) (node (node (lf 48930482233365) (lf 10469457948) (lf 48930482233365) (lf 48930482233365)) (node (lf 4765294659) (lf 9150593966940080570422) (lf 4765294659) (lf 4765294659)) (node (lf 109412288167125515646877738) (lf 1130514568285077542) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3449251) (lf 828750302701420570) (lf 3449251) (lf 3449251))) (node (node (lf 123705863938193) (lf 704552) (lf 123705863938193) (lf 123705863938193)) (node (lf 1053962173398212746) (lf 9371999937318829768768) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16577781943) (lf 101165002031112) (lf 16577781943) (lf 16577781943)) (node (lf 1105960) (lf 882796791798988838) (lf 1105960) (lf 1105960)))) (node (node (node (lf 13221798021) (lf 1026937272601968724) (lf 13221798021) (lf 13221798021)) (node (lf 11068532857727317475340) (lf 9371981911925203976236) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 66526963769429) (lf 137998775795720) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522845) (lf 7305586270103599759372) (lf 3522845) (lf 3522845))) (node (node (lf 1543675923) (lf 15435874328) (lf 1543675923) (lf 1543675923)) (node (lf 12886417590) (lf 128657491050586) (lf 12886417590) (lf 12886417590)) (node (lf 123709890961569) (lf 1130507970141470742) (lf 123709890961569) (lf 123709890961569)) (node (lf 3342673) (lf 7305658332095684329492) (lf 3342673) (lf 3342673))) (node (node (lf 85772310036618) (lf 9150404801462079504412) (lf 85772310036618) (lf 85772310036618)) (node (lf 5704851525) (lf 128649974579258) (lf 5704851525) (lf 5704851525)) (node (lf 110621361574202983892762670) (lf 134702926594110) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3441023) (lf 7231862355198526914592) (lf 3441023) (lf 3441023))) (node (node (lf 11208532131) (lf 1116998268757737512) (lf 11208532131) (lf 11208532131)) (node (lf 5436465227) (lf 139646433149000) (lf 5436465227) (lf 5436465227)) (node (lf 2089211) (lf 747682203089190920) (lf 2089211) (lf 2089211)) (node (lf 1008900883859898412) (lf 891820490707484740) (lf 1008900883859898412) (lf 1008900883859898412)))) (node (node (node (lf 1138699) (lf 1117012563684425818) (lf 1138699) (lf 1138699)) (node (lf 7449468971) (lf 12885426234) (lf 7449468971) (lf 7449468971)) (node (lf 1794139) (lf 134703730999304) (lf 1794139) (lf 1794139)) (node (lf 3408169) (lf 720652911562194956) (lf 3408169) (lf 3408169))) (node (node (lf 1220629) (lf 1053947873035026456) (lf 1220629) (lf 1220629)) (node (lf 35738356244535) (lf 139653681234026) (lf 35738356244535) (lf 35738356244535)) (node (lf 13134604257418382426180) (lf 1130512368456482842) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3318163) (lf 81371243085844) (lf 3318163) (lf 3318163))) (node (node (lf 103914386186381) (lf 8043735265026314502172) (lf 103914386186381) (lf 103914386186381)) (node (lf 98530627489893313900199942) (lf 1144034160575987770) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023651) (lf 134702925987902) (lf 2023651) (lf 2023651)) (node (lf 1138712) (lf 972865486348484640) (lf 1138712) (lf 1138712))) (node (node (lf 125905692565637) (lf 1144050653250650152) (lf 125905692565637) (lf 125905692565637)) (node (lf 5839167571) (lf 1144050653250650184) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884832141374) (lf 90165322481672) (lf 1720444884832141374) (lf 1720444884832141374)) (node (lf 1138774) (lf 972881979022901310) (lf 1138774) (lf 1138774))))) (node (node (node (node (lf 1138821) (lf 1008906381149601846) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 1116987273641410604) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117112149942421) (lf 1144040757645852758) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326217) (lf 972881979022753800) (lf 3326217) (lf 3326217))) (node (node (lf 253969) (lf 85767678558232) (lf 253969) (lf 253969)) (node (lf 100067571941522) (lf 139650862661696) (lf 100067571941522) (lf 100067571941522)) (node (lf 6241820701) (lf 1130507969470382092) (lf 6241820701) (lf 6241820701)) (node (lf 3522875) (lf 7969885229540465754124) (lf 3522875) (lf 3522875))) (node (node (lf 84023517546408279781031942) (lf 10469310492) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 175926223028256) (lf 1116992771199664182) (lf 175926223028256) (lf 175926223028256)) (node (lf 16577781927) (lf 134701180911652) (lf 16577781927) (lf 16577781927)) (node (lf 3285391) (lf 101165136740374) (lf 3285391) (lf 3285391))) (node (node (lf 4228112407) (lf 9372062967922403770396) (lf 4228112407) (lf 4228112407)) (node (lf 12101460469257547055112) (lf 9150539929242110165056) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 8121147447) (lf 675616911396012040) (lf 8121147447) (lf 8121147447)) (node (lf 85770967253020) (lf 972867686848200740) (lf 85770967253020) (lf 85770967253020)))) (node (node (node (lf 1409359877) (lf 1035933476472012864) (lf 1409359877) (lf 1409359877)) (node (lf 129204227498147) (lf 8634031084182186917932) (lf 129204227498147) (lf 129204227498147)) (node (lf 1777753) (lf 9372063008604333998182) (lf 1777753) (lf 1777753)) (node (lf 3162391) (lf 6124985642184786214924) (lf 3162391) (lf 3162391))) (node (node (lf 927837190414745734) (lf 94563771711512) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 105015642841239) (lf 136353669906516) (lf 105015642841239) (lf 105015642841239)) (node (lf 17047437518) (lf 1130514567077117972) (lf 17047437518) (lf 17047437518)) (node (lf 3342663) (lf 6125039689778361270292) (lf 3342663) (lf 3342663))) (node (node (lf 10330573011789929414664) (lf 10469687324) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 13356277955) (lf 105557948629050) (lf 13356277955) (lf 13356277955)) (node (lf 137454725709994) (lf 137999850258470) (lf 137454725709994) (lf 137454725709994)) (node (lf 3187075) (lf 7969714100451206758426) (lf 3187075) (lf 3187075))) (node (node (lf 123158188531868) (lf 15435874344) (lf 123158188531868) (lf 123158188531868)) (node (lf 7315480645) (lf 1008922871206674504) (lf 7315480645) (lf 7315480645)) (node (lf 206716307161204) (lf 81369229328392) (lf 206716307161204) (lf 206716307161204)) (node (lf 9060286504) (lf 972868784883367974) (lf 9060286504) (lf 9060286504)))) (node (node (node (lf 319495) (lf 119856096297046) (lf 319495) (lf 319495)) (node (lf 11611234445) (lf 12214288438) (lf 11611234445) (lf 11611234445)) (node (lf 66526426865689) (lf 137999715434504) (lf 66526426865689) (lf 66526426865689)) (node (lf 3277089) (lf 6272586616372495335436) (lf 3277089) (lf 3277089))) (node (node (lf 1812127763) (lf 100059450884120) (lf 1812127763) (lf 1812127763)) (node (lf 136352328261814) (lf 126458870415456) (lf 136352328261814) (lf 136352328261814)) (node (lf 7181475939) (lf 134700241387542) (lf 7181475939) (lf 7181475939)) (node (lf 3473749) (lf 765693305882492948) (lf 3473749) (lf 3473749))) (node (node (lf 119857170497674) (lf 7822284264148849655836) (lf 119857170497674) (lf 119857170497674)) (node (lf 125908377182403) (lf 981901273039798330) (lf 125908377182403) (lf 125908377182403)) (node (lf 974899) (lf 134703463465030) (lf 974899) (lf 974899)) (node (lf 9059893259) (lf 7305658338692754096160) (lf 9059893259) (lf 9059893259))) (node (node (lf 11476983971) (lf 128649974579240) (lf 11476983971) (lf 11476983971)) (node (lf 7449731147) (lf 1035951066443415624) (lf 7449731147) (lf 7449731147)) (node (lf 893021) (lf 84667764260872) (lf 893021) (lf 893021)) (node (lf 1116987274916986924) (lf 909835988728627270) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 614411) (lf 1035951068658057312) (lf 614411) (lf 614411)) (node (lf 1433771) (lf 14630469690) (lf 1433771) (lf 1433771)) (node (lf 12765696388745191374874) (lf 134704670638088) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3195179) (lf 828753600296828940) (lf 3195179) (lf 3195179))) (node (node (lf 10182981046451145187332) (lf 5771952152) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 34638576148527) (lf 100061329965110) (lf 34638576148527) (lf 34638576148527)) (node (lf 13134604257418382180388) (lf 137999044952090) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3514795) (lf 828750302432985110) (lf 3514795) (lf 3514795))) (node (node (lf 121506840682645) (lf 9150539909450900865052) (lf 121506840682645) (lf 121506840682645)) (node (lf 113263053914246) (lf 1053967664244621370) (lf 113263053914246) (lf 113263053914246)) (node (lf 2056403) (lf 134703328395332) (lf 2056403) (lf 2056403)) (node (lf 116557561364504) (lf 7969759141945038684196) (lf 116557561364504) (lf 116557561364504))) (node (node (lf 125355399856260) (lf 11543314476) (lf 125355399856260) (lf 125355399856260)) (node (lf 5839151123) (lf 1117009263874195540) (lf 5839151123) (lf 5839151123)) (node (lf 3187075) (lf 882796790993436680) (lf 3187075) (lf 3187075)) (node (lf 15033524320) (lf 909834882237677636) (lf 15033524320) (lf 15033524320))))) (node (node (node (node (lf 1204359) (lf 1144014370239397942) (lf 1204359) (lf 1204359)) (node (lf 162730472685576) (lf 864785692227010604) (lf 162730472685576) (lf 162730472685576)) (node (lf 121510330671253) (lf 8634103167064992415834) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293453) (lf 909835981346619400) (lf 3293453) (lf 3293453))) (node (node (lf 647199) (lf 1116978477548142616) (lf 647199) (lf 647199)) (node (lf 34638307581975) (lf 15033172040) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853149) (lf 1130512367516958732) (lf 14832853149) (lf 14832853149)) (node (lf 3350935) (lf 7305586274501646270484) (lf 3350935) (lf 3350935))) (node (node (lf 100065692762246) (lf 85767678656540) (lf 100065692762246) (lf 100065692762246)) (node (lf 12953575609) (lf 9150539923744552026166) (lf 12953575609) (lf 12953575609)) (node (lf 16711999717) (lf 101166210785318) (lf 16711999717) (lf 16711999717)) (node (lf 3359091) (lf 882787995705966614) (lf 3359091) (lf 3359091))) (node (node (lf 53330676293661) (lf 1026915279751708712) (lf 53330676293661) (lf 53330676293661)) (node (lf 6107553867) (lf 1144019866924793920) (lf 6107553867) (lf 6107553867)) (node (lf 7986798679) (lf 891789696731021320) (lf 7986798679) (lf 7986798679)) (node (lf 981870490002604060) (lf 855785095410728998) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 2483134469) (lf 123154362794056) (lf 2483134469) (lf 2483134469)) (node (lf 1053936882281627786) (lf 1144008871808516140) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 48934106603545) (lf 137999850315814) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293463) (lf 7231790286609372577804) (lf 3293463) (lf 3293463))) (node (node (lf 5435957261) (lf 475160) (lf 5435957261) (lf 5435957261)) (node (lf 135801968320663) (lf 15301640278) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585320401323098192) (lf 137998642298900) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3490121) (lf 7305631310497920057364) (lf 3490121) (lf 3490121))) (node (node (lf 50029725442067) (lf 126454307012636) (lf 50029725442067) (lf 50029725442067)) (node (lf 13624729795) (lf 1053947873035026490) (lf 13624729795) (lf 13624729795)) (node (lf 7315742765) (lf 1103489672254357546) (lf 7315742765) (lf 7315742765)) (node (lf 3416479) (lf 828755800259641370) (lf 3416479) (lf 3416479))) (node (node (lf 2617548835) (lf 100059450884136) (lf 2617548835) (lf 2617548835)) (node (lf 5436383245) (lf 1117009263874179144) (lf 5436383245) (lf 5436383245)) (node (lf 16712130745) (lf 720658405899026440) (lf 16712130745) (lf 16712130745)) (node (lf 126452897726504) (lf 972878685991010346) (lf 126452897726504) (lf 126452897726504)))) (node (node (node (lf 1630343) (lf 126452897726550) (lf 1630343) (lf 1630343)) (node (lf 12684992677) (lf 12214517814) (lf 12684992677) (lf 12684992677)) (node (lf 66526426767385) (lf 16845832200) (lf 66526426767385) (lf 66526426767385)) (node (lf 3309861) (lf 693631313797922828) (lf 3309861) (lf 3309861))) (node (node (lf 10403094675) (lf 105557411708952) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909018) (lf 126459138850916) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15369789603) (lf 1130491477735243802) (lf 15369789603) (lf 15369789603)) (node (lf 3424599) (lf 891813891221798932) (lf 3424599) (lf 3424599))) (node (node (lf 15944730714125) (lf 9150449837458353291292) (lf 15944730714125) (lf 15944730714125)) (node (lf 125357547602052) (lf 1053958868151468090) (lf 125357547602052) (lf 125357547602052)) (node (lf 811059) (lf 16443179088) (lf 811059) (lf 811059)) (node (lf 123154362793995) (lf 891813892027105312) (lf 123154362793995) (lf 123154362793995))) (node (node (lf 15235113123) (lf 1117009263874179112) (lf 15235113123) (lf 15235113123)) (node (lf 1695943) (lf 1035953265466703944) (lf 1695943) (lf 1695943)) (node (lf 2007261) (lf 891800691847462920) (lf 2007261) (lf 2007261)) (node (lf 1105978) (lf 972888582535184458) (lf 1105978) (lf 1105978)))) (node (node (node (lf 1663115) (lf 1117015862219309152) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 15704342586) (lf 12819226795) (lf 12819226795)) (node (lf 14698569883) (lf 1103463281961631756) (lf 14698569883) (lf 14698569883)) (node (lf 3326251) (lf 7453250294686092181516) (lf 3326251) (lf 3326251))) (node (node (lf 954848892909928580) (lf 136347495497752) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 96114251527134608588390430) (lf 864791188845625398) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1099004218327990436) (lf 138001058627616) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457381) (lf 828752501456273430) (lf 3457381) (lf 3457381))) (node (node (lf 121506572181645) (lf 8265123215508996046876) (lf 121506572181645) (lf 121506572181645)) (node (lf 1035941177349128326) (lf 1117021358502264890) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1728691) (lf 1130514570432561222) (lf 1728691) (lf 1728691)) (node (lf 123154362794008) (lf 909828290805055524) (lf 123154362794008) (lf 123154362794008))) (node (node (lf 56628540153895) (lf 123156845821996) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698569923) (lf 9371927890719907987540) (lf 14698569923) (lf 14698569923)) (node (lf 3260675) (lf 891806189405683720) (lf 3260675) (lf 3260675)) (node (lf 15704580202) (lf 7969903275824812474438) (lf 15704580202) (lf 15704580202)))))))
set_option maxRecDepth 524288 in
private def p29244 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33d42ed85cf0ba2032c6798cdf09a212f45b98c2f05e62e8a308c6110e4e1b3430687370e2609e402e8ab5195a17741468cf319ee09d41e983eb0a9612e425e850119be08440e781d7037205cc1335159818633ca8abc03500723214670915581920984146510d80f20324130910ca2a744fc35248e59226239417988ee956b2ad489785cf0ba229fc5778a9311a233ac17982d919da0abc66081250b8233d255acab518a145460eb827d04812ad667585d111a204b41958cde9283234455a80f11281453e1308090a29b09e410751478b6e45162ec872b0e7e1cf2339c71d0ce544be89791470b9e17448a282fb15dd428605190a100d1432686481a6a297452c6618133189d452e095812918a5342666c8d09024e31e285fc05b217d181e30386d8a13709e484d5149a0a613028a3c5d114fd44be2e8912f14fd45162e88a68a25f17448978a68a28716442db514180f6174c0ab81530bba176c015801901be07c4130818a8dcb1cfc372512fa282171483b874d0e7e1a4489751418ba2173c577513f8e5e1cb289ec62b014544ee8518ceaa2731b8437b87528da71cfc36951378ba226e2599cce319da15e42b685d119820b2c14f8b3315f544d618f8cea9667173c2e88b3305de0bec5d74b338b9e174459982f3160d44ce2cd85eea26300ac847512f85220bec16f50ed818e43b2657c127024632bc86e8c828e931d2c3a490828c6318c439c860ea25b339c2948cf0a22b34140c78cd4a1eb4454660818d1985199e67c818d031e339c8518cc68a9343d402b86290cce028c2a48208a25707142848208a2531c9c33251278246044a892c2af0239448e32a91218e4e184208ec05b0239447e25c84b0a23b14a4697511b80aa028c87d81168d1f1d2c347511980fe0eba88bc079012144560c7819319bd444e69785091afd186e39c861aa047158c2ec90230e3d182e30585eea223160c3059082a21f1ab46c250b38ac642cc37c510d808e0232885c663220b1ce433b50f9a1f21992879c05722091ab61ef91028bef00d4300806b0406183400885f70d5a0dc2330c3d707b235fa301c6b70146180c31646018cc219a42fb86010c1a1ad487951098c4e028a2fec0a30c46189c2fb85fd0c1a1ac4879d0f300d5441e39386b0a20b071410151038ba6173c25b510180560902851c07b214543fe0338003022543de87b80a2a1fb1c9c31d50fb8c7643e63938626a1ef18a487ac515022543ce0038370a1e301cc03a8ce6a1df151c50150ed80f205cc84f46378e6e18da875c0550072030409390e980ce028c850d0a10c19439e38b864aa1cb151c4e350e38b9e0c7c1568308a1c301e404750b9a172198286fc193022543760b390c6a1b71cdc33050d98e72191a86bc3dd096d435639b86aca1a7191c868c7390c49433e2e7827b06460c2a866c6510349432e2e7830b016e0c441e681a32193028c8508650a18f174c862c07b02a5430e18f830aa183173c190830aa17f037408c463d8c7a1c5c33350bd8226019c85dc63721731cdc30650b78ca642d639c8630a1671d2c38f50b18ba207e603e81f8a15f01fc81b50ad8c0219a26b3c5cf1ace42ae13d830aa1531d34386c73f0e19359e18f8d66a14f19a405186010c55428e2e990a283f309fc11e41f383e6006c0fc50a5838a0802851c0e502ad428639b8622a13f0114046509d9b1641146c7509b839e083a84cc41d0205425e80b85b4a12b017c19b837aa127007401781f0a12316642f6860b8e92182c39dc73b0bb1423e2e9908d80f6055a80cc3df096d1a362c890188c131824346508b83b2076c2c046078c0e1cca844c58d0bc9421e249819d098142162c985b482c705040b150838b2241ca833d0670d1d181639686050d4a0c4a840c59f06d610c283fc30b20fb02d425a507b8b52162416685c2a0f3074c01850778b3a17ba343c74b0d0d41d625f86d30e7e1bc2839c5c70bdd41c630286a4a0df043c15247238e46158a36ac72f0da941b62e785a50be541ae03284491b9541a61b580651c0d1a5637586f70d291b8e3a586e2a0cf1d2c394506581960a32345c6050d160a92831c43120c31b4436ec74b0db9417e1458285016d13ae015802d09d541762d18445021e10ca82dc2e70bc9416613f8238847709f411d50578b6a415625f90538e5a1cbc37950518b0e10ec1f78408a09f0064826c02d06b9412e0268364a093074412c8238a08f0f7c2575031867e40c2822c07f07b60cfc1d85043815612ba820c5cf207f0b942f2503d815606d21bbc05f06ed145638b863c8a23144428a8580a077161427b81d58bb21bf4397874083a7074c0ea8580a073017c1ed8376a06f0f741d850358b4a12c2819c5890b4a170a818c07f07b60eaa817c1b509961792816c05f066e0de2815c5d906261cf439f86a28b73165c22e85b8a0530ba42f250278916172c1d1853d204b11d42ec86e320471d2c39d502183ae08e280fc5830b6e13c480ec72b0df71cfc37d468384961764341871d0e85406e2438476a03316dc2f690178e5240563a58748a027160c2ca844b0b7105460758150a023160c22c85baa01f160c2cb85b887f70fec1fe8030a01b173414882ef05b9085e0eb827d042d402e22083e5200d2e6e5cd8443088e2e2a5cdcb8708b22e6a804cb9d174a11045c745b58b0616d2803c36b0729) (ReplayFast.packedGroup 6 0xcc48ac8d4705b614a423981cb0e721abc34c850706e214048bc89c9050e018433e45078ba2018c4e441cb8c8e19dc0e5447386ce15d42b685d1232a34ca0e6c5d30b9e435c2e985cf039a0e861e684b6839b1864136819500e6014c2e985cf0146189439c86470cee073423981cb074111ce0e685d30b9e12dc118c3df1b1507362e985cf096e18641368073032a014c05186250e72191c33b8d130396141c02e86270e4e1ac416d80b51b1a0e24334822d04860e2405580b500ba01cc0ca8053014618a438b869b0c4e1c9c35886250e72191c31187370d9607348bd9184839b01cc007814502b2328468290ff2079072e16d826d032a01cc2e285cf0ba211cc2388529046620b41188b810a8a00340e081cd0396090c2f4814502b202148118c3b187a011c04a45079a260d9c30c826d00e6065402980a30c4e1c9c33286b10c4a1ce433b864705b615d42b6851b0a0e34bc8c39113038a08244138829045a0bd41218d5d167a0cac82f8d8d1a0a4614650800f0289141e2b683670aea146c16d826d00e617142e8847308e214a41198b79046215140e281cd0396141c61f90229a27344c13c8d8f00ba18641368073032a014c05186270e4e1ac431287390cee0b6c2e985cf0ba2364c84f850107460ed48bb882d046212dc12180ab012232a2689cd8f0c3209b4039819500a6028c31287390cee0b6c1d18233038a34da30cc619195f174c2e790d68c33346c6578275032a01cc02985d30b9e028c31187370d96186489b919b191744dc2e985cf1a8e0e2488f4619995e09d40ca813f23390e8680c8d7e827f01f403980530146174413b913522b208f41208243037a04fc3568d7f0c4a1ce42fc86230e6e186403980531a26327c01c83a0827f01cc02980a30c4a1ce42fc86230e6e1864645803922d234bc6468331027d45a60298509043245a2645c6250e7217e431187370c3201cc0298d1519160cc401a813f827e021a8cec27500e6065402980a30c4e1c9c35885d30b9e351468e9199233740646a151998a12427c6a34caf995e346e3568660995f353403e8caf05da45ac0ca807300a6028c08cc6270e4e19946a6807d195e34dc176916b00a6174468d8277043206fc1208201004200ac14c829f023233728cbc29f0c7d465628d91938a122de28acc27722b10e8604383a1027f04fc0095191a19e341a8c7cd6906160c7c6ad518d8b9e462669391890615462e14c830ea307460c1d85189863e34926b8cd671ae118ae051862b0dde1c642a651879b1e15d42b685cf0a36444c5be509f879e014c198909ea30b014c84fc38906e119a602981bd002207141b886691a5d32860ac80ab015e056c0ae8cb7213e32828c1c023016d46068718d3a8c5b18b4051517fa17a45fa84ec5d30ba242728bfcd3d04de35c28bec053024e04528bdc50122f30854146829906220bf28bbc01b042145d62f79173a25a33da1d2c529074942f613690bca2e30a64107511fa23e0faa2fec0530bf9239609388e48cc319846c583d51b1d45be31180a2a2db14740f9516ba2d609cc13a8d26a2d734dc1388d70a2d3429c10142d38b820b4a390c73f0e42158a4dfc2f3137d459e0e282db048608b287fc4b907d543e602982190072019a68dcd4d226a346a85ec2751a9919a628082108c7f014c31f86ef0cd208040068005217918fe02986150c7e43fa103d0f9040d4596121828ca2c709ec187516181ae064c03a82db053e051483890fd0c91434600980a321a217e265ac12d024e32d48ae8ccca2bf0c7c16c513583a244d2326c19500e619328aec05b01ba046a8adc05b02351ade34f86b6a2b301e42e882570479193617e81450d3a1bbc3265151808e096c8a7c1d103e1452e31280a2a1a70b6c05190d30289450e19582d881e700dc02980c102b601a431880f2a26f01f4657510d81920a3264ac15902ba443464a51358ba201f4129823ea247448c0d14d09a296342284dc05b0231423e02980bb010e01a4890861ca0e3035c0894cf585b608b266fc48707ea11da660c05d21350c5e1798316995b160c8a1472da11e037c0c54671a0e219c22f7c5cf0ba22bbc2f78cac8d230bcc18945ef8bde160c8a1872d0e5e1a942b390a3225e17440cc8cc106320cac54945ef8ace428c8978cad0332330489785c50b9e17445778aed14fe0b34549831905e61a8c354873f0d561a443aa82df0aae17ba660c5790ada433c1624caf8ba24542656c5670ba2054c4684cab8e9a2ad639f869091cb014c060818f0346044c87e86548c231c5c33d41538bba01ec2e981530bb6423c06f818b0102428c6578cab025a330a2b3cc510ace44d42b3912f0af215b42e8861119820b141958cdf024e2342308c567156a32b406e912f226e17742ed85790ada33d41618ce306560864670804b01fa061c03c80c9229d159e89785670c22239467a85790ada0b0c8abc5c105b133d689782b119d523962b3861111ca33040938cdf19cf032c599c4cd03752396676867d8b9e1744472456799ea18442b3839319e518462e790aa8acf33d455a8cad226e176c2b3857719da456c3088ce31666086413880dd19c2012c08180fd0842056427e81f303ee090c1308253037a321467390f1017600d411780870c3f19f4377861e8c23014c897827922ae45643088069025633ac1588cc0a2b7)) (q (ReplayFast.packedGroup 6 0x431c0ac809b0b9e0a0418782bb05320c2c188913700ba014c86783a502a60d9c05583cd00ea432c051811f1985152604d83af0b9e0a0418782ad012233aa1d7c09b012215e42b685cf04f60c2c187831f22760b1a08fc0530c4e1c9c31d91710225026e04885ef0ba6174408f8ced1ae201ec0ab802d013614a481b8d6a8137047c04d82771a79047e08f9102874b17742ed85d30b8908c60489174823f047c1184367998e239467c4231816a02bc04885ef0ba617446c983dd19e636340ab8529005609046a3411f823e02d405780910bde08c435683dd075e14a46bf411f816a02cc05780910bde174c2e885f72146055c01580df048242f408f82110a020f741b3838901860f3405a80af00a602641d28cd5196e01d401b81232141047e05a85d1015e174c0ab802b0482037c06690a3012217bc2bc856d05960f7408f8367832e337466a8529198d047e85e80c3079a02442f7805306ce180c03a80a30c4e1c9c31d811f00a6142466e8cbf053e449a1b3c3670ada15d428d80c3079a02d405780530b9e02646c78d2f074a335465b81c500ea0a7c09185491661180e6a685091a3917de04885ef19ee17dc89b86028bef024467b82750712030c1e685ef19c614242fb860387ba44b22fbc09100a644d48ac8ce1190a08642fb45c580f6431c0ab801f01be171405b45fd8122030405d80c31a0e329c86e8cf28b8b0324065818a88e74354306409b8122174c2e88ced1a7a01ec04d43af8122174c2e88cef0136350a1d2c0910ba617446788d45013744040ab409980a601dc301909e8123026404880c10cf9026604c80910176030c2e985d11ada364c04d82db16da14a46578d8c823f447469b40918bfa024413c811f074a065423985c4874b0e9408f910e874b174c2e784b7074a024408f9137013201cc0298d6707ba351c6c6826f014608b409f8624874b440c048913700e6014c8bf80a30c4a1ce4360811f0122026403983af07ba364c1168d8c823f440c0488279226e173c08f82ed219e0c3c87185c505320aec6b3807300a634ec13780a30c4e1c9c31d8ccd20e2049c67f422d86620e9208fc11f045a065430c422d823e08b430cc3df1ad108b6048913722fe01cc02980a3023e02642e985cf0ba2186411682db16da2dbc294854716d614641ee8d7e845b0f7c6a1411f812208b40ca8193023e333a116c091226e45fc04c807300a6028c31287390d8208b46b883dd1ad60cc4332422d812244dc8bf807300a6028c31487170d36189c39386b10c4a1ce433b8647015609e402e8099075e0b6c0a5800f001a46141168501048645e21d7c6230e6e1b2c645411f9aa20174158914d0056047a048c5fd075e024413d85cf06160c7c3568d5a8cfb173c13d830b063e433c67f43af8122173c13d830b063e433c1d7818d19fd0ebe0488d6704f6173c185831f1a4a173c048827b061e0a64185831f0622433c039805304e6142405182070c46086439b8cff1a1a194465a8c950345081e10380a2874309ac8524091812235b42e985cf0742024488180990ba615d42b685cf0ba202bc05a83df07ba364c1d78d331b1a146c2848c2116d6308c29482f3233a2e84143823c812302442fec3cd220502460488d270ba6173c25b809900e60f7c1ee8d691ae235ac2848331213e1994357813f8e721b02048c09107a20f4c1e7909c8123174c2e78091096d046603e8277016d02460ca809900e6014c1ef83dd22d6028c31287390d8202446968d2f1a6e0cc409f409180e6065402980a30c4a1ce433b83dd07be04641c48090823301cc0ca80530146189439c86770ada15d41ef851b07ba02cc08c8091812235fa08cc073032a014c05186250e72191c04c85d302320b6c0a58b6b019a035c284811b19b90466039819500a6028c31387270d6204648ce8509226a17f484f82191a2919a614480b68ccb0e9469e83b522b2325a30cc6250e72191c0ca80ab015e0264039909d02320b6c1d983b5029235f465481590092023a048c271015602bc03983b3076a35d464f91590092350c8b38090827f0e941da8d1d22b2323204cc099027e030406191911ad917a605190fb022904fe2e985cf027e12da2e2c13d0b9e063487a8d0105760c3a239d0cf1ad90ec62e985d1039b01fc1d8413f8b9e02d404c83df231e173c05a8099027e35b4185831f1ac104fe04c83dd039a04fc6b590e31ab904fe23980991ae204fc1c485d10a522d3a239c3cd00e602646b8813f04de014c0a180a30c461cdc36583890ba6173c88f41cd813204fc1ee80b50b9e07342398d6b06160c7c6ae44738ada0f7c2ba851b013235c405a85cf0ba214a45bc85092311073604c8d71027e09bc1ee83cd016a01cc02985cf0286028c31387270d6219948c681c50a12427c104918b1ad504fe04c813f226e460469e413f813235c41ee83cd016a02bc0398053039a0ed409f91591a7a347486782732332199c301413f8132325c09f90cf031a321a0e6c5cf0ba235146b5823d050e0c2a09fc0991ae20f741e68c91191a09cc09f4099839a030c04c910e875f0f7c6c24099839a02ec0618ca700f2026c16d80b90ba6174404c8507075e11ca283c05d04f202da04cc3dd013111ce6c68d930a5211ca04dcca722b2351a04cc1cd018602ec04d80990172065402985d1016602d46c98d8d194e) (ReplayFast.packedGroup 6 0xb6264fc6372199325e02d80b6992b09bc8844c91802a4382646c04521c1321e0648047190d322e1748266990f098488b4c858d3e19aa63dd15b18f300b41bb4c758c36194a638c2bd056e1602636c3df06f9319626d853898c33fdc8168ffc98bf0cdc62dc3df06ed316608f81468e7f00d405d873e98af1074826810298a70a641834c51897a0692132c2650bc9313e29181f298971a3c39d4c45866e0dda61fc02f06bd30f6003836e987716242f24c238dee4332610c40701e9004e07a815300252e8601081f09737011c8704b8185320b3a5b7c17321c122c602380c704ca20ae0bc808c904f075427a474b89fa0d82370c6e10ac51d1e37184748e8b06340ad80370bed1d0e19b83608e83011404a473f810e187c117473d8bb20cf6354831486770cf419d85808e73019c85d86988e6f1ac437a84be8e5f11bc25b42c9824e1a62047c04502e6023a160c2c10ae60b22103c057040d182e2e3860a81330f5404c460180b21802393c18f21d508ae136822a8e4b01d467a422d80ee08b2391c059225503ce06880f28e3f171c888471d80e2423a346c5c70d191c6e5cd90088147063c0514719831e45f238bc3d123091c4e2e3907680d7014c035406780a6019a034c05300d101b6029806c8a5f1724297452d8b9214b2295c5c90a5511d62e5847489e7161427944f58b0a13d20a2c0730289080602b8200845f01d4117414780e6051a0a5c07302950dc602c8370810f01c4043436f80b20dba1bac05906e90dce02c8372829301cc0a4420580ae0812104c0570411080e02b8202822f015408b411580aa0452089c055022510362c3840c8817161c205423380ea08ca2dbc5830b6d17ae2e385ea85bb173416e44778b9611da388c5cb20350b8e2e682e285c3173417042df8b9a0b7a2ddc5830b7510262c384088bdb171c2f644f78b0a13da277c58509dd13c62c284f08e171cbc39146df8e5e1b7a35dc72f0d75190639786408dfb1cbc37e46ad8e7e1ab2361c73f0d851a0639f86808bf71c9c2fd46338e4e18ca37bc73722dd17d639b85f48d571cdc38946a98d561aa234bc6ab0d2d1a1635586848ceb1aac33a464f8d56193a321c6ab0c851bd637b86f48dd71bdc37546e18dee1b8236cc6f70db11b1e37b86c68d7f1bdc35f47098e3a1c42382c71d0e111b1638e86c48d7b1c7435e46ff8e3a1bfa2ffc74b0bfd1bbe3a5870a8d9f1d2c382469f8d3e1c6a365c69f0d9d1b0637787188cbf1bbc32f46578e2e195a2fcc7390bf1197639c865c8bb31d1c2ec46b18e8a1762356c73d0bb11a763a185d88d371d042ec45638e4a158a2ffc71f0ac5004e2ff80128bf717ec00945f98bf2004a2fac5f5002517de06080530bed0bf616d819504da0bf21d0c05707411a6606b805521bd19f602e914c8cef172c66f46678b8e44ca11dc07d0475199603e90588cc301f482443ab80fe0eaa04ac0790129083e02e820e875b01fc1d645358ba214d2109c05d0425084602e8210842b017410a424180fa090211cc07d047108f603e823c8c9701f4810423f80fa08fa2f9c5cf0be5108e2c684228907174c241408d80f20232049c079012513fe2c584fe8853163421444258b1a1092210c58d0841109e2c684268a6f174429b45398ba214e2299c5d10a65170e2c485c282a301ec0a8414f80f6053a0aac07b02a90dee02f837a86fb017c1be4647867e40e210bc05d042d19160488c7a8c77024463c4635812231d2314c09118d9189e0488c648c4b024462c46238122315a30cc09118a518460488c4e8c07024462545fd812231122fbd12300cd060e27380308303060c2f18180845701d40ca82db045605122f7c19500ae0a7c838408f80f2031c0474379803e00b41bc45c5899a06d21bfc05f06fd08ae11582328af31704235456d899a12d21d2d03d096908ae308864a83971bbc34e41578ace010413d85cf2185047e39b86448147033c09081128083072c048804121ba08aa020c3af074a072c0488c7118f6024489b8c5b07ae09b48518c4f00aa314c0c88077023e028c31287390bf202448518c4f00aa01dc03d85d30d5a055c8a08c6d019a037c62b83311896070402080128acf024462f43a58396428c2bc856d059604f4897807b012217446388c7b0a52316c13b91310481072e0e58227812231420e5c3af044e44dc8bf856705b6065489b90f10122174c2e88c7118f614a45b681cb0d5a1ce431283a5012231d42e88c7b0a520f9c5a74567844e44dc08d4549815612da1d7c09118c10e962e886610146016441585291b150d9e31480a28463015c8b04227844e4564048822b98e2024463a83b51889089e11391730acd089e08d80910aea15b42e88c5918c231c463d82db0a521ab428d919318d9047e0488c53018a31d208dc09118b5026e05b8025023502462e7809b023e0ebc140830f0576024486790f507ba0e92048c09b075e173c140830f057644dc86780911acd054e38b86348123047c04885ef0cce14a488a411f8136054c2fe83af0b9e0a0418782bb05320c2c188913700fe174c8678549218e055c08f8159019a0d9c1378d6682a717f404d83af0b9e0a0418782bb226e17142e9823100f6055c06690c702b2026c2e7830f05320c2c18880910bde433c0a983670456089c14388b08b8b0ebc2a4811f8ba601ec0ab80cd0056))) (q (q (ReplayFast.packedGroup 6 0x14e443a84d306aa158e2b1885d8db2102240fc1030311207624a8d2c85f33a643fb40838f8a44c404187dd103a0be23f2c07f00fa1f9240ecef10b06173403f807d0cee1e7c3b284870b721cac35687e58a7e150c3d38c650f4919de25282e721110be63ee858300fe01ec17c8485091e121c3bb884b0b72120c394884907da1b7482e42f98972173433b844f05f119de03f807d0fca14fc2a185e990a6319442742f98b061734807872b0a8a1ab2041c7c50b061734249881d01062064407873b1de21b8c40a81410cee204a041c81d09261f142c185cd0f62339404185430d5a1cac17c900f0886212217ccef109720be2261cef105f302bc25740838b2e124c2c185cd00fe01e4037807d00f6151435886ad0dea1cac2dc85b50886020c4318c6510b9020e1488493045239ac79f8f0f1cf63ef417c82f7010605742f483cf0985207624987c50b06173403f807d089e207440f85970b6a1cac356853f0a8614dc441481f889e124c2c188190d5a1cac2da859510252076227849300fe01f463285830b9a3cc440c881d0d5a1cac2da858f0aae1644735881f05da17ca798c07f00fa31942c185cd201e1cac79886ac9d573aec755815d1c75399e03f807d0a8214f43e88c650fa9396e03c801700fa009c0fb82669897399c72d82db18953a66173807900f63a6289bc3d70c5544d6360913c9d733ad40ae8e34989701e403d8c4b1cb53aa626b84f08f631ec416a4e6780fa3aa4733815d02be3ae2733cea900f201f471c815b1ccd44c6056807f0b9e0c3c020511da23a1e9a74cc4a30362061a3f2c5830eee203c42691450b711ec63d882e7065633523f0c3a308e91ec66728e990f221f743b78ef10fc21ec43f981410fca043c3f747e580f636f403287e49de301fc03d849d1de13a663f48e990fb91fa63c8876f01e21fa274cc7e90f221f84012801701fa3394898876f00f61fcc3f78141021e3a62837c5a320dd44c6012801701fa02b403f807b226a120c1f6913109520c3c89b878d05f60cac72d5137a0c21fba898c025002e03f405281b522621e023bdc4510ef51e063c0906110b544d6012801701fa029424d81b522621fda899c3ef087e102a898c76f08a206742e08ec2a0c3125c2d1810f087e03c42199061081544be248869aa25b135c11483a30a5d335603c8025002e01ec66a81809de30fe42414e4b802e009c0f84c4b98960a7c74c8ef102c2392a672c0252135312e03c807b1e563a9c0b08e5485c7173403e807b05c633946254d059a0a099a796c69d0dfe13ba754c07900fa01ec72b8f2d02c23aa2895c81d05f6222a438c87105f62052893c017004e07da88ec14110d943fe2e686ac9e631f1429f88029d7b01fc03e85369cd7173487f4e5b80f201ec72d911d1d7a057c735468b8d161d3a72dce5b1e610a9630482a4a24701e403d8f2f1cb2058475546098c121cd240cc07f00fa14fc2a188191039447e17d871e9033319440c4e5f82c2056c72f4d3d9a7a1a6a756cd6b0811396e75681611cb544760ad815d1c7944560af8e70a22709f40eb8210a22309e487d510f93ba0d444e851018aa6157421850918b8e14fc2a39090a1ff14fc114873b0d1e0b720eec1dd03be160287dc1cf042143d6065832b051943c628483728bd3035c2f441e9843206fc0f450eb8192095c88b50e38b3217b286fc0cb016d437613b825321af074411c50d384f60c8c18350cd81ae064c02a914b2212446c2fc912906da08223a4c7490e51432e80e85b689eb135c27a50c3876a0ecc71f4ff786a20e8c7fb50bd8b0645148074cf799ee0dba85dce47025638ba85cc3ab0a71429616785c2a147031c72250a187260e3c790509d8096040a847c19301ae051283bc27b060d41c613d828ca0b31bd43584c2180863082318c07d04fe02da203c391080e01a431880f48bd301542f4504d809e412627e81f6a07b138c2d78580a073039484d433f87b60cfa81bc27f060d408624784bf0de21bcc369913f081615542da501b8192445a80bc2fb201e405c8394d2785da349a80cc1ff1f3d40260cc84c09ffb13542784d9387de10e42054d8f8d9e1be26c6c6f50ea5362e25085e49b0b037c0a74101820e00640804d7f894e0eb26bec3f908410cfe19f837e9aeb174c2f243658b1240a21adc35b003a0d926b6c04906720d726b5c6d90d6135a624e83f90845357636986fb09de15742044d5b87f2109a6a8c4430981353626d85329a8f06c41964d45a0a616d26a1c6d90e6616d269ec6d5081534ee2c885b49a6f137c26e80308cd30a0c3344d33a2a60c520d7c1af016d34be21e8d2da28a16d268ecd1d0dcd349e0cc832c9a3b44fc2da4d1b89ae14ba68ac01903e1344e02490e09a1b012c0fb447386e211cc0354d0782c2021a682c58b03ed3406270853299ff128c0c54cf980760e141b88cf788e601a267ac07b095612a405b801f02a933ce072814e82a311fc0a84c75810e31d40d24cf1832e0a7c0894cef8092445a676c3230375060e274818299d711bc2574ce384c61792670c4a50bc90d0e1a183410b01337e03a826d21a517be14f85ef0c7a080266ec3290bc9335608184a5030d333e38586e708e9331e13d80cb06460a32661c1bf21f242e41004cbf805603f265bc3250bc932d614c811c99530e4c0348617194f1b2c1f54ca18a46) (ReplayFast.packedGroup 6 0x12d23b8c5230ee2029c0dd880b002a00840fb87bf0f66215c71582190f5d215e02d8f071be2049c7a947bf8f7e215602e805b1bfa3c340938f588ee32154405805d00b61dc43d98dfd1e1a1db4093832b1eb11dc63b887b38f661efe3df885908b620ea3dfc445089220fa3d9c77f0ee611043bc4771901638ac42a880b00b63c9c166801500421ecc10c8f95065607dc7b7851f024e1dc23c2c36b0f7d1dc63b387850ee120463dc881103fe148442f485590160be605982f90b85214e70681291b81202e059880b0969213631e884d1b5e016c427c1211b81213602d8ddb0c7b18f4093812d1d3918f675d81231ded045e104863d022d212600f80150205210605381bb05ce06d241ec31310731aa43aa4833907e1dcc0d088309053049c0968ea0904b21640d0883290171704405478583fe1e1240fc5e5094a0d7240cc2530519205624f85e490171484291880a901f017c02d8f151c0e049c7af480b814e017c7ec880f0376202c409c7850ee60dac3bc480f9c1601747d3805b1e2e005401086b30f6608647c0828703e91ece3b387b9021e1eca405c05b1e2e382c0938f608fd3017c70382191ef91f9600a802103ed1f7629181f68d67017402d8301058118062f08d0486df184c359838906de001c03442038c02080a3ecc1bf0fab09cc10147d3894a10823e8c0ab03751f3e19c83aa8f9b03440af81468f9716b42f9447f88fe42323e4c26b041119fe117867f0d3e152a3e3d1350a951f161ac804b09fd1ed669985ba8f6305b46c2470981be423234ac4e10aae15546808535073a088c23a869505b91ba638486e88f5b456c16547a7919a24f40788ab08137016c04d47a580ba084401380b68f471cac37d84ee8f1f15043c7479d86a61e6626b84ee8f1f0d44277478d8a5642a42f5478789aa150427783c70d8e1c023bbc4db046a14d23b5c69d0d8a0f2a3adc0490129020e143806f8f62020c3e3880b19ca02b403c8017004e083c3da876b03fa07fc414851d104a07d40f38de91ce602ec77f807b1e7201fc7bf875b101602b4037829f1ef20c3c0c985e7226e3e123b5c7c700fe01e400b807d004e3e6473b8fa5048a3dcc0fa84fd1f4e17a61d98fa085c71b7421940838f621f741718e99010617a43e6876b0b861e343bb87d48ed71e3c23087cb0ed61df61f790608eef02b42d385a50fa60c3c3ec854705f63f322f4c7b11d3233942f4879d0eee1e9c114807d0eca043c78747778f3a01fc014801700fa31943c687a50b8611843cd87650f320d8408783531e2517a63d88e99015e17a423781410eee170c2d284b68eef009400b846101fe133489145e98f6217a474c8ce50eee1e8c11487870f1a170c230877c8f1b01fc03e856f0a711df66728079004a005c07f878d10ae212c3be808501e2043c717478d99ca02b4254830f099a312a3c3c07f00f621b44318ef10936120c42983ed20c21e1a3bbc2fb0f5a1ddc24d807f00f612a4241886910aa0fb4830878c8f5b3bc4230903310e11dde17685e91d3221c42d28777099a170a3d1c291015a01f416e86930daa3ee418785a50952170c42b846110961df43cfc49701e244ca3c8c2ed0ef716ac2f942e385c6020e04188068987079c27b42e385c61e4426182e70b9a1f3442d88490a8a1dec247858700f201ec3cf824707e2066442b849f030d1e7e247858700f201ec12386b103321b640c080ef08151e4626182e30f3a0b8c3d880790052005c3e68849107a02141a7835d1d091e0629e912c85c70b8c05784af05ce01e4012801700f63bc424f881e85c702bc17184ae8eef009400b80fd189517a60568027041d0b8e3ee807f00f63bc43bb848307da1e7c03f80790052005c03e835d05c61e6c4268839010a0f947408e9104520d442f442e38a8a17343c0848f05c51e063c087a28eef1ec43c885c3086e3bc43ee85a30522173403c8029002e01f4242835d0eee21043e787a3109a0d3c042858707de21d473e822910f51e7e05780ad0052005c01387cb0a4614843e88363041e1eb43e9837f0f920d540ff836b1f591dde2428ef10fba17343bb878f0f96161c73386b10db2364c078876a8eef12143d887911de2168c14885cd00fe01e403e85450eee15ec29c82e30f36214c04282291cf50b8e2c38d6b05c51dde03f8545090a1ec42e18ef10b9a01e403e879f0f3602143bb8585191e213c1148c6510a51dde21b8247033a1dda3cfc545090a16248988025004e161c1f7902309a61e4e14b85808f2302bc17cc5a509690b8e3f48d92848f416426040838b9a1ec42c187c501060be412388190f260b8c407849710261654697471f8e5616d2171cef1102a050403c807b010a3962123cce50f621f1404182f905c61c7c1238ef10fe5091e2c180ad00f201f4013807b091a050414885cd1e7e396477982470bb21a5c16f829f041e3cf238fcef10f3e1f942cb85830b9a122c8a342e38f8a020c3d882f90f22160c38f8883109a1264114853f052239ac17182fb02822154254884a910708a429f829100f2009400b807d092e0b8c73d815f01fe3b4a38fc0830fee1f1404187b105f21e4403f807900fa01ec38f885318ca213c2a18085093239640a0884b0952447c42a471f8f8a020c3d882f90f2201e403d84971d7a15140428e59223a12a4445912b0e3d21d603f807d18ca)) (q (ReplayFast.packedGroup 6 0x1e2c2ca8cad0e52405436e90730bd610c4138829f07a60fdc87b4837885a017c02d8837071e0e1479184cd1ed6049c3b64837839210b441b876c91073d841c48f5e909310744244873804600541ae4837803e005484c805f00b621cc1c48f1d099a20da439cf1f099a049c7b4442d8ee210b2405c2191f0110b621684c50392202c1c4838b10e6220a405c42d098a0be443e80b300b6202c6e58885110e21dc42c84b5085e1dcc2da805f00ba1cac37d87af8f5e146a443c36b10b1221670e83811c55220e1c2887b87123fea216c77100be10b44058e22885b10b402f880b10f33fcc1c79000885b131417c887d085a0722439c05d0042217c3f287bc9017131417c880b10f921c614f8fea885b10b4405c44710b110b6011801506ba10743ed805f0042388c42f842d06651f6e02f805d1f6a202c7d943339f220e4c7c741c9898a017c02e8023002a07247678db31dd21f6c199835f09fa10b476343338392017c6d98ee907263bac02d8e9f099a3afc093805f1b661f6c02e8ecf004600541af84fd101a3b1a0e4c1c9098a0ccc1c283891dce21c44288ec890e30174768842d84321ef2199c1c907160e24262805b1dc23bb42e084cd1d8203044148cb9197601747688ee100b63a8402887790eae1e241b5842d085e0da42da8729038e0ccc1398eee8fcf007c846475d8046005419ac35f0a3a204a14ec4fd1b51072626281c905f21ecc2358db8839301746d5805b1b4636bc05980510fce369c0c788711b7236dc3ed83d1070203142e0829d06d610b421781c9066a0ccc03b80731b6a36941bac4810f9d0cd602e8dab04e636ea199c18f06ce44f432b90ad066507266dc8daf0b82312402e8dab188e06fc0e481c71b521be439484fd09e616d44424333831e082414c810f05ae0c440d441c78392071c2ff429d989201746d5805b1b46311c028875d10ca36ec28482732212441c1ba800f066a0ccc88d82a1053a16d42ff872890e304a43f4c42b0ef11f9e2668db9070e36da3d7c34b09a613e4270887310f214ec27744c589720f942628db709721eba115c1c504551c9e39385e48f87135c29d84f08f5f13143d7439b8b760e6c35f87328f5f0f9417c87c30f5e38aa3e1c3e51c1631cc3f482f908da106c3acc5e5064a0b62393c0fd05ce0b62262c7710e4e0f94010875907161f0c81085bb0e661cd437a86a9098a12fc2428487092621c442f87f11afa1f9a438c05d0fca21c243ac4d509dd21c6060805d00b63c9c7db8f95024e063c01c85f7062609c48cb47c38eb20e2c1c2872707ca0be402e80211ff61f0c42fc4fd1a191f0e3e187e59f2a08647db475985f21ebc1f2805f20011c9e1f2805f1dd20f941c2838b1dce217c39387e51d911c9e02e8ed100b63a8417c82190eb21f0c2dd87331dde1bd41ec82730e4e1312436c0a70375217e02e8ed105f213f476482190f8616ec248905490af3f6442ac3851fa51d2e01180150e95214627e87e4909b029c648483f80460054412835e907720ec799815f1cd920ee0b0815b1cb920de0938f66904b162c2f2481b80be016c77c81231d7d203e2c885ea901b08643b347bf84c60a32315c2f90c561ebe22c844110c91d8602e805f1bf209cc712462b80be0f8c3b88e2287d30bcc84143e387020e241c383e30ee238721f1c2f9101a118c0118015101a0d8428e8389070e0f8c1f482f90f5e01746fe805b1b96179c3df88510ec2221c31585bb031e1ccc37a8824901b0e241c383e307d21fa4059805b0b1a1dc46e587af0bce12bc6b4849d0bca1ec46ec8073032618ae02e8dfd00a238b43df82730c551dce02e8dfd00b6372c2d685ab0be21efc3b98e168fd302cc2e785d309651f763ee8da71b2a05746d247dd8fba366c0af8dcc8fbb05840ad8d988ee311ac17cc0a70ee20be440d85c10fc61f740dd87e907120e04702841d0f2e20da3f4c5c100be01747d1880f0ece148c3f287e88fbb017c01180150fba203470347dd804600541c483810fb920ce3db8e06904b123c260447380220014239481b8d661db2261c543098520461f79080901b0e241c7852306c23f3a3eec85f1c091f6e02f87db07120e3c77247db80be36cc1c08db08f2f016c42646b385f217043cb86b30f5d1e5e17c85c10ee21f6c3ee879707120e3c02f805b1e2a3f3c091841d1dbd1e5e3ee809105f21f6c2e085890166203441d810f095e127482d883f014e016c0da8797033a3bda3eec2f90b8201746fa8811101a1f7441d481185f2170402f88110fba148440d836b1c0d1f7608782f90b82016c6e047db88ca0be23dbc389071e3f3a3b9c29f10350be641287730a461edc3ee87db0f66005401082f903ee20cc19588549067086419588568f6f20943db47dd8fb620943d987b70ee6029c0dd80150042215410c87dd10ad1f6e41287b3014e0be43ed81bb106637923edd07b00ba37f402d8dcb063e385c14f87da904b1ecc3b882f90f5e2094431c31f20d92096053805f00ba005401081bb104a0e244368fb510c61d9a412c05f1c46209441bc5211025209605381bb1bca017c711882506d620dc2908876906f0684290883690db017c02d83891e4a049c7b6486987de1022431c523043207dc7c8485f8a460d8242dc32f19f1202e02f805d070e0e4c6fc47bf80be38b42848e228ee31dc43b647af8166) (ReplayFast.packedGroup 6 0x43e40df860f0bf242d41a680f51ece10141ae474b8ebe017c73680bb00b63be4067805d1eae03bc40d8037224218cc87c80f51ea210143a58f67071e3daa3afc05f003e05643b04739880a03d20a9c73900be18a442681531aae330c2fbc4a30bc9054e40683e506360e3c42687e70e72036c09680c100a221c40c78153063e069432a90fd1702028a0a9c739109a0c6c406838f11ca036c43880cf0fce04b4060803701de02c402f85f706221d7c20284a501ea062c317815322aa18dc3098cf121f23e1a3afc0db063620341c78739109a239443880cf031e04b4060805f0c520144011801506ba10b47f48ff50bca09c414f83d3094643dc1f2875e91cb017c314805d00460054695881f1f5921c602f862900b6008c00a8cd3103e3c722fbc12d018200dc02f818f11ca068c2fb829f0caa08647f486331f0e03d4202874a901b21343f387390636036c02f805d00b63f647d98f23019e2034188831f10e22392406c05f101a3d2402f8d830c52007c2f28ba1893e4232406c05f00ba3ecc09680ef016204f40c09155101921363f3831b01b604b43b147e781b6017c00f815902b61f9c0a78f488fcf036c0ac831b071e0e4c0b0873900be18a44268e8f193a3a5c3c5c8870bc91ce618d80db025a030402f80a7002a178c39c84d118ea1f9c0ac815b17421e2c870883a9743017c74a8c691e911f9e18d80db025a2e823c5c43700be017402d87e718d212a473c8e4f1d0e063c2e0878a98eb0c6c06d812d02c22e8664887628f7f0bcc40447398636036c096803719761efc0408161174231d41f2873904be21b23dfccc31976036c077805f0f7e060441d8e9507ca1e823dfc5e30bc2017c3148cb70f7d1ce609680c1006e02c402f805d00b63ecc7918f491f1e063c0ad82190bee1ce41888299053e0c1c7f54cc38636036c096805f1fb20f943bf4cbb803e053c648c0b1014e0ba46484c75831e030405880a718ea1e841218c9185ce0a325d0c0db00be016c78a8f231c9e0f945d04c69803e05bc0a74ba182c21e8417485e30bc2017c31487b28f7f02c405387be90db00545d047b38162029c65b828c8ec3053c41d431b80be036c703831b0ec2377c3d98e210972017c02d8dc5031e033c090811521fa19540538015018a32423b0c761065621b23efc5e706191d8602f87611c4617043ef81b105b11f7e05385c48ec3017c02d8dc5024a1de218dc0db00be016c6e28e0701de008c00a87b31c420c6c711812508760e3470c885f09a21f7c3b08e1118d237543f38d6906b931a602f805b1b8a033c02e8df919e218e485a8c69220a09c405380151972367c458808d04ba37b41218dff037e1c9265cc03d02be03d2634c05f00b63714067815902f203d401e8d9e8ec332e4193805f00b6371406780b100a231a46ea8073060e0a643b08e2519760f4c0bc90f7017e367a65dc0a7036531a600f8c689973017c02d8dc5003e064c6ea8c6982d2053a3efc85f00be1f7a42fc023002a12841ae431b80be1ecc06d805b1b8a0c6c09084cd1bbd0c6e3d984cd06351dd62f2832705b10c6e3d987750942036c02f8e070f6612e46ef8e21018a0c6c3efcc6910bd0c6e02f805b1b8a063c067805d1bf202c402887df034a195487e80a319e20a6418d8e108fbf017c00f815902b61f7a3bac77500be008c00a835d069e3862648c1a502b205848708d9e991f15ec21347b380be381c02f87b30af2388a635c05f1bba378c1c08dde98cf053c6e84c4b80b6370c1c08dc88f7340fc16c47858a3a204c03287850f71312605880a7196e338c146416782ce4382623c2292019222e6d78edf07123b82443c023002a10641ae48678b2a16d2432c19f098d217e31485e4900b02cc05880230762430402047eb80be1fac393c72707161fc61c48fe28e4f3f6c262c3931fb110b66c181c9871e35ca06dc1c9085a036c3938091100a0e241c2838b098a1fc47fd44c5898a3fea18dc31b060d20160e4842d01b61c9c02f805b00421f6c402839107263fc4791885f025620364068f8e900b017c0489001071e20147f9484984d643ca41bc21919851c9e06d842d0392017c39388371c4638841c688051c3120de39388371c560e044028e1c906f1c9c1c38383100a386a404c7491959201626287f189a220fc00f801502ea03f23f5c05f1c0e38341c38e0a8fbf053c6ea47278166440a282c023002a16342c58360898b008c00a841f06b9036e0e4842d106e036c2648505070213144248e04898b007c00a90990e4e007c00a862709891c9e00f80150b1a040a282c42d0992072441b801f002a18d46398e0b098b170439340db906e017c71087eb01b620dc02f8e070b8210dc40285950b6a1ca436e843107ea1fc206dc83700be381c2e0842d099a377c062805b1b8a063c02e8df918d6319c02884a9110e131443288670b2232b43958729202a41cc2f58271053e0f4c88d9109001a036406d91290e42141410444c5906e017c70385c1100a20dc02f84371c0e10b42668ddf0b8216542da8729202a017c02e8df91c0e1314138915f1c21131621684a9098a41cc40444c5885a12a40e484c51012221c06285eb07a61f7a443c05f00ee01cc70f84811ba91f7e02f805b1b8a063c02886f70ca2017c02d8dc5031e007c00a80fd02b2069c17987de8f1701443ab87890ef2)))) (q (q (q (ReplayFast.packedGroup 6 0x14ec27a478581ca456a3c1c2f50e251dfe2478d928b73160c2dc439b8a260e6a330c27f0cc1192e13e864a8407142410146c98d0a1b223bcc5c70d39181e30390128eeb44fc2db477388c2170a3b8c3010f951db60f385431ff91da613c8214843b079c2a1821d1ffa19be37d866e8ecf00ac00c81f688e71ccc842420388e6080a3b0c1c50f911d7e02581048ebb0d5427a40b18162445479b47598942108a3abc59f0b2a166c61b473981d611fa0fac25309fa07440fa46b3922a01944f74163891a058a307c4e50061008e2c880228477075c11d42c98326049c64f82c88af3245c49481e71279141606581b303760a341d8c4a320510e6e2b785690aea15ec845833584f2084217cc65d0cc5054e03980d70326434206dc43f088a112c60140a3a07e06ca048c54109dd01762c984d50f4616da02dc541203d014628487d4802b016c0a9801500a201741c583891e4d017602d8dcb070e3722028c05d002a054c048838505f2016c30880508123005402d8c4d00ba18440a980518f16014202ec0a30122210402d801502a6036c02e8dbf1b92005405180db07ca178c2f0805b0c2231243d98d9705d205843d0405d9082178c2f0805b0c2203bc02e80370712014478588511e0a3bec41480c121f2183c30d8c490f6639441218d0685f3016c2828cd08123054c00a805110be028c2e0801502a6016c02885050c221ce2028c05b18960e141c48f1e802b0cd402880a302a600541c283890b820be404884c90eb10cd63b88050802b005402880db01460cd40908579099a31aa19ac0510ee2014405183350b821e2219ac01500a2054c06d80ef00be01742d9881308d2128421385710af6146a00ac051086e028c06d834b002a170419a81210f120e6c02880a30b8211ac19a80db00a2028c2e081210f1210dc0a98779085e16d439586fb0ece217c04885c10a0a0d2c3c2878309861ee43b4433581b6054c00a833507621d7219ac0a3066a014426685050b8211b442086b28e9712241f884088763048c6f14335900a186218dc72b09120fc418d4023a12e17aa00ac15301b6008c00a83b102420cd21d8c05101460ec42bc46b3883217921d8c3b102a61acc26680508d67217c1c48505014e005430c8d9b222e40a487043b182a60e2402880a310e60ec4359874b076a37823a5c4610832141440287748d6710643598805108220fa359c4190c3217043a543b18762008c00a86b306bd1d2e28287588763014443984610832141401180b307621ce63ac80a28c0b18142dd4727a0b2131a359c15307ca21641b5851d10ed18ae0f884fe87c716342c48462869b0a6481b43338a9a0c7c3ef431b8da6102217cc5051aed098e201858080a3036c02881230ed902c60b0815b1cc1014606d805102a604943f4405184c601440a98e2b07020f9470e877f10be1342028c2630146054c06d8e2b07020f4470e82f90636217c05883e30666033c028811321ee18e40388001216a0d346d043e398ee18ec05f8c491b410cce18d801f03260ccc6ec84a921190cce0a98e2b0702387406d80ef016621cc6b484b681630a6405180db04c638ac0a9832b016201746fe829f1c2e0c3418d83811c3a217c3b980ef00be204c28d88730af6108a18dce2b0c561fd217cc05d1bfa09cc716426382a6221406d81211bca31dc31d80a70046005413181b51082207a150c5710afe0b2a131c0db014604846f28c770c76217c13183270bc9098e42f815301b604846f28e2b014e06cc1318c770c761792131c15907a201746fe80cf01620144010817902d20ba46d08dd9047201c401e80bf0326380413581c519be43346298e168147036c05182630542048c0928e0c8543098c0a9805b1b820e2c78c426381b603bc0518797014e13340dd86b308d507f62b385e48147028c13181531c160e0470287eb086e01746fa805f00b613341f182f910fa07f440b82c105da202444085f11c1e0b1c284857d0a3621da0fec2f910fa016c6e0805d1bea017c14f82a11c0620242da88810e5617c437d8e0f0a121ebc43b40a384c6382c0a983d101b6016c6e080cf00ba37d405880a700a2376c3ab818f018a0f943bf831b21fa33c40518e03053207f41b3865703520694188815902b60c3467a8dd083fb01746fa81fd0ecd0c6e02d8dc1031e007c32a81a502b2056c63342638636030405d81530712159c053805f002a1fac42b8d5f1d16220c44385e504c620aa18dc1530712017c02e831b10ae3e9c87c88511f010c6e307831b01b6054c1c4805b1e2e033c85a80370046007c00a835d069a101474580f5197205640a78f448637054c1c283891fa5054e0a9831b099a0ccc02f815300b63c5418d8fd9086e01747d182f907ca21f439382ed053e0b0440b472780be06647e383230f6a20d218dc31b00be1c9c199c15306360ccc06d434d814e008c00a90e106ba056439c42d385320b4a199c0ef0656455c059805f004600543ed834d06960d741af8d6909fa147427c83ab066614cc10c87c10f760e8c63083931ffd0d3643c839307223fc20a9c31b01b6017c02e81531ebe3d5c1a6874b04c23d4410c80a7002a438402f8d030c52312425187bd07ca3daa3a5c0a7002a445a1a6c05f00b63be4067805d1eae03bc40d803700a2008c00a8e6d00e202ec3af874b0c3a021c121886d1ea2) (ReplayFast.packedGroup 6 0x115c4754bf5a18242d422a843f17992e4e5528a33888e2b0a480caa9088e2b1a45bc45308be240245ac8b51452117c45b48b5888e112c45a4a27944e114c21e8a28944f28cc2238a2690e321c45de844717e92e165c2844717252fc65f88453087a2f0a5f8cbf1088e2ed2865c353192143065fb890708922efa85ac8ff0876242a854c7e3016d23a65c38aff021e23a284cc48b17a5425e26b878e9f2f122c5694c158b3230526bfc4a31afe120a7c9cf771f2614a47cb508989a212ac0d75075821e3c62835c0651be13e1e7c3873aa053166c81485ea97fb122c24a8bfca0c3122c24a8aaca0b30d442614dc387e2370a3d9c4a5084519362c187b28c1f034432644e389c6183a82ac5971a6540a689c8432a047158423b501d8a76079c80e4d3389ae14ec69947498b221d22810c78f15390b8e17187288d471a043514ea99d5216ea80ec5b51d53407475447478e8e1be280bc07f23053b4e1aa84391da53ffe2908acc9ff71afc380433d867a199a7fcc547144514b626b852c983f172c2e48c1e8dd307fc286452b8dd214aa352c6410d493fd61f287369fd303bc2064a498a7a29225c0c58517013d9e1aa874b10ee13da749c34f1ff63fe41da8e9291f33d9c5d9844511e921464288bc5087e23e27dec12109813ee62c187da9f0f1b8c23b4f698342091a7b3c44108b624027acc44d20ea4142362c34f07ca11343624d0787ca341a7abc34f1a053bb677684829ea700ac01784029e9302ac25a4f3f8b8e172461c4f3787ba0eb2799c34f20a12fe624a8bf88d8b41d43a543c787e20e8c226834f07ca10241e386c50dad3cc609e8180946f151429e8a36940b14f42a28a049e47006c017835c97f312442458bf89e3b15546814c5389222eda613c5c9184d291629e8545148911ce36c84729037113c62945578ac2155c40d4bc1980a11645e04b959e3a2e5278fcaa715b6113455b4f1d88b22e12769c3ef1a05036e78e84511da6241c06d8bf69e3b3c7c6298f1c9e3f2fcc6018447176d3c765ed843b18213c4e2c885970b262cc2786d15b058118ae017801d09ba18aa785c44315353c161ee91189df7242456d8ac5088a234a77cc5cb0b922b3a779c5970b2a297a777c46b08413bb61ee84b49dcf3b9c461844515353b9e22d8441118d242676989089dcb160c3ea4ed388ba110c22c88f699ab02940dd8cd492132424225845f1789242647c844712113b462cb8595160506260c28189018e06ea767c0b5095d294e29e854514a5341e22d8d0694a314f42a28a50907b20f42f64ec9995a1ca480a8d929d5b074c0f84c278b8e172c6134d6b8b9635aa74ac339215d01762a1805c9cdb066c7364c1d8916124460e4e9189ca1602747c48b15913a06740893b091a2b22740c487092624e273ec3e5097d39ee2c98595182d34b62c18d2c9cf340742da4e6b893a0fe42108d691cc30ce472ec04d06bd394624c84911315261624884991309263624884991319393e2488499127537fe24c893c9bc312741fc804f0096109a64ec547193a42a48714bff89162ffa6eed0af050e31a26e6d0551a75371629d90cb0f31370e1fa8bf69b77150c356479786a61e5c42ec85d0e0136c61f78c0e9b57083c28d4da98a82366e1aa8d029b3311341a984089b2f1bf43524d938a8e16642f54d6b87e2340a6a1c3551ab934ce0f3901e99c70d5467186d7081134be063808c9a5703c446a4d1b89aa164c80f4d0d889e2b5a41fc4d90a8e20fa683c1a10e4d341606581b29a07161c75641358db6190c09a4cf995e2151c5744c4d989a2a5a67ac19f0336232a676d0ef141133962d08585228d32ee6348cba99c71bfc3cc4cdf8b2616da661c047012932ee65c83ac98d300bc00e8c68997302d464fc0ab0519327626c85470a55324626b85c91e5931d604283c898d70d540484a498a8215145244c69868e0ce43154c6786ba13fa4b8c495093212444b849578932255a630c19f0e79314e21e8abc989b151c5484c4b8122407469d47f59aba1fd23c3c3e50f0d31262a0805c867b0cf43aa4c378a761ab25c0c5c909ae14ec278c1d509e12dd603f83fb0842108c19c80f900612dc62cd860a913b067c44e49ef9a8a130248ac2e51875239606f80fc910f160c2c28ae2908f00544234845802a21123d9c5950f652216016801d02052206846818890fb14ec68d487985b2342a43bc6d90e0121ce2d5851a9027204c3a748058b8e2012438c43d1585217e39585ba90b317046ed4857821e41aa428c43b1579213680a8666908300740fb47498e9216d241fc36b0a1520d62da882b8b2a2b1a40fc35320a1206e6a18408902f16442cd8ac4902744fc656480d8b06161c55b48058d5a1cac65647f58e5634ea3f1c0150fc51fae226843915351fa60d0888e8fcf00ac0a747df96e2151c5ba47db8b8e164469647d5a28a16ea3e4c5910b2e29b23e0cae30a762bb23dec5cd0b9229fa3ddc5c70f73172457747b3888634b2228c44f08a2234a3d7c19f0e4d16762ce90168f43065466f42c981820b221b7c0c306dd1e1e1a887868bdf09c42f74099818602623aec53b0eb91e760658cec8f2f14ec3ce41e9807207a23c5c3d921e11e2613d90de8e8b04b43a2472584da1c92116c3d504591c8e137872281e704b4079471d806a1c72346c5830d1907d602781f489eb)) (q (ReplayFast.packedGroup 6 0x268e1ee83aa91631d545a4845316b11d562278b968e8b2db42a38b6a82ff42bc26e833909fd022606d8745050e127c0bf880d090a35346138a530faa02223a2c287093e05fc2428d4d0e8a2b6c522880d0fb51d1640688b121e118ae00d802f18cd05fe6ee8c6909b605e463383ab003602d411c417182e23b0c6dc81271d4505e626d853482e305bc6e5812d1df905be09081231bc9005600a858b05ce05bc25285e50ace0c7c2c582e7094a17942e985d11bba01020b7c01502b205e4315849f094605fc0bd817102de08ae14389c282df1214406831109fe137426f84db050e05bc1cd846304563b8c7a38fa91c1a3d8c3a28f8282df42bc242823f063e2034188839b02de08ae5e08b3f18523c7a0b7c46d04561d54613880d02de294c3ea89a282df20344588adb16e6290c0b78a38916328143ed47559e8238047ce8f5b1db21d1610c87448d8b2dcc503422b9eee3dd47c98ecb1e7608ac7c4462b85ce162c2f285750ace13fc6b6831f00810f1e294822e874f179423680db0c7505e600a828702f109961a283aa82f3011c80d40b3a2b60b1a00ac1790166129400a858b074e109c132857b09fd0e9e0be8b0884cb011c2c580b3094a0054213857707f209942a4911684a31294777423787f63bba0bcc58b002a02cc0bc846b094a10840f8c5770bc905e605984a5002a05f4235842882df1b1451740b3874e128c05984370b1613440bc8b0881670e9c05980150a3a162c0f884ff0aea137426d85f702de094411b8af114a62ffc613880d0fa908de1288c27101a18ac528874f152a2ff41e3860a83e302cc02381f1005e08da3a7c757182918ae4048a250c560bcc866462b8b0615143ed849509162d5a1e3cbfd16c20bcc1e391231a05183e136860e84a315ec6bf4237874e02cc28e858b008e07c426f82511612011c0f8802b22a2100c29a804703e2078c04085dd03a6163c11b42518946174c2fb88b108d2134211bc23704a216d457842518e521b745638ab915d620445544237846e433454a423784a22adc31582370bd518ae3a787550dbe1aa43488b6716f620445a84251995a2894404872b0e520bcc34086dd169e094429f8b6516f220445af44b3850208421d3c0b309660e9a307c2db0c1d12ce0238f49222d0e9e00a83a7096618ac2c584ff0af6127c2e98f371682120a1d3c4b31a9a0e9c25a49a39346295259acb8305de2cd2259c0b301920a3405a84b28c5702cc00a862a985321c429f88048457034411548839106376a059c0150b160ba405985f70aea098427f40b38166136c26f8c29011601e42588bdd04b7127c61840b381b6005427f825b0a6a0ba428e858b016620562e98814986310040a68bf99e6e120a5eec7e3006102ce0598bdc878f370c6d840b397f202041e38bf9016530a6174858b1612036c2c580150a3a137427f825b0a6a3cfc1748d751ff108de83982f3046d02265548c29181a30c40448c389ff302047fc4f3f8102121424f8f3e878f0f1c87150cd8fbe008a7fcc0db17f23cfe05990e3219a0f1c67cccf915d90c6e2a38acc81672b745ca831b01652e3628489ea854b16441528d3a93d327641f289e8960f16bc57d858095fb2bf45834b4f8e561cd434086a904a214fc5c68691169d341e1798af29387012480d49c18922341a4dfc72b0d0215141264821938626fc4e047778eee20825cbc45916852d865cb82f316c132ae16389e781d216024f0c9e10e96279a626c0a906152dce540822915d9268e61c8229170500560248015203522ee51889a3149e22ec8348a3e968305bc2f24a25944a008a57dc29315f5289651287bf1426151c50a4a259ff2289259fca271e3d2bee14a803093870bd417d89c2816730e45f78f3f0166303200ac2e90b16005457d8d6d067212946ba90ae961317dc16c8566898f12442634b0796820bec58444c787ca131a57dc2e90b16211c0ab85e4908f127c89548459f523e0c10c8e0c90633f8c7ef8fa91f963f6c7068fe71e8e09cc284819501311dae179907319560b821e3ccad0046202439982f30dea1dac24883c7097d2086011880910620bec4104831960e151c5824821967e151c59e47df989a2a4a3bbccad10121ca417982f5202a2bec6c98af88ed71f7c5b943c78b8e164440482f31a5a0f9429e8b4e846f2dfc2a38b7a816714f42c383e50ed5022629e83c6802b0124174858b0ba2136c6a685350eee17dc6b68237094a0054059846b16e900560448079016e211c00a884510621efc410508187ea420288ec4a507f600c407c842297bb2fe48788ada978344745ee8bc0a257128c258512396c20d3c5a8511f94e60d3c5384b9595720d3c554431b8b762b4c18d8ab895ef0bcc17a8af697172e2c5c78b97089a2e925c5cb9508a6113c5c5511d97de30342268c3097bb114c2278bdca22b114c5a248f985e60b72473c2ef11cd1fae3f588f8967301340814b0196720bec5804afd85ea0bcc57e51038b5243ca071c4a31875038607080e30b0143ce14a82c2a1df42340c050cda1de433440790f1954e2adc3628ad0a19b2aa48668ad2a1df2b6c0118adca1c72a345428a8b0d8a2a1a866c6c5157130ae4f481ff1855430616c8f0ca16b164c60b4e7b8b6e32b473d481d8b0610f440e481385d217442fb480f9026203a5ffc49517fd2e165c2843d170a) (ReplayFast.packedGroup 6 0x2d062e98b4096e7190c36d4b6d8e0a1d425b3c583093220123eac58309321f525afc04f145d2d26068818d028d077e11e823903be14ca203c037080d1ae636986b89683127c61d468b8b361a2c333483990720c5a59ac4910d590fde06783f7086514be114852e961317343264a4f85220a8a2ffc503053617fa171c2e310cd29162be856f058d28fe14882ef054528ee64784fe8a5b14ec2964a318b9e20923ccc53b0f31289624e8d7c8e33015487b436f871e00ec034400f824e0dbc1c485150e32003c0018cf6944716146dd44bf897e36348394a1f89161a6a07fc04d209e03fa50dc4691ac5272624a8f32933701341ae48d7891634b245dc303016d13060cf8493098122ce7718e0d02463c62325c5350c96146a427c48f1eb115ce2b8857301d9211e2488e8e8eaf0bcc305473f891235aa2fbc2f314e10f068678040846f0b9c0d88cfe83fb0bcc46b41ef892a314a044c4910c9900561e082e90112162c16c80150ace17da00ac7e307820054174873f0eae07b404481fd19aa07bc25282368fb742bc020473f87820ba40fe84a506ae162c2f28b6d0ba642bc0ab41fd8a3a022416c83c105d2162c0fe808905b20f04121801502b2127c25187db109e094c888884708da1cfc5c58bc11e3e1efc4584847a15e4464016909d108d213e24f84a316821f6e1748757209e2ce442387cf0fb5211e3e890ee8e7f3efc7ef8fa91d1a38347f3826b038a14a439f481d966a2ec2407cf9f0432380a3edcd4d0e8a1ee626f862a8eaf099c27f828309be136c120474f8eae42d23a2c267050609021e0c51d0b16022442383c1086e2d244078b090e8a1d3c5288cbb15e21ee43ed480f8e8a2fd41e047b987f235a43b5c16d09051d161e0874512011d3e3b58b668e8b2d241e08437108e02242c5874f16121d143b5cd6902ea13423a2c08907822d9c3b587450f711f7e114824a8e8b160c404880f05e61514402848b0e891ee63df88b28ed72a447648b928e9f0f04044872d10e2289c29f8b850b062014404880f05e6151c24a8b5c8c7b115c22988c2878314741e045578c7a376c4278dae8783155c5788a09143602242ab83c114a61ee4578876b1976207442380150e9e0d2c45d477780ca0e5a3b5c5831f2e1f523a7c3f9090605b4213455781120f0465d8557108e1ddc5288a070fb60fe4241874f027a2a545408b730ed51f6e54a8a8105e62b445748aed074632723bbc089078232ec2ab88470b2234ec39887290ce6405451287db07f2120c0a6802320e60bb43bb90c103f61f7c179899b043e29c403288be933743944e447db9a761cd4354899b0d22160c2a287db091629da07ad0b701e9266e2c185450fb6122c54548b3942a3b24509455781120f042ab8a07101a2a5454082f3156e2ba45768495212120762c58b4901122c222abc3c1011216442da87350d52160c2e38a050fb62ffc2ab869116bd155e4fc881d13f50f062ab808907822d9c459834b13362bc2459c4db1165266e2ab801501122d9c1e084db116622ee2dd87310d7a1cac2c1835706f622ec2a28aeb15522a0c2e686ad13362b1a45dc2d91175155e1e08b9515e2155c50dc80d150617342a287d5092a2ae22abca3b149e28c424a90850e561b4c8288a3e8783155c26d808916ce0f041a588b2878302241e08ae915022a542cc86a185e60c4c350901520e50f062ab808916ce136c1e088b389fe378452243c18aae0d5c044801509b622cc50d853504460f044dfc2f30e910f062c885b50e621af42c18a7d14e215144df87db0782401c53a4a1b86f616442da87310d7a160c5488a850a8a1f6c544899ba00e0dac1e0899a916716442da8729202a22cc1f489f293370b6474348b39436288c4cd837b143e0b6483488b296cf2d040d64557811200542ab8c0f16ce2ada607ccad0e6a1aa46078691223d30564d6834f1355303e543834f1509155e4068557101a171c5038a95156e2a041798545143b12548154557995a1cd43548a1d195a1cac36989f9172e3fa42ab4a1d96be28743488bff892a29ca5afca1d092a2a1a50ec5450fb5155e69d87350d521cac3698ab5143a27e424a855708120fbc508831716be06647984b97892a27e250eca1d143612548288a1e96f7124456e4b6d8ba220925b5c2230a692d9e1a78aa6945f01fc5174b6187de2f0a5afc2f305bd2d6605280ad05192d5e1778a6c969f09dc11e4b49811232e425a4b3f98d20eb2522d14f0a691d5613b85348e5b136c5a08d4d18d2319c29a801b0d0709dc11c460f85ae3f2a1d3cc4d20e106b626d84ff1a9a14d419c8277193e0eaa044c0150112128c0d883a681130054044858b05ce12942f283a7035a174c2e88285219e01041ee9016874f162c173872d0bc90226173858b01120e9a118c1d1047d02261438a45011205ac0bb849f090a056419583231682309c30783110461183e59f8f1f10361a0c3aa423194724374236823105323d1c7df8ee30c1e3f2a118ccc1213638347a38fa91f7e3b8c7e58f19024608c2522c28714891a0e2c181e3168221c451b82290d051d563aa8b58968343740bc4a45811228e484e80891472127c00a90ee947300ac68a411b981e0e8c60c408985ce00542c58287011217942e8846d0c7617f43118b3f048a046c142823c8e5b1cb40c34a2f867200c24e1cd4d18d2))) (q (q (ReplayFast.packedGroup 6 0x4c42038b6986c6354a228cb6908a12486143892096d316242c68b690872110c55b4b698b122da46184c5d887a2f1a5b4c43d15b5099e889911104cd272e1ad8d769243162416c8c5c8c0300bc00e860092331d0c2348d7891b30d6c64c474380921d0a455c58d020206cc16c8cfb025a32ca23dc47b218907f60fe88d8914b34ac4a2488d911a22940d0819d123122964e5819b1241223645588a5033e22325b1c2f51a0d2c865908b6305de2e62595cb6916560bbc5cf4dc789222a7a6e1c479086936f62c1902a9b7717342e4882c9b6f0fbc21e840a8f37403c833900c853b08a403f807900fa01ec0428e7f1cae0e8c0a0882c816302c414e41039b6e01e403d8ef10206060424c84950f3536e62518cd69047172c2e6882290d7122c248886a991701e403e8c8a9b6f122c3f94db58a8a399a425c4950916212a081cef1004a005c081452b874614f42958474879702141e54c61892631826d9cf5d024e3c426d8c1231db536b675c8ea49b4b398c794815f1d6936360578ef108c212ba6bfc3f508ed20ee0af8e6484e320ec13847af89261eba056c0ad00de0c1a6bec49b090535d617d860a834b05740d24d6d8052005c1af4297805e00b414b4d6b8b9214f424c86ac9abb173c2d58e909a2b39e43cc4cd78b9e1792632c07d00fe319266ac26701924382669d113073614d2653c3550f3132462c988ce991f16242c6846898a7335c6698cd10186216a228c5890b1a11445554c4d890212ba102c1bf04320812228c451157930fe4d98ad503ce27fa618c58d155d30a68a28cde980342cc2774b058b1a231c582845715552eae538893302822a725afc4d51e592cf6061836e960b16245624a4f83a22d7a51fc589154d247e29d8c908e87162c2c68742920b300422e89048dd3168437448538b9a40aa421c58d10530ba467047f583ce1f0a1a2c34508fa07323f0c2c71956456a3e6cd5d0e3d1d8e2c0851b21161d8a3d4cdef07163e3a3cac01b187d1d8e14082b5041d1d1e1a784950a821fd232dc3dd1a0119660ff8a4e8ca716342e9849d0bc9194624483f109ae0d5404883a30e8d18ce02684208c3721a41f790628c070bec14882dc86eb0fd43f041cb89c214d20d5c3750356072a1f0c4a5084d0e7e2f085df03090dd60b081ca86d305840ad8e5485ff2eac59e82fb1609080e1ec820285fb0644062862c85c716840ff8a3e84e309c47204225844a38da14ece471d66057476142719d7e057475742259d4e057475b41cb9cd2056c72c41ab82be3cba0d3c1e715c5048653281e713e10426294884281ef00e403440f590a604cc0938f18806b066401a841d019f12842684081842a0844159908a807b077411c4035806a03dc09780bd189a020411b803d080a12e418880cf021203d40388c5f02421e1408e915b005606ac0c681a70ca6196432890d90c36072c5a4808708de090c2a28435044a382c1da8e08844b122c14c8071055e0ac41388e271c2a0e7c112427180e20ed470f8e1307a2089617e82250dee0bfc7dc87a8844b09a413882391be506ae6ea8dd11bae01641e882af0562374c6e7819104e24322090c31109723724090818d1b7a05141da8dc6828b0f741ba4121817a069c32990d9076a371c1ee87cf08de12043e68dbc81ef02f46268035007a101425c831101ed03d618884b9080a118483d8cd5023a36f46e5818d01a204bc07a4109880a12e418880bd006a00f4626812d01ef06ac32a863301ed00d60cc8c4d0942134423082e30212317c0408237006a051405e83110972069c329861b010e223c032812107c23ba41b4891e828b06340c78c530f0a323c75041218486014c62f8081046e02f403883110972069c329865121b21bdc134888f10521e148ad8c53005603340a28239028e0894614846f086904262c684a1189a0664268846105c6180c040823709720a746d18109112e32dc090429d9b6e317c6d983d100b202f403883110f0a456c629802b003200b4066818d034e194c32890d90c361bdc0a2865b010e00fc14e835e8cb709a41218225186104262508c4d0332134423082e30972042404082370eca1d8c6db83b51b6a0f7482f4109862202f40c781a70ca643646db8c5f02120ed46da83dd0f9e11bc240814718a50b8e0cc84d118be10dc0408237017a0c4425c889312ca25ac1718db71b660f443ca8da3031e069c653865a8f2b02f43c2915b1b4a03340c681a70ca643640a3846f076a36d421ac3dd0f9d0b8e2ca8795017a01c425c81271a2a069c32882e30b2a1d240118d3b04ea1ca437b86dd07b210d268ac59503221d24171c96d0952259c1fa82e299ab128466a4cff83ba199267bc31d0bc933560a88422993f0d7c01680fc844f431c1134c9d806a01a2414c1271052323e1c48e9e835300640d44c539d5e3ac41c48da498a30a4416f4c4d989a05840cc84a109a2107462f858d0c0632dc4454c4d82c2066425084d1083a180c2c6903f010a27da618c2391b5904860cc8556819f033c0904c299dae0ed476a41a9805a0d7a090c18f0242058401e80f581ea06a24c3cfa3053e3f1a071c2e901c5226e4c3889b0342256a607c0c518a109f60eb827d041d2ffe1cd911109fd2f0619c8f36972b124c1234b8b892e03c42064b858b26151c2f543478af6120c1a38f36822b0a8c15381970229) (ReplayFast.packedGroup 6 0x6ec719405793ce0d9c0728e3100e603a40738345190631fc13c814b0466015c2888e4080af38dc02b83d90e3a452a119c14b0cc60d9c13c8e3700ae0394718827b1c7a09dc71c82db038a279c03983450cf6452c1198e410a1201446ca806111c508ce1b380b506f1052e0728e3106ce09ec71e82771c720b6c13c8e37038a279c05a8345019a00b488290d90466052c293852908de073472149e786ce02d40728e31003e00940c681951c661e2471e49218e46080c6ca48ab87ba390a1b3c3671c7a449471d436786ce1c7623f8e4486cf39241b3867b005a0dec720811d0e3a38dc284805701ca38c40398345032a44f485682990ec2082471c81bf21ba38d233dc3d907ae22aa1b3c3670b5e04721b3ce4901ca38c40ca871d1c6e015c03980e901ce0d14066802d0056320c63f858109c2090471c81c505b619ec11985291c8624841b390e7029611bc8574921805a0f341d6467b80e60d14066867b220a439c8a5814b07b20f5c2378e41208a390a38ec71d1241272e0158210924300ac107434591e609a4015820f11e6392413a834491e738dc1398e488fb300bc1bd454d8a5238e2186c30d0bce15321e9c3d31c8900060cb805508fe049c00088e70c1a448431b811300121f62473c47f190631fc1b78e3f067601a41c48e410a320dea000c19700aa11fc0008003022643f43ecce4905fb0f4c13a9108855f38f40cb8e2f032a1f62019c32f07a2016423f885b06e2049c35b8e3b1c5e00cc08e87851c6e0abc71882731c7a01cc17e43c784de0f1a23fc0c31b290d163558e3c861f146410841d78942109a088c299041d00860eb8e3900ea073c71a8e2f08fe0a040de850118fe00841878e4302223912187c0ab0416075c0ec828109ca00bc1a28d5d061d0d1623e90b90689008671a8e2f037a009c01080b707ba39147218d9502230cc402c8039213e026435781110bf111fe0eb8e3904de392204ec09d1c6500ce1cd83d104f2030c1c4847f11ce00cc01c803b1c6a38fc0e7904888ff01646418c7f0c1a448486a83710a02444c10882151c7200ac0ec82bb057e160471e826d032a11fc71848e78712030c1e8805904f201ac3c28e3100e6239c28083711c92441c47982bb1c7a09d40ca910891e7083c015909a91cf09e48888215109238d208bc19700aa0a7c08b9109223644a40068208822f0024005811691bb039c4f348ab9c860cfc720487b824e1d22136c07504da442243cc3d31c91212610c8e3b056238da40ed15b1c5d1f663c28e308e93426c717406b818601aa391c3891b291c761588e3a8cff09bc33f46ab855a38ea32ec2990c5740dc71c46218712080a30ec3d90a120dc435a90ad196a1c8a300c60110f63872300c381070a38aa2f7c45f08b2240a0d5c1ab1d550bfe17f8b7d05de2cc2228c2ff05ea0bcc57c43e383fa239c47941fd83fa23721cfcf631bb604ac77b437395fa207212bc12b026204cc74d41e99a2e343c1df8c88839322bc49480f113f1041601781db0c560d8a047c08f124102761e884bd070e0faa047c589050e0b640e48079013a023c2c4858d05060a1c0f481051952456c664825708a2119c6b1425784ae12e409180391abe13346b18c9921be0f4402f8d5684af12e40918039079a357c64c84cd1ac504160b9810483d307a42ef8c8f09a107a622883e31ac50726143839f0392095c144828704861c740ac85890b1a0b6408081e91951095e12b80c30392178404e80390b121634144828704860b641cf85ef010e1874883912100d6086469082670a3235942808d5707a628fc1b9844b143517be2c48159115507a60b081b319f5072604e858b0b12163412185250a0207246c881e91a6214642b5cd83040b0e144e541e984321f64331865d03d107262c4858d050e0e4c16c8a1a813b0724143839f04ae072404e82530c020a1c10283bf04c31624130439f8b120b646494257850e095a130c2d91aa5095e2c482d91abd04160228104840b162c2c6804f06c50276143809c83930a1c130809d8b1221e2047c589050e0b6404e892100320a2404780c1017633ec5b78c92811f007c0128669079a027406e8cc901be33a40c980731242162c3b38d0b0072033401585df0bc216341448283050e090c0478cfb024e0724080818704ae34e418382991aca09bc38c408f805a00641e6858b0b1a040404781bb02b2324c25c80871abe188436583eb071e2da20e4ccc90aca15ac1628d4f041e348410c81bf0bdd027600f802505120a0c05b820503922484143858905b2162c3b38d0b1862357c06180cd005a0064015858d05060d8404e42058392162414382d9195203941028ce919f60e7c0ad888e840b0a1c2c482d91862358c1448b3283932484143858905b232a46188d63004a0a241418123025a332467d8c97099a1f4204ec3cd0b1616242928c53013a183407b90f906de0e2469485191ae502762c4858b0a4a14041e686370d56081442483df0a0215a42b28dab0532044c04e81970a9a1d2451f8389039121262808d7b1a6a216c28c8d88840b436c31b821919e208143ec8849053235bc81b8d4a98a7140466d8cd118a60dbc28c860d198a436c10c87d89953162416c8cb2986324841448287086e033401680190bbe114461884d09933030c6544c318b1616242c682d90366357c65981590186)) (q (ReplayFast.packedGroup 6 0x86471a8e3b01960c7c7228e33024e063c00486f722121834883836f01d638fc00380030e3207fc38b80988013007c7178001019638cc0c78d95024e01d432e800881d7000405c80ab1b2a0dbc034809f9c7e0e2404ccc451c81003600f8e2f000202e40558d9500a638f40cb80cb1c8a38cc09380991c6e0a7c41b800d1c69026604c8e3d013b36546608e3500720004075801f1c5e032c71981271c8a065c05c80530cfa09f40ec8e390a2e09b489088e68133026471b8e450002365406580f681330a6400f8e2f1c7a065c00080b9015636540298099106e38d4722800d80121bdc88487190c1a44a4001800d06de01a41048e3f071214048168e4080130004722801f1c5e02e46ca8075001238e408981f50a2a38fc309836e8133007c71780011b2a049c0658e3280d700ec1c7806a80bf0a64008810b0e9100ce008810d1039000600080331c6e09e428c80ec8067391443c8e49029a00cc71c826b1c8a11fc6ca8053013e01d488491290ec20a6404e800100be004404c8e4300fe02dc13d814b1c7902660a680331c7209ac722847f1b2a014c04c809f813a00cc71c81c51c76000402f814d013e0abc13d831f016e0a3403f8e490486390c294867e813b0f7c00040998a5201d43e340338002017c0e34001800239046ca8e450066390c04c8e3900fa141c71b8e49218609cc15981f5043238d204cce41029a365472280331c86427c35a90ad0212026471b8761013a0a6408e8e2e8133088c720814d1b2a39140198e43213e1abc09f80010736141c29c8e4900f609bc294822d1c6202640a1882c8213088c0198e431c82365472283890002081c71b839b0a0e14e40848e48840f05346ca909f0d5e44140e2826b0132392415783c704f645920a5c29f0e9102761e88d9508fe014c71d831f1c7a0abc14f826d22521d82019c00100fe141c71b8e451c82365472482730566086471a8033050e21b482f40339b2a392472282730566086471a8c8318fe027401985e504be07cc84981791e6d00ce6ca82730566086471a809d1c720f441c4847f029a370c71f832f10b6187485d84c90066052a04ec27710310006720814d079a081c2f180010562392472282331c6e099c28e88ab1b2a0e2423f909f220e1b341f583b3097238fc1ad8419094a391c0dc809c8467090c1e68d9504e60acc10c8e3504a638e40e282328567365423f862085630a1c00040f7819a38ca000c14d1c923654722838908fe32e41e6805300220acc71b82b11c6a38ec195831f1c6638f4000819104fa21ec71c80f7224209b2159cd9504e638ec195831f1c6638f40c8809911550ac68b69110840f320c63f82b1040e32e2158c243029a0f346418c7f1c92179412a825f1c7238d40e082338cfe14a44554207996e38ea0e6c38900d505360a68e44838f0f7c08c414d9c92053471b85091c82140419f8e430766425471f4153843206fc01c806b03d6197c30a414d9c8a14048898e391c9209bc13c87a5029a39041e6839b08fe0f7429c8e43066214a46ca91111c6a00e413c8211037a1da40298c8318fe26e44248e2f1c76054c04087391c61053613c80ec822f422c10840ed8fb20c3a075c769019638cc72280cd9c76000614c82b1055a0acc1558e2f000238f202bc4db09fd007e8ad8011805a08cc72080cd1c6200441e683d5003d00460088e48803f03b472140118e3a00441198e4100ae38bc722801f1c66003c6ca401f838e053400f8e450022015c71780eb1c6e1c741a282331c82142408b8e3d004a437c19187231b2a0f7465c878b0432390c35a8e350d82094c2a6854a838f39141198e4101d638dc38e83451241053600880eb1c6e08cc72080571c5e0d1438e8e490a12045c13d8e3c80231c741198e4100ae38bc2158e47019a38c400f80250022063c0cb8e331c7a13340a690df06461f420a6c4cd015202d42b684af060605340dc4011838e38f413d8011039a3922008c0571c5e03ac71b80111c76043c14c81c71c7a08cc7208055068a442431691210d3e081c18f830d1c91081e0ff836b00da36520e3c0571c5e03ac71b829f002339240e380eb1c6e08cc72080571c5e01541a28509039a44248839129041200441b887231c8907361198e4101d638dc28480cd1c6200b400f802500ea01dc3fd8e391c860f7424081cd016e15242988872838f03ac71b82331c82015c7178055068a09dc7248e390a1201d4853876081d709e40668e3101d600b400c801f004a00ac6418c7f041e08442898b06827b0f74626411187ba03b624083aa819b392407681111c6e015c717827b1c7a0a7c38e80cc81db1c7402b8e2f022238dc0668e3b053e38f41198e4107b2064c1a2807300aa44f436080ed0a120cca066c2331c820f6402b8e2f03260d1403980550c5a1adc89e90ad022238dc28480cd0e32081c104801106e201946ca40ed846639041ec81111c6e142402b813d1c5e064c0398055068a033463e8c8105320a5407683ed0e3a44f431687192236081c85686b7085e082400881bf038e0dc433680650441044613c89cb0056044414086ab041d044638e8513022208cc7208e4907b2015c09e85731c5e064c0398345019a00b400c801f004a00ac6418c7f223610ac723867d052a2c1c16283fb0b8211a2119c3df18f1044613c802b0221015e02b8e488297) (ReplayFast.packedGroup 6 0xc362cc830c8cbb123c6cc45eb8b3617aa32cc5a9023918fe29f87de86eb122c1ba439f89420e7a2a5c5690a950aee15d810a81c71744071463981763272316c15b169118562d986148ac7161c2b14295852a32aa315c53b19c518862a08f668c3b12945ba416f824a05ba30ac5910e9d181e1698bf48c0312443c345ff866e0d0421340c7818e344a1a1c58315a1059e0638166834b012c83c40bd817a069215fc02d21360ae415f83428bf30ba4341457380920ce41af401f803e18041c583870706386a00fc01f0ae60e441c68e208ae73fc41c98e18803f007c7f9454d90663f622a5c56f0afa15d4053453181f603e427145178a2e06740d0895c8a2f2274477451589220d5422787cc87c7160c34d8d2d0dfa154c3c740f78d621cfc37580f708e9071e1f1837915da2b0c2ca802315b2110c0e389ee8a231bec2c184910f1e15042ac86ac838f071c54980230a222b62289cffb201514460d088d08a1b0bbc1e645078b460dac26a81ff0a1d11fe2d08658838f008c56c8aa507ca071c577847f15c2148c576802315b22a9422c83e31b99071e23f8ae100462b6428e8ae70a461dc45768a691372164c0ff85b70e621ca438286dd154a1164561836b038d11fe561850715da1ef42a0847e8a0f148457387bd07c6070c552447f80462b641f1864c8863150c69643ed821e0fb2217d14910cd087e0ff821e880f34b42da85590f450fb617d82910d150f8e011849115b10f4e3b68d970631082e10581e0879b0a4483743c78b361a821cfc46108450376230915b01ba03a43ac436d894613421a6c48d02823e1a14dc19b062d09d624a8d42843712547ab42098b0620120f2c44b20e9070e2c284d50a8207543c7411389aa1e3a06cc49701e2181c6db40638b1a362a030cd6907f239ac3b5402380460e7c5614023878e26e4011837915da0d3439486dd202a1cc4339872b0b060f3425384ab15863be45678aef0b2a0fd484184310866065c13a87fd1002018c57385030a120db4390821f0436036414d8039038643442fc80610c72044a031c19704ea1ff440085010a3a152c5528ae10e2a1a7c894862d00c6088410f81e5053e08221e3c02306f22bb41a687350d521ca43ff880320be2a4c18983c715de1a4453f43c785da1b741bc8aed0b0612a43bd85f30f963be45678ac315ce163c53483f5086217fc219402386f22bb41a687350d521ffc401802315de12ac82f8a9313720c4c176877b0f962b9c53482d10ed207fc7d5439f86f22bb422588d0873728146964379954a0de42918ae086f32b0c2908ae706d613541a8878f0e021afc4dc88d106df11243bb436788a61d1a1a6c8671585007e00f9000868b36cc70143339eca3c6c0938e0e861b13642a3850c816716b405942db8b0a161c5dc42d385a6111c45b42d385a6112c22b8bb285a723d421e88f6858f1fac4288bb7120611245f942c3883a412a159ca390ebd0ac606581ba852f0a5c1a142af83fe043c15342a5809a315a140c2c5058e0a0408b426f9eaa3c240938df484db135463542678b0e34f2119c597045b160c8a3420f8b9a0a44390420789a614d2100c44310cd07f621c800683eb0bcc33341d9892239f20e6c53b2195071e2cf91010a1d05ae841874d156a1b9481182de829b0d0c1bb414b9542050e1aa8a98827f443c09f834f13a904fe1aa910e821b24fc55980f1119d042e140830682130bbc17d8b9081ef0ecc1db873681eb04bc60790b7184103b6068840681d702940dc40cd8d36156427740b785ca194a053c34306f5028657b8b02813f17442f2409d8ab2407a04cc19b0f6901b6016801d01f901ae55680f11271019e686890480bf01fc1ee80b6809f3c5c77081231c1500ee459803b1d3a04c46e0403b825604946d740338ae215fc162402185ce351a00fc601071e388a008c0f5073d003e1fc85911ad2109c21b834b1a29003617d8291021e112c152400b887a001a004c46b0845001e1f78355092a1022002c57d0ade0b0a001c1fd07c60bd417d88de8003000c47980011c66000c0508d95000a38f472280cd0139001600180a10009000606580008007000c1e98e48800700340018e37000b1aac00f8e2f000202e40548d95041e085406585191c8a38cc7208021001d000e003801f1c5e001471a81bf0006002c30690db040238ec006800101723654029812700be38cc37b83210011002e0028e351b2a00e4001801f1c5e000405c80ab00ce049c71990a300d6073404c8e3e800b000c00f8e2f0002029c6ca8011000e049c71990a3001618340358e3f000a19ac89486b7006601d403b8e39149e390a019cd950002007c71781271c66428c0358e3f0172014c884803318be39041c48c3d039900160018001003e38bc6ca8007024e38cc851800b0c1a01ac71f804f000a003471d832121760b4c10040059b2a01ac71f8001014e029400881bd000a00c40e683371c81002e0068d95003e38bc0038e3b024e38cc1908003000202e40298011190631fc86d80090dee017c0c983a11c6238e40a7866102d61792004c075001638e41a68200800f000c006801f1c5e000405c8d95019638cc0c7863f1c760a6418f800700ea18aa003c01f1c5e00040658e33031e391405c80ab1b2a014c37b90e90c1a00ec04f806c8007003400f8e2f000202e40558d9500a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21e655388719186112c54d486d97c623ec2258bc690cf1c945f18bc717a2165446b485f9e162a7a42ecea9038d062681c818890b7346c551414d8af615fc0a648518ef614923f1c4ab05b507be25181ee8f1316541164763997212ba1ffc7e307fd00c63f18030834b1f8c0d245318fc614c202fc7e300bd138e3f184e28e171f8c58346698fc634da318c7e3117518ae3f18a2e8c3b1f8c88e45a78fc62bea2d1c7e30c3904663f181188b431f8c86f45638fc618c22aac7e30f110fee3f18668835f1f8c0d742db8fc6417a0fec7e307f507be3f19088810f2a640f7852115360fbc2d381fd010e07bc2aa84a90e162a8453882db0e4a18ac21c87630b422f9458984d706aa0a442d185628ec7119483d45a1954215042d0462b8a822f643b1907b086e18aa2d3c1ef0aaa2a842d287710be6169c2a08aa3153616861f78a7105b61c940a585a114b51d8e3928bc506aa2c3c5eb83ef0b4115562aa8a988dab078c5c04555954207f404381ef0b4a0b6c39284a90be60bb454f8555170e25942a08c608aab1504385855483fb07f454c455588720fbc3928d9a83fb0b6c04381ef0952127c5508a9f091e173c1b287250a4215042aa869b0dfa1b540fe876d027e21d22aac541091e1c947698a2883df021c2aa8bb90a8212a40f78bb7177e1c943268bb28e7f0324049471f8c8e146a38bc54501111a563f182e7093e3af404f8565095a17cc14588ba8aab0b6c38b8aa1092a036c0a585410e4a1a6c68186d50aaa34b434a41fd97ae07f45e447178952021a385c497091e25a2373cd030aaa34b234acbdb03fa2f3228ac49506aa14542a9855510ba0242328c2750e3d115e22b885e84ff090413f85f28c971384325463f8c8e192a30fc61f0f8518863b681e70c3f18fc38144758fc612ac33443b784fe173c0ef826519fd021e54c808705b62a841db8a9d06aa150424a865110a214845f243b786aa12542d282610be60c0c13f8a7108ea0edc54e447586aa150443a8aa2876f0fc437c87010dc61b6423a84770e960e740a081df1266038c16343038a6e1c5c29a42618fc61dec2d584e11a02072c32d90310c620a24325408785b6187c04383b70a4a16ac3bd8771060609843108bd3176a2f541aa8b0d09ae0a442cb85410e4a2d8460046218ee21c942458621177a2efc58583a309ae0a442cb8695199d188631086e68dd70a442cb870a8c43194443882870c4228b40f389d684c31384680865b206209841d546e78ca22faa34ac3f51765168626a82910b4230021dbcbd117722f8c24583f1076e2f841d1877110da2c4423a86e7227e403a295c48b0a550ede3b885250b561384680877b134640c41818261805e36aa043c2db0e4a021c5e88bb517aa150424a869b0daa002c5e1408785b61c9424583b70a82021c1308bbd177e0e8c35886eb08ea1554116426186aa15043288beb10e21cfa043c3b70a82122c30f82db0e4a09845df85d90d2e1a545dd8d010ef6072c1ce82ed0446021c2b082dc8d2b1c946144261876e0d6c2e783550d2a16ac2708d010ef640c413282610ec51a561db82db06aa150424587250d361cfc37e887510b50ede30f82db17720fc41db902717c10ede5f183f1091621b41db8bdf1a021dec1ce82ed08ea1a5468e43b78916164c1db886690db31745f143b787e2122c842872b0da61b943a583b708e9219e39286ad0e5631742da461f96962d445a38b4306aa150430f873e90bf09d442f485b97ce10f45e448518e4a2d7a424c593045920de1ac87c5084d20ce04a875b008a109a416c4a901b520765df835517c5060e3f18182800f31ac43b80068e2f139c4d147158e2e1c52392c5cd14e1187e5a2843d1685021e2e59024807f00fc12281c1010e187c3924505864614122d3c4e10ba2169c2c48d0104ca191c3b1481991ba456a402c3851f5d099e1f78266900715043ef420f87de083a400c4a119ad1ffe1d891168ffb126c04f47fb893a356a3f5c53d04591f7e2e58a1e885f110c21745158a8214523ecc41d16711e963d28f7c8f9b169c2e147c785ea40623d2c5091f091e8e29e8ee48ec313543b04429894a10a23c5c78b1b590006000815f02ba3b02000c00102b639ba3c5cda502c2056c729463f8d0a18fa200c58104cb11f41ee8264818b02fc0628e7087ff0fec213403188020ffc01847878be612da3b5c07500ee3f0a3b0c6ff0d7a1c1427983970432143a3afc5c70b9a2e0a135c46b1cd507160e2826b045d1d3e6d88e028e93082456d4747937a1c8e0f38a088e43126424a89628e3b2b1c21e8ab88e3306045d0818a8e2f24245ed844511fd1c56484890b179a116c608447b8e72361423d84228d7315042a28a4a872b10ec82886b907291c4617489428d9b09540e546c1815606ca0a6c14d0a351ade2e585cd14ed1ad62c2891e85bf2ad437282df0ac21c42357cb6316a51aae37a84c082d70bcc0b543e38a820f8a34fc2f30d3d1a8626c86e8825304a46d1469f862a454c656468b914a2ae233fc223039505ae0a0848d02d519f60e081bf1f3919ee03588c88cdb22fc0788a728cd7234c4a180f1156d199e5ab8a82862f067c18b46638afa0a02330c5e309fe015c1a3465f95aa24f40cf8a8e8a2f145c5d189890336243210bc21702f1039e073909a829f053c24140bd831a02f213ac54104e9) (ReplayFast.packedGroup 6 0x62629d85c91dca165c2da84a50b660b5c174889103121e0c3c8849111951e0e39490150f062b1a3c8c10f199a210a006ca8f0b2e16d454487290d0e1cc43828a85135223045378507001a0f345488791152d286e2e48ee4942b26a40f389f4929b159c031452d8452151c29648dd91ba2b720f2c11d03c91fa667a87e8928f23342868a7a9123173c42145159122251a1a0c9371262223c286892e856f0dec1a08420839f113c28a409d8aa20272082c1cf0209096e016825a81cf0adc073417782ee106c08040cd8b0a033204ec5d5013903b609880ec820b006c08248eba16233fa101c2730405062685f818891c322bc62388be912325340d088908fd31fa449d485f88be23aa428c851087a4452428c8e108962d521d6c85110be0eb21b1c04d06c5282e2c0833b082e266a4f3c86b1dc923ae22388ea92c312644b049d58f763b924b1c49912c5272e24a8ab292eb426c85f83fd0eb123f624c88fc8ec712643b14973892a25ca41dc499092a25d23b1c4950ec511462ca859716490bfe22882fe86d3071c5448a7513f6311c52f4225844a0da441d8f2a9243164c4904973893225ca4dcc547038d2626596844f1639248e29e89229303162c82d496f8922125455749698922125458d4967893212544bc4957892a255a4b1c4911311255624a84991269252e24a84991295238e24a88e2929323342258abe9257067c18c49218b2a165c593491f9462005248ec499126524364288d68920b151429e8a2c9207122c54e4821904226f247ec48b13011b9e37388fb8ab6102247bc491151923d62e685c9142923ce174882491df16542c98ac08f5b16b43d648e9860a1f2a473c4a320b5238e24c891c850315bc2be85750af6162c8ae828091bf02a468948dd94f20bcc54648d78a8a27ea468c53d038d22ee0cf84c691531514495487d8a8a27da040c279010121b62a08b3490cf126c2f246218b9a1882019c033022d217e1ee885083bf077c29b485187f2127406fc14f01be120a3b1c48b12dd1c7e2c685d307f2160238cc44708be22a238ac53d0a822f82298c4a50af614c421147139e2e049c705408b8032022c38c46ed9ad61f7c4b746338c66108a375ca490d591ac683284d08d5f1734511464f8b8e172461946218b922dda2cec5a70b0111ee24c895488ef1264245896685bf0bec389814105be1d321bcc379154d11c608e8f188863150410443ff94b60db453882fb10110de652d8a7106da21e42ce436d80462aa20b1c1b106d904260b18aff02c6042459b41638d5e0bbc5b18b1881671c7c680402381661dc405980230106021e25682da80470de40118f05154207cc0b1402386f2008c05980870b4a16342e785f3076e127467b4379850e02ca11fc1dd047d058e08e89f71356296c54d8a9d1186071c0f3810f07463c0a092c5851e5902ce0438023086211c40928163154202cc2908379150902ce2e785a507f2163424e8ef10be61c3c04f830519fe0bac29a85370afa13a473582110b8202cc00c80f903520ffa238c163024a1d8a218c0230b4a0d321bcca711356230c1bc89f70342079c1e9861f17c90de65158bd70c422f621a6d0770be5058e5508125095229c401185a5010e16341db89ab13ee079c30f8378824b173c043802310862a840928933150a2a7c0cf85850e4a3b9c2a08b94824b12a454e85cf108624cc5388141095212642e7846110862a1454d88c307ea066c23d80b708ee037478281c70dda0e8c3278f4b1dea04940b140b79d7a11d2011caa7154215042c184330e4a008c05b83010ef61bac4998a9f09261ac435686f50e561c54843908511f902de1a68023154210cc23880b7153e124c52d89f70e4a165c42f8430816f021c05b8a9c88e310cc1a68aa1010e173c2388a5b1266163425282e7013e27dc0e39055135511c605b884312cd0d36238834d08651bae043868f8b9e19da238ca711542160c39284710282123452d873b0d1e3144176877b19ca2a8a238c48b010e10cc550802314e21bac23885970e4a1c54696447188de160c2c687251292282c23884a505ce027c39d8b150dde1e02375c433010e1634820848514b6165c392822c8047008c375470f8b5618fe270863f1a011bae2548a9c869b0c04428402394e2008c499834d07ea2a6a1a6c5830e4a0d32011c0870b1a10cc2509041154212a4173809f0ee229c42c18725153627dc54e802314b60fd43c084d70dd61c3a243c2610a4910ce461843309322a9c5508433150a15042c2872503361ab439e872b05da404c66f877b179110ce2198dc711a111c65878487161910ce4688933154e21e42388597010e16342e783b1201e29c43958729156a1a1c36e8433150a14348068a2904522f2a219c299010e163425488bb0ade14d4111900d170e23a42198b8888e3219c043858d0b9e0ec452d85ad11762a9c043858d0b9e0ec44fb8a710952426411484710e56404c2458bc288e32ad4386887d0f960bb417084711539219e43685d70952219a468c8d10a822a82468c8870e4a1ab43958aa720262a6a45dc4a9076f17cc1db8302916f07f4211443387ea10ca455c499115522ce7678306915712444b448a583ce2a8244ece4d1dfe091478743b9877222741da83b31d0922767e883bf1d110ee67458fdd07723f4a318c301015a18c243dc34b0851)) (q (ReplayFast.packedGroup 6 0x24aa2ebc5b3001a015c1688a3701fe058478985b50e561b4c1a58af50bae118c4504893833e224a2ebc5d713392bd60d6800d15df162c576c2eb0ff926764ce8869135d290623488a0933b15144ce41ad835a00324ccc545133105863ad8a2b132212a42318160911b3d8c450888c946f00344bcc05713220bac329489b88d6226a47dc8fb0d59237e24c8c748483335464680a90481131646f824082a7380c7cf8fc91ef213140a9492b973225e44958c048ddb1bb42a28a370e9614f45204a5394a63b92573cf2313a126466a68cb90f9d22867068f830432334c7d4477792fa22844c8836b0eed183e23486070c1d2b862c885c7045a267e2a0899e93a7111484349d18d0605e24cfc545133d203e4078f78923705e46a68239016a1f3a453c0a1088e0422033c0671dc9212651b8e931209019e424806683fb16040f081fc838b0e8488581c481b3274448d89d3114e03644ec4ad98af613fc20784689343249404289a094d316ac059c4e10165226e0db8fa91ec63a347f38fdb1e8e0574284889a8d47136c2d580b28d13092c351831285c71ab434482e293133b944c4822c9307126424589828a2b079c27841db842609f40ed853482c306dc7468fa91dc63d8c44681610a2a07fc44d47658aae06ac3b248899d9e435a297c4d70a5d10062d585cf09c21004680486f9e6e037a417cbf718120dac5df481d94d22072413c585104d198633084ff00f619a23ebc3070be500c60188bdc8f5716b4162d15b05890a7644487ab105e1f5c14e886e959f17342e48b7e83f307e42f9453788d635a2273c5350a6e139c1d546ed8b0634b42da883b092a1cac89f86ec94ff10d429942638676098a018c03114fd29362a08a4c945f154c278410b8b56042c2f949898b26165c4c448f1945e23c40d0898a949b1514526495f8b0a2d7a478c8f1145e257a1d1cbeb07462f52561c4951b5127b64b389ed12ad2a4e19f8532921f243c44f437f867e2a4c1bf4aa5a13600ea203c551080d2a5e6058c090a8e3032549c4e70a65028659580a105f62bdc59d4a358a8228d253fc3a9069129a61a8834f180d28d62a28a3494b32c8458082f305ea2bd2517c19d03362e92487c90f033e23c24f6c2f51295219e2e9886689e31614278437f86fe0cfc05a81de829f00b424e83a9029d1d3e3a78f1092ff13f42924855945e2152112c2250fb903164bf89ec807f376470b8e2b1b4238046f88de5018a057401f4a4f9e4e42846e54a4b894a0d6a3c5c4df09fd08963c58219044928fe24c8a22945b13145164a2b84fa05e238cca2b1be918d638c8634947b128481f4a3b9f5204ac7844a2f945e37ec1c88fae945f0e4c1c68df6945b3f6c3f88e0c94573e8c1c48fa68c13191c6a643cd8b6a18241e64a1f9be23e541c48f908fcb1f9410c838f1f19284e1ad801e90ab21546fe4a0f9efa0e247c048559f620e3c7db4805900a21524f2c9211a5921566fd8df7070237e2402c805071e0e247d64805900a3eca3dbce011c5a14a47144635915a11244f146278c6a189c1c086288a9b15343db88551c1513162628e0b070e381a262c38b098925fe1d189e4826f019409b49698d9e1b424b0c3810d69242e4858c11033a25ea3dbc7b7070238120e6c5850399256e2c3869d0dfe0d4c277855d1a050e561a7839490b321646f24959869e0dac1ca494d8ba6127c41248f786b203ec3fd447b92c211ec24c8959107e256a470c48b119110f624c843c91730fe415783390905138e81e84e30e15225e2c88ac6912711642639053202103362db872b227e1bec06642338b9a08ca438c5cd045921ae29f8ee48dd313642a386e88ddb14f4376481b99160fea3c8c5e3147519ce778886a8a1b12444bf443d891624e21ccc81b1556110c557439792de08b21b4c5c90b0630da157c3f917f107962e4822c801b0794157800c85df225421e8896855f230c148c447118d087e44b844711250796006845f10e106261778312801b071c00688bd0312003429e81e50b761cc435e872b0d0226944f88a570452093428e8a5f14ce296c1b58065072e0efc1cc41e58b761cac37d89a502421f0c5324189801a06242dd872b0b0635ac49641898a7a16cc00681890f22287c4b48a1a831300340c48a650b761cac13a8a5c831316cc16b800d03120ba44a6889114c629b40d08591092227ba0c4ca59001b06242d9800d03ca1e4428e85970b6a1ca434387310e0a19cc3958ab505220abc1b48c4711c229c453e8065043d0da61b488b91426143451e436989b207fc171850f141e0dac50842af83ca00342d987910a3a0a442cb85b50e562ad44cc8c47134d0a462cb85b50e521a1c3958ab513522304537836915220a4415747918946052a0f2c5970b6a1cac55a879111ee23842cb85b50e562ad42d9836908d60792514c0fb01f219a247bc5c90a7a23dc7724a1f85d2251e252891e8f2316cc006814b090a172429e90bc82970ba448f400d829600342cb85b50e521a1c4a38abe8297052c0c443419146079c45741898b2e16d439587290d0e160c6b583408297165c0c485b50e561bec3cc9097029507962d982d703c906262cb85b50e5600343948687156a16cc16b81890f060da4470850d13e640744d3478385d225320c4c00d0b2e16d439586fb0f861cd43548ab5031230fc47081a10631) (ReplayFast.packedGroup 6 0x52c0288005006a02042d9806708d6425401f40818b160c7c19286531bba309c02085e5090a0e6c2c88a52806b00140a5803506520c8c17e4035800a128439f858b010233dc2ba85fd0c3200d427f408180a200140a5808100ce0e5c04084a1050a22e467982c10fce084211fccdd09a1020618f832505f900fe7ed8e0d0fe20f2a002c287029601443b880050c2a0202002c051029608fc01f877102021cfc2c585b30f720a1427f82110aea00145228cf7064633cc242849b02fe09ca040c7bb12e20e6a033c4ff17fe001201fc5b3047e014427f856f063e15d42c5857b010215f41658cf30e7e040419582a708da02c44b8814b169e1f2c01f87bb079621543f2892300cd0a9e2d9823f00a213fc2b7831f0aea162c2bd80810afa0b2c67984dd02020c94195873f0296219c41290af090a1f2c139c469016221246368fb9003e25b211fc23f00a2052c3b887bb12e22814033423f847e032c194814b0b16219c74a8157205d08fe153904f1e4603fc0288285042208fc18e8f0c847f0d2c39f814b00a2162c19688670602055477c8273047d0a9e8278f2301fe0d2c192873f029601442c58867050a055477c821104e61dc411fcaeb08e60a9a11dcef11b76279a105c293041505362d7823b047a08fc05a814c850313fc1408790879724144954397940a18543dd843d04590bf6031865302fe0102170d0f31e190a9e4f08225128909ce2c88d3b0e561b4c376421f8932054e10f845f089625920a5c4db18ca14cc1ee82da82171244104405185c2042c02881530b66251c1748a5713e2298c52f85cd0e2d042e085800d050e0a9c085c10b00a216cc24f814b0e59054e0a9800d050e01440a9800d04e60b9c17e43339d9e08f217ec5b3128d09ce0a982e10b2e28143de839682a7054c170827302f2088c48482fc85ff16cc00a42fd93521e6c4d342e180a216cc15182e705d2003402b801509522642139c05104e6003417385b3128e09cc006828704e60a9e28e85b300a2003417382a312de28140e385c913110a8e2c58db9002909ce2d9815305a2015c2e8859700a2147400a82a31086264425489090b6e1ccc39a86f50d5209cc15381d909221c944f242a7951a062453c427384e621f2151c5b30a3a0b4c520415380a20b9c26d80570b16205453f41158b921faa028c153022a2974028815305a507960f281c680a301440a98955038e14f412e40518a3a054c08a87b9042601442d98057050e1d6c4d68ab3126a27e40ff808505aa39da08ac1150546114c52d42a3822a0a8c0e3853d02a6252c12e42a38a3a04545338593125a054c4a5805100ae0d2c1438a5b13e2114c2a285b51f721cac53686c305c20f2c1f28a6284e715140ec89fe822b165c08a85b70e561b4c0a9895500a209cc02b834b050e21f482888d684e7234408ac15312aa165c08a83990b6a1cac369827300ae0d2c373427382a604541cc895504b904560a98955022a165c31e85b50e561b4c499834f20a224da08ac15312aa165c08a805705c20bfc229819784122aa208ac5970c7a16d439586d304e601440a989550c7a165c2da872b0da61cc438287290d0e1b0c0e3851d0666065c143811513ee27244fd419795462724560411583fe1364350850f00b204541a584ff0ade17cc255828b0c6104564348409081a2a6c3f6856107e603c41e582a7054604541f3819721fa0bf2199c15312aa18f42cb82ff8b6a1cac3698fb91552272456342e189b614cc2548434854b3bcc1164273935627244d7425d9436071a0a9c153050e01420a9c153054a097428e81bf0b26393c2c18cdf045a1cac392845904e50a9612e81531256160c0a9825d0b761cac139829f8e661bd40ec42739c9e43fc53c425d82a609cc2a2825c84e716ec39886bd0a3a054c5028057069615144fb89ff1406402c4fd425d93ee11644ff4153894201442c5815305ca209443385d102fe055a0a9c51d0e7e014412e85b30b161284037876905aa159c66e8cf709a21f8c407811d18da10dc56c8f130b6a16c43948153202a05e40e3827304de0ccc2ab8ced054a22742a6829f14b509ce4678b8511a90976028806f1332245c5b387e31379085e03683ac837f2a8c22c8ad682c344fc3ef872b0b9235ac28686ac82a7077434140a182820b82028c00d145616cc16880510142058445383090486136c276851d1526054a050c5b3001a014402b830906961f240df85b50e561b4c30789ed14b221a405041bf80a2175c2d9800d00ae136c168851d1526085c20e81bf0a6d085e1848fcb1fb60426050810906d60bfa0dfc00d0ba2018c0b081ad84aa05e2085c1ad00ad0146028825d0b6620b42eb4051801a136c0288609021621ca028c00d04ba085c26d8a930bae179c29385b309520b442318f831f523f6c7f388a1037e0f6402882730a1232142a745d7801a015c00681ad835a0ce46a6425d801a015c12e85d7095224222ebc357035a003212ec00d04ba042c351425d801a058426d85d71a9a12742c585b315260b4451585350952027c12e813d113524ae39288ab1dc9175e006805706ae06b64d18d4c82c3147400685b30b1605842eb81ad15da036a358c7550d61175e0b08909001a1744175806282c316cc00682d100ae0d2c51b80ff02c23c4c2da872b0e6a1b4c35481ad0bae2bbc4b886e71f72))) (q (q (ReplayFast.packedGroup 6 0x1efc4a243cb925e2d9c54143bd801615044988a6f09321734116859515110e8612e8e4e8737072c13e8a68872f088c47c40cd8b0603342a985511e590cd62e581c285f3116417c432d8cfe071a18ec9af13f61db4560430b8b9a13c217cc54107c60d4420342cb90f2111c22f88c68577108c3198c9f0841053e1fc814e855f127445c42a5893a0aba0f5d0cf03d5082e272820a847b166c6ba400f893a003a119c3010f59022e174808a83d709ec282418b8b3612fa040c1590cf501be384818a8017002c3b8828703d60014040806f1df2292442382a480df002c03780868103001400580810b661a5424341eb8016020474c87e281030a1c0058771000a020472781eb133e269c11989a483d7020472781eb0a8208f40f38152847b27c42cb823c81030aec00589a705961dec04042cb934a165c17689af1146112c1e642bb9de6002c0f58541047a0976254843c847b08b40a985cd03ce27ca0f5c00b0ee207ac00289851402299453d8545046507ae0058771001601bc3f141d58a4a12a413041ad886e21ea04dc58d01350586415822c80170a1c005409b8ba228f2005c00504ba026c52689bd0e46002c56e849102a70274517822c8017026c12e800b02c223540a986ff0e622aa422f883482a70b9c25089bd0e4616343e1815282c3001412e809b137a1c8c04e8a09149a160c4a2849903aa4164554400b937a2ae4504835509861c0436c800b158d026e0d6825d013607ac2a18cad0e56171c2c18161047a129417382ca847b32b439585c7047907ae12e81ad05760b9c250858d195a1cac37d82f903d626aa17cc2e70942026c165c58d195a1cac37d87f502a50aee12e81ad013632b439586fb0b8e28fc48b90591265026e656913f0b8e160c2a0809b225e27fa04dc58d195a1cac37d84a101360b9c4fb81eba12e054a0d6c25d000a06b40f581ef995a1cac4b785c7144507ae0d681ef195a1cac2a181e703d50976002825d15c90a063ad874101261fec2a4425d800a28042a2825d0ff208242458acb094e0b6a13fc6470c9509760858ad484831abc541423d9c9e288a11dcab9039e2b720f7ccad0e561bec36981ef05ce128c11d89ad04ea002c65381c7160a027a11dc9dd092a2b820f7c8e315c107ae37d81eb09ed026e2a0809a83d741640a141ad8a8206b20dfc35509ed06b65cb820882c32cd44d94153813e071a08ac45903b1026e1048499125102062d980050a4901462a08ad4807f0b9c40a403985d22532009c49508a60d3c13940058a3a026c0288115007e020400285b30026173c42180db0b9e210c3dc82430b5a0a64276833508da0b6470688451f063ea401c827f0cfa3efc0f582f90741004e04d8051022a16b401f80810b6605844a381ad1df2004c27f81530ce636d40df81ee8027026c0288081022a16b40b085b3128e06b40bf803f11d208f448485b3000a0b641ac8357022a4254202809b007e020402885ad0b9e05642c581ef0b4e11ac3b58f831c1a3f7c7df8fdb0c3a13e4029803903820cc401581e10b02282c3d582bb0e723b8c01d8f4701a2004a0f7cdb5047506b612d8ef111ee19a4330871f06ae169a0b0c03f013616cc06d896f140a097204dc051022a020402b84db0b5a173c2c588e902f214cc6e1826511e600f201fc081022a01442d98005007e0a8c14084a30b9e23cc5ac835706b216b447485cf0b1607bc2d3840f048100fe02881150b5a0204002858b0b6623a4255846903de005c01480a518ce026c01f411585fe02060408115121103662ca859310c1020616581ad01b200142d9811502c211ac04042fd86d63a5a08ac051000a036408a858b0b6612a4400828106b2431417582d908ea009403c8d0501fa456c3b242cb835a2342120c4f90b0106fe1168593037d087e022824082c3160c2dd8161036e16cc4b185171dca0b6467e4115822a24040d6811511a2087c104411581b206b400285b30c2a16d439986f505fa0c2c4c6811506960c74165822c863b0a1461342cb8a7a0ef45d7899510ca30ba08ac6150b6a1ccc37a82cb131a1cc435e8115186a2fb48058c2e86170bf406c81ad000a01442d9830b09fe0a042ba8062861723441a587bb0c2a16d439886bd0faa25b43bb892685030b6414042fd835a001446882090c2a16d439887050932185417e81c7126e24fc2a3883f0d1a0bcc4a842fd88f62572142c46b144900fe16c803e835b0a140d68908850b00142d981ad05b20a12165cc13173e2f3c45d897c835b0b2c06c85d1035a018a165c00512f20362142c46b036e2232139c58304e61cac2da85511e3909ce36988fa81b309cc06c82fd12e1036606c82cb0f7a0a1217ec4a90ec50b2e06c88d084e70b4c30a85b50e56001406c8583059609cc4ab883b12ce26fc6b5895284e7185406c82728597185424a827391a209ca06cc0050b66182416c84690c0e3f6c4508e0d0fe20362153c1010b92250465e428591de08b2139c7bb1a5908fe05a830a82a715ec51483e0807f15ec2ba8662800b01443b885b3002a0a1c002803f121102064868d69144a0ce41d640679bba0f0201fc03f09421cfc00284370b16054c45a80850bfa08fa01fc5b30c0e0016028877105fe001201ac4a5003203ec44040058a3a0a1c0288771000a052c2c58081007e12142b38cf7006900fe50289d4806b) (ReplayFast.packedGroup 6 0x7fc4eb89db0a8e0bec6b8422595e627140ff8b4c841b17742ed85d30a462f5448f896b08a2089a105c5dd0bb6174c2d983ff123e2eac1134203907207d20f8c2fb08fd06b62c28aa0832f287c3d48393070e37b20bec44920d505b62db8cad02d905ae54e8aa9150a29c40b5893282db164c5f440018022148c00a851d067e05b427e800102fa0b540cb854d13ed065e19f854d08ee15140cb417f915208244b6417d800205b4143800d029b094c0bc4001800202ac1d5828918d100060b684fb09fa00440a68523002a147419f8b9b02fa424c85783ab016a14d48a7804b02fe43d45538001100a253c4c781ff124905fe2a68aa682fb05b427e80110a3a0cfc291828705a2153458b8bef13b22e3c3e38be682db004429180150a3a0cfc002817f00ae1f3c0558d1302da0a1c168837302063f347cf8fc71c063a0c40780bf0712080a0b6c17f00ae004429180150f9e02ac6898179044602d41a585d1000a053428e833f073a162c48d801b00561ee484d82d501fa06b40be84a102d906b616a89d9134218c20bec28d19ba155c112889e82db260c4a1816d010a15141e486c9049905b65218a55141a291c16f8a16829b148c00a90c4823317dc54240fb859e16a416c401181f605e486e80fb09b617cc2d281790ef616b41ee833f00fe13fc00287cf09520b6c08c82d1019611ac516811d002223fa081cf811c163e9c7ec8fe504322e3207dc07f07ba0fec59f40f997ce2fbc2a38bea806b2854547400f806a09ac2d784ed01f2003c12b800a801f003c2d982d90f0603e41a581030ba603ea081c8470a82033207dc58d1052003a07cc00f05d203e4252858d03e2109a007c03509da292407c80fb09da071c2e481030922122c61f8549001e12a43a34103819a06b477240fb806a13b452480f90b6603ec1a584f70dfe1cc416585ba81f710a421b885c81f300d41358299094a13b40ac85b301f603e429785dd05d20b9c0b68175149207cc16c817d020637a479c8f4d029a12e4164915d1dfd05362d98efb10b9040e50a826b09da07cc2c6814d041616cc16c8a4905721dec3dd8747072e0b142bf842102062f7417084370afa15fc135820d061e0d2215cc34105da457400884370c0905f629785dd0b1a00d4135841702da0abc74a841d05ce13b41748a4902ea05f407c80fb1ada0d7c29884e3066e16cc16c84ed03e6146c15c8011068239cc7bf83bb02a514be2c685b309da103416c856719c10d261a4854d073a16ec395870d038e29c429789f684fb0a1c0f9426b885e003201ac0350ba2210c2d7863e806b10bc2708d01039613b42d9827d0b460b4401a841d0c8e15341bc4035839609f433184ed1a02129421381a90f2a15cc315826b0f9e02d40e580350d9a08e2135cd010ba2072c13e8663094a109c3ca85b304d617e403146638ae202ca2d1c4a51cd640c428d85710c6610843ca85a28463313c0e88231093e07cc2fc891e846308c44e181f2872f164411642078abe0e5c10345eb8872123c1f785eb20521d343a986d30dea3ef489946618432381a12bc7952099074e270853504a607ca0b8c0a9060d05be2d684b6825f3d4c0e9412982e2095c094816f025e36fa094c2570252369a325c27b20d900063ee8001071209c231ec5a90b8518d66e88f4507123d0a318ce871b3a0e24745461d8b5a0c04170461b893e3bb20c1c57103050bf64ec89eb13c6268431a82fc8c3332e41be44df87ca2562000c0011e6a000472f8eb0896712cc83641ed89be07b427f440f8b5a173c2c584f9081d183e65c84b6820b2ffc082821080cf162c66e85d10ba6019a304c5a90ee514ae26c852a88fb162c2d685f302f2353447583dd08fa12ba2ffc59b1b262db441f45fd8b2a2afa1edc3db0a65167654781a11199053e1fc849d09b61c7c0a788370b4d103e1ac840f06ae16722ebc587156116c62c2886c8ac3171c2e68a188a9f0ba45a041259a06157409242478b36171c1238d270c1515264d881e713f900ce2d4858900660b0229bc5c7048d145e03685fe8a2b00ac14987aa8a27241c601819d12ed13ae40c84eb22b514368818f0c8a0b1e1477644e588c241ea239c35308e5060e2bd857f0fc100c63fd80fb01f2060c01844bf86a2144c089449b87de10ec3cb447b8b8e1cda239c36b0b3e186a221c4ef0ab6110c380446d87ca213a228c14116a1111e2d683b6874317441d044438db21972219c02f108110be276840d850e0f82203c6fb07e71f0c0e343e789da0f860f9800a879b150c28a43bd925e125c539425d84ba12642a0816103c6054a12ec3bd128a24b42cb854102c2078c04e825d0797393c116425d82c2078c12e8152877b05840f18541195a1cac37d83bd09ed05861e68005001605841e5898515aa197c21743cd800a058455f43cb82c200146ff800502c20f2c1048abf0b2a08b42e58ae509522b2a1e5c00502c20f2c0058a8f02c2001449e83e107cd0f2e46883cb07990f9e55f820115a90f8639986f5157e2b541ecc4430981062622885b70e6a1aa4532818914f50f36005800502c22a3a1e5c00502c224f42a283cb14f6233405b819b0d3e2b921e5c00502c2280210fc21f0e890ef61a88932874313843854161877a05841d083bd02c2150400580050b6603341a8843282c315041e583cd0b9a08240b043cd8932)) (q (ReplayFast.packedGroup 6 0x17a4010833706ee0f7c010c02d1eaa029402181b5008e010c01b8d211a4a04740c180450eb23ea40168f55003a3b3401080a5036604743c2907b1e7a35f433582ef17e205044284047808600b41784043805a3d5401b804722b61e14074811d099a00b47aa80a5008606ea023cfa9006e01146908d25023a060c31e87b30c0d010e30e861b096100de7848fa7003a3e940168f55076a0ecc73b8fa10092031c0b3815902f63cf401b80c31be900de0228ecd003a3e947d183d500b200b47aa8077004237d438c803700d2035c0a4860c805b00747d2802d07ae3eaa016c02d1f52011476680211f4e12f412b8df4805b01c438c8021008a3b346fa8037018201a4890802d00e23e8c0518e770092011c784818f0085011e01680a31cee012403c8a9b00e23e8c00e8fa507aa0cc401080451d9a37d401b80c100d2183486a83710b3e448402c843700ee348468f8d231a4a010c0c680b903223cf47cf80e520720af47d5833b0a062f740de85f501a6035437083f6808700747d283d500b201d2016c055003b0f7405f8df51f4e010c00e8f55008a3b3401684b9027a03cc79e402d80423e9c1e88059003a3d5403f80451d9a02948548269008e00b479e404780e606340ad82ca8087039c7d08381017d00767d380bf0042039c7d08df5167a44840618053008639dc00e80a5008e3c248ad8785023a006479e8093032a3e7c1ee805f060a15b2049c3d100eb3eac03a90eb1f31011e1e8801d0042039c7d08df5167a44840618053014a133409e805f1e7a09a403981932211010e07380ba803b0f740228ecd005a3cf406880a31cee3ea401080a501ce3e840218093222e056400e8df5184203b41d5862f012e11bc62c4043808a3b340738fa1008600b479e80d100e6028c73b80a5048603d400e80471e6e37d47b9852700a6017c13482351f32070411786790bf60cbc05f40f581ce3e8413283dd008a3b340168f3d01a2028c73b8fa9004202946908d2521c20564610862f023e03d47aa817b020e446412d834708de051c0c981951e123e7c638909a81eb01147668fa9005a3cf4068818d01ea3e9a083c2e91a42027a073c0a31cee02946908cef1b862f0417d8d12805b1204088802d211902fe3238fa2817b12841ad40a39f4e02fc0228ecd004237d41df8fa1017a18e43068617076a047c3658fa500fe191c7d183d107d612e409e84351e7a11bc31680a31ea902f67d387190c8e0e5a051c0451d9a057c068860d023e028c0a340bb828a3e82051c1951f3e0f742aa407198be191c02acfa107923e9a022cfa7008a01547d040459f4e317c7d18045020e3ea2022cfa700aa3e8420e80551f4201140528d131336039c73b4055824601166928d2100aa01c473b80a5008a1ffa038c055097205147d08df500e23d547d380bd18be1c62038c15900aa05940d88f3d077637d405d805300e23e9c0b9814907a20f3c0518fa282e73e9c6fa80210c1a0ed431c8fa50c8e1c620a4c193004218dc08f86f70d32423c13482f705320c1c7cf40bd804218e430986570179048e05283bf191a39da02ac12300aa0b1c7d4412388ca01560918fa318be01540918fa3144a411a091c0551f523e9c083c38702922a6a051c6471f49015620e8fa108363e9c0528d2508d60efc73b8045191a0d9488b40219f4e37d40518055004209bc7aa80a5036a133c7d48c8d0851028e02a802104de3d546fa80a321da34bc76680190246068a051cd251a4202941378f5501460156010826f1eaa02940b9817b1d9a37d40918f0900aa06ec8ad811d01d2187428284b081af34846928cdc80ab00841378f5502e63b346fa8131099a3ea2010c295004228ec6fa402184de3d546738d2104de3d541e18fa1052a3c246fa81231d9a07ac20e804d00aa0084083405584de3d5414a8f091a4202941e18fa11bea048c76681eb1f3e015473b81b502b2059479e80d7017e029462f8fa307a21e847cc827700be0e5a14ac3c31f4209bc7aa8d211a4a45747668df502623ea414a84cd08d50a568ad802d003204742de850d052a1e7427c80dd06c10bc67aa80a50b8909be0cc826e814b02947d08fa7077e0bc21e1c3bf1ced0e5e1da8fa481cf0ed419c8fa4817306440c78f9f01ce3c22052c0a51eaa317c7d180c90171029605280ab01521682178c0c91ced068e8ad8f08829310ac1dd4145877e3e9a05cce771bea3e9c1ff8199072e09bc32486550c7218341df8fa1017202f605e83b51e7a05147d240b980e23e9c1e880590172347c25c84bb208611bc1da83c31f4a120479e815d031a068c0a486f705e2214a137cf5504de37d21cbc19907fe44841cb442982623b321ffcfa70e32317c3238fa107930ecc7d243bba2ba3c221cbc63904df09bc096915d1d990de62d287d686e7424c51c84028693365c3b6430f8ac61e1a17dc2e9013d0b7e17986888597030461142c99426008a162c5830a3a05b415cc9052289095e01b8c9884a742541bd802d2136293a126c43f0872232a113c5850bad089600d8cbe80eb01d464a420d841a08946f183871bc908961c4838b1edd08367b58ddf07263db2105c46f0961069e4dd81a7140d00be10581570ba6174400e802d005e411431586268417082c2e785d1041a0de42908225162a2c6458985470c89089601782130c4a2a8c11285cf0ba2) (ReplayFast.packedGroup 6 0x2604546800d0f960bb418940ed81d22b5c2c980ed03ca03ce0bc8231000903b656a8c3f02a5036656e85c701d22b5c2c989ff01da036456a8543079503b64ff85b30a8a03a456b801501af035c56a40e98b0627fc28e8ad50a8603a4531825d085e165c54680ed15ba0bd4007896f0c1503b628e8ad501d20e6c13540e98a3a2b544ff8c3f01d2150c3b8877b151a0bb43448a790c3e0cb2074c51d187e26cc4ff8ad50a862b742c88cad1a661cac0e386810396039e111824a81cb036c13940d993fe2b742c885c70b66160c00a893b0eea010a06bcc3f1a35035672786d502c1034e2c5904081a3078c0b040cb86a61d8205fd0bf10ad006e568801b1589020e3b88082817716c4395402181762334023804511a600844658521119e034446140bb8002147446588cf0922148c46988c30b260a441f2905680c3125440f805390ee044a023c053119600044668045008e234a029c8d51dce230c02988cd00c2148c4694061918616446a281d880ab232c029c49109da171c05f88cd008a148446940478a42233c466802111aa231c2cd85c70a8216142c488c306a2011c08988c50df2128423086cf107e071c04f8b5f09322384030888e808f0d4401088d50b8e15041f7843b092a340a010c021008d01162d9804500aa02ec46a40458196011446a84a91196014c4638541161222fa065c8c90b96011446a88e10a820984648822c808b10bc0224049892a10c2023c0471186044c37f873101a6012406588ae81a7337c46940d1897e231a024c5a50b1214042a0811304861be437784a9119203440e38447214a118402440d18f0222fa010c4ed0041032e3b78474817f070c46740bb838e14ec2e480530f12231a02ac8d3038e135c656872b0df61e3c461404591820154404402180420a1c0384021919a1504461835109ee1be4367802111461dc445e8045008f148446740458a0e231a010c8cd085e234a00dc375038d000601084a9000201142918aa680030114291851d15d2006c28e802118da148c022858b10ce02ec00082e505b21acc70340018002011429180bb008e147457480bf18da1cfc52a80850d66367a05dc001038e1474022852315d202ec26c85470a161c143a88d92817f264c4b589970bfe25ea023c0470163148c00a4045804212a417f80210952147405880450b92160c30a85b70e561ca480a80bf018f14f435640bf92ce2e144b940b180420fe400080b1042e075a058c4fd0009011e2548020808b00040e340218a4601140108ad1000214745748ac507ea14ac0e34045808a02c2010c021008b14740008523100e03642db872b0dca071c3f783750fe5008606980b10a46147457480011e0a0114636804709560fec01084d1017e142400e8bff0ed209e42078104817f00045a786c51f75008628e8c6d15d2128c250873f01a200842848fd91fae0ed474340478a3a31b406980b10196031c2918ae900023c1407c80bf06d6183c02384a109922a5c21d8fda808f209412a8fbb1fae14a402340d3818e3282068c2790209031e291800101621f8c06340cb8002173c29180c78a3a33e2058c0011e0a055c002858b0162097c1d885e509fa132414383fb09560f7c00f816a816300146438001008a162c0588cb9001a05bc28e84fd1472424c1bd84b70be60bb48468ef9018e132441282eb030206942088402818f134400f8485120a36f454240b18a3a00143f1858b11ce321c0008f05008a13f4063800521260dec264801f120a12841598485147205540bf82090e3a02c2063c00509fa162c6438cb7077102fe05f8c18818731a4857406784520b7a022c4cb00ce0112060c2d9077101160618045000213f464380c1104a097c66380c70be603ec1dc40c7818e011400080c1104a097c30740c7899a011400084fd0a3a0304412825f0a4612a46368a25002a007c3928721058a2a9a061c04500020304412825f197503062e98f05078101162918044817f136405d8c1b023614f42a3878c817716642cf8c1a808f011c60c40b989ba13fa022d143008a032c0d9858b03d6011428e800105460054174817502d217cc3e58cb9099a31b425485710ed244643d986071061011602283290362162c2b385e500c6133c01680ff0cd62a9c7718ee1072636ba022c3290b1606c406584ff0aea40ba021c4990a8a1a6a00dc36b158900060a58d4d0c8e136c3aa85d10002148c28e8cd302f243ac00d800509fe2ba419c835d0942018c12a906519721ac405c841d05b212040c081ab003a010c02286610f49006e0bc814d229d000600d8d4d0b1602ec4e8817904aa00043fe84ab017102ee26d84ff029a2742000c51d0a46006400d8d4d09b61d542c58359020a27440bc82550ffa42ac86080008173136c1d587cf18d2053427f40a5801e0582051cae913c60dac4ec409784321e92049cddb1ba23674703815d008901de6c98b6d061901d63a38ae480e7069c685407186822332034cdc5038d017e2dd86ab0e6501660ff801c80ab0bcc45f4049919e015402c84a91192172c2c2869b0dfa012202cc8c7119e0154462824d08e6230a02ac8c512de122425488c880a7238424884a9119501263b688a2808f30e45d683c716fd01164bd836b12d5010e4f189d9139e2684456892506d639b201bc9af03ce27ea016c4a302c100767d3801d1f4a)))) (q (q (q (ReplayFast.packedGroup 6 0x3bcc4388a728217042c0a98151128a042c0a9815f02c6056424881670e561abc5be41678402305a0acc00f02b1058e0af81590216054c0078c2c82bf042c0a9815f19be0904395415f8216054c5bd415d822208b2085c543021603520acc15303de08ea0a9c0d5121216ec39584ed0a22008a0a8c15103c605640b041518a86054c24980d482970b441dc414999aa13143a241218aae0082086c0d500421fa40ce893081f319ac75d40e991e2243a073c21121f61e2a067c2ad145902fe26a83cc80ab01c43d381c903ce03e2017c52320f6047413e8021017e00bc02a82c701ce41ec14381211e0e37c4087806514b5015602a80e9019e1f4a074c52100aa41ec05f811d212a043433b40cf8aee19da02ac02f019e127402a88630961033e02a8589019e15dc65b40cf80aa033c21080e9055e1624192809e81d3108c210802f0b1240d425885cf0099033e0a8863311ca108a017c05501d2128483d80cf06420c9c0178c3a819f033c074c02101d206c483d811d0b12342447340e9a0f6047402a810101d104860908857114a27da086c63b0c2210ac31440e7817e008408680e702ba0154074c0e90041039e83d8055017e008485f8149021e0cac07380211dfa06740a580cf018d039e07389168297008407380f9020202fc83d814b134a043c08e8ea282bb41ec08e414b804202fc21f89ac81cf008405f80e7021b11244d540e78a46052c1ad810d20f6047466c84a501cd052e086907b023a336417385891e42338409f4149a0f62692086d07b017e008408789a4817f02fc4d740e9865604a205fc0bf0a422b0201bc037157d039e1738c3a817f41ec52f81ff0042148c54d8abf00ca087414389fa80ab02fc2918055157e26bc83d8a5f20662b1c2e1856f0f9a0a1c4fd8037063a03a42a18703038e1a14073853480ab02fc02a87cd20f605244d289ab021a00820a4c523017e1f3483d8021050e07cc3b4805914b604840be410d821e0dac22482531e4a42fc77540bf8f9a2a8c3e6814b029241ec533810d156626dc2e18571073e41ec05f802082931f340a4852315bd05263e6814b20f6299c8198aeb02ba15042c28149018d05762a08585018e12441738021088a091a0a4c93f092608f453e410d8f9a2b0483d87cd14ce043449f8a670efa0082086c3ef00aa058c063877f0da21b7482e802080ab01543e68149021a1f3402a8aa302922acc0ae816301e6031a0aec05502971f3456041498a46170c077857120f6052421240558b8603bc2b8907b00aa1094291814983522a9401040cb8ed2007202ac0cb00aa1f3483d8769003a07fc4d640f1888a0082065c0cb00aa40cc56380f1018e26f41f7852315522b9428389690cb903c60659033080a058c34540cb80aa170c0658021087e043c32c8f188197032c0b1893701e20082065c40512de032c2918a9b157e0d4c55f85c70a82257a065c05520f6031c21c8021021e11c202ac14b0b8603bc2c787cd20f6148c52f8a67134a296c532836b00aa29740a483ef08760d4c24b840901961b5a02ac5230b8615c483d839f084a01540d48aa4829740cc83d8a6c82931f3483d8a5f125a299c0b180c70a46296c25f8a64828f145c1bb41458002149209ec5dd10860b946824123800207ca08fc90902462e4c000853d0b92047c2fe822c8247071c29d85c905a6047c11681530b2a164c0f180a51581047e1698111023e10dc0918a2506960444254813d028a225c6e2414594662a6a09ec44b0089048e2458abb0896008208fc0011291044624880d4820f42a413d85f2820b202c70540ff888211ea07dc3490625019e29f806681f326b40788916809b013403680fd1cba13e407040f58ba2210a079c34f08d903962a288de805f17442e9802f0fb503666158b2e81ab035c1438012818f14840638ad68027028456b80f301ae028456b801301aa163406c8add14f217340e582230b0a15040728a630c061a5c2ec8e4f108e0ba45a0800f15b503962a080d701422b5c00980d50b1a036456e80e5108e14843a440e581422b5c2d785410b0a1fdc06b801301aa163406c8add14f217340e582231a021384546849d07f21c7c1d483a1051e18cc47c84370d261a5c89f85d91a76393c2a78ada81b3072c11a85ab0ef61f5c20082b514d103560508ad712de2abc28e8ad50a820d5429080e515b5004e0e38a9f01b22b6c29e80d500262aba06ac0a115ae03cc06c8adb038e028456b800f01a90366050852115ad028628080c701422b6c73d8729202a2b7446e908281430284063c523153e26cc56a8abd09aa1e3c38086bf06a20dac1b7802081432b6c2c18593014225bc55785b70e561bec55a826d15aa036407a81c70b92031a07ac5ad0b16173c26d81790be635341118a7905da099416e828f0b01036656d8501001a076c06c40a195b6164c06b889101422b5426a816100b7078c02d40a181ae224449d8adb0b06337c3958ab5000a35ac0e381791a9a088c12c8a790022194c17680a1159103b65078de881af035c56d852315aa03b456b89ff13661db43818675187e2a7c1108065119503ce28e8ad481db035c2908ada81d31db46c786e881b3298c4d982d100b1035e06b80e915ae164c4ff8a790b9a393c2a2822c81af27fc2a280e915ae035c07980ed090a03642e780e915ae164c2db87350d52) (ReplayFast.packedGroup 6 0x5401c84630b9e16b463687cb154e162c00f8a2d09f2413c1548262804f009c05187cb0a4600145788001050e148c002851d15d20284291800500ae00ec5534057800a148c562403b8002148c28e800515d2110407985ff03b21bc437986bb0dbe402c840834b00ae00ec1428c24804f0a1c291800500023944176802700f202a44cb898b12f60f94220818a815300041438523000a3944176802700f202ac28e8ae90152067c05040ab974a2ec438d8b9d07ca062a054c001050e148c00282ed004e01e428e8ae9062a028456286a70dea11042634079971e2f6c4b58bef1536067c19e40278152148c00280a3015601e40138aa680f316b46328d4d029e10d2013c0ab09f2028c2d685cf0a3a02a402c837b0b1602e4013841d14160aa451640278a3a148c0028ae90e222b141b585e3015602a402c837b01460a1c0008027018601ec03c40c386b2103c45b407980f203ac13840278a3a02ac27c80a3015201641bd80270526103c12a80cf03c102e61ac85cf0b1628c40a48cd508260772055c0a90002148c0f6805709fe15ec2358421084a178c10f40a98002148c002828701f1028e291828705a214743b48001000a148c28e80a9003a036405589e9212a028c7ec40ab803a2ba40ff8b1707ca0412054c51d03da084c291828705a2001400e8ae9014f05a44dd4095838e280c29f85b3012a025e0e385c9023e3b9204ac00101ae25bc249893f009a0052049c8910099020e14380248077302c4068d6b12ed009647485ad0a3a024c012808d010643ec51c8233015600ea041c8e90a3a024c012808d01560b6c0414025804e0094108823316b1024e2d6857d0126023405582db0075024e02680170052392c633408d91d242a43b88cb88077041c02680010a46118c0418a39004242748ad82d90075020e054804d0002148c28e87b9000a084404180db08c60b64422408392de26ac4ef89e313d2028c1ca405986ae02e2026c52300560024008800119762d6465c85f3095e09ec24e83f90ca6120c17587b1060e094420787b2805716ac0048619002216b400685a50ae200045288cbb0056127424190390be21da41688ae900b2007406c804d01460dac0ff8b16809b35646aa8f15130e2c5c0aa84911fe900ae0088009197616ac2d685a50ae21864168800d000200ac27e82511986052a015cae900563f5c7f08509019500ae574811b074603141b58f7d1c0e0864065400980560d6434780110002173c2c5851d0a4613e44bf8005001215c42bf83f91d9e0ccc14e81fd0ee20852004c523005613e4010804d06ae0d642e7858b0012106404685ad0b02020c2d3408d85aa047401d40098002148c004804d80561474291897f000a42543478359012a0d5c00880010b9e162c20f8417083a21bc7678225009a08442d68efb05fa0b54422402b8d1e0044015849d07f21fec06f8c69075900ae000808d09fe162c29180c3012615c43478a3901fa00aa049ca390ee2173c2f98159213633dc20a815a811b030c29180011d9e1474073868f0b9e162c2bd857d0ade056405385f3218a410c046800506460c7c57481030126007404b89e882b3173c75640c3802205642b780c30be61a3c18f873f077105663b880190f8a056484d815b86460c7c090415980021f1429185f30ae200ae23584248023000426d817902b2004427f914f21ae3784767401182b61dc40ac8d4d02f2173c2c580110cca00ac84d8323063e33dc20f812082b7000423e81791a9a40dc00841599a9a05e426d8ae709fe0744332801080eb1bec0a1854109ee130c4d5807506ce26b2052c0a50b6e16546568ac6814b029404d85ba814b24242dd409b800216cc0ea811e813307cc0b04063889a05cc4ad402d813600b427680231356079c0ad85d10132018a04dc09b09da008c0528aa90b2201a40b0800f02850296276802302da1ca480a8aa9038e364c551402d82b6163404d802d09da008c5548cad0e56101c04f8099014a060a04dc4ed0046078c0ac809b080e1cac0b6409b82b2078c2e8815b00c6060c2768023013316cc55489f705d2026c4998a8510f2046404c41838a86216a0adc457153105660f184ed03a6101c395815882ab2cbc5948441162d050e1a881428027004c290854900262a7456689fd0a863ff43818675136208840328020827b220c2e0820c825317042a6401380260a1c0aa8a9d09da148401080b70b12173c1d885a518da13ac2e0801f05920134031813d0251004e1438a9d0a422aec00984bf159905568198521153a16240aa8c6d060609540ad809f083215320aac4ed02aa056e54e84ed06b61484636854c82ab2a7429085a52066173c2c48461112213ac63681b70a9a06a402681551116155c441863502b622620bfc5c1005d05f601790a482f71704711416b859a0c040b5417386a615642ea844282df1184017416b8b4a145425982e082d307fc5354059965201644f1416787e2086a0b1c0010f8103e616c8101036e03a407c415f92860214503415d940a3b920acc11f0b75054e25480d482a3000406a408982a209ac2e8825d021602240a988431421054e04485cd02a62c8c2d888db0e5611742dd41538b9a15042cb815c811315040a985cd011203520a9ca5714f212442a0842f14f216cc16b8021023a043c665864c82a325bc2a080cd06aa)) (q (ReplayFast.packedGroup 6 0x4c055c523159502a6016802f086e031c49c8a61004206744e9810f0de6190409c80a380ca26c204ac1e70441023e1c3802c80eb0e34016407380ea01cc2c585890b1a023c0f98c55034e289c2348c7680eb0254323858b0b12163404781f300ea0d6c0f481a70016030204ac02d0b16163404a835b08590256016858b0b1a0e2410240738b16090c0f9824300e602542c585890a4a15a42b28c4318aa069c051851b04f20f8488640a398e6191c3a18c6f0766318a04ac02d0b16163403a8ca5071e236203ac58b0b1214942c680751a2e025428c87431a6235dc10c813e812b00b42c5858d0ad501d601685890b1a0e241c7839300ea11a46c340758b12163448c4073991e090c03a82770bbe162c2c4858d00e643d4268896f01b6310468c82491dca069a039c0730b1a0b4c6b140758b1616341ad80950ad202a405186470a72162c2c4858d103a047c1218a490046029439580750c9e0f1477240a9805a0e0c2c4858d015209142348d18815316242c684691a91028e68882451a81025668782451a7d01ce2c5858903e601ca01fc2f30e7900b60168521154600fc04a80a3050e2a1204ac02d0a4606b455083110b32025408c85410c15028e0168523012a1c9455089ab017e27da050c6230ced025601f8095090a00b44fb80a1122a174c48140a1812a27dc242802d0b122a1408c80a10a8e071c17d891c8143166441e4095812a26ac016852315420284188811901f502860168523154226ac3b686f90dde296c0168523154212142c48a71150a14b40e3809f05ce24cc455849709ca2a6204ac9ab005a02542918aa0812b1db437c868703e229c2045c5c11ef500fe016852306d900b6553803f005a000401fcdc7154e00fc04585830e4a0ae4052408b811600e4550408b954e00fc052872b09da160c39287151b8e1ab201fcaa7007e2a8401680a50e561c942d880d4805b2a840168020807f00fc01c89f6807f2a9c0088015048600440008aa9115621f410440238046071c01f808b014a1cac4b783688117008c0458083810600e401240238b660044292851d0045017e49e805f151d008e01f8023014201444b780a50e561bec369808b01460d4c04a8408814700fc4b782f9155d02562ae80d109e5022e05287330dea00fc01180a100a2001406a893d09822a3a028c00500a200ac1a64061895a0fea028c08b00a2004475e85b307f6196c292405181163af447480a50e561b4c01f896f0b06077c1ee90a900a2018435684810b9a15442ad8a7914e622c44f7840b033203bc064818080a300fc0458011005617cc1768a35000a0044028844f0c0a1504547408b811600e404a40a188a617ba04dc6210d59022e04a8005007e00ac045881b095a17cc17680d50b0625bc052872b0e6a1aa477c809b023e18140e78a8681371ab4189853d174d022e04a82e91cb600fc08f80a50e661bd44b7802b0b9e0354047876708662054097840303ee0694804808a812b160c01f896f014a1cac01286eb00df23d4085862080c3029402b872a807f00fc015806f014a1cac03085cf00f3023c1d8406f895612a400280830be6139c0b8830e80c312a42c1806100de212c4118db50d5901be47484ab000200fc25184a9035e42a404d806f149241842c186ad04e60d5460f406f888e03242f0806e80c3000425485830df628d483086ad0b9615648108bfa807f058401f812280af160c35b86ac807f02dc052872b0952160c3b18ef911a21ab2015c02b000202542b7853504460184002803f0b5a163c169865100ad018601f80790b4a16ac5748ac515c6018455340958b4a16b40418079005612a401f8bfd158a2b8c0e3849b154d020e002800c80f30004015403f805600042d28ab7156216b4002800d005612a42b2825d09460bec0118a3520c20d44066402b8b5a00fc044802b0b5a0014006856f0a6a0044111805794ca2a3c3cd8a7a807f25bc2d28ab70b4a2b1406a85ab007e2ba2003c4d5000d00fe26f8aa6802300e4008402b8b4a036a00ec509003900263b890d320d90016143840d00021034002802b007e22240bc80090a3a020c77c8e81140a2622004c009081900ae2068083081a001427d868f007e10340028a390056162c2e7812f06e61e4a015c40d00021034008858f023e16d4395840d005625bc2d685ab007e3be402b898880df01bc0c3403f850e00fc1f040579242160c0e380950a7e13644f889f313f6083c4fc403f8b1600fc02b84a90b66119c1438057015201e40518005095211e427d8533014101e602b80a909520a1c03c40a989520e62051c4a900ae16cc069882d014601e600882a700f1028e02b85b3105a034c25480110143040465e896f02b901e64b781c910d6250202bc49d01a6002201cc0010072009c01d811f038e1ef402b809312de1e8a02bce4f0f4500e601d80270a4600045678057012600e455381c701b62adc568853d02cd015e00082870a3a148c0138c6d1ca22b3c57480d512862a9c0e38a95158a067c1f2836b088214f46c08726804f0534013403b8162148c01d828702a2250c54a8a8115e2067c1018ac480770a1c05881510a3a00ec73d87350d521ccc37a8729202a015c08a8a8480af015c55483171265015e22c88bb128a07d449b403b94de24bc4498a70804f148c28e8001000a028c01382e9128e) (ReplayFast.packedGroup 6 0x1cac372800f091a35fc0a08a7a800b008c0088031000a029439986f50046003c49e8a8f157e02dc1ec80d48093004401140458062009c01140318132000406b802d08b2008c008800d053e39ea006c0310a3a0032018c0450526008c270803103961d5411c40318a3a011401181cb006234042d7809f01660aac0e98161093e40c40168a4b0a99011601185af09c2174404482651a0100c612c82e902c1008e018802300722812011c5b300460114018804900ae029439585830f761ab202bc09312dd01260228e4f012d011600080318092008c018800f15c900c60e38031008a097c0b04045808a03040188cad0e56003c47e88d100ad011629e8031001e261410440318062234400580a5227e0112018c0310ba601e4024c0a50e6a1aa4011800f07c2016c0248ae480b7003c53d40498d22003c54740458b061f7a018c0d5014a1cac007858311a20112011c03101aa020c01180491122029489f85830952002c52487de8093020c02484ab02c207cc89383fa80930354018c083004600c408f8005001e224402f403180620294395800f0b062924022c491013500c60268022801f003c052872b0df601140e3400f80920584018800e8093029439586fb0a82078c07540418ff6002a01ec0411085003e052872b0df601240f1800f007a016c03983f280b701240f1809d014a1cac2c1854101c500f6052872b0df601240f180e1014a1cac02481e30079012602480a5227e160c401800a8093003c0b082e9017d00f604e85b1155d00c607a800f87ce039c024800f014a44fc02e84ed0b06292401885cd0b621f7c0a9800a8063003c052913f00ba13b4524858300621f7c066403189da01bc01e400f80623af4007403180d2042c02e8561006200f62d88a78806301a402d80a50e52405408583e91411003e2e880f700ba1bec01185ad11d2031c00783f903be00f419f853509a613a4018834b012101a607b80490952031a02ec72b0149016e0858a21014a158405d40498092003c010806900b627d402e8a9080d32824575805d80d6017202dc591005a117c1a880a5189201a4625872b14fa2ad410340498a82016c0798049150d03de276800c81e702941048729092a40541f48a7281d701ac27b40e789da0262071c9550d5903862a081be8083159c18f8caf0081037e21d802c81b30fc424780f681a30b9c04f40bd817a00b40688129017a118462d8885095631ec26685c10241034605e8461019f148c1ad40bda0da03440678523198e02f2067c521019d034e1ad812881a30a2406885230a4212ac1fd8d6d019d007e00f802c81a312ac016846101a2005c014837706ba04a2068c64b2151033e0168c6d003d02f605e84d08127024c00a40cd8952002a039c0731025032e0398296819301cc08b40c780e6111a062c0730ff9030e03983b6818301cc43340bf80e6205205cc07311cd02c60398818815701cc15f409f80e6027a01ec073007902a603980e0814701cc2f2408980e61602040c66d125d016e48085bb0e5609d455c400d805a020404480a3195a1cac37d87290d0e2ad4206805b001a1e3c2af82070042295c17a906f14e90226040854101020224254800b005a0d4424580cc8147103418485b305ae016c480811d0cce1ed40cc83450041016e040802d081a016c42f8ed10145016e039808104ba103402d8088814716d42a0872b0df60d4450a84f6810310340c48a8e80b7204c006401385ea2dac344400b802602c40054013802600845698a6115760fb453b40478a9a00b2009c00b0a46016c0168acb06a2044c38086d90026418455690511575004e0168acb00b6002c00984e501aa12fc55d40139516004c055800a808703544b7844d0811004e039800b00262b4c02189b10102011c016806514ee0bcc05189fd01c60ec40e383af0a420c6c6b340a3812a19c4348408194ee0354005801315a6171c2d8874d03ea2aea02dcfff0015014622d802c8017010c568800b15a601440498acb153a2b4402d85930b6e1cac37d811280b7010c0058ad315a2014402d804300162b4c568805101262b2a02dc00f1599011684b802c8017002c5458ad1014a1ca480a83e914ed002e040804509aa2b440028ad30b22016c005404595a202040218acd001e2ab422b804481032b2c5688005002a010a035c3510059010e010802d00862b4422f806b1596058421e81e3013a0f8a035c00100d5010e035804312722a2c0cd8abb01021184556879f0db6190c05180a881032aec0218a8b1272066c4d8806501022ab40548b730f3d0206040806b0c7a26c40328abb0892010c54589390336128442c86c1028e05ec1b58ffe81032aec2248043151624e40cd806b14c2043c040846112ea3c642df817c81032ab404081350f3d02a6556808108aa04ea035c06b0a462b2c0098047005a010c0db806b136224e405480d5033e116c03288588153010c545406b80862a2c06a893915a2224c54e4043850e01ac56880a5000a2b4c2e3913f068624e402189fc80d701ac054852102d612c2035c0a9005a00bc23082cd0a4205ac4d88047020201940358dae815302a4568825d15960d0c530800101aa0a1c4fe800515a6171c49c8043227e16e401040a9805e10dc01680a908c224e45308021155a2aec040879f021e1b6c4d88643026d02a60548aba8163))) (q (q (ReplayFast.packedGroup 6 0x29404540939e2e3f8c0958e0a8117035c81d408580ae381a03fcfd31c1601fc7ec40559a02009c2d7827e80870014011855309dd00f602480d501b614da018cf4f1bd6049c7804019850e00640188001013600bc02a81f30f4e026c1ad81430115006607781b109460b9c0c28e9905b600f41458287046e445c00c8042806303bc01882370362128417381850e7208ac213403182de0084018828700120a0400080d703e639cc06380631bd100c60b78145000205bc14381f301ae0b54002806b008a02742d784f70e021c0c36386850c7e05bc000800500d60a1c04e80090502071c018808501ca093c2948e74811b3df46f480791f0100c60b780308113003401c842280f7000403d40878b8e172c0668048805b0e04016407f870a00b203cc389005901be1c5802c80cf0e3c0164065872200b2031c0650059018622a802c80af0e4c0164053889200b2026c36b0059010e237908c8017120c005403d894e002a01dc49f001500e624e800a8057174c00540298a46024a013c009002f005c06a8491009200ec443828700d2017c01382f30046182a00bc08300be00ec44380490b8e0a1c01180170ba201e400780690d5a1d340fa401780be005c0118049050e00ec443806905e62dc40414017802e174c245800a804f205c02440178486003c03c801712dd008e01188d10a82009c0024025850e008e2a28044803b090c06b8066802f0114004807900790056004801480230bcc02f400f893200c2004c00f001223a4008852303e600b400e8311002e03dc011837f0056419461f813d034201c2011c00f004600442918a48801f004400788910a460d6c00b80f718da119400f402381ee035400885230046007401683110042167422d83190d4e1bd426340238b0a007401185cd005a27040104023803a008c0088523002e0094010802914f500ae0cb85c101d900a60d089f314fa0f4c4d34025802200b4291800f002e173c174836511222d042428b5b16ba0cd40054023802200b407b8523080a25bc06a844d00c6161c00b8a7b15be173439d86dd10222afa008c0090022009404e80230b9a017a011c0090022009400b80e101ee001426a80d7022213c200ec01d004601a200ec01d00471dc4004401d801e0074448802d00460d4417480bf00162a1c1f8801701ee2a4402980428047148c547401d8a4600243b88a8f01ee148c00488e90ee2007401181df073a00b430080d4804700d45478a6f13ea187c0e3401d802e2a42007c0090ee200742e780a3001e0baa00ec00f004a005c0168c6d003a149406980f7093a3634821808c803b121400e800f004a23a407b87cb0ee20bb4011849d20860a32011c02d044e0b1c0148023038d00a608081b70cbe1e9c76140238b9214ec0e68a87155e31847b48894803b003c47485ad0ee2077c175809f08f2030a007c00f1d7a018400780090ee2005c07b9043095e06e41ef8cd30046038407182d91eca00747af4023801203dc82184af07be1dc40dc802d021a04f2008c0390021003e01c800f0023005c292400f838e008400b8c6d01ee0a1c0db802d0b9200e406a845b021a003c011836b15122afc0088936804717245488adf127e00462c2853b092625843d7400f9ebe17047b640098012004400785a501ee22cc2f94009801e0474004401b83e600b4161855700e203b2004c02f0b82005c636802d0a460a1c2a681f3058603b403880090aad00460078011095a41b405682db20ed0046007828705060de2007c0170ed2008c00d8011007200b4026802b03f2005c07080f7001e0d3c05380c51f3613f47b8400f81c2003c02b81ff18da030423180db1f69008e00b80e10036004401c804d03c61ee4109802b03f203dc05380c501b6118c7ce401b802e038400288870a8200a406b82870036008c02e805f00d217341714029800a150400b80e109aa03dc06a805f09220c2a00dc0f70b9e25bc4218096802f00b400b851d0036021c25683fb0a421c3c04e800501ae1dec17680f7038e0d4427a87030d52135c2e4882706261244037401b8a3a148400280290cb6071c03d87990df21b8c00d407b80d60012014c0170a3a148400280f70132002c2e5802d07f6027406b83512075005e01680f7002e00a403f8ebd00f6002c290851d0112071c002835f07ca3fda03dc0af01ee00a41bb851d00f63af4152852108c60b2207bc4a9017a000407b8487038d03de29384a9001602f40e3848b0002001401683510d6903ce1f2802c81d703fc016403d8072221c0e380050a7600f404180690092035402f859b09221d5a002c00515c5029e00280a681d300140b140e7800a057a00dc0050035038e00280e881c3001457440d7800a069a063c0051341031600286c48183001441740bb800a144a05bc005103902ce002890a814b00143af409d800a1ae204dc0050cd502660028c1c812f00147284089800a21fa041c005158901be0028ba480d3001454a405f800a2a0202ec00514d5016e0028ab680af001458f4049800a2bc2022c005140d00c60028942804700144dd400f800a277a006c3f90015001600285b3001e00542d9800d0a49003e00685b300921492002c00f008a2afc00780450062008c49e800515ca015c00580a50e661bd46ff805b018a0b9454787bf14f5016e00780d51aa20a1c32f4057814a) (ReplayFast.packedGroup 6 0x740298037003e04c4099806500de3b1c7c58f510036412a00fc001137200640078053006e14041bf81f319a6009200cc001137200742808019001e01c40f98df1003e0dfc7c8401f80f2026200cc001003a003c0f98019003e018c6f889f303ce29ea00fc9a70033000400781f31372007428085e706fe0064179803500463e4200cc50106fe020400e809a800326e428080330a8e007c4dc803b007e008400e804700c6006471185091bfa00040218e168033018402885e701aa01cc0178018808f26e401d8547003e00fc4d7404385e6010201fc021003a14040268053006600b40318cd31f6a00fc121801d038a3f0403e83fa807f179c04b8fed05e6016201dc9b9004200742808a75006600b403189a680670df42a583da805b01340298e22804b379c2848dec800f001c02a4023809a010200fc299002d00061568000803b0124000401b801e105c00882bb02ea39840ab80a2802f009400040038002012400f40018012000c0008046800700542b3837d06f6152c00e80ab0045000600d80030002005a00ec0150ace00741be4023800601ac04b80228037005400d402381620b0200ec003016a025c019401b80ea1194001806b041641f4015800d019201fc1704003823a000a002c03b010d000e00a8003000a003c2b380750046292c04380930116006a002c01500ea0014016806d083a0072016c00300ba0482002c00308ca01d2001c043007e00b400a80f722c642540018e07000a380a001c0f722c6018c03c80031f8d00b603a803f005a159c03d80cb18b5010e01f808500ea00842b380f7011a380c3a7806700863f12042c0f722c501d600a803f00ea023c84a80851fb501d604e807500ae381204ecfd500ce3832047c08f00f2383204dc09d0136015c0478e10813b38547f5806f1fdd026e70b80791fd9026601f80491f2900160028108812f001411f4093800a1862046c005104100063048000806700cc000408b800a0ac2043c3650001020e06e8000800700140014035800a00d2040c005074d01fe002907e80f716f4000406b8b520002034c0051751017e0028a8680bb00140db405b800a2a4202cc005135101560028a8e809f0014476404b800a2732024c5c1000101162308000808300145444019803224d201fc0211ac201040278093007e191c03f80438fb20b0c00085bd09f202a201fc03f1ec2010404984cd000a00fc7b08041009e024c0bb8465036e1f44208816519d6002a020c005000200fc7b08e0b22ba3b840988fe3008211841584041807e3d842668464807f382c096871322ba3b8201ec063004100e60089095056d00c64888053158100be00084a108c2148c15d800d004e00a600084a108c21342013c0050d821cba012c005059d00664d68005150e00840cd8001004a2abc29180bd12aa2aac55880270d1600640404027800202f455c8005150e0084539805300c604ec352829a804b00145558a870972067c0788101036e119476180090d16080c3364019800a171c2c28a870a8200fa002c001005e17040008005004a04040178465003200840138edd0052018c6d74029800a3052013c001000a0094080802f08ca0064010835b1b5e147c03189b7212a26bc0268ede804b0004002802f08ca0b9c251802902fe0002002c001005e17040028025004e1d6c000802f000a106417280298ace30ea013c287000200140178521212a148c004841d004a05bc1d2808c800b0004013804102de0012013c001005e1704290802500da0072012c001005e17042b38676804731b4023401d86f6011a00bc0cf000100562908000802312840028038801f148c00040058012082a000c027000a00040048049002a00440188039001a20cc00780230106035407380f3194600a200ac009007a0012008c015000b009c04e80110916172c00b80048023009c04e8009014a00c40068011000a0074128834b01160044088401d813a00240528005001e005e035808a80271504025401180120044012800900be012400b8045003a0024024804300b2005c022802500b6015427080d70026017202dc0430106002403d804900b200140708875109a1be202cc03101d203d404e4043801e00940028585004601ec0214025804a01a2014c0f301d5007600e81c680230094024801100d100960148287004a07cc06b80a1006100960148005050e0094035809680531474014404b80d6257a014c2870a4a00c402d80591472012c01480fc80b31494018801500b20dec02d8009014a000407087410106013477d8045001e151406a80e701e6326c39b405b80621494000805b08d6022202dc0090a4a00f6000820a8063002401880a5101a008c02d80d501b6036404c8031007a25bc40680090092008c3bc86ff00b60a1c015803b01a226040e3800501ae1d7201ec101006200f404d896f0046119c06d8ec3197a02ec13380b2807b0664018896f101a0024011803c8063021c04c8001050e07cc06b8019006232c405c40318002021c04c81b1050e07cc06b8021110a0d8c8ae807b0061021e0008099050e07cc06b8019016e0d6c0808ec480870024024805f010e000434e86ff00861d5a04cc06900b60024052880d0046017c02482f3143902360f9801b0f0a06ac2bc808c805b00b470280791f9d00b601680671c0d025e0078009000a)) (q (ReplayFast.packedGroup 4 0x2ae43a58b8b0015001e0018009000a2ae41aa8a09007a0042002c003002a00840318005000e27e4559800d0ed9001e002802100c600541aa8011140613542cc80010122001c37c90150bda0bcc4f94011898600363378094800b000c00a80051396000c0108ab306aa01842e385410249001600285c7002500160008599000e0014179883c800b000c53983bd09120012005c945000b00ac0024007801e001c00a805a800f000c010805f00c2001c02040038012002c008800d003a000c044400d8036003400b8019004e129400a801d000600e4211857b07fa456c397809707ba026c15091130a72007c011802905e6008401289c68053013c025802580c6014c3db402396f20bcc034401f809a0004802900300ae389200dc00d002e006400a800b01aa26f402280030072020c3978759012e0f742bd82a103f6444c29c801b186a244c031802c8037011400d80311222018c3db401b8b3e013426c850f0e0e1b941ba400d802e006400a8ac1001a0114001803901061cbc3ac809707ba15ec04d82a103f6444c29c8ac700820bcc03b8b648033002c008c02901a9003606a800b803a3b9c00c801b002218ec006808907ba002c3d880a2803712e425a40198972082a001c0150072006c0014001802e008428089b9000200641bf800f03e6) (q (ReplayFast.packedGroup 2 0x26b44da89bd0b8e26bc06f83ef158500060008005001e005456f4001803a002c06a80f7000e00140078ae5000200840318e2c8017000c002800f156200245728abf000217ac0104007800600140078ab1004210fc55f40058006002400a800515722bac1aa80070042018400586d70dfe09b2005c0030012) (ReplayFast.packedGroup 0 0xc004800f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29244 : (runProg 6 (evenMask 217) (s29244,get4 s29244 0) p29244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h64 h68 h76 h79 h84 h88 h90 h93 h100 h102 h107 h111 h116 h118 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u88 Z2911 88) 116) 120)
  have u104 := (R u120 (R u116 (R u88 Z2923 88) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s29244 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4299 u26 26) u90 90),(R Z7823 u104 104),(R u1 Z4 1)⟩,⟨Z938,(R (R Z5202 u26 26) u90 90),Z938,Z938⟩,⟨(R u121 Z2128 121),Z5769,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3326,(R Z6825 u68 68),Z3326,Z3326⟩⟩,⟨⟨Z247,Z4670,Z247,Z247⟩,⟨(R u71 Z1172 71),(R (R (R Z5338 u26 26) u90 90) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u111 Z2336 111),Z6031,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3528,(R Z6977 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4859 u76 76) u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1586,Z5433,Z1586,Z1586⟩,⟨Z2613,Z6316,Z2613,Z2613⟩,⟨Z3782,Z7207,Z3782,Z3782⟩⟩,⟨⟨Z699,Z5030,Z699,Z699⟩,⟨Z1819,(R Z5583 u93 93),Z1819,Z1819⟩,⟨(R u121 Z2964 121),(R Z6633 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4024 u76 76),(R (R Z7526 u28 28) u104 104),(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4374 u93 93) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z996 u24 24) u28 28) u52 52),Z5240,(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨Z2183,Z5828,Z2183,Z2183⟩,⟨Z3380,(R (R Z6864 u68 68) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z316 7),(R Z4750 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1361,(R (R (R Z5357 u26 26) u90 90) u100 100),Z1361,Z1361⟩,⟨(R u126 Z2386 126),Z6080,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3614,(R Z7048 u104 104),Z3614,Z3614⟩⟩,⟨⟨Z547,(R Z4914 u84 84),Z547,Z547⟩,⟨Z1638,Z5472,Z1638,Z1638⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6410 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3835,Z7268,Z3835,Z3835⟩⟩,⟨⟨Z777,(R Z5071 u84 84),Z777,Z777⟩,⟨(R u38 Z1876 38),Z5627,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u57 Z3033 57),(R Z6727 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4094,(R Z7589 u28 28),Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4488 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1075 u93 93),Z5288,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2247,Z5939,Z2247,Z2247⟩,⟨Z3434,Z6894,Z3434,Z3434⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1388,(R (R (R Z5385 u26 26) u90 90) u107 107),Z1388,Z1388⟩,⟨(R (R Z2477 u47 47) u64 64),Z6172,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3663,(R Z7077 u104 104),Z3663,Z3663⟩⟩,⟨⟨Z609,(R (R Z4948 u26 26) u90 90),Z609,Z609⟩,⟨(R u65 Z1700 65),(R Z5519 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6466,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3876,Z7339,Z3876,Z3876⟩⟩,⟨⟨(R u1 Z817 1),(R Z5089 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u38 Z1939 38),(R Z5671 u100 100),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u116 Z3117 116),(R (R Z6754 u28 28) u68 68),(R u116 Z3117 116),(R u116 Z3117 116)⟩,⟨(R Z4174 u84 84),Z7669,(R Z4174 u84 84),(R Z4174 u84 84)⟩⟩⟩,⟨⟨⟨Z158,(R Z4604 u107 107),Z158,Z158⟩,⟨(R u88 Z1114 88),(R (R Z5319 u26 26) u90 90),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2280,(R Z5996 u68 68),Z2280,Z2280⟩,⟨Z3498,Z6928,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4816 u76 76) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1471 u30 30),(R (R Z5404 u26 26) u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 Z2544 121),Z6240,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3722,(R (R Z7132 u28 28) u104 104),Z3722,Z3722⟩⟩,⟨⟨Z663,Z4990,Z663,Z663⟩,⟨(R Z1762 u100 100),(R Z5549 u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2947 57),(R (R Z6552 u28 28) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3955,(R (R Z7448 u28 28) u104 104),Z3955,Z3955⟩⟩,⟨⟨Z859,(R Z5156 u84 84),Z859,Z859⟩,⟨(R u38 Z2031 38),(R Z5694 u100 100),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u126 Z3206 126),(R Z6787 u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩,⟨(R (R (R Z4260 u26 26) u90 90) u93 93),(R (R Z7758 u28 28) u119 119),(R (R (R Z4260 u26 26) u90 90) u93 93),(R (R (R Z4260 u26 26) u90 90) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4310 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z943,(R (R Z5207 u26 26) u90 90),Z943,Z943⟩,⟨Z2157,Z5781,Z2157,Z2157⟩,⟨Z3339,(R (R Z6842 u28 28) u68 68),Z3339,Z3339⟩⟩,⟨⟨Z287,Z4716,Z287,Z287⟩,⟨(R u120 (R u88 Z1224 88) 120),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨(R u62 Z2354 62),Z6046,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3574,(R Z6995 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z497,(R (R Z4869 u76 76) u107 107),Z497,Z497⟩,⟨(R (R Z1602 u79 79) u93 93),Z5441,(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨Z2632,Z6336,Z2632,Z2632⟩,⟨Z3789,(R Z7217 u28 28),Z3789,Z3789⟩⟩,⟨⟨Z703,Z5038,Z703,Z703⟩,⟨Z1825,(R Z5590 u100 100),Z1825,Z1825⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6650 u119 119),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4042 u76 76),Z7535,(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4404 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1032,(R (R Z5249 u100 100) u107 107),Z1032,Z1032⟩,⟨Z2188,Z5837,Z2188,Z2188⟩,⟨Z3386,(R Z6870 u68 68),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1368,(R (R (R Z5362 u26 26) u90 90) u100 100),Z1368,Z1368⟩,⟨(R u111 Z2430 111),(R Z6100 u119 119),(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3619,Z7056,Z3619,Z3619⟩⟩,⟨⟨Z553,(R (R Z4921 u26 26) u90 90),Z553,Z553⟩,⟨(R u88 Z1646 88),(R Z5479 u107 107),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2735,Z6418,Z2735,Z2735⟩,⟨Z3858,Z7293,Z3858,Z3858⟩⟩,⟨⟨Z783,(R (R (R Z5075 u26 26) u84 84) u90 90),Z783,Z783⟩,⟨Z1914,Z5643,Z1914,Z1914⟩,⟨(R u121 Z3048 121),(R Z6734 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨Z4113,(R Z7593 u28 28),Z4113,Z4113⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4556 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1095,Z5299,Z1095,Z1095⟩,⟨Z2251,(R Z5959 u68 68),Z2251,Z2251⟩,⟨Z3445,(R Z6900 u119 119),Z3445,Z3445⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R (R (R Z4791 u26 26) u76 76) u90 90),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨Z1392,(R (R Z5390 u26 26) u90 90),Z1392,Z1392⟩,⟨(R u111 Z2481 111),(R Z6194 u28 28),(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3679,(R Z7090 u104 104),Z3679,Z3679⟩⟩,⟨⟨Z623,(R Z4954 u100 100),Z623,Z623⟩,⟨Z1706,(R (R Z5525 u93 93) u100 100),Z1706,Z1706⟩,⟨Z2842,Z6478,Z2842,Z2842⟩,⟨Z3880,(R Z7378 u104 104),Z3880,Z3880⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5111 u84 84) u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u38 Z1949 38),(R (R Z5675 u100 100) u107 107),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z6759 u68 68) u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,⟨(R Z4208 u100 100),(R (R Z7736 u28 28) u104 104),(R Z4208 u100 100),(R Z4208 u100 100)⟩⟩⟩,⟨⟨⟨Z163,(R Z4620 u107 107),Z163,Z163⟩,⟨Z1129,(R (R Z5323 u26 26) u90 90),Z1129,Z1129⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z6002 u68 68),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3505,(R Z6936 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4826 u76 76) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1546 126),(R (R Z5410 u26 26) u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2551 121),(R Z6254 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3738,(R Z7153 u104 104),Z3738,Z3738⟩⟩,⟨⟨Z681,(R Z4995 u100 100),Z681,Z681⟩,⟨Z1770,(R (R Z5558 u93 93) u107 107),Z1770,Z1770⟩,⟨(R u121 Z2951 121),Z6576,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z3982 u76 76),(R Z7463 u104 104),(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩,⟨⟨(R Z885 u26 26),(R Z5176 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2048,(R Z5701 u100 100),Z2048,Z2048⟩,⟨Z3229,(R (R Z6796 u28 28) u68 68),Z3229,Z3229⟩,⟨(R (R Z4276 u26 26) u90 90),Z7769,(R (R Z4276 u26 26) u90 90),(R (R Z4276 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4334 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z966 u84 84),(R (R Z5226 u93 93) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2166,(R Z5800 u107 107),Z2166,Z2166⟩,⟨Z3353,(R Z6849 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R Z296 u102 102),(R Z4736 u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u57 Z1248 57),(R (R Z5347 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6056,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3591,(R Z7011 u104 104),Z3591,Z3591⟩⟩,⟨⟨Z506,(R Z4897 u76 76),Z506,Z506⟩,⟨Z1606,(R Z5448 u100 100),Z1606,Z1606⟩,⟨(R u116 Z2642 116),Z6374,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3806,(R Z7248 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R u7 Z713 7),Z5050,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1833,(R Z5597 u100 100),Z1833,Z1833⟩,⟨(R u57 Z3019 57),(R (R Z6686 u104 104) u119 119),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R Z4060 u26 26) u90 90),Z7548,(R (R Z4060 u26 26) u90 90),(R (R Z4060 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4422 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1047,(R Z5257 u100 100),Z1047,Z1047⟩,⟨(R Z2210 u47 47),Z5852,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3413,Z6885,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4770 u76 76) u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1375,(R (R Z5376 u26 26) u90 90),Z1375,Z1375⟩,⟨(R u111 (R (R Z2450 u79 79) u107 107) 111),Z6116,(R u111 (R (R Z2450 u79 79) u107 107) 111),(R u111 (R (R Z2450 u79 79) u107 107) 111)⟩,⟨Z3645,(R Z7063 u104 104),Z3645,Z3645⟩⟩,⟨⟨Z561,(R (R Z4939 u26 26) u90 90),Z561,Z561⟩,⟨(R u1 Z1672 1),Z5502,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2764,(R Z6430 u104 104),Z2764,Z2764⟩,⟨Z3862,Z7298,Z3862,Z3862⟩⟩,⟨⟨Z800,(R (R (R Z5080 u26 26) u84 84) u90 90),Z800,Z800⟩,⟨Z1923,Z5652,Z1923,Z1923⟩,⟨(R Z3069 u107 107),(R Z6740 u68 68),(R Z3069 u107 107),(R Z3069 u107 107)⟩,⟨(R (R (R Z4128 u26 26) u84 84) u90 90),Z7608,(R (R (R Z4128 u26 26) u84 84) u90 90),(R (R (R Z4128 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨Z88,Z4570,Z88,Z88⟩,⟨(R (R Z1102 u24 24) u30 30),Z5308,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2255,(R Z5968 u68 68),Z2255,Z2255⟩,⟨Z3469,(R Z6912 u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4795 u26 26) u76 76) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5395 u26 26) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6202,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3707,(R Z7102 u104 104),Z3707,Z3707⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z4967 u93 93) u100 100),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u38 Z1724 38),(R (R Z5530 u93 93) u100 100),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u57 Z2938 57),(R Z6536 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3884,Z7404,Z3884,Z3884⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5128 u84 84) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1984 7),(R Z5681 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z6769 u28 28) u68 68),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,⟨Z4232,(R Z7742 u28 28),Z4232,Z4232⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4648,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R (R (R (R Z5328 u26 26) u90 90) u93 93) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2304,(R Z6008 u68 68),Z2304,Z2304⟩,⟨Z3510,Z6942,Z3510,Z3510⟩⟩,⟨⟨Z453,(R Z4836 u76 76),Z453,Z453⟩,⟨Z1555,(R (R Z5417 u26 26) u90 90),Z1555,Z1555⟩,⟨(R Z2582 u52 52),Z6272,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3759,Z7173,Z3759,Z3759⟩⟩,⟨⟨Z687,Z5014,Z687,Z687⟩,⟨Z1788,(R Z5567 u93 93),Z1788,Z1788⟩,⟨(R u121 Z2956 121),(R Z6600 u119 119),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z3990 u76 76),Z7489,(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5193 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 Z2089 57),(R Z5753 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u111 Z3256 111),(R Z6802 u68 68),(R u111 Z3256 111),(R u111 Z3256 111)⟩,⟨(R (R Z4282 u26 26) u90 90),(R Z7798 u104 104),(R (R Z4282 u26 26) u90 90),(R (R Z4282 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4348,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z973,(R Z5234 u93 93),Z973,Z973⟩,⟨Z2173,(R Z5812 u107 107),Z2173,Z2173⟩,⟨Z3372,(R Z6856 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z305 7),(R Z4743 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1341,(R (R (R Z5353 u26 26) u90 90) u100 100),Z1341,Z1341⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6070,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3608,Z7037,Z3608,Z3608⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4908 u84 84),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z5453 u100 100),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2649 116),Z6386,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3824,(R Z7253 u28 28),Z3824,Z3824⟩⟩,⟨⟨Z758,(R (R (R Z5057 u26 26) u84 84) u90 90),Z758,Z758⟩,⟨(R Z1843 u52 52),Z5616,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u57 Z3029 57),(R Z6715 u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4076 u100 100),(R Z7568 u28 28),(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4476 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1070 u93 93),Z5275,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2243,Z5871,Z2243,Z2243⟩,⟨Z3424,Z6889,Z3424,Z3424⟩⟩,⟨⟨Z334,(R Z4779 u76 76),Z334,Z334⟩,⟨Z1381,(R (R Z5381 u26 26) u90 90),Z1381,Z1381⟩,⟨Z2454,(R Z6149 u104 104),Z2454,Z2454⟩,⟨Z3653,Z7070,Z3653,Z3653⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4944 u26 26) u90 90),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u65 Z1692 65),(R Z5511 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2771 u119 119),(R Z6454 u28 28),(R Z2771 u119 119),(R Z2771 u119 119)⟩,⟨Z3868,(R Z7310 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R Z808 u79 79),(R (R (R Z5084 u26 26) u84 84) u90 90),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u38 Z1931 38),(R Z5666 u100 100),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6744 u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,⟨(R (R Z4154 u84 84) u107 107),(R Z7643 u28 28),(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4594 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1107,(R (R Z5314 u26 26) u90 90),Z1107,Z1107⟩,⟨Z2259,(R Z5980 u68 68),Z2259,Z2259⟩,⟨Z3473,(R Z6922 u28 28),Z3473,Z3473⟩⟩,⟨⟨(R u1 Z401 1),(R Z4800 u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5399 u26 26) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2518 57),Z6220,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3713,Z7114,Z3713,Z3713⟩⟩,⟨⟨Z652,(R Z4982 u107 107),Z652,Z652⟩,⟨Z1758,(R Z5544 u93 93),Z1758,Z1758⟩,⟨(R u57 Z2942 57),(R Z6543 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z3903 u84 84),Z7419,(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5136 u84 84) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1996 7),(R Z5689 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6775 u68 68),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨Z4252,(R (R Z7749 u28 28) u104 104),Z4252,Z4252⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4658,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R (R (R Z5333 u26 26) u90 90) u93 93),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R u111 Z2323 111),(R Z6016 u68 68),(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3521,Z6964,Z3521,Z3521⟩⟩,⟨⟨Z473,(R (R Z4842 u76 76) u100 100),Z473,Z473⟩,⟨Z1565,(R Z5426 u93 93),Z1565,Z1565⟩,⟨(R u116 Z2589 116),Z6304,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3775,Z7195,Z3775,Z3775⟩⟩,⟨⟨Z692,Z5020,Z692,Z692⟩,⟨(R Z1814 u100 100),(R Z5577 u93 93),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2960 121),Z6614,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4014 u76 76) u107 107),(R Z7522 u28 28),(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5198 u26 26) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z2115 121),Z5761,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3319,(R Z6811 u68 68),Z3319,Z3319⟩,⟨(R (R Z4292 u26 26) u90 90),Z7804,(R (R Z4292 u26 26) u90 90),(R (R Z4292 u26 26) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4300 u26 26) u90 90),(R (R Z7826 u104 104) u119 119),(R u1 Z5 1)⟩,⟨Z940,(R (R Z5203 u26 26) u90 90),Z940,Z940⟩,⟨(R Z2131 u107 107),Z5772,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3328,(R (R Z6839 u28 28) u68 68),Z3328,Z3328⟩⟩,⟨⟨Z261,Z4680,Z261,Z261⟩,⟨(R u120 (R u88 Z1212 88) 120),(R (R (R Z5339 u26 26) u90 90) u93 93),(R u120 (R u88 Z1212 88) 120),(R u120 (R u88 Z1212 88) 120)⟩,⟨Z2346,Z6032,Z2346,Z2346⟩,⟨Z3531,(R Z6992 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4861 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1588,(R Z5434 u107 107),Z1588,Z1588⟩,⟨Z2625,Z6322,Z2625,Z2625⟩,⟨Z3783,Z7209,Z3783,Z3783⟩⟩,⟨⟨Z700,Z5034,Z700,Z700⟩,⟨Z1820,(R Z5586 u93 93),Z1820,Z1820⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6634 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R Z4026 u76 76),(R Z7527 u28 28),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4392 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,Z5242,Z1023,Z1023⟩,⟨Z2185,Z5831,Z2185,Z2185⟩,⟨Z3382,(R Z6865 u68 68),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1363 u28 28),(R (R (R Z5358 u26 26) u90 90) u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2390 126),(R Z6081 u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3615,Z7049,Z3615,Z3615⟩⟩,⟨⟨Z548,(R Z4917 u84 84),Z548,Z548⟩,⟨(R u88 Z1640 88),(R Z5474 u107 107),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6411 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3837,(R Z7273 u104 104),Z3837,Z3837⟩⟩,⟨⟨Z779,(R Z5072 u84 84),Z779,Z779⟩,⟨(R u38 Z1879 38),Z5634,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u57 Z3034 57),(R Z6731 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4096,(R Z7590 u28 28),Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4500 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1076,Z5290,Z1076,Z1076⟩,⟨Z2248,(R Z5954 u68 68),Z2248,Z2248⟩,⟨Z3439,Z6895,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R (R Z4787 u26 26) u76 76) u90 90) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1389,(R (R (R Z5386 u26 26) u90 90) u107 107),Z1389,Z1389⟩,⟨(R (R Z2478 u47 47) u64 64),Z6176,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3672,Z7078,Z3672,Z3672⟩⟩,⟨⟨Z615,(R (R Z4950 u26 26) u90 90),Z615,Z615⟩,⟨(R u65 Z1701 65),(R (R Z5522 u93 93) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2790 62),Z6468,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3877,(R Z7355 u28 28),Z3877,Z3877⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z5102 u84 84) u93 93),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u38 Z1940 38),(R (R Z5672 u100 100) u107 107),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R Z3120 u128 128),(R Z6756 u68 68),(R Z3120 u128 128),(R Z3120 u128 128)⟩,⟨(R Z4182 u84 84),Z7674,(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨Z160,(R Z4608 u107 107),Z160,Z160⟩,⟨(R u88 Z1116 88),(R (R Z5320 u26 26) u90 90),(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5998 u68 68),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3500,Z6932,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4821 u76 76) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1472 u30 30),(R (R Z5406 u26 26) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2547 121),Z6244,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3733,(R Z7133 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R Z675 u30 30),(R Z4992 u100 100),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1763 u102 102),(R Z5550 u93 93),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 Z2948 57),(R Z6554 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z3974 u76 76),(R Z7449 u28 28),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩,⟨⟨Z864,(R (R Z5163 u84 84) u107 107),Z864,Z864⟩,⟨Z2035,(R Z5696 u100 100),Z2035,Z2035⟩,⟨(R u126 Z3209 126),(R (R Z6788 u68 68) u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩,⟨(R (R (R Z4266 u26 26) u90 90) u100 100),(R (R Z7759 u28 28) u104 104),(R (R (R Z4266 u26 26) u90 90) u100 100),(R (R (R Z4266 u26 26) u90 90) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4316 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z958,(R Z5210 u100 100),Z958,Z958⟩,⟨Z2159,Z5784,Z2159,Z2159⟩,⟨Z3341,(R (R (R Z6843 u28 28) u68 68) u104 104),Z3341,Z3341⟩⟩,⟨⟨Z290,Z4720,Z290,Z290⟩,⟨(R u120 (R u88 Z1228 88) 120),(R (R Z5344 u26 26) u90 90),(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6048,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3575,(R (R Z6996 u28 28) u104 104),Z3575,Z3575⟩⟩,⟨⟨Z499,(R (R Z4874 u76 76) u107 107),Z499,Z499⟩,⟨(R (R Z1603 u79 79) u93 93),(R Z5444 u100 100),(R (R Z1603 u79 79) u93 93),(R (R Z1603 u79 79) u93 93)⟩,⟨(R Z2634 u52 52),(R Z6362 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3801,(R Z7222 u104 104),Z3801,Z3801⟩⟩,⟨⟨Z704,Z5040,Z704,Z704⟩,⟨Z1827,(R Z5591 u100 100),Z1827,Z1827⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6652 u119 119),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4046 u76 76),Z7539,(R Z4046 u76 76),(R Z4046 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4405 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1038,(R Z5251 u100 100),Z1038,Z1038⟩,⟨Z2198,Z5845,Z2198,Z2198⟩,⟨Z3388,(R (R Z6874 u68 68) u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4761 u76 76) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1369,(R (R (R Z5373 u26 26) u90 90) u107 107),Z1369,Z1369⟩,⟨(R u111 Z2435 111),Z6104,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3620,(R Z7058 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z555,(R Z4925 u100 100),Z555,Z555⟩,⟨(R u88 Z1649 88),(R Z5480 u107 107),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2740,Z6422,Z2740,Z2740⟩,⟨Z3859,Z7294,Z3859,Z3859⟩⟩,⟨⟨Z784,(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),Z784,Z784⟩,⟨(R Z1919 u102 102),Z5646,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z3055 121),(R Z6735 u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨Z4116,(R (R Z7596 u28 28) u119 119),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4560,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1098 u24 24) u30 30),Z5301,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2252,(R Z5960 u68 68),Z2252,Z2252⟩,⟨Z3446,Z6901,Z3446,Z3446⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨Z1393,(R (R Z5391 u26 26) u90 90),Z1393,Z1393⟩,⟨(R u111 Z2484 111),(R Z6195 u28 28),(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3689,Z7091,Z3689,Z3689⟩⟩,⟨⟨Z625,Z4956,Z625,Z625⟩,⟨Z1712,(R (R Z5526 u93 93) u100 100),Z1712,Z1712⟩,⟨(R Z2848 u56 56),(R Z6490 u119 119),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3881,Z7384,Z3881,Z3881⟩⟩,⟨⟨(R u1 Z828 1),(R Z5120 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u38 Z1950 38),(R (R Z5676 u100 100) u107 107),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6760 u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,⟨Z4216,(R Z7737 u28 28),Z4216,Z4216⟩⟩⟩,⟨⟨⟨Z164,Z4624,Z164,Z164⟩,⟨(R u7 Z1141 7),(R (R Z5325 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z6003 u68 68),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3506,Z6937,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4829 u76 76) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5411 u26 26) u90 90),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2556,(R Z6256 u28 28),Z2556,Z2556⟩,⟨Z3739,Z7154,Z3739,Z3739⟩⟩,⟨⟨Z682,(R Z5000 u100 100),Z682,Z682⟩,⟨Z1773,(R Z5561 u93 93),Z1773,Z1773⟩,⟨(R u121 Z2953 121),Z6580,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z3984 u76 76),(R Z7469 u104 104),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩,⟨⟨Z887,(R Z5185 u84 84),Z887,Z887⟩,⟨(R Z2055 u56 56),(R Z5703 u100 100),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6798 u68 68),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩,⟨(R (R (R Z4278 u26 26) u90 90) u107 107),(R Z7777 u104 104),(R (R (R Z4278 u26 26) u90 90) u107 107),(R (R (R Z4278 u26 26) u90 90) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4336 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z967 u84 84),(R Z5230 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2167,(R Z5801 u107 107),Z2167,Z2167⟩,⟨Z3355,(R Z6850 u68 68),Z3355,Z3355⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4739 u76 76) u100 100),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u121 Z1276 121),(R (R Z5348 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2364 62),(R Z6062 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3593,Z7012,Z3593,Z3593⟩⟩,⟨⟨Z514,(R Z4900 u76 76),Z514,Z514⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5449 u100 100),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2643 116),Z6376,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3818,(R Z7249 u28 28),Z3818,Z3818⟩⟩,⟨⟨(R u7 Z716 7),Z5052,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1836,(R Z5608 u107 107),Z1836,Z1836⟩,⟨(R u57 Z3020 57),(R (R Z6688 u104 104) u119 119),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4064,Z7553,Z4064,Z4064⟩⟩⟩,⟨⟨⟨Z35,(R Z4434 u107 107),Z35,Z35⟩,⟨Z1049,(R Z5268 u107 107),Z1049,Z1049⟩,⟨(R Z2212 u47 47),Z5859,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3415,Z6886,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z329 71),(R Z4771 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1376,(R (R Z5377 u26 26) u90 90),Z1376,Z1376⟩,⟨(R u111 (R Z2451 u79 79) 111),(R Z6130 u28 28),(R u111 (R Z2451 u79 79) 111),(R u111 (R Z2451 u79 79) 111)⟩,⟨Z3647,Z7064,Z3647,Z3647⟩⟩,⟨⟨Z564,(R (R (R Z4940 u26 26) u90 90) u100 100),Z564,Z564⟩,⟨(R u1 Z1674 1),Z5505,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2766 u118 118) u119 119),(R Z6432 u104 104),(R (R Z2766 u118 118) u119 119),(R (R Z2766 u118 118) u119 119)⟩,⟨Z3863,Z7300,Z3863,Z3863⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R (R (R Z5081 u26 26) u84 84) u90 90),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R u38 Z1925 38),(R (R Z5663 u100 100) u107 107),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z3071,(R Z6741 u68 68),Z3071,Z3071⟩,⟨(R Z4130 u84 84),(R Z7613 u104 104),(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4576,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u88 Z1103 88),Z5309,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2256,(R Z5972 u68 68),Z2256,Z2256⟩,⟨Z3470,Z6918,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4797 u26 26) u76 76) u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5396 u26 26) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2507,Z6206,Z2507,Z2507⟩,⟨Z3708,(R Z7108 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z4969 u93 93),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1726,(R (R Z5531 u93 93) u100 100),Z1726,Z1726⟩,⟨(R u57 Z2939 57),(R Z6538 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3885,Z7407,Z3885,Z3885⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1987 7),(R Z5683 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6770 u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨Z4236,(R (R Z7743 u28 28) u104 104),Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4650,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5330 u26 26) u90 90) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2313,(R (R Z6010 u68 68) u104 104),Z2313,Z2313⟩,⟨Z3512,(R Z6949 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R Z461 u26 26),(R Z4837 u76 76),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1557,(R (R Z5419 u93 93) u100 100),Z1557,Z1557⟩,⟨(R Z2584 u52 52),(R Z6276 u104 104),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3760,(R Z7178 u28 28),Z3760,Z3760⟩⟩,⟨⟨Z689,Z5016,Z689,Z689⟩,⟨Z1790,(R Z5568 u93 93),Z1790,Z1790⟩,⟨(R u121 Z2957 121),Z6602,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4002 u76 76) u100 100),(R Z7491 u28 28),(R (R Z4002 u76 76) u100 100),(R (R Z4002 u76 76) u100 100)⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5194 u26 26) u90 90) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u57 Z2093 57),(R Z5754 u107 107),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z3259 u119 119) u128 128),(R Z6806 u68 68),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩,⟨(R (R Z4284 u26 26) u90 90),Z7799,(R (R Z4284 u26 26) u90 90),(R (R Z4284 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4350,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),(R Z5235 u100 100),(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨Z2175,(R Z5816 u107 107),Z2175,Z2175⟩,⟨Z3373,(R (R Z6858 u68 68) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z306 7),(R Z4746 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1353,(R (R (R (R Z5354 u26 26) u90 90) u100 100) u107 107),Z1353,Z1353⟩,⟨(R u126 Z2377 126),Z6073,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3610,Z7038,Z3610,Z3610⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R (R Z4909 u84 84) u100 100),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1633,Z5466,Z1633,Z1633⟩,⟨(R Z2665 u119 119),(R Z6400 u119 119),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3825,(R (R Z7256 u28 28) u119 119),Z3825,Z3825⟩⟩,⟨⟨Z770,(R Z5060 u84 84),Z770,Z770⟩,⟨(R Z1844 u52 52),(R Z5618 u107 107),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u57 Z3030 57),(R Z6716 u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨Z4084,Z7570,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4478 u100 100) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1072,Z5276,Z1072,Z1072⟩,⟨Z2244,Z5878,Z2244,Z2244⟩,⟨Z3425,(R Z6891 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z335 7),(R Z4783 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1384,(R (R (R Z5382 u26 26) u90 90) u107 107),Z1384,Z1384⟩,⟨Z2469,(R Z6151 u104 104),Z2469,Z2469⟩,⟨Z3654,(R Z7072 u28 28),Z3654,Z3654⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4945 u26 26) u90 90),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u65 Z1694 65),(R (R Z5512 u93 93) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2777 62),(R Z6456 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3873,Z7316,Z3873,Z3873⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R (R (R Z5086 u26 26) u84 84) u90 90),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R u38 Z1933 38),(R Z5667 u100 100),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z6747 u68 68) u119 119),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨(R Z4158 u84 84),(R Z7645 u28 28),(R Z4158 u84 84),(R Z4158 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4596 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,(R (R (R Z5315 u26 26) u90 90) u100 100),Z1108,Z1108⟩,⟨Z2260,(R Z5984 u68 68),Z2260,Z2260⟩,⟨Z3475,Z6923,Z3475,Z3475⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4804 u76 76) u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1461,(R (R Z5401 u26 26) u90 90),Z1461,Z1461⟩,⟨(R u121 Z2538 121),(R Z6230 u119 119),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3715,(R Z7128 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z653,Z4986,Z653,Z653⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5545 u93 93),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u57 Z2943 57),(R Z6544 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z3918 u93 93),Z7430,(R Z3918 u93 93),(R Z3918 u93 93)⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5137 u84 84) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2016 71),(R Z5691 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3198 126),(R (R Z6783 u28 28) u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨(R (R Z4254 u26 26) u90 90),(R Z7750 u28 28),(R (R Z4254 u26 26) u90 90),(R (R Z4254 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4660,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R (R (R Z5334 u26 26) u90 90) u93 93),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R u111 Z2325 111),(R (R Z6028 u68 68) u119 119),(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3522,(R Z6972 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z484,(R (R Z4843 u76 76) u100 100),Z484,Z484⟩,⟨Z1566,(R Z5427 u93 93),Z1566,Z1566⟩,⟨(R u116 Z2590 116),(R Z6310 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3776,(R Z7197 u104 104),Z3776,Z3776⟩⟩,⟨⟨Z693,(R Z5027 u107 107),Z693,Z693⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5579 u93 93),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u121 Z2961 121),(R Z6626 u119 119),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4016 u76 76) u107 107),(R Z7523 u28 28),(R (R Z4016 u76 76) u107 107),(R (R Z4016 u76 76) u107 107)⟩⟩,⟨⟨Z917,(R (R (R Z5199 u26 26) u90 90) u107 107),Z917,Z917⟩,⟨(R u121 Z2117 121),Z5762,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3321,(R (R Z6813 u68 68) u104 104),Z3321,Z3321⟩,⟨(R (R Z4295 u26 26) u90 90),(R Z7808 u104 104),(R (R Z4295 u26 26) u90 90),(R (R Z4295 u26 26) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4306 u26 26) u90 90),(R Z7829 u119 119),(R u1 Z6 1)⟩,⟨Z941,(R (R Z5204 u26 26) u90 90),Z941,Z941⟩,⟨Z2136,Z5773,Z2136,Z2136⟩,⟨Z3333,(R (R Z6840 u28 28) u68 68),Z3333,Z3333⟩⟩,⟨⟨(R u38 Z267 38),Z4686,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u120 (R u88 Z1217 88) 120),(R (R (R Z5340 u26 26) u90 90) u100 100),(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,⟨Z2348,Z6040,Z2348,Z2348⟩,⟨Z3534,(R Z6993 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R Z491 u90 90),(R Z4863 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1597,Z5438,Z1597,Z1597⟩,⟨Z2626,Z6328,Z2626,Z2626⟩,⟨Z3784,(R Z7210 u104 104),Z3784,Z3784⟩⟩,⟨⟨Z701,Z5036,Z701,Z701⟩,⟨Z1822,(R Z5588 u100 100),Z1822,Z1822⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6636 u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4030 u76 76),(R (R Z7530 u28 28) u119 119),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4400 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1025,Z5243,Z1025,Z1025⟩,⟨Z2186,Z5833,Z2186,Z2186⟩,⟨Z3384,(R (R Z6868 u68 68) u119 119),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4755 u76 76) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1364 u28 28),(R (R (R Z5359 u26 26) u90 90) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2393 126),(R Z6082 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3616,Z7054,Z3616,Z3616⟩⟩,⟨⟨Z550,(R Z4919 u84 84),Z550,Z550⟩,⟨(R u88 Z1643 88),(R Z5475 u107 107),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z6412 u28 28),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3840,Z7274,Z3840,Z3840⟩⟩,⟨⟨Z780,(R (R (R Z5073 u26 26) u84 84) u90 90),Z780,Z780⟩,⟨Z1897,Z5636,Z1897,Z1897⟩,⟨(R u121 Z3045 121),(R Z6732 u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨Z4100,(R Z7591 u28 28),Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4506 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1082,Z5294,Z1082,Z1082⟩,⟨Z2249,(R Z5956 u68 68),Z2249,Z2249⟩,⟨Z3441,(R Z6896 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4789 u26 26) u76 76) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1390,(R (R (R Z5388 u26 26) u90 90) u107 107),Z1390,Z1390⟩,⟨(R (R Z2479 u47 47) u64 64),Z6182,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3675,Z7087,Z3675,Z3675⟩⟩,⟨⟨Z620,(R (R Z4951 u26 26) u90 90),Z620,Z620⟩,⟨(R u65 Z1703 65),(R (R (R Z5523 u93 93) u100 100) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6472,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3878,(R (R Z7357 u28 28) u104 104),Z3878,Z3878⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5103 u84 84) u93 93) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u38 Z1942 38),(R (R Z5673 u100 100) u107 107),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z3124,(R Z6757 u68 68),Z3124,Z3124⟩,⟨(R (R Z4192 u26 26) u90 90),(R Z7733 u28 28),(R (R Z4192 u26 26) u90 90),(R (R Z4192 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨Z161,(R Z4614 u107 107),Z161,Z161⟩,⟨Z1119,(R (R Z5321 u26 26) u90 90),Z1119,Z1119⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z6000 u68 68),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3501,Z6933,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4822 u76 76) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1541 126),(R (R Z5407 u26 26) u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2548 121),Z6245,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3735,Z7145,Z3735,Z3735⟩⟩,⟨⟨Z679,(R (R Z4993 u100 100) u107 107),Z679,Z679⟩,⟨(R (R Z1764 u100 100) u102 102),(R (R Z5555 u93 93) u107 107),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u121 Z2949 121),(R (R Z6566 u28 28) u119 119),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z3976 u76 76),(R (R Z7452 u28 28) u119 119),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨Z868,(R Z5170 u84 84),Z868,Z868⟩,⟨(R u38 Z2041 38),(R Z5698 u100 100),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z6789 u68 68),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩,⟨(R (R (R Z4268 u26 26) u90 90) u100 100),(R (R (R Z7762 u28 28) u104 104) u119 119),(R (R (R Z4268 u26 26) u90 90) u100 100),(R (R (R Z4268 u26 26) u90 90) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4322 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z961,Z5220,Z961,Z961⟩,⟨Z2162,Z5788,Z2162,Z2162⟩,⟨Z3351,(R (R Z6844 u28 28) u68 68),Z3351,Z3351⟩⟩,⟨⟨Z294,(R (R Z4733 u76 76) u84 84),Z294,Z294⟩,⟨(R u88 (R Z1229 u84 84) 88),(R (R Z5345 u26 26) u90 90),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R u62 Z2358 62),Z6052,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3579,(R Z6997 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z500,(R Z4885 u76 76),Z500,Z500⟩,⟨(R Z1604 u79 79),(R Z5446 u100 100),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R Z2635 u52 52),(R Z6364 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3803,Z7223,Z3803,Z3803⟩⟩,⟨⟨(R u7 Z707 7),Z5041,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1829,(R Z5594 u100 100),Z1829,Z1829⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6656 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4048 u76 76),Z7542,(R Z4048 u76 76),(R Z4048 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4408 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1044,(R Z5254 u100 100),Z1044,Z1044⟩,⟨Z2204,Z5846,Z2204,Z2204⟩,⟨Z3390,(R (R Z6880 u68 68) u119 119),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4766 u76 76) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1372,(R (R Z5374 u26 26) u90 90),Z1372,Z1372⟩,⟨(R u111 Z2441 111),Z6108,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3642,Z7059,Z3642,Z3642⟩⟩,⟨⟨Z557,(R (R Z4937 u26 26) u90 90),Z557,Z557⟩,⟨(R Z1655 u128 128),Z5489,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2741,Z6424,Z2741,Z2741⟩,⟨Z3860,Z7295,Z3860,Z3860⟩⟩,⟨⟨Z798,(R (R (R Z5078 u26 26) u84 84) u90 90),Z798,Z798⟩,⟨(R Z1920 u102 102),Z5648,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u121 Z3057 121),(R Z6736 u68 68),(R u121 Z3057 121),(R u121 Z3057 121)⟩,⟨(R Z4124 u84 84),Z7605,(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4564,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1100 u24 24) u30 30),Z5302,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2253,(R Z5962 u68 68),Z2253,Z2253⟩,⟨Z3447,(R Z6907 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z387,(R (R (R Z4793 u26 26) u76 76) u90 90),Z387,Z387⟩,⟨Z1427,(R (R Z5392 u26 26) u90 90),Z1427,Z1427⟩,⟨(R u111 Z2487 111),(R Z6196 u28 28),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3691,(R Z7097 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z632,Z4959,Z632,Z632⟩,⟨(R u38 Z1713 38),(R (R Z5527 u93 93) u100 100),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R Z2850 u56 56),(R Z6492 u119 119),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3882,(R Z7401 u28 28),Z3882,Z3882⟩⟩,⟨⟨(R u1 Z830 1),(R Z5122 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1977,(R (R Z5678 u100 100) u107 107),Z1977,Z1977⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6764 u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,⟨(R Z4220 u107 107),(R (R Z7740 u28 28) u119 119),(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩⟩,⟨⟨⟨Z166,Z4636,Z166,Z166⟩,⟨(R u7 Z1143 7),(R (R Z5326 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6004 u68 68),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3508,Z6939,Z3508,Z3508⟩⟩,⟨⟨Z436,(R Z4833 u76 76),Z436,Z436⟩,⟨Z1553,(R (R Z5413 u26 26) u90 90),Z1553,Z1553⟩,⟨Z2560,Z6260,Z2560,Z2560⟩,⟨Z3741,(R Z7163 u104 104),Z3741,Z3741⟩⟩,⟨⟨Z684,(R Z5001 u100 100),Z684,Z684⟩,⟨Z1779,(R Z5562 u93 93),Z1779,Z1779⟩,⟨(R u121 Z2954 121),(R Z6584 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R (R Z3986 u26 26) u76 76) u90 90),Z7470,(R (R (R Z3986 u26 26) u76 76) u90 90),(R (R (R Z3986 u26 26) u76 76) u90 90)⟩⟩,⟨⟨Z897,(R Z5188 u84 84),Z897,Z897⟩,⟨Z2083,(R Z5704 u100 100),Z2083,Z2083⟩,⟨(R Z3233 u64 64),(R Z6799 u68 68),(R Z3233 u64 64),(R Z3233 u64 64)⟩,⟨(R (R (R Z4279 u26 26) u90 90) u107 107),Z7778,(R (R (R Z4279 u26 26) u90 90) u107 107),(R (R (R Z4279 u26 26) u90 90) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4340,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z968 u84 84),(R Z5231 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2169,(R Z5809 u107 107),Z2169,Z2169⟩,⟨Z3357,(R (R Z6851 u68 68) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R Z298 u102 102),(R Z4741 u76 76),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u121 Z1277 121),(R (R Z5350 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z6064 u28 28),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3595,(R Z7017 u104 104),Z3595,Z3595⟩⟩,⟨⟨Z515,(R Z4903 u76 76),Z515,Z515⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5450 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2647 116),Z6380,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3821,(R Z7250 u28 28),Z3821,Z3821⟩⟩,⟨⟨(R u7 Z719 7),Z5053,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1839 u52 52),Z5610,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z3021 57),(R Z6713 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4073 u100 100),(R Z7557 u104 104),(R Z4073 u100 100),(R Z4073 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4442,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1053,Z5271,Z1053,Z1053⟩,⟨(R Z2214 u47 47),Z5865,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3417,Z6887,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4772 u76 76) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1378,(R (R Z5378 u26 26) u90 90),Z1378,Z1378⟩,⟨(R u111 (R (R Z2452 u79 79) u107 107) 111),(R Z6132 u28 28),(R u111 (R (R Z2452 u79 79) u107 107) 111),(R u111 (R (R Z2452 u79 79) u107 107) 111)⟩,⟨Z3649,Z7068,Z3649,Z3649⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4942 u26 26) u90 90),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u1 Z1675 1),Z5508,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2767 u118 118) u119 119),(R Z6446 u119 119),(R (R Z2767 u118 118) u119 119),(R (R Z2767 u118 118) u119 119)⟩,⟨Z3864,(R Z7302 u104 104),Z3864,Z3864⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R (R Z5082 u26 26) u84 84) u90 90),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R u38 Z1928 38),(R Z5664 u100 100),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6742 u68 68),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,⟨(R (R Z4136 u84 84) u93 93),Z7614,(R (R Z4136 u84 84) u93 93),(R (R Z4136 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4588,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u88 Z1104 88),Z5312,(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨Z2257,(R Z5974 u68 68),Z2257,Z2257⟩,⟨Z3471,Z6919,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4798 u26 26) u76 76) u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5397 u26 26) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2509 57),Z6212,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3710,Z7112,Z3710,Z3710⟩⟩,⟨⟨(R Z650 u93 93),(R Z4979 u100 100),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u38 Z1729 38),(R (R Z5542 u93 93) u107 107),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u57 Z2940 57),(R Z6541 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3886,(R Z7413 u28 28),Z3886,Z3886⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5132 u84 84) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1990 7),(R Z5685 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z3181 62),(R Z6772 u68 68),(R u62 Z3181 62),(R u62 Z3181 62)⟩,⟨Z4240,(R Z7744 u28 28),Z4240,Z4240⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4652,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),(R (R (R (R Z5331 u26 26) u90 90) u93 93) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2316 u47 47),(R (R Z6012 u68 68) u104 104),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3515,(R Z6958 u119 119),Z3515,Z3515⟩⟩,⟨⟨Z462,(R (R Z4839 u76 76) u100 100),Z462,Z462⟩,⟨Z1560,(R Z5421 u93 93),Z1560,Z1560⟩,⟨Z2585,Z6280,Z2585,Z2585⟩,⟨Z3762,Z7182,Z3762,Z3762⟩⟩,⟨⟨Z690,Z5017,Z690,Z690⟩,⟨Z1791,(R Z5571 u93 93),Z1791,Z1791⟩,⟨(R u121 Z2958 121),Z6604,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4010 u76 76),Z7497,(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5195 u26 26) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u57 Z2095 57),(R Z5757 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3317,(R (R Z6808 u28 28) u68 68),Z3317,Z3317⟩,⟨(R (R Z4286 u26 26) u90 90),(R Z7802 u119 119),(R (R Z4286 u26 26) u90 90),(R (R Z4286 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4356,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z5237,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2177,Z5821,Z2177,Z2177⟩,⟨Z3375,(R Z6859 u68 68),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z314 7),(R Z4747 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1355,(R (R (R Z5355 u26 26) u90 90) u100 100),Z1355,Z1355⟩,⟨(R u126 Z2380 126),Z6074,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3611,(R Z7043 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R Z4911 u84 84),(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨(R u88 Z1634 88),Z5468,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6404,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3830,Z7265,Z3830,Z3830⟩⟩,⟨⟨Z771,(R Z5063 u84 84),Z771,Z771⟩,⟨Z1871,(R Z5623 u107 107),Z1871,Z1871⟩,⟨(R u57 Z3031 57),(R (R Z6721 u28 28) u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4088 u107 107),Z7574,(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4480 u100 100) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1073 u93 93),(R Z5280 u107 107),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2245,Z5898,Z2245,Z2245⟩,⟨Z3427,Z6892,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4784 u26 26) u76 76) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1386,(R (R (R Z5383 u26 26) u90 90) u107 107),Z1386,Z1386⟩,⟨Z2472,Z6155,Z2472,Z2472⟩,⟨Z3656,Z7073,Z3656,Z3656⟩⟩,⟨⟨Z599,(R (R Z4946 u26 26) u90 90),Z599,Z599⟩,⟨(R u65 Z1695 65),(R Z5516 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6460,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3874,(R Z7322 u28 28),Z3874,Z3874⟩⟩,⟨⟨Z811,(R (R (R Z5087 u26 26) u84 84) u90 90),Z811,Z811⟩,⟨(R u38 Z1936 38),(R Z5668 u100 100),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u116 Z3105 116),(R Z6748 u68 68),(R u116 Z3105 116),(R u116 Z3105 116)⟩,⟨(R Z4162 u84 84),(R Z7646 u28 28),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4600 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1110,(R (R Z5317 u26 26) u90 90),Z1110,Z1110⟩,⟨Z2261,(R (R Z5990 u28 28) u68 68),Z2261,Z2261⟩,⟨Z3489,Z6925,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z415 65),(R Z4812 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1469 u30 30),(R (R Z5402 u26 26) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 Z2541 121),(R Z6232 u119 119),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3716,(R Z7129 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z654,Z4987,Z654,Z654⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5546 u93 93),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u57 Z2945 57),(R Z6548 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z3939 u107 107),(R Z7444 u28 28),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩,⟨⟨(R u65 Z854 65),(R Z5151 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z5692 u100 100),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u126 Z3199 126),(R Z6785 u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨(R (R Z4256 u26 26) u90 90),(R (R Z7754 u28 28) u104 104),(R (R Z4256 u26 26) u90 90),(R (R Z4256 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4666,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5335 u26 26) u90 90) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u111 Z2332 111),Z6029,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3524,Z6974,Z3524,Z3524⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4844 u76 76) u100 100),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1574,(R Z5429 u93 93),Z1574,Z1574⟩,⟨(R u116 Z2602 116),(R Z6311 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3778,Z7198,Z3778,Z3778⟩⟩,⟨⟨Z695,(R Z5028 u107 107),Z695,Z695⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5580 u93 93),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u121 Z2962 121),(R Z6628 u119 119),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4020 u76 76),(R Z7524 u28 28),(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩,⟨⟨Z922,(R (R Z5200 u26 26) u90 90),Z922,Z922⟩,⟨(R u121 Z2119 121),Z5766,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3322,(R Z6814 u68 68),Z3322,Z3322⟩,⟨(R (R Z4297 u26 26) u90 90),(R Z7818 u104 104),(R (R Z4297 u26 26) u90 90),(R (R Z4297 u26 26) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4308 u26 26) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z942,(R (R Z5206 u26 26) u90 90),Z942,Z942⟩,⟨Z2151,Z5777,Z2151,Z2151⟩,⟨Z3337,(R (R Z6841 u28 28) u68 68),Z3337,Z3337⟩⟩,⟨⟨Z268,Z4702,Z268,Z268⟩,⟨(R u120 (R u88 Z1223 88) 120),(R (R Z5342 u26 26) u90 90),(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨(R u62 Z2351 62),Z6044,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3572,(R Z6994 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4866 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1600 u79 79) u93 93),Z5439,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2630,(R Z6332 u104 104),Z2630,Z2630⟩,⟨Z3786,Z7211,Z3786,Z3786⟩⟩,⟨⟨Z702,Z5037,Z702,Z702⟩,⟨Z1823,(R (R Z5589 u100 100) u107 107),Z1823,Z1823⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6638,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R Z4036 u76 76),Z7532,(R Z4036 u76 76),(R Z4036 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4402 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1027,(R Z5248 u100 100),Z1027,Z1027⟩,⟨Z2187,Z5834,Z2187,Z2187⟩,⟨Z3385,(R (R Z6869 u68 68) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1365 u28 28),(R (R (R Z5361 u26 26) u90 90) u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u111 Z2429 111),(R Z6084 u104 104),(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3618,Z7055,Z3618,Z3618⟩⟩,⟨⟨Z551,(R Z4920 u84 84),Z551,Z551⟩,⟨Z1644,(R Z5476 u107 107),Z1644,Z1644⟩,⟨Z2719,Z6416,Z2719,Z2719⟩,⟨Z3854,(R Z7283 u104 104),Z3854,Z3854⟩⟩,⟨⟨Z782,(R (R (R (R Z5074 u26 26) u84 84) u90 90) u93 93),Z782,Z782⟩,⟨Z1911,Z5639,Z1911,Z1911⟩,⟨(R u121 Z3046 121),(R Z6733 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨Z4108,(R (R Z7592 u28 28) u104 104),Z4108,Z4108⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4510 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1086,Z5296,Z1086,Z1086⟩,⟨Z2250,(R Z5957 u68 68),Z2250,Z2250⟩,⟨Z3443,Z6897,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1391,(R (R (R Z5389 u26 26) u90 90) u107 107),Z1391,Z1391⟩,⟨(R Z2480 u64 64),Z6188,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3677,Z7088,Z3677,Z3677⟩⟩,⟨⟨Z621,Z4953,Z621,Z621⟩,⟨(R u65 Z1704 65),(R (R Z5524 u93 93) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2836,(R Z6476 u104 104),Z2836,Z2836⟩,⟨Z3879,(R Z7358 u28 28),Z3879,Z3879⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5110 u84 84) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u38 Z1945 38),(R (R Z5674 u100 100) u107 107),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6758 u68 68),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,⟨(R Z4200 u93 93),(R Z7734 u28 28),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨Z162,(R Z4618 u107 107),Z162,Z162⟩,⟨(R Z1127 u118 118),(R (R Z5322 u26 26) u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6001 u68 68),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3503,Z6934,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4825 u76 76) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1542 126),(R (R Z5408 u26 26) u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2550 121),Z6248,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3737,(R Z7147 u104 104),Z3737,Z3737⟩⟩,⟨⟨Z680,(R Z4994 u100 100),Z680,Z680⟩,⟨Z1765,(R (R Z5557 u93 93) u107 107),Z1765,Z1765⟩,⟨(R u121 Z2950 121),(R (R Z6568 u28 28) u119 119),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z3978 u76 76) u84 84),Z7461,(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨Z877,(R Z5171 u84 84),Z877,Z877⟩,⟨(R u38 Z2043 38),(R Z5700 u100 100),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z3211,(R Z6793 u68 68),Z3211,Z3211⟩,⟨(R (R Z4274 u26 26) u90 90),(R (R Z7765 u28 28) u119 119),(R (R Z4274 u26 26) u90 90),(R (R Z4274 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4332,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z964 u84 84),(R (R Z5223 u93 93) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2164,(R Z5794 u107 107),Z2164,Z2164⟩,⟨Z3352,(R (R (R Z6847 u28 28) u68 68) u119 119),Z3352,Z3352⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4735 u26 26) u76 76) u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1235,(R (R Z5346 u26 26) u90 90),Z1235,Z1235⟩,⟨(R u62 Z2360 62),Z6053,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3589,Z7009,Z3589,Z3589⟩⟩,⟨⟨Z503,(R Z4887 u76 76),Z503,Z503⟩,⟨(R (R Z1605 u79 79) u93 93),(R Z5447 u100 100),(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨(R Z2637 u52 52),Z6370,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3805,(R Z7228 u28 28),Z3805,Z3805⟩⟩,⟨⟨(R u7 Z710 7),Z5049,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1831,(R Z5596 u100 100),Z1831,Z1831⟩,⟨Z3018,(R Z6672 u119 119),Z3018,Z3018⟩,⟨Z4056,(R Z7547 u104 104),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4416 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1046,(R Z5256 u100 100),Z1046,Z1046⟩,⟨Z2209,Z5849,Z2209,Z2209⟩,⟨Z3412,Z6884,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4768 u26 26) u76 76) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1373,(R (R Z5375 u26 26) u90 90),Z1373,Z1373⟩,⟨(R u111 (R (R Z2449 u79 79) u107 107) 111),Z6112,(R u111 (R (R Z2449 u79 79) u107 107) 111),(R u111 (R (R Z2449 u79 79) u107 107) 111)⟩,⟨Z3644,Z7061,Z3644,Z3644⟩⟩,⟨⟨Z559,(R (R (R Z4938 u26 26) u90 90) u93 93),Z559,Z559⟩,⟨(R u1 Z1663 1),Z5492,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2744,Z6428,Z2744,Z2744⟩,⟨Z3861,(R Z7297 u28 28),Z3861,Z3861⟩⟩,⟨⟨Z799,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),Z799,Z799⟩,⟨(R Z1921 u102 102),Z5649,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u121 Z3059 121),(R (R Z6738 u28 28) u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R (R (R Z4126 u26 26) u84 84) u90 90),(R Z7607 u104 104),(R (R (R Z4126 u26 26) u84 84) u90 90),(R (R (R Z4126 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4568,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1101 u30 30),Z5306,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2254,(R Z5964 u68 68),Z2254,Z2254⟩,⟨Z3458,Z6910,Z3458,Z3458⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5393 u26 26) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2493,Z6200,Z2493,Z2493⟩,⟨Z3696,Z7100,Z3696,Z3696⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z4964,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R u38 Z1723 38),(R (R Z5528 u93 93) u100 100),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2851,(R Z6534 u28 28),Z2851,Z2851⟩,⟨Z3883,Z7403,Z3883,Z3883⟩⟩,⟨⟨(R u65 Z840 65),(R Z5125 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1981 7),(R (R Z5679 u100 100) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6766 u68 68),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,⟨Z4228,(R Z7741 u28 28),Z4228,Z4228⟩⟩⟩,⟨⟨⟨Z194,Z4644,Z194,Z194⟩,⟨(R u7 Z1145 7),(R (R (R Z5327 u26 26) u90 90) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2295,(R Z6006 u68 68),Z2295,Z2295⟩,⟨Z3509,(R Z6941 u104 104),Z3509,Z3509⟩⟩,⟨⟨Z440,(R Z4834 u76 76),Z440,Z440⟩,⟨Z1554,(R (R Z5414 u26 26) u90 90),Z1554,Z1554⟩,⟨(R Z2581 u52 52),Z6268,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3756,(R (R Z7166 u104 104) u119 119),Z3756,Z3756⟩⟩,⟨⟨Z686,Z5013,Z686,Z686⟩,⟨Z1787,(R Z5565 u93 93),Z1787,Z1787⟩,⟨(R u121 Z2955 121),(R Z6598 u119 119),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R (R Z3988 u26 26) u76 76) u90 90),(R Z7479 u104 104),(R (R (R Z3988 u26 26) u76 76) u90 90),(R (R (R Z3988 u26 26) u76 76) u90 90)⟩⟩,⟨⟨Z909,(R Z5192 u84 84),Z909,Z909⟩,⟨(R u57 Z2086 57),(R Z5707 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z6801 u68 68) u104 104),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩,⟨(R (R (R Z4280 u26 26) u90 90) u107 107),(R Z7787 u104 104),(R (R (R Z4280 u26 26) u90 90) u107 107),(R (R (R Z4280 u26 26) u90 90) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4342,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z969,(R Z5233 u93 93),Z969,Z969⟩,⟨Z2171,(R Z5810 u107 107),Z2171,Z2171⟩,⟨Z3359,(R Z6852 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4742 u76 76) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5351 u26 26) u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u62 Z2367 62),Z6068,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3596,Z7018,Z3596,Z3596⟩⟩,⟨⟨Z519,(R (R (R Z4905 u26 26) u84 84) u90 90),Z519,Z519⟩,⟨(R (R (R Z1631 u24 24) u28 28) u64 64),(R Z5452 u100 100),(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R (R Z1631 u24 24) u28 28) u64 64)⟩,⟨(R u116 Z2648 116),(R Z6382 u104 104),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3823,(R (R Z7252 u28 28) u104 104),Z3823,Z3823⟩⟩,⟨⟨(R u7 Z722 7),Z5056,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1842 u52 52),Z5615,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u57 Z3022 57),(R Z6714 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4074 u100 100),(R Z7563 u119 119),(R Z4074 u100 100),(R Z4074 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4450,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1056,Z5273,Z1056,Z1056⟩,⟨Z2242,Z5868,Z2242,Z2242⟩,⟨Z3422,Z6888,Z3422,Z3422⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4775 u76 76) u107 107),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1379,(R (R Z5380 u26 26) u90 90),Z1379,Z1379⟩,⟨(R u111 (R (R Z2453 u79 79) u107 107) 111),Z6148,(R u111 (R (R Z2453 u79 79) u107 107) 111),(R u111 (R (R Z2453 u79 79) u107 107) 111)⟩,⟨Z3651,Z7069,Z3651,Z3651⟩⟩,⟨⟨(R Z570 u28 28),(R (R (R Z4943 u26 26) u90 90) u107 107),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u65 Z1689 65),(R (R Z5509 u93 93) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2769 u118 118) u119 119),(R Z6448 u119 119),(R (R Z2769 u118 118) u119 119),(R (R Z2769 u118 118) u119 119)⟩,⟨Z3866,Z7303,Z3866,Z3866⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R (R Z5083 u26 26) u84 84) u90 90),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R u38 Z1930 38),(R Z5665 u100 100),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z6743 u68 68) u104 104),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨(R (R Z4142 u84 84) u100 100),(R Z7623 u104 104),(R (R Z4142 u84 84) u100 100),(R (R Z4142 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4592 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u88 Z1105 88),(R (R (R Z5313 u26 26) u90 90) u93 93),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2258,(R Z5976 u68 68),Z2258,Z2258⟩,⟨Z3472,Z6920,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4799 u76 76) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5398 u26 26) u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u57 Z2512 57),(R Z6214 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3712,(R Z7113 u104 104),Z3712,Z3712⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4981,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1746,(R Z5543 u93 93),Z1746,Z1746⟩,⟨(R u57 Z2941 57),(R Z6542 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z3895 u76 76),Z7416,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5134 u84 84) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1993 7),(R Z5688 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z3191 62),(R (R Z6774 u68 68) u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩,⟨Z4248,(R Z7748 u28 28),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4654,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R (R (R Z5332 u26 26) u90 90) u93 93),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R Z2318 u47 47),(R Z6014 u68 68),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3519,(R Z6961 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z466 u26 26),(R (R (R Z4840 u76 76) u100 100) u107 107),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1564,(R (R Z5422 u93 93) u107 107),Z1564,Z1564⟩,⟨(R Z2586 u52 52),(R Z6292 u119 119),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3763,(R Z7192 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z691,Z5019,Z691,Z691⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5573 u93 93),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u121 Z2959 121),(R Z6610 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4012 u76 76),Z7508,(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5196 u26 26) u90 90) u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 Z2099 57),(R Z5759 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3318,(R Z6810 u68 68),Z3318,Z3318⟩,⟨(R (R Z4288 u26 26) u90 90),(R Z7803 u104 104),(R (R Z4288 u26 26) u90 90),(R (R Z4288 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4368,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z995 u24 24) u28 28) u52 52),(R Z5238 u107 107),(R (R (R Z995 u24 24) u28 28) u52 52),(R (R (R Z995 u24 24) u28 28) u52 52)⟩,⟨Z2180,Z5824,Z2180,Z2180⟩,⟨Z3378,(R Z6863 u68 68),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z315 7),(R Z4749 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1358,(R (R (R Z5356 u26 26) u90 90) u100 100),Z1358,Z1358⟩,⟨(R u126 Z2384 126),Z6076,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3613,Z7046,Z3613,Z3613⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),(R (R Z4912 u84 84) u107 107),(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨(R u88 Z1637 88),Z5471,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u116 Z2694 116),(R Z6409 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3833,(R Z7267 u104 104),Z3833,Z3833⟩⟩,⟨⟨Z774,(R Z5067 u84 84),Z774,Z774⟩,⟨(R u38 Z1873 38),(R Z5624 u107 107),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u57 Z3032 57),(R Z6724 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨Z4092,(R Z7588 u28 28),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4486 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1074 u93 93),(R Z5284 u107 107),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2246,Z5902,Z2246,Z2246⟩,⟨Z3428,Z6893,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R (R Z4785 u26 26) u76 76) u90 90) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1387,(R (R (R Z5384 u26 26) u90 90) u107 107),Z1387,Z1387⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z6168 u119 119),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3658,Z7075,Z3658,Z3658⟩⟩,⟨⟨Z606,(R (R Z4947 u26 26) u90 90),Z606,Z606⟩,⟨(R u65 Z1698 65),(R Z5517 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2781 62),Z6462,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3875,(R Z7333 u28 28),Z3875,Z3875⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5088 u84 84) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u38 Z1937 38),(R Z5670 u100 100),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u116 Z3106 116),(R Z6749 u68 68),(R u116 Z3106 116),(R u116 Z3106 116)⟩,⟨(R Z4170 u84 84),(R Z7648 u28 28),(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4602 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u88 Z1113 88),(R (R (R Z5318 u26 26) u90 90) u107 107),(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨Z2262,(R (R Z5992 u28 28) u68 68),Z2262,Z2262⟩,⟨Z3495,(R Z6927 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4813 u76 76) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1470 u30 30),(R (R Z5403 u26 26) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2542 121),Z6236,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3719,(R Z7130 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z657,Z4989,Z657,Z657⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5547 u93 93),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u57 Z2946 57),(R (R Z6550 u28 28) u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3947,(R Z7446 u28 28),Z3947,Z3947⟩⟩,⟨⟨(R u65 Z856 65),(R Z5155 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z5693 u100 100),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u126 Z3205 126),(R Z6786 u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩,⟨(R (R (R Z4258 u26 26) u90 90) u93 93),(R Z7755 u28 28),(R (R (R Z4258 u26 26) u90 90) u93 93),(R (R (R Z4258 u26 26) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4668,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5336 u26 26) u90 90) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u111 Z2334 111),Z6030,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3525,Z6976,Z3525,Z3525⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4847 u76 76) u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1578,(R Z5431 u100 100),Z1578,Z1578⟩,⟨(R Z2611 u118 118),(R Z6312 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3780,(R Z7205 u28 28),Z3780,Z3780⟩⟩,⟨⟨Z696,Z5029,Z696,Z696⟩,⟨(R Z1817 u107 107),(R Z5582 u93 93),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2963 121),Z6632,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4022 u76 76),(R Z7525 u28 28),(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩,⟨⟨Z926,(R (R Z5201 u26 26) u90 90),Z926,Z926⟩,⟨(R u121 Z2126 121),Z5767,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3323,(R Z6822 u68 68),Z3323,Z3323⟩,⟨(R (R Z4298 u26 26) u90 90),Z7819,(R (R Z4298 u26 26) u90 90),(R (R Z4298 u26 26) u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29244 ok29244)
