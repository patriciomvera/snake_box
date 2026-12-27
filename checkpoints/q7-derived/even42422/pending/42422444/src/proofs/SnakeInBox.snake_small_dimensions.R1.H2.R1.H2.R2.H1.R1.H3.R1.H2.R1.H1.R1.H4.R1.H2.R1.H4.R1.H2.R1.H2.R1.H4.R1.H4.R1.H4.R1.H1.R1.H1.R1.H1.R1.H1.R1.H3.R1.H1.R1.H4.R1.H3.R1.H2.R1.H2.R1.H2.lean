import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s28622 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119856096297046) (lf 90117) (lf 90117)) (node (lf 1035923583015338118) (lf 8412670155297269645356) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698569923) (lf 7305649318299359805448) (lf 14698569923) (lf 14698569923)) (node (lf 3326217) (lf 828753601907441700) (lf 3326217) (lf 3326217))) (node (node (lf 109960357789828) (lf 126456051843126) (lf 109960357789828) (lf 109960357789828)) (node (lf 20669825044) (lf 8265096213702441074752) (lf 20669825044) (lf 20669825044)) (node (lf 122610379350227) (lf 747674506507845644) (lf 122610379350227) (lf 122610379350227)) (node (lf 3359035) (lf 972885284000301124) (lf 3359035) (lf 3359035))) (node (node (lf 12013756563) (lf 8412490002516081475612) (lf 12013756563) (lf 12013756563)) (node (lf 1144019871287656606) (lf 1008926169741606998) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1876195) (lf 7969732111551181389844) (lf 1876195) (lf 1876195)) (lf 3162479)) (node (node (lf 4228112407) (lf 1116992771199516712) (lf 4228112407) (lf 4228112407)) (node (lf 48933166964745) (lf 134703463465030) (lf 48933166964745) (lf 48933166964745)) (node (lf 1728691) (lf 999881586956959766) (lf 1728691) (lf 1728691)) (lf 15301640199))) (node (node (node (lf 1204359) (lf 1026943867054456843) (lf 1204359) (lf 1204359)) (node (lf 11745452195) (lf 9150611975841031946284) (lf 11745452195) (lf 11745452195)) (node (lf 121510330671253) (lf 74774173057032) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227927) (lf 972878685588357156) (lf 3227927) (lf 3227927))) (node (node (lf 6346382602072256233604) (lf 125357748158536) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 135802102669463) (lf 9371972915721065496640) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241869853) (lf 7969741114352389636108) (lf 6241869853) (lf 6241869853)) (node (lf 3260743) (lf 972881980499361854) (lf 3260743) (lf 3260743))) (node (node (lf 116558702747780) (lf 8412616103305648078876) (lf 116558702747780) (lf 116558702747780)) (node (lf 5033730115) (lf 9150593986731289870426) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 999880487445331988) (lf 1892455) (lf 1892455)) (lf 3473785)) (node (node (lf 10625756967207516225552) (lf 1117002666804314152) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14564270277) (lf 630578717843881992) (lf 14564270277) (lf 14564270277)) (node (lf 17114800375) (lf 738675003700281370) (lf 17114800375) (lf 17114800375)) (lf 981870486713761803))) (node (node (node (lf 2483134469) (lf 10469687324) (lf 2483134469) (lf 2483134469)) (node (lf 95119165653132) (lf 8486403093894271664182) (lf 95119165653132) (lf 95119165653132)) (node (lf 103367511432038939215052822) (lf 8191246156226359771144) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3293473) (lf 909828290939273254) (lf 3293473) (lf 3293473))) (node (node (lf 1433745) (lf 17046683734) (lf 1433745) (lf 1433745)) (node (lf 136352328261814) (lf 1144024264971305032) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701915) (lf 5682272796012252938260) (lf 69825498701915) (lf 69825498701915)) (lf 3391829)) (node (node (lf 120407060603027) (lf 8412697168098940895260) (lf 120407060603027) (lf 120407060603027)) (node (lf 5704851525) (lf 134699301601288) (lf 5704851525) (lf 5704851525)) (node (lf 2040037) (lf 7969903248337021779988) (lf 2040037) (lf 2040037)) (lf 3506559)) (node (node (lf 15235113123) (lf 1144037459110920232) (lf 15235113123) (lf 15235113123)) (node (lf 6241738765) (lf 7969660047360073564168) (lf 6241738765) (lf 6241738765)) (node (lf 893021) (lf 972862187813339162) (lf 893021) (lf 893021)) (lf 136348502523944))) (node (node (node (lf 188423) (lf 16643981352) (lf 188423) (lf 188423)) (node (lf 12819226795) (lf 9150566945342316298294) (lf 12819226795) (lf 12819226795)) (node (lf 136904298930389) (lf 7969660049559096819724) (lf 136904298930389) (lf 136904298930389)) (node (lf 3457325) (lf 12348932144) (lf 3457325) (lf 3457325))) (node (node (lf 3288473609) (lf 774704900767809564) (lf 3288473609) (lf 3288473609)) (node (lf 4362592303) (lf 1008922871206690900) (lf 4362592303) (lf 4362592303)) (node (lf 1144037465621381278) (lf 7010456383720266088468) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3539291)) (node (node (lf 121506572230797) (lf 900814488306286632) (lf 121506572230797) (lf 121506572230797)) (node (lf 47833655337027) (lf 1103490771363348516) (lf 47833655337027) (lf 47833655337027)) (node (lf 1648386740299874350) (lf 891795194289324054) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 12885426187)) (node (node (lf 94569074278532) (lf 864785692227010604) (lf 94569074278532) (lf 94569074278532)) (node (lf 14966972615) (lf 7305604282303086018568) (lf 14966972615) (lf 14966972615)) (node (lf 3162371) (lf 891806189405683744) (lf 3162371) (lf 3162371)) (lf 1116998268757737483)))) (node (node (node (node (lf 155659) (lf 125351037157387) (lf 155659) (lf 155659)) (node (lf 26940786663461) (lf 1008900880974135340) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933972369429) (lf 747672308155727880) (lf 48933972369429) (lf 48933972369429)) (node (lf 3293453) (lf 765702099828031524) (lf 3293453) (lf 3293453))) (node (node (lf 221195) (lf 116561118134336) (lf 221195) (lf 221195)) (node (lf 65424633159703) (lf 9371900858127027437632) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610245066955) (lf 891789696731185164) (lf 122610245066955) (lf 122610245066955)) (node (lf 3506491) (lf 972886383511928902) (lf 3506491) (lf 3506491))) (node (node (lf 1946329107) (lf 7822239228152575868956) (lf 1946329107) (lf 1946329107)) (node (lf 1581121) (lf 1144034160575987798) (lf 1581121) (lf 1581121)) (node (lf 1859747) (lf 7010510426915794632724) (lf 1859747) (lf 1859747)) (lf 3342703)) (node (node (lf 12819095707) (lf 105558888153128) (lf 12819095707) (lf 12819095707)) (node (lf 1477229061188665352) (lf 1103490773510832196) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 2007253) (lf 972878684648833046) (lf 2007253) (lf 2007253)) (lf 15435874315))) (node (node (node (lf 1335435) (lf 1144037459110920203) (lf 1335435) (lf 1335435)) (node (lf 26941055131661) (lf 9372062976718496792620) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002017000365523092) (lf 909828288926007304) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162395) (lf 8191237164420267802660) (lf 3162395) (lf 3162395))) (node (node (lf 774704907278172292) (lf 14227783764) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 105015642742935) (lf 954873077937373256) (lf 105015642742935) (lf 105015642742935)) (node (lf 761941) (lf 101164465389580) (lf 761941) (lf 761941)) (node (lf 3408201) (lf 8191327254005001420868) (lf 3408201) (lf 3408201))) (node (node (lf 10256777044239291965446) (lf 8265096193911231774748) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 14161584323) (lf 9371981937213971415130) (lf 14161584323) (lf 14161584323)) (node (lf 13208400238163494748198) (lf 972878684514615316) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3219847)) (node (node (lf 2885984291) (lf 1026937269984591912) (lf 2885984291) (lf 2885984291)) (node (lf 1646729) (lf 7969624018563054534664) (lf 1646729) (lf 1646729)) (node (lf 17114783927) (lf 891797393312579610) (lf 17114783927) (lf 17114783927)) (lf 94567060045864))) (node (node (node (lf 9463472261) (lf 126454307012636) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 8265096208204882935862) (lf 1433647) (lf 1433647)) (node (lf 66526426882133) (lf 5534689831825006821388) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227943) (lf 7969849215037097885734) (lf 3227943) (lf 3227943))) (node (node (lf 1302663) (lf 136354072559706) (lf 1302663) (lf 1302663)) (node (lf 16644571321) (lf 9150566955237920948296) (lf 16644571321) (lf 16644571321)) (node (lf 105785658228184424664121374) (lf 828744804740546580) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3359063)) (node (node (lf 981870491076804746) (lf 8412724189696705167388) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 117111478853827) (lf 1103500665089097736) (lf 117111478853827) (lf 117111478853827)) (node (lf 136354878750920) (lf 693636808134836246) (lf 136354878750920) (lf 136354878750920)) (lf 9060401163)) (node (node (lf 3020202019) (lf 1117019159478976552) (lf 3020202019) (lf 3020202019)) (node (lf 1695823) (lf 675614713043927048) (lf 1695823) (lf 1695823)) (node (lf 1810621) (lf 7969849208440028119066) (lf 1810621) (lf 1810621)) (lf 94567060389932))) (node (node (node (lf 1237127) (lf 11543429164) (lf 1237127) (lf 1237127)) (node (lf 35737416605737) (lf 8486529194683838267446) (lf 35737416605737) (lf 35737416605737)) (node (lf 123159866671304) (lf 828744804203675660) (lf 123159866671304) (lf 123159866671304)) (node (lf 3244337) (lf 972885277557686320) (lf 3244337) (lf 3244337))) (node (node (lf 1187977) (lf 954848888546983964) (lf 1187977) (lf 1187977)) (node (lf 69823350956063) (lf 1144030862041071700) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332690018337) (lf 7969687075554907602964) (lf 53332690018337) (lf 53332690018337)) (lf 3408225)) (node (node (lf 990878240020267148) (lf 1008900880973791272) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 56630687899719) (lf 1103486373450989606) (lf 56630687899719) (lf 56630687899719)) (node (lf 974931) (lf 828752501456273430) (lf 974931) (lf 974931)) (lf 14228185172)) (node (node (lf 1026915284114751620) (lf 8486367059599694495788) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646737) (lf 74770012176392) (lf 1646737) (lf 1646737)) (node (lf 3260675) (lf 104465953177632) (lf 3260675) (lf 3260675)) (lf 109960223178824)))) (node (node (node (node (lf 548883) (lf 139646433148939) (lf 548883) (lf 548883)) (node (lf 1333088032240467976) (lf 1144008871808516140) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 12544200349672429731860) (lf 7969741112153366380552) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3260687) (lf 101166076002340) (lf 3260687) (lf 3260687))) (node (node (lf 1269899) (lf 125357211287616) (lf 1269899) (lf 1269899)) (node (lf 105015777091763) (lf 1116998268757917760) (lf 105015777091763) (lf 105015777091763)) (node (lf 999920078253867210) (lf 828752500785184780) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3408193) (lf 999910180299456586) (lf 3408193) (lf 3408193))) (node (node (lf 10182981046450943836164) (lf 9150404801462079504412) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 175926222913568) (lf 1144037459110920278) (lf 175926222913568) (lf 175926222913568)) (node (lf 1603340847750594596) (lf 8191102047635353419796) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3424627)) (node (node (lf 14966841503) (lf 1035933474257109032) (lf 14966841503) (lf 14966841503)) (node (lf 110514274869385) (lf 134704670818392) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121147479) (lf 8191210135125922136086) (lf 8121147479) (lf 8121147479)) (lf 17046757502))) (node (node (node (lf 1597603) (lf 1144039659006836836) (lf 1597603) (lf 1597603)) (node (lf 59926672416781) (lf 8412580088802280210486) (lf 59926672416781) (lf 59926672416781)) (node (lf 48934106488855) (lf 7231979435594699227144) (lf 48934106488855) (lf 48934106488855)) (node (lf 3375389) (lf 972867686848200740) (lf 3375389) (lf 3375389))) (node (node (lf 253963) (lf 126458065109076) (lf 253963) (lf 253963)) (node (lf 7010591510958326464662) (lf 8486457146985404858440) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853205) (lf 882806691430170636) (lf 14832853205) (lf 14832853205)) (node (lf 3162443) (lf 972886378545872966) (lf 3162443) (lf 3162443))) (node (node (lf 86871553228934) (lf 9371900838335818137628) (lf 86871553228934) (lf 86871553228934)) (node (lf 15235342531) (lf 9371972933313251541088) (lf 15235342531) (lf 15235342531)) (node (lf 15503777959) (lf 7969849205141493235732) (lf 15503777959) (lf 15503777959)) (lf 3441021)) (node (node (lf 11208532131) (lf 125351037157416) (lf 11208532131) (lf 11208532131)) (node (lf 6107521091) (lf 666607513789169672) (lf 6107521091) (lf 6107521091)) (node (lf 206716307161176) (lf 6272640667264605274138) (lf 206716307161176) (lf 206716307161176)) (lf 9060401192))) (node (node (node (lf 10000375941) (lf 12885426216) (lf 10000375941) (lf 10000375941)) (node (lf 7449485359) (lf 9371900852629469298742) (lf 7449485359) (lf 7449485359)) (node (lf 53332287332425) (lf 6124985642184786214924) (lf 53332287332425) (lf 53332287332425)) (node (lf 3408169) (lf 8191327237512327004198) (lf 3408169) (lf 3408169))) (node (node (lf 1695903) (lf 136354475212896) (lf 1695903) (lf 1695903)) (node (lf 172627486654490) (lf 9150593976835685220424) (lf 172627486654490) (lf 172627486654490)) (node (lf 123710025195679) (lf 7453160227091591118868) (lf 123710025195679) (lf 123710025195679)) (lf 3211609)) (node (node (lf 18143888236557) (lf 8486529180390187106332) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377182341) (lf 1103490770289606676) (lf 125908377182341) (lf 125908377182341)) (node (lf 1654954) (lf 7010456384819777716246) (lf 1654954) (lf 1654954)) (lf 1105960)) (node (node (lf 2751766533) (lf 7822239236948668891180) (lf 2751766533) (lf 2751766533)) (node (lf 6375989319) (lf 828744803935240200) (lf 6375989319) (lf 6375989319)) (node (lf 1720444884563640414) (lf 101166075904032) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1144008871808172043))) (node (node (node (lf 40134926016521) (lf 136350985551916) (lf 40134926016521) (lf 40134926016521)) (node (lf 11215841098488869093392) (lf 9372062982216054931510) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1117015867454554312) (lf 6125012663782550487052) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3424565) (lf 999917870841004080) (lf 3424565) (lf 3424565))) (node (node (lf 1812127763) (lf 1026906483658653724) (lf 1812127763) (lf 1812127763)) (node (lf 106115691372703) (lf 8486511196778003169364) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401323098144) (lf 101165002129428) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3342691)) (node (node (lf 1302559) (lf 1144008871808172072) (lf 1302559) (lf 1302559)) (node (lf 927851487757353094) (lf 1103503965637296166) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2007267) (lf 747680004737122326) (lf 2007267) (lf 2007267)) (lf 704523)) (node (node (lf 56628540153895) (lf 8043681230626878980140) (lf 56628540153895) (lf 56628540153895)) (node (lf 5839167571) (lf 972852292208558088) (lf 5839167571) (lf 5839167571)) (node (lf 3514795) (lf 122058139484192) (lf 3514795) (lf 3514795)) (lf 1144024265575612488)))) (node (node (node (node (lf 1138821) (lf 1117012562409111563) (lf 1138821) (lf 1138821)) (node (lf 3154485291) (lf 8486511174787770613804) (lf 3154485291) (lf 3154485291)) (node (lf 117112149942421) (lf 101164196954120) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195157) (lf 972867685371478052) (lf 3195157) (lf 3195157))) (node (node (lf 3020136461) (lf 116561655005256) (lf 3020136461) (lf 3020136461)) (node (lf 105015777091735) (lf 9150566950839874437184) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810525) (lf 738667312084975628) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 7969876249829001691198) (lf 3547567) (lf 3547567))) (node (node (lf 954848892909928580) (lf 7822320292945868685340) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953567416) (lf 1144040757645852758) (lf 12953567416) (lf 12953567416)) (node (lf 15369789637) (lf 101165002260500) (lf 15369789637) (lf 15369789637)) (lf 3375481)) (node (node (lf 53330676293649) (lf 981894675969933352) (lf 53330676293649) (lf 53330676293649)) (node (lf 13490512009) (lf 630578716770140168) (lf 13490512009) (lf 13490512009)) (node (lf 8523800631) (lf 7969885235038023893014) (lf 8523800631) (lf 8523800631)) (lf 864776894657298443))) (node (node (node (lf 1409359877) (lf 100066027552796) (lf 1409359877) (lf 1409359877)) (node (lf 95119232770189) (lf 900819986804178998) (lf 95119232770189) (lf 95119232770189)) (node (lf 65427317907479) (lf 7969876220142187741192) (lf 65427317907479) (lf 65427317907479)) (node (lf 3178785) (lf 972868784883105830) (lf 3178785) (lf 3178785))) (node (node (lf 81605370723245044590002182) (lf 15033172054) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076653869361651826838) (lf 1008916274136924232) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832803997) (lf 7969849200743446724620) (lf 14832803997) (lf 14832803997)) (lf 3440973)) (node (node (lf 1269787) (lf 1035913683047989276) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 9372063008604333998182) (lf 1613893) (lf 1613893)) (node (lf 15504023753) (lf 8191237155624174780436) (lf 15504023753) (lf 15504023753)) (lf 3359103)) (node (node (lf 11476983971) (lf 1117012562409111592) (lf 11476983971) (lf 11476983971)) (node (lf 14698504387) (lf 7010429355525432049672) (lf 14698504387) (lf 14698504387)) (node (lf 16712130777) (lf 7305676349792728727578) (lf 16712130777) (lf 16712130777)) (lf 123151745089547))) (node (node (node (lf 13221666949) (lf 14630469672) (lf 13221666949) (lf 13221666949)) (node (lf 4228243495) (lf 1035927976699150390) (lf 4228243495) (lf 4228243495)) (node (lf 12691792317210438565960) (lf 7010429357724455305228) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3244331) (lf 104465953177648) (lf 3244331) (lf 3244331))) (node (node (lf 1140957193) (lf 139653278580836) (lf 1140957193) (lf 1140957193)) (node (lf 12684992669) (lf 9150620998433449492552) (lf 12684992669) (lf 12684992669)) (node (lf 140202699612319) (lf 6051225691885624573972) (lf 140202699612319) (lf 140202699612319)) (lf 3359067)) (node (node (lf 10478164982626875817996) (lf 9371981903129110954012) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8412670170696942895236) (lf 1103500666028621846) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 892973) (lf 747680004065984534) (lf 892973) (lf 892973)) (lf 11543085067)) (node (node (lf 6778298373) (lf 8486322023603420708908) (lf 6778298373) (lf 6778298373)) (node (lf 1695943) (lf 8191029983444245594120) (lf 1695943) (lf 1695943)) (node (lf 17114775774) (lf 91262686642208) (lf 17114775774) (lf 17114775774)) (lf 105558888153099))) (node (node (node (lf 9740205152083120300038) (lf 116560447045686) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12282388627) (lf 8412616123096857378880) (lf 12282388627) (lf 12282388627)) (node (lf 12765570287955625000986) (lf 7305604284502109274124) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3359031) (lf 972881985465417790) (lf 3359031) (lf 3359031))) (node (node (lf 14161191059) (lf 7379472334386467536924) (lf 14161191059) (lf 14161191059)) (node (lf 140200551833775) (lf 9150611997831264501844) (lf 140200551833775) (lf 140200551833775)) (node (lf 123709958095064) (lf 972858889278324756) (lf 123709958095064) (lf 123709958095064)) (lf 3457381)) (node (node (lf 6375612447) (lf 100061329932328) (lf 6375612447) (lf 6375612447)) (node (lf 1035941177349128326) (lf 134704670638128) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023635) (lf 8191102048734865047574) (lf 2023635) (lf 2023635)) (lf 14630871130)) (node (node (lf 88859811084653856798556166) (lf 9150485875051465343020) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5839151123) (lf 6272631650169745866760) (lf 5839151123) (lf 5839151123)) (node (lf 3211529) (lf 972886377069330464) (lf 3211529) (lf 3211529)) (lf 1026937269984591883))))) (node (node (node (node (node (lf 155653) (lf 123154362794070) (lf 155653) (lf 155653)) (node (lf 1035927981061849222) (lf 8486457131592242069548) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698569875) (lf 7969732104954111623176) (lf 14698569875) (lf 14698569875)) (node (lf 3178765) (lf 7231871364596804927524) (lf 3178765) (lf 3178765))) (node (node (lf 109960827576454) (lf 136351656640566) (lf 109960827576454) (lf 109960827576454)) (node (lf 20669825044) (lf 8412670166292385923136) (lf 20669825044) (lf 20669825044)) (node (lf 122610379350219) (lf 101164465258508) (lf 122610379350219) (lf 122610379350219)) (node (lf 3391803) (lf 999906881764573252) (lf 3391803) (lf 3391803))) (node (node (lf 14161240211) (lf 8486276978811053899804) (lf 14161240211) (lf 14161240211)) (node (lf 1144019871287591070) (lf 1026940568519524438) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15369789603) (lf 8191093040436098662420) (lf 15369789603) (lf 15369789603)) (lf 3260783)) (node (node (lf 6375596055) (lf 1144014369366392872) (lf 6375596055) (lf 6375596055)) (node (lf 48933166948361) (lf 134704671424600) (lf 48933166948361) (lf 48933166948361)) (node (lf 1108019663920054450) (lf 855785094336987158) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 15301927012))) (node (node (node (lf 1335431) (lf 1035951068658057312) (lf 1335431) (lf 1335431)) (node (lf 783720904639398026) (lf 9371972904725949218860) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 9003002018649834406084) (lf 855785093397463048) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3277079) (lf 999900283352629284) (lf 3277079) (lf 3277079))) (node (node (lf 702640716170477700) (lf 126457259802696) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 105015642841255) (lf 9150620994035402981440) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510321749) (lf 828755799320117260) (lf 6510321749) (lf 6510321749)) (node (lf 3293511) (lf 7969885260326791331908) (lf 3293511) (lf 3293511))) (node (node (lf 47832447049751) (lf 8486403079600620503068) (lf 47832447049751) (lf 47832447049751)) (node (lf 5033746499) (lf 8486529214475047567450) (lf 5033746499) (lf 5033746499)) (node (lf 61029808365607) (lf 855785094202769428) (lf 61029808365607) (lf 61029808365607)) (lf 3506553)) (node (node (lf 10625756967207516209168) (lf 1144024264971190312) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 13490495625) (lf 828739306377019400) (lf 13490495625) (lf 13490495625)) (node (lf 16712130791) (lf 747682203089240090) (lf 16712130791) (lf 16712130791)) (lf 1008892084880637963))) (node (node (node (lf 4630618117) (lf 119857237147676) (lf 4630618117) (lf 4630618117)) (node (lf 103365704237196) (lf 9150485880549023481910) (lf 103365704237196) (lf 103365704237196)) (node (lf 1777753) (lf 891787500392595464) (lf 1777753) (lf 1777753)) (node (lf 3195173) (lf 972878685722574886) (lf 3195173) (lf 3195173))) (node (node (lf 1695889) (lf 123159932829786) (lf 1695889) (lf 1695889)) (node (lf 136352328261814) (lf 8265123239698251857992) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701911) (lf 675621310113693716) (lf 69825498701911) (lf 69825498701911)) (lf 3424597)) (node (node (lf 711654513434574986) (lf 8486484144393913319452) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 6778593349) (lf 134702523547656) (lf 6778593349) (lf 6778593349)) (node (lf 1876169) (lf 8191264177221939052564) (lf 1876169) (lf 1876169)) (lf 3539327)) (node (node (lf 8338730055520019054755) (lf 1035953265466703912) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1495254456089526340) (lf 8191020976244990836744) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 25502253148) (lf 882806692369694746) (lf 25502253148) (lf 25502253148)) (lf 136347495235595))) (node (node (node (lf 319495) (lf 105564659515436) (lf 319495) (lf 319495)) (node (lf 12819226791) (lf 8412724203990356328502) (lf 12819226791) (lf 12819226791)) (node (lf 136903762026697) (lf 8191020978444014092300) (lf 136903762026697) (lf 136903762026697)) (node (lf 3522861) (lf 891817184522125360) (lf 3522861) (lf 3522861))) (node (node (lf 3288604689) (lf 819740897712603164) (lf 3288604689) (lf 3288604689)) (node (lf 8523358271) (lf 1026937269984608340) (lf 8523358271) (lf 8523358271)) (node (lf 1144036915530023070) (lf 7231817312605183361044) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3162463)) (node (node (lf 103914386137229) (lf 954857684640038952) (lf 103914386137229) (lf 103914386137229)) (node (lf 56629748359235) (lf 1103500666968145956) (lf 56629748359235) (lf 56629748359235)) (node (lf 13503584176538181550126) (lf 999881586956828694) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 13422362631)) (node (node (lf 125355869642914) (lf 8043645201829859950636) (lf 125355869642914) (lf 125355869642914)) (node (lf 1695945) (lf 7969687068957837836296) (lf 1695945) (lf 1695945)) (node (lf 3187075) (lf 12348424224) (lf 3187075) (lf 3187075)) (lf 1144019866924613643)))) (node (node (node (node (lf 286731) (lf 126452897726550) (lf 286731) (lf 286731)) (node (lf 22542605918217) (lf 1026915279752052780) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734814781461) (lf 828753600028393480) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162383) (lf 828755800930730020) (lf 3162383) (lf 3162383))) (node (node (lf 352267) (lf 12885606464) (lf 352267) (lf 352267)) (node (lf 1396180759832092710) (lf 1008911876090413120) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 122610245066907) (lf 972854491231813644) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522875) (lf 999907981276201030) (lf 3522875) (lf 3522875))) (node (node (lf 5704425491) (lf 8264961085922410414108) (lf 5704425491) (lf 5704425491)) (node (lf 35738356162593) (lf 1026943867054456918) (lf 35738356162593) (lf 35738356162593)) (node (lf 1876069) (lf 7231871355800711905300) (lf 1876069) (lf 1876069)) (lf 3482023)) (node (node (lf 14966579355) (lf 981890277923356712) (lf 14966579355) (lf 14966579355)) (node (lf 1477229061188648968) (lf 1103500669115629636) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 2023543) (lf 999900282413105174) (lf 2023543) (lf 2023543)) (lf 15436177510))) (node (node (node (lf 1597579) (lf 1117018059967332363) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 7379562420672666271798) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002018649834291348) (lf 972878683709308936) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195163) (lf 7969885242734605287460) (lf 3195163) (lf 3195163))) (node (node (lf 253969) (lf 119860995244116) (lf 253969) (lf 253969)) (node (lf 135802505322663) (lf 8043735289215570313288) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241820701) (lf 891789696731316236) (lf 6241820701) (lf 6241820701)) (node (lf 3424585) (lf 972885279034245188) (lf 3424585) (lf 3424585))) (node (node (lf 84023517546408279781031942) (lf 8412670146501176623132) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15235326147) (lf 9372063002007264231514) (lf 15235326147) (lf 15235326147)) (node (lf 15504007367) (lf 999900282278887444) (lf 15504007367) (lf 15504007367)) (lf 3375485)) (node (node (lf 6644080675) (lf 1117009263874179112) (lf 6644080675) (lf 6644080675)) (node (lf 14564270217) (lf 630578722004631560) (lf 14564270217) (lf 14564270217)) (node (lf 16577781943) (lf 972862187813208090) (lf 16577781943) (lf 16577781943)) (lf 100059182333963))) (node (node (node (lf 10000343173) (lf 136349911810076) (lf 10000343173) (lf 10000343173)) (node (lf 3288719403) (lf 8412670160794827784246) (lf 3288719403) (lf 3288719403)) (node (lf 53332287348809) (lf 5682263784414951669772) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260711) (lf 7305793449980110340134) (lf 3260711) (lf 3260711))) (node (node (lf 1433735) (lf 139652607492186) (lf 1433735) (lf 1433735)) (node (lf 4228210715) (lf 9371927884122838220872) (lf 4228210715) (lf 4228210715)) (node (lf 105785658228184424395685918) (lf 7010438369321756573716) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3408215)) (node (node (lf 981871590588432522) (lf 8486511165991677591580) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377182403) (lf 1103463281961631756) (lf 125908377182403) (lf 125908377182403)) (node (lf 15235375275) (lf 6051225692985136201750) (lf 15235375275) (lf 15235375275)) (lf 10470088732)) (node (node (lf 6778298403) (lf 1144040757645852712) (lf 6778298403) (lf 6778298403)) (node (lf 5302214727) (lf 6051207670890045292552) (lf 5302214727) (lf 5302214727)) (node (lf 16376365244) (lf 7969876230037792391194) (lf 16376365244) (lf 16376365244)) (lf 981879282806915079))) (node (node (node (lf 1368199) (lf 119858310889516) (lf 1368199) (lf 1368199)) (node (lf 35737416605713) (lf 9150611981338590085174) (lf 35737416605713) (lf 35737416605713)) (node (lf 136354476007636) (lf 7231799293808627335180) (lf 136354476007636) (lf 136354476007636)) (node (lf 3309873) (lf 972886377069330480) (lf 3309873) (lf 3309873))) (node (node (lf 1204243) (lf 85767678656540) (lf 1204243) (lf 1204243)) (node (lf 4228309039) (lf 8412697198885266473044) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348696) (lf 8191048004439824875540) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3440993)) (node (node (lf 990895282651873428) (lf 1026915279751708712) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 98530627489893313900199942) (lf 1103489671985922086) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811091) (lf 7231862349700968775702) (lf 811091) (lf 811091)) (lf 14227767307)) (node (node (lf 125355869642884) (lf 9150449846254446313516) (lf 125355869642884) (lf 125355869642884)) (node (lf 1843345) (lf 101164196823048) (lf 1843345) (lf 1843345)) (node (lf 3318163) (lf 107764488110112) (lf 3318163) (lf 3318163)) (lf 1008916276754251848)))) (node (node (node (node (lf 548899) (lf 1008926169741606923) (lf 548899) (lf 548899)) (node (lf 1333091880732491784) (lf 8412697176895033917484) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 12544200349672429617172) (lf 747672312316477448) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3293455) (lf 855774093315014692) (lf 3293455) (lf 3293455))) (node (node (lf 1400971) (lf 126456722931776) (lf 1400971) (lf 1400971)) (node (lf 101717107957927) (lf 1144019866924793920) (lf 101717107957927) (lf 101717107957927)) (node (lf 999920078253867162) (lf 7305649320498383061004) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3440961) (lf 999917876880851032) (lf 3440961) (lf 3440961))) (node (node (lf 117108525670547) (lf 7822284264148849655836) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115691421881) (lf 1035953265466703958) (lf 106115691421881) (lf 106115691421881)) (node (lf 1603336999258325028) (lf 747678909386244116) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3506547)) (node (node (lf 35736342749213) (lf 1116998268757737512) (lf 35736342749213) (lf 35736342749213)) (node (lf 14564270279) (lf 5460866824533992112136) (lf 14564270279) (lf 14564270279)) (node (lf 8121147447) (lf 7305793441184017317910) (lf 8121147447) (lf 8121147447)) (lf 17046683659))) (node (node (node (lf 7158066364012550996100) (lf 1117019160485757030) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532857727317475340) (lf 8486367065097252634678) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232641470487) (lf 7305766411889671651336) (lf 52232641470487) (lf 52232641470487)) (node (lf 3440925) (lf 828755801064947750) (lf 3440925) (lf 3440925))) (node (node (lf 385031) (lf 136353669906516) (lf 385031) (lf 385031)) (node (lf 9076653869361651925158) (lf 9150539933640156676168) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853149) (lf 891813890684928012) (lf 14832853149) (lf 14832853149)) (node (lf 3195211) (lf 8191327257303536304202) (lf 3195211) (lf 3195211))) (node (node (lf 100065692762246) (lf 981870486714236956) (lf 100065692762246) (lf 100065692762246)) (node (lf 14161633475) (lf 9371981940512506298464) (lf 14161633475) (lf 14161633475)) (node (lf 1108012517094375590) (lf 8191210134026410508308) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3473789)) (node (node (lf 11476967587) (lf 136347495612456) (lf 11476967587) (lf 11476967587)) (node (lf 12175256455500754599946) (lf 6124985639985762959368) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 25233924214) (lf 828753601236353050) (lf 25233924214) (lf 25233924214)) (lf 5771689995))) (node (node (node (lf 11074117765) (lf 13422362664) (lf 11074117765) (lf 11074117765)) (node (lf 3154468903) (lf 981884780365398070) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769429) (lf 6272559594774731063308) (lf 66526963769429) (lf 66526963769429)) (node (lf 3457321) (lf 972868786359828518) (lf 3457321) (lf 3457321))) (node (node (lf 1695919) (lf 139653010145376) (lf 1695919) (lf 1695919)) (node (lf 21072527386) (lf 9371954905720602493000) (lf 21072527386) (lf 21072527386)) (node (lf 140202833862863) (lf 7969669061156398088212) (lf 140202833862863) (lf 140202833862863)) (lf 3227993)) (node (node (lf 15944730714125) (lf 9150611967044938924060) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026937276696404162) (lf 1103486372377247766) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15168258218) (lf 7305604289999667413014) (lf 15168258218) (lf 15168258218)) (lf 327691)) (node (node (lf 6778331173) (lf 819749695953223724) (lf 6778331173) (lf 6778331173)) (node (lf 7449731143) (lf 7231799291609604079624) (lf 7449731143) (lf 7449731143)) (node (lf 1720444884563640382) (lf 882795691481792544) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 900825487650652224))) (node (node (node (lf 9740061023700435124228) (lf 139649520484396) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11215908654132681342992) (lf 7822320312737077985344) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1794139) (lf 828747003226963980) (lf 1794139) (lf 1794139)) (node (lf 3473717) (lf 118754638495792) (lf 3473717) (lf 3473717))) (node (node (lf 10134659219) (lf 1116978477548240924) (lf 10134659219) (lf 10134659219)) (node (lf 140200686117047) (lf 9150593983432754987092) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101321437) (lf 855765297221861396) (lf 15101321437) (lf 15101321437)) (lf 3375461)) (node (node (lf 2214846491) (lf 864791188308672552) (lf 2214846491) (lf 2214846491)) (node (lf 8486430125394151096454) (lf 134702925594672) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2007251) (lf 828753600967917590) (lf 2007251) (lf 2007251)) (lf 1138774)) (node (node (lf 30239724199971) (lf 8265042159511796252716) (lf 30239724199971) (lf 30239724199971)) (node (lf 6107603027) (lf 999873890375434248) (lf 6107603027) (lf 6107603027)) (node (lf 3547567) (lf 972881979022753824) (lf 3547567) (lf 3547567)) (lf 981901273039798283)))) (node (node (node (node (lf 1204357) (lf 1144034160575987723) (lf 1204357) (lf 1204357)) (node (lf 10994466657705893576714) (lf 9150593961442522431532) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121510599237829) (lf 882780298319101960) (lf 121510599237829) (lf 121510599237829)) (node (lf 3227925) (lf 855785095276511268) (lf 3227925) (lf 3227925))) (node (node (lf 80999653353768227677749252) (lf 13422477384) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 135802505339063) (lf 8412724209487914467392) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510321755) (lf 828753600296828940) (lf 6510321755) (lf 6510321755)) (node (lf 3162439) (lf 7969885257028256448574) (lf 3162439) (lf 3162439))) (node (node (lf 116558702747794) (lf 900805693153017884) (lf 116558702747794) (lf 116558702747794)) (node (lf 12953551032) (lf 1144050653250650198) (lf 12953551032) (lf 12953551032)) (node (lf 15369789605) (lf 855765297221992468) (lf 15369789605) (lf 15369789605)) (lf 3408249)) (node (node (lf 10625612834976808796176) (lf 1008916274136809512) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14564270277) (lf 6051162634893771505672) (lf 14564270277) (lf 14564270277)) (node (lf 7986798679) (lf 8191246163922941165590) (lf 7986798679) (lf 7986798679)) (lf 954848888546885639))) (node (node (node (lf 2483101701) (lf 105563585773596) (lf 2483101701) (lf 2483101701)) (node (lf 103915460059277) (lf 8043681236124437119030) (lf 103915460059277) (lf 103915460059277)) (node (lf 103367511432038939215151174) (lf 8191237149027105013768) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211553) (lf 855785095410728998) (lf 3211553) (lf 3211553))) (node (node (lf 1187979) (lf 15301640278) (lf 1187979) (lf 1187979)) (node (lf 9076653868811560468630) (lf 1026930672914841672) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 7969876222341210996748) (lf 1826911) (lf 1826911)) (lf 3457357)) (node (node (lf 6107144219) (lf 1116978477548617756) (lf 6107144219) (lf 6107144219)) (node (lf 46734143692867) (lf 1103463281693196296) (lf 46734143692867) (lf 46734143692867)) (node (lf 2040039) (lf 7453376399873705295892) (lf 2040039) (lf 2040039)) (lf 3383707)) (node (node (lf 12013854883) (lf 1144034160575987752) (lf 12013854883) (lf 12013854883)) (node (lf 981897982089117834) (lf 7231790284410349322248) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712130745) (lf 7453250302382673575962) (lf 16712130745) (lf 16712130745)) (lf 125351036780551))) (node (node (node (lf 13221798021) (lf 15033172008) (lf 13221798021) (lf 13221798021)) (node (lf 7449468967) (lf 1116992771199778870) (lf 7449468967) (lf 7449468967)) (node (lf 12691900407449987498068) (lf 7231790286609372577804) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3309867) (lf 107764488110128) (lf 3309867) (lf 3309867))) (node (node (lf 2214731789) (lf 136354877866086) (lf 2214731789) (lf 2214731789)) (node (lf 105565801250972) (lf 9371981927318366765128) (lf 105565801250972) (lf 105565801250972)) (node (lf 1144037465621479630) (lf 6125012668180596998164) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3391835)) (node (node (lf 10478164980977407000588) (lf 9372062967922403770396) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1026937276495052932) (lf 134703462531104) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 69826438291535) (lf 82466593570838) (lf 69826438291535) (lf 69826438291535)) (lf 12214919222)) (node (node (lf 88255274378863047984037892) (lf 9371765739143089799212) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1827023) (lf 675614718278418440) (lf 1827023) (lf 1827023)) (node (lf 17114775742) (lf 101166210138144) (lf 17114775742) (lf 17114775742)) (lf 981890277923356683))) (node (node (node (lf 79174032212100) (lf 12214517814) (lf 79174032212100) (lf 79174032212100)) (node (lf 100067571941522) (lf 9150485886046581620800) (lf 100067571941522) (lf 100067571941522)) (node (lf 12765570287955624935450) (lf 7453178237092054122508) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3408183) (lf 999903583229689918) (lf 3408183) (lf 3408183))) (node (node (lf 10403111059) (lf 7822194192156302082076) (lf 10403111059) (lf 10403111059)) (node (lf 140200551833759) (lf 9371972926716181774420) (lf 140200551833759) (lf 140200551833759)) (node (lf 1859683) (lf 828752501322055700) (lf 1859683) (lf 1859683)) (lf 3506533)) (node (node (lf 2080595991) (lf 1008906378532012072) (lf 2080595991) (lf 2080595991)) (node (lf 1646665) (lf 134705073340464) (lf 1646665) (lf 1646665)) (node (lf 2023603) (lf 882787994900496406) (lf 2023603) (lf 2023603)) (lf 15033491552)) (node (node (lf 88859811120685952419553286) (lf 9371846803936382615596) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14698586323) (lf 738665108900970504) (lf 14698586323) (lf 14698586323)) (node (lf 3227913) (lf 999917870841004064) (lf 3227913) (lf 3227913)) (lf 1117009263874179083))))) (node (node (node (node (node (lf 286725) (lf 123151745466379) (lf 286725) (lf 286725)) (node (lf 1035927981531652230) (lf 9150539918246993887276) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 981901281160872082) (lf 8191093033839028895752) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3195149) (lf 7305658340891777351716) (lf 3195149) (lf 3195149))) (node (node (lf 1138699) (lf 139650191573046) (lf 1138699) (lf 1138699)) (node (lf 1499191) (lf 8486457142587358347328) (lf 1499191) (lf 1499191)) (node (lf 122610379350171) (lf 855760899175350284) (lf 122610379350171) (lf 122610379350171)) (node (lf 3440955) (lf 107764488454212) (lf 3440955) (lf 3440955))) (node (node (lf 7748434236364146507923) (lf 9150359765465805717532) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9371810785588483047582) (lf 1035947767908483158) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892579) (lf 747678905225494548) (lf 1892579) (lf 1892579)) (lf 3285391)) (node (node (lf 6375858207) (lf 900825483422728232) (lf 6375858207) (lf 6375858207)) (node (lf 1477229061188665412) (lf 1103490773108179006) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 2040053) (lf 882806692101259286) (lf 2040053) (lf 2040053)) (lf 15301640203))) (node (node (node (lf 1597575) (lf 1117015861950873696) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 9150620983040286703660) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834406036) (lf 882806691161735176) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293463) (lf 7305793448880598712356) (lf 3293463) (lf 3293463))) (node (node (lf 774698310208405636) (lf 136352864600136) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015642841239) (lf 9371981922920320254016) (lf 105015642841239) (lf 105015642841239)) (node (lf 794717) (lf 7453250294686092181516) (lf 794717) (lf 794717)) (node (lf 3342663) (lf 8191246189211708604484) (lf 3342663) (lf 3342663))) (node (node (lf 10256632915856606773254) (lf 9150485866255372320796) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 13356277955) (lf 9150612001129799385178) (lf 13356277955) (lf 13356277955)) (node (lf 56631493189671) (lf 882806691967041556) (lf 56631493189671) (lf 56631493189671)) (lf 3539321)) (node (node (lf 1335331) (lf 116554004594728) (lf 1335331) (lf 1335331)) (node (lf 1777865) (lf 7231754255613330292744) (lf 1777865) (lf 1777865)) (node (lf 16712130743) (lf 855768595756744730) (lf 16712130743) (lf 16712130743)) (lf 1116978477548142603))) (node (node (node (lf 2483200005) (lf 123155772080156) (lf 2483200005) (lf 2483200005)) (node (lf 846771849111306380) (lf 9371846809433940754486) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53332287348821) (lf 8191327221019652587528) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227941) (lf 999900283486847014) (lf 3227941) (lf 3227941))) (node (node (lf 1302667) (lf 125358956118106) (lf 1302667) (lf 1302667)) (node (lf 16644513974) (lf 8412697192288196706376) (lf 16644513974) (lf 16644513974)) (node (lf 69825364451415) (lf 6051207677487115059220) (lf 69825364451415) (lf 69825364451415)) (lf 3490133)) (node (node (lf 8043492070650799079562) (lf 9150566931048665137180) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55531042054213) (lf 1103489669972656136) (lf 55531042054213) (lf 55531042054213)) (node (lf 16711983305) (lf 8191327227616722354196) (lf 16711983305) (lf 16711983305)) (lf 1105931)) (node (node (lf 1351717) (lf 1117018059967332392) (lf 1351717) (lf 1351717)) (node (lf 1495245658788495372) (lf 666607519023661064) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 2007261) (lf 891813891624452122) (lf 2007261) (lf 2007261)) (lf 139646432772107))) (node (node (node (lf 581639) (lf 109962706092076) (lf 581639) (lf 581639)) (node (lf 35737416622125) (lf 8486511180285328752694) (lf 35737416622125) (lf 35737416622125)) (node (lf 136904298930377) (lf 666609718046916620) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178801) (lf 972881979022753840) (lf 3178801) (lf 3178801))) (node (node (lf 9731940489) (lf 864776894657396764) (lf 9731940489) (lf 9731940489)) (node (lf 69823350956087) (lf 1035944469373567060) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843297) (lf 7305604288900155785236) (lf 1843297) (lf 1843297)) (lf 3277151)) (node (node (lf 121506572181645) (lf 94563771711528) (lf 121506572181645) (lf 121506572181645)) (node (lf 47834058006599) (lf 1103503965503078436) (lf 47834058006599) (lf 47834058006599)) (node (lf 13503584176538181550126) (lf 6125057705276382412822) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 13422878792)) (node (node (lf 1026915284114751620) (lf 8265006130714777223212) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1843407) (lf 738665108095631368) (lf 1843407) (lf 1843407)) (node (lf 3195139) (lf 108856349163552) (lf 3195139) (lf 3195139)) (lf 954873077803057159)))) (node (node (node (node (lf 548875) (lf 136348502523990) (lf 548875) (lf 548875)) (node (lf 26940786663433) (lf 1035922479141011500) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933972254741) (lf 7231871349203642138632) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211535) (lf 7010528450110397169700) (lf 3211535) (lf 3211535))) (node (node (lf 614411) (lf 119859653066816) (lf 614411) (lf 614411)) (node (lf 1396180759832092694) (lf 1026926274868330560) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 122610245001371) (lf 6125057699778824273932) (lf 122610245001371) (lf 122610245001371)) (node (lf 3350935) (lf 108864000081990) (lf 3350935) (lf 3350935))) (node (node (lf 5704491029) (lf 8412535038512355262492) (lf 5704491029) (lf 5704491029)) (node (lf 175926223028272) (lf 1035951066443415638) (lf 175926223028272) (lf 175926223028272)) (node (lf 59930162274341) (lf 7305658332095684329492) (lf 59930162274341) (lf 59930162274341)) (lf 3359091)) (node (node (lf 12819095703) (lf 1008911876090232872) (lf 12819095703) (lf 12819095703)) (node (lf 13490512069) (lf 1103500669249847366) (lf 13490512069) (lf 13490512069)) (node (lf 8523817079) (lf 7305766419586253045782) (lf 8523817079) (lf 8523817079)) (lf 16643981319))) (node (node (node (lf 1335443) (lf 1117018061242564708) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 7822284278442500816950) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232775721031) (lf 999900281473581064) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244315) (lf 8191246171619522560036) (lf 3244315) (lf 3244315))) (node (node (lf 385041) (lf 123159530176596) (lf 385041) (lf 385041)) (node (lf 135802505322647) (lf 8265096218100487585864) (lf 135802505322647) (lf 135802505322647)) (node (lf 761885) (lf 972854491231944716) (lf 761885) (lf 761885)) (node (lf 3457353) (lf 7969903275824812474438) (lf 3457353) (lf 3457353))) (node (node (lf 100615985488019) (lf 8486457122796149047324) (lf 100615985488019) (lf 100615985488019)) (node (lf 13624729795) (lf 8486529217773582450784) (lf 13624729795) (lf 13624729795)) (node (lf 15504007335) (lf 7305766418486741418004) (lf 15504007335) (lf 15504007335)) (lf 3391869)) (node (node (lf 2886000675) (lf 1144030862041055272) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 5534689829625983565832) (lf 1663051) (lf 1663051)) (node (lf 1144050661371723958) (lf 738675004505620506) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 105557411561483))) (node (node (node (lf 11074084997) (lf 139648446742556) (lf 11074084997) (lf 11074084997)) (node (lf 3288719399) (lf 8486457137089800208438) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769431) (lf 666609712812425228) (lf 66526963769431) (lf 66526963769431)) (node (lf 3309863) (lf 7969876236634862157862) (lf 3309863) (lf 3309863))) (node (node (lf 1695879) (lf 125359358771296) (lf 1695879) (lf 1695879)) (node (lf 21072691242) (lf 8412724213885960978504) (lf 21072691242) (lf 21072691242)) (node (lf 123710025195727) (lf 7231799298206673846292) (lf 123710025195727) (lf 123710025195727)) (lf 3473751)) (node (node (lf 1286173) (lf 9150593952646429409308) (lf 1286173) (lf 1286173)) (node (lf 125908377215173) (lf 1103490769752735756) (lf 125908377215173) (lf 125908377215173)) (node (lf 1851594) (lf 6125012669280108625942) (lf 1851594) (lf 1851594)) (lf 10469212171)) (node (node (lf 3020234789) (lf 1144050653250650152) (lf 3020234789) (lf 3020234789)) (node (lf 6375989323) (lf 6124994647185017716744) (lf 6375989323) (lf 6375989323)) (node (lf 2089087) (lf 747687700647411744) (lf 2089087) (lf 2089087)) (lf 1026915279751708679))) (node (node (node (lf 1630343) (lf 125355869110316) (lf 1630343) (lf 1630343)) (node (lf 35737416572945) (lf 9371972910223507357750) (lf 35737416572945) (lf 35737416572945)) (node (lf 136354006204616) (lf 7969669056758351577100) (lf 136354006204616) (lf 136354006204616)) (node (lf 3375413) (lf 999907975236206640) (lf 3375413) (lf 3375413))) (node (node (lf 1543675923) (lf 981870486713860124) (lf 1543675923) (lf 1543675923)) (node (lf 8523341879) (lf 9150566961834990714964) (lf 8523341879) (lf 8523341879)) (node (lf 12986944728738600517664) (lf 738671705165398036) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3490145)) (node (node (lf 990895282651873420) (lf 1035922479140667432) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 98531217785703672605851654) (lf 1103490771497566246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 203417570787410) (lf 7969732112650693017622) (lf 203417570787410) (lf 203417570787410)) (lf 14228217940)) (node (node (lf 1368103) (lf 7822320301741961707564) (lf 1368103) (lf 1368103)) (node (lf 123159128375440) (lf 882780298318970888) (lf 123159128375440) (lf 123159128375440)) (node (lf 3326211) (lf 108863999754272) (lf 3326211) (lf 3326211)) (lf 1117002667811340360)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026940568519524363) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 8486484153190006341676) (lf 1400875) (lf 1400875)) (node (lf 119311307530437) (lf 765686706665242632) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326223) (lf 882795691481890852) (lf 3326223) (lf 3326223))) (node (node (lf 1663115) (lf 136352327729216) (lf 1663115) (lf 1663115)) (node (lf 101717107957911) (lf 8265123235300205346880) (lf 101717107957911) (lf 101717107957911)) (node (lf 999920078253801626) (lf 7453223273088327909388) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3506497) (lf 118759604731992) (lf 3506497) (lf 3506497))) (node (node (lf 117108525670533) (lf 864776896133988380) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115624304824) (lf 1117018059967332438) (lf 106115624304824) (lf 106115624304824)) (node (lf 13134568224772871192612) (lf 765693303735009300) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3539315)) (node (node (lf 53328528777233) (lf 1144019866924613672) (lf 53328528777233) (lf 53328528777233)) (node (lf 1646791) (lf 5534653800828964536328) (lf 1646791) (lf 1646791)) (node (lf 8523800679) (lf 7969876227838769135638) (lf 8523800679) (lf 8523800679)) (lf 17046790270))) (node (node (node (lf 1089541) (lf 10469310492) (lf 1089541) (lf 1089541)) (node (lf 11068532859376786243596) (lf 9150449851752004452406) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 47834326425623) (lf 7969849198544423469064) (lf 47834326425623) (lf 47834326425623)) (node (lf 3490077) (lf 101166210220070) (lf 3490077) (lf 3490077))) (node (node (lf 385055) (lf 139652204838996) (lf 385055) (lf 385055)) (node (lf 9076653869361651925142) (lf 9371900862525073948744) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305045) (lf 972878683977744396) (lf 15101305045) (lf 15101305045)) (lf 3342667)) (node (node (lf 100066162565254) (lf 1008892084881113116) (lf 100066162565254) (lf 100066162565254)) (node (lf 15235375299) (lf 9372063005305799114848) (lf 15235375299) (lf 15235375299)) (node (lf 1892581) (lf 7305793440084505690132) (lf 1892581) (lf 1892581)) (lf 3506557)) (node (node (lf 12013838499) (lf 139646433148968) (lf 12013838499) (lf 12013838499)) (node (lf 13893198019) (lf 666607514862911496) (lf 13893198019) (lf 13893198019)) (node (lf 206716307161176) (lf 7969741122048971030554) (lf 206716307161176) (lf 206716307161176)) (lf 119852807553035))) (node (node (node (lf 13221601413) (lf 14227767336) (lf 13221601413) (lf 13221601413)) (node (lf 4228243499) (lf 1008906378532274230) (lf 4228243499) (lf 4228243499)) (node (lf 66526426865737) (lf 666609713886167052) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162411) (lf 101166478655530) (lf 3162411) (lf 3162411))) (node (node (lf 7600842271574581133446) (lf 126459138850916) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953559213) (lf 8486529204579442917448) (lf 12953559213) (lf 12953559213)) (node (lf 140202833862815) (lf 8191029990041315360788) (lf 140202833862815) (lf 140202833862815)) (lf 3277145)) (node (node (lf 18143888187405) (lf 9371972895929856196636) (lf 18143888187405) (lf 18143888187405)) (node (lf 954873085387358340) (lf 1103489670912180246) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 893029) (lf 7969687076654419230742) (lf 893029) (lf 893029)) (lf 1138728)) (node (node (lf 3020201989) (lf 8264961094718503436332) (lf 3020201989) (lf 3020201989)) (node (lf 7449862223) (lf 7305586267904576503816) (lf 7449862223) (lf 7449862223)) (node (lf 1720444884563509310) (lf 891802890870751264) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 954868679756480523))) (node (node (node (lf 9740205138888510980100) (lf 105565330604086) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11215908654132681310224) (lf 900825484362317888) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232909840411) (lf 7010456379322219577356) (lf 52232909840411) (lf 52232909840411)) (node (lf 3506485) (lf 882809992917844030) (lf 3506485) (lf 3506485))) (node (node (lf 10403094675) (lf 1144000075715117084) (lf 10403094675) (lf 10403094675)) (node (lf 140200686117039) (lf 9371954912317672259668) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101321433) (lf 882786895388737556) (lf 15101321433) (lf 15101321433)) (lf 3391845)) (node (node (lf 2214846487) (lf 900819985864507432) (lf 2214846487) (lf 2214846487)) (node (lf 1035937878814244998) (lf 134703328297008) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2007219) (lf 7305658333195195957270) (lf 2007219) (lf 2007219)) (lf 14630838362)) (node (node (lf 56628540203047) (lf 8412616112101741101100) (lf 56628540203047) (lf 56628540203047)) (node (lf 5704933443) (lf 74774172925960) (lf 5704933443) (lf 5704933443)) (node (lf 3383707) (lf 891820483057057824) (lf 3383707) (lf 3383707)) (lf 1008922871206674439)))) (node (node (node (node (lf 1335429) (lf 1026943867054456839) (lf 1335429) (lf 1335429)) (node (lf 11745468587) (lf 9371954890327439704108) (lf 11745468587) (lf 11745468587)) (node (lf 121510599237781) (lf 891787497708060680) (lf 121510599237781) (lf 121510599237781)) (node (lf 3277077) (lf 882806693040783396) (lf 3277077) (lf 3277077))) (node (node (lf 95118293082253) (lf 119860189937736) (lf 95118293082253) (lf 95118293082253)) (node (lf 101717107859607) (lf 9150593972437638709312) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241869909) (lf 7305658327697637818380) (lf 6241869909) (lf 6241869909)) (node (lf 3211591) (lf 8191246185913173721150) (lf 3211591) (lf 3211591))) (node (node (lf 116558232961156) (lf 8043681221830785957916) (lf 116558232961156) (lf 116558232961156)) (node (lf 1597507) (lf 8412724223781565628506) (lf 1597507) (lf 1597507)) (node (lf 15369543845) (lf 882786895388868628) (lf 15369543845) (lf 15369543845)) (lf 3424633)) (node (node (lf 10625756950164884652048) (lf 1026930672914726952) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1646789) (lf 6124949611188743929864) (lf 1646789) (lf 1646789)) (node (lf 7986798647) (lf 8191327228716233981974) (lf 7986798647) (lf 7986798647)) (lf 954848888546885643))) (node (node (node (lf 4630585349) (lf 109961632350236) (lf 4630585349) (lf 4630585349)) (node (lf 103915460010125) (lf 8265042165009354391606) (lf 103915460010125) (lf 103915460010125)) (node (lf 103367511432038939215151126) (lf 882780301137838088) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244321) (lf 882806693175001126) (lf 3244321) (lf 3244321))) (node (node (lf 1187975) (lf 15435874390) (lf 1187975) (lf 1187975)) (node (lf 136902151184567) (lf 1035937872303800392) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690034775) (lf 7969885229540465754124) (lf 53332690034775) (lf 53332690034775)) (lf 3490125)) (node (node (lf 85232590831888008332066826) (lf 1144000075715493916) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5704818755) (lf 1103464381204840456) (lf 5704818755) (lf 5704818755)) (node (lf 1892553) (lf 7969885233938512265236) (lf 1892553) (lf 1892553)) (lf 3408255)) (node (node (lf 15235080355) (lf 1026943867054456872) (lf 15235080355) (lf 15235080355)) (node (lf 7315480645) (lf 7305577260705321746440) (lf 7315480645) (lf 7315480645)) (node (lf 16711884985) (lf 765696606430642202) (lf 16711884985) (lf 16711884985)) (lf 125351036780555))) (node (node (node (lf 1105927) (lf 15301640232) (lf 1105927) (lf 1105927)) (node (lf 7449600047) (lf 1144014369366655030) (lf 7449600047) (lf 7449600047)) (node (lf 12691900407449987498056) (lf 7305577262904345001996) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3326251) (lf 108863999754288) (lf 3326251) (lf 3326251))) (node (node (lf 3288473613) (lf 139653412798566) (lf 3288473613) (lf 3288473613)) (node (lf 1564735) (lf 9372062992111659581512) (lf 1564735) (lf 1564735)) (node (lf 1008928926708908190) (lf 6272586620770541846548) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3440987)) (node (node (lf 103914386186389) (lf 819749693805658152) (lf 103914386186389) (lf 103914386186389)) (node (lf 1026937276696404100) (lf 1103486373316771876) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1648386740300070990) (lf 101165136347158) (lf 1648386740300070990) (lf 1648386740300070990)) (lf 12214951990)) (node (node (lf 125905692565667) (lf 7379562415175108132908) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893198023) (lf 693629111553441800) (lf 13893198023) (lf 13893198023)) (node (lf 140204243140798) (lf 891803990382395424) (lf 140204243140798) (lf 140204243140798)) (lf 1008911876090232843))) (node (node (node (lf 900799099506311300) (lf 123157516910646) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 2523172) (lf 9371846814931498893376) (lf 2523172) (lf 2523172)) (node (lf 12765561280206010400794) (lf 7969687071156861091852) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3424567) (lf 891820490707484740) (lf 3424567) (lf 3424567))) (node (node (lf 12013723795) (lf 774704903586414620) (lf 12013723795) (lf 12013723795)) (node (lf 864796144030826654) (lf 9371981933915436531796) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6913040483) (lf 7231862348601457147924) (lf 6913040483) (lf 6913040483)) (lf 3539301)) (node (node (lf 4228112411) (lf 1026920777309929512) (lf 4228112411) (lf 4228112411)) (node (lf 48933166964805) (lf 16442572848) (lf 48933166964805) (lf 48933166964805)) (node (lf 1859795) (lf 891795194289455126) (lf 1859795) (lf 1859795)) (lf 15033171979)) (node (node (lf 88859811120685952352403462) (lf 954857684774584364) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295916739) (lf 828752500516749320) (lf 14295916739) (lf 14295916739)) (node (lf 3260681) (lf 118754638495776) (lf 3260681) (lf 3260681)) (lf 1144030862041055243))))) (node (node (node (node (node (lf 548869) (lf 125351037157383) (lf 548869) (lf 548869)) (node (lf 8486322024707295297670) (lf 9371900847131911159852) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1744981) (lf 738665113061720072) (lf 1744981) (lf 1744981)) (node (lf 3244301) (lf 7969741127546529169444) (lf 3244301) (lf 3244301))) (node (node (lf 106507) (lf 109964048269376) (lf 106507) (lf 106507)) (node (lf 34638307581975) (lf 9150539929242110165056) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510733373595) (lf 882782497342226444) (lf 121510733373595) (lf 121510733373595)) (node (lf 3473723) (lf 909835988728627270) (lf 3473723) (lf 3473723))) (node (node (lf 1220629) (lf 7379517370382741323804) (lf 1220629) (lf 1220629)) (node (lf 1144019320927797406) (lf 1117012562409111638) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1859779) (lf 828753600833699860) (lf 1859779) (lf 1859779)) (lf 3309935)) (node (node (lf 10671579287) (lf 954868679756480552) (lf 10671579287) (lf 10671579287)) (node (lf 12101460469257547055112) (lf 1103500668712976446) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2007269) (lf 891813891356016662) (lf 2007269) (lf 2007269)) (lf 15436144742))) (node (node (node (lf 1204363) (lf 1117015860944044043) (lf 1204363) (lf 1204363)) (node (lf 26941055131685) (lf 9371981911925203976236) (lf 26941055131685) (lf 26941055131685)) (node (lf 9002984002601856041108) (lf 891813890416492552) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3326231) (lf 7969876235535350530084) (lf 3326231) (lf 3326231))) (node (node (lf 774704907479523466) (lf 139651399532616) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 100617327796375) (lf 9372062987713613070400) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321693) (lf 7969759128750899150860) (lf 6510321693) (lf 6510321693)) (node (lf 3375433) (lf 891820485741428804) (lf 3375433) (lf 3375433))) (node (node (lf 10256777031044682629126) (lf 954848888681562140) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 13624713411) (lf 9371972930014716657754) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 891813891221798932) (lf 61029808136231) (lf 61029808136231)) (lf 3187075)) (node (node (lf 2617548835) (lf 1008922871206674472) (lf 2617548835) (lf 2617548835)) (node (lf 14564270217) (lf 7305541231908302716936) (lf 14564270217) (lf 14564270217)) (node (lf 17114783975) (lf 882790193923620890) (lf 17114783975) (lf 17114783975)) (lf 1144000075715018763))) (node (node (node (lf 4630683653) (lf 125354795368476) (lf 4630683653) (lf 4630683653)) (node (lf 103365704188044) (lf 954863182332723254) (lf 103365704188044) (lf 103365704188044)) (node (lf 48934106603593) (lf 972852293685411848) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162407) (lf 101166210727974) (lf 3162407) (lf 3162407))) (node (node (lf 1433739) (lf 126458467762266) (lf 1433739) (lf 1433739)) (node (lf 136352328261814) (lf 8486484168583169130568) (lf 136352328261814) (lf 136352328261814)) (node (lf 105784551419033653416149022) (lf 675621311187435540) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3539285)) (node (node (lf 981871590655615114) (lf 9371927859933582409756) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 6778691653) (lf 1103490769484300296) (lf 6778691653) (lf 6778691653)) (node (lf 2040009) (lf 972858890755178516) (lf 2040009) (lf 2040009)) (lf 9060024331)) (node (node (lf 2751766563) (lf 1144039658134208552) (lf 2751766563) (lf 2751766563)) (node (lf 12249124504285399777292) (lf 5682272789415183171592) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 2007229) (lf 972878684917268506) (lf 2007229) (lf 2007229)) (lf 864785690750451723))) (node (node (node (lf 1122439) (lf 116559775957036) (lf 1122439) (lf 1122439)) (node (lf 35737416622121) (lf 9150593966940080570422) (lf 35737416622121) (lf 35737416622121)) (node (lf 1117015867454554312) (lf 675616912067182604) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3211569) (lf 891820483057057840) (lf 3211569) (lf 3211569))) (node (node (lf 1187981) (lf 900805692213231644) (lf 1187981) (lf 1187981)) (node (lf 69823350956079) (lf 1117009263874195540) (lf 69823350956079) (lf 69823350956079)) (node (lf 53332690051105) (lf 7453178241490100633620) (lf 53332690051105) (lf 53332690051105)) (lf 3318163)) (node (node (lf 846763051944411276) (lf 981879282806915112) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 56630151028807) (lf 134702523793446) (lf 56630151028807) (lf 56630151028807)) (node (lf 974947) (lf 738672805482364950) (lf 974947) (lf 974947)) (lf 13422362635)) (node (node (lf 125355399856260) (lf 8412580083304722071596) (lf 125355399856260) (lf 125355399856260)) (node (lf 1843401) (lf 747672307484590088) (lf 1843401) (lf 1843401)) (node (lf 3227907) (lf 118753161773088) (lf 3227907) (lf 3227907)) (lf 954873081494143048)))) (node (node (node (node (lf 286739) (lf 136347495612427) (lf 286739) (lf 286739)) (node (lf 26940786647049) (lf 1116987273641639980) (lf 26940786647049) (lf 26940786647049)) (node (lf 12544200349672429731908) (lf 7305658325498614562824) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3244303) (lf 7969759141945038684196) (lf 3244303) (lf 3244303))) (node (node (lf 1155211) (lf 123158187999296) (lf 1155211) (lf 1155211)) (node (lf 1396180759362191382) (lf 1035933474257289280) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 120410684874907) (lf 6272631652368769122316) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375425) (lf 972888582535184458) (lf 3375425) (lf 3375425))) (node (node (lf 5704425477) (lf 8486322014807327686684) (lf 5704425477) (lf 5704425477)) (node (lf 175926223028256) (lf 1117015860944044118) (lf 175926223028256) (lf 175926223028256)) (node (lf 1603340847750594628) (lf 7969741118750436147220) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3391859)) (node (node (lf 14966579351) (lf 1026926274868150312) (lf 14966579351) (lf 14966579351)) (node (lf 13490512069) (lf 1103503968992739416) (lf 13490512069) (lf 13490512069)) (node (lf 8121147495) (lf 7969849206241004863510) (lf 8121147495) (lf 8121147495)) (lf 16644104312))) (node (node (node (lf 1597587) (lf 1144039658134208519) (lf 1597587) (lf 1597587)) (node (lf 59926672416805) (lf 864791189785149494) (lf 59926672416805) (lf 59926672416805)) (node (lf 52232775720983) (lf 101164197462024) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277083) (lf 8191327236412815376420) (lf 3277083) (lf 3277083))) (node (node (lf 647185) (lf 125358553464916) (lf 647185) (lf 647185)) (node (lf 135801968320663) (lf 8412670170690432434248) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305051) (lf 855785093665898508) (lf 15101305051) (lf 15101305051)) (node (lf 3490121) (lf 8191327255104513048646) (lf 3490121) (lf 3490121))) (node (node (lf 819742003734659206) (lf 9150539909450900865052) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14161600707) (lf 9150612004428334268512) (lf 14161600707) (lf 14161600707)) (node (lf 16577781959) (lf 7453340371076686266388) (lf 16577781959) (lf 16577781959)) (lf 3416479)) (node (node (lf 6644097059) (lf 123151745466408) (lf 6644097059) (lf 6644097059)) (node (lf 6107553867) (lf 5682263782215928414216) (lf 6107553867) (lf 6107553867)) (node (lf 2039929) (lf 7305649328194964455450) (lf 2039929) (lf 2039929)) (lf 109960223064104))) (node (node (node (lf 13221568645) (lf 11543085096) (lf 13221568645) (lf 13221568645)) (node (lf 4228259887) (lf 9150539923744552026166) (lf 4228259887) (lf 4228259887)) (node (lf 66526426882121) (lf 6051198665889813790732) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326247) (lf 7969885243834116915238) (lf 3326247) (lf 3326247))) (node (node (lf 1433759) (lf 126458870415456) (lf 1433759) (lf 1433759)) (node (lf 21072691226) (lf 8486511190180933402696) (lf 21072691226) (lf 21072691226)) (node (lf 140202833862875) (lf 7305586274501646270484) (lf 140202833862875) (lf 140202833862875)) (lf 3178841)) (node (node (lf 18143888236565) (lf 9371954881531346681884) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111478853765) (lf 1103489670777962516) (lf 117111478853765) (lf 117111478853765)) (node (lf 1851562) (lf 828747003898052630) (lf 1851562) (lf 1851562)) (lf 10470121500)) (node (node (lf 55528357437477) (lf 7379517379178834346028) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449731147) (lf 675614714117668872) (lf 7449731147) (lf 7449731147)) (node (lf 69826438225983) (lf 90163174998048) (lf 69826438225983) (lf 69826438225983)) (lf 1116987273641295883))) (node (node (node (lf 1122313) (lf 126455380754476) (lf 1122313) (lf 1122313)) (node (lf 91880723694654925561987088) (lf 9371981917422762115126) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 136354476007624) (lf 6051225687487578062860) (lf 136354476007624) (lf 136354476007624)) (node (lf 3391797) (lf 108859033698352) (lf 3391797) (lf 3391797))) (node (node (lf 1812111379) (lf 1008892084880736284) (lf 1812111379) (lf 1812111379)) (node (lf 106115691372719) (lf 8412724220483030745172) (lf 106115691372719) (lf 106115691372719)) (node (lf 1585320401457315872) (lf 747678904554356756) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3514795)) (node (node (lf 990895282651824268) (lf 1116987273641295912) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 98531217821735768159698950) (lf 1103500667102363686) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023669) (lf 8191093041535610290198) (lf 2023669) (lf 2023669)) (lf 1106006)) (node (node (lf 30239724216359) (lf 900814489246040108) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728595) (lf 891787497707929608) (lf 1728595) (lf 1728595)) (node (lf 3449251) (lf 118759604551712) (lf 3449251) (lf 3449251)) (lf 1117002666804314123)))) (node (node (node (node (lf 1106053) (lf 1026940571136852058) (lf 1106053) (lf 1106053)) (node (lf 25841543503907) (lf 8412724198492798189612) (lf 25841543503907) (lf 25841543503907)) (node (lf 121510330785989) (lf 7305676339897124077576) (lf 121510330785989) (lf 121510330785989)) (node (lf 3178773) (lf 891802890870849572) (lf 3178773) (lf 3178773))) (node (node (lf 1155085) (lf 139650862661696) (lf 1155085) (lf 1155085)) (node (lf 105015777091751) (lf 8412697187890150195264) (lf 105015777091751) (lf 105015777091751)) (node (lf 990912328639266970) (lf 7969732107153134878732) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3522881) (lf 7305793463174249873470) (lf 3522881) (lf 3522881))) (node (node (lf 85771907383428) (lf 8412580074508629049372) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953567420) (lf 1144039658134208598) (lf 12953567420) (lf 12953567420)) (node (lf 1603340847750348836) (lf 7305676346494193844244) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3252619)) (node (node (lf 53330676293661) (lf 954873077803057192) (lf 53330676293661) (lf 53330676293661)) (node (lf 13490512009) (lf 5682227753418909384712) (lf 13490512009) (lf 13490512009)) (node (lf 8523800663) (lf 8191237156723686408214) (lf 8523800663) (lf 8523800663)) (lf 774704900767711243))) (node (node (node (lf 872488965) (lf 94568469331996) (lf 872488965) (lf 872488965)) (node (lf 103915460059301) (lf 7822320307239519846454) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232641372183) (lf 7305793433487435923464) (lf 52232641372183) (lf 52232641372183)) (node (lf 3522845) (lf 891803990382477350) (lf 3522845) (lf 3522845))) (node (node (lf 647199) (lf 14630469718) (lf 647199) (lf 647199)) (node (lf 9076626847213796245654) (lf 981894675970048072) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101304989) (lf 999900281742016524) (lf 15101304989) (lf 15101304989)) (lf 3391821)) (node (node (lf 819742003734659206) (lf 1026906483659030556) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8338874188302428700867) (lf 9371981942711529554020) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16711999717) (lf 7969876226739257507860) (lf 16711999717) (lf 16711999717)) (lf 3539325)) (node (node (lf 15235063971) (lf 1026940568519524392) (lf 15235063971) (lf 15235063971)) (node (lf 14698537163) (lf 828743704423596040) (lf 14698537163) (lf 14698537163)) (node (lf 25233924184) (lf 828755800259641370) (lf 25233924184) (lf 25233924184)) (lf 123154362794024))) (node (node (node (lf 11074183301) (lf 704552) (lf 11074183301) (lf 11074183301)) (node (lf 7449468971) (lf 1026920777310191670) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769417) (lf 828743704692031500) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195179) (lf 972870983906361386) (lf 3195179) (lf 3195179))) (node (node (lf 1187857) (lf 136354743648356) (lf 1187857) (lf 1187857)) (node (lf 12953559197) (lf 9150611991234194735176) (lf 12953559197) (lf 12953559197)) (node (lf 140202699612367) (lf 675621315348185108) (lf 140202699612367) (lf 140202699612367)) (lf 3342681)) (node (node (lf 51129505521677) (lf 9150620974244193681436) (lf 51129505521677) (lf 51129505521677)) (node (lf 1026930679425286276) (lf 1103490770423824406) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693613) (lf 738672804677025814) (lf 7315693613) (lf 7315693613)) (lf 11543830572)) (node (node (lf 6778363941) (lf 8412535047308448284716) (lf 6778363941) (lf 6778363941)) (node (lf 1695947) (lf 7969669054559328321544) (lf 1695947) (lf 1695947)) (node (lf 140204310257855) (lf 972867685371379744) (lf 140204310257855) (lf 140204310257855)) (lf 954868683447631936))) (node (node (node (lf 79791760605864921497911300) (lf 109963377180726) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12282388643) (lf 8265042170506912530496) (lf 12282388643) (lf 12282388643)) (node (lf 12765570287955625001034) (lf 7231817308207136849932) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3522869) (lf 891817192172601406) (lf 3522869) (lf 3522869))) (node (node (lf 12013707411) (lf 6715389547731715719196) (lf 12013707411) (lf 12013707411)) (node (lf 140200686117023) (lf 8486529211176512684116) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305049) (lf 891794094777696276) (lf 15101305049) (lf 15101305049)) (lf 3424613)) (node (node (lf 4228128799) (lf 954863182198259752) (lf 4228128799) (lf 4228128799)) (node (lf 1035941177416278150) (lf 134703462531120) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2023651) (lf 7969741119849947774998) (lf 2023651) (lf 2023651)) (lf 14630469643)) (node (node (lf 88858040197222780681601030) (lf 8486403088396713525292) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107619411) (lf 6125057697579801018376) (lf 6107619411) (lf 6107619411)) (node (lf 3178761) (lf 972885277557686304) (lf 3178761) (lf 3178761)) (lf 1008922871206674443)))) (node (node (node (node (lf 1597573) (lf 1026943869403299936) (lf 1597573) (lf 1597573)) (node (lf 11611234467) (lf 8486529189186280128556) (lf 11611234467) (lf 11611234467)) (node (lf 119311307415701) (lf 972852292208689160) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162391) (lf 891813892295540772) (lf 3162391) (lf 3162391))) (node (node (lf 95118293049477) (lf 123158724870216) (lf 95118293049477) (lf 95118293049477)) (node (lf 135802102669479) (lf 8486529200181396406336) (lf 135802102669479) (lf 135802102669479)) (node (lf 761947) (lf 7453232280287582666764) (lf 761947) (lf 761947)) (node (lf 3227975) (lf 8191327250706466537534) (lf 3227975) (lf 3227975))) (node (node (lf 954848892909928580) (lf 8265042150715703230492) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4765294659) (lf 8486511200076538052698) (lf 4765294659) (lf 4765294659)) (node (lf 1099004218327990436) (lf 891794094777827348) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3449251)) (node (node (lf 87046201075363972919820304) (lf 1035937872303685672) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13490495625) (lf 6272523563778688778248) (lf 13490495625) (lf 13490495625)) (node (lf 7986667575) (lf 972859990266806294) (lf 7986667575) (lf 7986667575)) (lf 85767678558219))) (node (node (node (lf 1409392645) (lf 116558702215196) (lf 1409392645) (lf 1409392645)) (node (lf 103365704237220) (lf 8412616117599299239990) (lf 103365704237220) (lf 103365704237220)) (node (lf 103367511405016791359471638) (lf 7969885227341442498568) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3277089) (lf 891813892429758502) (lf 3277089) (lf 3277089))) (node (node (lf 1302673) (lf 16643981398) (lf 1302673) (lf 1302673)) (node (lf 12886417590) (lf 1117002666804428872) (lf 12886417590) (lf 12886417590)) (node (lf 53332690034767) (lf 8191327223218675843084) (lf 53332690034767) (lf 53332690034767)) (lf 3375445)) (node (node (lf 120407194837147) (lf 8265123215508996046876) (lf 120407194837147) (lf 120407194837147)) (node (lf 6778560579) (lf 1103473177297993736) (lf 6778560579) (lf 6778560579)) (node (lf 16711999689) (lf 8191246162823429537812) (lf 16711999689) (lf 16711999689)) (lf 3441023)) (node (node (lf 12013887651) (lf 1117015860944044072) (lf 12013887651) (lf 12013887651)) (node (lf 5033730061) (lf 7453151213295266594824) (lf 5033730061) (lf 5033730061)) (node (lf 1121531563521802424) (lf 891797393312710682) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 126452897726504))) (node (node (node (lf 73735) (lf 15435874344) (lf 73735) (lf 73735)) (node (lf 11745452199) (lf 8412697182392592056374) (lf 11745452199) (lf 11745452199)) (node (lf 123709622493385) (lf 7453151215494289850380) (lf 123709622493385) (lf 123709622493385)) (node (lf 3375405) (lf 118759604551728) (lf 3375405) (lf 3375405))) (node (node (lf 2214731785) (lf 139654620758136) (lf 2214731785) (lf 2214731785)) (node (lf 4362592311) (lf 981901273039814740) (lf 4362592311) (lf 4362592311)) (node (lf 1144037465621479582) (lf 693635709696950292) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3490139)) (node (node (lf 103914386186381) (lf 864785690750451752) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630279) (lf 1103489671851704356) (lf 1630279) (lf 1630279)) (node (lf 1648378493358686254) (lf 882787994900365334) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 12886007872)) (node (node (lf 125905692565637) (lf 7822284272944942678060) (lf 125905692565637) (lf 125905692565637)) (node (lf 14966972619) (lf 828747002958528520) (lf 14966972619) (lf 14966972619)) (node (lf 17114579134) (lf 972868784883023904) (lf 17114579134) (lf 17114579134)) (lf 1026926274868150283))) (node (node (node (lf 900799099506311300) (lf 125356540198966) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 2523156) (lf 954868679890862144) (lf 2523156) (lf 2523156)) (node (lf 12765570287405265141786) (lf 738667307118886924) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3522871) (lf 909834889216999492) (lf 3522871) (lf 3522871))) (node (node (lf 14161207443) (lf 8264916049926136627228) (lf 14161207443) (lf 14161207443)) (node (lf 1144019871287656622) (lf 9372062998708729348180) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 13060754226330580041762) (lf 7305649324896429572116) (lf 13060754226330580041762) (lf 13060754226330580041762)) (lf 3359079)) (node (node (lf 6375596059) (lf 1035927976698888232) (lf 6375596059) (lf 6375596059)) (node (lf 40136939708425) (lf 134703329247300) (lf 40136939708425) (lf 40136939708425)) (node (lf 1859763) (lf 972859988790083606) (lf 1859763) (lf 1859763)) (lf 15033524320)) (node (node (lf 819750800901554310) (lf 8265096202707324796972) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14295916691) (lf 7231862342004387381256) (lf 14295916691) (lf 14295916691)) (node (lf 3293449) (lf 747687701318516772) (lf 3293449) (lf 3293449)) (lf 119855827861590))))))
set_option maxRecDepth 524288 in
private def p28622 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8a4304501b810e03741168041013540660768124a02f074c76850158362079a809c0bf0186138a308c22d01ba3d8205cc6110171192e02480670c9540461ed80d480f7008c00e807aa01f035401381308c3b1c1430e500d844a09c2805c30b0335402634d85f69ff701ac1ca8ffaa00f0c8c1d946478c8e02e2802c69d0d671ca4359500380b60d5a7c5c0b91f16049a800c3db09c53ffe14386248c2702e430986e70e0e158a307c60f01713ff607382468c1f183c2fd80769ff714c41bb46158c2a02e2387c05f024d182e30580b883d707ac0fc464d8e5e1c3c2b64609813618243264ff9864a107c1aa4ff780ae045a7fac05f041600ec03946698bf619a27f9c4e507d93e6606f820d049a18927b7c30b04e9189602f86250dce19340fb800f000a3dba312c05f0bfe18947cc46478c8e07ea7f8c6210c593fbe0798fec826701a40994fed80d2063c0984feb8366090a352c68d0d493fa67de8fe79e7209f27f2c05304723f8e0d981e08c1b183405c4fe19f5a066a7bfc1b11efd3f7602f80d91fb93f7e2d782c89fbb026c03a85fb0c0d3f6e07881249fb3126c1fb84bd08f13f5e25e8b30862309a41884fd585c60c32341c72f0d053f4e310863c9fa33ecc3484fcf8a6a079a7e6c27f0cee1a643928fbc86e301b41ec832506e1196e32d86098dce18227e5c71d0d253f261718fa89f8f1c6c7de4fc58b663f0e2e1871b0e5e1cb2329c70b0ca53f0603480f302653efe0e68fa89f7b16342d94fbb8e7a1b6e39786da9e93164c7a44fb98b2616ca38ec71f0e393ede30980b89f6b1cf47d9c72f0d060b3a360c72f0d813dce2cb84c30ba91ce639d87391e79186630c87290bf1195e10d80b91ee6195a32ac7270ca93c060268f009f63019c07483a90105192638b86489f5f063414c81349f5b18f42fdc7170bf504d603481349f43018c1068fa09f57018405c8f8b02553ea613e8f21059d1a0639d86809f4f03441834fa584fa3e4e79c85b2814b023c05246059f2618127d1c6571f273e4c1384fa1807201ca7cec7290c093d7e7af82709f131ca432b46479f1219222f5c0631f39178e06e822d04e1001e323864d0bc617ac2fb86a3000d3e7e30780b8800f001c03b469f8e2e1a7a7cec1ad03f13e6e191843706dd3e66039800302493e5e0268ee29f2b026c13786051f271ca43334f91809601ea7c7c09507ae03527c6cf8b01713e1e7c380b88c431c5c3104f8b8c423e2638b860e9f0f184477881249f0b02e430982730cd717ac3354007800e0db230fc7270c3d3e0e030803b01be3e060398f5d81723d742fb4f7f84c601ac14b81fe8c5f1c143174f7d811e039c0524f7b871a0d5a7bcc1d31615028e04780a29ed73dac3234f7782f604927bac7270c8d18ae394862a8d371c9c34d4f738e5218327b8c6390339051e04881468c97039403d412f81e604ba311c6230e0a192a7b7c12500e63db630f8f6b8e4e17da7b4c63b1ecf1ca430c4f658bd619320f5c64d017217ac30941e383c600740f5414b8122052a7b1c1ad03ed052e07d814a9ec309bc7afc0b90cca3d76393860a9eb702fc06083069eb301ac13181b103fd020603380809eaf16445084f558b1a174c764cec90b613d4e036832506e93d4600f8f4f8062078203ec04f00f917d62e987390bea1cae39585c29e9b21a422788649e9702440a54ecb889e2842180c58d1d950bfe18080cf05fd19fe06883028be717cc33f4f49859e1a042fa87190b653c8679086809e8f06ec0de85829e8b10442f8c6c50b6a17c43914f43894a13aa7a0c5890b953cfe2c785b09e7b16342ea4f159e2a1a0279dc27f1e731c6c337c72f0cdd3cde38d85b48bdf17bc38e85b09e6b1c742f7869306193cce2cd836908753cc60c883031e5f034c2704f2d8b4a161415e85be9e5706d40194f298b32175233cc73b0cf13c9e27586c10e5e1ba2792c197061d19c6338830f0bde1a4a791c7391e431cec3364f1f84fe3bae2e18eeb0ce13c760f8828a8e231c442b646c38e3e1b0a36cc6d90e7618c278dc5a10bb53c6636f86ef0d113c5e39d86d89e2b1cec38c46bf88761afc364c73b0d9118ce3198f138e3e19c2788c2d70b953c3e13082229e1b16c4275871d0e3e1baa785c59905ca0a2a784c4471e0f0fc42074f05803600bc1aa4f03836608dc1114f0180ce0eac0404edf865a3b7a77fc0f3022d3bf608b802d03cd3bee13886470e4e199277cc0bf0186137277bc2d50b953bd603683709de71a84778c7050c4514ae1b9852b0a5e160a777c5171ddb170c37b8eeb8e3e1cc20dac1b5036e160a774c06d07ba0dc2773c5a109b535166a28cd5086234fa371c7270dc53b9607981189dc7019c1d4807e9dc316142d085be9dbf02541ee83ba9dbb13cc2e54ed9812a0c9c76c4edb87b2137e036838d064a0dca26dc4df01a2136a03ec06701d20e7c03e4ed987ae0eea76bc3d9072e0dc276ac5c3061a1cb439786909da706e41114ed18b66144438d86f58e5e1bd2767c5c30cc21c2c3994ecd893611e2765c5b30ba63b2638c8ec78e761ce2762c10302893b0e2c985b49d830ff41ff80329d7f0b7c1664ebd8372097c1034ebb893612f41fb84769517112c75a4a77951611342278a76951729d422b8a8a9d733ae451c845714a93ae6226844f14793ade5488a9d089629ea75ac3690709) (ReplayFast.packedGroup 6 0x61c07d8136a1d70f748754f8d82ea3e3409450f98312098417e50f79e261a4a87ac4fd0a2143ce1f8844508211d063768740a1e312d4211412181ea050a08dc1210036046a86dc55521b543be1fd8422a1db118486f50eb865a0dca874c63702b5439e2c2835d85b2172a1a9c353003e0d72872c055064e0d52871c6c50e59438624d84eca1bf12c41fd8424a1bb1b0437a850f0ad6103a86dc347078d4366262847ea1af0fec21442d185c60b4286ac1c504f9434e08390d1a17e433e34290cd9e2609fa7a2c4491e89432e280854ca1931a0c85f50c7898211ea36ec089011a429c1f986dd0d861042862c58d0b6942b625390aca1871b84860c68b217f022404582d2a14f127485350bd9f960c3a85dc10d02b542e622490aea16f0b7418750b58d0218c2859c72b0d020b4a858c2dd0bb542be7e185b4a15b0224043819702b117be2f786dca1570b4c2f78684a1530f6c1f580d4a14f0fcc23e46a380c61a8c34f8f651f3e002c0fc50a5811a0f3c30550a38036078282fc19b20be026a850c0550145427e02b81e6a13b0db48048076a137018421b871f1de604aa301c03f00c2036c84c870f0c3e180a84cc1550135425e2c381e6a12b14142a65093896e05ba848c03d06fe0db48048074a11f423473583831ccd42361bf83811cd1422e04884d3099e03540108144a113061c07d8142a10f122c76250858136417c0ce435b8a3a0d5c1ad83a109621092841c143028e040c248508180aa029283fc3a701054076284901ca0fb0f6c270507b8972172a83cc5a90bb10cc6198832f0b0541de08e84b902d941d637f86dd08ed3dae0d38ff51ed607da775ceeb050141ce0168116a0e301440524f718c3e3dc2837c4fd0a2941b612b8f9ea0d7034c1f65069802e028a833c19105f9419602880a2848b0b6412246458352086c32281daa0c70c7c1b550618e0a193a82fcf9d0c75417625485c2a0b70f841bc505987c20dda82bc5010aa541560c68732a0a73eb40ce5051864a413e1f08ef49f2b08ac7ca4f918bf6186c3108f9100e9196e01b80d90cb541360718155007e411a825c5c30d160b32824cf210599411e114865a9ff301647fc5045872a3bd2821c3d91de9410613e866f0d220c3281fc62303f940f677885e8a0770f641f6503982c6172a11ec23d0b9505960738165014540de2a081e2a06b0c9477a503380620d5a818c5850b9540be21b812aa05b182c7b8502b881a04427f8c1271fe204f2814c02303c1409e02480a2a04b1a5c2e1465984961962811c51d06b1406618482c0a00f063409a4fdd80a63e8e07380a29f3703a47714f998a3a078a7cac0410352196e04d865b04353e460888447024d0cae2e18697061d0ca619583290b053e0e0bf860a9edf01cc7b68f769dfb0a2c33c866c9d6f092c11381a90cb33e8c10d46458c8a196253bc04b1dc51cee39687378dda13aa398c0dd008208b439847358d7a1cb2399c0f3026118163868f1304f90ae6302809a85630ac42bd82b88e63021c7ca4609810e1822308c0870c2107ae03181ea8c8f018c323452b80da14aa003c065000d1cbe0ba8f828e53093c7b74727811a401a38fc3cd1f351c5e0438fdc8e2b015c77e471194ee3ada387c17520311c2e0ba870e8e1305d47cc470780ae078203bc05f00ed01ce02f807280eb017c03a407980be01e20fbc06303ed086e045821a827b022409e436d80ca0db204dc08701350dae032836a86df01941b741fd80c607f20fcc06303f107ee03181fa82570184095412780c2049a094c061025104960308124876702341d9470180d23e4237fc71f0e211aae38f86aa8cfb1c7c33e46f78e3e1bda377c72f0e291ade39786b68bcf1c5c2f346d38e2e1b4a322c7170c89186e38b861a8c171c9c30545e18e4e1782358c7270e011a6639386b08d2f1a6434b468b8d321a2a33bc6990ced198e34c86628c6f1a6431b46ed8dde1bb236fc6ef0dbd1b1637786c48d7b1bbc35e46af8dde1aba31ac6ef0c691aee38586ba8d5b1c2c35646f98e161be22f6c73b0bd91a3639d86fe89ff1a3427f47058d1a1c2236bc68d0dad1b9e37387068dcb1c1437246d58e0a1b5231fc7050c7d179639485e48c871ca432145c38e6e170a396c7350b851c5639685c28e271ccc2e1470d8e62170a2b6c7150ad91bc6389856c8bdb1c342b644ff8de213fa00ac5ed002917a62f480148bcf179c00a45e58bca00522f0c5e100293f8606f805f1fc1408602f817301c2083401c814f1fc13dde07880611eed3fee1ec8ffa9e1f024c7874f0381263c0a76bc06d1dad0eee04a83ba8153023c05441ff80d607fa103c06b040d080e0358202840301ac100420580d60812111c09304453b4e0498ed2884b1624212437380da0dca09bc069026d020e03380828143023c05040a7811e029a098c0690261147e2c3851e8857162421544278b12109a211c589084510a62c4842880ff019c03f45bf8b0a16fa762c0911d8905160488144828702440a14149812205221bac06d06e90dde03683769dd30cb4774501f81d23e5a75ec06b1d793f867f08072825f01a4097501d8a0e00ca330c70b0cc13e860708fa082d30b5411f416782d217240b34fdb82fa3f6c7e9819a9fb705f403182871fb50de603683789ec716f423746b58d1a1ad2314c7270c51182612680dd1ec6)) (q (ReplayFast.packedGroup 6 0x408e012801706a9200e90491bd104a113c4014d3980da34e45a88d3f017a005c81184f509e634f43b7844f088e1e3c3b490ed23b24844909d11f0b9548460368ce519ee059c9098c5ca047482469c806700da2ef40358d0d2046347a69cc37b1a7246aa811c20d0f6d34e61bd921106fe0e0469c806d00d613cc27a8d370f0e408c21292198af215f429951d9819200847a5502380d6408c8ec87509a7334e490bc025002e0d5c90ac5350f0d484e0a8874aa423019c5e1837b242246f43bd846f178148460338069175a483427a8bc0835f06bc2f6520f8bda1c62906c4310edd482e350869f1de23e7c0048126a41313948dd438b8716481e3578722a40b12347a552038042005c900c5cb022e47fe16b82c8a3fb13f428751fb84b23ffa8fcc51d213d47de1068e18a3eb19bc14151bb86f646aa5a7c025002e16242c38359169d408e0128017204546c68dc91ba82c7058c05051ad80da01ac8d88e3ea0d314748d64da9817a41a263ccc791b52054c6444c7982aa053c63c51f3a3c21e3a8f8c5870b9547be14382591f1947b61718f3ca3cf032c06491e6a3d701ac0338c1100ba311c8e6825b0c2547a618982c0a3cf0c4c18251e585ae0b0a8f1c1d304f9478679d85b697bb2e645d88b9302a22eba5ccd1e11732054c5ee51e182aa053c5cb51dfa37a11ba8eec25b185d427600980052139476e16a831aa3b3343c1058d00a3af151c3b251d588623592848c31f2121474e036806b00ce303c8e8ce05041e38da8e7c2090416307a8e6c06d00ce311c2938c3e8ef71dec3b2844b0edd2f6e036806900ce2f545e58bdb179e472e29382090f7d4726036806900ce31145ec84311881188e0338bea825707f4311812aa38f008400b811ca38b0b9479491c3861a470634b87428dd73c4c37551bf8966172a8dec54723551e1e3c3876506d21dba8ddc06b00ce302c71a820f1c0146e6106820b1c2146de1068750a36b01b40338c272367082c70f51b180da019c61391af841a39728d6c0170046079a366c6ad0d9946ae06680bd07d946a6227844d0f5e0f9c3db51a79dc600740ff51a5849a07aa003c00703f1468e0c38130a3430c7c1be836aa33f24dc2268948a33b096c0fc519b8972108a8c2c0492309466600f8025005600c47608426a32f14c48905195864e0eea8c9c5a90bb5464612880dd1f3d463e2458f4aa31b0cd42c1518b891a3b7a8c4c0ff026d461e0bd80f1029e3fc28c2c0e500fd460e32791818e0a157a8bfc35100ae147a8bed0bd0b6d45ee0ae81209e3314142b490950a9e0eb410a84771e320b328bcc847021a22ba8bbc025002e0f9c1ab51758e9604343b4500f80d2403a36cc71b0dea143a0acc6d902b145ce2d385d8a2e315641e151638aaa458a8b7c04b010145b6212842b07fa0d5a8b5c6c722d319dc14051678ad245128b2c5a905e617728b1c3430a1d102e2b5840b0a2941c6838816aa2c3140410e854ea2bf155c0e7826904693a3602a80a89d0b3a14617837f1d1945766058e3d06fe38fa8adc457094e42ba8acc5a70bb5455e1168ca2a2ab16842ec515389ba17628a8c3412269453e13d8582a173164485c514d893e3f128a5c5570b8619dc89f51498976177a8a3c3470de31bc48a0c6c5081d44fe0eb827ca27b12e4874c2d71e813536337827e9a9709fc33b87250b69330e22f8422990b14443c5c6f90ce51dfe047809304851d5616b808f01221d523bccced02a2313a3b6d0e90b851d76337827c818f031c1624755896e05b2063c0c705ae41da3a7c3f30821031e063802903fe44fc3b6877f0e9e1d743b980270032045c3aa8779027632143aa80bb00323b8c01480911a9a2f1c0f8820b0f16352c29b81e6990b02ec00c8ee3190a44f4143820b1f5132160478091172e05545ee477f8e9e1db43b980270032045c063802903fe44fc3bf875c8ee7025404884b122811db63b687730eb91db63a7810d0ed91dce3b684a90e9e009c00c8117018e00a40ff913f0ee61dfa3caccc118920544661477f81221de413f813b0cda330466d8681050e0b3a3b9c0270032045c06380c5012a02443bf84950ee6133c183879505da32123bfc4af0ee71dfc13f86750d8a43cc3b951458822450e13f86770d8d41de04780270032024483b8166a2830fec24b513f818a009c09b513d811e02446d18cdb02aa31c289dc7130df2143a89cc0190052079a898c28d0be616ca6d2c09501261542642c08f012231d66428c7499e7164c89c4c85a26233cc0a98c8498eb31d46d25139851a16d42f9c5f30e4944de6d5815518f944d6871840ea267172418d4c7599c2055463a5131829e054462c512f82a6322a896c25f03720802895cf6d024944a64d48343132d449e34082cca24b06fc0e08582a247022c1258fb6a24306c4100511f9efa0b64051500587960c8c1b790050765178603181a70bc144761e783230a4e0dba88dc0f11f15446604683cd0c15445e06e80e3173144560c48142a22716542e951119db2124c20d84f708e1443e0d982228e731ce438c510d9f863b0a7ddcfbb08f1442e1dd8552a2130afc2df4d13849a0944689510780ae0472815c04720554416049826101a918661c1840d0c3201d2881c0ed01e2312a30cc61902213e2e0308f8aa203016c28e81e6a1ff016c01950fd849606a4113821aa1f7) (ReplayFast.packedGroup 6 0x30525a7c0e3049a2fe459fc0c900ce00843e482d91912050c5c98baf010e446a3a4c41d0f82076c036806b00d2019c59f8c0f18162f345d9843709ee1d243218ccd02c61f245fc8c088e93019c0358b3f0b9510763e0837b00da01ac3a48b4f1c7e34345b685bd083a172c035806d16da190c66681630eae381464e822d1c6d2d3e5a7803d0e921f040ed806d2376139427b8b5b02f22d446938b810b962fb4644c021002e045a5f6c0df002e008c0a682d91a1607848da4b5181be13dc272806d00d232245a88ccf0b9634e46a68d1f041a2fb46854d4d8626347c68e8d2c9a7301b40348ccf1a722d4406f80cb01923bdc68f820d0e123ffc14282fd1a5932262de8021002e47cc9004b5b819601b402e8021002e008c67b8ded16b616f466685cb1baa190c105811702c605348f28c891bca088c14286091bc1347614387089a17414c039441d8042005c20e8119096e11c2666c5bd0042005c011811d05921c1c20e8ef6969f30843a4806d0f8239f422183850b7a1ab43c787210b6d1d261bf8c210f82076c1bd8b4f23e61d242de846d083a480a5a7c069199a10dc5a7474986fe30840ed806b00d2361471e87491cb52d3e1e8806b00d201745a78ccd1a1646ac0c184f72426347462d8087101530861bd8025002e0d5c610837b242934f6034806702f2060c5e44d3980d601b4686824d1a3d308661087c106f646ec90d84f706b2172c06480bd004a008400b911f06aa118490891ff028530ee903838498430dec012801706aa1f040ed806d00d2107c6938cc917eb10dc3b74bab9756309c1c18e7c97570e041be8c248f831f041bd80250042005c8dd84b7096a0d545fa811f1755304e2c885b497eb008400b811f00da019c5fa8bbd070634d25fac38106fa2eea5d5c06d00ce2f0469e837f1a6d1d261e8805d030610dc3a4880b81c20834126860b1f1617dc00180728f8346ec0ed87a9897613e20edc37b1a7246ec8e3880b0f820dfc1c081db243e13cc75441dba38e202c3e08bab07020dfc06580c900d601a40ed8df71d023654726908d01be05d4384820d049a3ffc1428e9906260bf23a3c1ad03d5076e69c91c710161f041c08bab00d601a401181db1afe35dc8fc820d1ada190c0b18c6d045a1ea2321c021002e0b6408b41db9a72471c40587c1070248241bd806b004a005c01187471c72379c8fc80df02ea386401d820b034e3fd42fc85fd0c8618fc0ce81a106122fb411281db0a160d5a5f6c14d05b51d1e69c91c710161f041c0920900d6008c07087471bbe47e40ba8e070076083c03985fd0c7e0684184830b1c92032c064806b22f60bf46da82851edd1d1e8e3880b0f820834126874697b7155c0eb82830f7f1e2c28b474787020dec012801706ae14d428e87bf0e8e0d9c2938dfd0e5e38c25d5c37b06fe0e042e58b4586b22e2a2f5c2530bd51f0640591c700da1f048dd8d39168a37e406f806b1c9e48245d58ea3007a2f6c039820d211d2f6e034806d1b3237e40ba80df00d6393c06680cb0192017401285f70bfa18fc0d083091cd60934384830b050a3a6c18284cf1d6242941dd8eac97571f0419c83851a9a1aa23e0c7c1235a1d425d2c20b1ed51f064058383237634e48e38b4509e60dec0118ba517562f6c8fc9177173a15043e091a90f612f6e06580c900da01ac0348df51b26392c3848287050a0bf474b4bab80da01ac0348bab1bea364c7258b890e120a1c2e583131d2d2eae065802306b245dc77b85190446153a5d2c06d00d601a40118b77211e38dc6be8de51cde172c8fc917701be05d412d8e170a82082c7b58fff050a47a47314b9d841a474a5cdc2151d7d2d161bd806d1d5e0e0c9108ea48e731ce47de480ba38e01b403480671016309c5e8920d1855202e8dd8d39238e30ec904918106f613cc036806710162e6c5a29213174e0df45d24b9b80da01ac0338025002e008c1ac835724262e9c5ce91f90a6a2e845d591cb1735202e8c0837b00da01ac034806700ba009400b8023010e202c6078bcd17ce0df4218817501b630346048c1306ae47e412883d30a822fdc7c6822d050a40647c2480ba3020dec0368067004a005c0118bed06ae142c4058bef01b647e46008c1d034e0104104822d049a076c13886430ccd202e1bd8017004a0d5c01191f90a6a2f6c218880b010e019c02e83670a4e2fd46108c0702ea036c1268209045a3d7a5f6c06d00ce2fb48e68c370a4e30f28e6c06d00ce0df48e68c1c97db01b40338bed18360df460e4bed812e021c036806900ce01741269117239a30dc5e98bed187a10c40ba83d31f16482c008836ea39b019c04b911700da01a4011837d00862f545f78175239a4214112822d0e0e30028e6c0c900da019c0108017029a054408f8be1210e43c28c0c4f300da01ac034806700ba30fc5a48bd718222fc40ba92131752021c06d8c1f239a311c12683d323021852909c0bd002e484a0b1c0bd002e058a5a2c06d00ce2d245a3837d1689489e10491a4a44b05d40d04bf98196019c011822504462fe45cd8227173d488e7c9827e97f308a41168bf8982b08ac60a4359804a005c2c4858706b130ee1bd806d00ce3114620837d1876488627c921f804a005c2108354a3e7008400b858902391d3e24e874ea38f34e48dd8443238e11848f9521d8b22352a90dc41f238d))) (q (q (ReplayFast.packedGroup 6 0x1a41bd806b00ba1f046af8d591ac60a241e88c671ab6021c06c820d049a3e023e0c37f06f61f0405e8069002e447c90b8c6a8f83037c01c84e500d201ac0aa819d210a18f411285fb00e61f043e4820d041e35923e4c37f06f601a490b8d7a8f0f01a40338123167a2d1c3e48b3b172a01a40338123014213d45ec8d3d07a22f240b1803f01b60554033806900d62f3402e8bcf049a18347ce860901362f2c11287c08247048c1bd91df024607cc3c385bd0f1d1e1e5ad81230142058c083837b00da01ac2d7878708da12d490c8428972f12741f9840e97033b242e84b5b86f6485c0504b57834e489a5a8cf350b6d2d3e2468144969b0a6c1488582968f13dc2e54b4582ea038c7c54b4383c2147a59fc5890b0a119a59dc089010e022c06580c900ce008401187c9172e2e7c11182d902851f2605e8017223d1d1614290f88e63055406d905e8c473bcc1b7428986b20a222f0c087011a327a091c76f02c6188c050874506fe0e04035805d06ca048c7268df7211a037c0ba87c8824702841b283692376058c076862317ea17843a2837b07020dfc5a2806b00ba0a2476e87310ebe2cec6458ddf01b2379c7d0820d049a17dc7ba860b024607ea59dc4e500722cec8ec84cf0f2204e40ba80df019200840a1814d05b2342c3ab82e31f7d2cee08381670e9620ce0aa814f18f91cc608380c900420b5c0a1874b22ea437c3ba813b226d17861bd80a107020dfc5a28163020e3aa439882890142058c01c838100d6394465f8eb31ce2021c1918fa10bee17848348e2e8d6346f43c746238c46483405046238142188c1b2876e8c47019c0b1874517e201ac60880a10c460a141438c3502ea01ac0338c1101da0334064805d183e093407180b91f1618fc21b91c90d6213842e691ea8d63032c06480bd00ce13940d0819d061205340a7830521162f8a311c74502ea019c076805d0c463e1c0718c1e8c4701ac0338c11049a307a1b0c5790b020aea0f9c37b019a02f41f6806700d207cc5e880a1241a1dbc615843709ea30b2144c0cd017a005c1f6911f0512172a0f9c1f301be03846f141f382c607cc050837f00d60d8471e8fa11cb50d860b1803903e601cc83491b083e71ac42fb861f0bf2058c01c80a10702041c1bd806b00d201743a283611bde362472187310e1e05d40768e8f07960c8c0f985e486c30dec1ac80cd017a0fb42fe863f02c601a427284f709ea172c1b08d5d1b1605e40ce8155029e31a43118d4e86c3058c3a285f70c3e028407683611be220960c18437024d0d860b180ed0bee187c2fc8039014201ac02e870b0e1e05d41b0843706ca179472281f383e6182a358c0a106fe01ac71e85f70d6201b40338e851cb60f4c29382510abd1cc601280170c87148c76c4607834e093439886090612181c32481f7050a0b0a304c22d0135076e0c18124814301b43048de502c601b430481db01920084412814d0c86058c0ed860900da20940a6806b1bba3e842ff866b049a083407080bd002e4034050482580da01a46b080ed00d637747d085f91ece00e41bd8111080e408c1a08df48f933e841268f5c8ef70b8c39c4623819200840af81428c130dec06680cb019202f403680690c1205d40b9817702f2361c6a98d8d1b36188c8ec83130606133c1f646238c1205d4034806d02f2366c5ab8163020e46ec2798623242605bc3a5460986f6033405e860907d91d261058e168c13076c0b187490c7a1dec30485fb01be00e4036806b00d21f246ba8b6d01da3e444128e4e8f93182406f8ff50f921d2c25b9212904b13dc90947c980da005c011909716c11dee0ed816301be00e431e85fb00e618ec7ce806d0ef6426411287c1173a474c7fa8e168f83005c814477b80da01ac64e8fa119551d2627281db02c6037c064806d004206740a686090c87050c63c462381920534010806d02c6182463c8145095e05540368b4d0b9518260a68da883b7076c3b74523a1be0d52219c03f02a604421c4c61b0c590a260128017096a0d520edc16300ce01b40348bd503b62fbc272806b181e309c5a38107183a310c3048285050e0a246198623088613d427b85bd071231042e586a90d5a10cc8f3864d0e4245cc29185b11065188e033806d00d22f541bd8017187e10bc227844718821e3c3b484f30a8245b2304c06700da01a45ea80bd00ba005c0ba80e30e1e188431e819d029a05540518ba683b7019c03681db184d10768de882483b7019c036837b0ef63d8c61f416386f6033405e83ed083a1f040ed806d00ce1d24304862317de019c5f4806700d22f2421b8bb11a7a0f4427b8b3b049a172c666816317f2445c59f46238c12107431146098e92107461087c103b601b403381790c122d0c6138c2507a20c7c27b86430f92484c5d147c980ce017404380db23ba1852321c06700da309c0348bd1086e0f44352836f0a4e30ba304c749083a30843e080cb00da019c02e8023167613dc3e48c37177a16f49098ba70086172c3218ccd191230040a691e5183a088c14282090c12305a0b1c64302c51f263e084f7083a1f0459d81db0e921f242e54b3b80ce008400b8589023a2cea3e4c06900ce1f245d68c890b7a47fa3e4c7c90b92171c00b80230b7a078477b82c88f9310dc1e88179017a005c88f8b4f0196019c0118bb517f62e8432187c90446) (ReplayFast.packedGroup 6 0x48de2548aeea46b12e421252338cee1c947dc5231875a11da917c4a92171474638d91d0a45b112445c4fbb8b2e0fdc2628fbb0ba942160eb9084a3d30d1c22291e8a457232c37dc4bd11811abe35786faa4532fec791cf2304f91bf626084c3116d198e33186fca44f43dc13f522187be1372642cc8504f942de25d90b71a79486e1988378a433486444c489fa436227a90fc0d107d93d9e07f81328d3b3d9c34e521b888e22e290cc44b1151485e1a084511e4f3c9c5cb4f4f80b63d3c1aa5215805a00c4202521386823c22908c1cd1b15483e09c816aa41b164c7e245f188aa0d042f88b96a41300740188354a40f42bc2b49134a40712945564a4d8b26163c5265201839a18128ffca6708a2290a8fcc593051547ce134830ca3d7292422a8a3ca3d30fc489a504d80ba1d9255fd04d157e4764459504da3d641348f451eb95c22bcc2278aaca3d32b442238b0ea3cf36247218c2b1cbe37bc68e8e78a3cb16342c9858f14dd477e1ef9154a3bb11bc21151d9889a115c44d51d3913e113c45c51d18b6a47362c98591145d472e06984dca38f04447b4819ca38719dc8ddc4a50b8546de2c68d4a8e6b1cd48b84e91889a115c5604cb79d223a0c1df8cb69bab0fbc6ea51b5a386174a8d8c1071a9537566ea8428a35b07147d251ab839a09f28d4c3691c55468e3c590f4a33b075c50a4e31898238c28c8c1d703a625a28c7c54308dd463626284c1161d460624f8b1c961316342c88b08a2f7163c2c88b188c6718cc0ad517789620fec21190df22db0c9c8b4c05906ad459e50e81cd138145062618a90a26f27cc2278a08937b07344de494d895a12944a6511f894a447a897c4ad11dd447e2568948929f1294256894ea2371294598511789620fec879c05b00ae10a2871caef13fe2e844d34f359e6a16ca86cc3f715cd431e8a086faa16b0fc4583509d83ae074c4af509b83fe14ca84cc6f70d25425e1f99134a11b1314585508b8aaa1bba843d14308253d8e7b186faa10b074c4b845d189861742768c4fd0b1e3b4283cc59d0bd941a60e98962a0bf1154229891ea0a7450c5fc504d8892115455c504783ae40a67f38ec2a04f0ccc8c64eeb83ae3baa19ac031003e0cd25a1c099078d0cd619a83271685408e28f854306a94066229900d821a3dc27ffc4a9095a12944944fc7895a24ba489c4ad12253efe0cb832a9f4345a437e4f91868e058a7c6c4531ee3459c6a54f6d803e028a7b5c10d1e3d3d8e36284129e8b163c2d94f218b1e488a779c1d321e93b9608692229da716a42ee4ec9821a09fa759d0e3082536d66da8b2e9d5b0d1c2aa91349d530fcc1f88b029d4b3bb42884e8fa16a42fa36ec10d0db939be0cb88cc9af735ec2da4e63812a3b042118425064e044c0194e37919a115c4504e3189862c0a6fcc2d5206137d607a81169be30b7c6ad47f180ba1fc23f6c05d0fd9379602e87d29bc70b946ad4cbf8b2232fa6f0c18906053756083827e9b6b111458a4dab85c63ef46d4cf150599366e36286fa9b33169c2994d97830e03ec0a24d9388a642ba6c5cfe70b6d3616336827c9aff04344264d7ba3ea1c6a586c4c5161920ee086883a9af3130439c4d6187e235826bbc01f03cd35b62b785ca9abf0fc46af4d6585a63c8413e4d63898613b26b0c10d1abf16447a24d5d9e763b0a6add0bd1d8535660ef851e9aaf1bbc7e34d4d80c23e326a4c10d22d6104a69ec5a10bb92afe2288453088a2afa69cc451088a226a685c44d11511db6086876c999b16348574cc39f8616da65fc44d215d32ae06f8d0a86b7016c1ad4c9f81b64212644c0dd208d181e06f86068157038c0554c7d810e4642635c0df033931a60c1909a98cf092c826443381de10ca620c03f213130de1fb90d89843126c863472981c61ca260bc3cf07651c9e1e587268e3f019438f4717806e1c5a60ac4b519852e760dd8b9c969f062c5a74c0981f6468a5fdc2e51e512fe625190f297eb039c88f46dd893a1b72387c0610e1d200e0c5880297df09847814bed8316421a0b2c05102c92f5612f8ed297a7149c0034bc98d0242fa319c63304fd08ce0eb8232976b06c40ff4bb188c216fa5d3c2f323252e860e7855721e92e7e016801b03cd2e761498202972b06c41014b819eda01d25adc0e7014d001e84e800696ab015c08f4833906644bc6d54b3d896a109259dc59b0b22165c59c4921955e043449048038206463a3e4c3a723091f060d3825903ed1ec607290268097012c7724787895e1d261fd84928243062c09046d98b1a2e02304d1d1041a1d22303c17b1ee23dda1acc30320f20bf2144c4b706b907ce04180810186007c77a41638aaa143a091c58f09fa1b642d940cb89fa483c2d940a18a4e467202ec06900ba01ac09180a102c6032c1c08d77236e35fa065c06900ce0dec0358bd7179a0df45e98289172a2f3c40180cb17b210b48348bcb04121ec2065c06900ce2cf476e8bc920d205545e5874b045a0b643ab405d80ba46ea055c1550c11017609181f30142058c1bd878706fe01745a3806906b22d5202ec37f007213d41bd80cb019201ac034805d016a02ac303817702f2365c6c88d7920d20c4c17e8d811ade0a141068f6a8c0f02ac03480c900d600846af8d591ac60a242de906902fe319c6ad8d571a9208340a1814d0c0d01761bf803909ea)) (q (ReplayFast.packedGroup 6 0xc3434886930d1e1a0c3558ec7059a0e1c2e982570cb507460e381d104ce083c6448387059a1a0435349898a3e445c9594863a5321404431858d0b6a1c9434b89890e3619bc70749898b1a16d439086ad0e3619bc13e81cd1322261475a898890c74a144314a05859232ca4f0ced921950f1e28083c70a3e0714280929913c2362c5028f9505c6156413e8e490cee41744d54f95950e0d0453d4a05940a0d044fc49e19b163e544f082e304fa392433a89ab13421b144d984a91e113e568dd89ea93bb074413e43c78672140494c90cb075a05344ee887113c20b8c1e38e49095226aa724c1cd1c910f1e17185590e1a170c3968ed51e261a2c35e826504d609f41668f95078d278654389930ab212a430249dda18a1c6c392866f0d2e27744f08e0f85c647cc13e4a1d844e0c324f0d0c50e3619bc95384a925052776862871b0d824a144ef89dd09523c244f0473f8a6a383c956873f067228748f591c3966a27340e691c2a513129430251eb943a16dc38d866f22ce15642528cc2943b28a450e8a2713f616dc39086ad151628423d7c34b07fa10a239fc5350e7d008e011806b03c21eba79ec30d04fa089c1664a1ba18a1c6c33782e3251209f239fce0f256247ac79e929906724af495f9057042a4b0450d873ea5833f9492e52bfa57a0ce428083ad0e7e1cd47f291bba4ba436610a854e8e6b1564252873494370b8c92e8a1b21b21a4250dc30d059a08bc34591ba8e7f286c4fc8a2505c6283c7b9873f1d694af64f58a9d1326470e13e855923853cf679e8e0f255b4ac48f54f3d9e7a4a8628092858a9e08546d552538b9e386a79ec33925324ac47078f3d218a1c6c92983ad2195494e33792850d6e12948b84f3d9e7a47ae8f58df69e7b432c76c83fb218a1c84356833924a6140476c82e31e7949ee10a82cc9e7b431438c8ec71e7a12ec2a78493042a04e493d525393ba27a44f28a8b13c1455e1718e48932707344c94e55895212945794e0b9caa455c7054e0f8a02383c95292529c1f14048658e0f003a4a94956529d894a12a457a4e57812a4a82707d29d2045329e64b8e57195a08ac70c4c97992e089c1168ca6992f325c1148e0ea5770b8c16752b9838a3f9a95bc1c51b15459e8b3827ca56b01340405253a55a06cc2a741418282494a959cfe30a9d4ac62598df6a55f013c04052ad8a9e0fb40608222a5570b1c73c521f817e487a954ce21196a08b472f4caf9cb232bc1168e1aa54f1564666529985ae161c83d82d70b0e4a642e54df7a19637dc952c3d721954a6625982d70b0e4a648ed83170a020b1414d82910b06432c1eb9294a0d7030483552a383123d2a94cd2992146441c94c90a309660b5c11c81671e96062418b50a3805a428a94cc2d70b0e4a642e552a1864e00ca94fc3d707754a76193851ea53308e416b824709664a64865529b803a00c48115299866a14048109023077600740698222a1cb03b409350218a02153a6fbc3350775372e6fb8e4d187239a469b90211b952d3616291da847308e416b858720f62d3494590e52195436634182cc9e473c8c2e94fe5943607344df4b4d84720b5c2c38fe521b2476c18b851b169a0b1294bc2d723e13f967f2857d0a9d4a5619983baa3bb12e48ee52939d8247728f5c3fb23b946368c68b0709862c82521d1eb08ae290a948cc2b1cbe0834721528f80a64a2a946c4b709f14a2e280851ea5133ef4392869723e70c341138daa8fa7098c100423984721f4c280851f21b3014c7be4a7185be29c2732c2e3061d392694491f29be739247328c351be61c246c750b58772432a11cc50104712bb686c90b515d908e63e9851f0472153a09fc13f09254a263ae86908f5f01743f487ae948728dc51e845314854a1e2d582790b0528d61718a34932b260c16f8994a3b307346b251b985da0b8c4b947e98fd22ff48dc8e008e7f1aac39f51d3a3b2474a942d1ab13194a0e8d58986a5030adc93fc0ff0b0549f64f9845313d949ee38d868305a109e613b82788fa71f4c93cc0551ef93b2e7658a28a4d30b3478a85b68fd31fa4934427984f200ca93bc3db07d9202e031880a89e312942784a3585da28d23e9c05505b2161c28090cb0a9e458492690e5043e12e43e980cd08de398a3f4c20f0412302a3e9d0e5013a0b6402a808f232a49dc3f8805d0fda1fa43f587d309861dea93bc4b901aa398c09f841f02d549d61f680bf1e96441c0b3527389723b040198113084949c67f390c495ff2b741a08afea4df160415951ffa3fe293a936c2e30ba549ae17182cc8dfb1bf446184c51171486669c9218a4d338d48dc8c18a4cf016408e4a2d85da28b2932c67d0e7d498e25b9030a4c303dc07c8582a4bf09e41594de58fe2379492ec27d05c6412265bc4bd196d19c6338827ca4b716b42c1525984fa19dc392917aa4af02740b652558b2226d2929c403092545ee2d98fbd22f549462c78b18a49f0b8c180504185be4102926c4b70b95492e1728f54a49312dc77b5247916a229c22388c0a48349044594ecb9d9627ea922c455115127f64fe8455089227ba4fec9fd089e27b2921ca73089e29fa920c8a5088e22fa3dfc7bf04f948fe24f870ca47b075c7f44dd1893e23226b4cbfd1ad238047088e1b1a3a374291dc49f215d48e6172830ca0d3075c83446638cc608d286cc3f321b1) (ReplayFast.packedGroup 6 0x486c018829f04051aa61e891a080cf03a4033819120211876049825f01a918661e5832306d5185e1c690508a4b03bc0b9813c8383088c0e0854c89cf13a40bc8c6a887b03ec5a7443b8072186221ac183205d10761d380e907f313d493b42c381ce0f5c051801f077506be2588748819b1b043544017802e1dba05ec4b32061005e8de841d017a1e3c00b84e70c39032672182871cf102f6226878e802f46f400b402589620fec21a8492802f110c0d7859f050a107406680c9017a009400b846b08de1e3c609871b0cde0fe4161875f04fa185c21d84b1097213743ba83bb014632da21dc41d1a96041c60987190d921c6c36d866f019a032403580671baa10a41fd84dd0eea12f475d864d087a3a0c21d8c2d1c8a0f2c29290908c2f0d343c181d30ea10fe6221878f08de11ac0d7859f0c3a12c430b83f88c3b107460987230dda3c8c3ba849b09d5185e2218589069a1e0c8238ef70ead06be0d780c9019a137430b91bd083a139e273878e8c2f06bc8de80c9019a1374221846b08de12c43c7859118261d4438d83f90cde09f41a681d30f05143625282e183a6155430241af883a0b8425e805d0eca1dd40d784e70a8e1e3a273c44d0b22304c6a5871b020e19bc36090df04fa1da40e284a307e242e4783864d0a1a0ce427d851f0f0506be20e81af0eb60b8425e877509ce187423584b1094a185a30ed1650ebe01743b28d3d08c60b7418786910cde09fc8ba84b30c39139e3ad91650ebe107425e877500ba139c0cb874b0966475c30b461d8b0a172c16c87571c921d4230bc41d00ba1d943c7846b0b2232fc1fc834d0aaa1e0a1fcc4430b5e352c235810721ad0b8602e81af083a01a403391bd0f1e1d6c22685911826459438d87190e461c943af866f0d921bb434b843d1a9609f427683f9008a0b8423584070222185c30e861f0bfa01d45f9870f17b10b860358069239239446ce8dfb0e122e94170830c835f06bc35885af074a11ba21ac139059d06be40680cd0192138420e806d00d601a43c886b10b1a3e4c86287191d8e1dbc2618f731d5e39446ce8d451f0e096421a86d901da060409281af207d203640687909e63128c7c6480d901a46f420e878f0b2e11348d8480da37a041c4068f31236d3e568e08e6489df0b7c167443d8e461bb40cc84ee87f303b41fc843c9f271ac4798cf3108393e1e03580691ca20a1c6ce4f69894a1bba7a7c13b1fb13cc6226876e9e4712f43ba4ecb8aaa32fa36cc5270db1383e06f819b1bcb3eb403a4c898956104a411c66f0bda1bbc24c8dd48fd7302c2938c268f6f0e84214441d8f6e1fac20e481f85be0a2a3f5c05d0fd6150c40f8c89104613f42c78555202d322602e853d0fd502ae01f80aa9883036c62041418966050259dc4b121dd2ce603191ee95ff01847c34aa387364442548c061241507a611b90cb03d129c60ba90e48e8313ac3a085d482330164782811894870fac4f54a298952484a512c05906a9281685e85b289a7134c2ec49eb85ee0bd406a49cda44e3992276c197094e13b24e5c4c11e51264e04e82469323153c5ea853281cb03940524989893a425a431c62b0bf11fc622a889a8fdb0b5c849477b83220c0a39fc4a924050ed652191fe8473129465f402380460b642c3924d0472008c16c8247038a4a641da8de50e77140486c43b5804608e416c873b048e07741da907703be12e4949473b80460b6411c851d048d0ed601182d90b0e0ed42e546a782de05b407a9106876b008c11c84b3096e1cec35390cb076a00bc93a473b85b2091a39aca71154d1aae281929a8d4f12cc349d29f21951a3e59d9250878f130c39d40238a6a008a0e8c2e31e45008e2c392b103a2110c1e3868f249a008c3f686928d1f008c92081d08047008c3f883c703a2110c95885870d1e4934349c5011bee1dcc86f90ef00b205741a5878709a21a4a347c023248e0742011c3c703a2110c95892990b0e1a3c9268df70ee6437c877805902ba45bc1a582c90f0e134428080230d2749cc85482210a9d1a3e1e381d108864ac494c868f0f521dea347d2430892115453a465b85c6392442943c783a20f1c76591c31d222ccc8b385d38b1e3e4a1e3c1d108864ac46fb83c721de2afa1e3cdf72532074422192b10472174c1fd90df05920f1c0ae849323a64af4798887105c6147465743c7a5320ce4958823921960f1c95e816d075a04e443887351fca3f222e9cabf03a10f1e8e981d18a6a07421c3cf69022107461c381d11bee174c19c83c711bd174e2808988878f074443985b70e421ab438d866f04fa07344e589a31d6a26d21c3c1d10a024a641c3833915fe4adc28f4387a54a14042e98f4f219643ac1c38aa71452273456e8b3904d20f1c73345d38a3e137c1c38aa71452273456e8b3904d2073470b83c786d22c6a1c3c3870b6e1c6c3378559198612a48d589ac870f281c51389fb09523cfc38d86c11e1228420e8c3c70a0237dc0e88339131107461e3823925321cfc6fb8501029a218c1c390cb066a07440e285012376174a1c3c5010a3e0d2c0a681d106ea174c8dd82e3039a26844e485950cb60c34348868f0d063b1c1c392ba8cb708b450283691365174e53d8aa3132609f433986ad1d6a2a421c3c5d5027212ec3c341d186ea28944f5896f13f2165417191bb038e283c1b48a0503a2)))) (q (q (q (ReplayFast.packedGroup 6 0x110c2308ed91a760f341e041a5844a017c0b984b509ea0f6c5dc842521be333c94a80f11a76210c1d883af0bce182c0d282170492088c68b42ad8612036c1b384e50b1201f43088173033e18ec35980970fda0ab417584f51772335a175c78717863b641e88bbf064611d41d942ad85d60c2406d836709ca162425a807d0c2205cc0cf86390dc618ec7ce862b0c7a18841bd80970fda00dc1c0809b0aba13e43c384611db2167c156855902e6335466883d10781167e2ac838102e603c4303813d0e16167c91d884a8abb036c1b3830909ca067c1c086410dce025c3f684f507b6064486f84e3108217341b283690aba351a175c0650612036c1b384e50b1201f43088173033e18e404b87ed010e331c40684f521be3b6466b83811a62350466983cb0c0e0bac3054cd797822eb42188840998f0d9c2c4807d0c222ee44064bc588ea2efa5dcc4b509ea063c21283ff02612036032830901b60d9c2728173033e18ec7ce863900fa025c3f68087096a13e43c3844308c23b644068bc31a66350c01b83cb0136182c1128794901b019418480db02e6067c31c808707a2182c4068bb904ba2f12406ced90612036c0b9819f0c721b8c31d8f9d006e026c11285590f2a34bc1e0c4750782251466684c88f2b093c12c82551a0a2f5468a461186f60dc404b87ed01b6021c18484e5175e339402f8037070233a427a8ceb02f20f440cf863b0c723e74305809b044a18441568ce104b2095466d8bd519b91846660843710810d9e0a6815102aa1e541bd880d06e2337c1b387af19d20e04672436799be1e541bd880d06e20d9c16e815102aa0c2425a84e50b12110c230841509ea18446728ceb02f20f441568cc1086e339a156c18d200e04c414c82a9054a0ab400d802f250214641ab461182aa30243088cc582f205d466a461198120dec1b8814d02aa131c3088cd507a2333a308c37b031200dc1b88155029a036c18481a10c7a17ec3108073198a1c2c0758142898f302401b837b06e2036c18484c70c22068431e85fb00e633160c4814709220c9c1ad8cc5086e347c1078cfe998b34841078d028c23062402f8309028e1244193835b198e33141078cd70c21131e0c48c0900be0b7406d80870612339c66a814708e6131c37280b9198e335e1288cd699cf00dc02f80db010e068445f863d0c7217ec310860b00e604a40f785930b6217cc1454cdf8f2a0dec406837101b601f41b3814d02a2055418484e5177a2ebc6048189175a05d43d784f517860f4421b81a10c7a18e431086e3024e131c075847302891ebe25a87ae901b12d43ca807d029a05441b3841f09f204845f083130c2e20345ef4c75a24a3c3a406c151101a0e046e24be1896a3d023d7c4f917da10921b3c319096a2f8427c84e500fa1e542308415083e31d40aa830918120dec1b8841f082a118404384e50b120d9c66f87af1a66346c5dc8d2d199634240bc83d1086e202a66fc2c50a920a4c14f852d0b051ebe06d808719be1ebc67383d11786335468e8d1099cf093c032817701b6021c6a847af998e3414690843707a22ce21b3cc0901220dec1b8805d01b6021c25a84e50b121ebc1a885190a6a0b1414282790b060a7c673817719be01941b38d13198e341469084371671344e06d80871a26354630586390341339e68d8bb919961c24684436786ca0d9c45e4cdf977a333c68f8d1d1a1931d60a8815501b6025c6758baf154631d4673805f02f20c240d086392232093c66f4be18f2a0dec0aa8151029a01f425a84f517c210941b88bed19ca2ebc1c08ce897c3053409084e5061201f40a681510f2a13d46e08daf00b23bfc3ca837b02a2036c03e830909ca2f8431e81a1244a05dc6a84be18a3a0d2c2fd904317c136be02c835f0a3a045c07580f31b5d370602c837b1b7f0d5c01781169b5f036c0438d5300c205d40d0863d0c7e17ec310812717c210c41b28dc91b82093c05c4be197c236bc6df80371aab083c0394d53978e35541c08d529a9f10c422c4be3871a0dc23cac4b50f2a107c27c805902a2053406d807d061213942c484070242172c728838d1bf62f8c6a792250c7a17ec3698de508b210c45f04dfb829a3bfa6a7c30902a2053406d8bc71bca17f431f81a102ee37ec6a74e51896a162477b8e50901b05344064dfb86263bfc6a84de5806e01d25f1c0db17c6355401b81751bca06823cac4b50b121e5459e844308be118477b81551d5e48746fd4eaf813227ba728c09910c91e5606d807d02aa05440a68097061212d4272841507fe13e45f68baf006e01d42fe863f244a06843ca8171026137ee04c89f89b3b006c6ce4dd5831e04d26a5c0ed1a95367601783569a9705d40aa803f070f0e1c0d04d459c7e0a1c73b4cb781d241fa642c2d924c531ae0dc825f03fd30ee10280cf02692fce1ee832d06f1004e006801303d52f66445819710811dd61ea8564851f0a3c3ba806120792e7625784cf0925133626683d7092120360aa81511a5204846e347919f4a159c642478f821a12ac7b84783897a43823bac28b051e0604093476f87be0eea3b4cec108451d961eb854c8ebf1724212475b85e20c623abcc3b0b611d461dc84908e9712b46ab474985aa0c5a387c05b1cad183e02f860e8db33d1c10144df8a62137a364c03901de053c06f813d10c601d2358cb9d06f2) (ReplayFast.packedGroup 6 0x182c37386390ac6034c06785cd0b9e318c27084e5189a0c2c0d041fd8596312a095c18100c20a1c0958f9f1f56192400781fc82570024005812a9c130904113820f12c137fe185860b0c720a1414e82cb1892312c57f8d2f01d6369a6fdc17502ee0aa662482a918b13726125822704e1370607e927e9b5f317c5f98c5c9b5b10dc2b040bb803202ec7714da7829a050a6d0c08b04aa3e7a6acc32d1dad1d1e19490fe8e0b01ac5a5812500e6313c01a81b1007a00cc1948c5a8ccf315c14e8c488cbb302462545d784a231922b0c1371891122e03d80c3073200c477a42e9853a315a139c24b011643f4113865d1f121c14333860d0ac20ba41394297852e315a152c08b0e8d01a602d8b4b02e205e40bb817502e6318c62c8c4918960f6c27a8069012203ec27084dd21f6175c24582a5036a35626bfc209041a313c80f8b929ab30ca40194d5582e204d26a9c527063e0f4c1b74d51a19e0b3a6a5c2d91e1d027616c809d02dd351e06a83db0bb1350e22b88ac9a8315644364d3f85c626b21d8c3b105be29ba550ca6d05be2a8269dc2e305da28c2699c2e30761276e17182df13b5341651a82df112d28d668288848e6b28d439a4d319d8629b2294c4fd0a5134be06f819a9a5b156478f48b59afe22d2433c867021a20da09fc4b3027d34866908e09049e3832690c24b04aa384a68fc0e31d6d346e2c390149a2f0f543054b7f8b0a0b245bf4d1580b2047a668c855021a20d2204c5870b0a33442048449165e074c4df4cd18b0e16142c48445089a3342689c4491575158612b85609a233e2c548801180220daa684c18b090a051a682c2e310e9340e073927690a3216c4288197106933fe080814299df294416f8a8899db297416f8a92931f42744c74ceb87b6487c27041a5890606925dcc10d177120ce7618f151d7d0bae41982ea848b023c049824499b3117c59e4c81894e3efa3bcc77919b131fe63f8da102a633b263cc153190107a663c81e899d30254049855299cf05440ce4ce5805600641ab4ce1806200bc13d4cdf89724a5a66ec5c10ed1336e049809520ad335e1a88d5899ab129c3774cd390f2043441c46698aaa1e4213ac66904e9334657c81d31355333e4aa81d311e9332e2c98fa4937b46444de8a16998f3de44d747f18d361b3a204c5870b122bbc0e989a68197161445f85891152331c20487f10a7a032c45e4cc78b0e22ea662d0090c3133067e18f44901b155c40640cb8b1e032a643c4fd227531de0c884f898e315c42a74bd38b2628125e3c1d711ad2f16420810d11511bf637e922b11a52f0e0e98fe8977f03d45a74bbd9d7e085411f4bb989563c7a5d7c589175b0b6483d4aa385f604c2519c2dd059920360eb87908f5f437479b47878b0614cc7a387868f2b0074819478784c60a8c0ff476983a61e423abc2ed0b263c742f98fbc8dc70f7c84a46bf8b1212c42e5464181da05d48e346118b92090a303c4b90ed1039602480e48bcf0164211459f9e0e0fc435f455d8a0a153a28ac22d01ba3bea265c0511ef9131e07a80f9092510e62e385c502d510ce0aa814f18e10f062bc926e87632a941768a32875f0f4c5e9436787b20dda1b2c36502a6053c643436598ee05546d341e983d231720d1c1a318a10bae6308ce902a233e2118cce302a233d20f4ccf702a233920d1ccdb02a233ba0cfc1d3039a275a092c03b1aa90106020819f024a0f9c1c38059022e00bc82b8356808312d42c48ef70b96036c1b3819f05d60c2427281a30c763e740928387083e13e4090804100b20ce41d7831317aa036c08b8837005a09f40f48673219615341b286f9108e13ec1188514875f0c6408b802d1e1d0106020809b039a20d21c5c03701350e1e25a90e8824f03c40934125896a067c20f84f91db20d9c04b848d02da2104267884d0b2e11cc18484e501b6068c31d862b0c7a188417584bb00b2041c03e83e7107a0dc408b80eb04fe19b476385d502ee0bb409e81251aa50d966b38e131b5a3f6c6ff42eb896a067c20f8fef09f105b616b816c855b4494111419f81b601f41b380970fda067c01f840709ca0c246a582eb06ca21040d1884b0c7a18ec30d8f9d0866026c1c3845f107a0ab441a4387896a13e43d78bb9178d0d9618484b509ca101c2308f2d09f21ebc6ea8bc702e603bc1c342eb880e139418480db033e352c01f807d012e1fb41b384b51082068c31e863b0bf6186c7ce8de500e610cc04d837b055a212c2308f2d09f21ebc1b88dd51aa50ab622785910b62085e79c91aa834b0f7c8ca419f80fa0d9c04b87ed033e069425a8037042e13e422f883c842f0c2410b84f517721ebc66081731c1d085e0ba8e0e834b069427a8bb919ae2ef41c6883c834b12d427c8bc308be118420a837112362ef421b8bad18122ebc3c38aa3178a24720cfc0db00fa025c3f6836706120ce425a84e5034a30243d7844308c2105427a8217198a067c1568639175a2f0c37183d1086e132c49d858d071616d2156c217006e036c184819f0c7618e47ce809b044a21040328c0901b6021c1b284c70c160ab421b87951a650ab63ca8cca842f30241bd83710672333c69f8841109610e43ab41a586f60dc406d807d012e1fb41b38087061212d427285890c2205cc0cf863d0c7618e47ce86e3055a2ef401b809b0ab2069427c87871a7e)) (q (ReplayFast.packedGroup 6 0x314c62f83df091a0354809854b1b3107ee0818c51001a318c07e8c4b02fa317400480d303f6022c0468c5318be123463284e30a96149c6cc878883f731540818c5101f6312403081291f3e1924632817d18ba04a42938d7f03f5040e0068c630206097c629808b0252315405d80fb189201841318c590302185435a86e50c1618e40698009189a0c2c0c084dd09ca0682372c0fd189605f462e8473091a1c9c62f410381fa312c081802f00360084013802d169607fc100852d250d158e1ef852b891a0eea21ac021004e002406b9010801b00b43728c510ac6098c70786e518a2158c13180fb1892060c0be8c5d086e03f46258103020204a4075802d169610d431386a50a563eac045808d001a314c62f836f0a42081c2a582ab0b0514ae016852b0a4208022b1cc5902fa317407580fb1892158c21a86270d4a18843728c51030610dc030812907ba3eac6d08eb68ac71b946288c5501760a1407d8c49030600b4101856303fd1b9662a8c65017603ec624818302fa317421b81290d47149c6bf80138d46004c1b743799e022e4a07ecc6507ba05f462e83d306f2314407d8c4902f6022403081291f6e3d9462a8d7f01fa02845c9855f800a3e02295c17d18ba03ec62480eb0042009c00480d701aa0f6c1eb8c6318d2317a1bcc37904be098c62982cb18b10de61bc8efa89930f6c27a84dc86f300b41bc8263052e07fa1bcc3dd18aa03ec624852118b23194030817d18ba0f4c0bd812901123edc1bc86e7005a0b2c6298223044a15940be8c5d07a603ec624817b0112018409482e31f090de612f8eae85d331648828c52832b0f641bc417d87b200bc82240ff82ea313207dcc6518aa03ec6288c57053a3c5207dcd7f01f503f605d852716ae407c62740fb805e03ec1e98f8681f7018c05d82e902fa03ec625808901fe03f4094802f1f6e19ac7b2819518b21ca4626419581a6098462981ad0142065462e42e981f61c0c6254195969614aa0bec0ff01fa00bc5a581950abe31942648027004200240ca80d501ae05f462c82e918a203ec62581290a4e0f4c372870382e63132372c0890c8e0a14803455f98ba14ae1ca852a89930ba479c8c50832b06541eecf23189906560be8c59032a315c14c8d54832b0f241748c5100c603ec625808902523edc3738c65032a0f74264419581f6312c1748c5118be31941e480890252018c30a86b51f6e1b9c865819508ea318c1f084c998ba149c2af4195879200bc00d83b306460c8462e8f7b18b505f607d8c4b02fa0ba4628812901d60084013800918ca36bc06b80d507b20f6c62e8c630a4e173c0ca87030ee906561ed8c6307ae317c23a80af0c5e1b9409e84c9032a31326d7cc651e6e03ec6258089025205f41748c5100c636bc7db86e7005e3dbc6318f790a4e3e1e68b8c5c9ef3173c09487749edf36bc017905b18ba37541748c510a4e03ec6258089025205f41428f418c8e3ce66bf8c549b5f0f4c1e78dae9e6f002479b85ab02693cde07f80fd169614142c14eaf8596314a174c2e91d5d3c5600481349df700b41004eaf805a07fa094ceaf049200b40ff8eaf18ca09740944eaf98a2093462a4e518bb215dc2a64d4d8262312268bc39520852e068908e508ccb05d407580032206369c7f0465d98b20604624817d0cb9122e004813086db0c7c1e9837d0a420db4352860106fa00f4626837181be01d212cd12d18a106360748082801300245c983a9017e020a004c00918a2018c0b8825918b206340c48191189a3124625910318c6037c044848b0cca3174397837118aa316c126820d007a3e02397c3d518c9199612c8c590312312c044819118c60634624800918a205c41e8843710163152245c37b073a0e5462d8c5d007a2e04412425998aa122c6248c4d01be061c6258089031e318c0048c51041a0024628825900c605c43948c651a2e1992245c00918a2122c311c20d18a9122e0048c5102e247ec0708c54824b0e4c1b340bb81c6313203dc0e10249002600480cf0c46315a004c07b1892319405d80090e5e3132094c29718b102ee6a68c65189202ec067848b0a620802004cc4900f605c40678b93189a037c0048c611df604a477885fd00f201cc1c0803b18ba465c627400998ca2e4c78a800900763abc627400980f61cbc06f81711e6e01cc004912a9e6f017c03d817101be1cbc7b78f81189609740c48c589df72e4c03d80cf18c210bc2188c6318ba062c6258c4d18ca037c8cb872f1ede00ec6274d4d817e033c8d3407b817e033c77d91a70cce353403d8efa9a9b033c0ff801d017e3b8c77d407b80f614c463280bb98ba0f4c1428c4d075202ec62c8d4d1e47038c62a407b817e033c03d82009df73bec6264623853a188a78ac3d3079e317462f8eff87263ba2397c28518d6314c12b808b019e07fc0d88c4f003a081405f8ee317261cbc1e9853118b93bee5c98eaf1daf313c1078c549a9b05c412e83d31a9a10dc631818b1896440c0448afe9a9b2a446a6808b1d6f0034629836f0a4244b2757cb9301be033c0d89197224231742908c6507a642448808c5a9ca304946274e1398d6022c6294e0f850a07fa706c4892215188e0ff802d026502ee13180e9189a05d405d807d00fe019c62d801d18c60c7c10084370a42188c09445638a42097c629808b18aa319403082492246) (ReplayFast.packedGroup 6 0x169c2d085488207040c0948be904163762094c20f04122f9a081cdcf17ca08346e640ff8cc6144207ec4db0322456207dc591160203c658485910b26294c2c585db05f2176426a88010ffe42a205dc78b0a2502c6017801f022d01e658284c3163d01b603688d11166111445f407783164882036c06d245a22b2036c4531a1501ae2bc8581056901a6255810d210d01860718f5e80bb0a342178f28805703c47f84021889200361f883470952103a005c19109c100260718128800f28d41768d0480070b5c18b40018002175c62a40018002001c62f800300b9001e1e78c6480070f4c6324001801600046288003052e3ec45c98f591dad000e0108c4901fe002c0008c5100120084624800701ae3ec45c9805f1f02000c01d8aff189e0a140344009800e0034004808b011a02246298c5f189606e488a8f0f1e96121c04e40019e72001c06b8c5500c20c2413a8f39000e035c7d88b9300e600ac000806a80c33ce400580211892018407f806b98aa3ce40108c49000e035c0618fb11726017c3058f9f1f02202c2fb8649000a01e40fc837b06d214841bb8c5c80c30084624800701ae3ec45c9808b011202c46298c4b0e8a1892005cc5500c23ec45c9800b041e08340368c4f03623142005c00701ae3ec45c98021189231640c0800b23f63142005c0611f622e4c005803b189e01a60d88007018207fa005c021189231640c08fb11726017c00380d71f02018462c80211892001c060808b0002002c6298069189e06cc036806b0bee3dd403b8bb518a101de14381f680db001c0608fb1172608340ff8c5080d7001c06b8fb100e62e4a034c0610042312462c8fb11726083c0348c51050e1eaa034ce1300c331640308c5100d20224625808d18be022c629800701862d2c8968c570a5a16ac1498583091e4a52034c285004231240c0800701ae3ec45c9805f0c163e7c31c8621004231240c08fb1172600340048c4d18aa3ddc18580fc80c300846248c590302001c06b8fb11726188c8fd402b804203fc624400780ee001c62e80fb18ca001c62e83d9001201b4030865d220a314c0158c5100d231541268fb1172608348c185ea80c301ac62f808d000e31741ec806900da31540158c51049a3ec45c9820d0176002408182a500c20ba2081c00718ba01dc07dc52106cd01860348c55005631441268fb11726083405d800d001201843234077800e03ea035c00700bb017462e4069800e317463283cf18be01761ca8ee8800f00340048007016e0172003c00d0012001c142856101fe01aa003c02b18a21b947d88b9318aa0834126806b0176001c1bf8c5b070231845d28c4f00d23132035c00d001201760988c6500d614847d88b9318aa00ac6288c49049a083405d8009075e0f4c351838100ba0a9421b8c6118a6318c27a83db09c244148ac406b98aa00ac628824d1f622e4c10680bb00be319429383d30f12157c0f54061850e3532015c02b04be314c6328c5501763ec45c9806b06f601dc6278c57072a0e941ce8c5d18c2316c1b6806081f70e5462e40778076083c03b85ff0cd63722035c06b1ff63172035c02b04be314c632806b07a6098c62c8c5501763ec45c9805f01f609cc62740fb83624402035cfb11726316c1bf806b0056097c6298c5501f62e547048c4e81f73ec45c9802b04be314c1318c5901f63132035c02b04be1572015c06b00123e3c62f802b02063172015c06b00120f6406a802b0a620652081c06b00120eb40818c6307b618742a8410398aa00340048c650206094419183cb011a02ec7d88b9300be00340048f9f0d3e07ec38f812b06dd07ee12880bb1f622e4c02f90a50bee14845c041038206060c2b0417d9e8e0802095c6671b5904a61288f9e8207060c0c282a881f7315412a8215011637ec06f806b00be003400480fb041e315c6278dff03620f24081817d00ea04a462d805b025505f61e4806b001a00d401e8c5b0257395c26f8c5f07963172081c30b020504a61bd837f0e5e3174631853120b1040e00680090bfa18fc16580fd9a5e369c62540fb9bf60a1462a80bb001a002414b8c59061603ec62b829d053e0a4c62487050cca44aa07dcc5918a602440fe406187a6318412880bb07020184629808b01f631446bf83ae81f731841c08f7f172a316414e8c4908620604688406184a202ec030912d1afe3142030c381075e0962010c00d0915004e0bc9118801b00bc0be8c5d01fa312c00683c907a20f2c631852b18bd00366328c5502fa31740818c510a4e00346318061086a008407d8c49025235fc07f801280c300840818c5102fa317407d8c49025201841ee8c650a4e04ac62c826118aa314c6bf85eb0c9e1a9488e8d5318be3b6462d406198ca03f4625800d18c6123462f84730042040c628817d18ba149c802402187ba03ec62480ff020631440be8c5d0d6a3164010826118aa314c632808b035a149c6bf91a4804301840108c6480c303ec624810318a207ec14286b518b205f462e843118c21b940308c5516ae08341bc40618206314407e8c4b01f631240308129005a0a946298f0f21f208941848f6118a91b962938c648d6b03ec624810318a20a1c0fdc1fb18c90de61bc8c4e83f707ec0818c5102fa317409485271e8200860be8c5d02063144293800d18c603f46258021004e0024045808d0f12))) (q (q (ReplayFast.packedGroup 6 0x1e1e2a88dd90a9d1b8e00b917322b206442d38505212a15743718edf1d3a0eec8828d9913221e1c00f8d1b0b8e3ff237fc6ff20ea1a141d682cd0bdf08542a843bd877a2e9c2a485a70a0a45cc84a91590ede3b7c17a803121350ef61de8ac515562b242aa84a90e1a1b0c0108ab6877b0ef42aa849f0bde2acc2e1868b19822ac48ac843b0ab917be1de8353068e17bc2d38505212a456476f8e9d16fe1e1a2f7c3bd068e155424f870d13121bdc8fe8e6c877b2abc53c8ad707e6127c51f83bd15aa45cc84a915909760eb416e84771e3217ba1dec49f0b1e0ef474f4a3f9a262b5a1dec3f3093e3cfc38d86830d821b6c5cb83bd08ee12ec2ec85770b52153c5cd8a3e9d3f1bbc38d8d130b613a762bc8d110bb139b656c8449157933560868cd50001398e0548e8d251d3946559834715ad1d4600b8ce70ea200ca709c5771b35383e79284ed05ba4522704c4b108c22e926ffc017203937ee48d8ec91551366e26785d8801b3e446cd800c89af0edc26b4de580ee15326ecc5070edd2e9626784f8816b03645d28ff5016a44aa6e7c5050b4616148aa90951a223ba43c34dc19b8204c26e6c4b508d9372608392229b5f3a2472185271d2936b62aa923e9b4f0714938473789761cda6d0c4bb1e191bc61f886f09b270a240524d91895e172a6c7c4b121ad35c61058d709b1b11cc1dd4d7f88e604f250ec2df143a3afa6aac16b17ea059a6a9c2d9047d33ce6798d908dcb15543724d4d8aaa321a00bd04d07ce005a064c0c91b11352620f92669a77168c2df4d2f841e304268accf31b1d32462c7859312fd31be25c842a8be70b7c78e85f31e891de6637877898ff04ec8594c6f98fe05540a78c6e880b12bc25a8404844f089c64843078bb20c1a63dc087011a31ea688c48907be4a52685c13b1f75202e2c8880a9a0b117c681c4b5085533fe7608428885f10c42178e6c99e733cc21b842f1d3533ce74e84311d3d339e2018401006533862248453135d33565aa8d150a3d32ae02981e6991312948974c698aaa1efa632c36903d1318e237917698c3155485948638a4a218c0394c5f8a12087c2a74c5d81123e0a62dc18919fd144e27e81d30a2531668468b309583130425e8ac098af3f9c2d84c5588aa114c4f94c538bb203a41d4927698a312b42548918989f12a47e345538a0e0ee42a94c4d82ce05bc25992a280e700e406f80729897474c45240ff8aae09a40e780fe989312a41a38f631f212fa640181211a1210925f3c42d085e3632510c5550ab228825c9c1d32346478a1c2c6e309b903362238f09019a0e125c0d29f21292d5e2aa81d30f7d2d2e27e916296570b644254acb85c62b2a58fcfd1061d12fe16f8ec31ab633cc38d872502f203b453886830d2e188475f82cf061a18f4045824b029e461c0718b45097e0672584d23304fd2bfe106827495970c3c7e58fbc958744b41204027804e045a551c02f003e047a550c2150ab92a4631e8621016d29f608688aa8e9f450c3a74a5d916604344254a538e561a0495d4a35832e399215ac57f056903760a880dc945f3af4810489f829e3992411cd3b15410a9615284969017164c2c68a5c9003463459541ef82e607ba364c1730d9107f601e81fc8ba3165c2e847ff895642ea351c4b50d451c162b887048fe313cc68147af81b23792354c42d0d5114960a785248d1f16bc34747ab874e45ba0a5c18702951dd607390a08edb12ac3b642338aae08ca3a2c4a3242d1d0625c8e628d1f1634347472f85aa091a394c55f24811c9e25590188e3f0c9419784288c232adc56584c3158518060f181e7036618421c6c38d207501de246807683eb015c79541ef81b6339a093c1170236016459d40b782f6049a031c43700c607bc05b81f103ea3e020f7c6a5152218040f78072855f00bc09982a7055e0cc21c5c22907150ae60c4910481bb037415c4613830a173c30947058aee15fc0f5470384c60812373c3251ef51b96252834708a61eba357c6af15151b4e261874086db0db412346b59742426418846a388c21092097d189025e1092333c2d706351996083920e8cc712a48a8465d85ba3b4a32bc5bd23b5193e27e85551dda458a324c2f92325191e26791548c4b0b5418a41b7836e146c84f4623821a322230ec12306723d1438d88230e311456104851489af035426b8e508bd7420c24a45d789ae176211ac099095a3b3c11a42b38b520acc55182b68adb3b74681824688d711ac1f3846c8ac3156466a455f8abe113c922455f9132112444d452da432227c456452b8116195a26fcce10661047602c841f1e0a047215ac2b5056e098c0be448b897606ba243c1d30c0910ee16e927a886b075c3ae43dd89f6153a1e4c4a31b250ebe2268c1286f31114006436f85c63dca1b6c1e31fd6079a174c17503390b2e27e859b0ad90aa62c78fa4854b050c0a4818b0921025e04b82291c150a761988ef4852f098c833428782ea32aa13ad12904ea0d044ce4275868e44a2139c849021a22c212fc4ab1a9102de1e8843706dd02be22c86cf0da61a6c31e836b016e02bc0ce425987a213a4216836b0fe2116212ac2df05da29f20fec38309ce3eb41b841fb81de10ea0fcc2d50d7d07de0288fa283d70cc41ba41b985c628ba0cac5590aaa284a0c0d18d166904ae268813e8177074c05d82828253) (ReplayFast.packedGroup 6 0x5e40304e5788aa22ba704c0cf239537ee16c91f09bb344b411f4dcf896e3c426e5c0f924cd338625688e8934b33844d243138626172a6d4c2db17c1351e0868d469b3744b42a74d85a2c208026afc849032e233a278c19709e1351e2ac88f892971294256894a9207156448149238b520bec49143bd919a114c457434986920ef269ec5551ed10796018801f03c9346e00d80a49a272c4c5968bf915ed01ae035817c98b3316458e4d0b8062088a0e0c1c10aa133fe838816c99cf0fec2588c81854a03d424b4c5185f60be41f14c498b12160a5dcc58907f6160a1f1c3e307d203524d2c9a5089a269a5d2c2f901a92e86227885689c313840c5849696ff08fc655824295af006c04f8c4c8bcf179c2124a438b1a126c5214ad591821134469429d87b20a72567c19101a92af626291ec846b156411a4abb895e2e9255cc4a11a152ade2558d60955f09f487b8fd495530fc4086916b08212476256849f1239272e17689cb02763ed253cc2dd0e9129d63378ec8948b12b47e24a4389823c32515c2c50ccd24661dc854c8e8f184426084c5157100961768ec70d023ca425d802487bb08541ee42b38e8e246212ac2b304aa28aa01dc03b050d0ace16f82e31489008655e9094802f005c5d38a43070a005c0f182b3004127ae25a84611dc240c41898f1a856716842c485db13d6455417a82050dfe382435f831318a61fa4429401780420e1453a8a79148616841fd858909621dcc2ed89eb0b960be463a82db0a9e15442bf850922ee08042de82b30036044c6ce801694f30e1453a8a790b4236942ed915505f60be42b64a7580420e142d08aaf14f229d45544aaf870a29e44cf4aa98bb2176c17e80c124ed267e2d085db133e455253cca4300420e142d085891c12455437fc6ff0bb5290e0108385175e2284521899d05c2214a53ac4d91a7a06240d74a439c1227d62d085db22aa06446d285db0f0e098451f49ef87ee2b124f6c1cf1da127ae2d389918a0a264484a438593d6229207ed17301fa0e1230ec4fd0b1e18724f5c8a10aaa1da4429415982b211f237fc6ff0f0d131e25a8ba4824f131c093499d895a26724cfc19123960bf24cec4a5123d265e6d284a2924713542ee49219e9605b23f3c1d712c11e2e89b844d13dd05ae0c4816a8f07043441e4747924a112448d47418b223f1239fc78b0a2515b626e80c30ad9005e00b8cfe8e1f005c67341f5802e07d215cc01705711bde00b8f8e8c8f005c3a34607802e1c3a2b6c0171a8d135e00b92868997005c30344a3802e27aa242c0171cad0ef600b927284f3005c13c4379802e1d0218dc0172209035600b80d48067005c01942cb802e3b02094c1970f0500860108129155e15544cb853b17262ac2094c02105960ef4450812906a612bc29d85c90b420c242c28ba70bb6455417a8481090a120c10285510a9a314c18d8c750ada16f40db852d068e372a094c129077a0084165864716fe22842d085850b96176c6e783131dc2110c25184fd06f2246c0868c488947248c4cf81d3068e097a1bcc3f109fa166c8a342cb859604a45578021077a29cc48c85a11736176c55682dd09450b2e4508129077a00842d08b9b0bb614ec16e82cb06f229d448d84a38aaa32021bcc55516fe47a2094c3bd004204a455784b321ce27b429d8ab7156104a601083bd096604a413ac2d7206104a61de80210c8e12cc09484cb0946439c29d855509ae1c3437b86c306f22e8413a91fc89af155425191e913dd132e29d82cb95720fc4165412994f216842c285cb0bb60b6416e899d1c9227d2010c3bd00422abc2aa84cb0e7e314426b80170fce133c094473f89961554490873e89972acc2aa84ca8e7f1cfc26bcaad156632fc55444cb97362aa439f8cbf155904a61f583e513d6177a010c4cb095200841a983bd1b4a135c5218abf08ce2aec094855516b62b5472889f9124a026465d412985aa0fb4073831706361cbc7bf81290a922b3684a8505157b3ba42994abb9b4a135c56b8acd1576164455e89f50ab208e255ec2d507da039c18b82430b620b7410a8da89487005c6d284cf1486177a265c3bd004210e600b82d7096636942e5856f0ae2175c2ed85d90a9a27ac246843924ae132c0b6492185ae12cc39bc7370b95135e00b80d30186034426b4379959e0de455e440b8bbe17642bc85770b52124c87c854e8043102c25489210aaa102c25489210e1a3c4c3618bb91bf60084492492195ae2aec4908d5e8e6f133c2b785d888170ef4259835317361cfc55f84670e6e0d1c5c585cb05b2344c2ab870d226a3acc37b81d70815344e4fc89f31d9627ba39bcad7159a2aec2c88e9f0ab227d416c85cb182615bc39187370bb12e6e2678d9b1c26177c2bc85a90a9e43e45ce4b7f8956128c48f4ad58e1a42bc37b85671f211b9625483470dca159c2b490c702c52b160e984fd20f2361255bcab7132d0b2e567899b1572478c33b82ca956f478c3c58ba0955709842ed49919dd2264251fc01721511bfe13081c11d3a31d21dec3bd0dfe2aac557849f0aaa45543c382150b42176c16e904a8dff0ef437f85a10dc6176c8aa82dd0f0e085451f83470aaa47f428b81d3133d28fe89386f28dff1b8c2548ad5158a45543c382150dfe166c55d46ffa2aa12ec2d085db05ba0fcc37f82cd09f61a242a686df2461)) (q (ReplayFast.packedGroup 6 0xc4608c8da90a86474a08cc5af0582150c94583391fd604641d091e50b621c9434b8cf5200a14bc7fe8fff240e3334188452f99c2481c297500599ea16bc94582c11fd61aac2a18119074247942d8871b0d823c1419c90051fe2246402784671fad3fc62e08ff0a00b33d47fec5871feb0b6c6c84ff19bde3c1c31188ea9bdf15644b14cf593c24a2a1d0ce8d1ec627845cd83a119e921466f78fd710a13fae94589e11fcb0b6c35f48f988de23e21d0c3a108cd2d0e2568b429fc3105492d49318a86008a188ca89140e24c41888af49fb714049578d9b08da345a69fcd3f130d239625688e49faf30ac710820f1cbd3f46236872925553f2e2ac89d69f8f16347e28fbb8aaa3eea7dfc4af09253eee2ac896a8b3f0d042cf4ba585f62e9268ec0a9014e006c68e4fad9f5a1542750c3e70a91371e2838fab0aa132d61ed85de981f3a84430496f91e602644b7495f8c12303c1048c1c91fb169c29e8acc91f3390c6f78cb51d2a3a246e381510a4e212229cc8fb11fa28a447c40218a02169c29c8020825325a44b2895f12ce04a44704fb78a0a169c14b90951dbe14ca7dac2f522b13ebe2c991309eef238425389689b6b36d457c4d4d868e35321f1c74905ea0bdc1f14ea190b6113442b4445888a293a0dec20318d606f42a74e73934a26fc4d9844513550ede81090cb1ce60edc060854307d939ce88786ab0445394e067822299eb32d47218d291bde21440aa8cf5107139462ae917322b208747294c8b86d22292555caab06c91f066778e5086cb322c2ed4337866e00ca118c57d0a0e0d5c214400186ca08c400045158a2a1f02729c4d505f937f66c790df074211ba68ec0bf028532e67d78dd50bb932b60a3818903161772645d0670bb131b66458cad175232846368d1d1971367e6fe8e53188e367c7398d1d1d410cde38783369bc315547bb477b9bc21dec24949199c72024c6ff891900653eb624185d89f571dbc1dd85df01a20d621d1c3a308453e9e2c8858f16253e962b38ea4852f169c8b982970bb51bfe37f85d89f4745dc6734f778ab2288a0e1c50103863dda756c4a91d5904ae09580d49f273adc7c989129f1b43ac2a6420781a6081a400cfa310950dce875880106e537b644c8347114133b66f68ced1f1937b674b8c3107023a626f5c4f5035d33b61c1837d18652fae5f58ded1bd52006283854c837333b417681b880f301e44004a018aaa280219bc3b9066d33be1a1834115f128062ac8a00945b33bc1718a2c9f4723440cb88949aeb35d41c08bcc9f270b947594ded86fe37b27c8c5a308dd0dce1b990eb01a607027c7c02f09620ee41524f8d986a0dfc74d4b279fae2c9a594c3b91cd901e603c8b29097a2c62400c079166506068c68181100212f458d4f8786822bba7c2c41f02313e0e1c081e89f0327dc0f889ce909b0bb4426420b84162f7267ac1f11091338e0f48bdd06fe0d940008cf502a2338a67bd0eb219533d667a837f19ed313662683169ef712e41a94f799342239c3a589a284171de410581a29ec731ac8104c4b9ec6312a5d0cba110c13d8e8e98f629eb312d477b461189b618425d5cbab1eb13036607837d18193dde945848520ad3dd62ae90210a913dbe77490ca8c2318447494e398a9e154404a8dfe9a5f07c40d14d179a2e473c8fb8c029a2f38e46978e0686630d9c1988d169907036406f8c828e8f1d1c6084e5b9cba396c1bf8c189c9f2c348574ac1a11e08343a3ce4d06fe393a297cccd13590cc629783308c231d1c3088ac115a53da601c80370001068606f81a09ecb110c1c18381211e083c7124f6391a2112c45f4f599eb23a027b0c0d31f4d3d66615837f1d111c4e38986f9068a143c2b591349e8f0d040664f41896647c279fc4a5093e12b449f4f39895a23ea79bc44f117503c624f80f0951f163c2c88a8e913f4aec44f827e886710cc6614f2ba30a302a4c9c4a51f890916122899301a93c8e8c282468af715ec2c14f1d895a483251cc54314713c66420844f10793c5638d8f118cde478a785d18522de05ba41dc83b11113bee83582049ddb07146654ed7841a3962737c0171569372e4238e6f11211b9622986e4973b0b5492b45f38b1e17ca1c5c0d907150cce1ef83328af715ec5ce44198832372a63dc08918f5018e1e8806280bb165c02e4515849a1452706c05f1f010cce1998e0c98ab49f462a845713fd2e5e1a08a29172e2c0a62dc4a523012e762c08c5b17393b462c1832908322892767c44f11152cf622788c08fdb16bc22191d3167a1ca20b6c4b70fda03d40b64ecb895a255274fc4a9094a269a718c1331f820ffc59e4a47895a3a7a219ca4708662922523c453089a291a6d1c1071b1d24b6254892c9a6716442c98a5698f312b4423434f869e015c2154c599c62316252ac5930b1e29a2219c44914a90ec669983b08347068c2198c791b453b06254849f15d53abe2548ec0961b163c757407980f213045864ec3894a48da760c4ad125524b6256892c9d7f12942548a48862b0b1418a490b895a242a75bc4ad095224c2489c4a91225184e1ea8612921712944854eb3895212b44844ce189523382188c19706213abe2c8859314b1339e67390de98b7133c62d85dc9d3f127c4a04e9d8cda19e47854e6d895e0a926f1c1cd2051018676187250d2e492c1ea8de32472) (ReplayFast.packedGroup 6 0x2bf44d68413156915966d58ae88ac32a2453f8987150a29cc7f4841386d2257a1e2c40f08263c1c1f7855f1cda0eb410a926b05a624f40a983c48abf403448a453994fa210a28ad28b0a864abc1648abf08e221421dbcd110a990e86069867e856b18244af8c00856715f415a42a1967a229a0e1ce9103862b4a14dc5af004505be25c811502dd041668d810482db12dc16b8cfe82330bcc0014105896e05b44904041820a4a2c020834d23a6046212dc9bb18fe23d20e1c44f1621046694589e10b5e4a2c082834b19b600841a882790a022ee42c58041236237f2082c02104b60e84020d28b008204142c38f59069a110c6e783391e9a278486f8ce7020e0eb408c84ad1e3104668b890cd0d71041602085af0a861ca2020c0210082140466d87650eb60c6417783eb01a901060108ba725162784010850102324a2c1a88cdb069609e429a834d255e161c25a83131b9e3d64731828507f62ee414f82a1038601047c2854f042a0412020cd1718da37cc0208ddf1bae14546f34105853604120e1c0210a020464945835119b60d2c13c8bb9053e14d42c38dcf022e070c86f821509ea06bc14dc1390d1e42aa08cc0210232096e280928b0b0e1cbc02a91db0e92408c148829b065104662c38dcf25160ce42d7811919c216dc661871b0d823fc208cd28b0a8614d47ed402185660084945834d04b6278475c85af23c2041c6fe40218a7216bc0108119076d14e601084b31bf60eda1fac9731b56260a12dc5af0042096c1fa81198a02153c10e928b023208ec49843f58042096c1e1c2d91e810a3e259929684b70fd412d928b05660f0c01085350742278425c840b0976164c2d9871b0e461c9433786830dda1a5c13f827d020e437c2218539143a26342ac828e8a733d0c4b443f5804216bc49843c3804216bc1e18cdf05824a2c7b1807d0fd10f0e01085af076e0b6429a86ab0406150c08c8f2305821fa21dbc2b307434a2c188c3b713c10ace01085af05660b5c94585010a9a24c45cd8ed88567161c926428f894a393a12dc02102330b5c9458587237e2782010c119051e0acc4848eb30a6a2934010928b0a86158451b89d10ab2355c528915b04b62922159c543056604642af42b38a6a04641478a4d0b621c6c33780212516158415983a1095a0c4467043a18672140435b854d075a0f0a159c53502320a3c52685b10e3619bc010928b0ac209fc6f78de310cd0a3e159844908aa0a3c51c42b382320a3c75985350d56080c01085af05661cbc3d8900d0742238a159c119051e3acc29a82b30a863dc40868341120d0ace159871b0b62163c034890e856719bc360862311c646ac47b428f8b2614d408c80210a72170491185b3021e0434085871b0e3219bc360867904fa0acc94585430672417c783840f07ea15844818ff103e246ac0e38797051d15863ba872e8a7304641598fff221a04642d7852f8a862afa159c53502321aac10180210566150c2c985b10e3619bc76486c10b0e14bc6f1853905aa1cbc8c28b471a2d14be4758a2911cd0ace2d78455098e150c15944c78b263b9208cc54302310e8616287e884f7161c945841b0b9504660108119037316bc5a64119823209ec29a83a10a5e131c2b0858f0b26242c0dc4561842e16ca297c3a10ac214bc25283a1198514be29a811911fe14bc25690ae8ac3484413d452f8b1e164c53243a182320e842ac878b0886046422b89d50a024a2c2c99223020e437c76c854c876b174c8d543a184f616dc2ac87190cf2170429a8119074227cc4e78f8113ee164c8fc82dd0eae27ec6d085de874316dc39186ed0e421ab42ac83a11e8612ec08c83b4874314d408c8a1907422822263c4c708ae267490689ce898f23fc78e89d487434a2c19c8eb484f7046429a8c9119123f1408c8535192216cc38d827b0742115c6448da1076b487c280928b0eca27841f681af204203040a1802d04450e862ac896884f7266c4b0856111cd046625a802102320b548f84119804216bc16285352516161c12d89e120420fec2d6811884b714043b28cdb07d627842518255899e177a0dcd20d14ca115c520411998ea0c62010c1b9251600841ce855e804306e42218021023214042c385af19ea437c29a85ad1772498462f827a837316bc12d802125160bfc19c880b04aa16c438d86c11fa23e4c5168f0703710a5e782920906aa1c3c5944255804233d42d7825b2516140416085351f1a16b45dc8255083e0a5c6fe425585fe39e474481b904aa0da41d84297a5160d2c280811919ae33d466d8c5f006604046f540218a860082050c5c9048d008605080210b5e14bc1d040a18142096e1ce928a814314040508f6f052e36620d3c2530c890286010928b241228bc2808f8d1e0a0e842e685af173624641608467009e38847218e891d2a3f5c0d383d30142096c29390610ac90e8608c928b2042087411dc3a1064e432a010c11925160d340108443076a131c8e9402184760a5c010423b8232140447d90cb09624a2c1a685870b5e3e341608f630a9e2e6c2e5840b047601dc47c48fb82324a2c1dac34b204208741d0cfab2195046629a8118862346ac47d41198a8616bc2c38119062233d429791e507423fd462a83b5039a332a1d0c5af19c216cc38d866f0742355c7bc8455135914be5cd8abe874337bc22a8d4704fd))))) (q (q (q (q (ReplayFast.packedGroup 6 0x297c1fb813b08fa0b4c1d685ee870f1c9434b871b0d0619bc44f438589ca101c01080b3121a16cc6658b090e4a011416f8faf0d2e2f4c428830c861f0cfc1c280210166170469985b30e4a1a5c38d8683070e0b7c277830f029e2c221c2c0210166211a19fc119004202cc448427b804202cc356825b81e22362122c7730b52008432485db0bae0b7417d80d501ce31441208fa3042a110c934421b8b8216440ecc44d1e19072e2d488f681e316a44918da504f502ce2aa88eb0ed203c405984ad093e338464485a911da04262c483fb1c2615ea059c0f10aaa1da43a880210b5e159c78f8339068e0d0c19f8107070a02cc6c78d050c3a3f146618591088610ac2e480fd047e24e4582821518fd02ce78f8791039607641128fc50b86330c34590bf11d2042412284430b22139455d845901f61b4409d8f890bca42cc059821a81e31554472879103961d44112825b095a127c254879b0c3a03c447084d7129e1cec4a548e1928e250c39dcaa11b55135e2aa861d0b1212b424c88eb0ee60fec39d88e108be33642f381071f9a256428284d691c3155425680211f46110c2db871b0dea143c66783dd87ba36aa078c4ad06720d0c078894f1e7e368c7e640f191c224740788dc91a0923861fd8b3b1b1e30542218107243a246a3cdceb70f361e742c68dab05c62b2c79a824b04361ce418080e31f120f540bc860c84b715543b48d5704b51d462aa876902320b6c47588e10b5223dc40685550ea2159c1a3896291c3155440688f9095a238247cc80d1aae3d5c7e248e58abe23e408c88e50aaa355c2b38cc31f8a0ce4221859116763c7c083842b151e2a4c25a80fc91f3046448988f884f7192413d48f98aaa159c1a3898691ef162435f86fe91d7157c47584ad106923ae2aa8d570ace3c7c19c8347241a041c08c898312ee363c7db8cc112fd239e6e3854e8acf3f142b3913a91c712b42aa8f6a90a3038c320480b84c2153a3cbc559142d1e3e1a187be8f170d0c558477b895212b441f475b915e0d044504755868637b23a8c4a91e711d2e21285e71b7e108a39dc3fb1f1d0cce2be833280c7060c031415989420562309c25d0c251b4e16c8ad68d6f12ac554434b86961d42311c5970da5049e258812721bd048e1a181228b5b0dfc5c54245934a330a08cc2450b5a04642d685af145516b62d682450c460bce17987488c4716bc5a685ad848a2e9c31185ad0042157c7dd8c89101a48344ae46239b4a091431185af00423a822d6c245174e00842d6911f0d6e3eec906897c8d6f008488f86b70b26275c0cf872f8ab2181235bc0210536447c7e246239f6a45648b982f7147d16b612280210b5e3a8447e8bd50ab90e1e4868a4b1ac2295a12dd2551f89091635b838705aa1cbc122825b0b5a162483d45ad8abe188a12dc2450d6e253c397838702d208542d681f90aaa1da412d45ad8abe23d44d68727138109161c385af0b5a49242b882d502d21d245158765043a0bc412245ad8d6e0e1c2e9872f00423adc2aa85ad03a6333c4d68d61136916b63df82a90b5a0d1c29e8afc8e5f1adc01088d8899b1d5425b84cd02551c86254908a8d732d245bc820f16c51ade1c38169042a3ef438d868314f20b32356d1791f99174e2c48f58870f008435683871bc220343b489708acb3e947e243878d5a174c0108387247a2f0c2b28968870f0e1c91e85550abe1d2c47045d38d5a00842af85d28d5b008446c802110da3ef438d866f00421aae8d5885c8cff16ac4c84645937a09f2311c9ad0dca27022e9cfbb1f7a1c6c2e9923d12c612a437745d3935212a47e345ad868e0d0c7374565894a3f1a2b0c4571e85157e2aa87688a5f1d5c4eb431585ae0c5228ac971227e271a237ccdd1d85104e1a18f86878b45e40eb88668697024404a8494853715546a0429785ae46fa020c5551402156450b87271201008629a854300420a5c020928b0a0216a42c38649204215342ec81a51a2237ec15642978536010213dca3f0bb108ee7f684f883870da465e412d8a32160a020c021008216a411d858719b64a2c2808351069609e42c18bb90596408410f86fe825311bc59d404184764a2c347834d008216bc096812903861c442d9871b0e321c9433786831d8e1a5c13d844d089e227c48f427b9cca227c8f684e9126904b611d928b06a20d3402085af02520b2414b4129847604a4810928b06a216bc02082c9096a00842808cdb0696087410f912d059600cc3b289e10ef60ac409683eb201d04a6094823b25161a3c1a6827b148a3c6213dd28b069a15647a641299cc608ec02082db1fbe04a413d92a88253010411d928b069a3f7c16d8be10d1e16c439186ed1fca40840948bd5255e1fa214bc46f0102214211dc021052e01042d7928b0c9208ec5cd8514852f16bc14b852f078a1a3c02082970b661c9434b87191d8e1c84356871b0d0619bc94585430672157c209856115fa2ad45458af48ac30dbc44f892888271c9434b871b0d0619bc2098ae88abf2a0453f8a85151629ca1e2c68f052e16cc38d86c10d063ffc020928b06723c1c2af83c50e7649aa209c89f124d0f163c7893c852f16bc94585430e52278434785b10e361b0435b86830a864a2c78283390a02366c7b78cdb00820a5c0279021042a104c25483c488271a3c2d8871b0cde15842b28dab04fa) (ReplayFast.packedGroup 6 0x150c45242358d2e19dc345889e83bb071409485410a86008c29a8095055209f433b872509e6071413e866f0d2219b4763851515ba268453d8ad9124a08d47e482e3146a16540ef81dd02721754568870f09763efa154c1c50252150c29a82a9038a150c2a081290046249425687490e5e27e2154cfe905522b6a279c5b31f7a13ca28aca7b15922b74492813b1f9113ce2c78ada890b0eec06986a683b703b40ed444198ae218218acf67092504de426883882530c5481081370a3a140424285430bb616848ac85a91d7a177c1ef85790b0e1104160812909ea13cc26a8423026a1ca48f344418bbe0f7c220921f09ba41ac3a48906862b408409b851d0a0212142a185db0b42177c1ef85a922b22fcc2c38315058211048358749221d110627984cf1dee3d443b743158bb6168481091590b523af42ef812909ea2eac4524129a43e13740948467157e04d48f341378a0212142a1902122b2177c1ef8bf30a3e00848ca848d09b2133c19c85db0b4245642d48ebd0bbe12ec2c5906b07da039c18a813705810c563f489c9134226044d9860706d23ad46a286cd088104de75e83150e922534111802d241204dc2998107083e145430388511a5a283a303c9a11366112c4df45338a6627244d088f318ca26ca299c20b1222241449d892512ae07341b481f11c09145668b896f18d9121680f807d0a3d0f2e032808d07963e7a1fad09d131e07344f343798a8e45ba110c05b00aa091a095c5ad0f210096012853d175e19fa012c28d0a0a33a484a855d0b12142c2d7853d18d60de448a8025083e0fd40188221224a3e441f583e502564a7a1fac1150102157463589150582162428581e71f8247745f082891a9616b46b440258a7a15746358915051a142c84a8533097210a41938b81212a1624282855d18d6245425c84291b3a1e548a7858b0b621c6c33787190b4e121402786070b5e0b0463582150b12318c14487e907ea009428a49158af22b32299c505212a157428584430a7a31ac1bcc4b922ee3b7c29985790bce108c3ca8378922730a4616847517bd23fe47f8c59162d243e0f18543121706cc787890f206e078c01185df121649da487c4b7206e078c01191f117de0b5c7a890cb0bbe2e6c3b747978aaa1e5a485c0c1221d241e21c910f0081240e3a1836e8e7f1cfc8f1490183ae41ba412c79522010bf606080bf05f9004630f869b086e0f44008882491ff316459348fd826604d400d80bf1dc510be738842f1b0210b46be485190a223f447f820912be10c45e648ff980210c45e548fd8c12083c10691d490a321442188d671ae22f3a47dcbe719e523e65ec88b891ef46e44ca48ed9eca21441be8c1a91d73be493b48e598d60902470c64b048d21464af8e168f6f214c42b885f18ca20d23cdc7031e351e2e6598ba306fe32c23b9c57b06e91d466938bb706fe34921d5c8a711ba0da446043a387560e8a3a0cbc710e11cee3db84248e3f38fc1e88e4484a70b7431241c3934227244d9896f1742070a11ac92513f209a411a41ad835a094c295400180020bac1be81e88da302c48cc46af8b4a2ec2356c5870b52176c81085d921960bec63a83df0913122426e46a7a21e153a1e3c44b0ab20f1a33dc201242a05f2332c7431ee519662ab8eea8ad744d42b5913a8bdf216c42b885f09de214a035c5a50b0a01ac15845e5868e21522d6c1d703a6213a2bdc0b10e3d0cde6c78115022637fc19b456589523532277c3430d5e2d2a26bc357084d132e2ab81d71d49122e25284a913fd11be1a3878a867f16a437f421f843e0cfa0b7c09f02dd10ee2378e9e870b12a454043498692132a122c5790afa091219fc4b302820d2a0fac2d303e90cae2d68b8c85a700c46bb423d84fe1994167416d847a1a9a082c16d020a3d2a146c5af1456042213dc50b04b7078c08c42459556153a10dc2c50c49072e2c991ad008106662aa8041038a1592084c041016707143344041808202cc0108109223e1d04010811901660104084911f033240946ab8b0b126e2c5c79282dd1f8a45647d34199951a32fc54d4109833202cc01081cb1d5e291c10d8ecb0b52042210dc0b30042072c256833f126e16442d982d31d5d072e01080b300821d0445d41998332008405984ad008234cc7e24199867e066401080b318f106660598021121a24dc69984e50082181416f8ed5245e1bbc78f80450656038c33d86410519010601080b30332096c08c889104f6086c02081cb0b222adc2d9871b0e461c9434186ed0d2e0e1446c85a90232192412285db0876239a1c2c8d9077a383c57741cb8166008458b8b0b0b521c9c0cb85db15c60b741228b1f02762c0a020c021023202cc0cc825b112209ec02082db0396378210dc949126e25542d485d90976086a13dcfbd0e323b1c1c3894906de24da12dc19904f602cc010825a84f716342d9833f0166008413d838705a71c64763871b0d0624dc95d8abd23da04e4245894084f709ec0ccc33f0ab20b4c01080b31a6616cc38c87230e4a19e4376869703320e1c26b8a5714c629b4187c44d1c1d06666998949233e24346658df110660b7c40f819903523cd4104865885a70c3c19f8021023202cc69983850b8216cc38d86830db60e1c16980210166135e69985b30e361a0c33782df09de2f4c23ec14f04fd0b4e52b8a6d1736)) (q (ReplayFast.packedGroup 6 0x59204dc03d06e1012e08f8e3d01ae390c015816509ca0df40258407096a108c07c80f51ae610c46a786cf0d36187c0088619016e391404d8e4081eb059402584b5023e035c21180f9080e38f418f8e4306fa376c12c890e8097047c71e802b006e419464d8151006e00ac8328c9b06be035c721816509ca012c6b9843101ea1c7c6ed81a1177e36ca0d0ca9103dd012e06b8e43023e38f41be802b0096302c3d785f70d361aa4722843d0e2d03d601580d71c86047c71e837d02ca139421890630d423bc436a80b708ba36cc02080f516a9047e06b8e4300562f8c71f87751936047c720807d1816242c305411f97c638fc06b8e4300fa302c1c080d700fa302c015877519362f8c71f80591c861ebc2fb85fd0c3e18fc36a81a1080e047c07980f51ae636cc21880b68343035c721802b02ca13946a784591ae610b40798e45169e10ec6d940d78342035c1148ff91c7908a61148c9b02a2068406b8ee8845300dc01590648343035c01581a11f0a38f20d0c1651bb613d47228179006e29dc60580df0e3e035c71f806509ca0dfc01e80750bee17f42fd80110c7e35cc0d080f31f8204c482a8767124638ec7cf82e7114d035e0b2802b08be046a015cb6702ca00ac64d803700a2364a021c07d181500ae1148db302ba376c06b8c0b005638f40b284b706d6390c20f839b00850dae06c814d09ca00dc5f18e3f07021ebc2fc85fd1f3a18fc0ce84e702ee391471d83db057238cc1c58e348453376c06b8c0b005638f402c816509ca07bc31e85fb0f5e0dec08e8e43070238fc76d85350dcd035e015807d1c79010e8f88352805700ac06d8dda805705940158e4301ae35cc3d58043029a13946058ddb02ea0ba464f863d0bf61ebc1bd82291c69035e0158e4302ca0534272803701e63fb472287011816376c0bc819d0c7a17ec06b87ae805700dc0158d73071a0dac38bcdb302ca13941c187af0bfa18fc21dc1ef1bb50e360158d7301e6053401b81871bb60efc7208701181607f49028e4486d71c04605402b805610c471f8165077e39040bdc3e71dd100ae0a6838d0d420dac71f83bf1c823b7c239843b1b6605ec015443b9dbe05945b3815d1b210e360a6816509ca18fc1748dda86d70c7c1be836b07a6391a0b2c38d029a247c1bd816519360ea46058e3508761c5a0b2c38d02ca2d9c81c438d871a046a494d03b22b9249e74e827e923f247c1c6852d1c85247e1c68468921710b42188e451fde35ca1c6c38d1216390471e891f12430efc64d491f806e01448328baf1ef9242e01b83d707da242c1d28e42921700dc1eb83ed071a110c59d83bb252a3b7c01784231c7e242c218842d1ae6243e7f68e449217059464d8e3f06f638f41d48c0b1c8e1ebc1e985f70d3646821c6c39d006e0e3471f841f1c86108402c8b67243e41ac93b86f71c8a390421685cb17ea326c305807f1815182e1c08cc50f5d08a61128229045a38cc4858e0089172f8c71f443b844a08a41168e33121e38020fac11b022e03e421141e5a27207d20c9ce43074e00dc04140d781e6352471e806f06f6122a055ce3504a2391a01bc0371c8d026e5a78db2806f03a460580e7193600dc06b81e50136457403a809b1c7e0f4c0558e451c6a09440748c0b00be039c64d80871bb6035c2fb81930c1605cc6d9409b8136390c0f28e3d01ce326c1c9843a8157376c0bc80e7193603a460583d51c6a026c72181e51c7a017c63e85fb074a02ac245d15d08773ba40a8c3bf1c8102ae3d78c0a8137079471e8e3504a203a4605805f01ce326c01b80871bb6035c1c183710bee026c72283d502f2182a04dc0d701d2039c64d8ddb03ca38f4605803707060dc405585f91f3a38d406081931b6605441c5809b1c66089488741938bee079471e8e3504a203a4605805f01ce326c0438ddb01ae064c30581751ae60efc720826f891a052a0c9c3d3079e38fc8c58e40815717fc33585f91f3a17ec71a82511816017c3f48e010156406c1168d07077e05340a8826f1c8236cc0c980f518fa2d3c1ea8e4483cb38d412880e91816017c0738c9b006e021c6ed80d717c638fc1e981e51c860e041b885f70876182a0f2cbe31c7e0f4c71a825101d2302c02f80e71936021c6ed80d70736122c3068f9d123e016c28e835703ca08946208d07083e227a48fc087181600dc3f48e0c8917376c21dc17302ea36cc6048d72847f10ec2458e9f039a122c48f823f1d3e09a44908ebf0b4a2abc72490b125392486245891f047e3a7c13490408a231c6c2888020923f247c2458fff09324a5c4068ec2923f12647ff82d72062395228ac51504f9247677680208917122c21dc91d08761c6a48ece550b66164425484a515c110ee3378e5504fa0714010843a870b16f4735423f894a0e1210fc2d9048e08fc04f821e8917122c7ff849921cd246e0348ae6922b170c3458605038a0b3410a8d52922329e416749078b0e373a482c0df205923ee94b854882db05b40f147838f06226244fc51d06a521364288d168e5f23ec68a470f87b62b3a383c01d20e51b36045906c8d4f11cc26d467f838a0082303d04904fd16661fb84c520e914ce2cc828b24ca3ca21b7cf9506dd14560e281188a2307143ae44f389fa09f433986f90aaa1442154c7490a3a0c5c8108f030366033c383814319c507760ee85410042) (ReplayFast.packedGroup 6 0xfc605406f87121492032c011085a064a021c01102f200ac683804300de35cc03d8a710c423bc431e85fd015e02b40cd807d1816019403940af802201bc6b9807b0056341c07680091c820f340468b451c6901ee21b848a80df01f40378db300f611cc0a5407b97c638fc05580091c820c8c03e8c0b01be017c00883cd02f2023430686b3076501be60580df0056341c02f80430012390400883cd02f2023423a88630a4a18bc31480b90c72066c032c2671c69004e0048e4100220f340bc802b1a0e00dc02f803901be01d42fb85fd0d361a64009863f0492067406a83d91c7e0c8c30c84bd0765010e0158d07029a05543ba8c9a802300247208011079e391a01fc0091c82461449040119c8e004471d817700123904046802b1a0e09740578e3d01ae326c01f80db00ca010c02f80f480cb02bc71e806f1c8639141bd806518160e0403d406581ae326c0158d0701b602bc71e80111c7609740bb8e450012390404686171c7e01943068f9d203e02dc62040d7815e38f4722803716ce03941bd83db24f2035c3ba40e5802238ec12e817700123904046802b1a0e0394605805f0072037c07acf5d06e103960578e3d1c8a00dc5b383db24f21dd41cf80d785b23b741f640af802238ec12e817700de390c0048e41011a00ac6838339081a026c60580af00ca38fc1df8c9b01ae1ec463783970fc9035e1bd9184815f0024720808d00de390c0088e3b02ee097404d8c0b015e036c3258c9a815f0024720808d02ee097404d8c0b214a18e41df8c9b0f62053407a8e348137017c1c180df1eba026a008c06f1c8639140048e41006e06441ed831b1c6602bc71e83210022302c02f838301be026c2fb85fb0d32391c3668c1702e605d42398db3029635ca008ce45032200dc1ed831b1c6600ac683803716ce38d41d4901f1c0206a46338c9b00220fb2057c04300de390c0578381091502be0158d07007239141b885f70caa17ec06f805f032200dc1ed831b1c660b747238e350d9a43f40b98fa880f7414471f406f9c8a0e9401b83f88097036c06f8f2b1935012627084da80231ec414480e48013376c0048eff0021002601580d7193601ec024804b001238f41c8806e8013002406b8c9b00f6012401b80a28097035c64d807b009200dc05180f91c8a390c71f807b0056341c0578db301de0534025818680f703e472283ad00f503e60158d0701f238f41ef80af1b66035c64d8e43027e007c02483bb181611cc1c186c91bb504fe07c8e3d01ae326c01b80a3001305346ed802b1a0e390c0578db301de40ac30d800881f3035c64d803716ce42040d2835d214102be06b8c9b075a03e472280af029a1ec403dcc0b00f6037c6ed40af82a6123c06b8c9b01f2391472180af027e1ec43ba8ddb181607f471e40af806e035c64d80af0146006c0a140af82a6035c64d80f91c8a390c04a83ad0282376c05781651816037c03d41658092039462f8032815f13a40158d07063a0c9c1968e3d1c7e10341be842d015d054e07c8e4507ae390c0158d07232a3b7c1dd8e3d1c7e0c746ed840d06fa096207cc48d0316158c0178f4a81af390c0158d07007e376c06d815501ae391407c8db3091a3b6471e840d04de35cc32084e500ed03e66ed802b1a0e055472180ef02e6002430d902b02a638f431d8ed90c5635fa06cc48d169e00bc3b740d7875a035c0158d071c86036c0bc815509d206740b2863d1c7a1a7c35480f881af302c06c807b9c8200ac6838c0b007200dc1eb807b07da0dec03a85f70d360e74721802b1a0e38f420686a91c7e3b7c86f8ddb09d222b203dcc0b00f6390c0158d07007238f41c180750bee1a6c354817b1c7d01ee60580d71c0200dc71a87e91c8e0384128807b0bfe19ac2f182711936089484040d780be0e74272802b1a0e00dc5b3805b0a3a0f9471a80a506a633941ab87950dce391c2e5825105960c9c71f8bf5084a0f4c64d85e109ea376c722817902aa241205bce01045a38d2052c3ed096a0d4a037c3270a463b7a008ce3f07ae00dc5b380b70022302c1d3841d07da391406b8c9b0092029414487b0802302dc71f802b1a0e01bc06f81a10bee17f431f81ef029a055464d82c30eea12348ae8e45002242246b941ef87ae00dc0f783a507d907be27284f5033a05e472241a181be00ac683803900de01cc03a915d064e3b64247835b0fd102de71f802b1a0e36cc077814f02e602dc605803901be068431e863b0bf618ac03a813d023e45720d0ce3f016e302c06f802b1a0e00e46d98173029e0f5c01b819d09ca0fb41bd80750bf6002205bcdb307ae00ac01b83a7083a0fb472284f7016e326c0248d550145054e0158d07029e03bc72181532056302c0c3c1651c79002671a802b1a0e03bc0b9862d027a11cc72380091dbe38fa004c173011201941e9800882cb0c9c027839f0c85054e0158d0701be139c0fd8e451c7a185c76c8e3f08e60e04364411f88e63b6207ccd591c7d03d6071900a81af13946ed808707a201940158d07006e05e406d8155205a0674124863d0dee18840c38d73086e439205bc02b1a0e00fc04383d100ca1394077817f02a6376c06d81ef193e40b431d8225049218ac09e847304324a7c6858e3280971aa434e902a8057012c71f83d9016e3bd40258e3f023e035c0158165065e43c455140b787ce))) (q (q (ReplayFast.packedGroup 6 0x54e44885b70e461bb488f88471b9613b46b1917d0976197446c415182a2053c2a181cb10fd054689e814f088616dc2a1871b0e4a21fc44886830d2e332c5d78a1d10d9053e0a08443029616da095cbaf053604aa0a5cd3d0e35052601288ce8283117c2a188cd0aaa1da442d413f87c2176207bccdf027e0d340a084430b123bdc09f80f7084a15e486f8e8d069a3b84796853700fa1e6c28e8cb90ee632b43db820b10a2210207bc34d06a2162408b80f70292168428c8ed082930d340a0c011189504fe221842b084607d42be917e825b401c18b40f58a8224c2014c02900321dfc0f040afa57216c2056c78304e60da45e240ab8682097a04ccfd305d1014e26a8649147d013e2ca91b4809b494c71140118156013c2c380af1b22140402d902117de432c0ee9117095e02b429a80990d1e15044988d9b009a015c029801f0036150c3b2837708da1ca427c8747097600447f68ce31b3e210441f88490a4e1dec2cf40af825a37da04cc0ab0a8214d446d8501009e02b4498804d00a604b400f801b0a861d941bb85872042432c1dd8d91222e2fbc04c80af05520b6a057cc4f125e24ec0578f46815b013c055801f0a021d942c3902121960eec0948bef1b21013e05585010a3e015402c804f0a8214d401088db003a366c096801b0a861d941bb89e1204212bc05688fb173624c2056c0ad01ea394c0a1412d825a02ac0ef85010a3e01540108541048e2cac2e4804f0672161c1448cd7189e14d446d801f0a86289400e8d8500361d941bb90cb09f2110c48d80f5222a07741b482b5019a26aa07ac20b01ea07a2096c0ab03be140428f80550482087466d8a3f09a22782055c543010202aa04cc9f9124a0264559812d19a902ae09f80ab0a021d942a18cdb07d640848658fe303ba0cd4130870f204605045f0413f8156150428087650a86336c2c3828907d64084865916103ba1c3c0a08d9117c24a541dd8aa3114a1e0c44e88990fda1d3a055c5410a8604fc6e6813f09ea02aa056c8f3015e0ad2055c5870b9614043b29021219605242c385cb204202ac11b8fe2815704fc28090b5204606bc60490210b0e172c28f83fb0a8214d401088db0a861d9486583eb0282177c498912d01560d2c0808fe1056202b443040ab8a02147c20f802111b6408489684430b0e06fc62f8fe101560ac20a0c2b917de147c76c8327035e0d5209fc541027e13e48658141025224c40a54141832205020a5c535027e408489690cb07d6161c2e58bf509f215042a185010eca0ddc66d814b0772134406a9161029e14741aa802121be070c3998d1710a222fa0a7c5011fc6147a0a5d0cb2042161c2e58501029327841dd851f046e0cd209fc4af027e432c76c85010a82150c29a876506ee0b245d5413f8b9215048998317027e0506280876520420fac18d413f85e20b12096c01b005e428c81141119dae308a082c58d0a2216ca07cc025008103d646d89b306d22682077c19f12ba075c4be40e5a10a271c0e68a22806f16b401b40db855605f206bc307020a15e426640b983e20022056c0ad1ea64abc15a8587053e04b205bc369117d02ae1a68f53255e161c0168503015610542c1829f10c202b415a40af92760da449240ad991622fa055ce8d21be0524175884a80f730bc1068e6080df1fac617404b809601ec577404b80de2ab4025853b15e2269c1a1873e81374ad4470407b8a82012a039c1d124ba3f2455782e30ab619c40b9826d035901be2a3804b934e012c577855f15e5012e0258a49123a2bca025caf300de2a040258af500e62bbc2aa8af300de2a040258af500e62bbc3b489a680e7408410a8021038a09f433691930d0228ca025c04b25422bba025cacb05c61ce40bc83011f7a1c9434b830d0fea012c1ea87f704a2038c78a8f5e80df2bcc02589ff05e62bd4032cfbd0e3619bc28a404b844a012c4d391ab0ce61be429d854121c62bc2025caf3101a2bbc29a8af10b1e16cc38d866f2356269a021d0fb1baa0c5201bc86d039a2172015c4b70081004e67d8d19041e2eda008c563219500266ed801102f20024720802b1a0e010c71e8047015601cc009837b074e0e4c6058e3f01be01d42fd83ca8027004c05580091c82010c71e802b1a0e011c0088179077e326c01b8e3f00960f2c34f85fb068201d430c8065181500de01b8b672086007c81d80a317ea4932009c02b1a0e010c71e80470022002472080131b6603bc0a78475007f01bc08840138026038c71a4013801239040218e3d00260efc64d8073007e35cc3e4807309ee1394055802b1a0e010c71e80470012390400883cd02f212ec0468c0b00be24147cf814d0bf6365c03a849122ba1004821403f80261394055802b1a0e010c71e80470012390400883cd02f2023401b80ed0c820efc7c5814d193610dc71f8f6d2085004e90f8073015600ac68380431c7a011c0048e4100220f340bc808d002601ec04d8c9b015a00fc605805f1f3e17ec03a915d07b20ddc29d8466815b037c795409b808638f4004815080f738f40048e41005600dc6c781450036028c4904013812200fc0a68043006e302c4948012807f010c01f8e3c80e7390c0218e3d0012390400880730012390404680431c7a00441e681790156026c605802b1a0e1034190837b072e096471f4073811a0f340bc80ab0136) (ReplayFast.packedGroup 6 0x3ac4755837f188d094e1298ea7070230f2129c37d0706310a103c37506ee00c41034079a266108a026c5410b7e15e400982c300f208b469d804d044a19644e182b3240101e624c8423047d013669d804d23b625b2026c013045a34ec7708f2d009a29645378a6914ca27640e982810cda3b1c1298f72809b004c11685bf0aee34ec77082e103a60a043368681009a2ccc17690d90599013669d8ee111ba0b840e9822d23ea1cf414086750d8a01e45fc82c3002634ec2df8f730ba20b7431281e314060b3c02640798586004c69d8ee1163228346fc82ed1e5201e459d84b315ca238c49c42e18586004c11685bf1a763b845968b13166e130c1708e931dce2cec8a18d1285c32c4c596844b0a8e2282167cb3b1dcd0b0e009822d1a760ce48ed85470a820b0c0f182cf143e28344fb896d03a6112c71042cf8a820ce41168d3b059e476c2a081e31a7608b400983390586151c0e68bdb114238842258b12859f2f6c4e142c3965a2f6c50c42b98a8e0d4a009c5bf0af2004c25a86670a8e15043a54013a3b60ae4333811b0a82078c116801302550ae62a3818c856715542ac8541143d0aae58c8afd12b22b6c1f884ab088e4512154c959021a2bf2116c22d1a76151c2a0829f90be228c0b288d484e334ec7968270845b08b469d8f2d025609c60f880090e060c62116c5410a8e041c2df85791a763cb413886a3045a220443d887f09de0012138cf2d053e199c1388908853f15042a38f2d06a621ec2a085471e5a21dc086829f0cce243214fc447068a3a02138cf2d021a21e2137c10d121909b65ca837515822f5c6228437187d099e58b82e31519097e2bd8ef484bb07345054175889e2c5a023cc1118722f045eb8ba9008e05d4301873103e2357a081c103109a23e212cc8d5108e34bc43f424b84122ffa124d22905ca47141048532845b1504531822d0aaa1efc279834314ca14fc51e422d83a625ea10dc47d059d06fe77e827e835b13f4265419f82820d220b9c219117501d600280750a7621bc09585ad10d2142c0f1853b06ce0da40b985bd1c3d05ce2cd8369031a38ac6008383056a144c0f686f30d1a14a203ac58500ea0a2425a850b08c23e8c3a5857d07fa4a7c2a640758b0a0a2403a812a820b0b4c1ba4075800a074c28583530686046c29d80751a4a33f42de92b505a634dc5dd838106ea34d203ac53b000a0d0c39f8272800b05cc03a88a5000a22840108075114a071495a81051fd2229a082c10500ea0b24452812b110e001445090210a6a464c865912d11460b74875800900de163c1068f34820b05cc03a88a5000a22845d38105114d05ce0958075000a228443b82c50a6a3d8c05c88a280eb06fc002c17300ea21942ab8005110e075c302849920620b5c256883c82e701d4432850b002e229c91e88a480eb142c00b88a700ea22945e1812a80eb001444382d520621264170812a800b0c242858017114e067c10c850b002e229c11287670ec60b8c557827d24ba3f2433886730cda0854125817301c6194c763855d1146165488985d50ab631747af852b035a17dc0028075042108660e9812a83fb1fa4095405980b202c408b91690a324982095c0f90256092442e84a510b614ec0fe885e8333066409540f9825603e40ccc4a910a903e6124885d0256170443080f90c3a217a07cc19910aa218409585c1049221743c881c501f10666254812b843604ac42a821910c2112442b412b8492217410c886102562184124819910b9086e42b824910ba155410d88550bca15aa10dc21b04ba161412c81070492217412f885f045a48d42bc8581175e151c0f5803703c646a4429425f8a76097210dc21b04bb2184124885d0aaa18140e28041006e2ebc42a85e5240d0866124885d0a76086442f421b8492217410d853b10bd0966124813910b909562ab8604849300442a08c0f10c20924430867f088109262c888568463078c70f422d88c2118c2f74229806e18120fec50b093212a4256849f10aa20d442c83fb08c21a8c59d81070672439c42780371f4207f210dc835095a0866327854710a5082e375827c83fb155c48041fb972a23920b7c2d902dd070e2bb81c283eb0b6492b41ef8ab22d0a0f4c0c313e9078626a8a3e83bf140411841dd85ae31320e1c571056506fe2a088a0834326840df81c5004222843f389a1037e071401088a10aaa005c4d18041034226147de87190e3a3b1c8f6923f0976087c4cc41bf934219a4450827d1fd219b44d181a58d02061a0d0c9a1023207147f48ccb13462e9c4ba419f90ca196c443419d8e0600220cdc02102520bd48874193858202e20c5c50121960cd42424187a042432c10a8a33025104e62aa8f1e813b02745ce8107027235420bdc1c5008105de2de8c1882cb0d0c5ab40d785ba086a061c4af099e102c1f580c3132e0952061c165099e459425780d3018603441eb8cb501ae17aa0b2c4af05aa1cda0a9cb2503a626e20a7c15111ad050623181410a86235c0a8815308c605040a7845f129a18120a9c14108c615542a188d6829f118c0a0854311ae15545d7814e82a3074c430414f88be118c0a085430e824a2446841418a86050422185b70e36053c0a88153108e22ec36d866f1e9e23140fc816482a744f40a8c44308be05040a781511176054c2db871b0cde2ebc0b2c6ab10d9)) (q (ReplayFast.packedGroup 6 0x328c68e8db681530a5c5ea80a9019e0bc41e082ac81532f5404480870152497c0a18b5b18e502a6044808718ea3c3c201801d028602a463941178cae0002058c0b110560234043808b217e1a1c33086bb04661f3c0fc87fb047e436a058c0b1051e1e92058c827094e022404381170f9e049c2e1872d0eda18dc35e87fb02b602c46d141278ab21f3a08bc0cd03f21fea066c089010e031e74787fe80f30224043877d00f242fc34386890d7618d421c87a5094e1ffc0ad87fb020e363c058858909623bdc3e740b1867202340f7407980f2021c04590bf0d0e198411985410f0901e62c282970e9a01e42588df90eb101e62538089010e18cc086876a808f12cc873403187fe0ff462f816f006500be017887b0aaa164c4c9802f0aaa1da44d7402f8aaa08e401781090c3a0522017c555047e4834219402d85de0c62013c019004d00a662f81e6803f43cc0f34013803600b47e74003836232aa000c53b0a8e06342a080010572000c79680130a8e41ac1028029005e078c6fc81e3044a00045cf91071e5a000c8358205003e0d9c90f852d025600141368ac107b613743f88bf10966011a017cf2d003e000c009854706ce41ac102884d025500a600180010a5a01e40954013826a151c90f4001a27a004c000805b0a3a0b4c2a383568003151c368854100261c540028029024e000c095801f1e5a3f7490f90430a7600bc00080b0802700a409380030256007c796803100261bf40638fc106f203342a08116818f049c37e84270afa3d9c28f81171ade38bc0668431018e38b208bc1d310fe233442388c513962362066cc051ade38bc7148431070638b41ca8004818f0e640f940b1908e210c42489ef1071004e03e8031002600a409380b1018e16ec29d8f2d0026007c06680030256161436c82050e06106406080cf0e5e051c85086fd085e04dc5ee820f0ef103362c285310345031e058807d0256007c5f1884c81633cb47b38fc10ebe04b2018d1550053000c79680b10962136c01480310f3614fc4754029800602c42588ef91c12172418b80290e1d00c600980b1000612c477c84db1dce12642e48f2d1baa04ac0638cad027e192c53b8083006214fc2a2803704b21de412a88368163000c05883fb1c12136c1fe8f2d022e2ed40ff80cd0e0e10aa08bc00301620fec26d8ef907fa0ffc0a28df9022d051600f81451e5a375409580cd109a29dc2154145828a413a066c01f1e5a3754095807d019a21343cd85370a7e3ed43ca81fe822f078c7fb851d085503361c7904e8163033400f8f2d1baa04ac21185e7084a02c408b870702aa125c6fc83df214605b412e874b206a3d8c426416d8a7e051410183a310990556212842300061614773854700b103365f685e71bea1092001c003096a13e406680a3000612d42a3801113d61d2c1fd9000819b028c00184b50a8e097400f8f2d1c6204ac06780d10322097c3a4853b0022078c102884c814716146e740038a8e04ac00f8f2d0b0a028c16b84b7251a3c2c0b8853b0022000c82c816d1099028e29d854706ce151c00f80a3125a09cc00288b10682111c84340a38236151c095801f1e5a028c002877b045a0da419c9209037e033410181f1107e343464e81551bb908b60098547031a04ac00f8f2d0b0a00143bd83690b7606fc0f882810e061e6c36c8ced07de0bb4562801111b1028e0c6812b003e3cb407387750146007410180050ef60da414081f1037f3d1c43c41a3840a034c35841719baa13e209fc12b003e0c5c426813f0945051629f905a803f007c09541018a4e3a8a00fc53b0a8e007a07bc601048d007e1b38f2d10f608b42ce81f1020206fc07b889b003e063414040f790f61e6c0b8401f803e3cb443d810104fe19cc37c822d0b3a07c40df83390a2622ec7b18013255e3cb443d889b028a03dc5d983811a1903de08d842101ee05c617688c0828b16141388d0e820308b4796887b03e2007c420889b020e0434454818d028a04040d1877502e232840aa8dde82e33af45ca81fb194e21a20a2c3751ea64662080c013003e226c4208107021a22a40c6822d1e5a21ec0f8810111362104083810d115206347968171028a1dd40d1c2811a063bea0b8c89b1082041c08688a9031a3cb42d790fb005e033c0688171040a35d487286270dae3fcc22d4145820e3e0c5cc402fa1be0514762801b005e150426b4101a1be161406080bf040a0a043ba81a30b7605140808ec50652006c624851909ad09c62dd805884bb4abc8b7842a803f007c29d8547045b226c2a08165162501360e9825c80071c0c001401f8a8e007a018c64b1f2e091a00fc521009a0b5c2c285cb003e02047968031040612e425b852d00f102ee2a0835280f315041698d16809b09d40c684b30a82004c290889b06ea09d425c84b70a5a3cb42c28f7b0b7641ac33d8281158207c461c834314ad004e05d85bf0af2151c026801300f214b2026c04d0256074c2a08547017608b42df85791a763b84138866721e2476c08d81e31a0109c60e982710c2234a47108b3b05872e7c88342719a5245bc1b38baa809b04ac2a08f2d10fe09c402640bb8a8202ec2a388a11a763d4c02691db1176078c1b480371c3d02ee02684fd067208b413f80bb0ce61be4287850b23b63eea159cf5b06310a063a38c0d07060e04725425384a6) (ReplayFast.packedGroup 6 0x2de1f380b7018e03340e2802100822c7425286e31646163c40b85b31f8a1c6c0ca868305b22ef452f8c512325033613e86770e4a033407d85b2819b09f433b87250cda1a0405b83af030e2c0a063ca97011700840e2808b04f902de1f3802f0b5202c66d28c510bb502760e9898a812f3944017408d82ee307a044ce0b012e08ac7084085821a414a03cd0cb0906172a03bc23f0c0901ce042854300ee021c4688005011201cc44a809d00f2237c011884b01620b541218215011a3592058c4a510e20f1c45f409d800a02240438073112a01e4011884b1cc609f433686811222023609d88c903f222cc55f80aa80f314840398895174e01e4441408980e622540e2814f0a024a2c29a854301f23e3403e88db000a07344388169225a02dc15a40878022021646b855501f2074c13e86730df23bcc46d853d0f1e001203cc0f9058a06f405c40778a6a236a039c0771ba201cc03c88d680e701dc04280771ba20c243c6827d0c0a19b42ac868110e214d462f818711b6361407c82c911be16540398008810b071467a4077810a235c03b88df010e0224083827f01170694336408780ee237c06188d11166021c82988be8113030c6fe408794ba01dc46f80c3047e021446b808710e215642e1868b030d021e04283c311ad021603b88df0186234425280798aaa0544302407790c201dc2aa88d7002223442e68309126220041b788be80ef0b8c724887100f212a403b8589116501e617185c3122a08d44254077894a12b44688b2b1b21011e03b804721921c6c2d985910112022c3d98079101101de02390c90e3601da03cc1d31ac901de29a8f450f11011e02380790eb1011e03b8541008e075c0e687bc808f01dc042853b00f2078c03b808d010e022c3c48047191e32548968c8d1932149c649854721d5011e03c804716b502162a0807680f3011c04680c7013a01e43d087a30f3e430c75d4079813a031c03c80b1102602143ed40b180f21d84058809d00ee1df42508089011a42b40cb86310c6a3c5c34a90b708f502760638047013a033409387a1093a1e72093c4a109561fca066c077013a126423084f90976031c03b8089011a42fc8688689020e1b7c35183ef08fe1dda04ec077018e0224046809d096a118427c84bb21821b8423d8776813b3a3c023874d013a1daa058c793019a049c0638089102602340588c37100902c603b80cd024e02c4063881309421b7c39685410aaa2082093c011018e01e4044808b024e1f6c40a82d10d0a3c4c8f187b4824f02c4096812710121284044855514a504b6044808d218630da093c0790fb102c606380470f4202c4044808d186e1e7a066c0c7008e022404680cd0f4e1e8461080b18dc21a2c05840cd80f2031c044808d010e033440d87e3032e05641fb8810819b021425380c700ee01e4044808d0fb6308436f872d0aaa15043ef40c7808e1d340668077024e031c096882921a643b2096c0c30ef9031e0938089010e04b406180c7009504b60668089010e031c3fe4127810a049a066c0cd008e049c09680b10f3e1a2c481412d8112022c85686310d020b42093c0790ec1033603b804700f2022404380cd0f321f7485f86890c6a1ffc3ea90ed020e12b40ad40cd8112022c16886851e260334008877c819b1e148f187b9044a01dc2a380748163011c03c808901160b443cc4077808e1e9403c87e100ee209c042ce8f215901de008882b008e1e94044808b095a3182023c0471792197a023c047010a1f3c03b80790fc2021c008882b22be1f0a042c047101e011c85f86850d861a0404287fb095228a439587ef0aaa150c4154085808e01dc0a68b2b17c101de023882700ee206486180891fb2203a03bc4b3008e053403b87cf1656209c044808b094a42cc2aa91f1105501de0238089011635940e687c2808f01e404280cd00ee011c044808b01620b4417186830d220c343a982690eb102c6044808b01621f42066c0470f8e02240458d65039a1eb2058d1d90f8902a61eb80e70a8e0fb203bd1550b42176c054804700ee02c404580891b7a153c044808b0a0a14243c48bf31b72149c3e98db08163477c2d085851e3606442448c7480ef02a403b91548153011c2c280a90162057c0b085ca81633c6c0238089011a022c6dd8261038102a678d85a1010e02340458ca518f6161463a82610312200c1ac40a78972439a023c047014e2ebc11f808901163182053c089011a150440a90bf0d122ebc36f90a70ff1028e3458664810b3214043808b0eb242fc3438661046600443c2407980f202140518079010a02a4053800108861d6416a85851b221d3436e8776815301e4042800108c21daa053c00108c2029c05480110ff102a6044808b03ae3592053c0cd01461d3204ec089010e1ffa042c0850f9e01e4043808b217e1a1c33082330161021603c85d30ff6021434490be810b02143d28089010e18d43ff4085815201e49248571014e0b7425b82d7010a1d94868809d020e202c0b580d48163004441540a98f861f3c03c89071056073c044808b1ac9029e85f86851e261d243e791ab0f8501e603c877d01121ddc3b890c31fb101e603c80b10a8e045c2c280010b7a16e414b8089010e02a40538127025a31cc2be848f0a9904b683582ac824f021c0458ca2814f0acc05340a9852e0224043808b0152)))) (q (q (q (ReplayFast.packedGroup 6 0x16242358b82833716142c4846a832716142c4806d08d62d22036c5850b1201b41f38728831316142c4806c830f09bc52541778b0e171c0d88176830306141e8813f0d5105ee5a0838316e905de5bf81e282d30ef46da415b8b0e16142c48e730812074c1de8b1482ab161c2c28181005e23fa09fc6a5027d04a639a802f104504362e08b92815f16f470e401785c608f2006c017024e02bc011800d010a0554086804b111224ac57b81970b1e42c4502410d810a008c0578155024e005c094810d121a254448b85f311e10436393810d1e422cb20aac1270211005e29a8017025302c438d866f024e052a00bc127015e042400b8a4b14c609bc7984017824e02bc29e8017025205ec814414b82f609f2093c127004600342ed85d906ca09843c38023015e049c0178085001a176c1b282610aba29542d987230dda1c6c33785d918e212ec11f84b3077a0d742758644824f0034057814b02aa176c17d8da50c9212cc2eb812703ea03520aac00d0bb60b7432480b10e361a0c011927b11cd052e057823f02aa02bc042800d0bb202c439186ed047e280404284bb0f2e114c275412988aa350a05bc14b016102be061800d0bb6134c6d285d909aa07843c380c10635022e40f8a1d034e20ca006c1290116003406185a90b4e173405b80af08aa112406388bd093a056c6a684491416295c2ac920c82b704a404580af089202dc00685a90ade0a240848937098e295a057c129001a162c2b7815b051202bc020415b816e04a4045858b09520a6c85741298b4201ca05bc0110019022e0068011001a030c2d085a90b4e022c46d8aed149e2be456289aa81170034061858b0ade02dc2da871b0e3a19bc0948aeb04fa022c91f41298b1602dc2da871b001a169c2b78109025212dc1ae8017140210d40918a02816f00342b780b7021212dc1ae8129101a27f2094c00d021212dc2b7835d1402030c2c585cd06f6453406340b78b520034061856f1d82292c665920d01170714500802b06ba0102006c0b7001a008c04585a9111200bc0428a4b0aee04a2045c5a9001a00bc05b823f0116021401183f10b523aa452b8a8d02ee40a2045c23f016e00342d4802f02b6162c0b485b50e3619bc3608085011605dc13e408b972e022a0bbc1c5008216a42bb854f042a162c2da871b0ade46fc16c88331f961bba0b4c5a900464744011856f0cde1b04208810d010a2a5c48b84b306ba0fd413e415b810a0fcc2d480230b1615dc2da871b0d821b6c208815b02ee0fcc0b44177951a12f478641698b5215dc2a683ad08ee3aec25f8a5682b7008c5318a9b0253153c10a8832801b0034042c07902b500362d0823f001a2be42d08b15165e0214094874114421812094c5a112a62c5459785a90b4e15bc59591bf164a12f459289c514d620b446d8745002e06f41f18192801b04a42d089ab136602dc2d085a711b613f400641298b42169c46d80f58aaa2e4a05bc5a1157e16a405b802f0a860ef205bc5a11ce616a405b81690b4e236c0de80b9058203d42868db4816f168455f80b70a862cba05bc04b0b422c3c1f885a914ce169c46d8ac5137d02267058089044e32a2011c0b7004604a205bc25b016e06e20afcb9f023104a612d80f58046056a03cc1770a86008c008858701ea40848658129043a0f5c90f83ed06b201e477c40f5830e1504011815f038a150c00880f5031209f433a86ed03362a9c38891411e85066e13e86750dda066c4ad8add09e2112c58d419ba4ba08547ba41898a6a057c0e29258830f1504011815f0a36071429a801104fa19b433b86810e4a061c8bd8a9d166a4364935417782be146c11b854e82db1364769415f8a82057a011c54323b605b415e802300e505b62a082c4804705b42d7802302e301040e2816082df2ebc0ad416d85e6056a0b5c2a90555025e54189df0aae025c54289ed130d025e29d8a8702da004454187d7130e05ac4ef809717862a2204bd15922e6078417c809682d714ec0b58a8682db14d4541816f0a762a1c058871b0cde05b413e416f8a6a2a0c017853b150d05ae406816a82db074c4c3416b8a6a2a0a0b4c44514b505867f380b082bf0084039415b82b615048659021033601ca0adc15b0022057c35689e12042432c09490f904c2419c0d7415f82b6432c19a90210a02147c3b28fe3222e0eea0add0cb204214040ad851f03663c3c094415b80220c420acd2b5255e147a0aacfc30163055405880110b6616447de8b170abe26d20aac0f1016316dc0aa91d30b66162c05841558b6e3ef456a415183c60102030c4510e25011e0238060829f011c8164149808e184a031c04700c5051e023860e828b011c59c4143808e17a200ac047002904fe0238614826f011c306412d9b8a370c1bf8bde824f0b6425991bf1ada15c46f285d88147028c166408f87b64552029c5a100a6161437f4053825a1734063850b024e0afc1bd915511d6014c049808f2272090209ad27722a904b67708f1b22aa064426441278b7a000206bc001221103362308000818f232c04580c7002e151c03940c78a861504564408b8b5e022c06380cd0a6a2b1c2c7812703423d1438c867905e628ec0f880d70515049e0638535158e163c2d789f10b66085c0d040cd8116150c063c0c7016f02dc08c40c7851a231205bc2f303c5022e05b808b002d) (ReplayFast.packedGroup 6 0x1140e686830cf21a5c0454087807e01a443682e51c9204aa01fc069000a29b44eb803f143501a60028069039624345368387007e4312034cbaf008f00ac0028e57001a021c034822500ca1c9434b87190cf23b1c38d866f10fe1e04411889117f609f48fc9239049a08240234069801a021c2c680650e3619bc034814d0e4a1a5c38c8ec710fe1e0441188af10da22445fd827d061a3d546ad8179045e09ac13283d50792053a043c00d11b101a68bc827e80cb4314698403f889e295a01eca6d01ca332a015c25b051a0014015803d0082071401f84570093332c531403f80820714011828d007e40a4536403f9b4e010201ec28d007a008c46c403d80560a342d782c51c6e2ebc2d7800506a611c4740803d082500ae015800b249100ae00582d5051a008c00285d30b963644015800f038a01242c6803f0be224aa01fc00b05aa172c01581c50ba60a34002803f00a7332c525404992aa2bec01fc455015500f600582d7148646fc007c049111a00f400780010886230c095803f118a014c0e986fd0eba1ba47a1403d8016003c0008065007a001423088ab025622dc51486c70cee46ac924886a80bb017489f40658a8e003a024c00f01960124032886b03ae455c0954065807a003c053800f007a321446184a5115601241a3806903a60662024c8c5007f1504007c03d00e6003c465812702de231401f800f018e01cc2c785b30e361bd45a5403f807a003c4658073024e2ebc01f8025101a285201fc03f007a003c4658073024e2ebc0b78065152e297c5098b230162456438d872505ba19bc34186971e7900fe01f8049007a003c4658073024e2ebc012919d1995012601e800f119601cc0938baf018e05bc01f8195024500fe01e800f119601cc09380650b262ebc203816f029a2a5c5098ccb05be3ebc91181d51e922814076803e801f01cc01e85cd001e021c4988a5f00922c8c3ab89b6809301cc0438065001e00f42e6893114be2a5c172855d042a01241664087801601cc007803d005e0a24070880d00e5003e03980b10e4a1a5c38c8ec70e361a0c032803d029a021c07d89e30f962b2c7ea924f23da05e412880e307aa49ac09b852b0c56003c09e92ba81f701cc0588087007a1734498923d0e3619bc0328a13152e46ac04e827c810f002c0438bad0079021e03c807301621c6c341866f007a021c935821521aa354a043c00b007a01cc0328a9711120a243728a9480db3ef439286970e323b1c38d8683257636ac56591ed1faa493c0bf825701c60f54295406580e6008c03288ca80d31554777405d8cda3b1c3d48bfa807b01a401e808700da01a401e80870256017444688430a8e14ec03a88c7229613f435a815701fd03a61a28004813b1c9434b871b0d0639947ea8d1f24d501a601e801102e201a202fc71b0cde052a01ec05f00ba00f454a8a9901d22a5c03480b10e3619bc04e827c81d302142a188cb004200140e2845724e100f60748b2101f624fc09488cb010a01a405891930e360b743378683007904a60748b210252001407d81390b6a113c580413981d20e1c49f4129927e0dec2a180c700d20e1c05840e98252071413e866f0d2203a413e866f0d2219dc392866d1d8e02c40348085119649c473284e923d904a6020812904fa19bc34880e9928a065c51a867111960b7416f80e90bb504a60208153128a04a404288ca8253065c1b78b0681d316a4530405d80ba01cc02081c500463fa446540e19786259a034c1090396297a02ec00100be118402e8005088603844998adf0a8201a41a28b0281c3000402f805d0886038442185410d6e23140eb807481c3000402f84611155032e465805300db1504462405f918604ac2a0850d11890176000846308ca22dc461853920a622aa024c2ed0d0a1a2c38e867d0e86431402e8b02807b086c502400b801603a41d48083001715bc02f85db0aea017c02483e7007a01b42b7907d031e0aec005405f807a01241f483db0ae2064418d854e801701241f3803d07b6017c2e385850b1241f4005818f062e03845c28b53019611ac5c340cb8b1208fc2c385850862032c09c816881c3161c2c2812880db01242b8853d1b35017e1ca804980da012402f8b48809300f409f804900be41445c5405f807a13d459f4049807a16142c4804900be2de2024c5890b0e16140028cef001a00f409f80e107c217142b98ee909ea012209fc0050b0e16241a9813f007a161402fc4f508cd00f62c38589032600f4002819b00be0d4c09fc32b07060e045c4405f80be066c01e819300da03862c3858906a62e2c7fd8aff16dd017e0cd803d000a161c2c48b7906a605ea01ec5850b1211ac1f381930b0e15bc2c28589072a04fc2ee803d02d214f41ce8e7302b6051c02f8b7516e62ddc5be8347085a173c574405f80be0384106814916da2dac5b4824f0301052689681771a422d7c5ae818116c1051e5bd8b65041a2dc48968176807b2e3c1ca8b8d07a204fc5c3818516f2093c0c980e106f6017c5c8853d0292068c293803d16de051c89681770d7104fe2b7839507ce0dec0d0819300be06942ec8189171e2de45c68b9107aa0384128815516b210dc0c1813f20c505562e28573053243ec2498154834b06840c981a307ce16142c4839d1ce6056c5ba820d16be3dfc5b541a3873a2e2a0d0c06d0b0a)) (q (ReplayFast.packedGroup 6 0x57c014809f00ae0772006c017001e004c01c8031098200942c6800d1af200ec13340398042038c00a403180420894012881d153636ac7f481a900d9004e0108017004a003400a8013166e163c7a280e30e361c8c59892230db61bb408388ff001e127c006802500262cdc2c780150ac2001401884b915f6114c7864031801a0094418800f0042005401c803115f500e600a802105b20fcc0214017804a003400a80210026038c00b8b371662446c2c78f450e3619bc13e81c5162e11346d0821e802f163400a802101c6009400b8a9b0072222c01dc4a503b100e6261888a802f005425980170e3602c47dc809c802f005401082d90cde1a0c00b4021804600840068025007a00ec01180130072009401f804105da392412d8a9e808300ec1da8038807f008c01080ef1fd100ee0118021001a004c01c8025144614bc50f40238b5e00540068930804300542d7800d126200842d780130a91008600a85af001a24c4058871b0cde0f9c32284a505361bba006c015002616bc011800d007e008402085a90972021432485d90a920704688873b015600ea020c0210b5200fc00a800d0972004c2d7801d022a021432485d90a921cec11183330381008600680210046005425c8013048a1cec0838f3b008100fe00a8baf0019005601f8079002901060588b0d0b6500fe0b8803f0092008c0e58013004a28c452b890d14d2298c7a287230e4a1bb434b830e807f01240068015004a12d4029803f08be01041a7802880a703c4024c02502e201240e58a56809300940b880131f4e012402081c500be1124029405f808207140129029030e35ea024c1710166005401285d30082071402f844d0091017e012817100be0192059c171004a072c518890d14da0e1c04ec013004a3d14534401582a200e400a81cd0a8605840104015802201040e28013010a45ec38d866f0506219c0e28013010a45ec38d866f0506041c2d7818b231e437a009c0130a6a009429e803e802716ac00a80130a6a157484a80e3013a02dc0204013802609dc059855d044614f483540b785a64a7a059c0b10e3619bc2ae80b3212a0f5c29e83ed01ce43541234013802616ac00ac53d1321004e00a85050b5601142ae80b301c6425402380410252004c20240b3846e0b64020409d81c6048c11b8040802b14d4012809d047e0ef405b8015154202ca00ac5050b5601141f780b10e361b0433787190a6a148401c8025018616342618ae3100e104420789dd0bda042c7f4833d03560052061c00d0a6a0094360866f0a4200e44178afb162e104420789dd0b22042c13e833d0c9a071c00ac4ff002902de29a80b1013a08fc01283bd0e461bb42ae821509d602ce012800d01621c6c341866f0b5e2cc413e926b02ea2a6a04ec5050b5601141f780b10e361b6c0128bb9001e316c84a80fd075a23fc23b4097974a05b406a40398b5e03e2017cd8f001d00960128039005e038c08440398166025c058871d0071025e012804105b203fa012c27b004900ae0d7800e804b04240158da5004900ae04b880d016e00ac058809d02f50096015817b0dea00342d48649027a00941fd81c101562fcc2a784fb0a120cdc19c8162812f00ac058817b018610d404b809d8cde142c13e91e3013a37840bc861d004a289a061c0c3027905e66f081790ddd025e04b817a8057142c015417b8a161c6c058802b80560f9c01740978aaa142c4068721012e009430e89e8816f00bc40680b713c900c625c81410062317c2f3819e82f312a4503417788ca00020bac1c5023201ca0b7c447000905a616b804682cb16f40a7415b82ca00120acce831cfe11d46e141578a3201120aac39d2005054e18d8f1a829f0a0468b82b511da3d941be824a8017002c198414b8016137a0a4c00b06b90166005805881b7002c06d414780160a7209fc00b02f904f6005833e8273002c0f2413780161bfa094c00b204d049e00581ea8247002c6c840ff801646fa07dc00b062503ce0058dc081c7002c14440e180160aba065c00b0c8d031e0058c748157002c15640a780164982045c00b0651021e0058ef680d3002c0da40478016172a022c00b0b05010e9078ecc807738e42a780f30592070a010c02b0076008444f802b0a6a140401d8cf70b5e0044002846702b20b145d5403b805600ec2808021008645fc95940438a3a3d446c78692807701e4015c005007e00ec0158fbd0e361bd402283dd22c500ee01f8555007e00bc061800f000a0d0c24f856680570a8401f85b70e3a00ac01ccdad001d00ae005802b007e042401782ff0b5e0b1c02284b709ca0a842db80430e3619bc023917d16a239e401c8269051221ca01ccd83029a00ec70d8f0118460a1c01c827e807705340e2803b18464614657887305b23c8a023c00b005e042421a828913b5011601f80050056011c76791cd0089011e005803f02120a2401740458b62155438d86f50686427428b403f805622440058005008a00fc52b844f18261c6c33780470512052a023ca57089e304c38d866f01de09f201fc047000a00fc022806914c6115c0778d8a80d3298c22b8d330b6a2ebc39286970e461bb453184571c1e2432022c047039601145d7886c808b001479b90290b2616d439286970e361a0c50e403f800a01a401f8087144605d42c980652052357438d87190e4a) (ReplayFast.packedGroup 6 0x26b202bc05700c902ee70f8e1d010a2ff2047c015017600b600a80010b7a00b489e808f1d1a0054000802d083637e2047c08f002a00b416a854104420db2047c029002a00b4000807d082a44f40668443001a15040f185b906320b7401c80c70fd202247bb808e805b00540008463031a005400085bd23b602f400a80010b7a476c066802d005e00343538541006e011471140bda06e0052016c0150a7644f4383802d0406005400085bd0a82476c0f181fc805b005400085bd0a7644f4383854123b6078c016820103f9015e02b8158808b011437d88d2808b131402240af815e02f461980771d3502f60398085186902be74c8c3100f23a5a050cc231cf201e403b8e771ea639d204dcc231c36083c72c408f92ca25c4311896880b702ec00a4057922602140574051802a14ec1bb4045898222e2011c0150a8e00542a08022806738b471780791f623012011c02309320a6c1144023804601541fe857d011e014a011c0151b3a339420b80510f2a00cc19284b9004612d42e48045013614ec6ec812b002a000408140558846109c8cd8051016e07dc2e480f680a3179c02a8051084d01562f3805500b60282028c05700a20282011c01506ae367409985a500460a542df40b78a82005204fc0b7002a12d40f484610a7615043a587951b3a15e42c080130596032c06b805504762b0c04f8360816f005423090f10da215f4009808f811e153204ac20b09d5024604880948167155405940b598563a040428e88816700c464340b1819e3cba04fcc77013d02be7458dc508ea3a1a055c0171a4902a68b484228047022c3684021893613040108fb30ad2008a053c16f0de1025604a8060813f13e41f28066813b2f446c480791b0d010e01a875a802f2edc0428d268023027c04e80a70086027c04e8011002e00041e281e322f2005c1a98031015d029e0bb8016813f12dc0b4409d819a005204bc01300a61092047c3d71b19021e30480791a2d00161b18004810b0dfc002407987020012038c071000901de1c1800480e70df4002406d86d20012034c44b0009019e23984e2801f124c0074065892a003a030c497001d017e259800e80a712c400740498b2e1662022c51d1049010e08b801480771504021400b8726002a01cc70304c6036a01ac50b0ea9008623c86e10d164aea00cc8bd12ca06b44d8400d802a00ec324800d1f363c6c8aa801900cd003601c8021007619240e080150a8e00a41b985a10bb215040f18005001a00940548fbb026e00d41dc848d027e059c3f4916902c900e60068baf002a439c16c85470a82009409a80e71e3602841b68b9f220e1b4a010c03b002a15040068029004a008401c804b175e26f432286730df2233487a88ce8073008400a8541001a00e48738baf093222bc243812a807300542a080372511008600a8547000a00e4228800d00420b6405e800f07e6198a01cc025002a15042a3800d00420b6405e800f080e08fc0028413131218142238cc680430094203823f002a151c002854100520124030845100420a143778f1f0e1a1b2c087810b0d8601144b58a1f0f9a282c0e38038808b042c08781c9039a270c3dd89b10073166c1f883691e6610fc78481db06763bc40a14021804a101c03b400d8076003432485a9174e17640e082db008e120c09b400d8052369402f85db007631441b3805f0bb2369401d8053006a00942ed8c5111d601940068c810042152c1518044806b15f41db40218076017c2ec800d0242014c0238065046e369401285db18a223ac00286490e1e039c01c8c5f00f20894640916d0a96029c0228919052200d43f4812d1d0a2fac3c58e5b04a20372006c053008e019411b805f0bb6369401d8c510bb2009401c800d0a9a34440228291054607f2006c053008e019411b803b1b4a009402f85d90bb6314447586490e1e00e403c80290afa15fc2a582a5092e006c84481df027e3674075800501ce0a1401282b700d22afc00684670042393461c8cbb016a3652034c5bd029e04aa032c03b00a63694012805f0bb2176c62888eb08e60014324870f01ce00e403c80290a9e09042a885530afa0714890815501b206dc2148ce300d21522029c03b00be176468485c90c92176c6d280790052009403284730d7e014c2408c5318a2039c1b3800506a6091c0e291210a922e7c09c8ce300d301a44a8846f18d101a61a9800500d216f414082530a5a211c3aa810080d30024096806f17d6396c3a8820d10c5019601d864900be17642ed81911b4a00942b6405f8b5200ea029c5a90bae192404b4049937a1812021c5470f2900ee00a8025008600ec4cf4043802a168401d8025011e3c6c17b91528083046c6688d24807f01a400f403d8a8e005201dc0150b42175c2ec85db09b200ec2a7854d02a609842418d1105fa021c055403b802a16842ec84d90bb6175c2be803b02a6031c08b82fc807700542d085db0a8e00947d6803b026a021c17e403b802a15040f185a11f5a15442a380050bb600ec014802518a604d405482fd01f61fa4044896512d225b4277896a807700a40de4039a0d6019a010c00506a600846b58e151c062ffc3848dd280630d0c00240298a760052012c1e90029008e39e85d4801b00343e04021801a33ba00bc00d14b90056006807280270fec007400d80460054010800d0232))) (q (q (ReplayFast.packedGroup 6 0x141c00f88bb0e7e0ce407480551151007e1d68595003e009424c84ad0292211a012c04900ea22bc02180a6803f1cfc19c80550069006e00d8215016e02a40b9925c803704ac01e80b7003e006c06d401f81260854171925d0c0e028c10c88cd01c6027c8bc401d97ee149c600401b821a02ca000c08d000100461498000801f032c000400981e20016016800080072f946eb80771ba5000600680050006002407c810f016e00a400d8001001e0094055811b0586038c01b80108003002400180f900520ddc1ba8705003a0384000400f82560014004800301f200a400d80f1003e3024012802f225a0a9c09384f509ee0f9402b81291b1a153c2be800e805f0014004800301f200a400d80b7021e1fa416981e306ea038c0378272804b0024002800301f2043c02d401f80060024002810f01f200a400d801f01c609cc00e81c300de00a46cd401d8012000c07c8029003a0dda00fc0b7000a078c004800301f200a400d810f006e0d4c0084001800a03c40688001003d00260148008803f03cc158401d800a034c000806a801300f4004815b0255006e00280830102030405f801d0036080409880e70561002605b803d11aa22ec46c88cd00da130c095800906ce3a2a004c00308d2001407886a7016241640098053005e04fc01f8c2723660022002c00511fa00a405b813318762e7c0fe400780be0522002c029000a007c066812b01aa01740f885cd000e14ca00fc12b003e000c0a0803900760094458403b8006050443c4039807222f443d80258096009401d4039800a00e4124803a8073000c1f88443016e3ab443f4005800a012c01c805101b204ac43e8025119d0146095805110f900e60258039007604aa02ec0d701aa042405c403b809600ec028c00d11ba02e43818b95000e026a01dc00d110900e626180a9117a04ac43d802583e20b940128008803f04ac002804b016e3bec01c82d3001a0014835921f06ea037400f4039800a012c77d87e8804b1c0c5ca809a800b00a400180f906ce000c05e8039000a334c139803b01f202b473b819d03e23342002c003196e000c05e8039023600ec691802519e203e47b083771a4e33240558bb701be0eac27a87751a563da421b80a9117a21ec493800500c500ee0018125004a000c05e80390076046c07c8cc900962edc69380ab09ea1dd46958cf1190610dc1e883ab015221ec0a28926809732dc001403b916a334c17281028073000c65b812b029a009401c8007004a023c00180f9184639d40428e77208603dc0a54039800613d4012808f01f213945f18039000e308c6c18e7b1a4639dc6f4807101da10dc04c870a8073000c07c811c800700f4044802906ce032401d818d1baa04ac04e8115000610c401c4003831a04ac001802906ce3974613820f016e08c201dc02906ce02dc7d883e507d601cc05284f88073012c0548003018e15e40148367019202dc7d883e507d6078c0399279014a00e44bc896500ba26c2001c0c9007a000a00fc009022201bc08040039f6200a400180fd06ce01cc05b80c701120fac2bc83e5014a0d4c3ca801f011e1fa401d400380a2032463580b7007a00a40018207230a354c3ba807280a3032402881fa80e701cc05a404b8096014607780c6809702dc01e80fd00f6030c09580c7011215e4078804b04d2289c071816b011e0404878807d0141012e01e80c70aee03f403d8b3702561d9402891e30ce6194c0e98e5f0096084a03dc07b020a034c060812b016e00f402880c701e2080c5ca8795003a01fc0398fd6820b01ec10280c981e2031a03dcfb102561fa403780b7007a0412037c00900f601bc29391ae81133ec406480b70052031c2bc80f106ce01cc77d805b0f2a008c2f381e703f900e605480fd0fd244b401c81fb011202844e982e514210326014803d1f620d9c05a80c701e2045407e8efb20d6016c90f8daf004604bc06e80c912fd04569488b951fad01ce0398c2700ee39f2039c07300f23092046c115023202340428116806702dc0f1800d008a00dc019411980e601dc60e41159836399c03c8e6880770454050401580760052046c08d0029000600083a0822f0e1400a4115800223da087c6af0029042e00088f882131e6c00a406b80d60052081c0011075040600083b0800f000400340ff80020fd207ecee1002903ee00082da81f3119400a40f78b720052078c5a5002903be2d1801481d7000444440e780020c0a06ec0010609036e000889081b3000444740d78002225a06ac001112503360008874819716f400a40c78b7e0052061c001154902f623080148177006447440a98002222a047c00105fd01d601180130152025a032c9b103ae2592025c0791cb900c600a8541166200c44e080150a822cc439f853b16650106460806911a500be957916f005d00b600082be8033005400c804b0ef6151c00a8541115e452c03a4019800222a444484e5032e00f4034811b08d233e4006836f1169005e1718ab8801734fc000c015000216f401e800a8023049405d400b802a00042a0853b23b6023c7d881e3063200443f487d30376002c01b80ba8023005418c82dd1f62023c8ed853b0a82199c01683670032004408d80170081006600a86670002110c016823f00320194311804b137a1adc4774065801a199c47a80150002110c01680e50d6e) (ReplayFast.packedGroup 4 0x1601181488007003c011800108462f8c2128013000a06347cc8003022602dc014801b07b6019c7f680cf0f2a0804095884d010e22f4012801d180d000e07880588003003c01180130022000402380fb000613e400ac0311172036400b884480071a9c1ed8067018a027a000c00501e216040a383ff001e004c5d7801b1fda00041ed80668003003c05b81e300520634067819106c2080400a8001015e000c07f82e301c9000e0c6800302560c2c0ad80da8037008c00984f90065004e00280530026003c00f80970042018400d8be88043014c009800f0bce108c04880f1064e09e40ab8074803f014c009800f0bce007c04b401b82ba011a008c00f09ca008c12e80110036004c04b85e719d6007e015804702ba37d200dc4e50d4e126c0958045188a39c410780948023008c2728069008204ac05482e31c9221a400880210276052442040118152025c0838baf02162732004c0050a42006c00f803d016e3ec40f18373025600dc004801d180207b403682110ca23c4445d400983c60024007807700f2389415a8011225a022c2a8811f00ea0d4a012c04d00c9007e01e801b001e148405b8fb1006e078c601801f06e638aa00fc00f0a42149c03680851c0e389c89692791c32325c434401b807a04ac05b800f0036153c2a8857d09f6)) (q (ReplayFast.packedGroup 2 0x2e09580b7000a000c1718009009e09a44364005816e036c001c0010aca03ac0018595001200140e981d0800b00042b28003001216542e680bb0aaa00148348007093e002c2fa4005800203ac004859503a1000e2b280f5000200344d64001801a00f40098011001e008c000842500060014013809f0029) (q (ReplayFast.packedGroup 1 0x38c01e8001119a08fc4578d39000e13040218f268013002400680b700062362004c001029a006453a80090b2a1cf4936400b8006002c00680b711b1) (ReplayFast.packedGroup 0 0xf405b8029053e001405b800d0012002c001884711b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28622 : (runProg 6 (evenMask 217) (s28622,get4 s28622 0) p28622).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h12 h26 h28 h29 h30 h38 h64 h76 h80 h84 h90 h93 h102 h104 h107 h116 h117 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s28622 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4592 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z966 u84 84),Z5271,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2126 121),Z6799,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3359,(R Z7491 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4808 u12 12) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z5610,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨Z2322,(R Z6933 u80 80),Z2322,Z2322⟩,⟨Z3589,(R Z7744 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z430 65),Z4931,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1602 u93 93),(R Z5789 u107 107),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7091,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3818⟩,⟨⟨(R u7 Z722 7),(R Z5100 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1827,(R Z6542 u28 28),Z1827,Z1827⟩,⟨(R u121 Z2963 121),(R Z7245 u88 88),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4025 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4651,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1062 117),Z5301,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2180,(R (R Z6838 u88 88) u119 119),Z2180,Z2180⟩,⟨Z3425,(R Z7527 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z294,(R (R Z4843 u12 12) u76 76),Z294,Z294⟩,⟨Z1377,Z5642,Z1377,Z1377⟩,⟨(R u62 Z2358 62),Z6967,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3647,(R Z7793 u119 119),Z3647,Z3647⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4996,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u1 Z1666 1),Z5821,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,(R Z7125 u88 88),Z2613,Z2613⟩,Z3862⟩,⟨⟨(R Z783 u12 12),(R Z5136 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u116 Z1858 116),(R Z6720 u88 88),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u121 Z3045 121),(R Z7293 u80 80),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4091⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4742 u12 12) u76 76) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1125 u88 88) u118 118),Z5449,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2214,Z6866,Z2214,Z2214⟩,⟨Z3473,(R Z7591 u28 28),Z3473,Z3473⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4875 u12 12) u76 76) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5679 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2404,Z7037,Z2404,Z2404⟩,Z3708⟩,⟨⟨Z632,Z5030,Z632,Z632⟩,⟨(R u38 Z1723 38),(R Z5986 u88 88),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7159,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3885⟩,⟨⟨(R u65 Z856 65),(R Z5177 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u38 Z1933 38),Z6744,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u62 Z3191 62),(R Z7349 u88 88),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1169 71),Z5486,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2280,Z6897,Z2280,Z2280⟩,⟨Z3531,(R (R (R Z7696 u28 28) u88 88) u119 119),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z340 7),(R Z4904 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u29 Z1555 29),(R Z5754 u107 107),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2452 u107 107),Z7059,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3741⟩,⟨⟨Z687,(R Z5061 u84 84),Z687,Z687⟩,⟨Z1767,Z6374,Z1767,Z1767⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7195 u80 80),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,(R (R Z3999 u12 12) u76 76)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5238 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),Z6772,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3317,(R Z7427 u80 80),Z3317,Z3317⟩,Z4463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4599 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z971,(R Z5278 u107 107),Z971,Z971⟩,⟨Z2140,(R Z6807 u88 88),Z2140,Z2140⟩,⟨Z3378,(R Z7501 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4828 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1361,Z5616,Z1361,Z1361⟩,⟨Z2332,(R Z6939 u80 80),Z2332,Z2332⟩,⟨Z3595,(R Z7750 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u26 Z446 26),Z4956,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1606,(R Z5795 u107 107),Z1606,Z1606⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7098,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3825⟩,⟨⟨(R u71 Z745 71),(R (R Z5118 u84 84) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1843 u40 40) u52 52),Z6602,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7253 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4031 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4671,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1079,Z5312,Z1079,Z1079⟩,⟨Z2187,(R Z6842 u28 28),Z2187,Z2187⟩,⟨Z3441,Z7543,Z3441,Z3441⟩⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4859 u12 12) u76 76) u107 107),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1384,(R Z5663 u107 107),Z1384,Z1384⟩,⟨(R u62 (R u38 Z2365 38) 62),(R (R Z6982 u28 28) u88 88),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3653,Z7812,Z3653,Z3653⟩⟩,⟨⟨(R Z518 u12 12),Z5014,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u65 Z1694 65),Z5831,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2637 u52 52),(R Z7133 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3868⟩,⟨⟨(R u1 Z817 1),(R Z5151 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 (R u104 Z1863 104) 116),Z6727,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R u121 Z3057 121),(R Z7300 u80 80),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4746 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1129,Z5466,Z1129,Z1129⟩,⟨Z2245,Z6884,Z2245,Z2245⟩,⟨Z3501,Z7601,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4881 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5685,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2425,(R Z7043 u28 28),Z2425,Z2425⟩,Z3716⟩,⟨⟨(R Z650 u93 93),Z5036,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1740,Z6014,Z1740,Z1740⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7173 u80 80),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,(R Z3939 u107 107)⟩,⟨⟨(R u26 Z869 26),(R Z5185 u84 84),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1977,(R Z6749 u80 80),Z1977,Z1977⟩,⟨(R u126 Z3209 126),Z7366,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4218 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4775 u12 12) u76 76) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1193,Z5494,Z1193,Z1193⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6907 u28 28),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3547,(R Z7708 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4911 u84 84),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1563,(R Z5760 u107 107),Z1563,Z1563⟩,⟨Z2461,Z7064,Z2461,Z2461⟩,Z3759⟩,⟨⟨(R Z700 u80 80),(R Z5066 u84 84),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1773,Z6414,Z1773,Z1773⟩,⟨(R u57 Z2940 57),(R Z7205 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4010 u12 12) u76 76)⟩,⟨⟨(R Z915 u90 90),Z5242,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u120 (R u104 Z2075 104) 120),(R (R Z6782 u80 80) u88 88),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z3323,(R (R Z7444 u28 28) u80 80),Z3323,Z3323⟩,(R Z4478 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4619 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5284 u107 107),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z2159 u58 58),Z6814,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3386,(R (R Z7512 u28 28) u88 88),Z3386,Z3386⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4832 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1368,(R Z5623 u107 107),Z1368,Z1368⟩,⟨(R Z2342 u125 125),(R Z6949 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3615,(R Z7756 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R Z462 u12 12),Z4964,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5801 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2582 u52 52) u58 58),Z7104,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3837⟩,⟨⟨(R u71 Z751 71),(R Z5122 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1848,(R Z6698 u119 119),Z1848,Z1848⟩,⟨(R u57 Z3021 57),Z7262,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4046 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4692,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1092,Z5437,Z1092,Z1092⟩,⟨Z2198,Z6848,Z2198,Z2198⟩,⟨Z3451,(R Z7563 u119 119),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4863 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1388,Z5667,Z1388,Z1388⟩,⟨(R u126 Z2380 126),(R Z6993 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3661,(R Z7829 u119 119),Z3661,Z3661⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5020,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u65 Z1701 65),Z5842,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2649 116),Z7141,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3876⟩,⟨⟨(R u65 Z840 65),(R (R Z5159 u84 84) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u38 Z1876 38),(R Z6733 u80 80),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7320,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1139 7),Z5472,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2253,Z6888,Z2253,Z2253⟩,⟨Z3509,Z7627,Z3509,Z3509⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4887 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5691,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2431,Z7047,Z2431,Z2431⟩,Z3726⟩,⟨⟨Z654,Z5042,Z654,Z654⟩,⟨Z1758,Z6142,Z1758,Z1758⟩,⟨(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125),Z7179,(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125)⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩,⟨⟨(R u26 Z878 26),Z5212,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R u7 Z1995 7),(R Z6754 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7401 u28 28) u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4251⟩⟩,⟨⟨⟨Z160,(R (R Z4782 u12 12) u76 76),Z160,Z160⟩,⟨(R Z1205 u56 56),Z5508,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2294 u76 76),Z6919,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3566,(R Z7727 u88 88),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z398 1),(R Z4915 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1585,Z5769,Z1585,Z1585⟩,⟨(R (R Z2480 u40 40) u64 64),(R (R Z7072 u28 28) u80 80),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3774⟩,⟨⟨Z705,(R Z5072 u84 84),Z705,Z705⟩,⟨(R Z1813 u107 107),Z6438,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2951 121),(R Z7216 u88 88),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R Z4015 u12 12) u76 76) u107 107)⟩,⟨⟨Z926,Z5250,Z926,Z926⟩,⟨(R u57 Z2086 57),(R Z6789 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3337,(R (R Z7450 u28 28) u80 80),Z3337,Z3337⟩,Z4510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4643,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1025 29),Z5293,(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨Z2171,(R (R Z6829 u28 28) u88 88),Z2171,Z2171⟩,⟨Z3413,(R Z7518 u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4839 u12 12) u76 76),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1373,Z5630,Z1373,Z1373⟩,⟨Z2348,(R Z6958 u119 119),Z2348,Z2348⟩,⟨Z3620,Z7772,Z3620,Z3620⟩⟩,⟨⟨(R Z488 u76 76),Z4992,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5810 u107 107),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u116 Z2589 116),(R (R Z7118 u28 28) u88 88),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3858⟩,⟨⟨Z778,(R Z5130 u84 84),Z778,Z778⟩,⟨(R u116 Z1854 116),(R Z6716 u80 80),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z3031 57),Z7274,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4071⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4736 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1108,(R Z5445 u107 107),Z1108,Z1108⟩,⟨Z2208,Z6859,Z2208,Z2208⟩,⟨Z3469,(R Z7584 u88 88),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4869 u12 12) u76 76) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1392,(R Z5673 u107 107),Z1392,Z1392⟩,⟨(R u126 Z2393 126),Z7005,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3674⟩,⟨⟨Z599,(R Z5024 u107 107),Z599,Z599⟩,⟨Z1712,Z5868,Z1712,Z1712⟩,⟨(R u116 Z2695 116),Z7149,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3880⟩,⟨⟨(R u65 Z849 65),(R Z5170 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1914 117),Z6739,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u116 Z3105 116),Z7336,(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R Z4163 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1146 7),(R Z5476 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2264 u12 12),Z6892,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3521,(R (R Z7688 u28 28) u88 88),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4893 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u126 Z1546 126),Z5700,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2443,Z7054,Z2443,Z2443⟩,Z3733⟩,⟨⟨(R Z676 u30 30),Z5050,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1762,Z6218,Z1762,Z1762⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z7189 u80 80),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,(R (R Z3983 u12 12) u76 76)⟩,⟨⟨(R u26 Z884 26),Z5217,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6761,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R Z7412 u80 80) u88 88),(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩,(R Z4435 u107 107)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4803 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u121 Z1277 121),Z5592,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2318 u61 61),Z6925,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3572,(R Z7737 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z422 65),Z4925,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1597,Z5777,Z1597,Z1597⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z7078 u80 80),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3780⟩,⟨⟨(R u7 Z714 7),(R (R Z5093 u84 84) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1817 u107 107),(R Z6518 u88 88),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2956 121),Z7224,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4020 u12 12) u76 76)⟩,⟨⟨Z940,Z5256,Z940,Z940⟩,⟨(R u57 Z2099 57),Z6794,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3352,(R Z7470 u80 80),Z3352,Z3352⟩,Z4567⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4594 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z967 u84 84),Z5272,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2128 121),Z6802,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3372,Z7493,Z3372,Z3372⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4811 u12 12) u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5611,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2323,(R (R Z6936 u28 28) u80 80),Z2323,Z2323⟩,⟨Z3591,(R Z7745 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z431 65),Z4932,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1603 u93 93),(R Z5790 u107 107),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u121 Z2542 121),Z7092,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3822⟩,⟨⟨(R u7 Z723 7),(R Z5101 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1833,(R Z6554 u28 28),Z1833,Z1833⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7248 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R (R Z4026 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4654,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1070 u93 93),Z5302,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2183,(R Z6839 u28 28),Z2183,Z2183⟩,⟨Z3427,(R Z7528 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4844 u12 12) u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1378,Z5645,Z1378,Z1378⟩,⟨(R u62 Z2360 62),(R Z6972 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3649,Z7799,Z3649,Z3649⟩⟩,⟨⟨Z512,Z4997,Z512,Z512⟩,⟨(R u1 Z1672 1),Z5823,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2626,(R Z7128 u28 28),Z2626,Z2626⟩,Z3863⟩,⟨⟨(R Z784 u12 12),(R Z5137 u84 84),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u116 Z1860 116),(R Z6721 u28 28),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z3046 121),(R Z7294 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4095⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4743 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5452,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2242,(R Z6868 u119 119),Z2242,Z2242⟩,⟨Z3489,(R Z7593 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4876 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5680,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2407,(R Z7038 u80 80),Z2407,Z2407⟩,Z3710⟩,⟨⟨(R Z646 u93 93),Z5031,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u38 Z1724 38),(R Z5990 u28 28),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7160,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3886⟩,⟨⟨Z859,(R Z5178 u84 84),Z859,Z859⟩,⟨(R (R u38 Z1945 38) u40 40),Z6745,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R Z7354 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩,(R Z4183 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4771 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1172 71),Z5488,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2282,Z6898,Z2282,Z2282⟩,⟨Z3534,(R Z7698 u88 88),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z342 7),(R Z4906 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u29 Z1557 29),(R Z5755 u107 107),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2453 u107 107),Z7060,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3750⟩,⟨⟨Z695,(R Z5063 u84 84),Z695,Z695⟩,⟨Z1768,Z6386,Z1768,Z1768⟩,⟨(R Z2850 u56 56),(R Z7199 u80 80),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R Z4001 u12 12) u76 76)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5239,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6775,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨Z3318,(R (R (R Z7434 u28 28) u80 80) u88 88),Z3318,Z3318⟩,Z4467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4602 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z973,(R Z5279 u107 107),Z973,Z973⟩,⟨Z2145,(R Z6808 u28 28),Z2145,Z2145⟩,⟨Z3382,(R Z7502 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4829 u12 12) u76 76) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1363 u25 25) u28 28),(R Z5618 u107 107),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨Z2334,(R Z6942 u80 80),Z2334,Z2334⟩,⟨Z3596,(R Z7751 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u26 Z450 26),Z4959,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1614,(R Z5796 u107 107),Z1614,Z1614⟩,⟨Z2560,Z7099,Z2560,Z2560⟩,Z3830⟩,⟨⟨(R u71 Z746 71),(R Z5119 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1844 u40 40) u52 52),Z6614,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z3018,(R Z7254 u28 28),Z3018,Z3018⟩,(R (R Z4032 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4687,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1082,Z5431,Z1082,Z1082⟩,⟨Z2188,(R Z6844 u28 28),Z2188,Z2188⟩,⟨Z3443,Z7548,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4860 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1385,Z5664,Z1385,Z1385⟩,⟨(R u62 Z2367 62),(R Z6985 u88 88),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3654,(R Z7814 u119 119),Z3654,Z3654⟩⟩,⟨⟨Z519,Z5015,Z519,Z519⟩,⟨(R u65 Z1695 65),Z5837,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2642 116),(R Z7134 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3873⟩,⟨⟨(R u1 Z821 1),(R Z5155 u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u116 Z1864 116),(R Z6730 u119 119),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u121 Z3059 121),(R Z7303 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4749 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1132 7),Z5467,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2247,Z6885,Z2247,Z2247⟩,⟨Z3503,Z7605,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4882 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u29 Z1461 29),Z5686,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2426,Z7044,Z2426,Z2426⟩,Z3718⟩,⟨⟨(R Z651 u93 93),Z5037,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1746,Z6030,Z1746,Z1746⟩,⟨(R u117 Z2764 117),Z7174,(R u117 Z2764 117),(R u117 Z2764 117)⟩,(R (R Z3974 u12 12) u76 76)⟩,⟨⟨(R u26 Z873 26),(R Z5186 u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u7 Z1990 7),Z6750,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7373,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,Z4221⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4776 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1196,Z5497,Z1196,Z1196⟩,⟨(R (R Z2291 u76 76) u107 107),Z6909,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3550,(R Z7714 u88 88),Z3550,Z3550⟩⟩,⟨⟨Z387,(R (R Z4912 u84 84) u107 107),Z387,Z387⟩,⟨(R u29 Z1564 29),Z5762,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2475 u40 40) u64 64),Z7065,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3760⟩,⟨⟨(R Z701 u80 80),(R Z5067 u84 84),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1787,Z6418,Z1787,Z1787⟩,⟨(R u57 Z2945 57),Z7207,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4011 u12 12) u76 76)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5245,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R (R Z6783 u28 28) u80 80),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3326,(R (R Z7445 u28 28) u80 80),Z3326,Z3326⟩,Z4486⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4623,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z996 u28 28) u52 52),Z5286,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z2162 u58 58),(R Z6817 u119 119),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3388,(R Z7513 u88 88),Z3388,Z3388⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4833 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1369,(R Z5624 u107 107),Z1369,Z1369⟩,⟨(R Z2344 u125 125),Z6952,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3616,(R Z7763 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z473,Z4981,Z473,Z473⟩,⟨Z1633,(R Z5802 u107 107),Z1633,Z1633⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7106 u119 119),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3840⟩,⟨⟨Z761,(R Z5125 u84 84),Z761,Z761⟩,⟨(R u104 Z1849 104),Z6713,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u57 Z3022 57),Z7265,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4047 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4702,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1101 u30 30),Z5438,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2202,Z6849,Z2202,Z2202⟩,⟨Z3454,(R Z7568 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4866 u12 12) u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1389,Z5670,Z1389,Z1389⟩,⟨(R u126 Z2384 126),(R Z6994 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3663,Z7837,Z3663,Z3663⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5021 u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u65 Z1703 65),Z5846,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2665 u119 119),Z7142,(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3877⟩,⟨⟨(R u65 Z843 65),(R (R Z5163 u84 84) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1897 u53 53),Z6735,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7322 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z4155 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1141 7),(R Z5473 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2254,Z6889,Z2254,Z2254⟩,⟨Z3512,(R Z7629 u119 119),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4888 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z5692,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨Z2435,Z7049,Z2435,Z2435⟩,Z3727⟩,⟨⟨Z657,Z5045,Z657,Z657⟩,⟨(R Z1759 u102 102),Z6198,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R (R (R u117 Z2771 117) u119 119) u125 125),Z7181,(R (R (R u117 Z2771 117) u119 119) u125 125),(R (R (R u117 Z2771 117) u119 119) u125 125)⟩,(R (R (R Z3979 u12 12) u76 76) u84 84)⟩,⟨⟨(R u26 Z879 26),(R Z5213 u107 107),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u7 Z1996 7),Z6756,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7403 u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4422⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4783 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1206 u56 56),Z5588,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2295,(R Z6922 u28 28),Z2295,Z2295⟩,⟨Z3568,(R (R Z7729 u88 88) u119 119),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z415 65),(R Z4919 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1586,Z5772,Z1586,Z1586⟩,⟨(R u104 Z2482 104),(R Z7073 u80 80),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3775⟩,⟨⟨(R u7 Z707 7),(R Z5089 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1814,(R Z6498 u88 88),Z1814,Z1814⟩,⟨(R u121 Z2952 121),(R Z7217 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R (R Z4016 u12 12) u76 76) u107 107)⟩,⟨⟨Z928,Z5251,Z928,Z928⟩,⟨(R u57 Z2089 57),(R Z6790 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3339,(R Z7457 u80 80),Z3339,Z3339⟩,Z4559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4647,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1046 u53 53),Z5296,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2173,(R Z6831 u88 88),Z2173,Z2173⟩,⟨Z3415,(R Z7522 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z268,(R (R (R Z4840 u12 12) u76 76) u107 107),Z268,Z268⟩,⟨Z1374,Z5632,Z1374,Z1374⟩,⟨(R u62 Z2351 62),(R Z6961 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3642,Z7778,Z3642,Z3642⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4993 u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5816 u107 107),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u116 Z2590 116),(R Z7119 u88 88),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3859⟩,⟨⟨(R Z779 u12 12),(R Z5131 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u104 Z1855 104),Z6717,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u57 Z3032 57),Z7275,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4081⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4738 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1110,Z5446,Z1110,Z1110⟩,⟨Z2210,Z6860,Z2210,Z2210⟩,⟨Z3470,(R Z7588 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4870 u12 12) u76 76) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1393,(R Z5674 u107 107),Z1393,Z1393⟩,⟨Z2401,Z7012,Z2401,Z2401⟩,Z3675⟩,⟨⟨(R u29 Z609 29),(R Z5027 u107 107),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z1714,Z5958,Z1714,Z1714⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7152,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3881⟩,⟨⟨(R u65 Z851 65),(R Z5171 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1919 u102 102),Z6740,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u116 Z3106 116),Z7337,(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R Z4165 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1148 7),(R Z5479 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2265 u12 12),Z6893,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3524,(R (R Z7689 u28 28) u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4896 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1547 u90 90) u93 93),Z5701,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R Z2448 u107 107),Z7055,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3735⟩,⟨⟨(R Z677 u30 30),Z5056,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1763 u102 102),(R Z6322 u80 80),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2842,(R (R Z7191 u80 80) u88 88),Z2842,Z2842⟩,(R (R Z3990 u12 12) u76 76)⟩,⟨⟨Z887,Z5221,Z887,Z887⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6763 u119 119),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R Z7413 u28 28) u80 80),(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩,Z4439⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4804 u12 12) u76 76) u107 107),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5596,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2319 u61 61),Z6926,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3574,(R Z7738 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z424 65),Z4927,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1598,Z5778,Z1598,Z1598⟩,⟨Z2507,(R Z7085 u28 28),Z2507,Z2507⟩,Z3782⟩,⟨⟨(R u7 Z716 7),(R Z5095 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1818,(R Z6522 u88 88),Z1818,Z1818⟩,⟨(R u121 Z2957 121),(R Z7240 u88 88),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4022 u12 12) u76 76)⟩,⟨⟨Z942,Z5257,Z942,Z942⟩,⟨(R u121 Z2115 121),(R Z6795 u88 88),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3353,(R Z7483 u80 80),Z3353,Z3353⟩,Z4583⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4595 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z968 u84 84),Z5275,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z2131 u107 107),Z6803,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3373,Z7494,Z3373,Z3373⟩⟩,⟨⟨Z194,(R (R Z4812 u12 12) u76 76),Z194,Z194⟩,⟨Z1341,Z5612,Z1341,Z1341⟩,⟨Z2325,(R Z6937 u80 80),Z2325,Z2325⟩,⟨Z3593,(R (R Z7747 u28 28) u119 119),Z3593,Z3593⟩⟩,⟨⟨Z436,Z4935,Z436,Z436⟩,⟨Z1604,(R Z5791 u107 107),Z1604,Z1604⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7096 u88 88),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3823⟩,⟨⟨(R u7 Z725 7),(R Z5115 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1839 u40 40) u52 52),Z6574,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7249 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4027 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4666,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,Z5305,Z1076,Z1076⟩,⟨Z2185,(R Z6840 u28 28),Z2185,Z2185⟩,⟨Z3428,Z7539,Z3428,Z3428⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4847 u12 12) u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1379,Z5646,Z1379,Z1379⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6976,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3651,Z7800,Z3651,Z3651⟩⟩,⟨⟨(R Z514 u12 12),Z5000,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u65 Z1689 65),Z5826,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2629,(R Z7129 u28 28),Z2629,Z2629⟩,Z3864⟩,⟨⟨Z811,(R (R Z5148 u84 84) u107 107),Z811,Z811⟩,⟨(R u116 (R u104 Z1861 104) 116),Z6723,(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,⟨(R u121 Z3048 121),(R Z7298 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4115⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4744 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1127 u118 118),Z5453,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2243,Z6878,Z2243,Z2243⟩,⟨Z3491,(R Z7594 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4877 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5681,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2413,Z7039,Z2413,Z2413⟩,Z3713⟩,⟨⟨Z647,Z5034,Z647,Z647⟩,⟨Z1726,Z5998,Z1726,Z1726⟩,⟨(R u116 Z2706 116),Z7167,(R u116 Z2706 116),(R u116 Z2706 116)⟩,(R (R Z3895 u12 12) u76 76)⟩,⟨⟨Z864,(R Z5181 u84 84),Z864,Z864⟩,⟨(R (R u38 Z1946 38) u40 40),(R Z6747 u119 119),(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u126 Z3205 126),(R Z7355 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4187 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4772 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1184,Z5489,Z1184,Z1184⟩,⟨Z2285,(R Z6900 u119 119),Z2285,Z2285⟩,⟨Z3545,(R Z7701 u88 88),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z361 71),(R Z4908 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1560,(R Z5756 u107 107),Z1560,Z1560⟩,⟨Z2454,Z7061,Z2454,Z2454⟩,Z3754⟩,⟨⟨Z696,(R (R Z5064 u84 84) u107 107),Z696,Z696⟩,⟨Z1770,Z6390,Z1770,Z1770⟩,⟨(R Z2851 u53 53),Z7202,(R Z2851 u53 53),(R Z2851 u53 53)⟩,(R (R Z4002 u12 12) u76 76)⟩,⟨⟨(R Z913 u84 84),Z5240,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z6779 u80 80),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z3319,(R (R Z7437 u80 80) u88 88),Z3319,Z3319⟩,Z4473⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4614 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z976,(R Z5280 u107 107),Z976,Z976⟩,⟨Z2151,Z6810,Z2151,Z2151⟩,⟨Z3384,Z7503,Z3384,Z3384⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4830 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1364 u25 25) u28 28),(R Z5619 u107 107),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨Z2336,Z6946,Z2336,Z2336⟩,⟨Z3613,(R (R Z7753 u28 28) u119 119),Z3613,Z3613⟩⟩,⟨⟨(R u26 Z459 26),Z4960,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5797 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2579,Z7100,Z2579,Z2579⟩,Z3833⟩,⟨⟨(R u71 Z748 71),(R Z5120 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u104 Z1845 104),Z6638,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u57 Z3019 57),Z7258,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4041 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4688,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,Z5433,Z1088,Z1088⟩,⟨Z2194,(R Z6845 u28 28),Z2194,Z2194⟩,⟨Z3445,Z7549,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4861 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1386,Z5665,Z1386,Z1386⟩,⟨(R u62 (R u38 Z2368 38) 62),(R Z6988 u88 88),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3656,Z7819,Z3656,Z3656⟩⟩,⟨⟨Z531,Z5016,Z531,Z531⟩,⟨(R u65 Z1698 65),Z5838,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2643 116),Z7138,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3874⟩,⟨⟨(R u1 Z823 1),(R Z5156 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z6731,Z1871,Z1871⟩,⟨(R Z3069 u107 107),(R Z7309 u88 88),(R Z3069 u107 107),(R Z3069 u107 107)⟩,(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4750 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1135 7),Z5468,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2248,(R Z6886 u80 80),Z2248,Z2248⟩,⟨Z3505,Z7608,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4883 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z5687,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨Z2429,Z7045,Z2429,Z2429⟩,Z3721⟩,⟨⟨Z652,Z5040,Z652,Z652⟩,⟨Z1752,Z6074,Z1752,Z1752⟩,⟨(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125),Z7175,(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125)⟩,(R (R Z3975 u12 12) u76 76)⟩,⟨⟨(R u26 Z875 26),(R Z5192 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u7 Z1992 7),Z6751,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3211,(R Z7398 u80 80),Z3211,Z3211⟩,Z4229⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4778 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1199,Z5498,Z1199,Z1199⟩,⟨(R (R Z2292 u76 76) u107 107),Z6913,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3563,(R Z7715 u88 88),Z3563,Z3563⟩⟩,⟨⟨(R u1 Z389 1),(R Z4913 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u29 Z1566 29),Z5766,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2477 u64 64),(R Z7068 u80 80),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3762⟩,⟨⟨(R Z702 u80 80),(R Z5068 u84 84),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1788,Z6422,Z1788,Z1788⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z7211,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩,(R (R Z4012 u12 12) u76 76)⟩,⟨⟨Z917,Z5248,Z917,Z917⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z6785 u80 80),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z3327,(R (R Z7446 u28 28) u80 80),Z3327,Z3327⟩,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4627,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,Z5287,Z1023,Z1023⟩,⟨Z2164,(R Z6818 u88 88),Z2164,Z2164⟩,⟨Z3390,(R Z7514 u88 88),Z3390,Z3390⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4836 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1370,Z5625,Z1370,Z1370⟩,⟨(R Z2345 u125 125),Z6953,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3618,(R (R Z7765 u28 28) u119 119),Z3618,Z3618⟩⟩,⟨⟨Z484,(R Z4982 u107 107),Z484,Z484⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5805 u107 107),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R Z2585 u58 58),(R Z7107 u88 88),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3841⟩,⟨⟨Z773,(R Z5126 u84 84),Z773,Z773⟩,⟨(R u116 (R u104 Z1850 104) 116),Z6714,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R u57 Z3029 57),Z7268,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4048 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4733 u12 12) u76 76) u84 84),Z35,Z35⟩,⟨(R Z1102 u30 30),Z5441,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2204,Z6852,Z2204,Z2204⟩,⟨Z3456,(R (R Z7578 u28 28) u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4867 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1390,Z5671,Z1390,Z1390⟩,⟨(R u126 Z2386 126),(R Z6997 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3670⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5022 u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u65 Z1704 65),Z5852,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7145,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3878⟩,⟨⟨(R u65 Z845 65),(R (R Z5164 u84 84) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1909 117),(R Z6737 u88 88),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7328,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4159 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1143 7),(R Z5474 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2256,(R Z6890 u88 88),Z2256,Z2256⟩,⟨Z3517,(R (R Z7633 u28 28) u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4889 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u126 Z1541 126),Z5693,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2437,Z7050,Z2437,Z2437⟩,Z3729⟩,⟨⟨Z663,Z5046,Z663,Z663⟩,⟨(R Z1760 u102 102),Z6202,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7184,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩,⟨⟨(R u26 Z881 26),Z5215,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u7 Z1997 7),Z6757,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7404 u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4431⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4800 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1207 u56 56),(R Z5589 u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2310,Z6923,Z2310,Z2310⟩,⟨Z3569,(R Z7733 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z418 65),(R Z4920 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1588,Z5773,Z1588,Z1588⟩,⟨(R u104 Z2485 104),(R Z7074 u80 80),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3776⟩,⟨⟨(R u7 Z710 7),(R Z5090 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1815 u107 107),(R Z6502 u88 88),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2953 121),Z7220,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4018 u12 12) u76 76)⟩,⟨⟨Z935,Z5252,Z935,Z935⟩,⟨(R u57 Z2091 57),(R (R Z6792 u80 80) u119 119),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3341,(R Z7461 u80 80),Z3341,Z3341⟩,Z4561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4649,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1053 117),Z5297,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2175,(R Z6832 u88 88),Z2175,Z2175⟩,⟨Z3417,(R Z7523 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z287,(R (R Z4841 u12 12) u76 76),Z287,Z287⟩,⟨Z1375,Z5636,Z1375,Z1375⟩,⟨(R u62 Z2354 62),Z6964,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3644,Z7779,Z3644,Z3644⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4994,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1659,Z5817,Z1659,Z1659⟩,⟨(R u116 Z2602 116),(R Z7120 u88 88),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3860⟩,⟨⟨(R Z780 u12 12),(R Z5132 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u116 (R u104 Z1856 104) 116),Z6718,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R u57 Z3033 57),Z7287,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4083⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4739 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1119,Z5447,Z1119,Z1119⟩,⟨Z2212,(R Z6862 u119 119),Z2212,Z2212⟩,⟨Z3471,(R Z7589 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4871 u12 12) u76 76) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1427,(R Z5675 u107 107),Z1427,Z1427⟩,⟨Z2402,Z7018,Z2402,Z2402⟩,Z3677⟩,⟨⟨Z621,(R Z5028 u107 107),Z621,Z621⟩,⟨(R u38 Z1717 38),Z5962,(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7154,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3882⟩,⟨⟨(R u65 Z853 65),(R Z5172 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u38 Z1930 38),Z6741,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u116 Z3117 116),(R Z7342 u119 119),(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R Z4167 u84 84)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4762 u12 12) u76 76) u84 84),Z88,Z88⟩,⟨(R u7 Z1149 7),(R Z5480 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2267 u12 12),Z6894,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3525,(R (R Z7690 u28 28) u88 88),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4897 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1553,Z5707,Z1553,Z1553⟩,⟨(R Z2449 u107 107),Z7056,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3737⟩,⟨⟨Z684,(R Z5058 u84 84),Z684,Z684⟩,⟨(R Z1764 u102 102),Z6366,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R (R Z2846 u53 53) u56 56),(R (R Z7192 u28 28) u80 80),(R (R Z2846 u53 53) u56 56),(R (R Z2846 u53 53) u56 56)⟩,(R (R Z3992 u12 12) u76 76)⟩,⟨⟨Z897,Z5235,Z897,Z897⟩,⟨(R u71 Z2016 71),(R Z6764 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7416 u80 80),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩,Z4443⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4806 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z5597,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2320 u61 61),Z6928,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3575,(R Z7741 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z427 65),(R Z4928 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1600 u93 93),Z5782,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u57 Z2509 57),Z7087,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3783⟩,⟨⟨(R u7 Z719 7),(R Z5096 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1820,(R (R Z6530 u88 88) u119 119),Z1820,Z1820⟩,⟨(R u121 Z2961 121),(R Z7241 u88 88),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4023 u12 12) u76 76)⟩,⟨⟨Z943,(R Z5268 u107 107),Z943,Z943⟩,⟨(R u121 Z2117 121),(R Z6796 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3355,(R (R Z7485 u80 80) u119 119),Z3355,Z3355⟩,Z4587⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4597 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z969,Z5276,Z969,Z969⟩,⟨Z2136,(R Z6805 u119 119),Z2136,Z2136⟩,⟨Z3375,Z7497,Z3375,Z3375⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4826 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1358,Z5615,Z1358,Z1358⟩,⟨Z2330,(R Z6938 u80 80),Z2330,Z2330⟩,⟨Z3594,(R Z7748 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z440,Z4954,Z440,Z440⟩,⟨(R Z1605 u93 93),(R Z5794 u107 107),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7097 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3824⟩,⟨⟨(R u71 Z742 71),(R Z5117 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1842 u52 52),Z6586,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7250 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4030 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4667,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1077,Z5306,Z1077,Z1077⟩,⟨Z2186,(R Z6841 u28 28),Z2186,Z2186⟩,⟨Z3430,Z7542,Z3430,Z3430⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4848 u12 12) u76 76),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1381,Z5652,Z1381,Z1381⟩,⟨(R u62 Z2364 62),Z6978,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3652,(R Z7802 u119 119),Z3652,Z3652⟩⟩,⟨⟨(R Z515 u12 12),(R Z5012 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1692 65),Z5827,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,(R Z7130 u28 28),Z2632,Z2632⟩,Z3866⟩,⟨⟨(R u1 Z814 1),(R Z5150 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1862 104),Z6724,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u121 Z3055 121),(R Z7299 u80 80),(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4119⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4745 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z5464 u107 107),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2244,(R Z6880 u119 119),Z2244,Z2244⟩,⟨Z3498,(R (R Z7596 u28 28) u119 119),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4878 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5682,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2423,(R Z7042 u88 88),Z2423,Z2423⟩,Z3715⟩,⟨⟨(R Z649 u93 93),Z5035,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u38 Z1729 38),Z6002,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7169 u119 119),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,(R Z3903 u84 84)⟩,⟨⟨(R u26 Z866 26),(R Z5182 u84 84),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u38 Z1949 38),Z6748,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u126 Z3206 126),(R Z7358 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4203⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4774 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1187,Z5492,Z1187,Z1187⟩,⟨(R Z2289 u107 107),(R Z6902 u80 80),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3546,(R Z7705 u88 88),Z3546,Z3546⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4909 u84 84),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1562,(R Z5759 u107 107),Z1562,Z1562⟩,⟨Z2458,Z7062,Z2458,Z2458⟩,Z3756⟩,⟨⟨(R Z699 u80 80),(R Z5065 u84 84),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1771,(R Z6410 u28 28),Z1771,Z1771⟩,⟨(R u57 Z2939 57),(R Z7204 u88 88),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4003 u12 12) u76 76)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5241,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z6780 u80 80),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3321,(R (R Z7440 u80 80) u88 88),Z3321,Z3321⟩,Z4476⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4615 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z982,(R Z5283 u107 107),Z982,Z982⟩,⟨(R Z2157 u58 58),Z6811,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3385,Z7508,Z3385,Z3385⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4831 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1365 u25 25) u28 28),(R Z5620 u107 107),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨Z2339,Z6947,Z2339,Z2339⟩,⟨Z3614,(R Z7755 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u26 Z460 26),Z4961,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5800 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2581 u52 52) u58 58),Z7103,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3835⟩,⟨⟨(R u71 Z749 71),(R Z5121 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u116 Z1847 116),Z6690,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z3020 57),Z7261,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4042 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4689,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1089,(R Z5434 u107 107),Z1089,Z1089⟩,⟨Z2196,(R (R Z6847 u28 28) u119 119),Z2196,Z2196⟩,⟨Z3446,Z7561,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4862 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1387,Z5666,Z1387,Z1387⟩,⟨(R u126 Z2377 126),(R Z6992 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3658,Z7827,Z3658,Z3658⟩⟩,⟨⟨(R Z540 u76 76),Z5019,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1700 65),Z5841,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2647 116),Z7139,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3875⟩,⟨⟨(R u1 Z827 1),(R (R Z5158 u84 84) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u38 Z1873 38),Z6732,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z3071,Z7313,Z3071,Z3071⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1137 7),Z5471,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2250,Z6887,Z2250,Z2250⟩,⟨Z3506,Z7614,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4884 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),Z5688,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨Z2430,Z7046,Z2430,Z2430⟩,Z3725⟩,⟨⟨Z653,Z5041,Z653,Z653⟩,⟨Z1753,Z6138,Z1753,Z1753⟩,⟨(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125),(R Z7178 u28 28),(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125)⟩,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨Z877,Z5210,Z877,Z877⟩,⟨(R u7 Z1993 7),(R Z6753 u88 88),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3231,(R (R Z7400 u80 80) u88 88),Z3231,Z3231⟩,Z4247⟩⟩,⟨⟨⟨Z141,(R (R Z4779 u12 12) u76 76),Z141,Z141⟩,⟨Z1203,Z5502,Z1203,Z1203⟩,⟨(R (R Z2293 u76 76) u107 107),Z6918,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3564,(R (R Z7717 u88 88) u119 119),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z392 1),(R Z4914 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1584,Z5768,Z1584,Z1584⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z7069 u80 80),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3763⟩,⟨⟨(R Z704 u80 80),(R Z5071 u84 84),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1791,Z6434,Z1791,Z1791⟩,⟨(R u121 Z2949 121),Z7212,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R (R Z4014 u12 12) u76 76) u107 107)⟩,⟨⟨Z922,(R Z5249 u107 107),Z922,Z922⟩,⟨Z2083,(R Z6786 u80 80),Z2083,Z2083⟩,⟨Z3333,(R (R Z7449 u28 28) u80 80),Z3333,Z3333⟩,Z4507⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4628,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1024,Z5292,Z1024,Z1024⟩,⟨Z2167,Z6822,Z2167,Z2167⟩,⟨Z3412,(R Z7515 u88 88),Z3412,Z3412⟩⟩,⟨⟨Z247,(R (R Z4837 u12 12) u76 76),Z247,Z247⟩,⟨Z1372,Z5626,Z1372,Z1372⟩,⟨(R Z2346 u125 125),Z6955,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3619,Z7769,Z3619,Z3619⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4985,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5806 u107 107),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R (R Z2586 u52 52) u58 58),Z7111,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3854⟩,⟨⟨Z774,(R Z5128 u84 84),Z774,Z774⟩,⟨(R u104 Z1851 104),Z6715,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z3030 57),Z7269,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4055⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4734 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1107,Z5444,Z1107,Z1107⟩,⟨Z2207,Z6856,Z2207,Z2207⟩,⟨Z3458,(R Z7581 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4868 u12 12) u76 76) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1391,(R Z5672 u107 107),Z1391,Z1391⟩,⟨(R u126 Z2390 126),(R Z6998 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3672⟩,⟨⟨(R Z545 u107 107),(R Z5023 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1706,Z5856,Z1706,Z1706⟩,⟨(R u116 Z2694 116),Z7148,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3879⟩,⟨⟨(R u65 Z847 65),(R Z5166 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u117 Z1911 117),(R Z6738 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7333 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1145 7),(R Z5475 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2259,(R Z6891 u28 28),Z2259,Z2259⟩,⟨Z3519,(R Z7639 u88 88),Z3519,Z3519⟩⟩,⟨⟨Z334,(R (R Z4892 u12 12) u76 76),Z334,Z334⟩,⟨(R u126 Z1542 126),Z5696,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2441,(R Z7052 u119 119),Z2441,Z2441⟩,Z3732⟩,⟨⟨Z667,Z5049,Z667,Z667⟩,⟨(R Z1761 u102 102),Z6206,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u62 Z2790 62),(R Z7188 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z3982 u12 12) u76 76)⟩,⟨⟨(R u26 Z882 26),Z5216,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6760,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3256,(R Z7407 u80 80),Z3256,Z3256⟩,Z4432⟩⟩,⟨⟨⟨Z164,(R (R Z4801 u12 12) u76 76),Z164,Z164⟩,⟨(R u121 Z1276 121),Z5591,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2316 u61 61),Z6924,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3570,(R Z7734 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z421 65),Z4922,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1589,Z5774,Z1589,Z1589⟩,⟨(R u104 Z2491 104),(R Z7075 u80 80),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3778⟩,⟨⟨(R u7 Z713 7),(R Z5092 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1816 u107 107),(R Z6506 u88 88),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2955 121),Z7223,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4019 u12 12) u76 76)⟩,⟨⟨Z938,Z5253,Z938,Z938⟩,⟨(R u57 Z2095 57),Z6793,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3351,(R Z7464 u80 80),Z3351,Z3351⟩,Z4563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4650,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1056 117),Z5298,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2177,(R Z6835 u88 88),Z2177,Z2177⟩,⟨Z3422,(R Z7524 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z290,(R (R Z4842 u12 12) u76 76),Z290,Z290⟩,⟨Z1376,Z5638,Z1376,Z1376⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6965,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3645,Z7791,Z3645,Z3645⟩⟩,⟨⟨(R Z491 u90 90),Z4995,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u1 Z1663 1),Z5818,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2611 u118 118),(R Z7121 u88 88),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3861⟩,⟨⟨Z782,(R Z5133 u84 84),Z782,Z782⟩,⟨(R u104 Z1857 104),Z6719,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u57 Z3034 57),(R Z7289 u119 119),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4741 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5448,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2213,Z6865,Z2213,Z2213⟩,⟨Z3472,(R Z7590 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4874 u12 12) u76 76) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5678 u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2403,Z7031,Z2403,Z2403⟩,Z3707⟩,⟨⟨Z629,Z5029,Z629,Z629⟩,⟨(R u38 Z1718 38),Z5978,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R u116 Z2700 116),Z7155,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3883⟩,⟨⟨(R u65 Z854 65),(R Z5176 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u38 Z1931 38),Z6742,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z3120 u128 128),(R Z7346 u88 88),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1167 71),Z5482,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2279,Z6895,Z2279,Z2279⟩,⟨Z3527,(R (R Z7693 u28 28) u88 88),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4903 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u29 Z1554 29),(R Z5753 u107 107),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2450 u107 107),(R Z7057 u88 88),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3739⟩,⟨⟨Z686,(R Z5060 u84 84),Z686,Z686⟩,⟨Z1765,Z6370,Z1765,Z1765⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z7194 u80 80),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,(R (R Z3998 u12 12) u76 76)⟩,⟨⟨Z909,Z5237,Z909,Z909⟩,⟨(R u71 Z2018 71),(R Z6769 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),(R Z7419 u80 80),(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩,Z4447⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4807 u12 12) u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z5608 u107 107),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2321 u61 61),(R Z6932 u80 80),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3579,(R Z7742 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z428 65),Z4930,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1601 u93 93),Z5788,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R Z2530 u53 53),Z7088,(R Z2530 u53 53),(R Z2530 u53 53)⟩,Z3784⟩,⟨⟨(R u7 Z720 7),(R Z5097 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1822,(R Z6538 u28 28),Z1822,Z1822⟩,⟨(R u121 Z2962 121),(R Z7244 u88 88),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4024 u12 12) u76 76)⟩,⟨⟨(R Z964 u84 84),Z5270,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2119 121),Z6798,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3357,(R Z7490 u88 88),Z3357,Z3357⟩,(R Z4590 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28622 ok28622)
