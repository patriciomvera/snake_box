import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s16571 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 101165404782618) (lf 286725) (lf 286725)) (lf 483379) (lf 131407143526599) (lf 1409068)) (node (node (lf 12013707411) (lf 882809992917844030) (lf 12013707411) (lf 12013707411)) (lf 1153027620231151800) (lf 2007251) (lf 16443441160)) (node (lf 103914386186389) (lf 120960239304844) (lf 3318163) (lf 936833390257324040)) (node (lf 1342104577880973346) (lf 123710025195727) (lf 3359063) (lf 7305604284502109274124))) (node (node (node (lf 10000375941) (lf 101166210138144) (lf 10000375941) (lf 10000375941)) (lf 11585104751532957843482) (lf 860261) (lf 125357211287616)) (node (node (lf 83572884127876) (lf 999907981276201030) (lf 83572884127876) (lf 83572884127876)) (lf 1613893) (lf 25233924200) (lf 134702523793446)) (node (lf 6375596055) (lf 14966972619) (lf 3211535) (lf 104465953177608)) (node (lf 97318390292645) (lf 193520556703776) (lf 3539301) (lf 7674521155976508391444))) (node (node (node (lf 11610988677) (lf 936849888569327652) (lf 11610988677) (lf 11610988677)) (lf 864795044787617948) (lf 130857051963562) (lf 119859250413626)) (node (node (lf 119307280507029) (lf 8560181067388035842110) (lf 119307280507029) (lf 119307280507029)) (lf 7047012421) (lf 1007707) (lf 1103496271203270726)) (node (lf 2617548835) (lf 22952001606) (lf 3227943) (lf 936857579513495560)) (node (lf 3288719403) (lf 1876195) (lf 3506553) (lf 828753600833699860))) (node (node (node (lf 2214731789) (lf 8560145025396877279270) (lf 2214731789) (lf 2214731789)) (lf 1144019871287689390) (lf 7449976881) (lf 139653278580836)) (node (node (lf 120407060603027) (lf 8781695121958818873412) (lf 120407060603027) (lf 120407060603027)) (lf 1663171) (lf 140204310388959) (lf 101165002031112)) (node (lf 125355869642914) (lf 999920078253801626) (lf 3506491) (lf 6124985642184786214924)) (node (lf 16040452267) (lf 1099005867796758692) (lf 3539327) (lf 828747003898052630)))) (node (node (node (node (lf 1597573) (lf 1044919782924877850) (lf 1597573) (lf 1597573)) (lf 4228177943) (lf 9076870068535266394310) (lf 126455380754476)) (node (node (lf 14161207443) (lf 999903583229689918) (lf 14161207443) (lf 14161207443)) (lf 1597507) (lf 2023603) (lf 1103509461450686476)) (node (lf 990895282651873428) (lf 7449747535) (lf 3383707) (lf 12348293128)) (node (lf 12550774955) (lf 140202833862815) (lf 3318163) (lf 882782497342226444))) (node (node (node (lf 13221666949) (lf 114361557975072) (lf 13221666949) (lf 13221666949)) (lf 105015911211163) (lf 136355080093924) (lf 125359358771296)) (node (node (lf 188435) (lf 118761215950928) (lf 188435) (lf 188435)) (lf 15369543875) (lf 141303956299993) (lf 1103509463463952426)) (node (lf 14966579355) (lf 16040845519) (lf 3326223) (lf 114361557975048)) (node (lf 95119232770189) (lf 141302345490649) (lf 3309935) (lf 7010456383720266088468))) (node (node (node (lf 647199) (lf 828755801064947750) (lf 647199) (lf 647199)) (lf 4362592303) (lf 1957999) (lf 139650460008506)) (node (node (lf 118757524684948) (lf 1071975471321563198) (lf 118757524684948) (lf 118757524684948)) (lf 7047012361) (lf 2105565) (lf 1103509466014089296)) (node (lf 11476967587) (lf 15034163352) (lf 3195179) (lf 936859778536783880)) (node (lf 3154468903) (lf 1859779) (lf 3375485) (lf 891813891221798932))) (node (node (node (lf 3288473609) (lf 1044953871946678310) (lf 3288473609) (lf 3288473609)) (lf 1581121) (lf 7315726417) (lf 8412697184591615311930)) (node (node (lf 120409073868947) (lf 1044953874094161990) (lf 120409073868947) (lf 120409073868947)) (lf 14027415749) (lf 1153061708850118846) (lf 118757188075528)) (node (lf 1368103) (lf 14832853149) (lf 3440961) (lf 7010429357724455305228)) (node (lf 1450033) (lf 57731273252903) (lf 105563317338136) (lf 118757322391574)))) (node (node (node (node (lf 106663500726404) (lf 891813891624452122) (lf 106663500726404) (lf 106663500726404)) (lf 16644571321) (lf 9076870068535266164902) (lf 1835104)) (node (node (lf 1220629) (lf 909834889216999492) (lf 1220629) (lf 1220629)) (lf 13624713411) (lf 1108019663920054450) (lf 16443441184)) (node (lf 1302559) (lf 6375989319) (lf 3260681) (lf 14495776776)) (node (lf 1417261) (lf 1008928926708908190) (lf 3490145) (lf 936849886958714892))) (node (node (node (lf 9887652997286160605188) (lf 118760409694240) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 855787295844155546) (lf 16040878283) (lf 136354877866086)) (node (node (lf 10604445847) (lf 122060287705182) (lf 10604445847) (lf 10604445847)) (lf 6912860231) (lf 141303956185273) (lf 118759067967536)) (node (lf 999903581552459926) (lf 15101206673) (lf 3277083) (lf 118760006991880)) (node (lf 103915728511117) (lf 1153045214564942040) (lf 3482023) (lf 792714901499150356))) (node (node (node (lf 1433745) (lf 891813892429758502) (lf 1433745) (lf 1433745)) (lf 106115691405487) (lf 16040911055) (lf 139650862661696)) (node (node (lf 50031738724379) (lf 8560181070686570725444) (lf 50031738724379) (lf 50031738724379)) (lf 7047094281) (lf 1810621) (lf 1103512766159634536)) (node (lf 12013854883) (lf 52232909840411) (lf 3178801) (lf 1044949469739221000)) (node (lf 7449468967) (lf 13134568226422340206628) (lf 3473789) (lf 7305793440084505690132))) (node (node (node (lf 14026940557) (lf 1044953872215113770) (lf 14026940557) (lf 14026940557)) (lf 175926222913568) (lf 1657385143260479568) (lf 9371972915721065496640)) (node (node (lf 981886983818403986) (lf 1044953874765250640) (lf 981886983818403986) (lf 981886983818403986)) (lf 13624713357) (lf 17249067257) (lf 891795194289242120)) (node (lf 11678310562) (lf 1826911) (lf 3408201) (lf 7674512144379207122956)) (node (lf 106114751783085) (lf 128108608643271) (lf 125354795368476) (lf 891813891356016662)))) (node (node (node (node (lf 4630585349) (lf 972885281986871322) (lf 4630585349) (lf 4630585349)) (lf 34638576050203) (lf 66527500755045) (lf 2080894)) (node (node (lf 86321931657349) (lf 1044942878038360132) (lf 86321931657349) (lf 86321931657349)) (lf 14161600707) (lf 16712130791) (lf 1103496268921569316)) (node (lf 6375612447) (lf 14027448519) (lf 3244301) (lf 118758396182536)) (node (lf 59926403964965) (lf 1144036915530023070) (lf 3391845) (lf 972886380558991372))) (node (node (node (lf 10537279629) (lf 1044943972181000224) (lf 10537279629) (lf 10537279629)) (lf 12685107357) (lf 15973761226) (lf 125355869110316)) (node (node (lf 13745439023113) (lf 1071984267011932264) (lf 13745439023113) (lf 13745439023113)) (lf 15436669122) (lf 9445854497302812229816) (lf 127555697860712)) (node (lf 87045020344130017658339344) (lf 119860928987282) (lf 3244321) (lf 118760409694216)) (node (lf 846773498580123788) (lf 1859683) (lf 3408249) (lf 891794094777696276))) (node (node (node (lf 1695919) (lf 999900283486847014) (lf 1695919) (lf 1695919)) (lf 140200686117023) (lf 140203773452495) (lf 139652607492186)) (node (node (lf 10404369013426501148690) (lf 8191291225207982391364) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 181425459019851) (lf 1720444884832075870) (lf 118756651139080)) (node (lf 1351717) (lf 122610245066907) (lf 3424567) (lf 5534689831825006821388)) (node (lf 12819243183) (lf 128108474179749) (lf 3383707) (lf 972886381095862292))) (node (node (node (lf 1812111379) (lf 999900284157935664) (lf 1812111379) (lf 1812111379)) (lf 141300197744817) (lf 811059) (lf 134701985955848)) (node (lf 18143888236557) (lf 120960239354052) (lf 17249018049) (lf 84664543035400)) (node (lf 126455515504802) (lf 8523620447) (lf 3375445) (lf 8781316788803793485836)) (node (lf 97318457409680) (lf 131407277777063) (lf 105563585773596) (lf 1044936278686892054))))) (node (node (node (node (node (lf 1161964990027153412) (lf 855768595756744730) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 12550824099) (lf 127008828350631) (lf 102266124582956)) (node (node (lf 14161191059) (lf 891817192172601406) (lf 14161191059) (lf 14161191059)) (lf 1153027620231151792) (lf 2007219) (lf 134705744510984)) (node (lf 103914386137229) (lf 1695823) (lf 3449251) (lf 118757590777864)) (node (lf 11745468587) (lf 140202833862875) (lf 3490135) (lf 8559982881516640485388))) (node (node (node (lf 11074117765) (lf 104465953177632) (lf 11074117765) (lf 11074117765)) (lf 105016045559979) (lf 991337) (lf 126456722931776)) (node (node (lf 85771907383428) (lf 1044943977549987910) (lf 85771907383428) (lf 85771907383428)) (lf 565315) (lf 25233924200) (lf 101166210834470)) (node (lf 6375858207) (lf 16040714443) (lf 3244303) (lf 107764488110088)) (node (lf 103915728511147) (lf 123710025212121) (lf 3424615) (lf 972859992816402452))) (node (node (node (lf 11611119757) (lf 972885282657959972) (lf 11611119757) (lf 11611119757)) (lf 1564735) (lf 893029) (lf 123157785346106)) (node (node (lf 119309428007063) (lf 8781541996272953114686) (lf 119309428007063) (lf 119309428007063)) (lf 4765294601) (lf 1007675) (lf 134704671539270)) (node (lf 2885984291) (lf 22952001558) (lf 3260711) (lf 118760543928328)) (node (lf 3288719399) (lf 15369789635) (lf 3539321) (lf 828759098391920660))) (node (node (node (lf 3288473613) (lf 8781505954281794551846) (lf 3288473613) (lf 3288473613)) (lf 1144019871287689374) (lf 7449944145) (lf 139653412798566)) (node (node (lf 120409073885339) (lf 972888583474593862) (lf 120409073885339) (lf 120409073885339)) (lf 1794251) (lf 140204310388927) (lf 882786895388639240)) (node (lf 1026915284114751620) (lf 990912328639266970) (lf 3350935) (lf 6272559594774731063308)) (node (lf 12819226791) (lf 1892455) (lf 8043483061248158040088) (lf 792716001010778134)))) (node (node (node (node (lf 1335443) (lf 828753601236353050) (lf 1335443) (lf 1335443)) (lf 170428463464486) (lf 9076870068535266394278) (lf 1523770)) (node (node (lf 12013756563) (lf 1044939579503476798) (lf 12013756563) (lf 12013756563)) (lf 5033730115) (lf 1859795) (lf 1103509461987557396)) (node (lf 990895282651873420) (lf 5302214727) (lf 3178761) (lf 107756703186952)) (node (lf 12550791339) (lf 140202699612367) (lf 3342687) (lf 891789696731185164))) (node (node (node (lf 13221798021) (lf 14497021984) (lf 13221798021) (lf 13221798021)) (lf 102816351084699) (lf 15638249700) (lf 126458870415456)) (node (node (lf 86871620378770) (lf 999913478834339920) (lf 86871620378770) (lf 86871620378770)) (lf 15369543813) (lf 136905775456473) (lf 101166881923120)) (node (lf 12819095703) (lf 1712209) (lf 3195157) (lf 14497021960)) (node (lf 103915460059277) (lf 123709890961617) (lf 3342703) (lf 7231817312605183361044))) (node (node (node (lf 647215) (lf 828759099599880230) (lf 647215) (lf 647215)) (lf 4362592287) (lf 8523735143) (lf 119859653066816)) (node (node (lf 118759605084310) (lf 8781695118660283990078) (lf 118759605084310) (lf 118759605084310)) (lf 7047094341) (lf 2105533) (lf 1103512764549021776)) (node (lf 12013838499) (lf 16644776088) (lf 3244331) (lf 1044946171204288520)) (node (lf 4228243499) (lf 1859747) (lf 3391869) (lf 936849887495585812))) (node (node (node (lf 3288604689) (lf 1044936280029069354) (lf 3288604689) (lf 3288604689)) (lf 35738356162593) (lf 7315726385) (lf 9371927876426256826426)) (node (node (lf 837756402579759250) (lf 1071975471858434118) (lf 837756402579759250) (lf 837756402579759250)) (lf 14832771275) (lf 1153061708849987774) (lf 1044916484389896200)) (node (lf 6912532515) (lf 1843421) (lf 3506497) (lf 7231790286609372577804)) (node (lf 4362477613) (lf 61029808136231) (lf 94568200896536) (lf 1044917583901622294)))) (node (node (node (node (lf 872488965) (lf 999900282681540634) (lf 872488965) (lf 872488965)) (lf 16644513944) (lf 9076870067985174806694) (lf 1867876)) (node (node (lf 1946361877) (lf 936856486981271620) (lf 1946361877) (lf 1946361877)) (lf 14161584323) (lf 2040053) (lf 134705744511008)) (node (lf 2214846491) (lf 7449731143) (lf 3293449) (lf 127550328406024)) (node (lf 26941055131685) (lf 1144037465621479582) (lf 3514795) (lf 118759604977676))) (node (node (node (lf 1206980094371930116) (lf 1044942872669356064) (lf 1206980094371930116) (lf 1206980094371930116)) (lf 846779546229620890) (lf 16040878251) (lf 105564659515436)) (node (node (lf 10604437650) (lf 127557845844072) (lf 10604437650) (lf 10604437650)) (lf 843847) (lf 136904835801273) (lf 1103509463866605616)) (node (lf 35736342732825) (lf 123159329751184) (lf 3326235) (lf 891820483057057800)) (node (lf 103915460010125) (lf 1153045214564942032) (lf 3359091) (lf 101165002129428))) (node (node (node (lf 1695889) (lf 909828290939273254) (lf 1695889) (lf 1695889)) (lf 106115691405471) (lf 16040911023) (lf 123159932829786)) (node (node (lf 50031738740763) (lf 7674755369545411149892) (lf 50031738740763) (lf 50031738740763)) (lf 1477237857751449668) (lf 140753864720572) (lf 666609712007053320)) (node (lf 15235080355) (lf 1558312547588464666) (lf 3244337) (lf 127557845188616)) (node (lf 7449600047) (lf 13134568226422339960868) (lf 3506557) (lf 7674728321559367811092))) (node (node (node (lf 14027202705) (lf 891813893100847152) (lf 14027202705) (lf 14027202705)) (lf 106115691421881) (lf 1657385143260479536) (lf 9371981922920320254016)) (node (node (lf 981886983952621714) (lf 8560289163674697580624) (lf 981886983952621714) (lf 981886983952621714)) (lf 14832771269) (lf 17249067233) (lf 936831191234035720)) (node (lf 126455515504802) (lf 6510338139) (lf 3162443) (lf 972858892767887372)) (node (lf 106114751766673) (lf 128108608643239) (lf 126454307012636) (lf 936849887629803542)))) (node (node (node (node (lf 1409392645) (lf 8560172040397571784730) (lf 1409392645) (lf 1409392645)) (lf 32439015923739) (lf 8121032807) (lf 105565599039546)) (node (node (lf 702645114753925252) (lf 909835988728627270) (lf 702645114753925252) (lf 702645114753925252)) (lf 15235342531) (lf 17114783975) (lf 134704671260708)) (node (lf 2080595991) (lf 14966989007) (lf 3260685) (lf 882798990016725000)) (node (lf 26941055082509) (lf 1843297) (lf 3424613) (lf 1044953870201847820))) (node (node (node (lf 11611021453) (lf 1044949469739221024) (lf 11611021453) (lf 11611021453)) (lf 12953559213) (lf 15973761194) (lf 126455380754476)) (node (node (lf 18143619768329) (lf 972885284402790462) (lf 18143619768329) (lf 18143619768329)) (lf 15436726471) (lf 9187586568371679461560) (lf 1103509464806129726)) (node (lf 87046200935750735069642768) (lf 2785348) (lf 3277089) (lf 999906875724562440)) (node (lf 846771849111306380) (lf 6913040483) (lf 3424633) (lf 936830091722489876))) (node (node (node (lf 113261375897744) (lf 1044936279760633894) (lf 113261375897744) (lf 113261375897744)) (lf 140200551866543) (lf 140203773452463) (lf 126458870415456)) (node (node (lf 102815008792731) (lf 8560226106682844512324) (lf 102815008792731) (lf 102815008792731)) (lf 1486237360290619458) (lf 1720444884832075838) (lf 693635708220506120)) (node (lf 125905692565667) (lf 122610245001371) (lf 3359035) (lf 5682263784414951669772)) (node (lf 16040468655) (lf 1099005867797004484) (lf 3408255) (lf 8560181044298291658772))) (node (node (node (lf 1812127763) (lf 972885283463266352) (lf 1812127763) (lf 1812127763)) (lf 106115557171377) (lf 203417839222834) (lf 134703328296968)) (node (lf 15944730714125) (lf 114362766885004) (lf 17248821441) (lf 101165404733448)) (node (lf 1400875) (lf 8523604059) (lf 3391829) (lf 828747003226963980)) (node (lf 864788446912544912) (lf 135805324288199) (lf 119857237147676) (lf 972886381230080022))))) (node (node (node (node (node (lf 1204357) (lf 882790193923620890) (lf 1204357) (lf 1204357)) (lf 12550824083) (lf 131407143297191) (lf 123156845821996)) (node (node (lf 10403111059) (lf 936853188446388286) (lf 10403111059) (lf 10403111059)) (lf 1153027620231119024) (lf 2023651) (lf 1103463281961631756)) (node (lf 846763051944411276) (lf 5436465223) (lf 3482023) (lf 1044919782924828680)) (node (lf 102815948431523) (lf 123710025195679) (lf 3391835) (lf 101164465258508))) (node (node (node (lf 13221601413) (lf 107764488110112) (lf 13221601413) (lf 13221601413)) (lf 103916399648923) (lf 136904835916005) (lf 139650862661696)) (node (node (lf 85772108734596) (lf 1071965575314260038) (lf 85772108734596) (lf 85772108734596)) (lf 827461) (lf 3080313) (lf 1103496269055787046)) (node (lf 10671579287) (lf 14966972615) (lf 3260687) (lf 108863999754248)) (node (lf 97318390292621) (lf 123710025212113) (lf 3457383) (lf 8559964871516177481748))) (node (node (node (lf 774704907479523460) (lf 972886382169604132) (lf 774704907479523460) (lf 774704907479523460)) (lf 4362592315) (lf 892973) (lf 125356808634426)) (node (node (lf 119309428007061) (lf 972891881472655422) (lf 119309428007061) (lf 119309428007061)) (lf 7047094343) (lf 25502367852) (lf 1103509465343000646)) (node (lf 2886000675) (lf 136904298930329) (lf 3309863) (lf 999907975236206600)) (node (lf 4228259887) (lf 15369789603) (lf 3187075) (lf 855785094202769428))) (node (node (node (lf 5435957261) (lf 972885282792177702) (lf 5435957261) (lf 5435957261)) (lf 1144019871287591070) (lf 7449944113) (lf 8412580091001303466042)) (node (node (lf 120407194820755) (lf 972891882009526342) (lf 120407194820755) (lf 120407194820755)) (lf 14698537163) (lf 140203773386943) (lf 891794094777597960)) (node (lf 125355399856260) (lf 15101305051) (lf 3375425) (lf 6493920523659648335884)) (node (lf 16040452263) (lf 61029942616135) (lf 94568200896536) (lf 101165136347158)))) (node (node (node (node (lf 1597587) (lf 855785094605422618) (lf 1597587) (lf 1597587)) (lf 136902151184537) (lf 8781695141208057757862) (lf 1572928)) (node (node (lf 14161240211) (lf 1071961177267748926) (lf 14161240211) (lf 14161240211)) (lf 5033746499) (lf 1859763) (lf 134704671146006)) (node (lf 8117414155484147122316) (lf 6375989323) (lf 3211529) (lf 108856349032456)) (node (lf 12550758563) (lf 140202699612319) (lf 3375457) (lf 1044912086343483404))) (node (node (node (lf 1188963496839159812) (lf 127555697704992) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 855787295844221098) (lf 16644907238) (lf 126459138850916)) (node (node (lf 86871620378770) (lf 1044949475108126800) (lf 86871620378770) (lf 86871620378770)) (lf 125357547602052) (lf 136905775456441) (lf 1103490772168654896)) (node (lf 14966579351) (lf 794705) (lf 3162395) (lf 122058139484168)) (node (lf 103915728511141) (lf 141302345441489) (lf 3375473) (lf 7305604288900155785236))) (node (node (node (lf 1216014783430770704) (lf 855785095410728998) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 8523358271) (lf 13503584176538181550126) (lf 125357211287616)) (node (node (lf 118759605084308) (lf 7674737355146901635140) (lf 118759605084308) (lf 118759605084308)) (lf 5436383241) (lf 2007261) (lf 134705745428584)) (node (lf 15235063971) (lf 136354476007576) (lf 3309867) (lf 118761215098888)) (node (lf 7449468971) (lf 1876069) (lf 3416479) (lf 1044936278552674324))) (node (node (node (lf 5436088337) (lf 972885283060613162) (lf 5436088337) (lf 5436088337)) (lf 175926223028272) (lf 7315529777) (lf 9371972912422530613306)) (node (node (lf 981871590655615122) (lf 8191291228506517274698) (lf 981871590655615122) (lf 981871590655615122)) (lf 14027415693) (lf 1153061708313116862) (lf 792716001010696200)) (node (lf 6912598055) (lf 15101304989) (lf 3522881) (lf 7305577262904345001996)) (node (lf 4362477585) (lf 13208364209916567371814) (lf 1277980) (lf 828753600967917590)))) (node (node (node (node (lf 1409359877) (lf 1044936278955327514) (lf 1409359877) (lf 1409359877)) (lf 136352328261784) (lf 1908841) (lf 1884262)) (node (node (lf 10182728842672787832836) (lf 118760410644548) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 15235326147) (lf 2007269) (lf 127551604064288)) (node (lf 2214846487) (lf 7449862223) (lf 3178765) (lf 118758261948424)) (node (lf 26941055131661) (lf 9371954918371161129118) (lf 3539297) (lf 1044936278015803404))) (node (node (node (lf 1206988890464952324) (lf 936857579513495584) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 12953559227) (lf 16040681643) (lf 119858310889516)) (node (node (lf 1253401) (lf 130856380727406) (lf 1253401) (lf 1253401)) (lf 13826056386) (lf 9445854497302812360920) (lf 114361558327376)) (node (lf 53328528777241) (lf 14698569923) (lf 3178785) (lf 909834881834975240)) (node (lf 846773498580123812) (lf 1153045214564909264) (lf 3252619) (lf 855765297221861396))) (node (node (node (lf 1433759) (lf 936849888703545382) (lf 1433759) (lf 1433759)) (lf 140200686117051) (lf 17114718415) (lf 125358956118106)) (node (node (lf 10404224882845128286226) (lf 8560199085085080240196) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1663051) (lf 2089087) (lf 693631310173929480)) (node (lf 12013887651) (lf 1558312547386998810) (lf 3260721) (lf 130856380121096)) (node (lf 11879702699) (lf 128108474425541) (lf 3539325) (lf 8560172037099036901396))) (node (node (node (lf 114361021636748) (lf 936849889374634032) (lf 114361021636748) (lf 114361021636748)) (lf 106115691421873) (lf 1657384043480219696) (lf 8486529214475047567450)) (node (node (lf 1286173) (lf 1044957173837004894) (lf 1286173) (lf 1286173)) (lf 14027366541) (lf 17249067201) (lf 118757322309640)) (node (lf 15436406946) (lf 69825498701915) (lf 3195211) (lf 8191020978444014092300)) (node (lf 864788446912544912) (lf 135805726957799) (lf 94568469331996) (lf 118759605059606)))) (node (node (node (node (lf 2483134469) (lf 972886381498515482) (lf 2483134469) (lf 2483134469)) (lf 11585104751532957909034) (lf 860263) (lf 139650460008506)) (node (node (lf 702645114753925252) (lf 936857586492899398) (lf 702645114753925252) (lf 702645114753925252)) (lf 14161633475) (lf 139654621749478) (lf 1103509463061299236)) (node (lf 6375596059) (lf 16040730831) (lf 3293453) (lf 118758664650760)) (node (lf 59926403915789) (lf 53332689952801) (lf 3457381) (lf 6493929535256949604372))) (node (node (node (lf 95118293049477) (lf 127557845188640) (lf 95118293049477) (lf 95118293049477)) (lf 12953559197) (lf 15973564586) (lf 139649520484396)) (node (node (lf 18143619751945) (lf 8560172060188781084734) (lf 18143619751945) (lf 18143619751945)) (lf 126457663250626) (lf 9445854496202495295672) (lf 1103490773510832196)) (node (lf 87046201075363972919787536) (lf 2785300) (lf 3162407) (lf 1044942872669356040)) (node (lf 846773498580074636) (lf 6913024067) (lf 3449251) (lf 118757188173844))) (node (node (node (lf 1187857) (lf 1071957877524906022) (lf 1187857) (lf 1187857)) (lf 140200551866527) (lf 1144045712428351662) (lf 139653010145376)) (node (node (lf 120407194837147) (lf 1071975471724216388) (lf 120407194837147) (lf 120407194837147)) (lf 14698537163) (lf 1720444884831944766) (lf 81366008102920)) (node (lf 125905692565637) (lf 999920078253867210) (lf 3391803) (lf 666609712812425228)) (node (lf 11745452199) (lf 1099005867797004452) (lf 3441023) (lf 8560226080294565445652))) (node (node (node (lf 10134659219) (lf 972886382974910512) (lf 10134659219) (lf 10134659219)) (lf 141300197695665) (lf 2023669) (lf 134703462531080)) (node (lf 18143888187405) (lf 120960239353996) (lf 3162371) (lf 882790193923571720)) (node (lf 10994520702001000833058) (lf 69825364451407) (lf 3424597) (lf 7010456379322219577356)) (node (lf 105564995960976) (lf 135805324288167) (lf 126454307012636) (lf 8560181045397803286550))))) (node (node (node (node (node (lf 1335429) (lf 891797393312579610) (lf 1335429) (lf 1335429)) (lf 102266595197074) (lf 135805189808295) (lf 125355869110316)) (node (node (lf 12013723795) (lf 118760007991358) (lf 12013723795) (lf 12013723795)) (lf 1153027620096901296) (lf 2023635) (lf 1103490769752735756)) (node (lf 990878240020267148) (lf 6376005711) (lf 3514795) (lf 96760244731912)) (node (lf 11611234467) (lf 140202833862863) (lf 3490139) (lf 855760899175350284))) (node (node (node (lf 11074183301) (lf 108863999754272) (lf 11074183301) (lf 11074183301)) (lf 105015911276715) (lf 136355080093924) (lf 139652607492186)) (node (node (lf 204823) (lf 118760813297738) (lf 204823) (lf 204823)) (lf 565253) (lf 25233924200) (lf 1103509463195516966)) (node (lf 12819095707) (lf 16040714439) (lf 3293455) (lf 111063023042568)) (node (lf 103915460059301) (lf 123710025179345) (lf 3285391) (lf 828747003763834900))) (node (node (node (lf 647185) (lf 1044953871812460580) (lf 647185) (lf 647185)) (lf 69823350956091) (lf 7315693613) (lf 126456320278586)) (node (node (lf 101165338640532) (lf 1044953873557291070) (lf 101165338640532) (lf 101165338640532)) (lf 5436399625) (lf 2105589) (lf 1103509465611436106)) (node (lf 11208532131) (lf 16644833497) (lf 3162411) (lf 1044943972181000200)) (node (lf 7449485359) (lf 1892579) (lf 3219847) (lf 882806691967041556))) (node (node (node (lf 2214731785) (lf 972886382303821862) (lf 2214731785) (lf 2214731785)) (lf 1144019321196232862) (lf 7449747505) (lf 8486367067296275890234)) (node (node (lf 120409073901723) (lf 8560226107782356140102) (lf 120409073901723) (lf 120409073901723)) (lf 14698504387) (lf 1153061708850118878) (lf 936830091722391560)) (node (lf 125355869642884) (lf 1810651) (lf 3408193) (lf 828743704692031500)) (node (lf 16040583343) (lf 61029942616103) (lf 1245208) (lf 936831191234117654)))) (node (node (node (node (lf 1597603) (lf 882806692369694746) (lf 1597603) (lf 1597603)) (lf 12886417560) (lf 9076843046387410583718) (lf 1785946)) (node (node (lf 7748434236364146507923) (lf 891820490707484740) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 13356277955) (lf 1728691) (lf 1103509462121775126)) (node (lf 990895282651824268) (lf 7449731147) (lf 3227913) (lf 114354578259976)) (node (lf 837765199746654370) (lf 1144037465621479630) (lf 3408225) (lf 828753600296828940))) (node (node (node (lf 1155085) (lf 891820483057057824) (lf 1155085) (lf 1155085)) (lf 855787295844221082) (lf 16644907236) (lf 136354743648356)) (node (node (lf 10201784466) (lf 1071971072872398928) (lf 10201784466) (lf 10201784466)) (lf 1630279) (lf 141303956185305) (lf 1103496269726875696)) (node (lf 14966841503) (lf 15101206735) (lf 3195163) (lf 127555697704968)) (node (lf 97318390243469) (lf 1013431976714764496) (lf 3457393) (lf 8559982885914686996500))) (node (node (node (lf 1302673) (lf 882806693175001126) (lf 1302673) (lf 1302673)) (lf 8523341883) (lf 17114718439) (lf 126456722931776)) (node (node (lf 1269787) (lf 972886384317087812) (lf 1269787) (lf 1269787)) (lf 7046995977) (lf 2007229) (lf 127557845344360)) (node (lf 11476983971) (lf 1794139) (lf 3391789) (lf 999913472794427400)) (node (lf 4228243495) (lf 13134568226422340206660) (lf 3441021) (lf 1071957876316946452))) (node (node (node (lf 11879456909) (lf 972886382572257322) (lf 11879456909) (lf 11879456909)) (lf 175926223028256) (lf 7047094321) (lf 9371981919621785370682)) (node (node (lf 981886983952629915) (lf 8560226109981379395658) (lf 981886983952629915) (lf 981886983952629915)) (lf 14832722117) (lf 1148553160883421374) (lf 101165136265224)) (node (lf 1324114368627269666) (lf 1810589) (lf 3547567) (lf 7453151215494289850380)) (node (lf 11215908654132681342992) (lf 131407277777123) (lf 102265050841116) (lf 855785094336987158)))) (node (node (node (node (lf 2483101701) (lf 7674728324857902694426) (lf 2483101701) (lf 2483101701)) (lf 1531963) (lf 7047274597) (lf 2031736)) (node (node (lf 86321931657363) (lf 999906881764573252) (lf 86321931657363) (lf 86321931657363)) (lf 13624729795) (lf 17114800375) (lf 1103490771363348516)) (node (lf 4228128799) (lf 14027448523) (lf 3195149) (lf 101166210138120)) (node (lf 59926672416811) (lf 1144037465621381278) (lf 3375461) (lf 972885281047347212))) (node (node (node (lf 95118293082253) (lf 118760543928352) (lf 95118293082253) (lf 95118293082253)) (lf 12685107373) (lf 15235375275) (lf 123156845821996)) (node (node (lf 18143619768341) (lf 1044957171689521246) (lf 18143619768341) (lf 18143619768341)) (lf 126457663250626) (lf 9445854497302812360888) (lf 134705745166440)) (node (lf 53330676293661) (lf 14698569875) (lf 3211553) (lf 936856480001851400)) (node (lf 792728653582860428) (lf 1153045214430691536) (lf 3375481) (lf 882786895388737556))) (node (node (node (lf 1695903) (lf 118759605190694) (lf 1695903) (lf 1695903)) (lf 140200686117039) (lf 17114718383) (lf 126458467762266)) (node (node (lf 10404368998033204142098) (lf 972891881875308612) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 181424653688898) (lf 69826438225983) (lf 76967961526280)) (node (lf 15235113123) (lf 122610379350219) (lf 3309873) (lf 1044957166320730120)) (node (lf 11879702695) (lf 125909316706469) (lf 3359103) (lf 7674737328758622568468))) (node (node (node (lf 1204243) (lf 118759605272624) (lf 1204243) (lf 1204243)) (lf 106115691389105) (lf 1007715) (lf 134701180551176)) (node (node (lf 18143888236565) (lf 1071984269159415912) (lf 18143888236565) (lf 18143888236565)) (lf 14832672909) (lf 17249018081) (lf 1044917583901540360)) (node (lf 15436464295) (lf 6510338127) (lf 3342667) (lf 8559955859918876213260)) (node (lf 105564995961004) (lf 131407277777095) (lf 102265050841116) (lf 999900282413105174)))) (node (node (node (node (lf 4630618117) (lf 8560226083593100328986) (lf 4630618117) (lf 4630618117)) (lf 11585104751532957909018) (lf 8121032805) (lf 123158187999296)) (node (node (lf 85772108734610) (lf 118760544862278) (lf 85772108734610) (lf 85772108734610)) (lf 15235375299) (lf 2039929) (lf 1103512761596231716)) (node (lf 4228112407) (lf 13893198023) (lf 3162383) (lf 118759067353096)) (node (lf 11068532859376786292772) (lf 193520556818512) (lf 3506533) (lf 828744804740546580))) (node (node (node (lf 10537246853) (lf 828753601907441700) (lf 10537246853) (lf 10537246853)) (lf 12684992669) (lf 15168258218) (lf 105565599039546)) (node (node (lf 101715094462613) (lf 972886383914434622) (lf 101715094462613) (lf 101715094462613)) (lf 5436399685) (lf 1040507) (lf 1103509465208782916)) (node (lf 1335331) (lf 6375923735) (lf 3211559) (lf 909835981346619400)) (node (lf 1433647) (lf 15504023779) (lf 3473785) (lf 1044916484389994516))) (node (node (node (lf 1140957193) (lf 7305766428382346068006) (lf 1140957193) (lf 1140957193)) (lf 864796144299262110) (lf 7449976913) (lf 126459138850916)) (node (node (lf 102814874558611) (lf 8560289157077627813956) (lf 102814874558611) (lf 102814874558611)) (lf 1695947) (lf 141304358887615) (lf 792714901499052040)) (node (lf 94569074278532) (lf 999920078253867162) (lf 3440955) (lf 6051198665889813790732)) (node (lf 12819226795) (lf 1099004218327990436) (lf 3506559) (lf 1044953870738718740))) (node (node (node (lf 10403094675) (lf 1044953872617766960) (lf 10403094675) (lf 10403094675)) (lf 869299194305118384) (lf 2007267) (lf 134704133701640)) (node (lf 86322065875085) (lf 120959836651660) (lf 3195139) (lf 891797393312530440)) (node (lf 1342097980676988962) (lf 105785658228184424664121374) (lf 3490133) (lf 7231817308207136849932)) (node (lf 105564995944592) (lf 128108608413863) (lf 8486529180390187106332) (lf 1044953870872936470))))))
set_option maxRecDepth 524288 in
private def p16571 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc1c28f4947802600b22d3c027128e169a4fcc27b09a527de1e083da93eb076c0fa49f383b607e24f8c12f04bd27be129805a93db076409789be926304bc49849eb80fa02ca0cbc12b032d27a6056800d0569279e01985378a2e14da4f2c9030559276e19489da9263079c49849e3864a0aea4f0c3c1087d277e14789dd864a0ad24edc4e513a11476009805f0a392766028804f04bd275e007816493ab06cc26949d38926134a4b0c51f12c127460f3845c93670e9c199499388fe10fa4bdc97b04bd0ade19382b68a9701a40e081930a9525ee0f384e692e3016412f496d89ca079c1324969825602c24a3c00b014524ce287802c92570f64494c28f055915362a6817e8a97050c00b817f0a9600b228ec0310a3a05fa06ac19302860352262c4c5124b15b41374903852a0a4c24844df83ce137c13245d589e22492131c26309b1174e2e785d18b220e7a2e6c07d0159172e259842c81ab070406a45c5801224a22dec06112d916c608a89688b5707244b845a9898625ea2d3c02702bd168e25f890289b312fc26c421d898608721aac4c106a90d4e26083528443130c110421f8986087a26dc4bf09b5164e2de85a28ab316f42ac45738b9a172a2a7c5cd0a9d147e2e2851e8adf17142b9456d8ade15b22c8c5930b21160e2c985828aff164c2bf45a58b6216922cec5b10b39158e2b185aa8b17158c2c545898b1216a229dc5a70a7513162ea84c48b9f174c26245cb8b9613122d9c5d1098915962e784c48a73019c29c4547863226ca29ec4c1132514b62498946897b124c25e44fd892624aa1eec49507b912d624984b487b712541ed43e1892a0f821efc49507bd12de24984b68977124c25d44b9892612e2055c0bf01550ef614b8932843713cc269419783ce25e206ac56502fd000e0358113028a070c03c80bd002a16cc28585c509fa14b429e8547000603542ab817f077a086c0cb49cf817e25f24e6c0b512f914e629c802c81ab01e407b80d4820f0f240084105820e13440824285838a01ac13581ee84ff0a14265827e8aef158c2bb49cb80c6066c00e80309393002c0b849c780de07f24e2c129137d14960f28170809b149402649c380e6270618c805a937f01cc4dec31b00b526ee00580b292d725ac01a49b983b607f24dbc1d904cd26d602d806f021d26ce1ff82ba93630a3416d45c780e626ba2bac5c70ae926be0ea805a935b075c02d49ab80a601640fc49a9802600d24d3c05303f9152e287854a8a5314a402649a5832207e223dc04f00aa07e20cbc19708f5268e02a81708a3f147c026416782ce05ba2a9c50f0aa5258e00b802c92bf01344af813c89ff000c026896309fd15362c4854c93430164199499f825a02b24cec149037102ae03e80aa933701f4050496b92d601324ccc14902bd1486290804c8a7314e409c49978a1e14624cac21902f9264e1b98352931f01544c749918bb615762e6855c931f013c0fe41af80de06ba4c6c31913170a3c15a4989804e028228ec54d0b1214724c3c1d703f906be0d781f8930b075c0b849838946260626285b90b9a172a4bfc4b3042525f603e80ae8a0f141c2bf494183ae25522c2c5cd0b0916ee2de85ba8a4f149c026457b8b9a15ea2b2c547128207ba2adc26d0aca156a4bdc201049e087a4bcc31d00b525de194839492eb049c13340ab825602aa2a4c17f009a258c2a4490b8b8a151a2dac05700b2099a2a0c5b50a8114e629c850f8b6a143a2d9c0150059145e2e3851688f711ec262890b0b6525ce47f859692e305142ab817f0a7e25be2e3854892db044c07c804d006625ae28f85c50a29148e291804c8aaf05140b74317862e016a280c5010aad25a600b806701762566016804d12b2142a4b3c1e302e114c62d3853092cb171429e452f8b8e14ba4b1c5c70a41258629a813a92bf256429a452b8b8e14aa2a2c5010a89059e2a2804d0a02149a0b0c161000e059a4aec08501e5256e0f7804d0aa225662e2851e92af078c4aac14702e116be23985058a0a16ba2ebc9010941172614782b88a130024007815e84c7175c28485c909890986131805504c105460a881530921253e11e894e8a0f141c2e0456980720c02281c5bb0a0615a4136495385660d024a8c059072d17660a680108acb14242b244dd897e13722bec5bd0af9161e24b84e88ac3161c2c985608af315e42c0c5d90b01253e1b780390215243e23f890e929b08f4269494b83be063a4a4c36705c60be24a3c4f1096d1e5e3cb819b10f525160a481a7031d250e12a822e897b13dc25e49418b8a154249fc237046524f60278053072124ee192812d072124e627a89378476134a1f8c3f107f6124249ac12d0165166e22183d3098a166c2de85ce829b052c0a6849092670c7c15a49318652016a497c083067124b61b582fc9257126425d4929801a028a493c36b0601249624984970971248e18d83329243125c24d8426923f076c22e439386320ade14782b6871f0e4c02b838e923b0c64199491b86320ad248cc4c504da172c2e68566922f120448ac36f122708fc26949118902243e11e890d86de134a485c5d90b9124260a7818e8b3317342cc490786d6134a482c40502f1240e25184db120316dc47fc5d90bad23f604680ec91f711140f5847491f3130c1008245043905e60a781dd02f1067e0f58445033d) (ReplayFast.packedGroup 6 0x111c2b9456986de15a258ac2a506752bc619f8774944f095456d458381ce09741af848709d50f861f083dd0556289a2bfc5910b0615fc1bc8af0890308e40718480853f125c273429d853a0a7a240c35f0902134a589c34710ad2c4619b80e906bd106620c84a0924b24942f04adb95b613aa587c211018d2c3602081b89617015c1324b0988862a1a4e9c23b13a52c1e2788ae2945316145144af788862bda582c00d00120282581c49309ee134a580c4f509cd167e2bf859e95ff126c2094afd8896106c2d14afb824a02140764ae584aa2b9257cc41f08e52bde20f898295e710941df8af28b3b0eec20b84430b3927e621289f895eb12cc3844af3893210223e7c7cf08ce1f2a578c33b06820afc1cf4a6b94d61caa577c00902c92bb623e84d293d727ac0654ae589ea2b92575c2ab02ba0f7a574c44b09b52b9e25f898295cb10d42764ae3892e13aa4c8c24f0b52264426d4ae1897e260252ac13714a92a261b68a88950f10645434a9586562a5255bc01d156d1be616486f881b3047406c4a7f86ce29fa4cac1cb132926c618589b095bf0da456f45938252164a560c12915812b160378ac49573006c55c4a3f882e28fa4b6c12f12d926a602f89a8928708d44a141638252058a39bc4f10e6d161e2788586921307744844adf81c60d8256ec32903c2016a56dc4890459141e28384a495b316ec2504ad784aa13a256ac1d702ed2b4e0a3817495a3110c1e74a0f817a005450749eb816227ac066428583260a12567c4f309d52b3601380a2952b0b1c4664163811a2a520a4c14902c52b2e032830912d5175e2eb84d895930fdc54c45dd87f205da2c9c32106b60e522acc3c905c210e223cc12b04c9082e22584db0bba15642c9820b08f20fb2563c4f505012b160d2802500892a1e1dd8a8709412a6e1f58a9a95870dbc0874a5594aa0e82560c35b01d92afe1d6833280630184018456b892a24da138c271074216442b548d183d609c2466c8cd059a0b3c47348cd919a0b4446846bd859e1af229cc1150a712af625082470b712aee1b382fc875b0eac1d64ab981fa018401943ad875a134a37cc2c50df12ade0cd803493f30efc1ed427d84fa27e255ac44b1567093426d4ab18dc21f2416387ca948b04dc1d04933828a059a2abc1c90aad201e52284a28f170dac1db427b84f627f23c0c3c107b91cde24b84b48db31b640cd87148df30b0439b4411877e0f72206c411090a103236ec2c31125146601989330a311b6e36d880701f61e2a36dc0fd01ee1e0236bc2e308711b5636a86dd0da603e436d46d58daa1b5c07d86f88dab03f407b86d495571ecc392452d892e14b23f2c23915551ece16382cd111d1bbe05b86ee8f3f1ecc05d80bd0f3d1ece3d980b90fc91bce37980b70dcd2abe2e884dc8bbf112c26c45d18ba2177a556c26d0ada1782521c23f14852aae1b480e302111e8605d80bd0f4107d60d081f4955308d41414aa7877e103a552c953073e16042c64aa38386059a550c237045d2a7e1b4810e953b050454dc1d102dd2a6619382bc952f071c0318522952b0d64079415182a205c2549c045152308e448640d986a20362547c1210a4d0a7e14f8490951b02240594a8b86620eca544c23f021621f403f80f2950f16e42cc83ce950b08d42694a838936139a49bc4fb126d2a061b683b2928b0f044f08945087129fe17182fe94fb08fc02181b894f71c5c4278a798586214253bc24309d129d61b7823d13a713e44e94a71840e1242518c8ff09b5200e1b782fc8f6b0e4427647a78f661e9c07c87668af3093c2d14343814e024c1a1857906790fbe1f784908b6716cc28284708b5f16bc2d9459d8b6616741e74787898615ca3bec77d14e21ed407d87868efb1df44014a25944a15923d4ca3106750f4625085b90b3215cc23b83d08efb1ea407e877c94e303dc07c876882af075c538415582aa055c2484a738382149a538c14702e529be186851e8247073c091852294db049c11480ea94d7225416688a894d30c9c15d4a6783aa07e2532c1d50342298e0a4818e947f110c51f4a618056279252fc1eb123129762398a5b8a0a16fa52cc20f0971295e1a882da94ab16442e74a5383be016a528c08b01e5293e01583d902c9293627984e6949707cc11d803b037129260e08143032605fa519c125010a02ca18fc31f1465291e093822903be097a0ffc229129507de0ff805103ed291648084dc94870dbc021810e9483185c20f8612947f0eec1e84a3d8b22177a2bec57d0bb902961b683b0813f0294002809e94770a8419d4a3983be09924a2c1e1128928de194845c946b083425c4a33852e0af2518c57f0b9d091e2bd833a8443091c1104a2f831224fa516c3c1087128ae1b382e306b928a62c7839e944f0f140084a258afa0cf2511c5b9094928861e283c30021287e11b84d2943b062421d4a1b818a042250cc189045926064c084a492eb077c1148974942f0c3c28f4537800a057a09cc36706c500c609c85370061285624a816494270f1c21c4a1180c6007c4b5487d86da043a43dc87d058621ea1dac125010a03aa1d7c3b509920eba507c26b022e14e2506c0eb01de02341ae4a0b809e07e2083c3cb020d28261a78390940f0c6c1cb4a0585360a642484a0383b209dc4fe4a0186320af24ffc373027527f603981fc93f7)) (q (ReplayFast.packedGroup 6 0x2ec056875897bf0cfc5ef4bcf825e139421a8bcf07312fb648d877097d70e9c3b94be9822e071428f4be78396148a2e3c1c303921d942e3876297cb0c7427283a7072d2f8e0c9876297c308ec0dd4bdf81661d625eec4670ef12f6e233877097b311bc3b24bd7822e1d7246bc9550ebd1e9e1de876c83eb014c0ef81f487eb045408983f50eb11d3623287768e7302c43b380c30ee519ce3ae811307eb28cc3ad43ef87ea0fba338c6710e720b1c46b4671857e0b0c3a6466f8ce61e9a333c667048a19ba336c671048a19b2332c24d049e19925bac24d0ccd24fe11b893e8bd717ac04985f493ff0da45ba453186de0be210cc2190301028e01480a281af046c298853b13fe035a5eac3150b612f4e24982110d6d2ef60128bbc96a312d45a884b6927f24fc093822c8afb15f419d473d858e0afc39e4bd1800e003c156499b8052266a3e9c36d0435158616882cf0fa50d562b0835494bf12242468408919b111452f47ef904602ec3f74785882a0b24466477d849a1df236dc6db0f092f3e1cb836506c50b6e299857705b52f3607c813a978708d41184ac189360f1c5604b2d801e00341034185847e2f0a074c23701d2061451440e9802203a459642dd83e22e3451882dd12592be62218af8978f1a0c5e386c89797079c21d49a9864627424cbc99713512f0616382cd17812f2616f843897832f043624bc7858e1b124ebc02b13ae0ab25e2c495092610ba5e1cb8d05052f0635f802b17792efe0a081c302dd2ef624a8928936b133426789b496f70f1c21d4adf878e113c21d4a7784da112453b4ac1889e102252dc4c10ac92026227829e900b0b8c56f47af86520c84509455382522dea205c49b089e102a10ec55312c50806127820104391dee0c48231045a12340458ac1087d19ce33987af0ef5200603f808306bd19ce07e877a8ccf19cc12786668a53045c03685288f5b0c6415d455b91f209142ad478989ea2e24275477f8efe03ec07b87888eff1dfc07e88048f0b1db43dc80f90f591dee3c280f70ef51ebe07d88008c631efc3bb80f90f5d105e5dd84168c5f03f407d8808882f18bc20b863088eb296c23a4bbb883e106c31645558a7615523fac72b01761fd25dcc0b501592ede11e810a82ab05540c74bb5824e08a45064bb38fba0b1c3ed479d82aa252a2a9c55303dd087e100821e8ddb04b405846df8f3a1bb436f40d58eca1d7c06a876296db003c0068b6c976303e400e8032975f08fc5b34bad89ee0eda5d5c3bf084a0f725d4c14f03ba05c25d3c36507060d7a51fc1e502ed25ce5748973147d2e962b0835297472cb4042801097430fac1f388a2973f08e4117848315212e7603c811301ad1e7605e80bb0f392e6e1e0843a8ae315ec2b84b99878e28725cbc0e3047208ba09cc2e302712e56513835c91b70b0c46d4a5b94b612825c9c0b9016e1c4a50cc23714312e4650e818916352cae27a8b2a96c7010c5b14b5986d22d625c7c4fb15012ade0318ab695c713c4571466b897e19aa2a1c5430a2200b4000816e971b07cc0f8805a970f13cc1b28b8695c7125c27381e715c5116e24d845b09d12e2e1c483b281db13a40f08b250462022c0764b8984b2095c02d4b8787060eca595c235165513761ba84dc970b2de40fc4b83890e12240474b7d809e2df2376c0bd016e1bb2297c52f0a1921f611e887c97030f140ad83dc9313043c085807f13111e7e00880df16591c261bc85d28ddf1e7c38486ef0dc119ae26084c30cd52dfe265810e96fb03cc0854b7b825e08ba5bcc1d503b610ea5b8c3c107ba2dc45bbc02b07b52d16246814b16891fa6092808501591e8e09380f28a6f002c29b46f585220042374c6f50f7a1ba405d87a28deb2ddc37a80bd0fd12dde05b80b90e212dd606e835e8c4b1874122862496e702242484885910a22aa5b8c3c1087e26641ee4b6f825a032a30dc24d049e186a457c1e502e5221645784d711092db6103890296d700a40504b6986d203741b14b6786da2c0a5b2c081010612425b1c36f05fd2d8602d803715112d7e1e08189087e08fc021836f15d60b840dd815b0022037c08549ef89c61242128c25113dd2d7620f824d0b452d6e1b683b696b3038c1b14b5790ee22a423388b496ab014402782648f2f1e5c4214a3589ee0d1451a4b538472097406d822e96a30d141074b2584b62c941164a3186620cbc02d4503883e140a28ac56f0a2916b651885ac969f00fc56145678ae6159c4684b4d89e2161c1948ae2969702fc0844b4986420e4252cc49714b12d1e50282bc968b0f6c015815e968701640f087b496830ca41c847b589ea1ed259fc089015d2cf624d84e89677112412185868b5f07ac2d74a39846628e4117447383d611ca59cc1eb0d612cde005800f0671181630281eb0c3d1696029839687db16fc2d283ec966b0cac1b8839e8a0707ac2814b33888a260a598c8f1107a0e7447a4a29840608b229ec53d06e628a2597c37906e61962596c22f0407080c1028010965709541404b2985fe2c9e038833294b313c452c4b2583c213a22e8c4f504aa13aa25dc425097513661bc85d109b12ab655684da881f103c2058b23864e0ad2590c49515212c7e067835495cb02440678108853f13c414f4a27846a2b9427a8a26963b00840224b1b891a08b258cc24d1231140e28184a0962f) (ReplayFast.packedGroup 6 0xcfc3ac80c3015907fe1478ac883eb0c74342807303b609ea08fc36b0665023e1ff8a6f02e5012e079875a809301cc28040478256011c0ed89be808f1d74369876500921d84047876904d61b4c04680bb008e012c5fa89550eee1d7c1fc821d02f22f8a047c303025613945fe40498176011c024804b00ee04ac104876912da09a4047839b17f2276c29d83e30a85023e2728303072d02360f281e7050a1d8203bc68503ea1db4047875b0116023403b831306220c2c18287790eea1dbc3b88431092213845f5859280ef09cc3ba80770a26072c4bf87710eca016439c4077880e1d64299811f0ec20a5c3b481f50eda09cc3ba8589023e1d84047875b00ee002c49981670ec6050411481ff148e1d7c532819104d2256c3b2458987c60fac5fb4297880e1d644ca811f93920a5c0eb87650396101c3ac81e30ed2047c2c4497f82560174289805b06361dc22bbc20917e21da2047c5770ef2101c3ac81f50eda023c1948af084e707d43b680d9880e25fa047c1f50eda101c3ac812b019e15dc3bc8985011e1d8410487690ece2bc4006800509ca25b41338273040603641194a5f84d61d724c2c5770ef2023c3b084070eb2079c1424577811e1d842038759023607d43b6807707d60c4c2bb8209130a1da22bbc1f50eda101c3ac812b0aee0174289805b0ee20c6c578457783ea1db4189808f0ec2101c3ac811b00ee149c2a28a9b0da6029e00080a712b1023e0478297801605d2047c08f0eee0fe41f98ba90875023e20381f5019e105404781e51391023e5c18a5f0812122c04741f5880e1d6429982970ec20034203875904121da403b857707c62f3c4c2812b0ece2f5c3b2827713861dc428989330ec6059c0a0875f03ea0ad25ebc00d16461de4006846717d926160ec81df0eca1d8c0e58932852f15dc005840507fe261414b4bcf801a0c0c15a49ed8ed2294c3b14739880e1d6409589ed00e61da44d689948aef003415c4533822a1d72203c12b0e71100e49886d285b7280c3b3428d8806101c2484077837e002c0b8876103921d8c0e7876905b608a414681d10ef204ac03b877501b313945e78337073101de3b081c90ec607443bc84350ede073c3b482db04521d6c10b804b00ee0d4406c85330aee0b6216dc76103861d9409581bf051a073c3b4805b03921d8c005894b03e6097a146c761039e1da40df812b17ae099c0e8877906461dbc193876d051a0ca43ba81c90ec6073c3b4804b00ee085c114875b06a20b6c06c4bd783a211543bc45c783a21de4095831d0b8d2ee6273848508712afe5dc875894df003c15c49a586120c4c3b889a393861db24bcc30903a6148a46bcbd70ed114060ed897882ff07340bf42978eca1ddc232877882571b4c0958771052e1db402b82cd0a01172e3b385cb0ee5144e036875c852f04ac10cc771029f0b1c369412b8da6053c3b081110a261ddc10c8769025e235c3ae877500ce04ac3b682970ece280c4c687650ed6070c00c8958852f0c541868779052e1dba095c2190ed204bc3ba812b12ff0cfc3ac42198a261ddc0a787610222015c0278055039e268c3ac812d0eea1d74033897f04321d9455f8a6f0a6a2692537c11114de147c3b7831506221de43b68297852e2b2255fc26913f908664bf875d00ce044402b804f04d608644d2c13d07360cca10cc97f13461d643ae8067025a1dd40a78761039e044429a853b0a3e150c18883e304321db24bfc5130eee02d44bf87729347053c4cac2090ec109ee3b3827b157e1dca498c0670eb9144e2898bf291af04ac3ae80bb0eb1144e02b82cf0a03262c3b5428584121da210cc30d063e1dba0e5c06b0eb9054e0348962829f1b4c0a7805517f6054c0a7875d00ce04943ad812b0ed2013c02a802d0a16144c485850102e22ea409f81470ec61d7c1428995134a1d920a9c055002e235a0a7c75d0eb21b4c03380bb04321de44d18147029e1d7c3b18017005a144c28089310ed2054c14281ca84331b4c5f3821883971ddc0e5876497cf1dcc05a8be70eee25fe4bf8766980f0aec3b64c0586260c3c3b683bd0edd2f9e16482cf05a21db43b5898d0ee12f5605d875c843301540b88ba9028e1d8c3af81cd04322f54369421997521d8c0e6805502e2051c3af81770da6054c2d8877706260ffc3b641cb809e01541fc89f303fa05e45f04153980a054c3bc86d300ce1da4088805512821d7c00b8a3f02e22ea40168405027e1d8c285850f0eda072c5f3890b06221dd409482190eb530160a9877900aa1d945fac6d30ed209ac0e2806712aa1d7c10e81930ec624145f9c2c90ed906860d081f882a711244d18153029e10ea5eac12f0eba2f543ba493197ea053c3b181470ebe003c54c876d067e1dd43b98931025e2fcc5f28074980707343bc81c10eca2fd45f94c01825602ca5ffcba90ec52fee05a8171001602ba231c4630ee129ce16782bd051e1daa2c4c3e317f61dc40ee876303ae1d940f28779037e29cc2c4844d00b2015426a84d70eea2ff65f5839697f7075c3b281e517b92fe65f7813c97eb1b4c202876d07f20b243bb4b73810e2dca0a1c143039205ba5f9c6d300e61dc43ae8bf30ec201445fc876d17ea05ca5fcc6d300e60b1c3b84bf793b61de25fac00f00a60af25f9c1c90b62082418383090ece1da43ba877917e309dc4b64bef816a))) (q (q (ReplayFast.packedGroup 6 0x2920ebc36b03ad1a1603989f488170f1c205467381ee2e722ecc36b0bb10c1e27983068ce304944ae40ed84b603b22eec2390f3d160e12b8b4289030e342c1436986d212022ecc4fb1515172e1de898d05f9072e1ad81ca8b8f009c2ec459380c22f3213cc12714a509d613a827909a505fe338817f119d1626555889c8413121424682088aef078c0bb455786f22aba1acc48f090e17441ac8942845708ac58682028a9b0dac10d454794ba12821a9c33d15ca0d4a2a2c9890379150e230826c8a831254269417f82fe239229cc7ef0e4114ce18e83328a4f0e34293836106ba049c24384ee8a4f13245dc45138a26016c1c687888a270e2c22a8b008a0310fc21c81e108b9118e01482ac88b320843f680bb0e2d10360958407891604e21fac11502750f3e05d853886830fe451f430789360e1c22c84e6860b16041a0430381d603c4094835c85b7281415a42d983c627c214bc00b001e0f8415642858052279213ec97b09d509ee1868a568433159423b83ce8413281415c41f5883a108431641dd870a27fa0ebc47d126d0756007818f03c2156204dc189046e06ea004c00d0012026a0e7c4d10501072e0948b48835b04a4079418189f608f4140417f8ce20b343a1416f80e6248a0b3c7f51055053e2248b9a8287025c5214141831210fa095c2e3087d047e038804481b302d404f86ee81ab08f414140d389922dfa053c1270209023e03689fa80ef1174191843e808f08e4023404b80de06945334047807e1e7a000c0770ec2101c3ac8001008e012c4a0875f18062ffa025c6d30002011c3b28075038e012c3bc80d90ed901de3b384070002073c3b481c30eca09dc03b808d841e084425980c880ef1b4c00085c70ee20b443bb404b800207043b181c70ef2070c482876080030004046804700ea012c3b780770f4d012e2038759061e0c34025408d8002101c3ac804700a204ac03989a50ee21de4183808d0eea1d842bb8766811b01dc3b6830706121dd43bc840504f501de2038759060a0c4c1888771009703543bc4001880e1d643698bd5080e1d6429980010ec2011c02e86d300962562000c4070eb21b4c5ea84070eb214cc023805d00a61b4c29189590a8200040b782b307c6301a025c0170ebe051c023805102e1011e02387710da6012c166876a8097029c3b6828f014e1db415a80470ee2029c3b6811f064e2f72023c0a70eda050c046876f014e1db418c812b0282235c5298763011e1d840a28047023e070c03b85570a7e25bc2ba8181042e0b641a780d300950506053876d0632011c08f808f0ec2070c0e5812b029e24cc0a089ec829f029c3b6814387c61eb20a0c047023e023c3b081c30da6072c03b812b02ce00041048abf12b1023605387a6808f101c3ac812b180a1de40238775060e0c343b8876f011a0c5a023cc050ef2101c3ac80a70eda277c3b58141008e1dc20a0c2cd0da5029e05383f50eb9029e03b812b0166029a091c3a71245029e3ac811f011e1d840e186d30396048c3bc83eb0626029c0b34123829e1dc436980d9859207d206ac0470ee9023e08f808f03ca1de45ed808f03ca1de408f874d01aa151c3b640d5811e077406c81e30ed2047c0e581e90246297c06a4123828e293a06cc2db0da5023e04780d90ed9023e04787710256270206cc08f0ee204ac06c89bd0ee9023e08f81e9011e2f643bb408f811e0a1208fc76502461ddc0ea811f0ec20ffc56a411f823e1dc4289876503aa075c095817f135e050c1818325064e1d7c3ba877902822a740e88545035a059a0bfc11f0ee2144c3b281d503ae04ac3b181c90aae15042a2817f00b60c0c19285270eea06b63398a8f0eb105fe28981db03b21de43b488d712f1050e0d08764823f1d94095812303aa0c644d68761043226bc3b181450666047c0fa877903ae07dc0c881430a7e25bc0bf414383ee050c3af81ad0ece2c0c108421983aa0c6413e41d584320a5c0ea827d823e09f2201c11f126e0cca0eac1d508050b6e161876a83ab1b4c4988123052e07d43bc81d10eda0c4c16d81fd03ee07540c888d70ec6149c0a2854c8807261c3b04297850a1dc210cc76d0432016403b812b137e2f7c3ba427d8d0a09f43b341d783ae1d841f1829713721de41f5876d063e100c3b883930632047c17f4403852e26e43bc81d70ec20fac3b683e30da60b342e4876a852f075c3b083e302461ddc14b89f303f21de40ea83eb0eda10ac18f89e0852f048c0eb876103e2100c3b886d3052e048c3bb83e3085604ac18f805b081a0c9c3bc440d889228b2201c12b03ea1de41f589a283af0f8c56a412382460f8c2c441238a021de420a812b0b12075c3b0840d0a8626bc02d8763080607642ab87690a821b4c167876b13be3014091877483af14043bc81d70b261db20ebc1d70256118a2c9c2c90da5162628087790da6150c5f98a730da5150e369812b00b20b243b684639386118a280c6d3025601240ed877100b60c9c14bc2c70ed906860ea81a0850b053c3b6427b95aa0c943b282bd001e22bc5ee427387820f7a0fac2730da607d43b287770ece09ec3b081c30eba072c03b812b050a0f8c1fb876d0ee612cc21782c30ed60f643af814102de25942858bef12c50a162e5877684f701442ee42738eee1d9c18e807702561dcc2598333085a0e9c1fb87750eda) (ReplayFast.packedGroup 6 0x2a6618f8a990879298e0c5805a92ff115c22a805a88b713d412b845a86af126c22783570ec50c8627a849b089e1d8c49984e9064209641c8435786ae24e24a5c4450886181a496c0b301910d5e1ab8b008b07160c53144ef89e6113c5bd8933124a060c27747e392fe102a2d7c4450b5d1ec6518892c8f4310fc21c845714c51bce3d086f289df0e2412f418f831e252c02a805908ae2394277470792d21bb427540ef81de049c09484ea8dbf1b7c3d8870701721f8a0eac10703aa00424f5c3290a0125fe4848ade92f30e0c4bc89c912fe2b4245dcbb30dd50996154801083bb077402d422d845a099437bc22d024e08ca336c66d0dee1baa409c8131175257e159889e91672dbc4f5485f8166031a1f3c05916150f961f383e510bd22961e481d583aa1eda41dc05100a61172131c4bf04c5078621f81e10871204e39882c3117d19a626084c30cd11ee609088128f6f0b8421f47ab86422c021a6c42f14820d323d2c2e113c10d361a688b28e970d443a5477f90760b1c41c466d8cda02f405d87a480031b6c36a82c30efe00043db80f90f551ede3db82c30f71219e00682ac8def2e4c37b486597520d045cd47b38f661c5a1f6c4f907d90fa643283e707d22292432c85107ca21723d9c851058e215203bc077087507860f0818e8e7b138c24e471980c2257a37cc71910ca0b0c43346dd8df21cf22c4c5890f661b743944aff93c629a414f4af595ea22523d9c7b3057e1c8a57ac72b0586227a578c2a50f51282e1438281136e0764505433d8e262bd43884219894204362dc85bb0b320862048c33d067602440864ae5802600c2568c487159d28162798a0487c3043c1f04acd89f62d6a4dec36d1379269611b89a484570a4c497410f8786043a112c2250455035e27b8b5080f701ec06b40ed80aa03b214bc007052d29de0358be8811f0464047478585a22f0210ec06904391dc624387708e83170c2b685bf0a0a07ac53b847284b7097412d805a89bf0db443e807f176d0436150810c819b032c60080cd00fa032a247c12709bd039e073874106c2123c2a9474181ce0d8a333cb750ccd18963b385a88c37186c31246f98f0a1be439982cb0e812afe45b815e955f12542a64aab818a0a02553c8cd0c012a7e11f8540953b0e1c02d410f85520f6a013c023004e043a54dc3bf154e0a3c207494d86da13ec4a64a9588361852547c2c9058a1b9a545c48d168a0f72542c23d153d169602785a48fe70a3c59146738fe602ec39441b9836a19cc0dc4a8389862c5a1c0c38105ca0d720c2c329030911a6260898084e311a4235827094e7113c20b4a6f846e2e42532c07f0139297e10988b294bb08fc52bc04306de042a527c4fb01a929362218ae6821b0dbc0864a4788a2114c02d44138826284a502c38907610ee61dc8ad093ff036c5c64181842606024fdc0f3176d27d61c3838913e7095c5b049af847e26ba4f8c0d304fa029c27542db965a0b6a3b8c48b091e1dc24f6c25509ea17445a084e886b30d645ca49c3814a270c1c489be93870db44e149e5826e23424edc107143927261c18a2a938713cc1db4413877a104a4e0c2e306c11d6e19582a1129110363ad88f9019e05ec20649bd868a2eb24dcc36f00722df2086c23f00862d8c08682d5163d26be02181ba935b115414f4441878e113c22048d58886260a40dc8df11aa0d4440d49a583122c6c0a049a3934608a409c49a385c604ac21e83c713b526565158805091625fa4c3c329072d26162788493152125fe1b382e306c22ed4095497b878e113c36b493186ca24c24bcc3650706122c242835d086225724b6c1070921258e2278b9892bb0e0c526495b84b6115c274494786ce2a120a7c17b029d25061b384d29267113c54149318706235a3cfc0df0f3d02b65b980ac879f005c1e7492b86e2112458048cb86ea0d4a461c4c11305167e2cf8ad090c7232c43183e9118524962798b3c8a0f141c19d43ed893212e21ddc3bb07d9239e1e3844f15fd236e36b848b14551d46068853c8e7b1cf43a888db11cd1d1e21c843f03c2055239eca950e7a1d1a482c6ed12d22c1a45bc3c5028e0f723fcc8b711460cfc3fc465d86d60be2329cb2f0cba194a476c309062a0c3c476441188220ab2472c8e50721240645a846710ed23961cc84f309d11dde4fe80590eed1d863b0850091af13cc1d848cf959a028c1ef48b982820c8c50e467380460592297c6730a5e1dea457c237031206e243dc07313e60c7420189b88feb013c02b83328cbb0dec32e47ef92922cd451547eb84aa1efe11a822c8f4f12944808ab28f3f025c082478391722e8442d47798ef204123bdc01500ce02f40164779953e19c2291c1c10a451dde03983328eeb13d412a80d48ee706245cd471f924a2ba22c6c87b0e3d0c16182858d073d1dc616d84128edf10b43c0476d885a27da3b5c4c1098619023b4c4430f0d1d9e32585f901a218fa3b2cb7913f91d8e2278a128c5f18bc3c680f70f051d862298a12843f03445d2821e8ebf00ac495455580d607bc2aa813c8ebb017c4a345a98b5218fa262c13709860914262475b848a087a336c7bf17261faa332c6650cd91d660438c008b27044c2c94473888a11ca3a6c12f17c91cf6162873c8e7308dc3bd46d380c22ec22c1c0550b05082623f82088a6701cc29940a589f6)) (q (ReplayFast.packedGroup 6 0x2edc11e83cd0062049c4ba8a7d149626bc0f889b7004e05940a58b44814b27fc45740318136007424f80a5079a010c521819104d203d40c0842f016a034c416888b0f2a045c01880130e5d034e05a80c5107a231c3cd8753022e2b92023c68d0d021a6c1e78690803b034c052809b003a122c023824b04861864308880706ea183a00ec09b047a029406980e70306007411e836f04a6036c0848b4b071e04c200ec09b047a060c04c80a501a6039c1e6816104d203d424f81df0316042c01c8ac30f3e0634224824903d2007413f82430b46186200ec0b5017e031421787ff107a211c47a879b024200740cd8030831b15640c6843a8317026c0698183047a02640c58051007220ec03b879f0ab206360c680108317029404d823d01a6039c0c584490c32194c2eb4183893e02941e6818184260d32085ca470315042623d825304fd034e04d836f047a042c48783cb01a602640ea8097021203840c1409981322d3a085c10b114a0f34052809b047a060436b844908a2099c0eb83710bae1862133c039150a118c53f410b814a12842dc809b047a060417186d70a020c744a482a10215011e11e83cb0792011c2ee826700522b0a133c3cb079212341b787bf008e10dc17f424b85c62d62124c4a70b7e141457c418b887610e40c58ad083bf0e544bb8bc881cf0dbc17186d7100a039c4c341d785c61b5c06e8a470a01034e04d818309160b8c09c8b6901c2034c01f81068303129c2dc85850af6026c1b781811506075a0c0c6430302192206ec36f05c603741b041d78c6e18f446586348307110c33589808303232c320410b88862a1c31d8a830c8d034e1b780d3176e01fc5b58a7f01e5029604d836f014a077c02181d7176e042c0948181030627ea0efc09b079a13ec1b7823d09a6244423e89c902160e1c1c481df00a200e4198856910fa1ec401482e10559077e5c4897f0f69042e5c785d9065e1e22052c09b093e0294085418186de010c5db812905ba0d6c53e8a4f03be1ec2052c36f008613ec4878bb709be290c48b8183014a04a412480f305ba293a052c4fb047a28ac05287a315560602085c4a10b7e14142dc85850af6110c04d84fb06de08f424f83cd09a6042c488837104ce09e4121824a84f3120c11e8553149e2e5c4d5839884cf13ec487823d06de134c50582490426293c23d89ab16f210bc4da8aab0d99092e403899506a61962124c12f04ce077c5e5410b813613ec487836f047a2e3c2ec832b065e11d423881e90892293c21d843904f20bb40854201840207c44e1400f801e2bba100c0a5149e24c43ba89f483c325fc5e4411f91820fac430410d95be2ea4205409b883e047c25081e10136080408684430942170c2b685b70b0216fc28285b909aa0f442b981590982010432586350a0611cc47d88d10492092c18481370a52162c2b1837f12a61132086c5bf0a0a110c086825b85c6252453f832b00e211c422488db0a4e10f41c58a628403026c08f84a10b8615b42df850503c217e42218201118617ea100c97905c6128c3b185f50cb623ec3ad8b088137047c0f0809b08860d6425085c10b2216e44bc844304321da415086430c7e252409b832b0741026e4f285f6808308dc0c4809b008200ec3db820314521bdc12d897f05be10f20f0c11f040212842dd8a4d0ca2110c0f0863d0946296c32c41e1894216fc28285b90b3211cc0f088fb08920d9c171832b0dae0be415083b88403047c25085b90b6e16ec2ae88ff0402101c33584430ac9101e171840d0c922d7445c88648403194431f85a9088e080406784068903010415644478c4a1942116c1890459078625085b90c4e2c5a08fc41f023d0436150810c83070dac49b848308fe094208fc11f0476078427a8b5b03c2110c10c82a103060d663b58982830713d411d82e3128229fc23e847f007610fc0c1851283c329345b984430946230c32c411f95ee29340f0863d08862af408f82a106b2230c31a4359846a13d41b3848106b2252453f8947071601c4241847d164a016a0f0c447054a086208fc219054212844c185c109861dac2c8864305c6252453f87ef023e122c00381e095ef2bdc526861916eb13ec11a836b09a611f4241825512861fac59285d109d204a421a8a310f620be4562828295ef29345b989790ed62bda5b9c64913cb130c46a48b98892284a2bcc4491731128e1718141134a122c4ca42518312286445c8a4b04a1080625185b90aba15e4100844902f610ea229c1891732114c11646278982189a32dc5fd0c76279432d44ef92c613ba3a0c7410c692b9e573861896df13cc5c547b787921eda4d1c4fb07651676261859c932b268c4ca4acd847a2b34555887c8f6b08f427a80d509d211ec4d5847d0fa61ed25b0c4c30c152d6e12a8b5183121ce456d4b4984aa08d4492c4f505050e06227892483bb0db41c081dc93ff06244d28bc314de0c8c4ff4b458312287449f8a4700ed2d0e2248a6e9683107c3034b2d83ce0a0a14ecb2d05392cf65b288ce93f70db426f89fa966b22a4597c2c70e552ad624f841290cb19243238ab50c7d1876261861c88272194209842c932f265c3ae4555838a09ac2aa4b1f89a206f258dc12900b52c363c0849f08591e660cd87989617113c5cd4b018ec610b2513c1cb144d2b4616f805a88270f0424d844f0825) (ReplayFast.packedGroup 6 0x11c030c6a1075a215a02fc8210e2e004c02f804701ea0e6c02e89e70b25007e54089df0f650026030804700121fb400f80f50736017441089e707e9002642b807d0182267c42c80090e2d01860308820808f011c427803300c629ec48e8854808f215c0238851069203043f68081067e2162040c0810066248a040c7b3008f00a43508929008e028c2e483bf16ca1264589407b8106020414786a10291011e01489290286011c29b802912520f040148929051e1a845b283dd07f60ae2023c029051e00440508857005224a40a180f504f2202c02e89df0182216402387170fda2084033807b009a1d7c2e4834709322a6a026c5110a36019c02e8033107e0a5c369815303fe1e3c425885d05ea0bc40fc88ed037e013213cc029125201fc51088cf06de03fc2e5419b8336265a02ec05d104106564c6885082930fc415c405d80ba1c5a004c07d16d6213c0098a7b059a0ef442a891b0fd2214c004880b01ea09ea02ec0bd0f82273422c4053810e02ca019c05d00a600cc4c5884e806700cc099c85500c70b3438b405d80661eca01ac90b149100ce038878f0e2e04cc3ae803310ba1c5c41080710f1e01cc425805d0a161434287856f0a2e0c541ad87c1032a216401a898d109e0b3c42d83f715920c7c1448853061a0b5a01ac7170026214453d8279059200a4031885b109200d455b883e806b0f640a481910069065638b8013086a214453d82c90052216c55b8035107e06440ca83d90292212221ac9df109e0e84167885a862b0c5442b435b8a1a145c55c43158232045c42c874d109904ce38b8821009e0d6a019c43514f604cc42c80731096071c38b80710f1e004c4108437077a214c18785bd101600cc3ae413390420464038878f062a0174039884b038e10d44278a7b0266246c50881910a1110de029804f016a27a422c435b816a10da019c50d0a2e142c039884b038e1c5c038878f0026208402e835b14ee147c42681150fda0214019444784522122019c0350066065407a8a6d10910d6e0278051061e214c1ad8a31127910d64c68851062601cc42581c70e2e01c43c78013104201740278447152e143c4ac877b016a10d422c41338e2e147c2a885210a2e004c425883f02662562223c821022604544058a330fd910de22c80bd086b17343e04419916e1492207c68b09a50ce62848537067104e6126844b1559038607083370271103624c84b484cb294c56e88e4830302d44cb414386de010c11f83c102860f04575823f1486295c03f8181135e09cc0c3826483030f640c0815a82870f740a189888647090c5144225847628640c48a6f134a1ce43db84890462292c1918789123e089203bc18900ed102e2be84dc880f12fc58c43e1865a0e7a145c06712c109ee145827b0a2a00ca1e8c7fd09661fea1ddc3bb08310f361e683d105920b1438743d1906a0b44386438f869e0e3a128c23d092a13d44864203893212ea0a0c3c115d608dc0c48a1d02821e9451482031352094422942678932099a1e7c3bf084a1264207895500b2079415a8af284c7095411a8b5f16a10576131862082b705740ad8010879b1dfc38941ef87d60c4c551413380d6066c4e5813303dd0b661a082d8831f063c56f43cb8e4e1cb41a886fa8793237c45e84d711c10dfe1bf82c1059e1c32052c23709ea09540528b50845b08dc24a84a307821dcc0c48aeb0f6e28a410181e7145e24fc11688fd13dd0f1627d83b885b70b6c15a43b9892a241a1d0c3f714d1018e0318522829b2cdc0a642eb85d6134a1cccb070b0e0e244bf43958e3a21bc161886c85b3161c16c829e86ff20bc164870a86b301644d34353906220dc1618710869b0014433430983b2161a170c577147e161a05cc7bb0e1e02e43f342df8f921b8416187c685bb262c44f428793c629a42734281863a117213cc85106222162133c425096d098e0f58606849717940f585e883bf08fc2a24143821e050c0ef42498722139a0efcb81002205741f041d7878a056c1ef41d5892613c448a41cf8d9e260a011c045000a008c1f04077878201da0d4c379073e28f42ef418d8dea0bf20c5c1a905fd042608487a8830b00ec03a4183897e18720c0c2e116c5052e2d684728243110c578411d865a155a08dc4bf0e1103ce22580f282170ef42e582fe821311dc58a84210b3d03ce1bc826281cf13240e740d3855a118c5a74099803a0f3424f842f083e084435c88d4812f27ac21c4031847e262200ec41f0039009e3e787c2803b026c00e802706de08f427a8aed1272120c04b890f122e010c5218bb700fe0264018828281331e8c36b84e51455025e27a825516a617440c284e8808f011c3dc87e0808f046c08e87f6804f026c00e802704b20f340b08097093e08f427a828704260dbc2698099121e03d45198047158600e40f08b88808f0a1c0628046813308f427a828706de03d450d8b4b008f09a40234097879a007401384f501360dbc11e849f04ee134c21786b6804f007427a809b047a0a0c013803909ea243c5c24027813608f424f801d09ea0a04109809905060dbc5618bb7012e009a018caed09d613a409481db137e03cc1ad82fc804f13d4269810715da120c5bc84eb09d211ec4e282fd05c610d43f580f2803b007404d804306de2edc013847f006225d413a8a7c804f026c00e804306de)))) (q (q (q (ReplayFast.packedGroup 6 0x207440c82c30e0509ee44983d9108109e6140831d05d21d8213ac38704c9049e0938129160d098e259858884bb125c1c483af041e12cc0cf4109854a110c084422581f22962052c255014a258c112425b846e2d42129c445026e159a03bc9d103ce01dc2da424f84b207cc5c4897f087610f424287aa845b126c2bb822c846310b41ee422d89ea126c56a8282845313d423e894084430c6c58d421984a6036c5cf404984aa13b40248b48814b095411e84f5014a062456d8a6f006e08c4094897e826312744bf873d026108165178189040a08c412e8132842f0d9c49c40b98de602e2104c99d037907ee1098ac683f3024c2f3413580a2268207cca750bda03e40fc820d0bce29d4049809f0bce04d430840f983f208342f38a7509f217b41a1837101f104d609a87bc80f711ec03d41f987da07ec2e4895f03f107fe47588dd05861d520fdc3ed15ea1eb453541f987da18520eec5f10bde16742f941d387ee277414f41b383b60c220aec66d0bcd05262618148823b093c08e410781be1edc54881071452123c21d4141828206cc0ae4093812617b20b3c1670bcd07361df8499084a2eac4fc8a9b011e2afa0d4c32d03510706252857f0b8104ee1bf813a836713d413141b1868210620d5c4fb1599069627b834511660ec20cfca3501ad06560688355044105f62bc8ab2812315ec2c2809082bb050c116414f88921dca0a5c44b049a052a026c41b094216e42df854f0a0a067c0a78472802f113c24d8017009905564a4807114fd052622285ce8203125449c40fd8fba0b343ea40e98fbe21fc3a9879b118e20f407e8a0e80bf1bf416086fe8037006c1c18b8706ca2b8c583805f1461038e20e84210bfd017e09389c080370e0c00d80dd12f1006e07480e300be006c2438ba714662c3a00dc0e906ca038c02f838309e613ac00d825f162202cc58740e392f213cc1b280e3090e2e9c0808aec827f1a0c09ec6c505861afa071c38309e613ac02f813d024e038c13e413d89e60e0c275805f06d2276400d8b8706ca0e0c1b083170706037202fc979170e0e0c279813d149e2b3c27681db00e6017a09ec13d17120e0c2ec413d865e2e1a09dc83910660b0c389413392fe276a092c3cf1755048e212840c81ff13dc07cc36b076103a61a58930816f02dc37840c785921f4204ec4eb0eb21242047cb7707b9020e04185091401020e50083930105021610483de81070a6c1ef408187860f7a03ec1a7133101ee1298aa880db0fa43c140658182266a031c5ed0c2204dc306406185961b8a02fc48703b9013627a8495089e116c499849b009901761988568809b2c2c3d789090ee20552023c4430c2500ce1b58b02805f2eac212810f079d00a60f5860c803f1834014802f0886007c30b803308d2183a019c4a50b7e14142dc81eb08860864150844315ce1e1c12d8602805f0574014c01f0c2e07dc10886ab1296260a00fc61704222d040fb841f02ba1aac222898080370e0c4ae81e7159d005e27a8ad68013208400b802910aa0e74036801f10a60c3408c80090f820174026808f0a42258429a896f01ea03dc09e880b0f6600a400d878f005e213c01982f7004a011442a801f002e0dc4351828f00be1fb4023885d1316119c22f8057109624645068ac503620c8a02fc0330052006c3c7802f109e00940228191010a2bec1da801101d2085c114813f02fa2122026c02f109e017c3f9885d038e0134425405f80521eca023c02f109e011c00b404d837e00a400d878f005e213c01986a103a607344268849034a0bdc13a81fa808f0cfc3f98850805f04cc014c7170052213c00f82cf14f6216c18c82bb07ee284a014c01700521fb419f8194805300a400f8853002e0c3408c805d0e2e00bc4058125008e0d3c338804d06e60a2a026c033037e016c18e885d03a60734223884c808f2634428802f1016011c00f88530e2e019c00b830d023214842ba89b0808f02140928009006606fc02d831d10ba071c0e981cd1096213442489fd045229b411e804b0ef100be38b80090f82007c429801706a214ba014c0090f8203f417a878e802f215c42c80170f6621640198122803700243e080fd0035005e01980090052277c00f801706920be41b3893b018d00a619289b2803f0ef400f8a7a8043044c07b828a803f00243e082f10f1e0ba400d80fd1041006e42a806500121f0400d805d0a321c5a00bc01710aa0a3c591885d056a0c9402c803308ce212c1b589a303f9005e1de865c8013215c023801f00120dac08540098066011c004871700ba1a8458e8029107e005c0108855074e0bb41d6882110b2214c0d881ab00ce0464186884b109207044ac40218656011c1b5801f00420ef417c402180520024010801f051e028c2e4807b082100a6023803300122c7400f87170d4206cc1d68855059a213c168875f10b5007e3d98851008e0e9c42c801f109e00a4060833f0fd900a600482f50f1e00a402383a710b220841d5805d14ca0274174880b1002214c07c83510bc5007e53c87168013007c427813300121e3c0818062803f00243c78103008e01843d98717051e00243c7882101fe202c08980470736017407a885500da04ec29d81030042007c168885b10ae0ea43af807b14ae01340084009808e0db40178009109e017c2e587b280bf017c405810100c7) (ReplayFast.packedGroup 6 0x26c09e408f892a06440b0808e814b04fc04dc09b0d7a19f204dc2c1059219ea047c09b011e2f1404886c90d122f1c341807b977a01ea047c495092629040c880a5178a0cac0f486a90d3a023c0cc8474814b01cc533409b978a024434e808f033a00dc5708618812312542498a4080cb133426784c70d061a4c36680bd0176103c032868e811f124c30b407f8d921a0c5e382b700f70b3435f404d86da02e2023c8cd167616ba01fc8bb151e0c2201ec3450bcd00de01e8613006e026a01ec3c1156a01ec1ed4037807e00dc00b849f003e00f400b849f0826007a01ec3c1092a08e43c0808f151626640838232806f08e407a8017093e06445af818912c600dc45781bb02ae10a45dd821110d61e5400481c9028a14743974037847200dc01e820501be036c099403f802e011c03f804d00860b8c4bd80e101220e2c05280d30872122c246847f12da00fc1998aba81a70e2c1c6845700b5029624f81550542105c55e4091808628ac46d80dd066a09f44bf84cb01a6055203fc04d093e0f040a182e312f61e843b7404d809a050c511804d0132024432a404d893e005c00f804d082a1f8c54a404d809a129a03dc2a10a0d01362dc857b06760a841398043092a0f040784047802e01ec023804d09e60db448984ef153e127c2138bd2809b13cc1b6801709de2a7c5dd4047802e010c0238423094213cc00d80d4808f13044c08423008e125400b807f0036010c25085b90af60cec1508273029a063c026407f898201ec18a8495014901ee03d8423008e230c073407b89e60ee400b807b048201fc56f82230701039e03d84f30036005c0218423094203563a0864a80ff2c3400b807b0036013203dc07b002e13bc00d849f01a901ee211804307820a2c2f6801709de13cc24f8211161a125400d836b0282275421680ef0f2a1f3407d88148087010c511807b0036126c24b857b00fe035620b80470132128432a85bb14b50136026864f0c9618cc20d84c1166501360ac804d098203364c084450c01013632b804d0c69029611c87d281270db4489407b808601ec04c849b094a16ec049804714b619d420d8043092e0d1c49081ce8127010c25285b90af601fe51d849709361db203dc485090e1b5c2708a2a8087125c30b402784c61b72011c09f0bce024c01340178086005c080836b002e008c03d81f300fe0684127407f8086005c080828f161901ee00b823b0086008c12c807b09ea040424a812b093e0f0406a818505e60bac58089f68047005c27a823b0506127c1a3801700f613d427484eb0092008c0218101092a04ac24f839101ce04b410980c900fe2db4052825105ee0a2c2198be0814b12541eb8b6502b501fe03d812b09ea127c02180170202039c10984eb00920e4409680c903ae005c0f9807b0046010c24a812b07820c845868aeb16ca0684008829d13c101ee021849f093612140748043002e121424d807f07b201ec0f881af03e6068411d822d0322127c21185c9068e21c43cd8869061a1d4c06681c9014a004c270816f118e23dc478883d022e2b2a066c043002e13d4242849b00fe01ec21181f1035e07cc0d0823b045a09a4438879b11d221a418688f5039202d418880a509da231c2998b31107a045c38c40a584ee033203dc043093e104c0218017090a08ec0d5843907b60bbc0804023814a005e00b804304a22dd4011812b09ea01ec4f64017808604a400b8b0c8253010c1e08023092a04ac078c537029a0ce453840238086126c242849f004603a621683da8047010c01184f501d20aac1b5899913c22e6c17484e1076503a624d8043090a01fe24f8230804701fc021849b090a125424f84f5161a1e8401184d305de03c2011c04309362c3429b8023016604ac03f8583173625fc242842309c613843d0831f0252127c26882170b4e032410980e881e3104c4fb40e984fe01cc037830107b21fe2011c043025601fc24d8b0d0b062e6c23d804f0846138427181290a6e03c424f827f0262084c06189cf093e11ec0278413004603a20d5c4e3124904a6128804280ff010c244849f1286289c2098b7080870c5c021801d09ea086412c807f025619a44a5898080ff297448a812908fa13aa021c043062e08f409584f506de134c487847d01aa253c01c8ac300fe27b44dc40d589ea25fc0f08248809313ac19484e880870c5c11e812b09ea06ac06a8043171e0e1c5c68b4913e60a0a021c317035608041d380d5025613d40248043151103561b684f5009e015c12c80d516de08a423e840283570c5c09581fb0356095c12a8a3113f62e3c01c8a9c8357127c18b81fb03560db411e84f515da13a20fdc4f504b211ec06a41ab89ea08f418d8a31171e0e1c272805b03f600e40d5431789ea0c5c11d8b5b0256007433483148637076c59643178256007425285bb0caa252c52d4229971a07cc1c48788825704ac114801d0c8a130c18ac047130108a612a84f5046a08a427484490256127c5a481e9008e29cc2a34217893e0d1a095c12b093e25ec216412b8782085c09583c1011e26643c04217892a085a186c49f14bd02de05b85e6823f047c43143098fae1b9416887da85af11e45d1411f87ca047a05cc239160502de05c866d079a0b4416280b70dc90a6e16482c10e750a5e1b5856a851f0efc1ef82ef0ec50a2e24a8b3c8513)) (q (ReplayFast.packedGroup 6 0xc049858d016a00040f186f9003209cc30382a50e661c6c1f585aa803301a404d82c300320e5442280350059026e1ca854b108500d601a850a812716340018497012601c41b588d701fa026c1ca81931085026e04d82c3072a064c422409b8e2a064c38e40938b1a1b643cb82c30f32211203ac7370baa03e412e83af137a05fc4ee800d012624b2018c09b02b5008e13980038e6e00040b083d9000600c40bf400382a21cdc00080f902c207dc1ec850909ee048c500858d0a6e006c24b84d111ae0e240598003125e04ca001c0c90dd2092a000c00300021cdc03a8587053e255c011800f13ba239c2154023804601d414f83a5000613dc2a081a7173501d6011807509ca0cc41cc40ad8dfa0d4439a4075800203fa011c0230002000c39b8031001e2774564829e806313dc0918afe804700040bf80030056000439b83d902ca006c24b814c8003000c1a284f700460eac06e8031000215ac05f403d920a083c076400180460e9c0018345075613dc06e8031092e006c0a68075007a000203ac3ab069a055c0788206800303c40778000807b0a7c57f898d12360e8420083db001d008e0118aff060e262c4fc800300462bfc18380d480470d1400184f700460db411f80dd1311008e00184f700460dac06e40238006006c24b814d0046009c015834d06d60632011c345013e000c01383d9016e0d144824003892e13dc00180d7009e01cc0378117068a0dac080892700ea2b7c01e8781078202b4011403d868a027c0fa842b069a02cc336803c804712cc01141178006035c03980e389ee1e2a06bc0030366035c07c81fc81af000c06b83a3135a06cc24b8789131e016a06bc1b3028607f2000c345013e2414000880901c6035c25986ef007901d60d181288007125c27b8003036e2c7c03a80fd053e045c18e83b2822f000c58f8497036e01d407e88d7068a1e240ef80be81fb006c1c4827480eb000c198807481db1bbc2f3400386d6000a030c0ed0ac2018437340ed81fa1baa06bc345013e0572001c003092e2ebc0a180d7068a13dc25984970e0e008a05fc345092e13dc383820f004703642f3401f8966008a001c4f7003e006c24b88d707120e1c05f84f7000608dc07640bf80b601c45d6400389ee000c17a83b68007089424b88d7070e056c39b80f905b213dc00d80ef016a0e2420a85d503220e6c0bf86f905da01c4132805b000602fc1448353072a044c0a2858d037e01ac08b881303ce07fc0f783d10e86238c422830f0b61000e00d860f05120d4c1ca87670b1a051408984c100d609ac40981e703fe07bc3ec80030e85045e08b8554825f04141a681ac81272bfc2e281d280670a7c1c38587025e2e6c52989d9044600ca00fc01f0125027600f809c82d3007c175414d803e05320adc01f05b5055e00f8a6082ab007c1ab40ad803e02b20a8c01f0a99050e00f8938827f007c43d413d803e1d1a099c01f0b8d04c600f8284825b007c146412b803e0fba094c01f0435042e00f8b6c820f007c3ce4101803e245207dc01f16c903d600f8b4681e3007c50f40e9803e0eb2073c01f1525038600f815081bf007c48340dd803e275206dc01f1205034e00f84d28177007c24840b98ee6182a055c10b06322c9a052c3670c1d026e00f83bd13ba0a641f882270881019604c801d806e198400e864d094a09340324091803e2532047c01f09f608ec483401d803a184a025c1b1009501fe2f3861b0a7101ee07c820e80cb12fc2dc85b70b8615cc47f856d0a86136a025cba916f5007e0258495092601fc249801f092a019403d808f148202e2047c495092610bc3c2407b892a124c00f807a80ff2f1452086b280cb124c00f849500ca01ee33f846f01a50196249808f003e125403286a508de10bc353406580fe124c04d83e3003e12545df853f0a2e2904048842f0d9201ec032409b803e19dc34c82c708de119c34b869d07ee1a7a03fc01f009612542498429082e1acc364846700fe1b42047c01f00961254267849302d2023c214841702f21acc364809b014a06d430b86090c0e119c1dd40a580961254267814701b5026e24a819102c2012c359869d03261aa2048c01f092a124c2178bc6811f026c048808f003e0ffc20286c908ce1b4204dc08f003e026c1fc8bc68137125423f847d092610bc20440918096023c35983ff009619e400f86af058e1ab2047c04b011e19e400f82d10d5d023e00f808f08ca11bc365840505921b02047c01f08de19fa00fc091003d019634e804b0d662adc344401f803e029402584cd092a133c2638493011e10bc359869d0d2601a4032809b0f5a03740a9877b0176103c35b80ab0d1d03761f1831900961acc285850d12ca145c5df8ab70d4e1a240f1840500e20bb4368805b0d8e071c0888a1680cb012c35982f500ca066c34440d3885e1a0a00fc08f01a62f1435b804b0d661aec0e28495099e131c24982830d26007c10a826b032202d410e40d3814a1254249842f0d39029606980a481b706e40b040a5978a029424a831901ab003c15a40d38056012c24a84cf02c2285417a8208811f2f14341404b978a012c24a849314821a0a025c08f077a1334085804b132502e621786c8811f2f140478493013602e45e382f50d9a1a240c0834a8173023c24982d105921b0c360834b05ea02d44cb86868137) (ReplayFast.packedGroup 6 0x252c2d9408d9082064404a8875011a02443c8408d811a1ca40a9850b12ca028c1f1809f015a2efc00440ad87f20ffc04982f11425027e04f88ac814710ac0fa88ac812b02543c8802f002e023c4548345138e06cc01381d903b602664428618812b0644048c729011a265a047c5e7011b1ca441480b5017a19cc4be87ca806f005c09d8415096600dc19e82c31049017600b8aff056600dc41c40398c5e18c201ac05d165100be00b8a75002e042401a802f011e000401c808c811f005c01a8109011e0734309408f806a04240178661011e184419680950aae13641218b42805f00bc00b4035802e024404c8035052e274c30880a5065a025c29e85fd0cc6034426c814f0c8d00d604c80910212197c33081a90069026600b80f900020d241068b2b0c22024405b832d013217f43a886468133005c0008611016e025e1968373154902460488099012e180204cc0170002026a04bc01701f200041a4820d1656184404b8371073e16440a4860a812f005c29684151656125c27c84e7089211145b085b2811b005c07c80010692083429684151656184424b86390c8a1114196808c8123186430a8601088a12fc0798a250122184204ac11d0c89023626185b31256174a045c41d0c290146028808b011a025c16780950e01025e4698351102d023616882cb0159022e04582d105961cea045c74f059e2362028c08d10360b3404c400380a2000a02dc07b0e4a01ec02d88a280e7005c24c8425153627e2033c17702ea01544dd4065802e25540b88bab17a101863fa885e80b70b4444e405187960b0c051404984fa01244b88a08804f01544a8401d80de019c039848b012d00461e08aeb014a01bc0328a2d087e007400880510116018401380bb15ba010c2d2403d867615c405c401d8552062c00e403b86d60f04575806f007a28b421f818700ca00ec181805b002100ee1b5805100c2009c3d8803b15b90196032807300a2004205cc2b3083a0b4a05bc0a5028501265048049071d029e1de80ab05f1028e450881106a2226a03dc07b05920b14394407b80f61cba050c0a10e460b1c44740a1857e0b34392409f8842184a02fc04b00be01e204ec8810586220a04dc32d0c21026640f88f306a223ba04ac74906a21d3a049c8930e520b0c44e406580b6019403940918122005c1a280f8812302440fc408d8eae1d2c38240838daa0b2436d408196aa0f9c199407b858e22b2033c0a500de01d202ec45500ce01745dc407986be183a03ac3610c1d01ce1b1860e80df0b8c307406785ca183a032c2e70c1d0186072860e80bf0e14307405d8716183a02dc3350c1d014619b860e80970d943074021817a008201fc77b017a03dc00a850d0a5601e404a403d80b21d8201cc155064100de41384b3106d007e3368713132e1e3200bc0170c2d00761548080802f00dc30c81c10072007c00b801d0306033201cc01f006b023c308401d803e0264308801d046a0f1200fc60d006a019424f8211006e18640c8824d15fa185402580090b561e9c224801f017100d630686010052111401b8033880e1862018c2fd09020be2013c35d0c1d007e47c855b0abe119456c401b80ce256200cc7e50c1d001e1f983fd0175000e44b889106a2203a000c003003e0144000849709ee037c4ad839904ae0902001c0190006001c29883bd004d006604881510032040c00d402382160ab200dc003068a00f200cc003068a00640268091003e001c00d849710060a4422b8023006604ba00fc003000e00641c38389068a006c24b805b003e00e402e804d10060a440118105025e29440b1802d878202ea011c46316d60f0407d401f80320e241c3805b0046000c2598019070e001c1a2802d13160ef41d082fb00de007a016c09f03f22ac2011c003068a027c00c8007005a277c011402d813e07e4030402383f200fa00cc00709ee0dac1d94007800e00640018345009a027a003c01b0032000c1a28b05125e0e9c14f8497159e00040838007091a008c09882e913c1008e04f8431075603a408182fe800f03ec05d80a1000e081a00cc01900060e9c14f831d15c6125c56783450036183c198802305ea0bb45188197009a049c0ad85e70dde12cc336813b005a0b3c05e80c6805b00b4018835100bd00c614d8744805b1cd4160873e8047029c518401980060d1400d801903f2183c26084451449006600183450bce125c000801900060e9c567829f005a0d142f5801b0c1e25a4260866d0dbe11ac512401980060e9c14f834509660e8400c8022805b0c740398b890d09008e0fc82de8033125c00183a709660a7c18e8acf068a0004174801900460ab419883d5155e2e2421f82230481008e001834509660e9c24b8acf000a179c60080d88033125c06d875901d9000e24b84f701f2175439b800300320034149829501c6008c1b683a50146027404640238006089400c84970216003450280b301920134051401989ee1e2c0018737092e03fc1c4801901662a34043834d07aa02ea00cc01b00060ba439b8001044a125c27b80c90456006423183d50279006623183d516420a2a001c5d500f61cdc00185870046113c215400380ea1cdc000800300320fdc041842a80330c6439b849709ee0a7c0188286800701d407f8389070e000c1988a52800701d41c48a3109ca07fc03a85d51406))) (q (q (ReplayFast.packedGroup 6 0x163c1f0400f808603cc005801d0032037c013815b014a000400387f50666048c038800f03960bfa013c05900ae031c07e400381c6000a010c0db000500760628002803702b400140158186000a009c10f0249003e0388104800b00140ee400d83d61802005c0950005001e001817f015a1b72002c0830071000e009800301ca02340098003000a001c21580d7003a03943fa8a8d0166021c0164007800a022c00e80130006039400580070fea02cc02e801d0026000c07280070fea02cc04380f700c628cc03581451115002e07b8007000a004c00180e5026a0a0400e87f50166018c503834d0c3207d41e48009854a184a003c01d000a01fc02d4005800a01cc0344005803a00143ac8c0103c6002c04480f902e6001c07b40058026000c072801d0012034400283f307fe003454680550fea01942c4400d81c202ec02a8052800b00240688013003a000c06080e51466028c2648005126a02cc030805700b60ef44c5805100e9001600e800901a2028c26580f700160014006808701122e8c09680bb077e0d340268049004d0026033801c8007007459f80b1015e01540058087002a000c00381728007007459f812f016202bc4b4801512fa1bb4519800309a201e400d8013003a2cfc02a8057010e003c04c8005009e1bb400480211542039c0a64021828a186444688890e4220343e2882306ea0df40e88020803708e40a28721101a1f1401f8822801f04ac22e4003803a02bc00680b100ae004c59f801501321bb451982b5001e1fd40b4805f07720d34001400f803a02bc00a808700262cfc06b80bb001e0f1c00e80af001a02c402b8015056a004c0438b3f01ae02ec21583d50141005600e80af010e004c59f801b01aa02ec1e3801d015e0034002800b01620154009812f0036132c0aa80d512d2015c043811112fa05cc22e80f50029006e00e80af010e0034002800b0162044402b804f00aa25a44be812f1466028c068817308ba0af400a8aa1045e08e40228090802b00240368117111a1c843e2888310460c4c0e88015017a006a048c01d0162015c057800d0146034415e812f00aa1174005817312fa28cc337806d0be5023604d800e80ff0ae415d800d00ae02ca035c23701f50176002800b02be1e0201ac0a501be01bc01a401d803a184400e832d001e04f43fa805d0c32281c1bc84d90236118443c405d80d2037c09d861500d2037c09d80930012007409980f7082a0cb4007813d056600f402e88730fe20a8c1538115038601ac18280a902d60ddc27f40698212184a00ec01301ca179c00e80d8809b226444782c90e45009e04e8720803b007400980e50002013403f401d8002013406640138026007404686ed0195007601380b9003a01a443b82b30c1207ac05a406980d200743d688a102ae05ba046c069074a053a034c08d0025009e00e802702c6003c3d68af508560f54094801d02c6003c3d68af5004e10ac17a83d9020606f411b80cd0239009e0778012803b034404f80dd0027040c00e80d10286027c26484cb0026009c43b8901001e1fd40558a0715ea22c417a861902a6275c0de4027829204f40078b2f05ba0582009c01d01da0fdc44f8013027e2cd2009c01d01da0fdc44f83f90012040c43b81c30e562bd459780690c32003c3fa82e9140e0bd441588a711621e4c08c830b02a6004c048401d8206059c45885a5004e05940648b5702061694013838f0442029400e41678206059c30c83790c55059e0b382b314d2227a0a9c37902a505be081861882cf22d4081844b0c31055e1b8837b0096055a0b2c027146d058e0b08b2f0b92227a0b0c895059a1caa0aec8c50e620b1c45f415781ba0ec20a6c61900f61df42f640cb8196059a08ec145110d02060a6802280930a9408e402f805e0122031c02f0101005e01780628003000400b407f805e01fa0aac02f05ad011e0238016809b013400b4127824e005a0a9c02f0c090496092801682a3067c00b414f834a005a014c02f005105364c28016829300bc1ac414783aa005a0a2c02f0c35050e1018016827b00bc3bb413b84ce005a099caff002d04c601789f0825f241400b4129805e1d92091c02f04f904760178664822f00bc3334107975e005a081c5d5002d03fe5b3801681fb2d3400b40fb805e28e207cc02f08f103de296801681e71cdc00b40ef897a005a076c4fd002d03a6017824081cb0d1400b40e38962005a06fc4f1002d037627b801681b712b400b40d78956005a06ac4a9002d034624c8016819b00bc13040c9805e07f2063c02f04bd02fe2128016817300bc0fb40b7805e187a05ac02f0c4502b62598016814712dc00b409f8972005a04cc4af002d0256017820e81270b8400b4091832225aa047c0850aae18440178017001e083c1a2808d81c6005a042c24d00f700bc306400f802e00bc007807b113a0c94193829f07ce026203dc0850e520564157807b0586024c13d89d6801f0234042800f00e60aec44e809307b201ea007c08513ae003c15a8588811b005c042808f1152051c1a2817112ce015402c81e50b0e0e5c04c4085802e02345d5808f11520d14048862b056600f444e82a10109024630a8017056606a444e8aff0c31023600b808f11520d1404686110d6a02441b8894b0ba5024600b86b511560de430c849709e214b427384150892) (ReplayFast.packedGroup 4 0x180400d84151672011a003c2a50b35001600a800b000e18440a880d10026056400480050c2625cc30a400580f6002c003861101ca00240a880d1000a004c008844909b617842b6826d001a055c08381410bda182c10f803a802327dc0158ad301ba2e6c516817b00fa26640c482d5063e150407f80cd023e012c05a85fd032a191a003c01713ee0a840038b81002a0e6c004840b0021005e004800f897e003a00ac0850011001e00484bf00f609340034013801212fc3c0800f8242184a004c0050c31001e553807a800b00040038005001218a404b810d0c5900262608120800f00140008007016e025c00980b4800f002c0008005098203cc00e8015000e004c308832d0012094c09984c101e6002409b8a55006e0f3413882f5003d002604b85f2800f0014079800b003a037c000804316420404009802f02661fd40938007020a0bc45b84005800a0a844fb8009000b00140528001014e00d40034005814a037c00280f1005a037c052800501e2003c000810d03ea252c3d480170d29001602180df0016009c0ad810b001e0294079801d00022b0403780d301d200641a68023006200943fa80eb000900664a28780801f003c1508018805b01bc5b84019801e010c079800b003a006406f8101000201bc5b88081004a04c4123861106e2)) (q (ReplayFast.packedGroup 3 0x23240a080cc800f01ec0028191088a00a405c8033005201ec00d84150d62011a001c0030012186403d8005082a001c30980bf0c2a052c0a08600800f000c004861900f609340028415088625cc30a82a507a6165c2d088ff0ada05f4006826c8007002430c84bf000a105400180070c25000e30580090c3201ec12684bf000a000c0108415017e1854225814b04162ba438f8139132218040b5816d0bb607b406781130aba15cc47c846d02f6152404783c102021edc4f08a9905620a2c2f682ed0db5002603d80010c2200240028003028e17b409b800b065a2912005c5950ada09bc121824504b6182a004c0050172) (ReplayFast.packedGroup 2 0x18159000a001c30080090c320004308800b0c2602fc1968615007a0a84139400b8002184403d8443028e17b426280410c15002600784d5000e18040018159010a002400280bf003629a403b83c104e609e40ae4009800a02fc30a844b000e180426a80850036)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16571 : (runProg 6 (evenMask 217) (s16571,get4 s16571 0) p16571).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h44 h46 h56 h64 h68 h80 h84 h90 h91 h100 h102 h106 h107 h117 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4125 u20 20) u26 26) u84 84) u90 90)
  have u67 := (R (R (R (R Z4126 u20 20) u26 26) u84 84) u90 90)
  have u5 := (R (R (R (R Z4127 u20 20) u26 26) u84 84) u90 90)
  have u69 := (R (R (R (R Z4128 u20 20) u26 26) u84 84) u90 90)
  have u27 := (R (R (R (R (R Z5073 u20 20) u26 26) u84 84) u90 90) u91 91)
  have u36 := (R (R (R (R (R Z5076 u20 20) u26 26) u84 84) u90 90) u100 100)
  have u42 := (R (R (R (R (R Z5078 u20 20) u26 26) u84 84) u90 90) u106 106)
  have u43 := (R (R (R (R (R Z5079 u20 20) u26 26) u84 84) u90 90) u107 107)
  have u41 := (R u57 (R u43 (R u42 Z2086 42) 43) 57)
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have u59 := (R u57 (R u43 (R u27 Z3034 27) 43) 57)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s16571 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z7297 u28 28) u80 80),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u57 (R u27 Z1248 27) 57),Z2651,(R (R (R (R Z5057 u20 20) u26 26) u84 84) u90 90)⟩,⟨⟨(R u65 Z421 65),(R Z7733 u28 28),(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1655 u80 80),(R u121 Z2952 121),(R (R Z6014 u44 44) u68 68)⟩,⟨Z684,(R (R u102 Z1976 102) u118 118),Z3326,(R Z6774 u68 68)⟩,⟨(R (R Z1049 u5 5) u53 53),Z2429,Z3716,Z6925⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z7413 u28 28) u80 80),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1471 u30 30),(R u56 (R u36 Z2678 36) 56),(R (R Z5121 u20 20) u84 84)⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z7751 u28 28),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,Z1712,(R (R (R (R Z3092 u44 44) u58 58) u59 59) u64 64),(R Z6410 u28 28)⟩,⟨(R u7 Z723 7),(R u71 Z2018 71),Z3384,(R (R Z6839 u28 28) u68 68)⟩,⟨Z1103,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3783,Z7048⟩⟩,⟨⟨⟨(R u102 Z292 102),(R Z7526 u28 28),(R u102 Z292 102),(R u102 Z292 102)⟩,(R Z1547 u90 90),(R (R u117 Z2771 117) u125 125),(R (R Z5332 u26 26) u90 90)⟩,⟨⟨Z576,Z7780,Z576,Z576⟩,(R u36 Z1821 36),(R u62 (R u57 Z3130 57) 62),Z6634⟩,⟨(R u1 Z814 1),(R (R (R u43 (R Z2210 u41 41) 43) u44 44) u59 59),Z3501,(R Z6864 u68 68)⟩,⟨(R u7 Z1132 7),(R u121 (R u117 Z2538 117) 121),Z3863,(R Z7097 u28 28)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z7603,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1601 u91 91),(R u56 Z2882 56),(R (R Z5407 u26 26) u90 90)⟩,⟨⟨Z632,Z7817,Z632,Z632⟩,(R u117 (R u102 Z1903 102) 117),Z3254,(R (R Z6738 u28 28) u68 68)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z2345 u125 125),Z3595,Z6888⟩,⟨(R u71 Z1171 71),(R Z2612 u118 118),Z3886,(R Z7178 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7305 u80 80),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u27 Z1358 27),Z2660,(R (R Z5068 u20 20) u84 84)⟩,⟨⟨(R u65 Z428 65),(R Z7738 u28 28),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1659,(R u121 Z2957 121),Z6094⟩,⟨(R Z701 u80 80),(R u7 Z1987 7),Z3341,(R (R (R Z6783 u28 28) u68 68) u80 80)⟩,⟨(R u117 Z1058 117),Z2437,Z3756,(R Z6938 u80 80)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7448 u28 28) u80 80),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1487,(R (R Z2714 u84 84) u120 120),(R (R Z5172 u20 20) u84 84)⟩,⟨⟨(R u43 (R u27 Z509 27) 43),(R (R Z7759 u28 28) u44 44),(R u43 (R u27 Z509 27) 43),(R u43 (R u27 Z509 27) 43)⟩,(R u102 Z1744 102),Z3103,Z6486⟩,⟨(R u71 Z746 71),(R u71 Z2023 71),Z3390,(R (R Z6843 u28 28) u68 68)⟩,⟨Z1108,Z2486,Z3824,Z7059⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z7568 u28 28),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u27 Z1558 27),Z2825,(R (R Z5339 u26 26) u90 90)⟩,⟨⟨(R (R Z594 u68 68) u80 80),(R Z7793 u44 44),(R (R Z594 u68 68) u80 80),(R (R Z594 u68 68) u80 80)⟩,(R u36 Z1828 36),(R u126 Z3202 126),Z6682⟩,⟨(R u65 Z843 65),(R (R (R Z2290 u100 100) u106 106) u107 107),Z3519,(R Z6869 u68 68)⟩,⟨(R u7 Z1141 7),(R u121 (R u117 Z2550 117) 121),Z3873,(R Z7130 u28 28)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z7628 u44 44),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1606,(R u56 Z2890 56),Z5560⟩,⟨⟨Z644,(R Z7828 u44 44),Z644,Z644⟩,(R u102 Z1951 102),(R Z3259 u125 125),(R (R Z6744 u44 44) u68 68)⟩,⟨Z917,(R u126 Z2384 126),Z3616,Z6892⟩,⟨Z1182,Z2623,(R (R Z4755 u20 20) u84 84),(R (R Z7198 u44 44) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z7355 u28 28),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R (R (R Z1442 u84 84) u90 90) u91 91),Z2664,(R (R (R (R Z5081 u20 20) u26 26) u84 84) u90 90)⟩,⟨⟨Z440,(R Z7742 u28 28),Z440,Z440⟩,(R u65 Z1692 65),(R (R u121 Z2964 121) u125 125),(R (R Z6334 u44 44) u80 80)⟩,⟨Z705,(R u7 Z1995 7),Z3355,(R (R (R Z6789 u44 44) u68 68) u80 80)⟩,⟨Z1076,(R Z2449 u107 107),Z3762,(R Z6996 u28 28)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z7464 u44 44) u80 80),(R Z268 u5 5),(R Z268 u5 5)⟩,(R Z1497 u125 125),(R u117 Z2757 117),(R (R Z5185 u20 20) u84 84)⟩,⟨⟨(R (R (R Z544 u67 67) u91 91) u107 107),(R (R Z7763 u28 28) u44 44),(R (R (R Z544 u67 67) u91 91) u107 107),(R (R (R Z544 u67 67) u91 91) u107 107)⟩,(R u36 Z1771 36),Z3115,(R Z6519 u44 44)⟩,⟨(R Z754 u80 80),(R u102 Z2071 102),Z3446,(R (R Z6852 u44 44) u68 68)⟩,⟨Z1116,(R Z2503 u80 80),Z3830,(R Z7071 u80 80)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z7590 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1581,(R u117 Z2863 117),(R (R Z5351 u26 26) u90 90)⟩,⟨⟨Z609,Z7801,Z609,Z609⟩,(R u36 Z1837 36),(R u126 Z3209 126),Z6710⟩,⟨(R u65 Z851 65),Z2310,Z3545,(R Z6876 u68 68)⟩,⟨(R u7 Z1148 7),(R Z2582 u58 58),Z3877,Z7145⟩⟩,⟨⟨⟨(R u71 Z364 71),(R Z7683 u44 44),(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R u56 Z2899 56) u64 64),Z5642⟩,⟨⟨(R Z650 u69 69),(R Z7844 u44 44),(R Z650 u69 69),(R Z650 u69 69)⟩,(R u102 Z1957 102),(R u126 Z3291 126),(R Z6757 u68 68)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z2401,Z3653,Z6896⟩,⟨Z1210,Z2642,(R (R Z4915 u20 20) u84 84),(R Z7250 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z7373 u44 44),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1461,Z2668,(R (R (R (R Z5087 u20 20) u26 26) u84 84) u90 90)⟩,⟨⟨Z477,(R Z7746 u28 28),Z477,Z477⟩,(R u65 Z1700 65),(R u121 Z3046 121),Z6382⟩,⟨(R u7 Z714 7),(R u71 Z2010 71),Z3375,(R (R Z6814 u44 44) u68 68)⟩,⟨Z1083,(R Z2453 u107 107),Z3776,(R Z7018 u44 44)⟩⟩,⟨⟨⟨(R u102 Z288 102),(R Z7472 u80 80),(R u102 Z288 102),(R u102 Z288 102)⟩,(R u126 Z1536 126),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z5202 u26 26) u90 90)⟩,⟨⟨Z548,(R Z7768 u28 28),Z548,Z548⟩,(R (R (R Z1815 u67 67) u100 100) u107 107),Z3120,(R Z6563 u28 28)⟩,⟨Z779,(R (R Z2131 u106 106) u107 107),Z3471,(R (R Z6859 u44 44) u68 68)⟩,⟨(R Z1126 u118 118),Z2507,Z3859,(R Z7075 u80 80)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z7594 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1589,Z2868,(R (R Z5396 u26 26) u90 90)⟩,⟨⟨(R Z625 u5 5),Z7809,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R (R Z1895 u5 5) u38 38) u53 53),(R (R Z3232 u59 59) u64 64),(R (R Z6727 u44 44) u68 68)⟩,⟨Z864,Z2334,Z3575,Z6884⟩,⟨(R u71 Z1163 71),Z2602,Z3881,(R Z7154 u44 44)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z7694 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1641,(R u57 Z2946 57),(R Z5986 u68 68)⟩,⟨Z654,(R (R u102 Z1971 102) u118 118),(R u126 Z3303 126),(R (R Z6764 u68 68) u80 80)⟩,⟨(R (R Z969 u67 67) u91 91),(R u43 Z2407 43),Z3707,Z6900⟩,⟨(R (R Z1231 u84 84) u120 120),Z2646,(R (R Z4939 u26 26) u90 90),(R Z7255 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z7298 u80 80),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u121 Z1279 121),Z2655,(R (R Z5059 u20 20) u84 84)⟩,⟨⟨(R u65 Z422 65),(R Z7734 u28 28),(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1656 u80 80),(R u121 Z2953 121),(R Z6022 u68 68)⟩,⟨Z695,Z1977,Z3333,(R (R Z6775 u44 44) u68 68)⟩,⟨(R u117 Z1053 117),Z2430,Z3722,Z6930⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7444 u28 28) u80 80),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1475,(R u56 (R u36 Z2683 36) 56),(R (R Z5122 u20 20) u84 84)⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z7752 u28 28),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,(R u42 (R u36 Z1714 36) 42),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R Z6411 u28 28)⟩,⟨(R u7 Z725 7),(R u71 Z2019 71),Z3385,(R (R Z6840 u28 28) u68 68)⟩,⟨Z1104,Z2481,Z3787,(R Z7049 u44 44)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R Z7542 u44 44),(R u102 Z293 102),(R u102 Z293 102)⟩,Z1553,(R u62 (R u56 Z2783 56) 62),(R (R Z5333 u26 26) u90 90)⟩,⟨⟨Z582,Z7781,Z582,Z582⟩,(R u36 Z1822 36),(R u62 (R u57 Z3131 57) 62),(R Z6638 u44 44)⟩,⟨(R u1 Z817 1),(R (R (R u43 (R Z2212 u41 41) 43) u44 44) u59 59),Z3503,(R (R Z6865 u44 44) u68 68)⟩,⟨(R u7 Z1135 7),(R u121 Z2541 121),Z3864,(R Z7118 u28 28)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z7604,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1602 u91 91),(R u56 Z2884 56),(R (R Z5411 u26 26) u90 90)⟩,⟨⟨Z635,(R Z7819 u44 44),Z635,Z635⟩,(R u117 (R u102 Z1905 102) 117),Z3255,(R Z6740 u68 68)⟩,⟨(R Z913 u84 84),(R Z2346 u125 125),Z3613,Z6889⟩,⟨(R u71 Z1172 71),Z2613,Z4743,(R Z7191 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7322 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2661,(R (R (R (R Z5074 u20 20) u26 26) u84 84) u90 90)⟩,⟨⟨(R u65 Z430 65),(R Z7739 u28 28),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u1 Z1666 1),(R u121 Z2961 121),Z6162⟩,⟨(R Z702 u80 80),(R u7 Z1990 7),Z3351,(R (R Z6785 u68 68) u80 80)⟩,⟨(R u117 Z1064 117),Z2441,Z3757,(R Z6939 u80 80)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z7449 u28 28) u44 44) u80 80),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1490,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R Z5173 u20 20) u84 84)⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R Z7760 u28 28),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,(R u102 Z1757 102),Z3105,(R Z6495 u28 28)⟩,⟨(R u71 Z748 71),Z2030,Z3413,(R (R (R Z6844 u28 28) u44 44) u68 68)⟩,⟨Z1110,Z2491,Z3825,Z7060⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z7578 u28 28),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u27 Z1559 27),(R u56 Z2830 56),(R (R Z5344 u26 26) u90 90)⟩,⟨⟨(R (R Z597 u68 68) u80 80),Z7796,(R (R Z597 u68 68) u80 80),(R (R Z597 u68 68) u80 80)⟩,(R u36 Z1830 36),(R u126 Z3203 126),Z6686⟩,⟨(R u65 Z845 65),(R (R (R Z2292 u100 100) u106 106) u107 107),Z3521,(R Z6872 u68 68)⟩,⟨(R u7 Z1143 7),(R u121 (R u117 Z2551 117) 121),Z3874,(R Z7132 u28 28)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z7650 u28 28),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1614,(R u56 Z2891 56),Z5565⟩,⟨⟨(R Z646 u69 69),(R Z7829 u44 44),(R Z646 u69 69),(R Z646 u69 69)⟩,(R u102 Z1952 102),(R Z3260 u125 125),(R Z6746 u68 68)⟩,⟨(R u27 Z932 27),(R u126 (R u102 Z2388 102) 126),Z3618,Z6893⟩,⟨(R u56 Z1197 56),Z2632,(R (R Z4768 u26 26) u90 90),(R Z7200 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z7359 u28 28),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R (R Z1444 u84 84) u90 90) u91 91),Z2665,(R (R (R (R Z5082 u20 20) u26 26) u84 84) u90 90)⟩,⟨⟨(R u42 Z453 42),(R Z7743 u28 28),(R u42 Z453 42),(R u42 Z453 42)⟩,(R u65 Z1694 65),(R u126 (R u121 Z2992 121) 126),(R Z6342 u80 80)⟩,⟨(R u7 Z707 7),(R u7 Z1996 7),Z3357,(R (R Z6791 u68 68) u80 80)⟩,⟨Z1077,(R Z2450 u107 107),Z3763,(R (R Z6997 u28 28) u44 44)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),(R Z7466 u80 80),(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,(R Z1498 u125 125),(R u117 Z2758 117),(R (R Z5195 u26 26) u90 90)⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R (R Z7764 u28 28) u44 44),(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,(R u43 (R u36 Z1773 36) 43),Z3117,Z6526⟩,⟨Z770,(R (R Z2081 u100 100) u120 120),Z3449,(R Z6856 u68 68)⟩,⟨Z1119,(R Z2504 u80 80),Z3833,(R (R Z7072 u28 28) u80 80)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z7591 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1582,(R u117 Z2864 117),(R (R Z5390 u26 26) u90 90)⟩,⟨⟨Z615,Z7803,Z615,Z615⟩,(R (R u36 Z1839 36) u44 44),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z6713 u68 68)⟩,⟨(R u65 Z853 65),(R (R Z2318 u41 41) u46 46),Z3547,(R (R Z6879 u44 44) u68 68)⟩,⟨(R u7 Z1149 7),(R Z2586 u58 58),Z3878,Z7147⟩⟩,⟨⟨⟨(R u71 Z370 71),(R Z7690 u28 28),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1633,(R (R u56 Z2900 56) u64 64),Z5646⟩,⟨⟨(R Z651 u69 69),Z7846,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u102 Z1961 102),(R u126 Z3293 126),(R Z6759 u68 68)⟩,⟨(R (R Z966 u67 67) u84 84),(R u43 Z2402 43),Z3661,(R Z6897 u44 44)⟩,⟨Z1222,Z2643,(R (R Z4916 u20 20) u84 84),(R Z7252 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z7375,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1464,(R u56 Z2671 56),(R (R Z5102 u20 20) u84 84)⟩,⟨⟨(R Z487 u90 90),(R Z7748 u28 28),(R Z487 u90 90),(R Z487 u90 90)⟩,(R u65 Z1701 65),(R u121 Z3055 121),(R Z6386 u44 44)⟩,⟨(R u7 Z716 7),(R u71 Z2012 71),Z3376,(R Z6821 u68 68)⟩,⟨Z1088,Z2454,Z3778,(R Z7032 u44 44)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R Z7481 u80 80),(R u102 Z289 102),(R u102 Z289 102)⟩,(R u126 Z1541 126),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z5203 u26 26) u90 90)⟩,⟨⟨Z551,(R Z7772 u44 44),Z551,Z551⟩,(R (R (R Z1816 u67 67) u100 100) u107 107),Z3121,Z6594⟩,⟨Z780,(R (R (R (R u42 (R Z2157 u41 41) 42) u44 44) u46 46) u58 58),Z3472,(R Z6860 u68 68)⟩,⟨(R Z1127 u118 118),(R u57 Z2509 57),Z3860,(R Z7077 u80 80)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z7595 u28 28),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1594,Z2869,(R (R Z5398 u26 26) u90 90)⟩,⟨⟨Z628,Z7810,Z628,Z628⟩,(R (R Z1897 u5 5) u53 53),(R (R Z3233 u59 59) u64 64),(R Z6732 u68 68)⟩,⟨Z897,Z2336,Z3589,Z6885⟩,⟨(R u71 Z1165 71),(R Z2607 u118 118),Z3882,Z7156⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z7708 u44 44),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1643,(R (R (R u57 (R Z2948 u41 41) 57) u58 58) u59 59),(R Z5998 u68 68)⟩,⟨Z657,(R (R u102 Z1973 102) u118 118),(R u126 Z3306 126),(R (R Z6769 u28 28) u68 68)⟩,⟨Z1023,(R u43 Z2413 43),Z3708,(R Z6922 u28 28)⟩,⟨(R Z1232 u120 120),Z2647,(R (R Z4944 u26 26) u90 90),(R Z7274 u44 44)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z7299 u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u121 Z1280 121),Z2658,(R (R Z5066 u20 20) u84 84)⟩,⟨⟨(R u65 Z424 65),(R Z7736 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1657 u80 80),(R u121 Z2955 121),Z6030⟩,⟨(R Z699 u80 80),(R u7 Z1984 7),Z3335,(R Z6777 u68 68)⟩,⟨Z1054,Z2431,Z3735,(R (R Z6936 u28 28) u80 80)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7445 u28 28) u80 80),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1479,Z2694,(R (R Z5126 u20 20) u84 84)⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z7753 u28 28),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,(R u42 (R u36 Z1726 36) 42),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),Z6430⟩,⟨(R u71 Z742 71),(R u71 Z2021 71),Z3386,(R (R Z6841 u28 28) u68 68)⟩,⟨Z1105,Z2482,Z3789,Z7051⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z7548 u44 44),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u27 Z1554 27),(R u62 (R u56 Z2787 56) 62),(R (R Z5334 u26 26) u90 90)⟩,⟨⟨Z588,(R Z7787 u44 44),Z588,Z588⟩,(R u36 Z1824 36),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z6646⟩,⟨(R u1 Z823 1),Z2287,Z3505,(R Z6866 u68 68)⟩,⟨(R u7 Z1137 7),(R u121 Z2542 121),Z3866,(R Z7128 u28 28)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z7608 u44 44),(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1604 u91 91),(R u56 Z2885 56),Z5515⟩,⟨⟨Z638,(R Z7823 u44 44),Z638,Z638⟩,(R u117 Z1911 117),Z3257,(R Z6741 u68 68)⟩,⟨(R (R Z914 u84 84) u90 90),(R u126 Z2377 126),Z3614,Z6890⟩,⟨(R u71 Z1174 71),Z2619,(R (R Z4751 u20 20) u84 84),(R (R Z7192 u28 28) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7353 u28 28),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1439,Z2662,(R (R (R (R Z5075 u20 20) u26 26) u84 84) u90 90)⟩,⟨⟨(R u65 Z431 65),(R Z7740 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u1 Z1672 1),(R u121 Z2962 121),(R Z6218 u44 44)⟩,⟨Z703,(R u7 Z1992 7),Z3352,(R (R Z6786 u68 68) u80 80)⟩,⟨(R u117 Z1067 117),Z2443,Z3758,(R Z6944 u80 80)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R (R Z7451 u28 28) u80 80),(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R Z1495 u125 125),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R Z5178 u20 20) u84 84)⟩,⟨⟨(R (R Z541 u67 67) u107 107),(R Z7761 u28 28),(R (R Z541 u67 67) u107 107),(R (R Z541 u67 67) u107 107)⟩,(R (R Z1762 u100 100) u106 106),Z3106,Z6506⟩,⟨(R u71 Z749 71),(R u56 (R u36 Z2047 36) 56),Z3441,(R (R Z6845 u28 28) u68 68)⟩,⟨Z1113,Z2497,Z3826,Z7061⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z7588 u28 28),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u27 Z1560 27),(R Z2851 u53 53),(R (R Z5346 u26 26) u90 90)⟩,⟨⟨(R (R Z598 u68 68) u80 80),Z7798,(R (R Z598 u68 68) u80 80),(R (R Z598 u68 68) u80 80)⟩,(R u36 Z1831 36),(R u126 Z3205 126),(R Z6694 u44 44)⟩,⟨(R u65 Z847 65),(R (R Z2294 u100 100) u106 106),Z3524,(R (R Z6874 u44 44) u68 68)⟩,⟨(R u7 Z1145 7),Z2560,Z3875,(R Z7135 u28 28)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z7663 u44 44),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u56 Z2894 56),Z5576⟩,⟨⟨(R Z647 u69 69),Z7834,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u102 Z1954 102),(R Z3261 u125 125),(R Z6753 u68 68)⟩,⟨(R u27 Z935 27),(R u126 Z2390 126),Z3619,Z6894⟩,⟨(R u56 Z1202 56),(R Z2635 u59 59),(R (R (R (R Z4905 u20 20) u26 26) u84 84) u90 90),(R Z7217 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z7360 u28 28),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1446 u84 84) u90 90),Z2666,(R (R (R (R Z5083 u20 20) u26 26) u84 84) u90 90)⟩,⟨⟨(R Z461 u26 26),(R (R Z7744 u28 28) u44 44),(R Z461 u26 26),(R Z461 u26 26)⟩,(R u65 Z1695 65),(R u126 (R u121 Z2996 121) 126),(R Z6343 u80 80)⟩,⟨(R u7 Z710 7),(R u7 Z1997 7),Z3372,(R (R Z6802 u44 44) u68 68)⟩,⟨Z1079,Z2451,Z3764,(R Z6999 u28 28)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),(R Z7469 u80 80),(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,(R u126 Z1530 126),(R u117 Z2761 117),(R (R Z5200 u26 26) u90 90)⟩,⟨⟨Z546,(R (R Z7765 u28 28) u44 44),Z546,Z546⟩,(R (R (R Z1813 u67 67) u100 100) u107 107),Z3118,(R Z6551 u28 28)⟩,⟨Z771,(R u121 Z2126 121),Z3469,(R Z6857 u68 68)⟩,⟨(R Z1124 u118 118),(R Z2505 u80 80),Z3854,(R Z7073 u80 80)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z7592 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1583,(R u117 Z2865 117),(R (R Z5391 u26 26) u90 90)⟩,⟨⟨(R Z620 u5 5),Z7806,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1871,Z3211,(R Z6715 u68 68)⟩,⟨(R u65 Z854 65),(R (R Z2320 u41 41) u46 46),Z3548,(R (R Z6880 u44 44) u68 68)⟩,⟨(R u71 Z1158 71),Z2589,Z3879,Z7150⟩⟩,⟨⟨⟨(R (R Z386 u68 68) u80 80),(R Z7692 u28 28),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,Z1634,(R (R u56 Z2904 56) u64 64),Z5823⟩,⟨⟨Z652,(R Z7849 u44 44),Z652,Z652⟩,(R u102 Z1963 102),(R u126 Z3294 126),(R (R Z6760 u44 44) u68 68)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z2404,Z3663,Z6898⟩,⟨(R Z1229 u84 84),Z2644,(R (R Z4921 u26 26) u90 90),(R (R Z7253 u28 28) u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z7379 u44 44),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1469 u30 30),(R u56 (R u36 Z2672 36) 56),(R (R Z5114 u20 20) u84 84)⟩,⟨⟨(R Z488 u106 106),(R Z7749 u28 28),(R Z488 u106 106),(R Z488 u106 106)⟩,(R u65 Z1703 65),(R (R Z3069 u91 91) u107 107),Z6394⟩,⟨(R u7 Z720 7),(R u71 Z2013 71),Z3378,(R (R Z6825 u44 44) u68 68)⟩,⟨Z1095,Z2463,Z3780,Z7042⟩⟩,⟨⟨⟨Z290,(R (R Z7484 u44 44) u80 80),Z290,Z290⟩,(R u126 Z1542 126),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z5207 u26 26) u90 90)⟩,⟨⟨Z557,Z7774,Z557,Z557⟩,(R (R Z1817 u67 67) u107 107),Z3123,Z6602⟩,⟨Z783,(R (R (R (R u42 (R Z2159 u41 41) 42) u44 44) u46 46) u58 58),Z3498,(R Z6861 u68 68)⟩,⟨(R Z1128 u118 118),(R u57 Z2521 57),Z3861,(R (R Z7078 u44 44) u80 80)⟩⟩,⟨⟨⟨Z334,(R Z7596 u28 28),Z334,Z334⟩,Z1595,(R Z2876 u120 120),(R (R Z5402 u26 26) u90 90)⟩,⟨⟨Z629,(R Z7814 u44 44),Z629,Z629⟩,(R u102 Z1899 102),(R (R Z3234 u59 59) u64 64),(R (R Z6733 u68 68) u80 80)⟩,⟨Z909,(R Z2342 u125 125),Z3591,(R Z6886 u80 80)⟩,⟨(R u71 Z1167 71),(R Z2608 u118 118),Z3883,Z7165⟩⟩,⟨⟨⟨(R u65 Z415 65),(R Z7714 u44 44),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1650,(R u121 Z2949 121),(R Z6002 u68 68)⟩,⟨Z663,(R (R u102 Z1974 102) u118 118),Z3317,(R Z6771 u68 68)⟩,⟨(R Z1044 u5 5),Z2415,Z3710,Z6923⟩,⟨(R (R Z1233 u84 84) u120 120),Z2648,(R (R Z4947 u26 26) u90 90),Z7276⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z7300 u80 80),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1282 u90 90) u91 91),Z2659,(R (R Z5067 u20 20) u84 84)⟩,⟨⟨(R u65 Z427 65),(R (R Z7737 u28 28) u44 44),(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1658 u80 80),(R u121 Z2956 121),Z6074⟩,⟨(R Z700 u80 80),(R u7 Z1986 7),Z3337,(R (R Z6782 u68 68) u80 80)⟩,⟨(R u117 Z1056 117),Z2435,Z3739,(R Z6937 u80 80)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7446 u28 28) u80 80),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1484,(R (R Z2713 u100 100) u120 120),(R (R Z5171 u20 20) u84 84)⟩,⟨⟨(R u43 (R u27 Z503 27) 43),(R (R Z7755 u28 28) u44 44),(R u43 (R u27 Z503 27) 43),(R u43 (R u27 Z503 27) 43)⟩,(R u42 (R u36 Z1727 36) 42),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6442⟩,⟨(R u71 Z745 71),(R u71 Z2022 71),Z3388,(R (R Z6842 u28 28) u68 68)⟩,⟨Z1107,Z2485,Z3823,(R Z7058 u28 28)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z7562 u44 44),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1557,(R u62 Z2790 62),(R (R Z5335 u26 26) u90 90)⟩,⟨⟨(R (R Z593 u68 68) u80 80),(R Z7792 u44 44),(R (R Z593 u68 68) u80 80),(R (R Z593 u68 68) u80 80)⟩,(R u36 Z1825 36),(R u126 Z3200 126),Z6666⟩,⟨(R u65 Z840 65),(R (R (R Z2289 u100 100) u106 106) u107 107),Z3517,(R Z6867 u68 68)⟩,⟨(R u7 Z1139 7),(R u121 (R u117 Z2544 117) 121),Z3868,(R Z7129 u28 28)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z7614 u44 44),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1605 u91 91),(R u56 Z2888 56),Z5516⟩,⟨⟨Z641,Z7825,Z641,Z641⟩,(R u117 Z1914 117),(R Z3258 u125 125),(R Z6743 u68 68)⟩,⟨(R (R Z916 u84 84) u90 90),(R u126 (R u102 Z2382 102) 126),Z3615,(R Z6891 u28 28)⟩,⟨(R u71 Z1175 71),Z2620,(R (R (R (R Z4752 u20 20) u26 26) u84 84) u90 90),(R Z7197 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z7354 u28 28),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R (R Z1441 u84 84) u90 90) u91 91),Z2663,(R (R (R (R Z5080 u20 20) u26 26) u84 84) u90 90)⟩,⟨⟨Z436,(R Z7741 u28 28),Z436,Z436⟩,(R u65 Z1689 65),(R u121 Z2963 121),Z6226⟩,⟨(R Z704 u80 80),(R u7 Z1993 7),Z3353,(R (R Z6788 u68 68) u80 80)⟩,⟨(R Z1070 u69 69),(R Z2448 u107 107),Z3759,(R Z6961 u28 28)⟩⟩,⟨⟨⟨Z247,(R Z7461 u80 80),Z247,Z247⟩,(R Z1496 u125 125),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R Z5181 u20 20) u84 84)⟩,⟨⟨(R (R (R Z543 u67 67) u91 91) u107 107),(R Z7762 u28 28),(R (R (R Z543 u67 67) u91 91) u107 107),(R (R (R Z543 u67 67) u91 91) u107 107)⟩,Z1765,Z3114,Z6514⟩,⟨(R u71 Z751 71),(R u102 Z2058 102),Z3443,(R (R Z6846 u28 28) u68 68)⟩,⟨Z1114,(R Z2502 u80 80),Z3829,Z7066⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z7589 u28 28),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u27 Z1566 27),(R u117 Z2862 117),(R (R Z5347 u26 26) u90 90)⟩,⟨⟨Z599,(R Z7799 u44 44),Z599,Z599⟩,(R u36 Z1834 36),(R u126 Z3206 126),(R Z6695 u44 44)⟩,⟨(R u65 Z849 65),Z2295,Z3528,(R Z6875 u68 68)⟩,⟨(R u7 Z1146 7),(R Z2581 u58 58),Z3876,(R Z7136 u28 28)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z7669 u44 44),(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u56 Z2897 56),Z5580⟩,⟨⟨(R Z649 u69 69),Z7835,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u102 Z1955 102),(R Z3263 u125 125),(R (R Z6754 u28 28) u68 68)⟩,⟨(R (R Z940 u3 3) u20 20),(R u126 (R u102 Z2394 102) 126),Z3620,Z6895⟩,⟨(R Z1203 u20 20),Z2640,(R (R Z4907 u20 20) u84 84),(R Z7248 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z7372,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1447,(R u56 Z2667 56),(R (R (R (R Z5086 u20 20) u26 26) u84 84) u90 90)⟩,⟨⟨Z467,(R Z7745 u28 28),Z467,Z467⟩,(R u65 Z1698 65),(R u121 Z3045 121),Z6374⟩,⟨(R u7 Z713 7),(R u71 Z2007 71),Z3373,(R (R Z6808 u28 28) u68 68)⟩,⟨Z1080,(R Z2452 u107 107),Z3775,(R Z7012 u44 44)⟩⟩,⟨⟨⟨Z287,(R (R Z7470 u44 44) u80 80),Z287,Z287⟩,(R u126 Z1535 126),(R u117 Z2764 117),(R (R Z5201 u26 26) u90 90)⟩,⟨⟨Z547,(R Z7766 u28 28),Z547,Z547⟩,(R (R Z1814 u67 67) u100 100),Z3119,(R Z6562 u28 28)⟩,⟨Z774,(R u121 Z2128 121),Z3470,(R Z6858 u68 68)⟩,⟨(R Z1125 u118 118),(R Z2506 u80 80),Z3858,(R Z7074 u80 80)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z7593 u28 28) u44 44),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1588,(R u117 Z2866 117),(R (R Z5392 u26 26) u90 90)⟩,⟨⟨(R Z621 u5 5),(R Z7808 u44 44),(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R (R Z1894 u5 5) u38 38) u53 53),Z3231,(R (R Z6716 u68 68) u80 80)⟩,⟨(R u65 Z856 65),Z2323,Z3550,(R Z6881 u68 68)⟩,⟨(R u71 Z1161 71),Z2596,Z3880,Z7153⟩⟩,⟨⟨⟨Z387,(R (R Z7693 u28 28) u44 44),Z387,Z387⟩,Z1637,(R u57 Z2942 57),(R Z5974 u68 68)⟩,⟨⟨Z653,(R Z7851 u44 44),Z653,Z653⟩,(R u102 Z1968 102),(R u126 Z3302 126),(R Z6762 u68 68)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R u43 Z2406 43),Z3670,Z6899⟩,⟨(R (R Z1230 u84 84) u120 120),Z2645,(R (R Z4938 u26 26) u90 90),(R Z7254 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z7390,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1470 u30 30),(R u56 Z2677 56),(R (R Z5120 u20 20) u84 84)⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R (R Z7750 u28 28) u44 44),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,(R u65 Z1704 65),Z3071,Z6398⟩,⟨(R u7 Z722 7),(R u71 Z2016 71),Z3382,(R (R Z6835 u44 44) u68 68)⟩,⟨(R Z1098 u30 30),(R (R (R Z2475 u44 44) u46 46) u64 64),Z3782,(R Z7043 u28 28)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R Z7491 u28 28),(R u102 Z291 102),(R u102 Z291 102)⟩,(R u126 Z1546 126),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z5327 u26 26) u90 90)⟩,⟨⟨Z575,(R Z7778 u44 44),Z575,Z575⟩,(R u36 Z1819 36),(R u62 (R u57 Z3125 57) 62),Z6622⟩,⟨Z811,(R u43 Z2207 43),Z3500,(R Z6863 u68 68)⟩,⟨Z1129,(R u121 Z2535 121),Z3862,(R Z7080 u80 80)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z7598,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1600 u91 91),(R u56 Z2881 56),(R (R Z5403 u26 26) u90 90)⟩,⟨⟨Z631,Z7815,Z631,Z631⟩,(R u117 (R u102 Z1900 102) 117),Z3246,(R Z6737 u68 68)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z2344 u125 125),Z3593,Z6887⟩,⟨(R u71 Z1169 71),(R Z2611 u118 118),Z3885,(R Z7168 u44 44)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z7728 u44 44),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1653 u80 80),(R u121 Z2951 121),(R Z6010 u68 68)⟩,⟨Z683,(R (R u102 Z1975 102) u118 118),Z3319,(R Z6772 u68 68)⟩,⟨(R (R Z1046 u5 5) u53 53),Z2425,Z3713,Z6924⟩,⟨(R (R Z1234 u84 84) u120 120),Z2649,Z5042,(R Z7288 u44 44)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16571 ok16571)
