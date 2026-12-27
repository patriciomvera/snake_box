import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s15226 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 136353133035596) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 106114751783085) (lf 7315497005) (lf 12214255640)) (node (node (lf 1433739) (lf 130857453862920) (lf 1433739) (lf 1433739)) (lf 106115691389105) (lf 3162371) (lf 10469851164)) (node (node (lf 6375858207) (lf 1044949473899970598) (lf 6375858207) (lf 6375858207)) (lf 114362968260748) (lf 3342663) (lf 94565113954348)) (node (lf 1400875) (lf 1843423) (lf 1026906483658555403) (lf 837769593363054646))) (node (node (node (lf 7158066364012550996100) (lf 1071946879120293924) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 169332575739954) (lf 1007735) (lf 16643981336)) (node (node (lf 11879456909) (lf 1071984264059142156) (lf 11879456909) (lf 11879456909)) (lf 15235375299) (lf 3244303) (lf 109955995041832)) (node (node (lf 15101075613) (lf 15570763844) (lf 15101075613) (lf 15101075613)) (lf 13893198023) (lf 3391845) (lf 918828889097732140)) (node (lf 26941055082509) (lf 1035953273856082082) (lf 1116987274916986924) (lf 125356540198966))) (node (node (node (lf 1630343) (lf 90164517175304) (lf 1630343) (lf 1630343)) (lf 11585104751532957909034) (lf 8121147495) (lf 9150359765465805717532)) (node (node (lf 47832447000599) (lf 828753601236353050) (lf 47832447000599) (lf 47832447000599)) (lf 1035941177416278150) (lf 3391789) (lf 864793387331960872)) (node (node (lf 15235080355) (lf 1044949476047454278) (lf 15235080355) (lf 15235080355)) (lf 123709085556881) (lf 3482023) (lf 100061329932340)) (node (lf 8707709976289488486564) (lf 128108608643271) (lf 1026930675263766600) (lf 900825485704495168))) (node (node (node (lf 95118293049477) (lf 108863999754248) (lf 95118293049477) (lf 95118293049477)) (lf 34638576148511) (lf 16712016057) (lf 7527172387765978988572)) (node (node (lf 1286173) (lf 8781650068370359042084) (lf 1286173) (lf 1286173)) (lf 13758980291) (lf 3440955) (lf 1026943867054456872)) (node (lf 1026915284114751620) (lf 1818778) (lf 3416479) (lf 13690830900)) (node (lf 12819243183) (lf 136355080077512) (lf 15435874315) (lf 9150593976835685220424)))) (node (node (node (node (lf 1335429) (lf 16643981398) (lf 1335429) (lf 1335429)) (lf 105564995960976) (lf 130307430383788) (lf 102261695397912)) (node (node (lf 1695879) (lf 1044925282898968588) (lf 1695879) (lf 1695879)) (lf 12953559217) (lf 3482023) (lf 837764092583575592)) (node (node (lf 1826975) (lf 1044943976610185258) (lf 1826975) (lf 1826975)) (lf 5436465227) (lf 3244363) (lf 7527091331768779194412)) (node (lf 90067113590792198824411146) (lf 2105569) (lf 94560953106443) (lf 8486367065097252634678))) (node (node (node (lf 4630618117) (lf 738667307118723080) (lf 4630618117) (lf 4630618117)) (lf 105015642841255) (lf 1007667) (lf 837755296490520604)) (node (node (lf 14027202705) (lf 828753600967917590) (lf 14027202705) (lf 14027202705)) (lf 11953832472922519257092) (lf 3490073) (lf 125351036878888)) (node (node (lf 123158188507292) (lf 999913478834339920) (lf 123158188507292) (lf 123158188507292)) (lf 16040845519) (lf 3359079) (lf 8412724198492798189612)) (node (lf 11068532859376786243596) (lf 13134604257418382426148) (lf 425995) (lf 8265042167208377647162))) (node (node (node (lf 221195) (lf 91264028819464) (lf 221195) (lf 221195)) (lf 855787295844221082) (lf 7986798647) (lf 1008892084880834588)) (node (node (lf 819742003734659206) (lf 828759099465662500) (lf 819742003734659206) (lf 819742003734659206)) (lf 40136939708425) (lf 3522861) (lf 102261695397928)) (node (node (lf 55528088969251) (lf 1071984268219891786) (lf 55528088969251) (lf 55528088969251)) (lf 1008921229322158224) (lf 3252619) (lf 12214255668)) (node (lf 8707709976289488437388) (lf 128108608413863) (lf 112155958018059) (lf 125357211287616))) (node (node (node (lf 7526974222789667537028) (lf 108856349327368) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 106115691372719) (lf 1007725) (lf 109961632350236)) (node (node (lf 1279072873654468620) (lf 855785095410728998) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 44535388921925) (lf 3473729) (lf 1117018059967332392)) (node (lf 88859811084653856798556166) (lf 6510321693) (lf 3539325) (lf 1117015860944044084)) (node (lf 16040452267) (lf 109412288176133265261412394) (lf 918820090991050776) (lf 126457259802696)))) (node (node (node (node (lf 1335431) (lf 1117015860944126048) (lf 1335431) (lf 1335431)) (lf 3959857203) (lf 16040902830) (lf 112157300195352)) (node (node (lf 7600842271574581133446) (lf 1044931879968833548) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 17248559281) (lf 3326217) (lf 94563771711528)) (node (node (lf 12819095703) (lf 936849889374634032) (lf 12819095703) (lf 12819095703)) (lf 5302214727) (lf 3178833) (lf 9150422824656682041388)) (node (lf 6862972516324592599178) (lf 7181475939) (lf 9060401192) (lf 918834386655871030))) (node (node (node (lf 1351813) (lf 936825693675814920) (lf 1351813) (lf 1351813)) (lf 9076626847213796245654) (lf 111830139851395718072385586) (lf 1116978477548240924)) (node (node (lf 1269907) (lf 828759098526138390) (lf 1269907) (lf 1269907)) (lf 98530627489893313900199942) (lf 3522845) (lf 837769590141796392)) (node (node (lf 2885984291) (lf 999907975236206660) (lf 2885984291) (lf 2885984291)) (lf 5436448841) (lf 3359083) (lf 9150611975841031946284)) (node (lf 130303739125925) (lf 1062977070778040484) (lf 100062672109579) (lf 918836585679126586))) (node (node (node (lf 1269899) (lf 93463052107784) (lf 1269899) (lf 1269899)) (lf 12685107373) (lf 136356019617974) (lf 7084369465202851627036)) (node (node (lf 10671595675) (lf 891802890871013412) (lf 10671595675) (lf 10671595675)) (lf 14027399367) (lf 3375413) (lf 1026926274868150312)) (node (lf 55528894308389) (lf 12618104422856248672326) (lf 3449251) (lf 1026926274868150324)) (node (lf 4228259887) (lf 9076870067985174806694) (lf 704523) (lf 8265060189303468556360))) (node (node (node (lf 385055) (lf 15569813512) (lf 385055) (lf 385055)) (lf 864796144299262110) (lf 2105581) (lf 8486511165991677591580)) (node (node (lf 12684861595) (lf 936849888703545382) (lf 12684861595) (lf 12684861595)) (lf 51132727140421) (lf 3178821) (lf 868392)) (node (lf 819750800901554310) (lf 15101321423) (lf 109960223064088) (lf 15435874356)) (node (lf 1450033) (lf 7315742821) (lf 94560953106456) (lf 1008918473831350348)))) (node (node (node (node (lf 1597579) (lf 136354743648356) (lf 1597579) (lf 1597579)) (lf 12282388627) (lf 7449747505) (lf 15033171992)) (node (node (lf 5435957261) (lf 1071933684510654476) (lf 5435957261) (lf 5435957261)) (lf 5033730115) (lf 3293453) (lf 11543085096)) (node (node (lf 15100797085) (lf 7674737344151785357360) (lf 15100797085) (lf 15100797085)) (lf 14027448523) (lf 3359063) (lf 105564659515436)) (node (lf 1417261) (lf 15369789635) (lf 819749693805658123) (lf 1008906379203444790))) (node (node (node (lf 319495) (lf 936831191234035720) (lf 319495) (lf 319495)) (lf 12886417590) (lf 16510632114) (lf 7527046286976412385308)) (node (node (lf 1286277) (lf 7674737329858134196246) (lf 1286277) (lf 1286277)) (lf 127007083520195) (lf 3457321) (lf 1008906378532012072)) (node (node (lf 12013838499) (lf 130857453862980) (lf 12013838499) (lf 12013838499)) (lf 101553310987325458780586000) (lf 3539307) (lf 136350985551916)) (node (lf 130304007577741) (lf 1892455) (lf 12482723851) (lf 125356808634426))) (node (node (node (lf 80999653353768227677749252) (lf 891809487940616200) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 12684992669) (lf 206716307161204) (lf 100066027552796)) (node (node (lf 102815008776339) (lf 1044943976207532068) (lf 102815008776339) (lf 102815008776339)) (lf 1663051) (lf 3506485) (lf 1008918473160097832)) (node (lf 125905692565637) (lf 2040009) (lf 3187075) (lf 1008918473160097844)) (node (lf 4228243495) (lf 136904835899593) (lf 15033171979) (lf 112163608428616))) (node (node (node (lf 1302673) (lf 999913472794427400) (lf 1302673) (lf 1302673)) (lf 175926223028272) (lf 17249018081) (lf 9150611967044938924060)) (node (node (lf 1302559) (lf 891803990382641190) (lf 1302559) (lf 1302559)) (lf 100344827939109294114947084) (lf 3162439) (lf 900814488306352172)) (node (lf 22542605918217) (lf 193520556818524) (lf 123154362794008) (lf 7084387493895012302902)) (node (lf 4362477613) (lf 893005) (lf 327704) (lf 125358016593996))))) (node (node (node (node (node (lf 1106053) (lf 1117015860944044118) (lf 1106053) (lf 1106053)) (lf 106114751766673) (lf 15906676941) (lf 918836583665713176)) (node (node (lf 1695883) (lf 828744804203675660) (lf 1695883) (lf 1695883)) (lf 12953575601) (lf 3195139) (lf 136349911810076)) (node (node (lf 1302683) (lf 1044931881982099498) (lf 1302683) (lf 1302683)) (lf 129756131049612) (lf 3490121) (lf 1116987273641361452)) (node (lf 58826892337187) (lf 17248821471) (lf 85769020735499) (lf 102266795671606))) (node (node (node (lf 872488965) (lf 101166881923120) (lf 872488965) (lf 872488965)) (lf 169332575739940) (lf 974947) (lf 774704900767809564)) (node (node (lf 14026940557) (lf 6493992586751244533782) (lf 14026940557) (lf 14026940557)) (lf 124258371551427) (lf 3293455) (lf 112155286732840)) (node (node (lf 15101075601) (lf 936857586492899398) (lf 15101075601) (lf 15101075601)) (lf 14966972619) (lf 3424613) (lf 9150503889449974857772)) (node (lf 11068532859376786292772) (lf 1876069) (lf 11543085067) (lf 126456051843126))) (node (node (node (lf 40134926082057) (lf 127554354970632) (lf 40134926082057) (lf 40134926082057)) (lf 11585104751532957909018) (lf 8121147479) (lf 94568469331996)) (node (node (lf 100615985488019) (lf 828759098794573850) (lf 100615985488019) (lf 100615985488019)) (lf 1035941177349128326) (lf 3440941) (lf 102260353220648)) (node (node (lf 12013887651) (lf 8781587036667273412678) (lf 12013887651) (lf 12013887651)) (lf 1008921229322191048) (lf 3539313) (lf 1008906378532012084)) (node (lf 8707655931444491223180) (lf 128108608643239) (lf 1035937874518523976) (lf 109964048269376))) (node (node (node (lf 112711552835717) (lf 114361557975048) (lf 112711552835717) (lf 112711552835717)) (lf 106115691405495) (lf 1153058410315186360) (lf 8265042150715703230492)) (node (node (lf 156132597514252) (lf 1071984265669754916) (lf 156132597514252) (lf 156132597514252)) (lf 13893198019) (lf 3350935) (lf 123152416636968)) (node (lf 125355869642884) (lf 14899822746) (lf 3441021) (lf 136347495612468)) (node (lf 16040468655) (lf 61030076604459) (lf 868363) (lf 123158724870216)))) (node (node (node (node (lf 1597573) (lf 9150612004428334268512) (lf 1597573) (lf 1597573)) (lf 105564995944592) (lf 7449960551) (lf 13422362648)) (node (node (lf 1433759) (lf 8781388846397831544844) (lf 1433759) (lf 1433759)) (lf 12953526449) (lf 3514795) (lf 864785690750451752)) (node (node (lf 10671579287) (lf 1071984266072408106) (lf 10671579287) (lf 10671579287)) (lf 5436465223) (lf 3342667) (lf 819749697295401004)) (node (lf 90068884478223274941366282) (lf 17248821457) (lf 100064618266664) (lf 105565330604086))) (node (node (node (lf 4630814725) (lf 765688905285599240) (lf 4630814725) (lf 4630814725)) (lf 7010591510958326464662) (lf 811091) (lf 918820090991149084)) (node (node (lf 1204243) (lf 1044926383081701398) (lf 1204243) (lf 1204243)) (lf 97926681079912863791333380) (lf 3391773) (lf 126450682724392)) (node (node (lf 123158188507280) (lf 127557308973136) (lf 123158188507280) (lf 123158188507280)) (lf 1712209) (lf 3408231) (lf 1008900881645305900)) (node (lf 97318390292645) (lf 13134604257418382180388) (lf 900819990092513334) (lf 8486403096093294919738))) (node (node (node (lf 352267) (lf 891803990382395400) (lf 352267) (lf 352267)) (lf 855787295844155546) (lf 16712130791) (lf 1026906483658752028)) (node (node (lf 18790686742) (lf 1044931881579446308) (lf 18790686742) (lf 18790686742)) (lf 44535120453641) (lf 3178801) (lf 1116994970222805032)) (node (node (lf 55528894275619) (lf 1071984268622544976) (lf 55528894275619) (lf 55528894275619)) (lf 1008921229187940496) (lf 3375481) (lf 102261695397940)) (node (lf 1433647) (lf 9076870068535266394310) (lf 112157300195339) (lf 126456722931776))) (node (node (node (lf 7527046280383705464964) (lf 111055641018376) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 106115691372703) (lf 1007709) (lf 918820093004709916)) (node (node (lf 156136825397260) (lf 101166210383910) (lf 156136825397260) (lf 156136825397260)) (lf 51132727140427) (lf 3506497) (lf 15301640232)) (node (lf 88859811120685952352403462) (lf 6241755165) (lf 3383707) (lf 15033172020)) (node (lf 12819226791) (lf 109412288167125515646877738) (lf 1035913683047514136) (lf 13422641224)))) (node (node (node (node (lf 1597575) (lf 136354475212896) (lf 1597575) (lf 1597575)) (lf 3557187603) (lf 131407076245678) (lf 125351037157400)) (node (node (lf 1187857) (lf 8781442889593360089100) (lf 1187857) (lf 1187857)) (lf 9445602264933595545776) (lf 3178765) (lf 1008900880973791272)) (node (node (lf 14966579351) (lf 127555698294832) (lf 14966579351) (lf 14966579351)) (lf 6375989323) (lf 3211601) (lf 102266124582956)) (node (lf 783720904639398026) (lf 6778806339) (lf 7113867275) (lf 9150503894947532996662))) (node (node (node (lf 1105927) (lf 747680004065902600) (lf 1105927) (lf 1105927)) (lf 9076653869361651826838) (lf 2023651) (lf 10469310492)) (node (node (lf 1466515) (lf 127555698081814) (lf 1466515) (lf 1466515)) (lf 98531217785703672605851654) (lf 3227943) (lf 864791188308672552)) (node (node (lf 2886000675) (lf 127556636950596) (lf 2886000675) (lf 2886000675)) (lf 6510223437) (lf 3391851) (lf 126455380754476)) (node (lf 130303739125901) (lf 127558718603428) (lf 918836587893719098) (lf 9150503897146556252218))) (node (node (node (lf 1400971) (lf 891806189405683720) (lf 1400971) (lf 1400971)) (lf 12685107357) (lf 2039929) (lf 7527091322972686172188)) (node (node (lf 102814874558611) (lf 936838887815807012) (lf 102814874558611) (lf 102814874558611)) (lf 15638012103) (lf 3391797) (lf 1116998268757737512)) (node (lf 55528894341157) (lf 12618104419007622332438) (lf 3473785) (lf 12885426228)) (node (lf 3154468903) (lf 136904835916005) (lf 1035951068658057312) (lf 8486421118188385828936))) (node (node (node (lf 81605370723245044590002182) (lf 936857579513495560) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 864796144030826654) (lf 2105533) (lf 1008892085552283676)) (node (node (lf 1286285) (lf 999900283486847014) (lf 1286285) (lf 1286285)) (lf 44535388872717) (lf 3195205) (lf 16643981352)) (node (lf 1035923583015338118) (lf 123160269275294) (lf 112155286503431) (lf 136347495776308)) (node (lf 3288719401) (lf 7315742797) (lf 3489988632) (lf 9150593979034708475980)))) (node (node (node (node (lf 1335443) (lf 136354877866086) (lf 1335443) (lf 1335443)) (lf 12550824099) (lf 202317522370640) (lf 15301640216)) (node (node (lf 3288473609) (lf 7674737324360576057356) (lf 3288473609) (lf 3288473609)) (lf 5033746499) (lf 3326221) (lf 100059182432296)) (node (node (lf 15101075615) (lf 1071984266475061296) (lf 15101075615) (lf 15101075615)) (lf 14027448519) (lf 3318163) (lf 900814490588217388)) (node (lf 26941055131685) (lf 15369789603) (lf 900814492534374444) (lf 9150593966940080570422))) (node (node (node (lf 581639) (lf 127553415331848) (lf 581639) (lf 581639)) (lf 16644513974) (lf 991349) (lf 8264916049926136627228)) (node (node (lf 10470178948) (lf 1044943975268007958) (lf 10470178948) (lf 10470178948)) (lf 927851487757353094) (lf 3195179) (lf 1026920777309929512)) (node (node (lf 15235063971) (lf 7674755370644922777670) (lf 15235063971) (lf 15235063971)) (lf 114912858317001) (lf 3408241) (lf 837769590141796404)) (node (lf 103915460010125) (lf 61029808136231) (lf 12885426187) (lf 126456320278586))) (node (node (node (lf 81000833945388945089052676) (lf 936845484885409800) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 864795044787617948) (lf 25233924212) (lf 7379535384781250838556)) (node (node (lf 12550660251) (lf 8781541981979301953572) (lf 12550660251) (lf 12550660251)) (lf 12175202411205714526218) (lf 3522869) (lf 112157300195368)) (node (lf 94569074278532) (lf 16644833480) (lf 3219847) (lf 1035940071326974004)) (node (lf 7449468967) (lf 1117020816129425608) (lf 15033524320) (lf 13422477384))) (node (node (node (lf 1433745) (lf 127557308121096) (lf 1433745) (lf 1433745)) (lf 21475369022) (lf 17249018049) (lf 125354795368476)) (node (node (lf 4228112411) (lf 936839987327434790) (lf 4228112411) (lf 4228112411)) (lf 114912724082829) (lf 3211591) (lf 918828887084269612)) (node (lf 26940786663433) (lf 193520556802128) (lf 1105944) (lf 7527109351664846848054)) (node (lf 4362477609) (lf 892973) (lf 94561490010136) (lf 126457528238156))))) (node (node (node (node (node (lf 1138821) (lf 15301640278) (lf 1138821) (lf 1138821)) (lf 105564995961004) (lf 15906676909) (lf 1026922976333217816)) (node (node (lf 1302663) (lf 7674521151578461880332) (lf 1302663) (lf 1302663)) (lf 106115557171377) (lf 3227907) (lf 94561490010152)) (node (node (lf 1302679) (lf 891806189405896746) (lf 1302679) (lf 1302679)) (lf 129756332400780) (lf 3162443) (lf 11543150636)) (node (lf 58827831877675) (lf 17248821457) (lf 10470088732) (lf 7527136373262611120182))) (node (node (node (lf 2483101701) (lf 114361558327376) (lf 2483101701) (lf 2483101701)) (lf 101717107957927) (lf 974899) (lf 85765396955164)) (node (node (lf 1450129) (lf 1044925283570057238) (lf 1450129) (lf 1450129)) (lf 55530236715075) (lf 3326223) (lf 5771788328)) (node (node (lf 105563720745104) (lf 999907981276201030) (lf 105563720745104) (lf 105563720745104)) (lf 14966972615) (lf 3457381) (lf 112161729380396)) (node (lf 11068532859376786292748) (lf 55531981545509) (lf 109960223064116) (lf 12214681654))) (node (node (node (lf 79791760605864921497911300) (lf 792724797103849480) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11585104749883086422042) (lf 8121147447) (lf 819740897712701468)) (node (node (lf 86871553228934) (lf 828753601907441700) (lf 86871553228934) (lf 86871553228934)) (lf 1646665) (lf 3457325) (lf 1026922976333217832)) (node (node (lf 15235113123) (lf 1071984267951456326) (lf 15235113123) (lf 15235113123)) (lf 941365585509941392) (lf 3359091) (lf 1035927976698888244)) (node (lf 8707709976289488486540) (lf 131407277777095) (lf 13422878792) (lf 112163071557696))) (node (node (node (lf 112711552966797) (lf 122058139484168) (lf 112711552966797) (lf 112711552966797)) (lf 106115691405487) (lf 1007723) (lf 8486403079600620503068)) (node (node (lf 156136825397274) (lf 828755801064947750) (lf 156136825397274) (lf 156136825397274)) (lf 927853687049044106) (lf 3408193) (lf 1117015860944044072)) (node (lf 56628540153895) (lf 1654938) (lf 3473789) (lf 704564)) (node (lf 11745452199) (lf 109412288176133265261609034) (lf 16644104312) (lf 125357748158536)))) (node (node (node (node (lf 1138823) (lf 125359358771296) (lf 1138823) (lf 1138823)) (lf 1466419) (lf 7449960527) (lf 112155958018072)) (node (node (lf 1695903) (lf 828753600296828940) (lf 1695903) (lf 1695903)) (lf 141300197695665) (lf 3211529) (lf 900814488306286632)) (node (node (lf 12819095707) (lf 101166881472560) (lf 12819095707) (lf 12819095707)) (lf 6376005711) (lf 3391821) (lf 100067101294636)) (node (lf 102816082665643) (lf 1859683) (lf 109960223064104) (lf 109963377180726))) (node (node (node (lf 1155205) (lf 76970377445384) (lf 1155205) (lf 1155205)) (lf 9076653869361651925158) (lf 811059) (lf 1008892084880736284)) (node (node (lf 3422773267) (lf 7674611229068567592982) (lf 3422773267) (lf 3422773267)) (lf 11953940559313576148996) (lf 3440925) (lf 136347495333928)) (node (node (lf 123158188490896) (lf 130857454469230) (lf 123158188490896) (lf 123158188490896)) (lf 5436465225) (lf 3424615) (lf 9150593961442522431532)) (node (lf 130304007577771) (lf 130307766132901) (lf 918834384642424843) (lf 109963645616186))) (node (node (node (lf 614411) (lf 936839987327189000) (lf 614411) (lf 614411)) (lf 846779546229620890) (lf 16712130743) (lf 1116978477548339228)) (node (node (lf 18790686728) (lf 8781442902787499622436) (lf 18790686728) (lf 18790686728)) (lf 44535120437257) (lf 3211569) (lf 12482723880)) (node (lf 29140078370853) (lf 5839151123) (lf 3408249) (lf 1116994970222805044)) (node (lf 3288719403) (lf 9076870068535266394278) (lf 13690830859) (lf 12885770304))) (node (node (node (lf 7527046286980775231620) (lf 114354578554888) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 105015911309487) (lf 893021) (lf 112160655638556)) (node (node (lf 1286299) (lf 891813892429758502) (lf 1286299) (lf 1286299)) (lf 44535388921869) (lf 3522881) (lf 15435874344)) (node (lf 127005875298467) (lf 1826911) (lf 9060024331) (lf 1117018059967332404)) (node (lf 16040452263) (lf 1941613) (lf 85769020735512) (lf 136352864600136)))) (node (node (node (node (lf 1204363) (lf 1117018059967381604) (lf 1204363) (lf 1204363)) (lf 12550856883) (lf 16040706222) (lf 126450683002904)) (node (node (lf 1140957193) (lf 891789696731480076) (lf 1140957193) (lf 1140957193)) (lf 1597507) (lf 3195149) (lf 1026915279751708712)) (node (node (lf 14966841503) (lf 891809487940780080) (lf 14966841503) (lf 14966841503)) (lf 6375989319) (lf 3244369) (lf 8412580083304722071596)) (node (lf 837765199746654346) (lf 7181492323) (lf 327691) (lf 112162400469046))) (node (node (node (lf 73735) (lf 82467935666184) (lf 73735) (lf 73735)) (lf 9076653868811560468630) (lf 2023603) (lf 774704901304713244)) (node (node (lf 10403111059) (lf 891795194289618966) (lf 10403111059) (lf 10403111059)) (lf 98531217821735768226848774) (lf 3309863) (lf 900819985864507432)) (node (node (lf 11208532131) (lf 999913472794427460) (lf 11208532131) (lf 11208532131)) (lf 6510223433) (lf 3441003) (lf 1116987273641803820)) (node (lf 97318390243469) (lf 129757741858980) (lf 102260353220615) (lf 112162668904506))) (node (node (node (lf 1663115) (lf 101166881308680) (lf 1663115) (lf 1663115)) (lf 12953559213) (lf 206716307161204) (lf 8264961085922410414108)) (node (node (lf 10537361555) (lf 1071946878650187812) (lf 10537361555) (lf 10537361555)) (lf 15638077641) (lf 3424565) (lf 12885426216)) (node (lf 55528894275589) (lf 1843401) (lf 3506553) (lf 1026930672914726964)) (node (lf 4228243499) (lf 128108608659657) (lf 123152416636939) (lf 918844282260521032))) (node (node (node (lf 1187979) (lf 999907975236206600) (lf 1187979) (lf 1187979)) (lf 860289795624386718) (lf 1941693) (lf 123155772080156)) (node (node (lf 1548445) (lf 127555698212902) (lf 1548445) (lf 1548445)) (lf 51132727140365) (lf 3227973) (lf 819749693805723692)) (node (lf 1035927981061849222) (lf 1843297) (lf 112155286503435) (lf 868404)) (node (lf 35737416605737) (lf 7315742765) (lf 102258474024984) (lf 123158993305676)))) (node (node (node (node (lf 1597587) (lf 16643981418) (lf 1597587) (lf 1597587)) (lf 12550824083) (lf 202317522370608) (lf 15435874328)) (node (node (lf 5435957257) (lf 8781541968785162420236) (lf 5435957257) (lf 5435957257)) (lf 13624729795) (lf 3162383) (lf 102258474123304)) (node (node (lf 12953297041) (lf 108863999754308) (lf 12953297041) (lf 12953297041)) (lf 14966989007) (lf 3490145) (lf 109962706092076)) (node (lf 26941055131661) (lf 15504007363) (lf 94567060389932) (lf 123157516910646))) (node (node (node (lf 1237127) (lf 765702099425329160) (lf 1237127) (lf 1237127)) (lf 16644571321) (lf 958565) (lf 8412490002516081475612)) (node (node (lf 47830433718291) (lf 7674755344256643710998) (lf 47830433718291) (lf 47830433718291)) (lf 8486430125394151096454) (lf 3244331) (lf 100062672109608)) (node (node (lf 11476983971) (lf 8191264204709729747014) (lf 11476983971) (lf 11476983971)) (lf 123709085556937) (lf 3441009) (lf 864791188308672564)) (node (lf 130303739076749) (lf 13208400242012121219142) (lf 918844280247222283) (lf 12483117114))) (node (node (node (lf 81000834017446539126980612) (lf 127555160375304) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1564735) (lf 16712130745) (lf 7527109337371195686940)) (node (node (lf 12550627475) (lf 1044949473765752868) (lf 12550627475) (lf 12550627475)) (lf 99740291179273090748661770) (lf 3359035) (lf 1117004865827602472)) (node (lf 125355869642914) (lf 14966939803) (lf 3375485) (lf 112157300195380)) (node (lf 11879702699) (lf 136355080093924) (lf 125351439925259) (lf 8486511190180933402696))) (node (node (node (lf 1695889) (lf 1071971067906097160) (lf 1695889) (lf 1695889)) (lf 21475369008) (lf 17248821441) (lf 126454307012636)) (node (node (lf 4228112407) (lf 7674737338654227218470) (lf 4228112407) (lf 4228112407)) (lf 130305886871693) (lf 3227975) (lf 94563771777068)) (node (lf 26940786647049) (lf 15101321425) (lf 774704900767711243) (lf 8264979114614571089974)) (node (lf 4362477585) (lf 7315693645) (lf 94563771711512) (lf 1117004865827848268))))) (node (node (node (node (node (lf 1204357) (lf 15435874390) (lf 1204357) (lf 1204357)) (lf 97318457409680) (lf 15906480301) (lf 1035930175722176536)) (node (node (lf 1433735) (lf 8781325796003048243212) (lf 1433735) (lf 1433735)) (lf 12953559225) (lf 3318163) (lf 819749693805658152)) (node (node (lf 1564831) (lf 7674737340853250474026) (lf 1564831) (lf 1564831)) (lf 1695823) (lf 3195211) (lf 7084369473998944649260)) (node (lf 58827831894059) (lf 1843409) (lf 10469212171) (lf 8412580088802280210486))) (node (node (node (lf 2483134469) (lf 130857453920366) (lf 2483134469) (lf 2483134469)) (lf 105015777091751) (lf 1007715) (lf 819740897712603164)) (node (node (lf 1712273) (lf 8781388851895389683734) (lf 1712273) (lf 1712273)) (lf 55530505183301) (lf 3408153) (lf 123151745187880)) (node (node (lf 123155906789520) (lf 127556637884486) (lf 123155906789520) (lf 123155906789520)) (lf 16040714439) (lf 3539301) (lf 1116987273641639980)) (node (lf 11068532857727317475340) (lf 13134604257418382426180) (lf 1105972) (lf 136351656640566))) (node (node (node (lf 106507) (lf 101166210138120) (lf 106507) (lf 106507)) (lf 855787295844221098) (lf 7986798679) (lf 918820090991247388)) (node (node (lf 100066162565254) (lf 1044928583044513828) (lf 100066162565254) (lf 100066162565254)) (lf 44535120453701) (lf 3506477) (lf 1035930175722176552)) (node (node (lf 1351717) (lf 8191291228506517274698) (lf 1351717) (lf 1351717)) (lf 1008921229322190992) (lf 3391859) (lf 1116992771199516724)) (node (lf 8707709974640019669132) (lf 135805324288199) (lf 13422911560) (lf 123158187999296))) (node (node (node (lf 6346382602072256233604) (lf 15570763784) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 106115691405471) (lf 1007675) (lf 900805694495195164)) (node (node (lf 1279072873654468620) (lf 828759099599880230) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 1679437) (lf 3440961) (lf 15033172008)) (node (lf 88858040197222780681601030) (lf 6510321741) (lf 3506557) (lf 1026943867054456884)) (node (lf 12819226795) (lf 109412288176133265261609002) (lf 16643981323) (lf 1035937872572366920)))) (node (node (node (node (lf 1204359) (lf 126458870415456) (lf 1204359) (lf 1204359)) (lf 3691421747) (lf 16040902862) (lf 1035940071326973976)) (node (node (lf 1695919) (lf 1044928581433901068) (lf 1695919) (lf 1695919)) (lf 17248559289) (lf 3227913) (lf 918828887084204072)) (node (node (lf 14966579355) (lf 891813893100847152) (lf 14966579355) (lf 14966579355)) (lf 7449747535) (lf 3457357) (lf 837764095804915756)) (node (lf 102815948431523) (lf 6913040483) (lf 112155286634507) (lf 8265060179407863906358))) (node (node (node (lf 11074117765) (lf 891789696731021320) (lf 11074117765) (lf 11074117765)) (lf 9076653869361651925142) (lf 679987) (lf 1026906483658653724)) (node (node (lf 1237139) (lf 8781415873493153955862) (lf 1237139) (lf 1237139)) (lf 56630687899719) (lf 3490077) (lf 426024)) (node (node (lf 2617548835) (lf 936857579513495620) (lf 2617548835) (lf 2617548835)) (lf 6510223439) (lf 3457383) (lf 123156845821996)) (node (lf 95119232770189) (lf 129757943210210) (lf 1008906381149601846) (lf 8265060181606887161914))) (node (node (node (lf 1155211) (lf 127554489204744) (lf 1155211) (lf 1155211)) (lf 12953559227) (lf 16577781943) (lf 10469408796)) (node (node (lf 1269787) (lf 127555698196516) (lf 1269787) (lf 1269787)) (lf 1477224663142154308) (lf 3244337) (lf 1008911876090232872)) (node (lf 55528357437477) (lf 52232641372183) (lf 3424633) (lf 12482723892)) (node (lf 3288719399) (lf 9076843046387410583718) (lf 1106006) (lf 136352327729216))) (node (node (node (lf 253969) (lf 122052099473416) (lf 253969) (lf 253969)) (lf 105015911309471) (lf 1711434936395595868) (lf 10469687324)) (node (node (lf 10537361549) (lf 909828290939273254) (lf 10537361549) (lf 10537361549)) (lf 42336231399437) (lf 3547567) (lf 136347495776296)) (node (lf 127005875364007) (lf 53332690001951) (lf 9060024344) (lf 15301640244)) (node (lf 16040583343) (lf 893035) (lf 10469212184) (lf 13690912844)))) (node (node (node (node (lf 1335435) (lf 15301689444) (lf 1335435) (lf 1335435)) (lf 12282388643) (lf 131407076245678) (lf 7114244120)) (node (node (lf 3288473613) (lf 936825693676273676) (lf 3288473613) (lf 3288473613)) (lf 4765294659) (lf 3244301) (lf 1116987273641295912)) (node (node (lf 12953313437) (lf 936845484885573680) (lf 12953313437) (lf 12953313437)) (lf 7449731143) (lf 3342673) (lf 9150449846254446313516)) (node (lf 837765199679471754) (lf 15504023779) (lf 94561490010123) (lf 12214517814))) (node (node (node (lf 188423) (lf 891795194289242120) (lf 188423) (lf 188423)) (lf 136902151184567) (lf 1859763) (lf 6715389547731715719196)) (node (node (lf 1286291) (lf 936831191234412566) (lf 1286291) (lf 1286291)) (lf 98531217821735768159698950) (lf 3408169) (lf 918834384642424872)) (node (node (lf 11476967587) (lf 127557308121156) (lf 11476967587) (lf 11476967587)) (lf 6510223377) (lf 3457387) (lf 11543593004)) (node (lf 103915728511117) (lf 129757943210148) (lf 12483354682) (lf 123157785346106))) (node (node (node (lf 42334217805837) (lf 96761587040264) (lf 42334217805837) (lf 42334217805837)) (lf 12953559197) (lf 206716307161204) (lf 9150404801462079504412)) (node (node (lf 12550643867) (lf 7674737337554715590692) (lf 12550643867) (lf 12550643867)) (lf 127557309112518) (lf 3473717) (lf 13422362664)) (node (lf 125905692565667) (lf 2040033) (lf 3539321) (lf 13422362676)) (node (lf 7449468971) (lf 136904835915977) (lf 15033491552) (lf 9150503904843137646664))) (node (node (node (lf 1187975) (lf 127556636950536) (lf 1187975) (lf 1187975)) (lf 1581121) (lf 17181802684) (lf 1026906484061798428)) (node (node (lf 12684861581) (lf 1071957877524906022) (lf 12684861581) (lf 12684861581)) (lf 51132458639373) (lf 3342661) (lf 864785690750517292)) (node (lf 26940786663461) (lf 53332690051153) (lf 9060401176) (lf 16643981364)) (node (lf 3288703017) (lf 893029) (lf 5771690008) (lf 9150611993433217990732)))) (node (node (node (node (lf 1597603) (lf 127554355683364) (lf 1597603) (lf 1597603)) (lf 1387172460461703204) (lf 202317387923504) (lf 868376)) (node (node (lf 1187981) (lf 8781650055176219508748) (lf 1187981) (lf 1187981)) (lf 15235342531) (lf 3211535) (lf 105557411659816)) (node (node (lf 15100780689) (lf 114361557975108) (lf 15100780689) (lf 15100780689)) (lf 16040730831) (lf 3514795) (lf 8265060173910305767468)) (node (lf 24741897609229) (lf 15504007331) (lf 94565113888779) (lf 1026920777712959542))) (node (node (node (lf 1368199) (lf 101166075904008) (lf 1368199) (lf 1368199)) (lf 34638576050203) (lf 958517) (lf 774704904928591900)) (node (node (lf 47830836387863) (lf 8191291199919214952470) (lf 47830836387863) (lf 47830836387863)) (lf 1035937878814244998) (lf 3309867) (lf 12214255656)) (node (node (lf 12013854883) (lf 8191291226307494019142) (lf 12013854883) (lf 12013854883)) (lf 114912724066449) (lf 3457393) (lf 918834384642424884)) (node (lf 6936768500368374268044) (lf 13208400242012121219110) (lf 109960223178824) (lf 136351925076026))) (node (node (node (lf 112711552868493) (lf 12348588040) (lf 112711552868493) (lf 112711552868493)) (lf 35738356244527) (lf 17249018089) (lf 8264979100320919928860)) (node (node (lf 6862900449933387776138) (lf 8781587017975575740452) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 13893214411) (lf 3391803) (lf 13690830888)) (node (lf 125355399856260) (lf 1818826) (lf 3391869) (lf 1117004865827602484)) (node (lf 11879702695) (lf 136355080093896) (lf 15301640203) (lf 1008916274808094792))) (node (node (node (lf 1302667) (lf 127558247759880) (lf 1302667) (lf 1302667)) (lf 106115691421873) (lf 141303889002688) (lf 1116978477548781596)) (node (node (lf 6375596055) (lf 1044943976341749798) (lf 6375596055) (lf 6375596055)) (lf 129756332400842) (lf 3293511) (lf 1008900880973856812)) (node (lf 1333091880732491784) (lf 17248821471) (lf 918820090991050763) (lf 8412553067204515938358)) (node (lf 91880723694654925561987088) (lf 7315693613) (lf 426008) (lf 13691076684))))))
set_option maxRecDepth 524288 in
private def p15226 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb92051c0a3068d27ce28f853493e310fc2a249ef8a8a122420f49ed814601aa4f5c3f1139915761fc848487d30fd42ae852907d127a62a2853107d513862708975131d279e1b6836093cb0ccc1fc82f893c70e6c1cc802081cf0da407349e181ae0d824efc04d00960fbc1f449dd823e046404849db83f206924ecc25108ed275e26481a693ab14c42a249d388de108422a49d1849e11da122c2110489273e09b8192939b013402589c89397153c29a40e78092011c07349c987220faa4d3c04f134d26de003815a935b00c40af49a98212029c4db498b821602d406f4989880e0c0a4c3c0b1020603b406f4983813200a4179805c92e702944b7898892e30e2423b49478222031249ec93d061a0c5449d493d928e0c2c49e496f882a06e44b7429f853e10e20dbc41501e606e40db838b025225be148828908ed0af618d82bc92db006c05d427184e209cc129896c83c30a0c0f0899492db0854126426784ce02424afc297056115ae19282c28ad30c94160456785e6016a2b2c31b057506f610f84d309ca09e20ddc1bd037611da2b0c3b907bd13ce27982ac8abf25c40ad405981360734025819d004601622adc48f0089070e14b82b2837f070c23a81be8ab3006c0b0427b88de13b413d4551839e05dc04b802703421542119c2c506b5062e01680f3031508ae115843504651546023898682c7011c4c540398072058a2a4c09d13591506018896c8a6f011c4d4452d8062056a022c03500890fa623283e887d711941f543e788ca0f9a1f2c46507c9059e01c816680bb011c02e42b380760aca16ec04d05b90ac601d82b0856f00ec15b42b580760ad20b5c03902d505a601c816885b7013416d405b808e016a110c43f0441088e21f8222843f10fc10f424188ce0902122c4670489090e233824288b710ec22d43ab887a0eaa1d3c43d074d0ea621e83a88a471544296451f8aa2148a286c5610abd14162b0850c8983158426044ab8ac212aa000c549000112762ac849c8903156424044ef8ab21412276c4ef09d9136e27784da899313bc26444b189de12c228ec51f0a39140e28f8502895f147c25745318a8214da297c5410a5d143e2a0850e8a4b150429244318ad610c2294c56b0a61145e2b5852889c7138c28b44f789c613da241c55b090513ce2ad84f288df15a423745638ace11ba2afc55f08dd15162b2846e890b158c23744318a8a10c2000c4850001120e241800089031204000451b887e260a266c05312e51316018896e80db013c036406b809e01aa0b8c03f02e10b9602a82e482eb00fc0ba4173807e05ca0cbc053032d064602981908327014c0c9419580a6065215ec0410579032601e80c880d3013c0344067809e019a062c03d0189037e02880de857f010415f42c180820b02096c29d025912fe201847689770e64151449f89ae12662a084c48317027c027806900ce04940c5840704aa07020c5c09f009e01a40338127024a101c0dd895e80b3062c25d84bf0ab6146c266849903fe016413b849e938f11f44e2c25512a5270e20382fe938304241c081268587010416149bf88c20d6a4dec381137704241b949b9878e0dca285c4e30a1526de18e80909317262c02e49b58122005406249b389de13b413e449f81c20492039c073093e141e2ad85069363029409349af807e077c04849ad859a0ce24d5c07d011e081a4d4c02300b9269e04f8090934b0e1c1a444a5894a01ca4d1c0791343022c10346d583ee07e436a449d893a01ca0b1c16302d1151e2b085470861267e01880ba899f123c26744b5800201cc25a848289eb152427a41c5826e0712280c4e30a01262e4c58072933b04dc0ad499b891e125a4cbc08b132d06260258188933307d413e44df8ac2137a4cbc07904112656052820888af115c4c9c46f0a9a15842af44b98a8212e24c8c3d30761153e2a8854e8947128c039498f887e084411049838422087a20ac09f130507be0f784148a7f01e403f853e89671524259448f8a92123a063c03d018d13762b584dc84eb023413a498d887e087c4be8456892b156c24a498b893a156424944a1894201ca27ec54909f926260798124930f01640ff84950ab613324c2c055063202424c1c04f01e614fa27cc55909f112d62ad849e890f121c25a45338ac214ca0b1c4b500e6121c251415d82ba00240b144cb83fe01cc2658559093914fe01680668913122429f49818016007c0ad455d8aba11ba0a0c32b05fd04fe09f814108710de61b4837892ff110422a497d8a9a134e2b084d292f704544b1827092f304ec0104963811e0dca26ac221095311bc4b184d48917122c25445198ad614624bbc2490496086c0c949758aa213521d0c01b003a0e820fec1fd04f925ce0f281928697100c17f4343868601f41a54971827204dc126496f816602ea4b6c0bb0036057a4b5c251049925a612a8476878f01f404681268577010415d43c187820f1c21c496781060224010496588de148c4b1c5510ac504ee09c813b087104b60208321057504a6096807902512586052828b04110e2e1c5847692bf11f423b495d84b211da4adc25708ed256621d84570752255e2a685218ac214824aac46f098a15042b24953880e11da22cc43b088611624a8c43b088a11624a7c3fb03f2107a4a6c1f907f6068a22ac43b08a91fce19883350fe5) (q (ReplayFast.packedGroup 6 0xf441a82c7107100e60098179058a010401f803d001e000c4258847106621241a782c7109a213c1c2846100b211d44148039017603dc45282530b3a06444224013858a010401f816102d20b3400988ed11fa23fc1c389be80b3128c23b401380260e1c2e08013802605a41668161058a010449189410072016207ac0f512e1016623085ae80731184008823d0a5a25a41ad401382d20b340b082c50082004401c8013026604bc0d88059120e162c46b41b1810e0104008890911b206c40c9405988c2128a01cc169059a0b14020882b0af5004e0b482cd02c20b14020801310562502009c169059a05840bc836d058a0224020803d002611842d584a31172246407f809b02f601642b683e1077200e4201831305ca24f2251c08900ee210a209c1a100b901660448087010a01dc0208013000600441ed8403080a0d141728413032601ac49d8943120e016444d416982c205e41628041007a247445a80ff107a24bc04e830d126611842bb80f5071211dc2c88041007e23e42d5891502f6073c251856102d11646020803f11f20044099812f120a23442c5c1b10a59128e020803f11f2073c01984b3090e12842518047120a22540d9841480b30f8c02c4577808224cc119c461046515461cb83ae8a07154c22d41618aee010c16582c902f200f40b08591116d05861c3850305960b24162858b010a01dc532855111a603d4095828f02c1162e16280410b1515de0bc82c505920b2c432834f0aed21960448077007a269445b450385960b240bc82c5011201dc01e85030aee0d3c4324503858a0b24165808900ee00f42818865868a22da281c0430b2205e20b3c12f02cd0b3e28182ce90a3136c111483d858a20ae0448077134916461a785909053003c001825901750bb651983aa81eb003c00180f5017503de03b800301ed06460438011033206441768829033620aa1c0ca0f14610bb60ce81a1107905e60bc838710ca21d41768879058e21ba176c38102f1074e18580331156214402581d3093a124c1f0808900ee004c0018403080a0eb403582e5108220b4435819f05da0172455c0870022064c20283e0914b021c03b8206912f035c10a8248828b05141de487590ca01040bc838110e921960bc804110ca0b341648387070224fa432c1790702219243fca0f131d219643282cb070e24d2432c0411261210e1a2840307c120ee21282208b8715342698a308b830b1453245bf87220fc41d445038a0615522d7c3e107be0e5c1da45ab810e01dc1f08405040d15460428077007e23ec4808127051603cc13b80e1122e154444b4179858a05e41ad458d89a6088a2c5ca650af7248c2bcc2c9123d03de07b80668ae3101c032830484bf0a6c16d424184be09022b7ca3f08b51176231886082f3021445f845d02f20d642bc857088bb11742308179011202141ac83730b8a2374165886488c70b2c166891c88bb118c1ac845c88c7113411b846288bb05e401e858b0af61634165883b0ade1634165803f109e117400180110b56299c0af884302ee0a2c42e45ab8b1a00fc16585af109d16360208877008200f402185bf117515ee0bc857b11ba0b2c43f458b8b5600f42c5803f1156169401e8003002216340b285c30896299c2e0815f02a222922bcc3350af106f610781bc924b07ec13e45af866a16ba2e9ca33043d0aa614b82a88b5f16bc0b285d29203021445fc077025515ee044808506e505e6044808506e60d642bd808500ee00f4480846108ba04ac11b8a65117e05e42b7490186b224a212bc12b04ae049a46ec0411249058623b80030022100c20381608b7f08dc2b7458b818216fa0bcc003002205e40af8a6710f600fc02185ab0b8605944804179807e21ec480817911b915be2b785910182162a535c17b02f22322534c405076d299e020803f072e0f3a494c92914cb022403b83488073073c01c4a6384a209222adc10b0189145619c855b0a292986046807d0255297e09f817094bb094c23b4a5b80620ed252cc5450a620f92294c52909a1295e062823493f7093c4fd49b5807a26d2529c3fd14a525a623e896894ab0e441d34a53854e0e9a527ca4f0a4a0ea44c6c423085a2632528c97d043d293e26b8553043e109422a4a45872e2912526c471070a0c12525c40b072a0f92524c1f1083928b621f8a2c948f239447783e311ed118e23d8462948b0f541d74a438a9a1152520c1f1034928fe2a68a3d89a6263a51dca0f044128e62028476946f0fbc5144a35875228ce29284d69463083c1104a2f92ea146a516c4a90a350d8e041807f00aa01441b9836294571534269851a945310ec22b4a2787220ea2512c05500a20d92511c005002e056a510c5450912106a50fc5450a4a0e9a50ec53107cd286e002801702bd28664ea83e6941f136c5074a178422135250ac08100ea081a509c4890a89284621d84550a9a148428684270751283e2ab84548857079409e817286a3077c09a4145884610ac1a841438286051421c44a3809607342514135826a05ca506c0a5141704240484a09864e0b02503c3f713f128164ab845494071074500c4890aa5158e28e856293ff0e744fec44f0871032608580b50191082e050806a840b082c03d820489cf25d427349fb84c6085412349f9871e0ea24fbc47b08ed27d605880de84e7079c139434786e2) (ReplayFast.packedGroup 6 0x5c01f83db047a24ec49649058eea034c229811910fa02e41aa8413002e00fc1ed823d0ee224b208cc11910f921260c08904868f21f412980d71092007c1a3411984a6046407682729277102c399434793c20d1c1b2490585b20faa10dca2504360d92069c87d06ae207443e83570e6a1ddc4278904802f094c00b80d2920b2414111493587220f92498c47710fa0e0c4f043bd88160ef2402c8050b1f10ec2c74087873a021a281c5030751034e4ff839f01a509ee12e827a925f1304272473587fe0fc439a45038a4a140a494c92908b5162e21e858a9253255c513484b842a212c0c5483582a620d210ec21d109120d641a87048bf30e440bc85f8923b1434484c4e50025241e0a889068ee3102c3b844b187de12c210dc2e1043517ce0a785f2920f20b4482ca33144d24060a985d38ba6289a47fc54507222872253c4d3094d23f61ca8449081605941df45818676160247dc0d706c907b60f68a5e91f30b640ef413383f604ca0a0c2d9028123760fb841c91b307dc0994227844e091a455c8bf06c909ce126827304911d760fc841c8d9f07e40fb86ce897b119440e418986460b92098c20f09a900060988001097a062209bc13711491c061cb83b28df71bec3ae870088af0e5c4fe44299156136c10f8429084a115a13cc1f504f10036028800d116d235e10d8246802f014400b884891a7111422087a291a30e5420583e690fb094c43e48bf86460dca45dc2fd117310ec1f4475d88021d7245bc2490496014c10d48b580ea01fc09540d384a6086c01080d31091086e10d821d0041135621f84d49157155c4e948a583ba064a43eca2513c2035c1b2832310fa0dca434c3ef10d100ce19980328e430fbc390442f885e088244dc20d043d2256131821514ad14f60a6821e879b14f42a78454864f0f3c1e68327057521f6045811512ed21e62018a4490eb100c52e48438302210a09dc13b02b521ce0a6882c90df139413e486d88060ed2256c4ad01d121ae1b483670cd521a61fd87368e430fe41fd872090cb11143d248538aa210842148a3a8cef054c15b4067805a019a2adc55b08b512c639b83ff102d12b621f84ad096225d42378429044103961b480e48c7f19dc1ff863e90a3054c0a88692873f113c1cf8438909f054c0a88696909b00b40508066909701641234849849a09240f381928aa310ec2a848458882110c403484384ba092a338c3670ce1210622087fa8dc30534370463d87e20fd431e483d946a088a3b4c76906d219323fac36b0c5919d641e87f506d619d241ec36706d219b241dc80d06ce1fe2323c6470eb20dac324464786ce0da4323483987e2281452a468b82a60544345483789b6109410f483582a21a62419c5170a9520c65198222905f13b44cc462f8c5e2542416c20f043d20ae428846e8df70fd41f986fa9053093c10a826304911e5e221866e8eff08544ff474b853a0c84172463592ca0ea2317c20f14a1170e232839107e229622e0c98f0442083c3bf45ab888611143cb45a584aa27da2d1c0b10175167e21d843d0ed9167600885c48b2316bc1db458f8886115a2c6c1dd032d162e1fb83e88b030cfc048457d88f211da2bdc3f1139115de233843f142d0586220816103bd15b605383488aa31434242854d12ea20ec22a43d387a615422b3c5330a76106a2b1c39102f1158629a89750445156e2c6854c89cf139c13e45378016057a1dec2af0779145622187648a1f170c4a844cd82b20ed2251c1470445104e00885a48823077410441e5887a104209ec13d03ca065a208c46507e20e444f4440f87ee20521f4c99308b50f0e2228748875b119c232874a85fb11943ba42f9813a145215bc3f7149d05e61fb8178804f009c20942458132159a119c0b50ab5077e1f78a4a8363025429b403d878600f2035c2fd036601aa0d2c0470096160c2be81b10b0101ae0d2806b0012002c0c9808f05c9074e024804b0489069603d807d0326007c17241918b52178c1f68191034a074c4e685a3080a177a0e9c3ed08ca10fc4ea41a588ca10fc026804b07d20134023804b12aa069420c85450a1e0be20c8c191080617320c8c1910bbd06c64e6815313ae14e20c8c3ed0362064420385cb139a0e4429a851f02f2163a0d8c3ed0096011c0a981a7098625d4264843f043e10a4237419187da167c4e683910a6a147c0bc858883170854116417982a20ea20b4c01b000e057a0b0c9cb08a904ce20f8a0108b503fe4b9818a81ef1fa420587ea81eb043c4fa4087873e008202cc13d0999010602080590c6a054431e4059829a053c32540418c4618bc0a98624807f103c0478410807b10cc09f81df02e500e60938969024900ce2b1837a802707e413e4011858a022403b80110692004c020803310c2217c16388628067004c019804110ee21c4163887a806708cc008c01302f2021c0428041007a00cc008803900b200fc4348837070e03d407f887301ee0c34417802901320bcc4b08859039e058c0cc819d0326214a01fc2c5010a00f401f883501fe0e1c07a886d01ee0d5c438882d0132074c0138841075a0f8201fc387052e0b1c18a8089010e0214019803f01fe0d3c07a80f71062258442d81330a020adc1dc83bb082e21f2099c047039e025c25240f792e610540d9818a80b3004c020886110be0b1c1c38862807f))) (q (q (ReplayFast.packedGroup 6 0xd9c3fa4a9188ce1efa547c079011a0d22515ca2b08a9272e4bf89cb11a12a3641a88158d5e053c0a887048b6f24b42db88f4815302a41a447358e6a1cc41fa88149517051c28d4a898666107a543c39712c92a161f7877495070fc44f647af87ee151210dc151043519763d783690cb92a0637981fb0f9d29fe21b813e942f08440a885d293cf10dc1d741d9888a1e520eac1d903aa23924bac0cf13cd1d761fd875c85c30b8450b495787ea25d2188c01b12ad005e1d1801684bf0c4412f430985d20c224afc30b12bd272619289bc8147008c4e440198632028a006c0190019299e0798a6684e3095413845d387e2174a214c43f0851255e003895692030fd44804a7d87f62362006c005001927961b389e492f300c44bc41e983d2273a22ec45d12452996219843714c929ee05c80b7010d0dee1b3837a94f307c4195841e94bb21f42038a5c937304244dc4a5f87f2297a501ca0308a929de1cb886c896b101c4ec40bf817e02f425a4a759036102c40e4a73880629be170830292ab015c1b58955035127e6052812a894f03042534831906227e2503c831140d08c60a8883102f104fe117823103d604fa4d9c1fb136515160a8843f0a8a11bc29284db14dd29c61ff81530a42134c537ca01075129b60a886908a2f0b541a1421b8422086a0a2c4470a32145c0a249d188fa274216dc31305b529ae2428427074d0fce1fe83f3102d299e04f8069805a01a2253c0cb094e28c2532c29f057d298e4f183b294bf0ccc20d45c587e2171252cc42712b115761b5855c9417010c43348c7803a002c05d48918e5a0ccc391488f80aa0c8c5054889918e2244444819b111d295e2388475052511362268a55846608ba529c49f043d23461f788d094a3102c20d48bf842a22fa4b2c405076912a62548872917f094c4f088fb12ca22fa525c11506e5240e203887c919710dc219822c82030c34080849c918f231c481819f1195231e0d0819d118d0ad61dc82b4934b0b2c022413f827e05ca0e1c30b058e070a1cfc0a7063e26920c9c19714c6064a10bc217073d0c5e18b83bb0565257e163895e8287050c0cb49a585aa2692184c30905320b72022c09d008928fe34f868b0da100ce1b3803286f70ccc1bd4a3b809e014c2388473038d170e21e85c2946f101c4ae43cb886a10dc1e54969880a25a2519c40300fd259e10a896692d7014c028821512d5082602980510411289e029805104a2092a104c24f049506fe10481be943b11941f9836b0a19241e1f88906942f0074457c365115e0d7a508c46d13d928361288a0d031e235a506c02101ba22da4c4c2e11311281616f837106bd197e1b3836b0cbd133620284cc8143071c050806890a315c44df8319137a27823b3c465146d1ca61b4850c8dff1a9c3b3814f0dfd1b8642886e10e512806216821e93fb035c41449f789f213c2224c44f04690596107844902ca14f41df851709a1173e20585cf03bd08a60a785be81eb0d9407a835e82e310e41e8813f03d608a40b8406d805a01b24f6c151149d27a61cb89d788060eba4dbc331083d0ca619489b692cb043c4b249d5805e27b24e9c031098a02ec06e824883df0ca40f749cd88060eda151c2e10545272604a804493230c6c16048ff8dd21ab40a98696899f05340a7876c879b0f3420f41ff899e07fa457c10f01bd031e08980c68997012c0e6819b099513de27b849a910f10141d74351872e2642190c321053a0b0a17ac2f5035100f601e835107691b6e21e8a110846108431a45e586c20d9415081888baf22bc0cf88868b9f0ba420d42cf859e11522b3c56707c9028e17d80a28b8b10f447f45b78776249a2d3c3ef07f21b6a0bac13f02e91616221887e890f1014522436d818217120b5c48702d502261b3850c80230224042837306da169c2eb80110b9e11642a6855509a614741bc858513c216da121c21104850db62e780110b4e11642a684d306da16de4c785b686db0db4007800313c202ea2e2c4590aaa122c0654011802217941ac85c48863134c2338211085e10c24dfc065131124d61f88934812f0fc452a4027812e009a4c9c4051325167e21f859e89cf139c4c742038406080404849b783c628323fec3ef07f21ff2138c1c9038e08040cb407f809e0154181400d84a60144029807f010209c4006499987320eba2c7c3670b1d264e1cd8157076125de1b386a292eb06140d145298a520f9a4b9c2af101125c623384650f79259e02880530499259608a824892c303541b04245805209124a3c01b136d079e0f381968e9b1d3438149198462251c116491785c20bfa42dc85b122e0b2448c495781aa24fc4a1c18906c924fe1af836105ca03544b3493d889e24ec21c46c18d821a7a498c401035120fe498883f14d623123b9c14d0a351d363a681850ee524ee10b893c926324ec498493d8432008249dc17d02ee211a0bdc17b11e924c64738a6b10a91b0628d86c0907b02cc21c441388fe06ea133c84508a90996132826685db054c41e421b85da087a00bc87d0242005a069c12110f9005e06980170436116c2a684d3041a088210dc01704a6086c2048930843721f41aa84130172035c10d49058722294a00bc0d3120a005c2cdc55b0233054c39b401787222414069845310fa04641aa84b10a06054c00b80110b35005e43e80b906aa) (ReplayFast.packedGroup 6 0x8b2392c3ef07f21c92338c2eb0ce11c963ba8a310f211c5e21d850d08ca1ffa330c3bd0cc222e20cbc0a100d201ec0cb46d38e4a1f143fd875d0ffd089e21582268cbf0f7c1d94247914a0a04123465d8cbe197213cc2790da506fe029804f00ea02040df46938c621b7402b869684f307ec34941a3834624bc13c41b587f6217a017c02f03691a4e0fb87168c47188c1b486929067254441988fc8c73292451483670c71217e0fb8a0281bf023406f485b87f60fe4391481187f60fe4347467f8cfe0da4408478b90b615e63c58578881f0fbc20748598c820da4396480b92e61fb233cc67906d2202a42bc927145a24823fbc02513491e163c282488283042c0a081608fe703240638360814302840e047878fe61e1a3f0c3f907ee1fda31ac43d0c691f5e4558360815326ac05443458e96117218ec31d06891e8e02b89308f170b3416589148f130cd419886d882230e5c08847878fae0ccc3f04785846608aa39ec73d108d1de62d283e08e7b23b416588f0835701ec0458126826f06ac09b47339342049a2bcc857058e2162231c92b10ce0b34490445d88ba118c2bc886288c7118c163885e84eb023c13a4707878e15b235dc7e90e6625dc3fd46b5842a0b8449d408793fe021c49e424181aa00820c3c18704811ace1fc87908c7b0c8417f457b83ee255a007c465001d075e22a854d0a9e148431e400193d624d42bd81d700011ac622983de86f30de44ba80e48d37101423f895c81b3119406c465187de1432300c4030b5f16bc4e6441192860d8213ec27d0f4a09f422284550a9a134c1d3ca310ee90e260a8882c84fb2a74300827d153a0e2435f870d08b620bc2ab43898d661cf4383814d0ab509f620883a7153a1ad41f7845b0aae13b434d855509161194328827d080a116c2a684d30d620e244ec465188b6155c27689250ca11ad622d855709da1ad434dc9250d351ad635d86be84fb09f42ad817d01991ac64c786b08ca31ae4524862688230e9c54e873d0d6619445418787080a116c2ad856f0a9a051c3bc8a2704a21e1453b8788874f2a743a483ef0822116c2a984890a9a134c54e83a70d6a04cc19585710f290e9e1d38411153a1afc0fd813302560cc43d184870f191ad635b88510d622a2c4bc43a7953a0e9c35a87490d772a0c3d046b588b6154c244854d0a42119435d83910a06051c2c589790d6e24141b386b506aa1ae2208ca9d0f1501de042807708212a863b083310ead2a7622284550aae13b454e89250a1e1aba54fc85110f92a7622284550a9a134c51887528b1b071c2c681c8953711544d98556953302e405b89dc952f21b454ac0b9016e28cc4ee4a4986d222e2345c68b147e053c37b497992f202123c4c78912fe0fbc20589cb0aa606042448a4903812a4e19a810a94d7102c52f4a598c8e1432175c1df05d6042a516c2c910cd03661fa8728802b005406c4a27887e28724f1c42113c50c4600e831094330e644eb4431887e10c205fc037017d11362328a18846f08dc226463d887a29aa2b3c3ef0acd069631e81a48b8b11942e249e388d22962424c46714591e7e51389e28023111c00843a787ee0fbc3cf4393882221244df42a5854a0e4c1d349778662253a435c12d05fd08b607a82e5011a27d411647f192e222e2339c86b0ce60dac3f8478188ce11943c048d78ff20ae61b5867a85470e7415c82a288e725dc353420b88e211cc0e041b5836a082a45bc407060a0bfc031805f05be09944f140d984a2007400388d7116e063406c80908feb119c23286c8843b037410e46538e4a0d9c397463f8ca60da41b5878e8c571fd436c83690c5518f631e863e8ca7194c1b386548ce721ac33947dd88ca1e92338c36b0ce11f4e3ee83670fa529ee334836b0fb11c6e1f783fb0e3529e635f862f0d5d1c3e23384650e1d05ce05b80b913e504fe23e895a822310cc21b813f015e0314045811102e526d623286f082e70e6c0b988ca87430e8441e408987fa022244ac36b10a508b61b0832301e905be02c882901b62252061c44f045a08bc0b780c31369298e3b0895586ce1daa137c3f30ff109b6136826f0121043e1b9810f06c91006200895494a308cc11a4a0d816e0082019c3f90065205e2328816920309ac04847d18fbe0d9c3ea47a9887a287a331c3691451196e32d83690f511986330836b06d21f42330c66306ce1982350c21112011a3634686a092f329e42b8468d82a61a32494ca4f12521dd2208c2590821000e00189789403000c53d49f38006298a447c003111d021e0018086930b000c4c249e38006283249ec0031279277600189e291af000c46b42038006080a194c0030651099600182649277000c49d45818006160245bc003116d269e00189a69353000c4ee498b800626a2048c003012100860018020912f10042c745a5880e1692208c40700ca071a1dec4650fd50ec61ef83b080ef02942084011872a0ef2007c3ef1171000e00880770242003c00180ba8ebb102c3ae459d84a6225a206c40512b904ae220812a879714842698a0102f104ae1f7840b1405021612c8065080e072203bc59d010a01dc1aa812a82170fbc52840b5931602d4064810b112907b621b8435079e07b41e5432d881a0cb420d46ff812e27cc49a46e18dc21bfa1f1c251048d0c261f183088da71a5c0fc86d28feb)) (q (ReplayFast.packedGroup 6 0xe441f8846508aa1534269843d085e151c107879d1492196206cc0d9138e08b41b6428b8eea21941c087a4845b08b441a862e845b19dc38640d9845a0fdc06c873f088a06a40a3828592b20e443ba41d78ab202ea0d4c1d7007a06a43fc41d7835200f415c803d03520fe4429876e832f065c2c641a981b20fdc0d4876081b303641b5828b054e19d41aa8a7a81b30a141fe864f03ae0a9c3ab80d9084211542a6855506aa12ac28e83790ed50a2e340879710710a161fe885283af10ec0eb84230842287a140c8150db509fe33b872e843320d436d40c38432030a123c3ef0659086e1fb821a837f040c1b0416f83ee10020a1c143007a06fc123816f0dbe2a0c3ff416f84fe05bc373427f82a20ada123c7f9102e20ec123427187220fc4281424787e620120dfc121037e050c116c3f713da1b7c4da863306d615420dfc121007a1fe41f9881711ae20120d4c9ed0dbd050e3b081430ed605be1bd845a828704843b0864f06d600f43b783fd1175036628a8a2880c327ec41480dd02dd01660fb81a8807b0164543805907aa00f4229805908b615342698061047a1c84102844f072e10e4106870104421abc41f83c90e0a23640fb85790ead0046008877480b3036401e814300b222d423540598286036401e8a2515320ecc229823d040a116c2a9848900b21b4c28b83670ca61b3c48882f11219050e1aa80d9007a050c0df846a8287018406c803d045a21143908971145211542a984890a9a14cc369824705d6050a123c7750ade1ef2116c215068d079e10a8a510491065e016819681b3116c2a680d903ce08b433a8716845b00f4229806107da0ed4088c23d0221079e06c845b0a9a14cc2a9848907f2079c23286711171079e3ba867310a503661aa845b0aa614bc06c87ff0fde1fec00887d881b3211422d854d0a66154c244843b07f2079c50e80d90b9e19f20f3c3f90eea225434041438d761f2a01ec03d04e200f409080b590fa028608b8069930e1f5a02cc72110fa1fc201ec0b507aa018402c826304d2079c140827f00d210144b283b7007a10dc2198143014101a60f381f100c20164131828b00d1079e030805904c60a2c0f38845059e290a0f3c40504aa079c0e04173934626c2034c721059e14ec2a6817308a9016605a83d50516116c2a6806100d219d41238059080a08b41db405980b21122123c45b0a9a01a4142828d14720a2c22d854d00d20a1433a8061134626ac2248215048e007c1d8406985160184239828b059e101412a81c903822594219814300f601a2167c971087619d4167447390520f1c08188c7076108b6202822d12c90b3e390850c85170d5405a428787de0fe430840a19232001c05041e792ca0e6c0f340b588a60d6c09080b485071dd431b86ae82e711041438840816b05cc1cb896500c202d40b9c453059e114c1ad8061051605cc2298a1513560a0c052811b135e232c32f4059842a093c13189fb00b21e12145c28b02e5112639087f087630dcc172835e850f2a24407422d807a232a0b9c173024219220b9c173072e25940308173016b08b4227821504c627ec4148059016a11220b9c28708a60f7c5128172850f114c1678061050e114c1d8822c850f0a1c116806108a608541318829044e08cc11a84330cbd0ec612782631096295c21983b0859f10142c8411382260d8206cc67d0cd219bc3368331055e0b3a030c0d904fa01844b4836308d509c6202827080c3018406c863910fa1e041a284730c920f5445c88d310fe191a324c45306b5191e3bd83670ef919161b389ee88e71cfc39d86f50e861d04233889684e3191c4ae406184e20364188827d04b228e451d847300c225922f2c3ef0c8911ce06b85e512c909c606c863904e21c8443e84450fea1154514854d09a628c42394647947611ae54c896484e3289406c80b90622277431c846b12ca1c84408887d0e1e11143298a2880c310141cd89dd00c209c2322c3f90f6111ae22286390ec22554235463981b2048413e463787de1d8438287650ead11ae3b38774868b0fbc359412387de0fe433540d9868a0f54091845301b22594219817508d619240f8845b0a9a154c26984890c6e18fc3228639001e1e443928a888c7318e43c746458e8a04ac3ba46378a1e18da31dc3f9151118de323800f0ee911ae1a283d50246116c2a6855308d6122431b863b0d6e189c51386bc8c770d141ea812308b6153423585530912143c31bc6a30eea29ac35540d98246195406c43d587aa1c0206cc7210876116c2a684d30cc218ec06c87890e1618dc513870881b31bd432280d90ee9198634386b90c4e036435e46558a1e1bea324c23b107d18ee269843b0c921e24395863b144e1c7a324c6490eb218b650e877488d71a9c316846b0db118e632a8a270f310d161a2840508a616421bdc5550a3a0dea235ca270dc50d1609187210c720d14330834308d518e6330834502460fec31c4811888a283c439466182461bea31cc45b12fa1e22235c81108b6153426987890cc20cd4412846b0c7e111431c482588a622e411d88249023048c3974789829a21cc31f84288df71bec32388ba8ecb0cc446c43458246114c11d8811068618ac45c86610f122092091c35508b615341b6827d08a608ec2698123070e2704518835f068a1e321b6c5ff0e920db43b2422d918e) (ReplayFast.packedGroup 6 0x15342cf8205047a08b4489882307ba0b4c1dc8855121a243c1f98025074a0a5c15984fb0a0212440228151029e05242cb8483017a0d344588547046602b4461405d840a0f8402e406f8d4a053c37e405b8792081402d83dd00bb08f4489405b8792016c10283b9047a244c1f082d305aa0b14486890f122200ac14b81c309e613ea02dc3c902ba08140294055840a057413c84cf00a708f4464404f923622040be88e28073013c0298a151112168201ac93911420bbc4a4402792be00a4179818a8047009c478803900ba009c478838700462a3c0934023804e23c41c38035111a211c011809500ba038402a842106920d0c047830706360c6418f82e711da23bc02d829b092613bc16e88f5148e065408b877880ab009c478803985aa23d201ac0f3004e23c402e8035070e049a01ac847006a009c47888eb01f2040c0848107118223cc4748049036e299c47382e705f6026c0e888ef05320c4c03982da804f009c20a805d00f60204049812500f201bc038847d04ee009c02a88ed033200e40dd81b911ce20fc0ff856881270154476810511520424479834f06561cf41aa87da80f3009c20a805d004e01ec040811b108e027423e827700aa23b4185803b037600e446281b3037201e2040c05511da017403d8127020a22a408488f3069e040c4608049020e23a407c83c7025206ac185803b004e0cac423873d013a25bc473841903a223dc250841709fa0ad203dc0f3004d01e6473883f0996239202ac027065601540968075882a270c533405585a623d200fca1b003d009e4758537111a0bcc195802700ea02040f08055132901d603a8847006a0bcc0f080790332260c24d84e30a920dd421b8289052206644c1849311d201d403d81d5035a11da03dc8e90132011c24e80fd01f6093203cc1e111d201d442380350132011c02e807901c2091424984ef00f501e60f088e900ea211c01a82f30132011c02e80790a261444283807b840e072c0ee81e3093a040447288f701f623cc18488c106ba23ba03cc54906ea1cca02ac8e900a2014c02a820911822394180823f0b65009e423888d11ce009c27a884711ce223403c802785e6125c0d88027083206640ce88c504ba23da03cc8e7108e0bcc014848f02f60aa447682d308320f1447b4075861e0c3447b832911e5017603c807b00fa269c44688470046027c21a8543014e23c403a80b302c6017409c8003052a057c0ad83a3033223ac179898309ee0aaa02ec07900f601f44d3888d108e008c05288e7014e23c42a18093107e231405181a1091a12542cd805c82c70294473807900f601f44d3888d108e150c05388f1006220fc46288eb014606844cd8982813f027c03e89bc813f01f404f816311da23d416983c10581058e05388f111e60ccc03c807b00fa029c47889a7111a02944738163033206840ce88c511ca07a42bc416380f201ec03e80a711e2269c4468847004600d405288e7061a150c04981b1092e13f424780a303e6058c1b7895f11d5027e479809f111a211c01180a511ce156405388f1061a150c049859d06720be4289883f092a06c40cc819d04b9167605388f10b370bcc475455991ee1564053841911e115e620c88f68ad3211c41f87f71189156605288e682f705ec051454391d6029c4788537859a211a12ec1e911c9093646082331151068e129821501ae1674126825d0302068a261c957145e130a1ecc82f0a8509061f7844c80ef01dc12c8405071615c203bc1170856045c53083d9143228cc120807687b30f642b6857080ef045c0e780768483045c53089bb12c1045e03285370ab205640ab8117048204843eb424194e609022acc46b0a6f01544df442b88fe28da02cc3fb10e6053426b849900b10366131842b01b114a605c8a0c801300244b6422793ba275a06cc22701b1133e47f8529099e213c38145298dd2133c39843f5887611bc41b8a28844f093c0f3418587ea0614294898e83cf085411381e6893f07dc0a68957093e1dca1e4c3c90a6d154621e843f0ea914de36881f70e2914763ab851b0f59073e0ac81570041059e0e7817702cd07660ec8a3f0ea2053438a408792ce021a0cac87d03290ae615c868c8a2b10fc0a6882a8a0711f425f4473887e20aa1e2c3c5141111260a381f590da00f20d1c1f5034510de4cb89f8884329842b643f3806a00ec43043c983f607e434a43b5932600840ac89cc873710141cd815707690f0e435878a876315a4190835e87030c844c882fe86f702c4414437988aa154c244814086db0e54226413b806204ea1a3c3fb14262372196ca65075d0bae10a8a550491022621e8088859f02c401042b982a2053c37c411982321dd2116c22d0be205442fd4237842a098c11b8828837f26e40df41138466044c3eb42b784da0052145c80b10350a064098367100108b60a985f2843308641404087842a021a0ecc3a30d15062e4fb82a881b3098c0c540a184fa021606c811703b2028422d854d080e26fc2b8807f0632080c04281470459028606c801701b2048405042858b361dd200fc01f000507660a18147050a263414583f703b22562145c3fd0b562562142c143028e0fdc1e18284803f007c29b427f84fe1daa116c52109a616fc3d2882d0ee9036613e828b07e203641b6822d088a1e7432c836910a508b606c828b06da)))) (q (q (q (ReplayFast.packedGroup 6 0x1eb424f871c81d30d5c3f1400f8fda0d6c07481cb039a003c3f2896908b6155c27687c1124a1b5a0e5c3bd0b1503a63ab87ed01d2072c3f240e981d21fb41ad81210f86116c2ab89b30dad03a63f6875701d229ea0e6c43b077a1c6c1f441cb94221b5a0e4c14d0dad07161ef805a83871434234846508521dd20deca850a3617920ddc6e1020d06e6494864a82270fe421440df9302251c08980df082106de13280db049106ce26984670a362962083c1070ed506c6355851b0d8d06b6538890883572a640fa419587f605344244191889e0182099c133072e113c22d854d09a607d40a3821f041a10e2099c3970266121c0c8413388b6154c24481950266100c0d682050eae1d4c382817b0356253a0d6ca33072e133403b88c7127906ae19583c2826706543b0875315421abc1fc8132834f253c3a941958c9225a40ca41a58d5e1c142bd874e832b0e5c0c8c1f5089e04ea0c5c27f1019059e36586c502ce1a2205fc4030609004e00980be82fb004c240417b8daa1c640fd869882d7054436b411b841e07e40de8843023504660a681188237294c4a641139302251c08d40f1811609ac09a822a81cf29341bf802d06c103963af864d00ae1c0a071c1ab131501360048031047a25a40ad404b8ac20f92023c37d08060e2c04980f106c1004e2f18013008e14d42a7845a808f004c023804d00960fbc1f5842315361652024c4650ca1011e009804708aa004c22185d0808f16ec071854d01ce044c00980850bba039c2a6811312d2153428284ab0092013402385d513ca05ac072858282d701dc2e5411384aa004c04285330a0a0134023804b08ca0fbc1f584230bbe28e423e85d913ca173403b86630b0d039e00980850a9a044c2ef8533009601341f783eb071a004c22484d3098205ac073859882d7011c02581a68227153426983a70b61039e416859681c7153407183f70a6627ac009877513da164a071c54d0bbe178c26f80130096272c2f085a903a616e4035c21508ad004e0b58013031601ac024804701c612bc27589250b1101ae0c585e700d616ec08984790bb2039c25784eb124a1652089c17d0b720944089819102f617620c8c17d0b7209440c585e70afa12d40c8836b0b99062e089858682f711dc4a9817b032105ae03585ba8227179c1ab818b0213035c077c36102121f5a009c013008e012c077406b80d60d5c2f3406b8bce17640c5824f08f6044c23b8237032216a41b4836706b201ac2d2890302d5062e2dc817d8b5213840e9417b86d20d9c2bf416b88060692035c04d008e012c2d685750b9216f41a18335018222f4442806b1159059e1ff8199151a24a20b1c26912010446088876a82c3080c0afc1c50391052610f876a828b22d4010414188de135426d821104461b2c0a6871082730484373412582a220c2022c3fb0089046e17288ae823307dc3d14117918e0aea088c98f0f6d014e0ed8052820f146c3db41058f5e1b5a081c5bf0ee904060fd863a81fb0e3c1c48151146903ee1b38544804f0b1c01340f9886629fa079c0a7063901e6220807881df0fec4ed40e98c0202f60a3855a81670ccc32240ad8b86288417487a8802712642748012814b28641da40a38462109c3d7409f822221b204ec85508c2217204dc1fb136d02660a881fb02fe0f2c25b409593ea0d8202ac05506b2188202ac3550c32026430b85ff012a185402a860d10f2184c13881510bed015630b83ef08ca015204ac0990bfe185c220897f081605842a6855305b21484244810b14be0cac30680951386184c2fe81530b7d026622184550a9a154c2a584d309be14cc29784890132027c04e85ff014a11b41b4841b083a0cac197833706ee02b44ef809b0ae6183c2f488d103be0e540a281cd05b2097c1df88fb06ca14242858603019e12cc2528211048609840b3821e8137026404f844308aa154c244809d0bfe02941b4846d08360cac05683550146161404d887d0bdd026e22a85530912153430381410806026a056c3550c2217b42b8887d0b0a1822052c4430ece187a051c4070ae20de42f5409d8132027204fc44308aa154c2448a5f013b187c205861c8133110c04c83f906ce187c2328a288133110c22a854d0132187c30d85ff0a4217e204dc5ff0a4218142b185f48133134c21d835510f2121c1ea8611050e051c23287290bfe17a443e851b0c0502563068617080621e41bc861481270d8401885a281030fdc21e848480f70994136827c80f3111c404401b80360872039c525045101c612881c90416018c0c7802080df015c3d180e9095e131a02ec3330f29016e54a89d680ab0d9c45c402d805a02c407780ba80a70c5c1dd816b09fd011621f84a8804b08140ae805500b60094022867700a607e40fb869e808b015402d83f7004a01140ae8205047a23240fd8a4f0ded01165278684804b076401281f903f61a4402d80450dc2076401281fb03f20174347835507c20ae411e8331070e24aa02ec05b00aa028422180450dc2076401281f903f61a141aa8a0507c20ae411e885710fe118c4c882bb0efe1a22022c1d9004a07ec0fc805b00aa1a4422c854d0a96110c1ba81f903f6011441c8118808b1a141d280450c4610c443e8688808b0fdc10c4025804a016c02a806f0cee29b2012c05d058a015402d83f708860f34501830f08aa) (ReplayFast.packedGroup 6 0x10bc16c8221084a084c000803700760d4c2da407f88b6153451e806480f7116c2a684d300ca263c3de407392e2162a038c98f0c5101a620389170f3e0b7c03d406588b615342908103028e14cc3ba83f100aa0e441c984650a9e01943b5864f06d20202032c06500aa101c073847680cb116c02a855709da09543a989250d5d015622d854d0a420a1454685be80a70a9c1aa800e8083003c4e480f308b900b64d5827514ad008e05987a080430e740b8401982a6005609981c4800b0d6400240098eee08443df4005803221e40108009000a00c40eb4005803221e400484b100420d5402a80050fe6005401184bd10321ce4016879b0dca200c060814f03ee228a016c02d06d21a0a016c43d090a147c379814f0b7e2072011c01910f200241aa8021000a028440b84b10316292433d4015801200841aa81728013008400c82a306aa28940028407025209544a9802d116e002419f833b05a20b540118265002a274c03881c70402080c0f680db032500b61aa8021037e01a2010c355005a15c4010842a805b0d5443e801910f2001401680a108b6153426985c10edd00b643e801f8f7e1ddc40c87390d42207200cc01905aa007c05f83dc803f00b41b0801906aa0b540e082df1375006600c802305ae0c8400f402385f6007e016836480330d545128019017e019402d80e30125006602a800504760d543f982c5124222cc228810f007e0e840ba8927125a16dc00f8023052e201c467812f0182014a002c019000a01641ac8024800b01cc00c833d000a21f44c380ee800b001402c8359003201cc19e80bb06f60102002c073003201641ac833d06760cfc00280b90082085412781b7024d0166039806500620162032c2d5139901660398a330032251c16a8226803301cc19e801906b210ac094401980320954203807f00e60cec19f821513f606340db8580803301cc00c802180ca0954203807f067a0cec02c80b901de02dc068816100410066039809504aa254c2a0800904aa101c19e833b020a00642c6409580e60cf4203807f067e0cec0b1848705aa29a405289d713ce02bc0588433046a04d404587d680e701cc2038571060a018c04a810d06b20b5c1ee80bb015e027c4e2828f01f221b40d780f101fd027e0398095080e0c141ac810d05ae0f741aa8413013d0256227887900e6101c182805f00c601fc4e1857106b2245c16f86b506aa085c01080af056e05a409e823d012a030a09ec25502c6254c1178235051a04f41054073944a0d641aa81c910f20a8c10b8025032214a4020c971096201cc22d88b90a9a134c0dd83690082156c0dc4073899e167c25880f502ce0b640e582230282135c42c867f00e619e20e5c7750eda1d343b481e482cf059c35686e90dde1a8434b41c983920d5451281cb017e0d2c436802d05be2a641b0853f06e5072e1ac83dd06aa0b5c087c32106be0c9408741c982ba105405f41a38ab6068a0e0c34b07b90436168863c812b25ec0868094835b02e4500893c834706943ba416b801e0ebc231885707320e5c15e415b801e118c2b2885682a7054c08d808508a609f4004815b0a59057e023845c8227116c2a684d30c5e044c3ee863f068a28a20a9c08508a609f40a9815b92d20d6a0a9c153050602f408d4153810a100c08d8147001e09f409f807702a61dac317879c82a7156c19a870514fa29e208dc085007a29dc35889cc82271094222821f0e91021613e8113010a143c3d04113810a1aa422983e1001e114c11d8a0b0bfd0436525810d06c104161af837f021d040622e800e81ef00c40ad845f081903a61b5811281ab054c50340b38c5e1dba02cc40700ca29ba007c00f06ae1d5c05987e900b203543e140598fc6003c36b80f70fca03a402c83bd08f608dc4ad87af06d2196c50b866681ef003c02c83d281ab035436b81fb01ee21bc05981010f561f8c21f83bd0e5214343328a9f0fa503de05983ef0fcd035602c800f07a6035436b87e5079603da06ac059001e051c1a880d482031b5c08081470166016400781510fca0d443f441018dae146c26980f789ca2492074c7570c161f6c253878c81ab05ac3f240b38eae1fac1f780d50f1a02cc1de89f10a5e23f436b40d58fd60e5406a80b30772016400783bd0eae10fc36b80f707de0124120846f0a76060426d841d03e207ec3e18255046e07040a3851c81ab1d5c36b80b307721c7421f83bd01ee0d1a059c0b3001e11ec02c895b0cd20da407440b38166003c1ab85c700b21f8c1b383690fb219a403282590172262407780d101aa00844fc815e81671f0c36b871d0fd60f643ae40598eae01643e1847501661f942388a390e3a0724080847501661f942388a390e3a07e420187d90fd610fc1de84c308021eb433480d70235040623a80b30fca11c451c871d08061f6421f83ed077a1e3436b814d039605bc0d18668816702cc38e8059035a1f0a059c3bd080e074405987d1020902ce05986d6815b0e4405640b383a2101c02c85630a4214ec3e187d902021f8a02cc7eb03a6100c23a847114721b5c0e683ed077a1d5c3c6871d0fb210fc02c81f70166015c3f181210cd1074e36b81cd0fca1d5c483878c839b1b5c0e684050aa21f9420383bd03a2074c3ea80330fbd074e00782370f5a285c3ab41d186ae003a0e6c6d7001e08dc0e5c7eb0eae)) (q (ReplayFast.packedGroup 6 0x60008818803f000400f400980020022072c00101c903e6000862081eb00040a04039800200e2079c001103503c600084ce81df000414540e980021a4a071c0010501037e000878681b7000442d40d380021f82068c0010e6903360008a908187000413c40bd80022a0205ac00114e902ce00088908163000425e40af80021d8a052c0010f2502860008722813f00043af409b800218c204bc0010c810256000874681270004372408980021bca043c0010e59021600087ce80ff0004400407b80021efa03bc001101101ce000881280e300043d9406980021b2a032c0010d05018e00086dc80bf0004393405d80021c0a02cc0010d2d0156000864c80a70004356403d8002195a01bc00112d2103a011c0010ff9006e000881c802f000400b88751031006600087a6802b000439c40118eee0006000801b0266006c22d854d0a66134c00c80010022005401b81470046041c01e805300be018c422810f145612ec3dd88f90f7900f600a8001006e051c22d854d004613040d14023802a008c4fe801a802b006c0118001007a20a406e899f002900f600d845b0a9a134c00c8001002210ec4b8803d00a6005402a8845028e041c0318a2b0e521974032403d8032000402e80590079017600c805901bd006e00c80010022114c0a98005007a051c00d805d08a2099c2a684d30226226c5128a990871006e0008153000a00f40348071148a11d4243801b133d01c603481530002001401e848701bd01a600c800102a6121c05a802280bf0c441b181ce80bb099c2a984890ed61dd402f875b1066017408540658876048c286406388b6154c244877500c6017e3b88a5e8047114c00c827d000211fc011805f00d20194202803d028e116c2a6843b0366070c4ec865c80d3114c34d405f80be0fbc3e6405f88b6155c27689250021015601e81470379008e00c827d000200440bd806510d2116c2a6843b007a051c0e1803d028e21a413e865314c601cc03840198002015400c802300aa00042298015000a28cc0a981330062251c1ef822680470154011800080ab00040348133000201544b4806908b6154c244803d028e004403183f906aa003c04d83310f9a042c3e540558e4201a422d8553091215342608001007a051c008843b00e2015402f817b00e60bf40d382f50a1901ce22d854d0982154c244842905ea107a02ac011000201a4038845b0a9a134c01e81470e6e1c14513851b0c860154389405f802200040348071007a116c2a684c1028e10ec02f82fd0eea05bc0d280d30c9d017e034845b0a9a134c000803d028e004428d853d084a04cc03980550f7a017c3dd407380d2000401e803101be26744fd4071807a051c099806280d3000401e814700d21e54317876080d3000413e8969007a051c008806900e216ac22a854d0982134c416865902321c32038c00104fa25a401e814700aa16ac515862f0f0501a6000827d12d200f40a3801108760bf438287490eea05bc4a8864f0a9a015426081a480c7116c2a6853309a61ffc3b087fb0a3604ac46887b503f606044fd87c480bf102c0da4059800a1922029c00508a60d6c011c00502a625a403240018002008c008876f0cf6186c02980050ff209bc44a4053801e010c22d855509160332011c0010ede014c011845b13fa153451e87b880470214002800100a6050c0a3802280a7116c2ab84ed0002004449287c8802b114c00a81a8806f28940d540118de2014c0a9845b0aa6122401b805f00d6003c0088a930dd9014e37880110876001422d854d0dbe0d9c02440378d5e15bc366401988a6001400c401180be116c2a684d308a600441118063028e005620180050b5d004602f803700a6116c2a684d3002a016409985530a5e153c21d869d0d4a1aac233855d0d460014008800e80b301c4312403780a6017c01b805900cb00142018453001e04cc1c083df047a215a02cc05908b6153421d80630c5a1a8a031c015017a06a202cc0150c6500de029824f13f6098c4da805f002a014c22980370286169c0a3813700b211f4026829280b300543b5862b07e900de22d854d09a6114c201850300b21dac2518590802b000437586e702420054373805302660d5403b803d02ae05642068405006e0dfc49f403788a60f7c4cc401580a604cc00a803d00aa00f40a3845b0a9a134c0d880370d81015606b82530062157a00ac05308a6001400a405384fa04e413e86af00a6001402a814280a7014c08d405f80021baa02ac14700aa143c074862680ab1a8c28786b680a7051c31786be806f116c2a984890d321d7437840018142114c031800100be06a411e80b70172015412c80370746014c043806506aa0f6c00782a712410196000805f035222fc029c06508b615342698521006e014c1d68775120a01a40074053806e0ff40a8898f0fea1b24361858f012e014c088406986aa02240884065806e0ff449440638002050c02fc03707fa116c2a68521028e0eac153800f06aa0ea421689e309a602240a44037806e116c2a685210002050c0a385bf0ffd00de00087c508b6155c27689250dbd00060508055080e00044ec896b000a114c01b838506b500de02a840705fe0c14031805f00d10006002800f00ca116c2a585190a9a14cc269852100aa0664039846d054a293c0a3815500f60e441c9807f01ea) (ReplayFast.packedGroup 6 0xd6a004c077094e0062001c00d0012000c023801d080a008c169899880470c84014400d8012000c023801d0736001420282551472008c51d800d08d6065a011c0090006011c00e8005004602d400d839b028e0564013841100a20b3a013c0f3072a002400884bb05b2012a00ec40507be0cb40228052800702d401f8055000600145334003803a015400182d3004d00a62b5835e8007015400a835501e6006c1ca80b1128e288c4c0814700aa001406d80310006267422889fb00220304239818506ce1eda013c01501e6002400d8395003a015400280db00f2009c1f385350a66148c29d83bf0052107400d80f300aa001406d81a100ae208446a82f706d900a600d800501b60f9c29c84c91116290444981770111009e1d181810306009c4458899113a00ac0cd803b052e044c44984f1134626ac27c817d015600bc44f8315021e0d3c06285d6804f0e8c0cf819d11aa236c466802900760a5c4d189ab022613c40be80ab004d00be1aa8372804f00141aa851706e6031446f88e1114e0d3c013401d80aa001406d800901e6006c058803f016a0e54413801d005e00e41d988e306aa2a64009806d089a02440cf88a0805f006c1ca80051302013c48d89ab005e04dc1728035013e03fc05080c102ca27ec052404f9272001402782e51292015c01a82e913aa252a02bc00501fe07dc050404f800a023c03e808d139e242c16b89d5130a00d4450819d0141007605a803f127200143a58949003a2604161831b12960ba403f401d816a00fc01c801d1356013c044405580120f7c02a803f016a238c02b8a650765015e07983df0112251403280af029a017a02ac0f307be260415f808900aa019402b80ae80ab015443b40578112051c00a81f70446135c25c817f00ab010c07c40538686037c0778940808b016c088835a80130f7402280f300020e3c0048011011205e408c83f70a4e136c28d807b000e0252004c001071e03c40ae80d10022207c1d486350a4e004c26d809b0012087a026c053109201a2024c08b12c501062bb8068805b0054044819500f50086067802480170d5c1eb800b0a2e169423d8461089602a428b8a8f0e0e0e7c2b680a704ae256c52e808306360a4c01680210359002e1eb800b08c20104080812d06bd002e1eb8461020204b403a8300800f08dc006800700d627ec0c789ac800f01240058007046e098c4fd80b5033202b400d8181002609444b3804d086601540814049846e0664056882901ba02ea006c011001a033c21f8013003602c41f789f10a4a01244fd8181011202cc2b1844f00ba0002024c43f001a004c00c804900ae2a1c0004057801a004c05887af0111012600d80490a56015c07940cf819e0034040c0b10002020428f801b072200440bc8088819f004400d83ef016200340428013087e27c40678531042a01ac07988d1030209ec1f140cf801a004400980b1019d02060098080819f04c400c40c983f20052063c91f10c6043449140b381e602cc00d40c18142018c04f849f00e102ce05a836c802f005c04d4095803203f40444017812a005c0068408812b04fc04a401788e2003400b40ad801a005204dc00d10f902560068024812302cc510400d81ae0d840848121001a025408f809106c90256129824b031a26a41b8836081230b640848121001a025442880d3000210f41298371031207bc08a801b01621d2c13682a101220e4413981eb086a01fc1e880b50ace1bfc17880ac812f02d42b34095812a094c4f08a39070611fa04ac0d713c202541918364812b278409089ba80bb27ec03580d880ab073c4b2404792d2011602389c70089011e00080d3011203cc0928010808b03cc06a8000803b0b0c00e800b13e500f601e804713a20fb441480b101ae004c04d80970a2a015201ec04701620484009809b012e0154022803c80af23f40444047803627441f6846500ae20a40678095008e0174008814d00290176070801300a603a425640478182027c029805d03ee011a060c0e1002611ca04ac9d107da093c281800107220054176801080af093c02b85030476001408d405781c2015c0728057012a015c07080f9018e08ec1b080c90181031e06380e101f208ec060c0af018201b4441405781c2004c00c8a3109b212bc075807f00ae005206ac01101aa005208dc0f107c205744674119800205440084113858a0ab2087c2c50561003e163800e821b0b2400741078596003a065c2cd001d010e021800e80df0cd40074065855e003a02cc3c3001d01360f382ea808f0dac037401f86ce024a009c065008e0014007810d020e281417082bb0026000453b804d02bd004e08380f9008e0014007846d00ee01ec1d1801b001200444c785d3003e135c26884d909a605540a589c70a4a122426e848b09ca02141528247030e07f400980ca808f0014007810d020e281402c800114ee0134023811708b90166008810700b2039c25a405980360e44118805908da0bb2086c10d00cb01941b5807e821b00141d880ef016a00fc08683db12890436086810e822300140078403076e013442b410f820e0014201860107be01340b5410d821a113c53b88c7027629dc1cb8a33107a073a086c00514ee27a400781070476131402383c108b9042e50b801a820f01cc1b48064820b0a9c00741038b8a000207fc00500c5))) (q (q (ReplayFast.packedGroup 4 0xc067807b010a02f42734001803a000406d80050026004400a843f01622472002c0ed00020d841b2841105c626f2000c003000200140038a97028e03e4008822309ae12e404480c3008605fa003c00506b6001c00084030036003405f830306560df416c836101ba02ec0188a5b14ee0e3404b400d8002100c0028067109a0d040648058800f0004001825b097e039c001847e80030204006800106aa01ca000c017019a0004003807f087a00ca006c00300420044003800100fe01ec0828018800f02040088007001a000c0008a3d0a7615c419583f7017a107a00ec0030109006610d8088801b005c03d4007804a000e0068003003204844b48007003a0f84463823b02b500761aa80028033000c01e800d8022006c001800d00320484009401987de10fc06680f4801b000c0088121006e25a4009800101460102004c0ed023a0d841b28049111d000e0018011001203e2001c003089e00340038060801b006400684050022100c00d802d018200741b3876b0f6e127c043400d801a038c0448011000203343d7401d803e018a00cc019003a0464044401d80320034069801d00c6024c1b3804c803b0064000801d0ed6042c3db401d8022006400680d3003a038c424401d803200340698001019a03ec0384019800629141ad400d800a) (ReplayFast.packedGroup 3 0x108200ac00314c100062258000802711840004011800604a2007c00304710036004800d025a031a006c00106ae000c09480ed06c9002e1ab8000800f000c3e3876b000e203430c86e700860262003c001000e176c54c800b08d6221c1cd80f68017000c000861900161b9c10280430139002e00187c703f61b9a004c3590001001e000800306ae04a2001c00100060d5c1ac80070016231c15f84610e0e0402003c00100060d640048005000e045a004c00100060d641ab8706800f00041ab8003078d00160028007126d00160028871001e21da003c941021a21ea002c0cb020e24ca001c00106ae0022000c0010022)) (q (ReplayFast.packedGroup 2 0x340098001070e002400b4001801a003c00080030022089414f800585ae0012008c39d0016005400083cf13760a741af4003801600441b180010006002450083268007003c0b6800b002202dc05c8002801f003c0064005801a004c002400d8012002c0038009001601bc00b800c8007000c0a240178006) (ReplayFast.packedGroup 0 0x24000800b000d00061ba80170006000400a82c10009000e009800c8003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15226 : (runProg 6 (evenMask 217) (s15226,get4 s15226 0) p15226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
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
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 54] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h56 h63 h64 h68 h76 h80 h84 h90 h98 h106 h107 h109 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u108 := (R (R (R u106 (R (R Z2183 u98 98) u105 105) 106) u110 110) u122 122)
  have u74 := (R (R (R u106 (R (R Z2187 u98 98) u105 105) 106) u110 110) u122 122)
  have u44 := (R u108 Z2242 108)
  have u10 := (R u74 Z440 74)
  have good : Claims4 f s15226 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5752 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1210,(R u62 Z2792 62),(R (R (R Z4812 u63 63) u76 76) u127 127)⟩,⟨⟨(R u71 Z325 71),(R (R Z6883 u52 52) u68 68),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1637,Z3317,(R (R (R Z5053 u63 63) u117 117) u127 127)⟩,⟨⟨(R u7 Z725 7),(R Z7625 u52 52),(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1972 u98 98) u110 110),Z3651,(R (R Z5204 u90 90) u117 117)⟩,⟨Z1023,(R u108 (R u80 Z2487 80) 108),Z4099,(R Z5427 u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6397,(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R (R Z1311 u10 10) u28 28) u30 30),(R u57 Z2938 57),(R (R (R Z4903 u63 63) u76 76) u127 127)⟩,⟨⟨(R u71 Z363 71),(R Z7036 u52 52),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u65 Z1704 65),Z3385,(R (R Z5076 u84 84) u90 90)⟩,⟨⟨(R u80 Z800 80),(R (R (R Z7746 u28 28) u52 52) u98 98),(R u80 Z800 80),(R u80 Z800 80)⟩,(R u71 Z2016 71),Z3776,(R Z5264 u117 117)⟩,⟨Z1088,(R Z2556 u117 117),Z4248,(R (R Z5498 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z6798 u68 68) u98 98),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1469 u30 30),(R u57 Z3020 57),Z4935⟩,⟨⟨Z503,(R Z7322 u28 28),Z503,Z503⟩,(R Z1816 u107 107),Z3528,(R Z5102 u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z7825 u52 52),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2071,Z3830,(R (R Z5318 u90 90) u107 107)⟩,⟨Z1124,Z2642,Z4490,(R Z5594 u117 117)⟩⟩,⟨⟨⟨Z290,(R (R Z6841 u28 28) u68 68),Z290,Z290⟩,Z1565,(R u108 Z3117 108),Z4991⟩,⟨⟨Z652,Z7565,Z652,Z652⟩,(R u109 Z1902 109),Z3593,(R Z5172 u84 84)⟩,⟨(R Z915 u90 90),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z3875,(R (R (R Z5372 u63 63) u90 90) u127 127)⟩,⟨(R u71 Z1163 71),(R (R Z2718 u84 84) u120 120),(R (R Z4707 u63 63) u127 127),Z5691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1233 u84 84) u120 120),(R (R Z2821 u117 117) u120 120),(R (R Z4822 u76 76) u117 117)⟩,⟨⟨(R u71 Z329 71),(R Z6957 u52 52),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u80 Z1646 80),Z3335,(R Z5059 u84 84)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z7671 u52 52),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,(R u7 Z1981 7),Z3665,Z5211⟩,⟨Z1044,(R u108 (R u80 Z2499 80) 108),(R Z4123 u84 84),Z5438⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6717 u68 68),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1378,(R u57 Z2944 57),(R Z4907 u84 84)⟩,⟨⟨(R u71 Z370 71),(R Z7217 u28 28),(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1734 u42 42),Z3437,(R (R Z5082 u84 84) u90 90)⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z7760 u28 28),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,(R u71 Z2023 71),Z3784,Z5292⟩,⟨(R Z1102 u30 30),(R Z2582 u52 52),(R (R (R Z4311 u63 63) u90 90) u127 127),Z5525⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z6810 u68 68) u98 98),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R Z1496 u125 125),(R u57 Z3033 57),(R Z4945 u90 90)⟩,⟨⟨(R Z545 u107 107),(R Z7512 u28 28),(R Z545 u107 107),(R Z545 u107 107)⟩,Z1822,Z3534,(R (R Z5111 u84 84) u117 117)⟩,⟨⟨Z868,(R Z7842 u52 52),Z868,Z868⟩,(R Z2081 u120 120),Z3854,(R (R (R Z5326 u63 63) u90 90) u127 127)⟩,⟨Z1128,Z2649,(R Z4519 u107 107),(R (R Z5642 u63 63) u127 127)⟩⟩,⟨⟨⟨Z295,(R (R Z6856 u68 68) u98 98),Z295,Z295⟩,Z1584,(R u62 Z3181 62),(R (R Z5001 u63 63) u127 127)⟩,⟨⟨(R (R Z677 u10 10) u30 30),(R Z7588 u28 28),(R (R Z677 u10 10) u30 30),(R (R Z677 u10 10) u30 30)⟩,Z1925,Z3617,(R Z5181 u84 84)⟩,⟨Z940,(R u62 Z2364 62),Z3879,(R Z5401 u90 90)⟩,⟨(R u71 Z1171 71),Z2743,(R Z4740 u76 76),(R (R Z5701 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5848 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u57 Z1242 57),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z4855 u76 76) u117 117)⟩,⟨⟨(R u71 Z333 71),(R Z6990 u52 52),(R u71 Z333 71),(R u71 Z333 71)⟩,(R u80 Z1652 80),Z3359,(R (R Z5064 u84 84) u107 107)⟩,⟨⟨(R u71 Z748 71),(R Z7692 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u7 Z1990 7),Z3689,Z5233⟩,⟨Z1070,(R u57 Z2512 57),(R (R Z4154 u84 84) u107 107),(R Z5460 u117 117)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z6726 u68 68),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1391,(R u57 Z2948 57),(R Z4919 u84 84)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z7238 u28 28),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1787,Z3458,(R Z5088 u84 84)⟩,⟨⟨(R u1 Z817 1),(R Z7800 u98 98),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u56 Z2042 56),Z3801,Z5301⟩,⟨Z1109,(R Z2608 u122 122),(R Z4355 u117 117),(R Z5538 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z6821 u68 68) u98 98),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u126 Z1535 126),(R (R Z3069 u107 107) u127 127),Z4953⟩,⟨⟨(R u109 Z629 109),(R Z7539 u98 98),(R u109 Z629 109),(R u109 Z629 109)⟩,(R u108 Z1849 108),Z3563,(R Z5121 u84 84)⟩,⟨Z879,(R Z2210 u44 44),Z3861,(R Z5346 u90 90)⟩,⟨(R u7 Z1137 7),Z2665,(R (R (R Z4619 u63 63) u107 107) u127 127),Z5656⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R (R Z6861 u52 52) u68 68) u98 98),(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1603 u127 127),(R u126 Z3201 126),Z5037⟩,⟨⟨(R u74 Z684 74),(R Z7592 u28 28),(R u74 Z684 74),(R u74 Z684 74)⟩,Z1935,Z3632,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127)⟩,⟨(R Z964 u84 84),(R u109 Z2429 109),(R Z4002 u76 76),(R (R (R Z5411 u63 63) u90 90) u127 127)⟩,⟨Z1182,(R u62 Z2777 62),(R (R Z4751 u76 76) u84 84),(R Z5734 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5862 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u121 Z1277 121),(R u56 Z2888 56),(R (R (R Z4888 u63 63) u76 76) u127 127)⟩,⟨⟨(R u7 Z338 7),(R Z7015 u98 98),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u1 Z1666 1),Z3378,(R (R (R Z5072 u63 63) u84 84) u127 127)⟩,⟨⟨(R u80 Z788 80),Z7713,(R u80 Z788 80),(R u80 Z788 80)⟩,(R u71 Z2007 71),Z3716,(R (R Z5246 u63 63) u127 127)⟩,⟨Z1076,(R u121 Z2541 121),Z4195,(R Z5490 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6759 u68 68),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),Z4926⟩,⟨⟨(R u106 (R u74 Z484 74) 106),Z7273,(R u106 (R u74 Z484 74) 106),(R u106 (R u74 Z484 74) 106)⟩,Z1794,Z3512,(R Z5095 u84 84)⟩,⟨⟨(R u65 Z845 65),(R (R Z7817 u52 52) u98 98),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2052,Z3809,(R (R Z5312 u63 63) u127 127)⟩,⟨Z1118,Z2613,(R (R Z4419 u63 63) u127 127),(R (R Z5576 u63 63) u127 127)⟩⟩,⟨⟨⟨Z268,(R Z6832 u68 68),Z268,Z268⟩,(R u126 Z1546 126),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨Z637,(R Z7550 u52 52),Z637,Z637⟩,Z1871,Z3569,(R Z5141 u84 84)⟩,⟨Z909,(R u108 (R u106 Z2282 106) 108),Z3866,(R Z5366 u90 90)⟩,⟨(R u7 Z1146 7),Z2706,(R (R Z4671 u63 63) u127 127),(R (R Z5662 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z6875 u68 68),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u126 Z3302 126),Z5045⟩,⟨⟨Z705,(R Z7605 u98 98),Z705,Z705⟩,Z1948,Z3642,(R Z5196 u90 90)⟩,⟨Z973,(R (R (R Z2477 u16 16) u44 44) u64 64),(R Z4022 u76 76),Z5418⟩,⟨(R u56 Z1197 56),(R u62 (R u56 Z2786 56) 62),(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127),(R (R Z5742 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5800 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1222,(R u126 Z2815 126),(R Z4815 u76 76)⟩,⟨⟨(R u71 Z326 71),(R Z6907 u28 28),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u80 Z1640 80),Z3319,(R (R Z5056 u63 63) u127 127)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z7641 u52 52),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,(R (R Z1975 u98 98) u110 110),Z3658,(R Z5206 u90 90)⟩,⟨Z1030,(R u80 Z2490 80),(R Z4107 u117 117),(R (R Z5430 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6495 u28 28),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R (R Z1314 u10 10) u28 28) u30 30),(R u57 Z2939 57),(R Z4904 u84 84)⟩,⟨⟨(R u71 Z364 71),Z7204,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1706 u98 98) u105 105),Z3388,(R (R Z5077 u84 84) u90 90)⟩,⟨⟨(R u80 Z804 80),(R Z7749 u28 28),(R u80 Z804 80),(R u80 Z804 80)⟩,(R u71 Z2018 71),Z3778,Z5266⟩,⟨(R Z1098 u30 30),Z2560,(R (R Z4251 u63 63) u127 127),(R (R Z5502 u63 63) u127 127)⟩⟩,⟨⟨⟨Z161,(R (R Z6804 u52 52) u68 68),Z161,Z161⟩,(R Z1470 u30 30),(R u57 Z3021 57),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨Z531,(R Z7343 u28 28),Z531,Z531⟩,(R Z1817 u107 107),Z3530,(R (R Z5106 u84 84) u107 107)⟩,⟨⟨(R u65 Z854 65),Z7826,(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z2077 u120 120),Z3832,(R Z5320 u90 90)⟩,⟨Z1125,Z2643,Z4494,(R (R Z5597 u63 63) u127 127)⟩⟩,⟨⟨⟨Z292,(R (R Z6843 u28 28) u68 68),Z292,Z292⟩,Z1580,(R Z3119 u122 122),Z4995⟩,⟨⟨(R (R (R Z673 u10 10) u16 16) u30 30),(R Z7566 u52 52),(R (R (R Z673 u10 10) u16 16) u30 30),(R (R (R Z673 u10 10) u16 16) u30 30)⟩,(R u109 Z1908 109),Z3613,(R (R Z5174 u84 84) u117 117)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R u109 Z2345 109) u110 110) u125 125),Z3876,(R (R Z5388 u90 90) u107 107)⟩,⟨(R u71 Z1165 71),Z2735,(R (R (R Z4719 u63 63) u117 117) u127 127),(R (R Z5692 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5841,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1234 u84 84) u120 120),(R u56 Z2826 56),(R (R (R Z4848 u63 63) u76 76) u127 127)⟩,⟨⟨(R u71 Z330 71),Z6958,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u80 Z1649 80),Z3337,(R Z5060 u84 84)⟩,⟨⟨(R u71 Z742 71),(R Z7687 u52 52),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u7 Z1984 7),Z3670,(R Z5218 u117 117)⟩,⟨Z1046,(R u80 Z2500 80),(R Z4130 u84 84),(R (R Z5442 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6719 u68 68),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1388,(R u57 Z2945 57),(R Z4910 u84 84)⟩,⟨⟨Z387,(R Z7225 u52 52),Z387,Z387⟩,Z1735,Z3452,(R (R Z5083 u84 84) u90 90)⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R Z7761 u28 28) u52 52),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,Z2030,Z3786,(R Z5294 u117 117)⟩,⟨Z1103,(R Z2586 u52 52),Z4322,Z5527⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6811 u68 68),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R Z1497 u125 125),(R u121 Z3046 121),(R Z4946 u90 90)⟩,⟨⟨(R (R (R (R Z569 u10 10) u16 16) u28 28) u44 44),(R Z7520 u52 52),(R (R (R (R Z569 u10 10) u16 16) u28 28) u44 44),(R (R (R (R Z569 u10 10) u16 16) u28 28) u44 44)⟩,Z1825,Z3545,(R Z5113 u84 84)⟩,⟨⟨Z873,(R Z7848 u52 52),Z873,Z873⟩,(R Z2082 u120 120),Z3858,(R (R Z5336 u90 90) u117 117)⟩,⟨Z1129,Z2660,(R Z4539 u117 117),(R (R Z5646 u63 63) u127 127)⟩⟩,⟨⟨⟨Z296,(R (R Z6857 u68 68) u98 98),Z296,Z296⟩,Z1585,(R u62 Z3182 62),(R Z5008 u117 117)⟩,⟨⟨(R (R (R Z678 u10 10) u16 16) u30 30),(R (R Z7589 u28 28) u98 98),(R (R (R Z678 u10 10) u16 16) u30 30),(R (R (R Z678 u10 10) u16 16) u30 30)⟩,Z1926,Z3618,(R (R (R Z5182 u63 63) u84 84) u127 127)⟩,⟨Z943,(R u62 Z2368 62),Z3881,(R (R (R Z5402 u63 63) u90 90) u127 127)⟩,⟨(R u71 Z1172 71),Z2744,(R Z4746 u76 76),(R (R (R Z5704 u63 63) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5852 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u57 Z1245 57),(R (R Z2874 u117 117) u120 120),(R (R Z4870 u76 76) u107 107)⟩,⟨⟨Z334,Z6991,Z334,Z334⟩,Z1654,Z3372,(R Z5066 u84 84)⟩,⟨⟨(R u71 Z749 71),(R (R Z7695 u28 28) u52 52),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u7 Z1992 7),Z3690,(R (R Z5234 u63 63) u127 127)⟩,⟨(R Z1072 u117 117),(R u57 Z2515 57),(R (R Z4175 u84 84) u117 117),Z5462⟩⟩,⟨⟨⟨Z88,(R Z6751 u68 68),Z88,Z88⟩,Z1392,(R u121 Z2955 121),(R (R (R Z4920 u63 63) u84 84) u127 127)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z7255 u28 28) u52 52),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,Z1788,Z3501,(R Z5089 u84 84)⟩,⟨⟨(R u1 Z823 1),(R (R Z7801 u52 52) u98 98),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u56 Z2044 56),Z3803,(R (R Z5306 u63 63) u127 127)⟩,⟨Z1112,(R (R Z2610 u98 98) u122 122),Z4380,Z5540⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z6822 u68 68),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u126 Z1536 126),Z3071,Z4955⟩,⟨⟨Z631,(R Z7541 u98 98),Z631,Z631⟩,(R u108 Z1852 108),Z3564,(R Z5125 u84 84)⟩,⟨Z882,(R Z2213 u44 44),Z3862,(R (R (R Z5351 u63 63) u90 90) u127 127)⟩,⟨(R u7 Z1141 7),Z2694,Z4654,Z5658⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z6864 u68 68),(R u7 Z317 7),(R u7 Z317 7)⟩,(R Z1604 u127 127),(R u126 Z3203 126),(R Z5038 u117 117)⟩,⟨⟨(R u80 (R u74 Z689 74) 80),(R Z7594 u28 28),(R u80 (R u74 Z689 74) 80),(R u80 (R u74 Z689 74) 80)⟩,Z1937,Z3633,(R (R (R Z5192 u63 63) u84 84) u127 127)⟩,⟨(R Z966 u84 84),(R (R Z2452 u107 107) u127 127),(R Z4005 u76 76),(R (R Z5413 u90 90) u117 117)⟩,⟨(R u56 Z1189 56),(R u62 Z2780 62),(R (R (R Z4752 u76 76) u84 84) u90 90),Z5736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5868 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1279 121),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R (R Z4893 u63 63) u76 76) u127 127)⟩,⟨⟨(R u7 Z340 7),Z7017,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u1 Z1672 1),Z3380,(R (R Z5073 u84 84) u90 90)⟩,⟨⟨(R u80 Z794 80),(R Z7732 u52 52),(R u80 Z794 80),(R u80 Z794 80)⟩,(R u71 Z2010 71),Z3756,(R Z5254 u117 117)⟩,⟨Z1077,(R u121 Z2542 121),Z4206,Z5492⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z6762 u52 52) u68 68),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R Z1444 u76 76) u84 84) u90 90),(R u62 (R u57 Z2966 57) 62),Z4930⟩,⟨⟨(R (R (R u74 Z487 74) u76 76) u90 90),(R Z7276 u52 52),(R (R (R u74 Z487 74) u76 76) u90 90),(R (R (R u74 Z487 74) u76 76) u90 90)⟩,(R Z1813 u107 107),Z3519,(R Z5096 u84 84)⟩,⟨⟨(R u65 Z847 65),Z7818,(R u65 Z847 65),(R u65 Z847 65)⟩,Z2057,Z3827,(R Z5313 u90 90)⟩,⟨Z1119,Z2632,(R (R Z4467 u63 63) u127 127),(R (R Z5580 u63 63) u127 127)⟩⟩,⟨⟨⟨Z269,(R Z6834 u68 68),Z269,Z269⟩,(R Z1547 u90 90),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z4967⟩,⟨⟨(R u109 Z641 109),Z7551,(R u109 Z641 109),(R u109 Z641 109)⟩,(R Z1893 u45 45),Z3570,(R (R Z5144 u84 84) u117 117)⟩,⟨(R (R Z911 u84 84) u90 90),(R u108 (R (R Z2293 u76 76) u107 107) 108),Z3868,(R Z5368 u90 90)⟩,⟨(R u7 Z1148 7),(R Z2713 u120 120),(R (R Z4672 u63 63) u127 127),(R (R (R Z5679 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z6876 u52 52) u68 68),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R u126 Z3303 126),(R (R Z5046 u63 63) u127 127)⟩,⟨⟨(R u7 Z719 7),(R Z7607 u98 98),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1954,Z3644,(R Z5197 u90 90)⟩,⟨Z976,(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R Z4046 u63 63) u76 76) u127 127),Z5420⟩,⟨(R u56 Z1200 56),(R u62 (R u56 Z2787 56) 62),(R (R Z4768 u76 76) u90 90),(R (R Z5746 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R Z1230 u84 84) u120 120),(R u126 Z2816 126),(R Z4820 u76 76)⟩,⟨⟨(R u71 Z327 71),Z6912,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1643,Z3321,(R (R Z5057 u84 84) u90 90)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z7660 u98 98),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,(R (R Z1976 u98 98) u110 110),Z3661,(R (R (R Z5207 u63 63) u90 90) u127 127)⟩,⟨Z1032,(R u108 Z2497 108),(R (R Z4118 u63 63) u127 127),Z5432⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6551 u28 28),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1369,(R u57 Z2941 57),(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z7213 u52 52),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,Z1715,Z3390,(R (R (R Z5079 u84 84) u90 90) u107 107)⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z7751 u28 28),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,(R u71 Z2021 71),Z3780,(R (R Z5267 u63 63) u127 127)⟩,⟨(R Z1100 u30 30),Z2570,(R Z4266 u90 90),(R (R (R Z5505 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨Z164,(R Z6807 u68 68),Z164,Z164⟩,(R Z1472 u30 30),(R u57 Z3022 57),(R Z4937 u90 90)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z7491 u28 28),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,Z1818,Z3531,(R Z5109 u84 84)⟩,⟨⟨(R u65 Z856 65),(R Z7832 u52 52),(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z2079 u120 120),Z3833,(R Z5322 u90 90)⟩,⟨Z1126,Z2645,(R (R Z4510 u63 63) u127 127),(R (R Z5607 u63 63) u127 127)⟩⟩,⟨⟨⟨Z293,(R (R Z6845 u28 28) u68 68),Z293,Z293⟩,Z1581,(R u62 (R u57 Z3129 57) 62),Z4997⟩,⟨⟨(R (R (R Z675 u10 10) u16 16) u30 30),(R Z7568 u28 28),(R (R (R Z675 u10 10) u16 16) u30 30),(R (R (R Z675 u10 10) u16 16) u30 30)⟩,(R Z1920 u117 117),Z3615,(R Z5176 u84 84)⟩,⟨Z926,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z3877,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127)⟩,⟨(R u71 Z1167 71),Z2740,(R (R Z4730 u63 63) u127 127),(R (R Z5697 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5842 u63 63) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1235,(R u56 Z2828 56),(R (R Z4850 u76 76) u107 107)⟩,⟨⟨(R u71 Z331 71),(R Z6961 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1650,Z3352,(R Z5061 u84 84)⟩,⟨⟨(R u71 Z745 71),(R (R Z7689 u28 28) u98 98),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1986 7),Z3672,(R (R Z5221 u63 63) u127 127)⟩,⟨Z1051,Z2507,(R Z4142 u84 84),(R (R Z5453 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z6723 u68 68) u98 98),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1389,(R u57 Z2946 57),(R Z4914 u84 84)⟩,⟨⟨(R u1 Z404 1),Z7233,(R u1 Z404 1),(R u1 Z404 1)⟩,(R Z1736 u42 42),Z3454,(R (R Z5086 u84 84) u90 90)⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R Z7768 u28 28) u52 52),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,(R u56 Z2036 56),Z3787,Z5296⟩,⟨Z1106,Z2599,Z4327,(R (R Z5531 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6813 u68 68),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R Z1498 u125 125),(R u121 Z3048 121),(R Z4950 u90 90)⟩,⟨⟨(R (R (R (R Z572 u10 10) u16 16) u28 28) u44 44),Z7521,(R (R (R (R Z572 u10 10) u16 16) u28 28) u44 44),(R (R (R (R Z572 u10 10) u16 16) u28 28) u44 44)⟩,Z1831,Z3546,(R (R (R Z5114 u63 63) u84 84) u127 127)⟩,⟨Z875,(R u57 Z2099 57),Z3859,(R Z5338 u90 90)⟩,⟨(R u7 Z1132 7),Z2661,(R (R Z4551 u63 63) u127 127),(R (R (R Z5649 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨Z298,(R (R Z6858 u68 68) u98 98),Z298,Z298⟩,Z1590,(R u62 Z3191 62),(R (R Z5011 u63 63) u127 127)⟩,⟨⟨(R u80 (R u74 Z679 74) 80),(R Z7590 u28 28),(R u80 (R u74 Z679 74) 80),(R u80 (R u74 Z679 74) 80)⟩,Z1928,Z3619,(R (R (R Z5186 u63 63) u84 84) u127 127)⟩,⟨Z958,Z2401,(R Z3903 u84 84),(R Z5406 u90 90)⟩,⟨(R u71 Z1174 71),Z2772,(R (R Z4747 u76 76) u117 117),(R (R Z5707 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5858 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u121 Z1274 121),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z4871 u76 76) u107 107)⟩,⟨⟨(R u7 Z335 7),(R Z7009 u98 98),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1659,Z3373,(R Z5067 u84 84)⟩,⟨⟨(R u71 Z751 71),(R Z7705 u98 98),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u7 Z1995 7),Z3691,Z5241⟩,⟨(R Z1073 u117 117),(R u57 Z2518 57),(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R Z5463 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z6756 u68 68) u98 98),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1393,(R u121 Z2957 121),(R Z4921 u90 90)⟩,⟨⟨(R u65 Z424 65),(R Z7265 u98 98),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1790,Z3505,(R Z5090 u84 84)⟩,⟨⟨(R u65 Z840 65),(R Z7809 u98 98),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u56 Z2047 56),Z3805,(R Z5308 u117 117)⟩,⟨Z1114,(R (R Z2611 u98 98) u122 122),(R Z4385 u107 107),(R (R Z5541 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z6829 u28 28) u68 68),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u126 Z1541 126),(R (R (R Z3092 u44 44) u52 52) u64 64),Z4959⟩,⟨⟨(R u109 Z632 109),(R Z7545 u98 98),(R u109 Z632 109),(R u109 Z632 109)⟩,(R u108 Z1861 108),Z3566,(R (R (R Z5126 u63 63) u84 84) u127 127)⟩,⟨Z884,(R u108 (R u106 Z2279 106) 108),Z3863,(R Z5357 u90 90)⟩,⟨(R u7 Z1143 7),Z2695,(R Z4659 u117 117),(R Z5659 u117 117)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z6866 u68 68),(R u71 Z318 71),(R u71 Z318 71)⟩,(R Z1605 u127 127),(R u126 Z3208 126),(R (R Z5041 u63 63) u127 127)⟩,⟨⟨(R u80 (R u74 Z690 74) 80),(R (R Z7595 u28 28) u52 52),(R u80 (R u74 Z690 74) 80),(R u80 (R u74 Z690 74) 80)⟩,Z1939,Z3635,(R Z5193 u90 90)⟩,⟨(R Z967 u84 84),Z2454,(R Z4007 u76 76),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127)⟩,⟨Z1193,(R u62 Z2781 62),(R (R Z4754 u76 76) u84 84),(R (R Z5737 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1280 121),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R (R Z4897 u63 63) u76 76) u127 127)⟩,⟨⟨(R u7 Z341 7),Z7021,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u65 Z1698 65),Z3382,(R (R Z5074 u84 84) u90 90)⟩,⟨⟨(R u80 Z798 80),(R (R Z7741 u28 28) u98 98),(R u80 Z798 80),(R u80 Z798 80)⟩,(R u71 Z2012 71),Z3762,(R (R Z5257 u63 63) u127 127)⟩,⟨Z1079,(R u121 Z2547 121),(R Z4218 u107 107),(R (R Z5493 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z6794 u68 68),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),(R u62 (R u57 Z2970 57) 62),Z4931⟩,⟨⟨Z497,Z7278,Z497,Z497⟩,Z1814,Z3521,(R (R Z5098 u84 84) u117 117)⟩,⟨⟨(R u65 Z849 65),Z7820,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2067,Z3828,(R Z5314 u90 90)⟩,⟨Z1121,(R Z2634 u52 52),Z4471,(R (R (R Z5583 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨Z270,(R (R Z6837 u52 52) u68 68),Z270,Z270⟩,Z1553,(R u108 Z3107 108),Z4968⟩,⟨⟨(R u109 Z644 109),(R Z7559 u52 52),(R u109 Z644 109),(R u109 Z644 109)⟩,Z1894,Z3589,(R Z5146 u84 84)⟩,⟨(R (R Z912 u84 84) u90 90),(R u109 Z2336 109),Z3873,(R (R Z5369 u90 90) u117 117)⟩,⟨(R u71 Z1158 71),(R (R Z2714 u84 84) u120 120),(R Z4679 u117 117),Z5688⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z6877 u68 68),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R u126 Z3306 126),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨(R u7 Z722 7),Z7613,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1960,Z3645,(R (R Z5199 u90 90) u107 107)⟩,⟨Z982,(R u108 Z2485 108),Z4055,Z5424⟩,⟨(R u56 Z1202 56),(R u62 Z2789 62),(R (R Z4775 u76 76) u107 107),(R Z5748 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1231 u84 84) u120 120),(R u126 Z2818 126),(R Z4821 u76 76)⟩,⟨⟨(R u71 Z328 71),Z6916,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u80 Z1644 80),Z3326,(R Z5058 u84 84)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z7668,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,Z1977,Z3663,Z5209⟩,⟨Z1038,(R u108 (R u80 Z2498 80) 108),(R (R Z4119 u63 63) u127 127),Z5437⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6709 u52 52),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1372,(R u57 Z2942 57),(R Z4906 u84 84)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z7214,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,Z1724,Z3433,(R (R Z5081 u84 84) u90 90)⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z7752 u28 28) u52 52),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,(R u71 Z2022 71),Z3783,(R Z5283 u107 107)⟩,⟨(R Z1101 u30 30),(R Z2581 u52 52),(R (R (R Z4310 u63 63) u90 90) u127 127),(R (R Z5508 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z6808 u28 28) u68 68),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R Z1495 u125 125),(R u57 Z3032 57),(R Z4941 u90 90)⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z7510 u52 52),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,Z1819,Z3533,(R Z5110 u84 84)⟩,⟨⟨Z864,Z7834,Z864,Z864⟩,(R Z2080 u120 120),Z3835,(R Z5325 u90 90)⟩,⟨Z1127,Z2647,(R (R Z4512 u63 63) u127 127),(R (R Z5637 u63 63) u127 127)⟩⟩,⟨⟨⟨Z294,(R (R (R Z6846 u28 28) u52 52) u68 68),Z294,Z294⟩,Z1582,(R u62 (R u57 Z3131 57) 62),(R Z4998 u117 117)⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z7578 u28 28),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,Z1924,Z3616,(R (R (R Z5177 u63 63) u84 84) u127 127)⟩,⟨Z938,(R u62 Z2362 62),Z3878,(R Z5397 u90 90)⟩,⟨(R u71 Z1169 71),Z2741,(R (R Z4731 u63 63) u127 127),(R Z5698 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5846 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u57 Z1239 57),(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z4854 u76 76)⟩,⟨⟨(R u71 Z332 71),(R Z6980 u52 52),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u80 Z1651 80),Z3353,(R Z5062 u84 84)⟩,⟨⟨(R u71 Z746 71),(R Z7690 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u7 Z1987 7),Z3675,(R Z5231 u117 117)⟩,⟨Z1054,(R u57 Z2509 57),(R Z4147 u84 84),Z5457⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6724 u68 68),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1390,(R u57 Z2947 57),(R Z4915 u84 84)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z7237,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1773,Z3456,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127)⟩,⟨⟨(R u1 Z814 1),(R Z7798 u98 98),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u56 Z2038 56),Z3789,(R (R Z5297 u63 63) u127 127)⟩,⟨Z1108,(R (R Z2607 u98 98) u122 122),Z4342,Z5535⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z6816 u52 52) u68 68),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u126 Z1530 126),(R u121 Z3059 121),(R (R (R Z4951 u63 63) u90 90) u127 127)⟩,⟨⟨Z599,(R (R Z7529 u28 28) u52 52),Z599,Z599⟩,(R (R Z1839 u44 44) u52 52),Z3547,(R Z5120 u84 84)⟩,⟨Z877,Z2207,Z3860,(R (R (R Z5339 u63 63) u90 90) u127 127)⟩,⟨(R u7 Z1135 7),Z2663,(R (R (R Z4618 u63 63) u107 107) u127 127),(R (R Z5652 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z6860 u68 68) u98 98),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1591,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R (R Z5028 u63 63) u107 107) u127 127)⟩,⟨⟨(R u74 Z683 74),(R Z7591 u28 28),(R u74 Z683 74),(R u74 Z683 74)⟩,Z1931,Z3620,(R (R Z5188 u84 84) u117 117)⟩,⟨Z961,Z2408,(R (R Z3978 u76 76) u84 84),(R (R (R Z5407 u63 63) u90 90) u127 127)⟩,⟨(R u71 Z1175 71),(R u62 (R u56 Z2774 56) 62),(R (R (R Z4750 u63 63) u76 76) u127 127),(R (R (R Z5724 u63 63) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u121 Z1276 121),(R (R Z2876 u120 120) u127 127),(R (R (R Z4872 u76 76) u107 107) u117 117)⟩,⟨⟨(R u7 Z337 7),(R Z7011 u98 98),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u1 Z1663 1),Z3375,(R Z5071 u84 84)⟩,⟨⟨(R u80 Z787 80),(R Z7707 u98 98),(R u80 Z787 80),(R u80 Z787 80)⟩,(R u7 Z1996 7),Z3696,Z5245⟩,⟨(R Z1075 u117 117),(R u121 Z2535 121),(R Z4191 u90 90),(R (R (R Z5480 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6757 u68 68),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1427,(R u121 Z2962 121),Z4922⟩,⟨⟨(R u106 (R u74 Z473 74) 106),(R Z7267 u98 98),(R u106 (R u74 Z473 74) 106),(R u106 (R u74 Z473 74) 106)⟩,Z1791,Z3509,(R Z5091 u84 84)⟩,⟨⟨(R u65 Z843 65),(R (R Z7810 u52 52) u98 98),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u56 Z2050 56),Z3806,(R (R (R Z5309 u63 63) u117 117) u127 127)⟩,⟨Z1116,(R (R Z2612 u98 98) u122 122),(R (R Z4418 u63 63) u127 127),(R (R Z5571 u63 63) u127 127)⟩⟩,⟨⟨⟨Z267,(R (R Z6831 u68 68) u98 98),Z267,Z267⟩,(R u126 Z1542 126),(R (R (R Z3093 u28 28) u52 52) u64 64),Z4964⟩,⟨⟨(R u109 Z635 109),Z7547,(R u109 Z635 109),(R u109 Z635 109)⟩,(R (R Z1867 u68 68) u98 98),Z3568,(R (R (R Z5137 u63 63) u84 84) u127 127)⟩,⟨Z897,(R u108 (R u106 Z2280 106) 108),Z3864,(R (R (R Z5362 u63 63) u90 90) u127 127)⟩,⟨(R u7 Z1145 7),Z2700,(R (R Z4670 u63 63) u127 127),Z5661⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z6867 u52 52) u68 68),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1606,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z5043 u117 117)⟩,⟨⟨(R u74 Z695 74),(R Z7596 u28 28),(R u74 Z695 74),(R u74 Z695 74)⟩,Z1942,Z3641,(R Z5195 u90 90)⟩,⟨Z971,Z2456,(R (R Z4014 u76 76) u107 107),(R (R (R Z5417 u63 63) u90 90) u127 127)⟩,⟨(R u56 Z1195 56),(R u62 (R u56 Z2783 56) 62),(R (R (R Z4759 u76 76) u84 84) u107 107),Z5741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6395 u52 52),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1310 u28 28) u30 30),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z7035,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,(R u65 Z1701 65),Z3384,(R (R Z5075 u84 84) u90 90)⟩,⟨⟨(R u80 Z799 80),(R (R Z7743 u28 28) u98 98),(R u80 Z799 80),(R u80 Z799 80)⟩,(R u71 Z2013 71),Z3763,Z5261⟩,⟨Z1082,(R u121 Z2548 121),(R Z4239 u117 117),(R Z5495 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z6796 u28 28) u68 68),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1461,(R u62 (R u57 Z2972 57) 62),(R Z4933 u117 117)⟩,⟨⟨Z500,Z7284,Z500,Z500⟩,(R Z1815 u107 107),Z3524,(R (R (R Z5101 u63 63) u84 84) u127 127)⟩,⟨⟨(R u65 Z851 65),Z7824,(R u65 Z851 65),(R u65 Z851 65)⟩,Z2069,Z3829,(R Z5316 u90 90)⟩,⟨Z1123,(R Z2635 u52 52),(R Z4478 u107 107),(R (R Z5586 u63 63) u127 127)⟩⟩,⟨⟨⟨Z289,(R (R (R Z6840 u28 28) u68 68) u98 98),Z289,Z289⟩,Z1555,(R u108 Z3114 108),Z4972⟩,⟨⟨Z646,Z7560,Z646,Z646⟩,(R u109 Z1899 109),Z3591,(R (R (R Z5147 u63 63) u84 84) u127 127)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z3874,(R Z5371 u90 90)⟩,⟨(R u71 Z1161 71),(R (R Z2717 u84 84) u120 120),(R (R Z4691 u63 63) u127 127),(R Z5689 u117 117)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R Z6881 u52 52) u68 68),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1634,(R (R Z3315 u120 120) u127 127),(R Z5052 u117 117)⟩,⟨⟨(R u7 Z723 7),(R Z7616 u52 52),(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1971 u98 98) u110 110),Z3649,(R Z5201 u90 90)⟩,⟨(R (R Z996 u28 28) u52 52),(R u108 Z2486 108),Z4079,Z5425⟩,⟨Z1203,(R u62 Z2790 62),(R (R (R (R Z4798 u63 63) u76 76) u90 90) u127 127),(R (R (R Z5749 u63 63) u117 117) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15226 ok15226)
