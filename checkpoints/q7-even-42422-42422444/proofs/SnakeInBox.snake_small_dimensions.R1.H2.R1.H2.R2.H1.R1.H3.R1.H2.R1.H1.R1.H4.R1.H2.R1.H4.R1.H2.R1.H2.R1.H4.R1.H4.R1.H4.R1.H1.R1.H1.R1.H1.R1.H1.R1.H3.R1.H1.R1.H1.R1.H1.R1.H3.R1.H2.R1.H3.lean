import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s31577 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008911876090232843) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 837769593363054646) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695823) (lf 1130534361507938372) (lf 1695823) (lf 1695823)) (node (lf 1007707) (lf 81370840285204) (lf 1007707) (lf 1007707))) (node (node (lf 1138699) (lf 15033171992) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 8412670170690432434248) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53332287332377) (lf 693629116385280008) (lf 53332287332377) (lf 53332287332377)) (node (lf 3522845) (lf 747682203089240090) (lf 3522845) (lf 3522845))) (node (node (lf 14161191059) (lf 8412553052910864777244) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751532957909018) (lf 1130496974085505032) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6913040483) (lf 7453367386077380771848) (lf 6913040483) (lf 6913040483)) (node (lf 3424597) (lf 6494019616045590200356) (lf 3424597) (lf 3424597))) (node (node (lf 18143888187405) (lf 116560447045686) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377182341) (lf 1130525562596212762) (lf 125908377182341) (lf 125908377182341)) (node (lf 1941677) (lf 7305676342096147333132) (lf 1941677) (lf 1941677)) (node (lf 9059893259) (lf 891806191687614506) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 1335431) (lf 116557292978260) (lf 1335431) (lf 1335431)) (node (lf 2617548809) (lf 100062672404534) (lf 2617548809) (lf 2617548809)) (node (lf 16040845519) (lf 5682227753418909384712) (lf 16040845519) (lf 16040845519)) (node (lf 69826975096895) (lf 7453178242589612261398) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 6346382602072256233604) (lf 105560230330392) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452267) (lf 123151745499212) (lf 16040452267) (lf 16040452267)) (node (lf 104576584825608357357895706) (lf 828752500516749320) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326251) (lf 999883785980330010) (lf 3326251) (lf 3326251))) (node (node (lf 116558232961156) (lf 1144000075715411996) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738356244527) (lf 1130485979237498892) (lf 35738356244527) (lf 35738356244527)) (node (lf 130307497435301) (lf 999873891047030792) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375457) (lf 891802893152731172) (lf 3375457) (lf 3375457))) (node (node (lf 8117414155484147122316) (lf 12885524544) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035941177349128326) (lf 1130496975964553252) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17114718415) (lf 1071933684510949388) (lf 17114718415) (lf 17114718415)) (node (lf 837755301926486044) (lf 122058139484222) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 4630618117) (lf 1144037459110920203) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532267570048622602) (lf 1008908577555562554) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 102762974726248130400632900) (lf 6124985639985762959368) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3383707) (lf 7969732112650693017622) (lf 3383707) (lf 3383707))) (node (node (lf 1695889) (lf 126450683035672) (lf 1695889) (lf 1695889)) (node (lf 12282388627) (lf 1144039658134208602) (lf 12282388627) (lf 12282388627)) (node (lf 123160135106716) (lf 8191102041038283653128) (lf 123160135106716) (lf 123160135106716)) (node (lf 3277119) (lf 909818389160312864) (lf 3277119) (lf 3277119))) (node (node (lf 48930482233367) (lf 11543347244) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115490054320) (lf 137998641659924) (lf 106115490054320) (lf 106115490054320)) (node (lf 127008828350631) (lf 8191020978444014092300) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359083) (lf 101166210334758) (lf 3359083) (lf 3359083))) (node (node (lf 122056462254230) (lf 14227767372) (lf 122056462254230) (lf 122056462254230)) (node (lf 119310502125765) (lf 999890384593862694) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023635) (lf 747678904554356756) (lf 2023635) (lf 2023635)) (node (lf 13422878792) (lf 1071964470836527172) (lf 13422878792) (lf 13422878792)))) (node (node (node (lf 319495) (lf 954848888546885656) (lf 319495) (lf 319495)) (node (lf 11068532859376786243596) (lf 8486511185782886891584) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6376071191) (lf 6493929528659879837704) (lf 6376071191) (lf 6376071191)) (node (lf 3195157) (lf 891795194289569814) (lf 3195157) (lf 3195157))) (node (node (lf 3288473609) (lf 116558702215196) (lf 3288473609) (lf 3288473609)) (node (lf 101717107957911) (lf 138000521404464) (lf 101717107957911) (lf 101717107957911)) (node (lf 1144037465621381278) (lf 792708308187611144) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3293511) (lf 108858631045152) (lf 3293511) (lf 3293511))) (node (node (lf 85232590831888008332066826) (lf 864785693569187884) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161600707) (lf 1130512368188047382) (lf 14161600707) (lf 14161600707)) (node (lf 59930564976683) (lf 747674506507845644) (lf 59930564976683) (lf 59930564976683)) (node (lf 3187075) (lf 891803992664358950) (lf 3187075) (lf 3187075))) (node (node (lf 6644129827) (lf 868442) (lf 6644129827) (lf 6644129827)) (node (lf 58829979607107) (lf 909823889604427824) (lf 58829979607107) (lf 58829979607107)) (node (lf 974903) (lf 6494001592850987663380) (lf 974903) (lf 974903)) (lf 1138794)))) (node (node (node (node (lf 155659) (lf 109960223096904) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 864791191127326774) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 138001997692998) (lf 6375989319) (lf 6375989319)) (node (lf 893021) (lf 8191246162823429537812) (lf 893021) (lf 893021))) (node (node (lf 614411) (lf 17046683672) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 109958277054536) (lf 3288719399) (lf 3288719399)) (node (lf 14564368585) (lf 792708304429383688) (lf 14564368585) (lf 14564368585)) (node (lf 3277089) (lf 891797393312579610) (lf 3277089) (lf 3277089))) (node (node (lf 12013756563) (lf 8412580074508629049372) (lf 12013756563) (lf 12013756563)) (node (lf 1126003273486450842) (lf 137997836599304) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15369789635) (lf 8781532959386884407304) (lf 15369789635) (lf 15369789635)) (node (lf 3359063) (lf 828759099465662500) (lf 3359063) (lf 3359063))) (node (node (lf 10478164982626875768844) (lf 12214681654) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 8412670170696942895236) (lf 137999849668640) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030076833871) (lf 7305703363693911605260) (lf 61030076833871) (lf 61030076833871)) (node (lf 94560952975371) (lf 101166881423408) (lf 94560952975371) (lf 94560952975371)))) (node (node (node (lf 1597579) (lf 1144030862041055243) (lf 1597579) (lf 1597579)) (node (lf 7046750217) (lf 9371981917422762115126) (lf 7046750217) (lf 7046750217)) (node (lf 1843401) (lf 6272523563778688778248) (lf 1843401) (lf 1843401)) (node (lf 14093884496544902398014) (lf 792716001010778134) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 774704907278172292) (lf 109957203165208) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4362477613) (lf 1144037459110920268) (lf 4362477613) (lf 4362477613)) (node (lf 6241869909) (lf 7453223270889304653832) (lf 6241869909) (lf 6241869909)) (node (lf 3178801) (lf 909811794104107034) (lf 3178801) (lf 3178801))) (node (node (lf 3691192343) (lf 1144000075715526684) (lf 3691192343) (lf 3691192343)) (node (lf 69823350956079) (lf 1130494775330652172) (lf 69823350956079) (lf 69823350956079)) (node (lf 1062975421309026468) (lf 5682263784414951669772) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3514795) (lf 972867686445547556) (lf 3514795) (lf 3514795))) (node (node (lf 2214846487) (lf 125357211287616) (lf 2214846487) (lf 2214846487)) (node (lf 40136939708425) (lf 1130514568150859812) (lf 40136939708425) (lf 40136939708425)) (node (lf 1958065) (lf 6493929535256949604372) (lf 1958065) (lf 1958065)) (node (lf 1035913685531148316) (lf 891820483057057854) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 10000343173) (lf 126453166194790) (lf 10000343173) (lf 10000343173)) (node (lf 783720904639398026) (lf 8486529196882861523002) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 119311307530437) (lf 666607515802435592) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260681) (lf 828753600967917590) (lf 3260681) (lf 3260681))) (node (node (lf 1302663) (lf 123152416636952) (lf 1302663) (lf 1302663)) (node (lf 1499191) (lf 1026943867457142880) (lf 1499191) (lf 1499191)) (node (lf 69825498701915) (lf 765686707604766728) (lf 69825498701915) (lf 69825498701915)) (node (lf 3408193) (lf 909820588183601184) (lf 3408193) (lf 3408193))) (node (node (lf 48929945329673) (lf 125355869110316) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115490054320) (lf 137998641905684) (lf 106115490054320) (lf 106115490054320)) (node (lf 1108016365720846534) (lf 7453160222693544607756) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3211631) (lf 972878685722574886) (lf 3211631) (lf 3211631))) (node (node (lf 53330676293661) (lf 15435874380) (lf 53330676293661) (lf 53330676293661)) (node (lf 14564270277) (lf 1130500274902138922) (lf 14564270277) (lf 14564270277)) (node (lf 2056371) (lf 891794094777696276) (lf 2056371) (lf 2056371)) (node (lf 14227767307) (lf 972886378143219782) (lf 14227767307) (lf 14227767307)))) (node (node (node (lf 1368199) (lf 85769020735512) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 1026926275271098432) (lf 95119232770189) (lf 95119232770189)) (node (lf 7986733127) (lf 7305586267904576503816) (lf 7986733127) (lf 7986733127)) (node (lf 3227927) (lf 882787997316579350) (lf 3227927) (lf 3227927))) (node (node (lf 1187981) (lf 126454307012636) (lf 1187981) (lf 1187981)) (node (lf 135801968320663) (lf 138004682154094) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332690051105) (lf 909828288926007304) (lf 53332690051105) (lf 53332690051105)) (node (lf 3162443) (lf 1071967769371164704) (lf 3162443) (lf 3162443))) (node (node (lf 102814874558611) (lf 954857684640301100) (lf 102814874558611) (lf 102814874558611)) (node (lf 1613893) (lf 137998776467478) (lf 1613893) (lf 1613893)) (node (lf 58830516477995) (lf 909804095509102604) (lf 58830516477995) (lf 58830516477995)) (node (lf 3416479) (lf 8781559997477323096102) (lf 3416479) (lf 3416479))) (node (node (lf 15235063971) (lf 15033253984) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385788735498) (lf 138000521297968) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17114783975) (lf 7453232284685629177876) (lf 17114783975) (lf 17114783975)) (lf 1035927979182309430)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116557292929100) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 954863182198439990) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695943) (lf 1130525565817438282) (lf 1695943) (lf 1695943)) (node (lf 2056381) (lf 8781559987581718446100) (lf 2056381) (lf 2056381))) (node (node (lf 1663115) (lf 100061598367768) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 9371954905720602493000) (lf 7449468971) (lf 7449468971)) (node (lf 52233044189211) (lf 891787497707929608) (lf 52233044189211) (lf 52233044189211)) (node (lf 3309863) (lf 7453223280784909303834) (lf 3309863) (lf 3309863))) (node (node (lf 46731190542357) (lf 900805692481929244) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953559227) (lf 909801899371872264) (lf 12953559227) (lf 12953559227)) (node (lf 1035953273856082082) (lf 891787499989942280) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359067) (lf 7969786163542802956324) (lf 3359067) (lf 3359067))) (node (node (lf 103914386186381) (lf 12482871354) (lf 103914386186381) (lf 103914386186381)) (node (lf 5302198343) (lf 138001997414432) (lf 5302198343) (lf 5302198343)) (node (lf 69826438291535) (lf 909804095509348364) (lf 69826438291535) (lf 69826438291535)) (node (lf 109955994812427) (lf 96764003074096) (lf 109955994812427) (lf 109955994812427)))) (node (node (node (lf 7158066364012550996100) (lf 126453166162010) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046832137) (lf 8486367067296275890234) (lf 7046832137) (lf 7046832137)) (node (lf 1728595) (lf 7453115184498247565320) (lf 1728595) (lf 1728595)) (node (lf 140204511772894) (lf 909809593067241494) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 253963) (lf 1144024264971190296) (lf 253963) (lf 253963)) (node (lf 12953460909) (lf 1008922871206723668) (lf 12953460909) (lf 12953460909)) (node (lf 6510321741) (lf 8781388844198808289288) (lf 6510321741) (lf 6510321741)) (node (lf 3424567) (lf 882795691481792544) (lf 3424567) (lf 3424567))) (node (node (lf 86871553228934) (lf 9371954881531346681884) (lf 86871553228934) (lf 86871553228934)) (node (lf 96114251527134608588390430) (lf 1130512367516958732) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 61029942616103) (lf 6272559594774731063308) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424613) (lf 7453250308979743342630) (lf 3424613) (lf 3424613))) (node (node (lf 4228112411) (lf 13422395464) (lf 4228112411) (lf 4228112411)) (node (lf 57730333745221) (lf 1130496976098770982) (lf 57730333745221) (lf 57730333745221)) (node (lf 974947) (lf 675621314945531924) (lf 974947) (lf 974947)) (node (lf 1008900883859898412) (lf 111057654333502) (lf 1008900883859898412) (lf 1008900883859898412)))) (node (node (node (lf 11074117765) (lf 139647037456490) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 9371981919621785370682) (lf 1417261) (lf 1417261)) (node (lf 119311307415701) (lf 7969660047360073564168) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260685) (lf 8191102048734865047574) (lf 3260685) (lf 3260685))) (node (node (lf 1695903) (lf 1144040757645852696) (lf 1695903) (lf 1695903)) (node (lf 65425170161703) (lf 1035953265735155812) (lf 65425170161703) (lf 65425170161703)) (node (lf 69825364451407) (lf 8191120055436793167880) (lf 69825364451407) (lf 69825364451407)) (node (lf 3547567) (lf 111063023042592) (lf 3547567) (lf 3547567))) (node (node (lf 10330573015638421454856) (lf 7822239236948668891180) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 5033746499) (lf 1130534358286712852) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720617126) (lf 6272586616372495335436) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3342703) (lf 891803990382592038) (lf 3342703) (lf 3342703))) (node (node (lf 87045020344130017658339344) (lf 123159530176596) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 972888033719779464) (lf 909820591069544490) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1126035161941164210) (lf 81370840039444) (lf 1126035161941164210) (lf 1126035161941164210)) (node (lf 15033491552) (lf 999910174930747466) (lf 15033491552) (lf 15033491552)))) (node (node (node (lf 4899086345) (lf 1144008871808172056) (lf 4899086345) (lf 4899086345)) (node (lf 103915728511117) (lf 954873077803089992) (lf 103915728511117) (lf 103915728511117)) (node (lf 1777753) (lf 675614717875765256) (lf 1777753) (lf 1777753)) (node (lf 3424537) (lf 8191264178321450680342) (lf 3424537) (lf 3424537))) (node (node (lf 1204243) (lf 7379517370382741323804) (lf 1204243) (lf 1204243)) (node (lf 12953526455) (lf 1130485978969063432) (lf 12953526455) (lf 12953526455)) (node (lf 1585320401457315872) (lf 882780298319216648) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293515) (lf 6494001601647080685604) (lf 3293515) (lf 3293515))) (node (node (lf 837756402579759242) (lf 9371900847131911159852) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 55531042086981) (lf 1130494776270176282) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941613) (lf 7305649320498383061004) (lf 1941613) (lf 1941613)) (node (lf 3539325) (lf 8781650069469870669862) (lf 3539325) (lf 3539325))) (node (node (lf 12013887651) (lf 139653278580836) (lf 12013887651) (lf 12013887651)) (node (lf 113263322349706) (lf 138001997414462) (lf 113263322349706) (lf 113263322349706)) (node (lf 2015448) (lf 7305676346494193844244) (lf 2015448) (lf 2015448)) (lf 1008908580441292858)))) (node (node (node (node (lf 1335429) (lf 125353386082380) (lf 1335429) (lf 1335429)) (node (lf 1035927981061849222) (lf 8412670160794827784246) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972619) (lf 1130534363252768862) (lf 14966972619) (lf 14966972619)) (node (lf 137454792966332) (lf 8781650059574266019860) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 80999653353768227677749252) (lf 102260621656088) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 116554273030220) (lf 11879702699) (lf 11879702699)) (node (lf 52232909840411) (lf 74773770272776) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195179) (lf 7453277323980437848090) (lf 3195179) (lf 3195179))) (node (node (lf 117108525670533) (lf 8486403079600620503068) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953559197) (lf 1130525561388253192) (lf 12953559197) (lf 12953559197)) (node (lf 107598678076773038304280612) (lf 8781559980984648679432) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3490139) (lf 101166076461092) (lf 3490139) (lf 3490139))) (node (node (lf 846763051944411276) (lf 125356808634426) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 927851487757353094) (lf 138003608223776) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 110621361574202983892762670) (lf 7969903243938975268876) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 126452897726488) (lf 972874283515314224) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 2483101701) (lf 139647037456474) (lf 2483101701) (lf 2483101701)) (node (lf 58826892337187) (lf 8265042167208377647162) (lf 58826892337187) (lf 58826892337187)) (node (lf 14295916739) (lf 5534689829625983565832) (lf 14295916739) (lf 14295916739)) (node (lf 3293443) (lf 6125057705276382412822) (lf 3293443) (lf 3293443))) (node (node (lf 1187979) (lf 139646433067032) (lf 1187979) (lf 1187979)) (node (lf 1466419) (lf 1026943867054456922) (lf 1466419) (lf 1466419)) (node (lf 6241755165) (lf 747672309095251976) (lf 6241755165) (lf 6241755165)) (node (lf 3473723) (lf 90166933094432) (lf 3473723) (lf 3473723))) (node (node (lf 18143619768341) (lf 1144000075715657756) (lf 18143619768341) (lf 18143619768341)) (node (lf 175926223028272) (lf 1130534357749841932) (lf 175926223028272) (lf 175926223028272)) (node (lf 108203214782563847118798886) (lf 7231790286609372577804) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359079) (lf 7453277330577507614758) (lf 3359079) (lf 3359079))) (node (node (lf 6375858207) (lf 125357748158536) (lf 6375858207) (lf 6375858207)) (node (lf 12101460469257547055112) (lf 1130512369261789222) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 811059) (lf 7305604288900155785236) (lf 811059) (lf 811059)) (node (lf 12482723851) (lf 909834883848290372) (lf 12482723851) (lf 12482723851)))) (node (node (node (lf 13221798021) (lf 819740897712504856) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 105560230428736) (lf 24741897609229) (lf 24741897609229)) (node (lf 972894631594852500) (lf 675614713043927048) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3244303) (lf 792716004769005590) (lf 3244303) (lf 3244303))) (node (node (lf 1140957193) (lf 102265050841116) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578646) (lf 137998105485324) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 140202833862815) (lf 7305703361494888349704) (lf 140202833862815) (lf 140202833862815)) (node (lf 3342661) (lf 891820483057057824) (lf 3342661) (lf 3342661))) (node (node (lf 50029725442067) (lf 837764094731173932) (lf 50029725442067) (lf 50029725442067)) (node (lf 13624713411) (lf 1130494776001740822) (lf 13624713411) (lf 13624713411)) (node (lf 7047274569) (lf 7453178237092054122508) (lf 7047274569) (lf 7047274569)) (node (lf 3473779) (lf 7305793449980110340134) (lf 3473779) (lf 3473779))) (node (node (lf 1335331) (lf 139652204838996) (lf 1335331) (lf 1335331)) (node (lf 50032947060803) (lf 138000118644778) (lf 50032947060803) (lf 50032947060803)) (node (lf 1040503) (lf 7453223277486374420500) (lf 1040503) (lf 1040503)) (node (lf 15435874315) (lf 1071978764487688286) (lf 15435874315) (lf 15435874315)))) (node (node (node (lf 900799099506311300) (lf 13422362648) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 6936768500368374268044) (lf 109958276939848) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510288969) (lf 7305604282303086018568) (lf 6510288969) (lf 6510288969)) (node (lf 3244315) (lf 972859989864153110) (lf 3244315) (lf 3244315))) (node (node (lf 3422773267) (lf 9371765730346996776988) (lf 3422773267) (lf 3422773267)) (node (lf 34638576115739) (lf 1130493675550572552) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101321433) (lf 999873890375680008) (lf 15101321433) (lf 15101321433)) (node (lf 3457357) (lf 7969741127546529169444) (lf 3457357) (lf 3457357))) (node (node (lf 18143888236565) (lf 1144008871808679980) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377182403) (lf 137999044558874) (lf 125908377182403) (lf 125908377182403)) (node (lf 7315693645) (lf 828753600296828940) (lf 7315693645) (lf 7315693645)) (node (lf 3441023) (lf 792726999885283370) (lf 3441023) (lf 3441023))) (node (node (lf 125905692565667) (lf 7084387493895012302902) (lf 125905692565667) (lf 125905692565667)) (node (lf 59928551710733) (lf 16845176894) (lf 59928551710733) (lf 59928551710733)) (node (lf 1769656) (lf 792714905257377812) (lf 1769656) (lf 1769656)) (lf 102263910383674))))) (node (node (node (node (node (lf 286725) (lf 1026926277485690944) (lf 286725) (lf 286725)) (node (lf 125355399856260) (lf 9371783759039157452854) (lf 125355399856260) (lf 125355399856260)) (node (lf 5302214727) (lf 1130514570432561222) (lf 5302214727) (lf 5302214727)) (node (lf 1007675) (lf 7305793440084505690132) (lf 1007675) (lf 1007675))) (node (node (lf 106507) (lf 15301640216) (lf 106507) (lf 106507)) (node (lf 8707709976289488437388) (lf 9371900862525073948744) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933972287513) (lf 738665108095631368) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178785) (lf 792718200034033690) (lf 3178785) (lf 3178785))) (node (node (lf 10403111059) (lf 837755299711893532) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751532957843482) (lf 1130500272620437512) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7181475939) (lf 7969876220142187741192) (lf 7181475939) (lf 7181475939)) (node (lf 3473749) (lf 7305676355290286866468) (lf 3473749) (lf 3473749))) (node (node (lf 10478164982626875818004) (lf 12214550582) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1026937276696404162) (lf 137999044902938) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906676909) (lf 7453250294686092181516) (lf 15906676909) (lf 15906676909)) (node (lf 85763786211335) (lf 7969903260431649685546) (lf 85763786211335) (lf 85763786211335)))) (node (node (node (lf 1597575) (lf 116554273030155) (lf 1597575) (lf 1597575)) (node (lf 7046750245) (lf 1144014369366687798) (lf 7046750245) (lf 7046750245)) (node (lf 15101190345) (lf 630578716770140168) (lf 15101190345) (lf 15101190345)) (node (lf 69826438225983) (lf 8191048005539336503318) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 702640716170477700) (lf 1144019866924613656) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040452263) (lf 125351037190220) (lf 16040452263) (lf 16040452263)) (node (lf 104576584816600607743361050) (lf 738665109840494600) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3391789) (lf 7453376403172240179226) (lf 3391789) (lf 3391789))) (node (node (lf 954848892909928580) (lf 1008892084881145884) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823350956091) (lf 1130488178260787212) (lf 69823350956091) (lf 69823350956091)) (node (lf 129757741859012) (lf 8781650052977196253192) (lf 129757741859012) (lf 129757741859012)) (node (lf 3408225) (lf 7969903257133114802212) (lf 3408225) (lf 3408225))) (node (node (lf 990895282651824268) (lf 116561118134336) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1646665) (lf 1130500274499485732) (lf 1646665) (lf 1646665)) (node (lf 17114718383) (lf 5682272796012252938260) (lf 17114718383) (lf 17114718383)) (node (lf 900805696709787676) (lf 12348883006) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 2483200005) (lf 1035953267949748324) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532267569981440010) (lf 1035930175722438714) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 102762974726248130400632852) (lf 6272559592575707807752) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3178761) (lf 738672809240461334) (lf 3178761) (lf 3178761))) (node (node (lf 1302667) (lf 7114276888) (lf 1302667) (lf 1302667)) (node (lf 12550824099) (lf 126450951569498) (lf 12550824099) (lf 12550824099)) (node (lf 1826911) (lf 747672311913824264) (lf 1826911) (lf 1826911)) (node (lf 3309887) (lf 972868784883023904) (lf 3309887) (lf 3309887))) (node (node (lf 48929945346057) (lf 116559775957036) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953551032) (lf 1130494775867523092) (lf 12953551032) (lf 12953551032)) (node (lf 135805726941351) (lf 666609717644263436) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391851) (lf 882806693175001126) (lf 3391851) (lf 3391851))) (node (node (lf 35736342732825) (lf 737356) (lf 35736342732825) (lf 35736342732825)) (node (lf 14564270279) (lf 1130525563401519142) (lf 14564270279) (lf 14564270279)) (node (lf 2023603) (lf 792714901499150356) (lf 2023603) (lf 2023603)) (node (lf 13422362635) (lf 909835983359918150) (lf 13422362635) (lf 13422362635)))) (node (node (node (lf 581639) (lf 85767946993688) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 1008911876761583680) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973270551) (lf 828744803935240200) (lf 5973270551) (lf 5973270551)) (node (lf 3227925) (lf 909809593067487254) (lf 3227925) (lf 3227925))) (node (node (lf 3288604689) (lf 10469720092) (lf 3288604689) (lf 3288604689)) (node (lf 101717107859607) (lf 16845283390) (lf 101717107859607) (lf 101717107859607)) (node (lf 1144037465621381278) (lf 8781442887394336833544) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3342663) (lf 972888576092618784) (lf 3342663) (lf 3342663))) (node (node (lf 85232590957989897477251082) (lf 9371810775139363586092) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15235342531) (lf 1130514567211335702) (lf 15235342531) (lf 15235342531)) (node (lf 61030076801099) (lf 792710503452639244) (lf 61030076801099) (lf 61030076801099)) (node (lf 3219847) (lf 7969903258232626429990) (lf 3219847) (lf 3219847))) (node (node (lf 11208532131) (lf 17046683738) (lf 11208532131) (lf 11208532131)) (node (lf 99739700883462732043010058) (lf 909823890007081008) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2089207) (lf 828753600833699860) (lf 2089207) (lf 2089207)) (lf 17046757502)))) (node (node (node (node (lf 286739) (lf 954873077803057159) (lf 286739) (lf 286739)) (node (lf 3691307043) (lf 9371810780636921724982) (lf 3691307043) (lf 3691307043)) (node (lf 7449731143) (lf 1130534361642156102) (lf 7449731143) (lf 7449731143)) (node (lf 1711434936395595868) (lf 891794097059708948) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1155211) (lf 837769590141796376) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 1144024264971337800) (lf 4228259887) (lf 4228259887)) (node (lf 15101272265) (lf 101164196823048) (lf 15101272265) (lf 15101272265)) (node (lf 3293473) (lf 909811792090497050) (lf 3293473) (lf 3293473))) (node (node (lf 14161240211) (lf 8486367050803601473564) (lf 14161240211) (lf 14161240211)) (node (lf 1126003273486385306) (lf 1130511267736879112) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 15369789603) (lf 7453376393276635529224) (lf 15369789603) (lf 15369789603)) (node (lf 3408215) (lf 792723698531827748) (lf 3408215) (lf 3408215))) (node (node (lf 86322065875085) (lf 139650191573046) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026937276495052932) (lf 138000118136864) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61030076833839) (lf 7453277316283856453644) (lf 61030076833839) (lf 61030076833839)) (node (lf 1105944) (lf 909828291610361904) (lf 1105944) (lf 1105944)))) (node (node (node (lf 1335443) (lf 123151745499147) (lf 1335443) (lf 1335443)) (node (lf 3288637449) (lf 1144014369366818870) (lf 3288637449) (lf 3288637449)) (node (lf 1646737) (lf 6493884492663606050824) (lf 1646737) (lf 1646737)) (node (lf 140204310388959) (lf 101165136347158) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 139275) (lf 1008916274136809496) (lf 139275) (lf 139275)) (node (lf 11215908654132681342992) (lf 125351439925324) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6241869901) (lf 7969732104954111623176) (lf 6241869901) (lf 6241869901)) (node (lf 3211569) (lf 8781559990880253329434) (lf 3211569) (lf 3211569))) (node (node (lf 84022336846697872777953286) (lf 8412724189696705167388) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823216705591) (lf 1130496974353940492) (lf 69823216705591) (lf 69823216705591)) (node (lf 129757741613220) (lf 666609712812425228) (lf 129757741613220) (lf 129757741613220)) (node (lf 3539297) (lf 999889284209819684) (lf 3539297) (lf 3539297))) (node (node (lf 4228128799) (lf 126456722931776) (lf 4228128799) (lf 4228128799)) (node (lf 57730333745223) (lf 1130525563267301412) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941681) (lf 828744804740546580) (lf 1941681) (lf 1941681)) (node (lf 11543085067) (lf 909834881834975294) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 11074084997) (lf 1144040758250029158) (lf 11074084997) (lf 11074084997)) (node (lf 837765199746654346) (lf 1026922976736215098) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 119311307530389) (lf 7231790284410349322248) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178765) (lf 747680005676646422) (lf 3178765) (lf 3178765))) (node (node (lf 1433735) (lf 1144037459110920216) (lf 1433735) (lf 1433735)) (node (lf 34638307680295) (lf 9371972933313251541088) (lf 34638307680295) (lf 34638307680295)) (node (lf 8523620447) (lf 7231889363602151653384) (lf 8523620447) (lf 8523620447)) (node (lf 3440961) (lf 909823886718533664) (lf 3440961) (lf 3440961))) (node (node (lf 48930482233353) (lf 126455380754476) (lf 48930482233353) (lf 48930482233353)) (node (lf 1597507) (lf 1130512368053829652) (lf 1597507) (lf 1597507)) (node (lf 1108016365720846502) (lf 675616916899020812) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3244399) (lf 999900283486847014) (lf 3244399) (lf 3244399))) (node (node (lf 35736342700049) (lf 868428) (lf 35736342700049) (lf 35736342700049)) (node (lf 13490495625) (lf 138000118300714) (lf 13490495625) (lf 13490495625)) (node (lf 1859795) (lf 909808493555613716) (lf 1859795) (lf 1859795)) (node (lf 14228217940) (lf 999907975907491910) (lf 14228217940) (lf 14228217940)))) (node (node (node (lf 1630343) (lf 1144000075715018776) (lf 1630343) (lf 1630343)) (node (lf 130303739125901) (lf 9371972915721065496640) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375923735) (lf 7453160220494521352200) (lf 6375923735) (lf 6375923735)) (node (lf 3277079) (lf 8191246163922941165590) (lf 3277079) (lf 3277079))) (node (node (lf 11879456905) (lf 10469851164) (lf 11879456905) (lf 11879456905)) (node (lf 1107986675685277862) (lf 1130480481410842632) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332690018337) (lf 972878683709308936) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195211) (lf 999917870841004064) (lf 3195211) (lf 3195211))) (node (node (lf 102815008776339) (lf 94564040409132) (lf 102815008776339) (lf 102815008776339)) (node (lf 46734412161093) (lf 1130534358420930582) (lf 46734412161093) (lf 46734412161093)) (node (lf 109412288176133265261609034) (lf 76972793528332) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3441021) (lf 8191327237512327004198) (lf 3441021) (lf 3441021))) (node (node (lf 11476983971) (lf 139653010145376) (lf 11476983971) (lf 11476983971)) (node (lf 113263322349706) (lf 1130534360165761072) (lf 113263322349706) (lf 113263322349706)) (node (lf 17114783927) (lf 8191102047635353419796) (lf 17114783927) (lf 17114783927)) (lf 100064887128118)))) (node (node (node (node (lf 1106053) (lf 9060433996) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 100062672289846) (lf 127005875364007) (lf 127005875364007)) (node (lf 1827023) (lf 138002266128458) (lf 1827023) (lf 1827023)) (node (lf 1941725) (lf 8191327227616722354196) (lf 1941725) (lf 1941725))) (node (node (lf 1155085) (lf 1144014369366392856) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 1035937872572366920) (lf 4228243495) (lf 4228243495)) (node (lf 51133398212635) (lf 909801896485847048) (lf 51133398212635) (lf 51133398212635)) (node (lf 3408169) (lf 828753601236353050) (lf 3408169) (lf 3408169))) (node (node (lf 10182728842672787832836) (lf 7822320292945868685340) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12685107373) (lf 909801899774525448) (lf 12685107373) (lf 12685107373)) (node (lf 1876069) (lf 8781541966586139164680) (lf 1876069) (lf 1876069)) (node (lf 3391835) (lf 792723701350400036) (lf 3391835) (lf 3391835))) (node (node (lf 121506572230797) (lf 116560715481146) (lf 121506572230797) (lf 121506572230797)) (node (lf 6912811079) (lf 138002265882656) (lf 6912811079) (lf 6912811079)) (node (lf 13503516619794991923246) (lf 7453367388276404027404) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 9060319256) (lf 7453376415266868084784) (lf 9060319256) (lf 9060319256)))) (node (node (node (lf 1089541) (lf 7114276871) (lf 1089541) (lf 1089541)) (node (lf 1333122667527831560) (lf 864793390150582330) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 696403) (lf 7969624018563054534664) (lf 696403) (lf 696403)) (node (lf 140204511707358) (lf 972859988789952534) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 647199) (lf 116553870311448) (lf 647199) (lf 647199)) (node (lf 11879686289) (lf 1026937269984641108) (lf 11879686289) (lf 11879686289)) (node (lf 6510321693) (lf 6272640657369000624136) (lf 6510321693) (lf 6510321693)) (node (lf 3359035) (lf 909817289648668704) (lf 3359035) (lf 3359035))) (node (node (lf 100065692762246) (lf 9371972895929856196636) (lf 100065692762246) (lf 100065692762246)) (node (lf 96114251522628260181950494) (lf 1130514566540247052) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 57731273252903) (lf 6493920523659648335884) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457381) (lf 828759099599880230) (lf 3457381) (lf 3457381))) (node (node (lf 6375596059) (lf 116561655005256) (lf 6375596059) (lf 6375596059)) (node (lf 48933166948361) (lf 1130500274633703462) (lf 48933166948361) (lf 48933166948361)) (node (lf 974899) (lf 6051225691885624573972) (lf 974899) (lf 974899)) (node (lf 1026915282369413164) (lf 122052770775102) (lf 1026915282369413164) (lf 1026915282369413164)))) (node (node (node (lf 13221601413) (lf 139646433312779) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 1144016568390074426) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510330671253) (lf 8191020976244990836744) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293453) (lf 747680008495218710) (lf 3293453) (lf 3293453))) (node (node (lf 1695919) (lf 139646433312792) (lf 1695919) (lf 1695919)) (node (lf 65425170161687) (lf 1144039658134257764) (lf 65425170161687) (lf 65425170161687)) (node (lf 8523604047) (lf 765686710423339016) (lf 8523604047) (lf 8523604047)) (node (lf 3178821) (lf 122058139484192) (lf 3178821) (lf 3178821))) (node (node (lf 10330573015638421438472) (lf 9371765739143089799212) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 5570650179) (lf 1130488178931875862) (lf 5570650179) (lf 5570650179)) (node (lf 9076870067985174806694) (lf 693631312589963276) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3482023) (lf 909818389160509478) (lf 3482023) (lf 3482023))) (node (node (lf 87046200935750735069642768) (lf 125358553464916) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1663051) (lf 1130514568553513002) (lf 1663051) (lf 1663051)) (node (lf 958565) (lf 6125057704176870785044) (lf 958565) (lf 958565)) (node (lf 15033524320) (lf 8781650089261079969866) (lf 15033524320) (lf 15033524320)))) (node (node (node (lf 4899151881) (lf 12214255640) (lf 4899151881) (lf 4899151881)) (node (lf 130304007577741) (lf 109957203198024) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510288981) (lf 8781325793804024987656) (lf 6510288981) (lf 6510288981)) (node (lf 3522841) (lf 909809595080851478) (lf 3522841) (lf 3522841))) (node (node (lf 1543675923) (lf 819740900128636956) (lf 1543675923) (lf 1543675923)) (node (lf 12886417590) (lf 1130488177992351752) (lf 12886417590) (lf 12886417590)) (node (lf 1585320401323098144) (lf 891787497708175368) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3342667) (lf 828753601907441700) (lf 3342667) (lf 3342667))) (node (node (lf 837755303000948874) (lf 1035922479141044268) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 97926090784102505085681668) (lf 1130496975293464602) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315742821) (lf 7453223273088327909388) (lf 7315742821) (lf 7315742821)) (node (lf 3359103) (lf 1071947978162110502) (lf 3359103) (lf 3359103))) (node (node (lf 15235113123) (lf 15435907174) (lf 15235113123) (lf 15235113123)) (node (lf 59928551710789) (lf 138002265882686) (lf 59928551710789) (lf 59928551710789)) (node (lf 2015416) (lf 7453250299084138692628) (lf 2015416) (lf 2015416)) (lf 1026922978950807610)))) (node (node (node (node (lf 1597573) (lf 125351037075467) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652230) (lf 954863183674900534) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040714443) (lf 138004682096744) (lf 16040714443) (lf 16040714443)) (node (lf 2089087) (lf 693636808134836246) (lf 2089087) (lf 2089087))) (node (node (lf 81000833945388945089052676) (lf 102261695397912) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 1008922871206674508) (lf 11879702695) (lf 11879702695)) (node (lf 50033349713947) (lf 6125057697579801018376) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244331) (lf 792718203792261146) (lf 3244331) (lf 3244331))) (node (node (lf 85771907383428) (lf 900805694495195164) (lf 85771907383428) (lf 85771907383428)) (node (lf 12684992669) (lf 137997836943368) (lf 12684992669) (lf 12684992669)) (node (lf 107598678076771388835266596) (lf 8191327221019652587528) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3539291) (lf 909817289648881700) (lf 3539291) (lf 3539291))) (node (node (lf 990878240020267148) (lf 12483117114) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8486430125394151096454) (lf 16845176864) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17114718439) (lf 8191264172823892541452) (lf 17114718439) (lf 17114718439)) (node (lf 126453166161944) (lf 1071953475720249392) (lf 126453166161944) (lf 126453166161944)))) (node (node (node (lf 4630585349) (lf 139646433181707) (lf 4630585349) (lf 4630585349)) (node (lf 58827831877675) (lf 8486403096093294919738) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916691) (lf 5682263782215928414216) (lf 14295916691) (lf 14295916691)) (node (lf 3318163) (lf 6493992586751244533782) (lf 3318163) (lf 3318163))) (node (node (lf 1187975) (lf 116554273030168) (lf 1187975) (lf 1187975)) (node (lf 3959873587) (lf 1035951066443415642) (lf 3959873587) (lf 3959873587)) (node (lf 15101305045) (lf 7305658325498614562824) (lf 15101305045) (lf 15101305045)) (node (lf 3162431) (lf 792724797103849504) (lf 3162431) (lf 3162431))) (node (node (lf 13745439023113) (lf 100067101294636) (lf 13745439023113) (lf 13745439023113)) (node (lf 175926223028256) (lf 1130485979774369812) (lf 175926223028256) (lf 175926223028256)) (node (lf 108203214755541699262988326) (lf 7305577262904345001996) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3408231) (lf 7969786164642314584102) (lf 3408231) (lf 3408231))) (node (node (lf 10671579287) (lf 126457259802696) (lf 10671579287) (lf 10671579287)) (node (lf 99135754527523827993837576) (lf 909818392046288934) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 111830139851395718072385586) (lf 7453178241490100633620) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 12483387450) (lf 8191327254005001420868) (lf 12483387450) (lf 12483387450)))) (node (node (node (lf 1105927) (lf 837755296490422296) (lf 1105927) (lf 1105927)) (node (lf 59926403964941) (lf 1144019866924712000) (lf 59926403964941) (lf 59926403964941)) (node (lf 990909030104334484) (lf 6051207670890045292552) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3260687) (lf 101165136592918) (lf 3260687) (lf 3260687))) (node (node (lf 2214731789) (lf 105563585773596) (lf 2214731789) (lf 2214731789)) (node (lf 11437512780695877238806) (lf 137999716098084) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 139653010940110) (lf 7453277314084833198088) (lf 139653010940110) (lf 139653010940110)) (node (lf 3162439) (lf 999906875724562464) (lf 3162439) (lf 3162439))) (node (node (lf 50031738724379) (lf 837764095804915756) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161584323) (lf 1130496975025029142) (lf 14161584323) (lf 14161584323)) (node (lf 7047258185) (lf 8191048000041778364428) (lf 7047258185) (lf 7047258185)) (node (lf 3506547) (lf 7453376409769309945894) (lf 3506547) (lf 3506547))) (node (node (lf 2885984291) (lf 15033172058) (lf 2885984291) (lf 2885984291)) (node (lf 58829040083011) (lf 1130534359763107882) (lf 58829040083011) (lf 58829040083011)) (node (lf 8523800631) (lf 7969732111551181389844) (lf 8523800631) (lf 8523800631)) (lf 15436177510))) (node (node (node (lf 900799099506311300) (lf 622616) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709976289488486564) (lf 1144024264971223112) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510288921) (lf 7453178234893030866952) (lf 6510288921) (lf 6510288921)) (node (lf 3277083) (lf 999881587628425238) (lf 3277083) (lf 3277083))) (node (node (lf 5570256915) (lf 7084387479601361141788) (lf 5570256915) (lf 5570256915)) (node (lf 34638576050203) (lf 747672312786239496) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305049) (lf 74773770518536) (lf 15101305049) (lf 15101305049)) (node (lf 3490125) (lf 8191102056431446442020) (lf 3490125) (lf 3490125))) (node (node (lf 18143888236557) (lf 105565330604086) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377215173) (lf 1130511268944838682) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693613) (lf 7305658327697637818380) (lf 7315693613) (lf 7315693613)) (node (lf 3473791) (lf 909820588183765034) (lf 3473791) (lf 3473791))) (node (node (lf 125905692565637) (lf 837769591349788726) (lf 125905692565637) (lf 125905692565637)) (node (lf 12249124504285601153092) (lf 138004682096702) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 2056315) (lf 101165002719252) (lf 2056315) (lf 2056315)) (lf 1144016568994218042))))) (node (node (node (node (node (lf 548869) (lf 1035933476740448320) (lf 548869) (lf 548869)) (node (lf 1026915284114751620) (lf 864791190053584950) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989323) (lf 1130525565549002822) (lf 6375989323) (lf 6375989323)) (node (lf 2089211) (lf 7969876226739257507860) (lf 2089211) (lf 2089211))) (node (node (lf 221195) (lf 15435874328) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 1008916274136957000) (lf 1433647) (lf 1433647)) (node (lf 123709622493385) (lf 747672307484590088) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211553) (lf 84666556350490) (lf 3211553) (lf 3211553))) (node (node (lf 12013723795) (lf 7379562406379015110684) (lf 12013723795) (lf 12013723795)) (node (lf 103916399583387) (lf 138001058430984) (lf 103916399583387) (lf 103916399583387)) (node (lf 7181492323) (lf 8191237149027105013768) (lf 7181492323) (lf 7181492323)) (node (lf 3490133) (lf 7453250307880231714852) (lf 3490133) (lf 3490133))) (node (node (lf 10478164982626875817996) (lf 123157516910646) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 954873085387358340) (lf 1130534358689366042) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1957999) (lf 8191120057635816423436) (lf 1957999) (lf 1957999)) (node (lf 85770966892568) (lf 909820590197129258) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 1204363) (lf 1026937269984591883) (lf 1204363) (lf 1204363)) (node (lf 3288653833) (lf 1026920777712959542) (lf 3288653833) (lf 3288653833)) (node (lf 1695945) (lf 6051162634893771505672) (lf 1695945) (lf 1695945)) (node (lf 14093884496544902529118) (lf 738672804677025814) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 774698310208405636) (lf 109956263641112) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1450033) (lf 7114276940) (lf 1450033) (lf 1450033)) (node (lf 1810525) (lf 7231862342004387381256) (lf 1810525) (lf 1810525)) (node (lf 3457325) (lf 7969903251635556663322) (lf 3457325) (lf 3457325))) (node (node (lf 116558702747780) (lf 1035913683048022044) (lf 116558702747780) (lf 116558702747780)) (node (lf 35738356211759) (lf 137998104789004) (lf 35738356211759) (lf 35738356211759)) (node (lf 129757741858980) (lf 1071931485487693832) (lf 129757741858980) (lf 129757741858980)) (node (lf 3440993) (lf 909817291662245924) (lf 3440993) (lf 3440993))) (node (node (lf 1302559) (lf 12885639232) (lf 1302559) (lf 1302559)) (node (lf 48933166964805) (lf 137999715647524) (lf 48933166964805) (lf 48933166964805)) (node (lf 1144045712428351662) (lf 675621310113693716) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 1008892087766876188) (lf 107764488405060) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 4630683653) (lf 125351439925259) (lf 4630683653) (lf 4630683653)) (node (lf 102816082665643) (lf 102261695660090) (lf 102816082665643) (lf 102816082665643)) (node (lf 102762974726248130400518164) (lf 6493920521460625080328) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3211529) (lf 6272640665065582018582) (lf 3211529) (lf 3211529))) (node (node (lf 1433739) (lf 139646433181720) (lf 1433739) (lf 1433739)) (node (lf 12550824083) (lf 1144040757645852762) (lf 12550824083) (lf 12550824083)) (node (lf 6510338139) (lf 8781397851398063046664) (lf 6510338139) (lf 6510338139)) (node (lf 3350935) (lf 999890383049900064) (lf 3350935) (lf 3350935))) (node (node (lf 18143619751945) (lf 11543461932) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953551024) (lf 1130496974890811412) (lf 12953551024) (lf 12953551024)) (node (lf 131407143297191) (lf 8781316788803793485836) (lf 131407143297191) (lf 131407143297191)) (node (lf 3441003) (lf 891813892429758502) (lf 3441003) (lf 3441003))) (node (node (lf 53328528777241) (lf 15033172044) (lf 53328528777241) (lf 53328528777241)) (node (lf 13490512009) (lf 137999850209318) (lf 13490512009) (lf 13490512009)) (node (lf 2056419) (lf 101165002129428) (lf 2056419) (lf 2056419)) (node (lf 13422911560) (lf 8781560015069509140550) (lf 13422911560) (lf 13422911560)))) (node (node (node (lf 1122439) (lf 1008892084880637976) (lf 1122439) (lf 1122439)) (node (lf 97318390292621) (lf 9371954901322555981888) (lf 97318390292621) (lf 97318390292621)) (node (lf 6376022087) (lf 675614715057192968) (lf 6376022087) (lf 6376022087)) (node (lf 3326229) (lf 999881586957074454) (lf 3326229) (lf 3326229))) (node (node (lf 9731940489) (lf 123155772080156) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669479) (lf 138002266234954) (lf 135802102669479) (lf 135802102669479)) (node (lf 139652943691934) (lf 101164197068808) (lf 139652943691934) (lf 139652943691934)) (node (lf 3457353) (lf 999910174259494944) (lf 3457353) (lf 3457353))) (node (node (lf 85232590957989897410068490) (lf 900814488574951468) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161633475) (lf 1130522263792844822) (lf 14161633475) (lf 14161633475)) (node (lf 61030076801067) (lf 882782497342226444) (lf 61030076801067) (lf 61030076801067)) (node (lf 3375485) (lf 8191264187117543702566) (lf 3375485) (lf 3375485))) (node (node (lf 11476967587) (lf 125359358771296) (lf 11476967587) (lf 11476967587)) (node (lf 99740291179273090748661770) (lf 1130514568956166192) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023655) (lf 747678906165018644) (lf 2023655) (lf 2023655)) (lf 17046683659)))) (node (node (node (node (lf 548883) (lf 109960491647048) (lf 548883) (lf 548883)) (node (lf 6912663591) (lf 900819986133090358) (lf 6912663591) (lf 6912663591)) (node (lf 7449862223) (lf 1130522267282505802) (lf 7449862223) (lf 7449862223)) (node (lf 2056429) (lf 8191264177221939052564) (lf 2056429) (lf 2056429))) (node (node (lf 1269899) (lf 864791188308672536) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 8486511190180933402696) (lf 3154468903) (lf 3154468903)) (node (lf 123159866671304) (lf 74770951700488) (lf 123159866671304) (lf 123159866671304)) (node (lf 3227943) (lf 84669374922778) (lf 3227943) (lf 3227943))) (node (node (lf 7748434236364146507923) (lf 864776897476165660) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224218816401005428890) (lf 891787500862357512) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15504007363) (lf 7969885227341442498568) (lf 15504007363) (lf 15504007363)) (node (lf 3424599) (lf 7305703376888051138596) (lf 3424599) (lf 3424599))) (node (node (lf 103914386186389) (lf 105565599039546) (lf 103914386186389) (lf 103914386186389)) (node (lf 1026937276696404100) (lf 138000520839200) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 69826438324303) (lf 792710507210866700) (lf 69826438324303) (lf 69826438324303)) (node (lf 1138712) (lf 101166881767472) (lf 1138712) (lf 1138712)))) (node (node (node (lf 1597587) (lf 125351037190155) (lf 1597587) (lf 1597587)) (node (lf 7046832165) (lf 864793388137316410) (lf 7046832165) (lf 7046832165)) (node (lf 1843345) (lf 630578718783406088) (lf 1843345) (lf 1843345)) (node (lf 1148555360443678942) (lf 82467533094934) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 385041) (lf 1035937872303685656) (lf 385041) (lf 385041)) (node (lf 11879702701) (lf 126450951569484) (lf 11879702701) (lf 11879702701)) (node (lf 6241869853) (lf 8191093033839028895752) (lf 6241869853) (lf 6241869853)) (node (lf 3309873) (lf 747687700647411744) (lf 3309873) (lf 3309873))) (node (node (lf 100615985488019) (lf 8486511165991677591580) (lf 100615985488019) (lf 100615985488019)) (node (lf 96111964126363120197550110) (lf 1130500272888872972) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1892455) (lf 6051198665889813790732) (lf 1892455) (lf 1892455)) (node (lf 3375461) (lf 1071946878650482724) (lf 3375461) (lf 3375461))) (node (node (lf 6375612447) (lf 12885770304) (lf 6375612447) (lf 6375612447)) (node (lf 48933166964745) (lf 137999715991588) (lf 48933166964745) (lf 48933166964745)) (node (lf 15973843120) (lf 7969669061156398088212) (lf 15973843120) (lf 15973843120)) (node (lf 837764098019508268) (lf 107759119401022) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 13221568645) (lf 1144040757645852683) (lf 13221568645) (lf 13221568645)) (node (lf 837764100167843978) (lf 9371972912422530613306) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 121510599237829) (lf 7305577260705321746440) (lf 121510599237829) (lf 121510599237829)) (node (lf 3195149) (lf 7453232285785140805654) (lf 3195149) (lf 3195149))) (node (node (lf 1695879) (lf 1144039658134208536) (lf 1695879) (lf 1695879)) (node (lf 34638307680279) (lf 9371981940512506298464) (lf 34638307680279) (lf 34638307680279)) (node (lf 6376087631) (lf 7305676339897124077576) (lf 6376087631) (lf 6376087631)) (node (lf 3506497) (lf 96764002959392) (lf 3506497) (lf 3506497))) (node (node (lf 10330573015638421454868) (lf 11543593004) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 4765294659) (lf 1130514567077117972) (lf 4765294659) (lf 4765294659)) (node (lf 1071983720075411622) (lf 6051225687487578062860) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3285391) (lf 101166210678822) (lf 3285391) (lf 3285391))) (node (node (lf 53328528744465) (lf 17046683724) (lf 53328528744465) (lf 53328528744465)) (node (lf 119310502109321) (lf 1130511270018580522) (lf 119310502109321) (lf 119310502109321)) (node (lf 1859763) (lf 972858889278324756) (lf 1859763) (lf 1859763)) (node (lf 737291) (lf 8781650087062056714310) (lf 737291) (lf 737291)))) (node (node (node (lf 1122313) (lf 11543085080) (lf 1122313) (lf 1122313)) (node (lf 103915728511141) (lf 1035933474525855808) (lf 103915728511141) (lf 103915728511141)) (node (lf 12618104422856315781190) (lf 7969669054559328321544) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 3293463) (lf 891795196571336726) (lf 3293463) (lf 3293463))) (node (node (lf 1187977) (lf 139648446742556) (lf 1187977) (lf 1187977)) (node (lf 1107986675685277846) (lf 1130484879457419272) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1585320401457348696) (lf 999900281473581064) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244363) (lf 118754235842592) (lf 3244363) (lf 3244363))) (node (node (lf 6862900449933387776138) (lf 1026915279751970860) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 55530505183301) (lf 137999044313114) (lf 55530505183301) (lf 55530505183301)) (node (lf 109412288176133265261609002) (lf 6125057699778824273932) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3473789) (lf 972868785957175334) (lf 3473789) (lf 3473789))) (node (node (lf 12013854883) (lf 126459138850916) (lf 12013854883) (lf 12013854883)) (node (lf 13826089098) (lf 138002266783818) (lf 13826089098) (lf 13826089098)) (node (lf 16577781943) (lf 747678908983590932) (lf 16577781943) (lf 16577781943)) (lf 102263641817146)))) (node (node (node (node (lf 1138821) (lf 6040420363) (lf 1138821) (lf 1138821)) (node (lf 819750800901554310) (lf 1144014369366573110) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1958095) (lf 1130534361910591562) (lf 1958095) (lf 1958095)) (node (lf 1941693) (lf 972858890352525332) (lf 1941693) (lf 1941693))) (node (node (lf 24740957921293) (lf 864793387331960856) (lf 24740957921293) (lf 24740957921293)) (node (lf 7449468967) (lf 9371981927318366765128) (lf 7449468967) (lf 7449468967)) (node (lf 52232909905995) (lf 972852292208558088) (lf 52232909905995) (lf 52232909905995)) (node (lf 3424553) (lf 7453232287984164061210) (lf 3424553) (lf 3424553))) (node (node (lf 83418980732527781374738436) (lf 900805693421453340) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12685107357) (lf 1130514566271811592) (lf 12685107357) (lf 12685107357)) (node (lf 57731139018789) (lf 8191264170624869285896) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440987) (lf 8781442902787499622436) (lf 3440987) (lf 3440987))) (node (node (lf 103914386137229) (lf 12482986042) (lf 103914386137229) (lf 103914386137229)) (node (lf 56630151012419) (lf 138003205521440) (lf 56630151012419) (lf 56630151012419)) (node (lf 13503584176538449985582) (lf 7453376395475658784780) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 116557292929048) (lf 891809490222497840) (lf 116557292929048) (lf 116557292929048)))) (node (node (node (lf 872488965) (lf 9060565082) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 9371810782835944980538) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 8190984947447971807240) (lf 6107603027) (lf 6107603027)) (node (lf 3195139) (lf 999881586956828694) (lf 3195139) (lf 3195139))) (node (node (lf 647215) (lf 6040420376) (lf 647215) (lf 647215)) (node (lf 12953460881) (lf 116555346821204) (lf 12953460881) (lf 12953460881)) (node (lf 6241820749) (lf 6494001586253917896712) (lf 6241820749) (lf 6241820749)) (node (lf 3391803) (lf 972867685371379744) (lf 3391803) (lf 3391803))) (node (node (lf 100066162565254) (lf 1035913683316555804) (lf 100066162565254) (lf 100066162565254)) (node (lf 1581121) (lf 1130525561656688652) (lf 1581121) (lf 1581121)) (node (lf 61029808136231) (lf 828743704692031500) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506533) (lf 792724798043455526) (lf 3506533) (lf 3506533))) (node (node (lf 4228112407) (lf 13422510152) (lf 4228112407) (lf 4228112407)) (node (lf 57729259970569) (lf 138001058676774) (lf 57729259970569) (lf 57729259970569)) (node (lf 1007699) (lf 6125012668180596998164) (lf 1007699) (lf 1007699)) (node (lf 12214255627) (lf 7969885260326791331908) (lf 12214255627) (lf 12214255627)))) (node (node (node (lf 11074183301) (lf 139647305891946) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 8265042170506912530496) (lf 26941055131661) (lf 26941055131661)) (node (lf 990910679573217476) (lf 666607518621007880) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3162383) (lf 7305703369191469744150) (lf 3162383) (lf 3162383))) (node (node (lf 7600842271574581133446) (lf 94568469331996) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437260579116744491030) (lf 1144040757645885542) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 105785658228184424664121374) (lf 828759097586614280) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195205) (lf 12348882976) (lf 3195205) (lf 3195205))) (node (node (lf 1269787) (lf 7084387488397454164012) (lf 1269787) (lf 1269787)) (node (lf 6644392003) (lf 137998775877654) (lf 6644392003) (lf 6644392003)) (node (lf 57731273498697) (lf 7231817308207136849932) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359091) (lf 999890383050096678) (lf 3359091) (lf 3359091))) (node (node (lf 87046201075363972919820304) (lf 126458065109076) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 50033081294923) (lf 1130522265135022122) (lf 50033081294923) (lf 50033081294923)) (node (lf 958549) (lf 7231862348601457147924) (lf 958549) (lf 958549)) (node (lf 15301640203) (lf 1071967769371410506) (lf 15301640203) (lf 15301640203)))) (node (node (node (lf 79791760533807327459983364) (lf 12482723864) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103915460010125) (lf 1008916274136842312) (lf 103915460010125) (lf 103915460010125)) (node (lf 5973385289) (lf 693629111553441800) (lf 5973385289) (lf 5973385289)) (node (lf 3162395) (lf 8781559988681230073878) (lf 3162395) (lf 3162395))) (node (node (lf 1812111379) (lf 8486322014807327686684) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 74774642688008) (lf 1531963) (lf 1531963)) (node (lf 123710025212121) (lf 909801896486092808) (lf 123710025212121) (lf 123710025212121)) (node (lf 3375437) (lf 7305658340891777351716) (lf 3375437) (lf 3375437))) (node (node (lf 837756402512576650) (lf 94565114265644) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 97926681115941660810297348) (lf 1130500273828397082) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315742797) (lf 738667311682322444) (lf 7315742797) (lf 7315742797)) (node (lf 3383707) (lf 7305703380186586021930) (lf 3383707) (lf 3383707))) (node (node (lf 1351717) (lf 139653412798566) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 138003205521470) (lf 42336231399437) (lf 42336231399437)) (node (lf 16510550200) (lf 765693307493105684) (lf 16510550200) (lf 16510550200)) (lf 1035930178205564986)))) (node (node (node (node (lf 1138823) (lf 7114162187) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 9371900852629469298742) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966972615) (lf 5460866824533992112136) (lf 14966972615) (lf 14966972615)) (node (lf 69826975227999) (lf 6125012669280108625942) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 81000834017446539126980612) (lf 1144016568389681176) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 116555346772044) (lf 16040468655) (lf 16040468655)) (node (lf 104576584825608357357961290) (lf 6272631650169745866760) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260715) (lf 909828290133966874) (lf 3260715) (lf 3260715))) (node (node (lf 954848892909928580) (lf 85767947386908) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 864795044787617948) (lf 1130534357481406472) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 107598678076773038304034852) (lf 972852293282758664) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3277151) (lf 8191237164420267802660) (lf 3277151) (lf 3277151))) (node (node (lf 990895282651873428) (lf 139650460008506) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1035937878814244998) (lf 138004682096672) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911055) (lf 909804097522712588) (lf 16040911055) (lf 16040911055)) (node (lf 10469212171) (lf 107764488110142) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 1409392645) (lf 139647305891930) (lf 1409392645) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 102260621803578) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 116562394103954) (lf 666607513789169672) (lf 116562394103954) (lf 116562394103954)) (node (lf 3350935) (lf 7231862349700968775702) (lf 3350935) (lf 3350935))) (node (node (lf 1302673) (lf 1008922871206674456) (lf 1302673) (lf 1302673)) (node (lf 12550856883) (lf 123152416637018) (lf 12550856883) (lf 12550856883)) (node (lf 15101304989) (lf 7453232278088559411208) (lf 15101304989) (lf 15101304989)) (node (lf 3211583) (lf 101166210138144) (lf 3211583) (lf 3211583))) (node (node (lf 48929945346069) (lf 105564659515436) (lf 48929945346069) (lf 48929945346069)) (node (lf 175926222913568) (lf 1130488178797658132) (lf 175926222913568) (lf 175926222913568)) (node (lf 108203214782563297027211302) (lf 7453151215494289850380) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3424615) (lf 8191147093527231856678) (lf 3424615) (lf 3424615))) (node (node (lf 14966579355) (lf 13422641224) (lf 14966579355) (lf 14966579355)) (node (lf 12101532535098123517960) (lf 909818392448942118) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 2056439) (lf 693635713455046676) (lf 2056439) (lf 2056439)) (node (lf 12885426187) (lf 972885278631592004) (lf 12885426187) (lf 12885426187)))) (node (node (node (lf 73735) (lf 900805692213133336) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 1026926274868363328) (lf 26941055082509) (lf 26941055082509)) (node (lf 990910679573102740) (lf 6124994647185017716744) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3293455) (lf 891813891356016662) (lf 3293455) (lf 3293455))) (node (node (lf 3288473613) (lf 109961632350236) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503480342) (lf 137999850315814) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123160269275294) (lf 7969786148149640167432) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211591) (lf 107759119400992) (lf 3211591) (lf 3211591))) (node (node (lf 50031738740763) (lf 864785692495446060) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235326147) (lf 1130500273559961622) (lf 15235326147) (lf 15235326147)) (node (lf 61030211084363) (lf 8781343810401557757964) (lf 61030211084363) (lf 61030211084363)) (node (lf 3252619) (lf 7969885243834116915238) (lf 3252619) (lf 3252619))) (node (node (lf 2886000675) (lf 15301640282) (lf 2886000675) (lf 2886000675)) (node (lf 58829979623499) (lf 138000520953904) (lf 58829979623499) (lf 58829979623499)) (node (lf 974951) (lf 738671709728833556) (lf 974951) (lf 974951)) (lf 1106026))) (node (node (node (lf 109960357789828) (lf 14227767320) (lf 109960357789828) (lf 109960357789828)) (node (lf 8707655931444491223180) (lf 954873078205808712) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5973286937) (lf 7969687068957837836296) (lf 5973286937) (lf 5973286937)) (node (lf 3293467) (lf 8781650060673777647638) (lf 3293467) (lf 3293467))) (node (node (lf 10134659219) (lf 837755297698627612) (lf 10134659219) (lf 10134659219)) (node (lf 32439015923739) (lf 747672313188892680) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709958095064) (lf 1071931485487349768) (lf 123709958095064) (lf 123709958095064)) (node (lf 3375445) (lf 747687705076613156) (lf 3375445) (lf 3375445))) (node (node (lf 51129505521691) (lf 109963377180726) (lf 51129505521691) (lf 51129505521691)) (node (lf 117111478853765) (lf 1130512368456482842) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315497005) (lf 7453232280287582666764) (lf 7315497005) (lf 7315497005)) (node (lf 3506559) (lf 7453367404769078444074) (lf 3506559) (lf 3506559))) (node (node (lf 94569074278532) (lf 837769592289312822) (lf 94569074278532) (lf 94569074278532)) (node (lf 100344827939107644646129676) (lf 1130514570298343492) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1040507) (lf 891794094777942036) (lf 1040507) (lf 1040507)) (lf 1144016569262653498))))) (node (node (node (node (node (lf 155655) (lf 1144019866924613639) (lf 155655) (lf 155655)) (node (lf 125355869642884) (lf 8486367065097252634678) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449731147) (lf 108859906392134) (lf 7449731147) (lf 7449731147)) (node (lf 2056379) (lf 7969885233938512265236) (lf 2056379) (lf 2056379))) (node (node (lf 352267) (lf 868376) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 1035937872303833160) (lf 3288719403) (lf 3288719403)) (node (lf 15101272277) (lf 765686706262507528) (lf 15101272277) (lf 15101272277)) (node (lf 3244321) (lf 882790193923620890) (lf 3244321) (lf 3244321))) (node (node (lf 14161207443) (lf 864776896402423836) (lf 14161207443) (lf 14161207443)) (node (lf 1126003273486450858) (lf 74775045586952) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 15504023779) (lf 882780300735184904) (lf 15504023779) (lf 15504023779)) (node (lf 3539285) (lf 765702103586127908) (lf 3539285) (lf 3539285))) (node (node (lf 10478164980977407000588) (lf 125356540198966) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1026930679425286276) (lf 137999715434528) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69826438324327) (lf 765688909446594572) (lf 69826438324327) (lf 69826438324327)) (node (lf 85771235328024) (lf 999892582744703018) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 1335435) (lf 116555346771979) (lf 1335435) (lf 1335435)) (node (lf 7046832167) (lf 1035927976967716918) (lf 7046832167) (lf 7046832167)) (node (lf 1843407) (lf 6124949611188743929864) (lf 1843407) (lf 1843407)) (node (lf 14093884496544902529086) (lf 747680004065984534) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 774704907479523466) (lf 954873077803057176) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 4362477615) (lf 123152416637004) (lf 4362477615) (lf 4362477615)) (node (lf 6510321755) (lf 7305649318299359805448) (lf 6510321755) (lf 6510321755)) (node (lf 3522861) (lf 8191264180520473935898) (lf 3522861) (lf 3522861))) (node (node (lf 1237015) (lf 85769021243420) (lf 1237015) (lf 1237015)) (node (lf 69823350956087) (lf 1130493675819008012) (lf 69823350956087) (lf 69823350956087)) (node (lf 125909249589412) (lf 5534689831825006821388) (lf 125909249589412) (lf 125909249589412)) (node (lf 3490145) (lf 8191327236412815376420) (lf 3490145) (lf 3490145))) (node (node (lf 2214846491) (lf 123158187999296) (lf 2214846491) (lf 2214846491)) (node (lf 57729259987013) (lf 1130512369127571492) (lf 57729259987013) (lf 57729259987013)) (node (lf 1958125) (lf 6124994653782087483412) (lf 1958125) (lf 1958125)) (node (lf 1035913685262712860) (lf 108864000032838) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 9463472261) (lf 1144039659006836836) (lf 9463472261) (lf 9463472261)) (node (lf 6862972516324592599178) (lf 1144016568389943354) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510599237843) (lf 828743704423596040) (lf 121510599237843) (lf 121510599237843)) (node (lf 3227913) (lf 6494001593950499291158) (lf 3227913) (lf 3227913))) (node (node (lf 1695883) (lf 1035951066443415576) (lf 1695883) (lf 1695883)) (node (lf 837769598262853778) (lf 139646433312858) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332690034767) (lf 6494019600652427411464) (lf 53332690034767) (lf 53332690034767)) (node (lf 3375425) (lf 91266444738592) (lf 3375425) (lf 3375425))) (node (node (lf 48930482233365) (lf 123156845821996) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953518256) (lf 1130500273425743892) (lf 12953518256) (lf 12953518256)) (node (lf 135805189808295) (lf 6272568601973985820684) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457387) (lf 909828290939273254) (lf 3457387) (lf 3457387))) (node (node (lf 53328528777233) (lf 15301640268) (lf 53328528777233) (lf 53328528777233)) (node (lf 119310502125705) (lf 1130534359494672422) (lf 119310502125705) (lf 119310502125705)) (node (lf 2056403) (lf 882786895388737556) (lf 2056403) (lf 2056403)) (node (lf 622603) (lf 8191327255104513048646) (lf 622603) (lf 622603)))) (node (node (node (lf 1237127) (lf 1035913683047514136) (lf 1237127) (lf 1237127)) (node (lf 103915460059301) (lf 8486529200181396406336) (lf 103915460059301) (lf 103915460059301)) (node (lf 5570617367) (lf 7231799291609604079624) (lf 5570617367) (lf 5570617367)) (node (lf 3162391) (lf 8191237156723686408214) (lf 3162391) (lf 3162391))) (node (node (lf 11879456909) (lf 125354795368476) (lf 11879456909) (lf 11879456909)) (node (lf 135802102669463) (lf 138003608412254) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843297) (lf 891813890416492552) (lf 1843297) (lf 1843297)) (node (lf 3490121) (lf 111057654333472) (lf 3490121) (lf 3490121))) (node (node (lf 102815008792731) (lf 8265042159511796252716) (lf 102815008792731) (lf 102815008792731)) (node (lf 15235375299) (lf 1130525562327777302) (lf 15235375299) (lf 15235375299)) (node (lf 61030076604459) (lf 891789696731185164) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391869) (lf 909818391173873702) (lf 3391869) (lf 3391869))) (node (node (lf 12013838499) (lf 126458870415456) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385855918090) (lf 1130525564072607792) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023607) (lf 7305658332095684329492) (lf 2023607) (lf 2023607)) (lf 17046790270)))) (node (node (node (node (lf 548899) (lf 1026930675263766600) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 8265042165009354391606) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695947) (lf 999910175803162698) (lf 1695947) (lf 1695947)) (node (lf 2056413) (lf 909808495569223700) (lf 2056413) (lf 2056413))) (node (node (lf 1400971) (lf 954863182198259736) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 1008916274808094792) (lf 4228243499) (lf 4228243499)) (node (lf 52233044189259) (lf 882780298318970888) (lf 52233044189259) (lf 52233044189259)) (node (lf 3260711) (lf 6493992588950267789338) (lf 3260711) (lf 3260711))) (node (node (lf 1220629) (lf 9371810766343270563868) (lf 1220629) (lf 1220629)) (node (lf 1126002723126591642) (lf 1130512367248523272) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15504007331) (lf 8191246156226359771144) (lf 15504007331) (lf 15504007331)) (node (lf 3490135) (lf 7453277329477995986980) (lf 3490135) (lf 3490135))) (node (node (lf 121506572230805) (lf 109963645616186) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630279) (lf 16844832800) (lf 1630279) (lf 1630279)) (node (lf 69826438324271) (lf 891813890684928012) (lf 69826438324271) (lf 69826438324271)) (node (lf 109960223064088) (lf 909823886718648368) (lf 109960223064088) (lf 109960223064088)))) (node (node (node (lf 1597603) (lf 126452897726554) (lf 1597603) (lf 1597603)) (node (lf 7046733833) (lf 864793389076840506) (lf 7046733833) (lf 7046733833)) (node (lf 123159128375440) (lf 7305541231908302716936) (lf 123159128375440) (lf 123159128375440)) (node (lf 140204511772910) (lf 891795194289324054) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 647185) (lf 109958276907032) (lf 647185) (lf 647185)) (node (lf 12953460911) (lf 139646433312844) (lf 12953460911) (lf 12953460911)) (node (lf 6510321749) (lf 738665112659066888) (lf 6510321749) (lf 6510321749)) (node (lf 3359031) (lf 792723697592205344) (lf 3359031) (lf 3359031))) (node (node (lf 819742003734659206) (lf 1008892085552283676) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 96114251527134608856825886) (lf 137998105034764) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 61029942616135) (lf 6124985642184786214924) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391845) (lf 828755801064947750) (lf 3391845) (lf 3391845))) (node (node (lf 2080595991) (lf 139650862661696) (lf 2080595991) (lf 2080595991)) (node (lf 57729259986953) (lf 1130534359360454692) (lf 57729259986953) (lf 57729259986953)) (node (lf 1007735) (lf 8191029990041315360788) (lf 1007735) (lf 1007735)) (node (lf 1008900880973791243) (lf 108858631045182) (lf 1008900880973791243) (lf 1008900880973791243)))) (node (node (node (lf 10000375941) (lf 1144040758518464614) (lf 10000375941) (lf 10000375941)) (node (lf 837765199679471754) (lf 1035930175990972474) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121510599237781) (lf 7453151213295266594824) (lf 121510599237781) (lf 121510599237781)) (node (lf 3244301) (lf 7969741119849947774998) (lf 3244301) (lf 3244301))) (node (node (lf 1433759) (lf 126450951569432) (lf 1433759) (lf 1433759)) (node (lf 34638307581975) (lf 1144037459111002208) (lf 34638307581975) (lf 34638307581975)) (node (lf 8523604059) (lf 7453250292487068925960) (lf 8523604059) (lf 8523604059)) (node (lf 3522881) (lf 108863999754272) (lf 3522881) (lf 3522881))) (node (node (lf 10330573011789929414664) (lf 139649520484396) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 5033730115) (lf 1130525562193559572) (lf 5033730115) (lf 5033730115)) (node (lf 1108012517094375590) (lf 6125012663782550487052) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3309935) (lf 1071957877524906022) (lf 3309935) (lf 3309935))) (node (node (lf 53330676293657) (lf 14227816532) (lf 53330676293657) (lf 53330676293657)) (node (lf 14564270217) (lf 1130512369530224682) (lf 14564270217) (lf 14564270217)) (node (lf 1728691) (lf 999880487445200916) (lf 1728691) (lf 1728691)) (node (lf 1138778) (lf 1071965570348154950) (lf 1138778) (lf 1138778)))) (node (node (node (lf 1677860873) (lf 1008900880973791256) (lf 1677860873) (lf 1677860873)) (node (lf 97318390243469) (lf 1144019866924957760) (lf 97318390243469) (lf 97318390243469)) (node (lf 12618104422856315781142) (lf 8191029983444245594120) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 3326231) (lf 7969903249436533407766) (lf 3326231) (lf 3326231))) (node (node (lf 1450129) (lf 6863008536317934354460) (lf 1450129) (lf 1450129)) (node (lf 1107986125593821334) (lf 675614719150833672) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12986944728738600517664) (lf 101164197412872) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3260747) (lf 122052770775072) (lf 3260747) (lf 3260747))) (node (node (lf 711654513434574986) (lf 94565114150956) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55531042054213) (lf 1130493676758532122) (lf 55531042054213) (lf 55531042054213)) (node (lf 109412288167125515646877738) (lf 6493992581253686394892) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3506557) (lf 999890383721447462) (lf 3506557) (lf 3506557))) (node (node (lf 15235080355) (lf 15301689444) (lf 15235080355) (lf 15235080355)) (node (lf 13624688778) (lf 138001863180350) (lf 13624688778) (lf 13624688778)) (node (lf 16577667257) (lf 8781397857995132813332) (lf 16577667257) (lf 16577667257)) (lf 102263910252602)))) (node (node (node (node (lf 1204357) (lf 123151745384459) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 954863182601158710) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198023) (lf 138003608305758) (lf 13893198023) (lf 13893198023)) (node (lf 1810621) (lf 999880488116797460) (lf 1810621) (lf 1810621))) (node (node (lf 42334217805837) (lf 900822184887795736) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449600047) (lf 1144024264971468872) (lf 7449600047) (lf 7449600047)) (node (lf 52232909905947) (lf 999873890375434248) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162411) (lf 7453250302382673575962) (lf 3162411) (lf 3162411))) (node (node (lf 117108525670547) (lf 8265042150715703230492) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559213) (lf 1130522262853320712) (lf 12953559213) (lf 12953559213)) (node (lf 107598678076773038304280644) (lf 909801898499457032) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473755) (lf 101166076117028) (lf 3473755) (lf 3473755))) (node (node (lf 121506572181645) (lf 123157785346106) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217785703672605851654) (lf 122053643190304) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503584176538181550126) (lf 891789699013197836) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 116553869885451) (lf 909823888732012592) (lf 116553869885451) (lf 116553869885451)))) (node (node (node (lf 1409359877) (lf 9329000538) (lf 1409359877) (lf 1409359877)) (node (lf 58827026571307) (lf 900822186095870010) (lf 58827026571307) (lf 58827026571307)) (node (lf 745555) (lf 630578721601978376) (lf 745555) (lf 745555)) (node (lf 3227907) (lf 82470351667222) (lf 3227907) (lf 3227907))) (node (node (lf 81605370723245044590002182) (lf 126450682920984) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 864788446912544912) (lf 1144030862041235540) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6241820701) (lf 828753600028393480) (lf 6241820701) (lf 6241820701)) (node (lf 3440955) (lf 999889283538255904) (lf 3440955) (lf 3440955))) (node (node (lf 819742003734659206) (lf 9371981903129110954012) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356162593) (lf 137998105378828) (lf 35738356162593) (lf 35738356162593)) (node (lf 108203214782563847118798918) (lf 666609714825691148) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3539301) (lf 7305703377987562766374) (lf 3539301) (lf 3539301))) (node (node (lf 6375596055) (lf 123158724870216) (lf 6375596055) (lf 6375596055)) (node (lf 57730333745161) (lf 137999849865254) (lf 57730333745161) (lf 57730333745161)) (node (lf 811091) (lf 7231817312605183361044) (lf 811091) (lf 811091)) (node (lf 12214951990) (lf 891820485338775620) (lf 12214951990) (lf 12214951990)))) (node (node (node (lf 13221666949) (lf 10469212184) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416811) (lf 1026926274868248640) (lf 59926672416811) (lf 59926672416811)) (node (lf 990910679573217428) (lf 5682272789415183171592) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3211535) (lf 7453277321781414592534) (lf 3211535) (lf 3211535))) (node (node (lf 1187857) (lf 100066027552796) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578662) (lf 137997837049864) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 140202833862863) (lf 792708305369038856) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227973) (lf 111055640969248) (lf 3227973) (lf 3227973))) (node (node (lf 32437539397651) (lf 7379535393577343860780) (lf 32437539397651) (lf 32437539397651)) (node (lf 13356277955) (lf 1130493676490096662) (lf 13356277955) (lf 13356277955)) (node (lf 7047274597) (lf 7305604284502109274124) (lf 7047274597) (lf 7047274597)) (node (lf 3424627) (lf 91266444935206) (lf 3424627) (lf 3424627))) (node (node (lf 87046201075363972919787536) (lf 14227947604) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 58829174317131) (lf 1130525563669954602) (lf 58829174317131) (lf 58829174317131)) (node (lf 8523800679) (lf 7305649324896429572116) (lf 8523800679) (lf 8523800679)) (node (lf 15301959780) (lf 999917871512141912) (lf 15301959780) (lf 15301959780)))) (node (node (node (lf 79174032212100) (lf 12885426200) (lf 79174032212100) (lf 79174032212100)) (node (lf 130303739076749) (lf 1035937872303718472) (lf 130303739076749) (lf 130303739076749)) (node (lf 5973385241) (lf 6125012661583527231496) (lf 5973385241) (lf 5973385241)) (node (lf 3195163) (lf 8191327228716233981974) (lf 3195163) (lf 3195163))) (node (node (lf 1812127763) (lf 819740901202378780) (lf 1812127763) (lf 1812127763)) (node (lf 34638576115755) (lf 137997836353544) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101321437) (lf 972852292208803848) (lf 15101321437) (lf 15101321437)) (node (lf 3440973) (lf 7453232293481722200100) (lf 3440973) (lf 3440973))) (node (node (lf 1286173) (lf 1026915280154820652) (lf 1286173) (lf 1286173)) (node (lf 125907571876035) (lf 138001058578458) (lf 125907571876035) (lf 125907571876035)) (node (lf 7315742765) (lf 6494001588452941152268) (lf 7315742765) (lf 7315742765)) (node (lf 3408255) (lf 7453277332776530870314) (lf 3408255) (lf 3408255))) (node (node (lf 6778363941) (lf 17046683754) (lf 6778363941) (lf 6778363941)) (node (lf 51132458688525) (lf 138003608223806) (lf 51132458688525) (lf 51132458688525)) (node (lf 16510550200) (lf 7453277320681902964756) (lf 16510550200) (lf 16510550200)) (lf 102261695397895)))) (node (node (node (node (lf 1204359) (lf 139646433067019) (lf 1204359) (lf 1204359)) (node (lf 3288653861) (lf 1035927976699183158) (lf 3288653861) (lf 3288653861)) (node (lf 16040714439) (lf 5534653800828964536328) (lf 16040714439) (lf 16040714439)) (node (lf 69826975227967) (lf 693636810148102166) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 95118293049477) (lf 1035933474257109016) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745452199) (lf 1144030862041055308) (lf 11745452199) (lf 11745452199)) (node (lf 104576584825608357357961242) (lf 6493992579054663139336) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3309867) (lf 909811792090742810) (lf 3309867) (lf 3309867))) (node (node (lf 116558702747794) (lf 1008892084881031196) (lf 116558702747794) (lf 116558702747794)) (node (lf 35738356244535) (lf 1130484879725854732) (lf 35738356244535) (lf 35738356244535)) (node (lf 125909316706469) (lf 8781623031379431981064) (lf 125909316706469) (lf 125909316706469)) (node (lf 3318163) (lf 882795693897973796) (lf 3318163) (lf 3318163))) (node (node (lf 990895282651873420) (lf 109964048269376) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1035941177416278150) (lf 1130494776941264932) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16040911023) (lf 8781559983183671934988) (lf 16040911023) (lf 16040911023)) (node (lf 10470121500) (lf 108863999754302) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 2483134469) (lf 1026943867054456843) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 102261695545402) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933972254741) (lf 6051198663690790535176) (lf 48933972254741) (lf 48933972254741)) (node (lf 3449251) (lf 7453223278585886048278) (lf 3449251) (lf 3449251))) (node (node (lf 1433745) (lf 116555346771992) (lf 1433745) (lf 1433745)) (node (lf 12282388643) (lf 1144037459110920282) (lf 12282388643) (lf 12282388643)) (node (lf 14832803997) (lf 7969741112153366380552) (lf 14832803997) (lf 14832803997)) (node (lf 3244351) (lf 891803990382395424) (lf 3244351) (lf 3244351))) (node (node (lf 18143619768329) (lf 109962706092076) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115557171377) (lf 81372115107860) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143526567) (lf 7969660049559096819724) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457383) (lf 792724800862027814) (lf 3457383) (lf 3457383))) (node (node (lf 14966579351) (lf 139651399532616) (lf 14966579351) (lf 14966579351)) (node (lf 13490512069) (lf 1130514568285077542) (lf 13490512069) (lf 13490512069)) (node (lf 2023651) (lf 738671705165398036) (lf 2023651) (lf 2023651)) (node (lf 12886040640) (lf 999906876395864132) (lf 12886040640) (lf 12886040640)))) (node (node (node (lf 188423) (lf 85767007469592) (lf 188423) (lf 188423)) (node (lf 11068532859376786292772) (lf 1144019866924826688) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6376071239) (lf 6272568599774962565128) (lf 6376071239) (lf 6376071239)) (node (lf 3326223) (lf 999900282413105174) (lf 3326223) (lf 3326223))) (node (node (lf 2214731785) (lf 10469605404) (lf 2214731785) (lf 2214731785)) (node (lf 101717107957927) (lf 138000118751274) (lf 101717107957927) (lf 101717107957927)) (node (lf 139653010940062) (lf 8191147077034557440008) (lf 139653010940062) (lf 139653010940062)) (node (lf 3227975) (lf 999907975236206624) (lf 3227975) (lf 3227975))) (node (node (lf 85231410240267290920763402) (lf 8486367059599694495788) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13624729795) (lf 137998776123414) (lf 13624729795) (lf 13624729795)) (node (lf 61030211084331) (lf 738667307118886924) (lf 61030211084331) (lf 61030211084331)) (node (lf 3449251) (lf 8191246172719034187814) (lf 3449251) (lf 3449251))) (node (node (lf 3422904355) (lf 15435874394) (lf 3422904355) (lf 3422904355)) (node (lf 58829979639883) (lf 1130512369932877872) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986798647) (lf 6272640663966070390804) (lf 7986798647) (lf 7986798647)) (lf 868363))) (node (node (node (lf 109960827576454) (lf 737304) (lf 109960827576454) (lf 109960827576454)) (node (lf 8707709976289488486540) (lf 8265096218100487585864) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53332287332425) (lf 8191047997842755108872) (lf 53332287332425) (lf 53332287332425)) (node (lf 3375389) (lf 738675003700281370) (lf 3375389) (lf 3375389))) (node (node (lf 10403094675) (lf 837755298638151708) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909034) (lf 1130494775062216712) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1859683) (lf 7305793433487435923464) (lf 1859683) (lf 1859683)) (node (lf 3391829) (lf 8781397866791225835556) (lf 3391829) (lf 3391829))) (node (node (lf 15944730714125) (lf 12214435894) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907571875973) (lf 1130514567479771162) (lf 125907571875973) (lf 125907571875973)) (node (lf 1941733) (lf 747674510937079820) (lf 1941733) (lf 1941733)) (node (lf 3539327) (lf 882798992432857130) (lf 3539327) (lf 3539327))) (node (node (lf 125355869642914) (lf 8486340043499488362550) (lf 125355869642914) (lf 125355869642914)) (node (lf 12249124504285601103884) (lf 1130525565414785092) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1007723) (lf 909808493555859476) (lf 1007723) (lf 1007723)) (lf 105559156588555))))))
set_option maxRecDepth 524288 in
private def p31577 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dde5bb86050c0e266c4fb89ad06462de25bbc30105e22dda8aec1eb053e093a8adc88713ae456608888eaa2af139c26d46398d3e004438f8638a2ab09bc052514585360852180c301228a18144c4832b13ed454e00b804722a3068c0b9514f8e9a196a5cacb9516aa052c5784b958286050457b4b6596ca2e5409f8b16a29b02f406490c2a297019c8a4c0fd0265451e14d906e86030c048a2c607133544fe308860f019e02f489f82b686030c044c45143811a181c0ba81710c22183c015801701fe07f489fc26f03451c4e3b48712860344fc2fd914120a20c043bb5141899e2782180c7690d6a0c0289fc60513ed44f685f869aa27716142d651398cba02da89bcb79040e2d7a7fdc41309c91c3e38787290ef91bfe3b486fe94570fc45f94a09849e2f2a4bcc3350c0e282489b8ffa92c3181c515495b8c0a181c4ad897906462582515ca3314131814504831f065629ba504c60514560c8c5045137864e2802314c5d9099618a289acbf3080e2fea899c08d0c0e0934125802b019e4192103c1bb040d062e0468607031544c60468607006a00dc5978b49031703fc0c5817286030aec1958300a25f04fc09d8b408cc319843b18644a25b2dcc2b38b7ea247012c8914ff59fea2bca895c41501a944a61188bc4a20710242029102a24f08ac5cf50e181ca438283ac0bd018641d259ed127167a2c7c0bc8b22967b06040bd8b3ca24f2d045b6817f164944960718b24a24701940768076a243018432d868f016e1644107511f847e447605b90990d311a5e3b08696a23701940769119878a01fa88bcbd3203a2f3a88ac1dd0a6a083a889c75d0d1944465ad8b451602443e09d812aa21b087c1128af8a2171a1c884c75d0c8d441e0338134a20b101c2059103977e40745dc51018c0a11ac2728bc28d671dd435950ff8a6214d460450fd81220fb287dc0e301c22bda87cc08b014943de30685aca1eb2efc29a8c02a1e71d8c32650f196e22dfc29a901d16f93fae2dd860b1fd61d52877c6410c51421628c85bb210a1cb2876c0e921d7014405050e98ec61a6203cc3c500f1439e20e90d0a1cb069c0bd80b70136438e32a87610c95438604580470141437e033807903431844307804700920682869c40f21a54376203840b180518f637180b70c7a197a86dc659016d43663ae86dea1af01840318bb8a1ab076412750d381160fb2868c60509c9433e015824ea19b101c20590cb97ca40745ef50c98ace0d4424c83e8840f023410350c7a03a3012862c6690255430e0248076a18342f405b50bba17602da85fc75d0cd142f6334875d0cb142ee32d900f02551ab605b865d055618ee31d86aca173159c5b150b7810a021c5b950b583c642ce02881fca1631d843335079816e41e432150af87da2e4a856c74d0cf542ae04580e9014942a630381eb049d429e19a81d0a14b022c05150a3835e04aa850c7630ced427e141909d83ca093a36dc7610db5426e33b90998ec6195a84bc68303a542563039093811a05c283bd07702f6022c59c5091817a0ada847c0e500ed423633387610c85422e0e890898226421e34287630cc142163ba8754a00f024480350838c761a4283dc49920f5420602380768e871ddc3b48742a0f70fb460a42078c0e41ea0ffc1ff0032081a1e6c3cd00f941fe046907aa0fb139460c507b820605d283cc7610ca941de0bb817902f62d4459c9075809e0282839c409080a41c6605901d182941be0f1821480fb019403e506d88a20482835c06b06ae0e72834c01b005e07f2833c04d1fe11dce31386418ee619043b2c7650c1541963039063811a05d2830c41d09c9417e2cd862e83df07b40f785d0a0bb12242f8505b89660714277418382b6060a82cc5dd072611b282bc0d309c517d62f382f10be9415682684eea0a7402c01850518bb618a2363c6c70d5f1dd4357504f89da413637f87690e45412e2fe86288c7f18fc36542d982520b623abc7570b751c063af87008e231c443ba867ea09318142f1862e9c97387472582fb1c89411e37e90458eea1c42821c6150689410631f86b105b140fe23686fd0e131dd4384503d8c0e0c2418582c3049140ee15a82af01a91446015802d0a2140e60f982a1049140de2f0847b206b04a4237503386321862818c29f049140be2df902d890e17c2815c5230c261152814c5db064e0b5a813c5d508ea10cc2205025802e00b41c2502383ce079480c502180ca407e0758076a03b024420b835f07e1406e08d802b04050c36303831306194066303830ca02f02f406084dc8d7710740df84dc8d530a2c155832f0d521d8435d50158c0a404e18b8618a02301ac1cc500f8e9a19aa806c60b0e621d7c3b5500b83ce07a42e8500980d6105c1cc500788320fc2802c5e309b5400e1e780788bef17942fb500180ca01da7ffc48b0bf13ff62f185f49ff718143038a529ff30194075807a9fef13dc30c4ff5962a126458c44df81220d641f5439b882201ac1df83570735136e26f80d109b53fce0328411078a0e6a7f8c06501da0f2c03c43eb881e0faa7f7c411078a0e627f6c4ab0c020f742ba849d0c161c447f5c7750ec93fa6150824a8e5f1da43974fe78c0212ac1ee84a29fcb1dd43b94fe3821605ba7f0c439087600c27efc60305760c7c17f4fdd83d60a7c10e4fdb894e180426284370939) (ReplayFast.packedGroup 6 0x26459a51d7a31206f45eb808704162e6409f80d10186181c8ea8c11203a0fc4602802d06b2102c0b98bff183205dc01d83a921a62cd42d4918304aa2f9a8eac0d1019e18142018407180a30648d8c5450b490c9619281bd059208245e191b1175608bc60b506f8ace3042192c20b0412069406880cf01860174303906f23222edc5c4813f2206474c8e78bb12266093c128802b005e07940b983f1173e05dc5df8089064a1d8c32680991652465c1158bb2864b195c34280b7064a07428e7c20902aa1a2c8e78bbf0ace2f1c5e282310b522eca8e9c035006e2ca40c58b42a3a3017401d83b500e9473e104820b203a11ac5dc51b9880a103420490730b4a15141f68c02a3570a5c5ed517b8ace45ea837c2c90416033c06491ab237241bc5d4901d08d62e9a8dcd1ab0592034406780c90186085401783f1045e304a8d5d1890592055434591ab0ace46c48d9cba1045e2f628d8c0cf019241ba8d5c2c90416033c06482150436078c2359177175e08bc60d51778a8a2e9c1178c08975b08ac1188baca14f0ea41cb43db8a5a085a105c20704162d741188b688417081c0de8b6723622d7c1048b5923122d6c1478b5501be069402e8087016e197438f874f019e03241058b5703c6085c29691770c46165a105c207045e2da2104c1550d1606f410381a501a2033c061805d0b9216f4302860704120bbc10591ab16aa2d7c5b380df052646c48dc91b3214e02dc59086550cae196401a87610ec61d7432586350d1a08845ab918716b607741ed820f02e614b40bb85a501322dac11d8623140546e610391ab044a2d728d5c06d237246ac8e6c0df21f62e328d5d1b90416081c2e485bd04120bbc0aa868b037a069406880cf00ba08941108bdd17ce2e345d191ab0e9a19ac34491c5239246ba8e5c40d20e546e61148bf92372033c11082292376082c10385c90b7a082417781550d1606f40d280d100ba470c8d5874d239206f45cd91c5182d4726302860714460c8c4fe51c7972640745c851c58d1219ac0d280c300ba181c09f812b01e213140b9817703a546e61108229237646e48e1cbad230e2f628e0c65b237f1d3436051bd9716461c5c351bb81be2e6a8dcc20b02aa1a2c0de81a501a2033c02e91ab0e9a19ac3448b9b235f0694061805d0c0e04fc09581d101e246ba105c20b059e46de1148bf88417081c1058225227d082e10381bd16ce46c45af829316aa037c0aa868b034a034406780c300ba181c8d980b70caa1d8432590a7164200d41059171167603fc0b98177013209441f6913316c62d6c2b391768417081c8538b21006a06f45b391b116be0a4c5aa80df034a017406791b3016e195c3b186350caa1d84341864b02aa1a2c05e80c30c0e082c1ed817302ee074404c91b5866a094415b43db840e2d5406880c3005a03c407f83f100222cec5b183db0302026a853c207037a2d9c8d88b5f05262d5406f81a500ba033c8d980b70caa1d84341818b167605141108b57214e43aa8d9c08701062d6c8cb8b20a36310142048b63203a2d828d7c17702e544fe5ee82cf16b9429e0bb8207034a2d5c5aa90a7227d46b60d280bd019e18443068281170e429c15b51ab851a077404386050cb61a3c05b820f0a5a16242d29073183146a607b81af010e0bec167815f22fe42fc33c51a792f228ca84cc011016e426431a51a58e3e1a7a5d1c60717462f2484ec08f2139468e07e91a0a33f467c5c2518783ca461a099c0670265468603381bf0261467e17d8bdaa33b0fc45f246c38362021436146d78eba1b5a8cdc1e504fd466614c8bb08dc71b1437151978116181c132824a8d870cb40af86c30e3e19f2871d0e3016d46560f281fca327195c05b509b85f602dc84d815ea323037c5c4518f81ea03cc5b8820716b146365e4918b85f62f728c4c08f2151461e303808f04c609328b8c13b22e12e5615185ac96cb2e545b2518585f6057a8c1c05d01b2026403a9181a212193a8bfc0f7025545f617d823ca2f3129c21b84c5093d45be2628acaa28f01a48a3515d810e08f2897d14f016d16762ce85c50b7a44ba0b8c08d0c22183c303829b056e02f4073817120ca03fc0d1515185520cf234ac08d0c22183c303801700aa01448a8463f8c7e1a52897c4110a9142be1918338a153181c8ae468b80ba2ddc103808d06020b242e485bd0c0a181c8b78335225e033c06881a5037a0bbc854888700de45e45638853215e051409f8b3b226e2d9c5ad80ff051e05cc19881770d861c7c32e868b016e131c0ea50af80ba02345c78b9917160a3c19886c30e3e197405b8405215d45e63088345037a45e45c78b990c4645ee2d48b9ca2f3081c3088345037a04fc89b8b670c4645de2d48b6aa25f2ddc89788868d6b1da435a517580ba037c0d481d1025642fc34351738e9a1a72897d06501fe081c8978b3b22e305145aa516f96ee0c04443806d040e023430885c90b8a16f43068607172a2d948b79173028a04fc59d917116b945ce103806d172a2d9404686110b9217142de860d0c0e2e345aa813b168245c60c580ff05de05d414d80bd21520adc14081e300aa080c09084510a4545be1188b9b027e2da28b6c0650092407a8b5c2b103f945a61148b82a2cf01ac208916586ae0e628b1c69f0e3e194a8b0cb6f22bf039c13782b6a1d7022c073826f21d5)) (q (ReplayFast.packedGroup 6 0x82c5c44b438c0a181c8e4831f064e291a502c6050c0e281452f832b145d1a3e1ab84510709199e112822917d1162602a811a8417082c09f80df0412069402e868f168608942c48b7917ba03dc8bf91750cce05dc0bd876117ea2cbc321807521d600e45d24589834a1a3c5a1820b027e033c061805d0c22181c1498221045245a4125918f01ee45fc8ba866902ee05ec3ae85890d7e0d1419682fb165643ac5d0518f84122e0a8b4cb430d1e18442c4916185620d125a1c68f024e08240e0820b027e0694067805d16e22edc07b917f22c245d43348b2902ee05e43ae8b430d7e41d48b48bb1051e455617d832c8d1f049c10481c1041604fc06f80cf0c0e1a3c5b88bb722c22ca48c7817702f22d0c83a916917620bec8c89155112946461048b71176e2ec417d86110c0e0d144c65169a32e09a48b4518fa2c22ca41048b71027e037c0d280cf0186181c5a082fb1762093c8cb81e522d3449c5d9516184122dc4042820b027e037c0d280cf0186181c0bd81d116821a2417d874d176219441258251006a02628aac1a5019e465c5d882fb168205e45a182b120e92d0607b80852262057a347c209027e037c0d280d1019e032402e86110c1e0b3c5bc8a09010a03dc3478177033a067c5a081d1009e0d143438689232e1d743a68bcb0c6e191c32d828d016e455403a801107460e441a5839917e1455605e80c3007245545d2468f859e4582105c33504161a3c1678b4122c32fd41048127038204fc302916909b6139c8b05169817a030c019803501462cba8b0c20916f2037c0d2805d00ea191c3ae868722d2074a504c0cf0186181c0ec81dd14112fd60938209038218141d1916117de0ecc5fa918b89f2136a8b0c209024e45840e0517b83a6139c2175169817a030c8b2c17902f62d241538b2ea2c30344064860509b613e45fa846322ca2fc25a0c2090c0a0b3c09381c1027e037c0d280d1019205dc8b081d30d0e1d743238b410746136c27c8bf508c60ecc5f8916517dd45861048605024e455c0e04b418c22183c104819f02ee0b3c5bc8127027e037c02e8075007208945a0913ea263181433b87630d0a44168ab81d28d1f181c302820b027e2edc18f832711390a9e02780a284170cd409f80df024e08240d2805d041616245b8808522fe199c33587610e9a192c32d868f016e0a9c5cf822f17890a9e1048b71010a0cd406f80bd019e0a9c5d990eb056e2ca412890c1806a44c2347c0d1019e17242e285bd0c0a44145e385a505de2edc8e4897907be2efc80e854e8b1308248b481a5044a04fc06f805d010a45fc335874d0cb61a3c2c48221218116262c49160a2e314b42d25161844208a48e1513182f60262862cbdb230e2eba2c4c05d027e06948bf866b0e9a1a74347865b010a037c06880bd019e18140ee828d016e083c29682b70b4a094411f823d0b120bec5fd50c1834a034406786051746077414680b7041e433429683258b4a2faa105c33504121844307819f04160c9404286110c1e08240cf805d027e0694192917f04420894334875d0cf203dc0bb80cf02be2d048c58ba29683033c8cb915f174246a45d243258412033c112822122c22dd211bc0d101860fb2105c20902ee04fc06f8127034a0344061805d16e2021407b917f0cd619a43a6875d0cb619e40af816104160fb45df420b810a06942e485bd05de2edc4bc832107be02da104c1a501a2033c06185c90b7a181c10381bd0412082c192823705de46445db8bc31712474c8e78bb12266093c128802b005e05cc1f88177177e02245a0833723922ecc8e291970e9a2ca43288098968304fc8e9919103a245d4344918f0e9a2d0c328818b01322ca211bc0d1019e030c302918923ae1a548dc82368d2b021c04180890c9b2cac8698bd2846f4624192820b034a017411b8bcb1716037c09f8695016e1964326875d0002431234ad189052e0a2c5ed85a9179119361059189171604fc06f8bcb23ae0c940d280bd019e030c02e86070caa19643b0875d0c961a0c334812b235e03c419a833702e62f240bb82b723b2094404c42378416081c0d280c300ba181c326823722e204fc5c791ad16820a3c01a80ff016e05cc32a81770ec2192c04c825104b21a545c342378c9a0c9410581a500ba08dc000913102560a3c86042378c9a475c192820b034a033c06480c300ba181c11b8173005603c4095866b0e9a196c05b828f0522085c5fd854508d62fc2326c06d01be43ec06c917b171908de0368237239a08dc8ed817723ae0c940aa868b034a017405b86550cb647643b0874d0c9a1a0c360825504762e345ee81d309960cca8edc28f050e2f7211bc17723ae069402e823722f6476405b828f052216a45fd51d9864a082c0d2805d0c0a195432c865b0ec21d743a686830cd204ac07991ad238a074c26588c4a35b2c940c58b40a2f7055434580df164a434c8bd8b92846f05dc8c481550d16069402e809301b21934128823704b202dc32a87610d0646b434ac1e30d2a07f2326c0d923ae082c0d280d10192017404c91830c9a0e8c3b18657016e11ac147829117e22fec2a2839ea3af4624192820b037a069405e80cf018601743038bf717322f5c06f813f010e0a3c8eb80b70caa19643b0875d0c961a0c33491af02560cd419b80f1000203cc5f38173169e0adc0bb818b04a2) (ReplayFast.packedGroup 6 0x195c3b1869905f6478c11e825123c1478e5cd817d071e033c06481d90b8a16f42a48216a3c32e6c11b91d705f608240be9189216e46740d2805d235602dc32d874d0d820e3c19280bd019e03242e285bd0a92086c15b82c9066a0cb28dac05d016e196c3a686c10cb21d7436f86570ec61a641d4834d072e14b410b821b03b20b2411e91b50659477e19a82b6a3bb18143038a47093247662358b62a3af05f48c48209239f1a2c8e6d12d170947262b383e8a38f0be47f54b41841205f48c48b73034a01745a051c582fa46245c5820916e6069402e86110c1e2cac0cf817b23862f5c5a0c1bf16b604fc8bf8b41063e07428e1c6050c46126449451ab851e46aa1edc6590eba1b7c1a5802f00ba0ea41ed8396a3630b2410a519d97360e3c0be918904120694205840921ba2e145ed8c1921a62fec0df8b3905f62e745b5817b17d304fc5a04b9b8b520c965cd8bdd02fa2e6c06880cf01860c948668beb07c22f7c20183ed17c90c960be918917362f24147820916ea0bec57090b7034a0344067805d0bf6181430380b70cae1d8c33b86990dd60c945ef901d17ca003c1f08beb0ace294c522824304820f9430f849309362eb60f081df0afa3faa1f0c6052361003e14782fb001a003c0b283e104850c96104817d231242dc5cd8bc9051e069402e80b70cb21d7436f80d101862fa41d78325072e0d2c1a8919c864b034406786050a5a14bc1924b9b975a08c45cd51bd85a60b347f551bba03a304212bc2571fd528ae0be91891796082485b80d10186017401c81db002208fc1a5856714552eb63068bad0b59437686e8c0b08063052863cbf7037e2d7a85ac655016d2eb686391bb04aa09440be8231175a42d459b51bb82fa45a68c49168a18f05f48c490c722d308c45ec50c78c1a05f43089189218e09fc86980d1019e18142d28545041242dc0d2805d050e429c8b4833716fa2dfc20186aca2d30a1c306817d0c224624863827f21a6082485b81a500ba181c1a290a7066e0bec3568a2f14660f7c894c2311825431e0be9189041218443038345214e08c45c1907b17b1429e1188bf8a0f70cdc17d89549757476c1458bca82fb2eac0be9073a2522eca0bec5a902f92ffe07085a917192eae0be8225045216a45f44b27880a10245f982d1a03a2fc20bec17d0417082c14a8297176d082e5e3829317f505f68b4820b019e030c303817d178e2e745fd8c1905a22f6c12781e504422eba168c209170a02140d2805d20e602dc32b87630d3219dc06880bd01860bec0ee823d04a241dc83d816282fb45a4105820902fa2f0c5fb8b8105a22f5c17d8b27080e102c5d1d0c718212c9e1688bd703ba08245c08085034a0344061805d016e195c32c87630eba1a6436f82430ace304480e83f1180a0d2c1ac8535214e2ffa168c0cf0186181c12781e504422eaa0bed169034a01743088605081a2c9c1a2817d2376021405b86590eba1b7c1688ba317122edc5df8bb30c4646f25d1c0cf044a08845d151bd866e126452f51bb841246420becb27041205f48c8cb71044a2dd2593c40d22d208240d280d101860174593868b16e2464485b8b73225a02dc2b3901d07e219648788b7d06960d643ae8b7b0dbe429a8c8c2092183461c1108b6e964f05f45938b89044246f2593c40d22d2069402e8085016e19643ae86df02fa0b4432d874d0e3a19543b0864b0412033c0618607232246ec8e18623164e12645e9824b232e09448608b32a387021406780c30c0e2f2c125919704a243045974b27834a034406485c50b7a13542758b27179e2f541e191c18a960e7a593c209019e18443078605232e461c0cf892902f6088459351bb8c22183c3028bb7177e2ec43118499232e067c594817b125146462069169034a017404280b70cb21d7436f817d05a2196c3a6871d0cae1d8c37585c50b7a17ec3028607071e154c8c88add176e2efc311849906a20fa452384d5158a14142ae82f908d211942748feaa32310340d2805d010a02dc32a87610c96033c06186070a6a2f341259197230e094411090c1164d2f363028bcb17a6188c24c8ac485a3034406780c300ba181c1e983f1005e0d2c1ac824f179a2ec4168911682fb10348b481a500ba021405b865b0e9a1b0432b87630dd61a6433b80d101860fb40be42d18a6a429a0bec085081a06942fd86050c0e44841688bb714122b8c5f984990ace291411f8ac707ce0fa417e861d02f90b462fd86050c0e188c17d8a470666294c24c8497092215942af8bbf15ca0b2e16882cb1fd544863039121171d45d62b38a44a2d3082c10480cf0c0e037c07080d916da2e3c5cc8b9d171a2c948cb90d3171644865c982fb0ace1264522417d8afa00341a983551fd605f40b0420b841606fc5ac822916d1082e2e485bd024e082c8b4917523220bbc89051b9841207028d7c4070816471a8d6d1c1016d45c6128824aa24308241148b830452088411282cf0526069406880cf00ba18143038085171a46ec8de81dd05f6280c19686bf0d821d743a6868d2242083c8b88b9ca323082c5c7518b8ace2f2a8bac20b171e0cd48b4820b041245d45b6918b0452305a8c5c085059e0a4c09381a5017a033c02e806d23162d948bf866b0e9a1a741128221171a46f415b81dd05f6463e128823ca31718148c55175824e082426181c0a2d3))) (q (q (ReplayFast.packedGroup 6 0x29141ec8a3e807302d406f80d9164a434c5c9817d23122e2c0ab8b9d0ace03845c680ad041242dc5c7912105f62e640df8b5501ee00e45c381e304de42ca01cc05d0072076c31c824282af02d406f8bfe816b05f410480d1019e055c05a8b7d203a0f848eb40b5816a055c104817d231242dc0d280d1019e01743028607169e06fc83a8b9b054e13a480e8b31168219dc3b18657016e432489a82fb148e29145f4858d17392d060b0816301ee0bec5af4b31819e03440be815720ea08248c490b7034a01745988b41016d0a9e5cd80b502ae0344302860702ee2eb41538325203a44d417d8a47148a16348388a3d87ae28f2192d0fd21b90a9e0bb8bad1736033c068817d02ae2d3c83a81bf016a0c941049189216e069405e805d016e195432b87610ec6190c33b86990dd641dc153901d226203dc0b282fb171e2fcc5fa813f2392001403a513196be2d8c00791c8854f2fc417d82a6975b2e6c06780d102fa055c83a9189166245da5a7c17d169e033c068815720e92d3e5cd817d064a055c5a780b50412462485b81a500ba02dc32d874d0e3a195c3b186eb0d3219dc85b81a501a202f45d6816302c200345ea82fb17e22fec80e91c917e52f5632d874d0e3a2f2c5e78b8b17ae2f6c31184d509ce13ac5ea9105878610ba5d6c1a5017a030c0bb8bad20ee44148b28b8ea20b181430382fb054e291c522901d2173188c8375077973a2fec83b82fb04a20594005823c975b18145e58b8b17ae2f6c31184d5038a231232fc65f016d2d2e25682fb0bf6181430385670932126c0078a530482090c1f28ae70c3e2eb2515cb6709322d8a323cc19093241c205ac15702fa069406880cf145606fc05a9075169642e4274901d07c244d417d90c917d2191a864cb6b080e2d8a274c1bf02ae08240be9189216e06945c88b6109d204fc89850b9a3122f3c1f08b30a0eb41d4147829117e20f845fd5075a3122f2c5e783e123552d2e05a8a2b037e055c104817d231242dc0d280d1019e017405b86570ec619dc34c84e9203a0f845a08b4b02be002c07b824321722daa5a5ca2b016a2d0432a87610d06130c0d2860505f644125a0c6590eba19a432a87610d0605f48c48bcb16822e2a274cb61179e2fc407b9184816b28ac0df84e9173602d4323d1af173902d60be918902ae2cc405a815902b605dc1928209216e0344064805d02f205ec5a5840721fa2d8c5a68b33180604fc87590751752094401c81db047a1a6c3ae86370c8e004403a834b07460e625a5c15b0c0e41c41ef83d5147d2cee3ae86369663445c2038bda89d305f48c490c909d22c868d591e289d328ac864815b02ee055c192820902fa462485b81a5017a030c02e80b70caa195c32c87610ec61d7432186830cee1a64375866922ee0a9c80e84e9173a2e3c5c9800f0ace0f94120809704a2029c59244e9895a056c0bb81bf02ae0c94104817d231242dc0d2805d0bf618140bc817b09d204fc8bf84370592136c27381d716422cc42af85650ace2fcc57291bc966304fc104817d231242dc02e824312f2000c5fa807496430b242fd8ae917f641c44bc85690ac246f2274cb3b164243ac27442a782ee2e440bc817b16962cc48759075054e2e9a8bbc20902fa462485b81a500ba02dc32c875d0cd219543b0868302ae0c945e5911717b6471487591b2a19305dc0ab832502fa034406786050b4a0f845c8817b166243ac8bb4a2b82fa0c940ab8b4f231208dc10490b7034a01741ed82fb051e02dc51586570ec619dc34c8b9b02be002c11e824304a243246028c19203a41ba864c20902fa462485b81a500ba02dc32d874d0d82055c19280bd019e1264838862323be0cba5a7c5a9239630148ea91ba945705dc0be918902ae08dc1ed828f05f6082485b81a500ba02dc32b865b0ec61d3434c86c1173628ac6028c19173240740bc817b18222d3c59a856720ea09441204a2b87b60a3c17d849920e2188c1978a2b172240748904a2b8c0a181c0e1889c87b72fc45fb901d09322fca11bd11709322f5a0abc20902fa462485b81a500ba2e6c8ce8157170a2dcc8c78291016d055e11b8b9b02fa46243038157145629145e58bfb07b6159c5f94a2b82ae432411b81a5145646e45c78be916bd28ae0ac8a2a82af055c11b919d173608240be9189216e069402e91e1016e478e5e5829117f5478611b81a50c0a19543b086832372130c882cb8f218e04fc88251b9a372432611b919d173608240be9189216e069402e8127218e2f2c5fd8291016e195c3b186eb07b643245f943db841205f48c490b7233a069402e823717362fec5e58291016e034406780c901860fc41ed835917dd055e0ab8a2b82ee08dc8ce8b9b064a08240be9189216e069402e8bcb17f62e3c148817902f602dc5a48b2f0cae43ac83a8763174a094431a86991455463e8ce8b9b02fa082406880cf0192030c8eb83f107b60d645bd44e996b62c845ab9075054f076c8c74237841205f48c490b7233a069402e8b9b235602dc32d874d0e3a19643ae86690cae1d8c37586770caa1d8434185fb0c0a181c11b91d723c22f6c56f8bd306a22e2c8e282a716822f5c311849907d2135452381610ac6157427482f901f611a47f542a782fa462405e80c302ee05e41538b44a3c32e6c11b91d7041205f48c490b7233a069402e91ab016e) (ReplayFast.packedGroup 6 0x4d401c860509ca29063038c0517ae306480e82fb22ea304230ec6570ec61bac00791890072181427283e7826a021460c8bd70aca30441aac35123910d4e3028607148e132c52042fd836206cc5fb42d181de0352007c1350072003c07782fd080216a489a883105a10bf600780390c0a0bf47fd8bf685fb003c0778ae3176e04d4042803900ba17ec302860703662e9c2d4820b17f602dc32b87630cee1a64375883117e201ac80e8bf312e6035414c8bcb03ba159c8e48a45158e08fc1f3800d06a60d5417e861d0afa058483bc4b91fd525ce047918b106d20c65fd8bb70b8a16f4303838f0a6a154c41788311586290c06a829917960ab411d8972974f003c5db808500ba103c208841517e62fc41058bfb06a214d405b86590eba1b7c1cb83af17f1003e09a80390c0a003c20084e5174d0c962008324974f10042d491cb1832102c20391bb23c5003e8b2800e90730ac4125400f826a00e43028607174e16a40078bc3178e188c0778a47107220f406a82fb2331003e0d8808500ba2e9c2d4820b016e04d4302860720ee0e3c80e800f21aa0bec52290b9148d43560358039238243528f6c0ef23c9470603585a90b8a16f431191ed074647028f6c1350b7a181454583c30be141c60bd91c2801f06c4042805d016e195c3b186eb0d3219dc09a8607218a41c407782fb03ba003c1f187ef02c608f404b817704a2029c59c5077841604d401c85c50b7a1814303855323c641dc29a882f14862b1417d91eb8c4643568f08bd6a0ef195c3b186990cee06c409a8085218a03bc17d907702c52e9e20a820b21aa10445d350d5826a17142de8605071e154c86a8bc3178e188c3fe8ac4a1ab06c4042805d016e19643ae868d01a6031c09a86050c0e47ac29a8a43158a0bec195862317ae435410751eb8362021402e80b70cae1d8c37586990cee04d401c85fb0c0a181c60c8ae9218a103c0ab82fb23d3003c5228a4702c605941f185610ad2188425c80fb01f23faa8f3c7630dd54796047829901a9478e3028607180a302c3118a4710720bec5e791e18532181c047824b23bf0acc06a4ba7826a18143038c051772302c3118a4705f62f3c8c38221174d47765d884911651475e5e38533183547565978491179546ce01683ee826b04d43028039236613928e2c1a7171d46e604883f0a367104c09a4b91a1ce2e428d7c2cf233b159c500519780d20a6c06a518f9716124459251858b8a16f4302918483bf19dc34c86eb03bd0f8615183e095b70e3c2018bf521b92b66272841d0842302a0efc2fb051e06c404285fb0c0a181c24d8493001e159c1f282430ff20904529857d0016076c0f081df04a2187c0af8177012e3fac56c90ed15b5461614e820887db024420c83eca2ef00e48685165807244c63028ffaa18b2f6c04790a9178e08848625129a19213a45e750c9871e100c2748bd297ff0a2c1498bb296630a845984be98c0a00e40acc42109c904d62b2813502b2037c5cc4b4f8a5e293a5a5cbc3183217142de8607180a154c572c535149d124614c919682b304d46088bf717fe04d460c8407010a01740d88297016e195c3b186770d321bac0ac918917ae159c17d8b4b07b3090c005815e82b32ffc09a8c19080e02140d8805d052e02dc32b87630d322f0c0ac8bd70ace0bec0ee824282b304d45e18bff1832101c04281b100ba0a5c05b8159044a2f9a0acc08f0cae1d8c31a86550ec2192c09a808500ba181c14c91970496093c59a825103b200d4248809907b2056400847fd8a5e2f122afc0910abd04d609a8565881e43f22afc40f01de2d3c1f84491806a027209ac49917e612645f48bd30ffa0a140658bff182a2b942488497239606cc042803900ba17ec302860705f6188c529855f0aca432414d8be501c202dc32d874d0d820ccc16491bd026943265ff8499182a188c5f48bd305f61ff414291cb0366021402e82cb219202da09ac13514554326302860700de2272165c499177e1814311860705f6294c2b2855f15ca124424b81b30bf6196c3a686c105960cca5f4cbff239602140d987fd050a017424c829917ca038406290a9177e30545f986230b2e14c46094597816e197438f874f0b2d1ff65ff8499182a00e4864912917e61fee5e986050c0e0bec31187fd0ff603540778be8a2532ffc24c8c1521922f4c14891cb0366021402e9129016e037c5c94a518822300c30286070b3a304c2978a50a2532ffc24c90c917a600e45f981578cb61d3436084111806033460a829103660bec311833302ae0b2409a5121982a17142de86050c0e4482864c499219144862a990f514a14326303808f2152093c5df81e504422ea260bc22517852ffe5ff85a917ce08c460b507b97ca41d61128bbe97ff126420a90fd17eb16a48948be49663181c047824f00422cc25f4cbe517a61844306860701d22e4c1a28bad966609fc5cdc25520f52cc6308860d0c0e023c125824f01aa07945984b4f804603525a0d0fd17e52cc60748282947f181c31cc08f0542093c017841b07e113a620a85c50b7a181404790a9054208262a785a4816b024420d83ec8073082405a80e101b200e45ba8b2321a616a48eb42a787c216a45ef417d983211ac5b54157982a304431191dc807302d406f80d9164a434c5c9817d23122e2c0ab8b9d0ace181c5c7803905f6)) (q (ReplayFast.packedGroup 6 0x5d407f80f1040e0034345805d0112101c2b38bb1168a2d6c09d82cf025619ac3a6865b016e037c5c5484d801a003c303808d007205d407f80f1040e01745ed8c19148e021c8e5866b0e9a196c56180b69097003401c8b7d0abe01ac8f0482f85a200e430284e50b7a16a42e2838f0aa6082c168800d00720174302800f105e0f4c04883f1005a0d2c1ac906516f62e145c090f10752102c3118397109a1b7c3ae8659016e03648698b22905f16f42d482d1001a1a2c01c85c91096081c21182ef053220bc56d856715c747646084adb840e05f2561c0df1739212e2de85c5071e154c00680390c0a2e145b88b810abe03bc3118535011e0a6442580d48847184430786070845157e00691ce85a30034345803901a62b0c8c4855f15c60b422afc0d3019a16a48c4855f0c0e031c01c81750056085c2e285bd071e15222afc00d0d1600e45c2855f22592b0e006841301a6031c34580390c0e2b0c1688adb02ea00ac1278ae381f2159c2af841118052b6e2088b7c9587034c01c855f001a003c2d4820b01a6031c34580390b9216f43038ac3040e05d4177802b01e203fc12780b501be20bc5ce8567172520be2de85c5071e154c5eb8837105d2b0e006868b170a2dc4860912c816b1004006868b00ba02d404380b70cb21d743348a470ace2efc5b188991699291e02e8b6b16a222645e340b58802034c063805d00da02d45d88b5b01120b3c05b90bd222128f60da8b6b16c628de2b38b5a91330b3c887483797b614d45d8482f8c0a2f6c5d88b5b0c460b3c514446985262ec2211c08d212a05d400f80ff01aa039c0d143538db6190a09ac00d0072181c5bc8bcb00e3023403840b5801a00e43038b7f17a601c68678174801f06d40dc8b67040e2e02006c00d01c2037c5c68135001a11a405a807117f600e4007829b0abe2fcc2b3806f118501c601c8135001a003c14d855f08d2035c30382fb148a1fbc8cb841300e20f9c8374071807204d400680b501ae003c30387ef232e104c60c800d026a181c0388a3708460d4a007c00f236e2eda274cbb717f617142de855317e214d4561400f801e11a600680e101be2e3400680d901be463a192c5c50b7a18141c785350aa620bc8f58ac4816b10542d4800d01c200e42748bdd001f0bec00681350c0e01bc44c400d801e003409a86110c0a181c23480b5107a0c9417d8a45148e16341a28b9d0fdb0cdc5174325801e02d489a901d064902d6234800f08021fb41f080b5106e2fc42018bf2906f02d409a860705f62fd451e8a448fdb003c20080390c0a1fb459384e517ed1fb641b87ed08d2003409a80390c22181c17d8adb068a28bc19b8b9095b72b6c60b87ec95b7003c3f68225220520de3f68469001e10042018b41001e1024201800d026a0bec41b83ed15b520de11a86110c1a181c60890d304fe2cd412a89588fdb003400780390fda2f7c8658405106d28165a18a048fdb003c006840308122f941f68be688d3003c00680390fda472c41e89730816101c2348ba292e72f6c04790a9044a2f1a41ed0cd17d51fb6007800d00721fb441e9117080a2fa45eb483d881243241f68bd68fdb100459844e996622f22007c7ed174e021402e800f001a13a48c48bab016e195c3b186990cee45a485382a300d204d404280390c0e0bec3f78165001608f412a841501aa03a41188b3689d313a43f6c00d21ed13a65d3800f001a1fb48ed84e88fdb1054007800d0fda0a9a274c135010a017430380b70cae1d8c33b8699044a2edc17d87ef02ca058c0058177047a094412a8253165243b45cf400f801a43dc0068bdd036213a48c4800e89d3003420a8bdd03622b8409a8085007201742fd86050c0e2ffc05b86570ec619dc34c86eb09d2432c5989177179246348f48be689d300345ee81b1071e13a4007c00f179120de8738be68fdb00e4598461d8c4614d4562400f810a017400691db016e195c3b18677046a04d401c8607231a1fb40b280f101ee003a153c2251761055e5f3846b16b9028e0bb80a2801f04c45ae400d826a00e430282a5001e01a48c4829b001a10040ab82a70c3a2fec07780d5107a163441b461da39604d401c8a4108d3439c192415785360e3c2af85a921b900365d3800d001e0a6c8c48069054a04d401c8465054e1874571815708d118765fd80ef0abe25cc06a41578c0e055a234c60517b62f2c31180ef107a0352232c413082a03e4168846507ce2902232c41117e10f9e302860705f6188c52342d1882a104460540f988222f3a006c00f0536462409a80850072017400685a9164202dc32b87630dd603e430e808500ba003c8c4829b001a16a459080b700d204d401c860708ca055e17d87ef05a100360079189010a01740068415164202dc32b87630dd61054007918908260f9a006c00f0536462409a80850072017420a8b21016e195c3b186eb001a03e65e58bfb0abe0d545f9400d810a017405b86570ec61bac34c867709860304007829b00d204d401c85fb0c0a181c23282fb148a291c8da816502c6188c3108c01001a002c07d80f915d2137c11e81570aee15a483b83e288cb196c3a6871d0cae1d8c375800f0536462409a8085007217ec3028607218a2b7c311855f148e2b1c26a846908ca2f4c17c85630aba0d441f184b11fd52e9e0d891c492e725cc5f94ae3a312) (ReplayFast.packedGroup 6 0x8dc211846916122fcc5fd80eb0ace0fac27283db801a2c241c7806b07b60f1403d8049008e068459e892688d317242de82ef0c0a181c17d8469177e2d8c60a82cf1406188c8308c1088d30bec1c785c90b7a0bbc303846907d6123c52286670ace0b3c5e3448f871e11a430284e5091d0fae20e83ea891f126451582cf178511a617d86050c0e27f450084990ace2b6460c4423846e16a423285bd001a1714303855308462c245f98bb717e22fec03280eb0a6a159c24784e8884716f42d485c50aa608dc23285c9016a0bbc30382fb08462efc5b18c1521ea0b3c4ff4423846e16a4232913107310fc630382cf16c22dac3338ae4864b00343038aff15e246bc58e42378b5211942e485bd016a0bbc3028bcb17a62ec45ad8bdb059e0b2c1c79061046d0bde023807a846f18145eb82370c46288a165cbdb15be17142de85fb0c0a181c5e78553106e27fc50f8a29144e055e17c849b0926187c2b1855d1fd503e631082f707e102d607c85a908ca108c23490e7071e0c9407580b505962fcc5c783db17f6159c1e290df02ae249c0bd8b2e8597439c1c78465216e157c3458bbf17262e8c03091cb07ce0b2c1e280b702ae036c599468b85f6439c30384070ace1fdc522849903be2e643b18657016e036c59a83c502ad157e17d90e7071e03ac3038b9d0c8e0f1486f815711fe12560bd8b3888d316f42e28553064a03ac033860708d22fcc5db8bf117f620c429a8567091f293c0ad8935034201da234c60505f611a460a91210c462132234c60509ca0e6617d86050c0e0e642b38a530c462d2a1ccc5bd0b8a154c6058c1909320e62232d1cd16ed108e07c85a908260fae20883eb17e6304460a82fb0c4644821f5c3eb17ee306417d856716950fae2de85c50aa61264232839909d2159c5fd43998c0e0bec1f391d714850c9600685c50b7a181c57f8b09162a2c7417d8567148a3fd4873855315ca2c3a09acbdb0b8a16f45e78553106e2f3207ccbd30b522f6c2038bb100c2003458080eb16e6019c05a90b7171603e409a80b701b642045954157808e03ac033807a826b18142728bdb080e003458080eb17622f2c5eb8499064a2f5207ccbdb0b8a16f407c8413082220dc5eb8553179902d605a828f051a2eda05ac469179500e62109184801b003401c8607016a2de40468175005a0fac00680b5226e2de4303808d007205d407f8b49027603c400f802b026a108c3458089092a2edc8c48bcb05a2159c5fd82a30412055c0bec05d02fa02da104c40108060f845f8417d80ba19643ae8669236204aa0abc1a9171d02d605a817d00d24074048800d0072181c104815716f9082604880390c0e08240ab800d007218145a9840f08d613945c042098072103c8dc802d026105f609a80b5012200e4303848f02af46cc0ba40b5801a1a2c10480b52312157c1038a3d041202d48c4855f0c0e023401c817501fe03c4016802b026a108c10391ab02ae0174302817d18062d8c5a68bd3006e04ec0438399016e10048e5884d89ca30421ccc06900ba195432c87610eba190c334807502560e8c164839882fb082405a91890abe181c046803902ea03fc078802d005604d42118207001a1a2c15391ab02ae0174302808902fa02dc2008405080e41f20bec00d0d164624333806900ba01b432a86590ec21d74321866902fa159c5e78b45222200dc09d82c900ea0e8c1ccc21501a60e620bec231183502d60ab8135001a00e4302848f040e02d40da800f20c22d8205ac13502ae02d483a90ca816b08241058135091e023410384230c0e00e40ba802b01e203fc05a817d046a213441e840712e5213689982510112181c046803902ea03fc078909502ee108c103805d016e195432c87610eba192c334884d044a474c04c8b2904d2449a426c05d16ba2d1c44c8bb282fb291c8bb884c82af08240ab918922ca05f2425c41309c120be19b81d082fb157c103800d0d162b8c333882f0ace05f2417c46b17ad199e51b8b6a854f2f945e4856717d5055e0068157001e104c4254157826a0824105848f0c0e023401c817501fe03c401582070846181405a84e50412082c09a848f011a081c2118607007205d401580f101fe02d44178135091e081c1128156816b181c069824f0169082600680390c0e1054104866700d20a8c1f08b7d011a42540ba80d501fe0a9a333c13520e6125609a8666854f184430782a6891f00348c843f1892a123c7f54209882a00e4308860f0c0e0fc4046909502ea007c07f820905460354153c0e90345082620a83f1109604d4211820905420a9c83d484b801a00e430284e5001d108e06f80e117190a9e1a8840301122ffc01c820700ba02dc32b87630c6a0a9c211882fa2022d62211c607011a00e40ba80ff01e201740ee8011006e08945a342a7854e2f221f8c135001a2dd40068231170508261c785c50b7a181410442d1a3b62eac5e44135801a1a2c01c86070b520b445bc8bfb011a05d401681350ace0fae1f58bf2826b0b4409a829917950b462d4803905a20fc48c4829b084643f42af43f185a2003401c8607105e212c048901d07e22df40168174909720bc2d4820b05a200e42e485bd0c0a212c103842305de139414c8607040e00343458605001e2134523911717462efc5b18623059e280c11d82ad12a5291e303808d0072)))) (q (q (q (ReplayFast.packedGroup 6 0x28c0ea42cb8c22003c1a28079059604d40068605163a2bdc7fa8b19066e1a463118a5e859718441a2860f0c0a067c24a80cb017e0b2c19b87ed0d220184403862317850b2e308860f033e0b2c5ce8b992386430c59e47ed8bf6181430383370d22101c11e8ae7166a055e0bd890711f6243c0ab890c8d23306459c849902f6241a165c00d163a2bdc1658b188c3f18441a2860517662e3441e8beb00c208f47fd8be6892b023c308860d0c0e427c125423d97fe06c404286050932188c52f88c5039e072c26a80b7229e1c720aed131041501e6007815d011e0a84303824f03ca008400c85c50b7a181411e80bd01a2169430f80790929187e0178021001a17142de8b031fde153a11ec60d0c22023c15086070496093c0f282830042006411e908f092b00348868afe847b003458180e522550576007815d177e2f941138c1282bb181430f80d1019e169405e80c9001e18442e485c50b7a0d1410581bf05de08f40ae82fb092a011c03cc0790a9d1256006860715fe2c0c57b8af1066e0b3c4fc423d8c22003c1a285c90b7a187c0688605019e169410581bf05de28142968bff03620214307860d0c0e09fc0cf87ed05f6125411e8b8917362ca211ec06103ba08f41078227059e2da211ec1dd00c21a44346871f0eba197434d8243047a0f7c12a9125016d12562e485bd05de181c5d98b8d227e125459647ed97922ec41138bd88c3f003c30f8bd305f62f943088605068a2e4c19b81590d17181c5178605146a133c608464797a62f94308860d0c0e2eb2310c2fb066e28cc51783dd1459187e20a860509ca082a052c27b0149157e0d8808517922cac5c5817b01ba0cdc0ea890d120e1a241ef912e8847196c05b420b8c22003c1a2820b026a08de308860f0c1a181c13f819f046e0bec211855f09322e645cd8b348abf181c5178959066e095459244238c0e2e345968be702f6126447f423797922cac5c58bd702f60cdc24c8906841700343038b0116062bdc7fa82fb0fd904d60238065211d003e303800f0186033c0d2813516f22dfc5b8808900c20a4c2d48465170a461c248824b049e101c5b78b2304a2006401f820b0072036c5b6420b801a2bcc1fa8ff116f504d600780cf018600342e285bd0c0e04d411b8b090b52082c5e5824f005e108a105c2370b5244d45fd820b001e2edc5048bf3001a2c2409a81a5017a03242b38b8f078a0bdc030800d1612021459780db016e195c3b1869900f608fc02582591749123e025902087e3011c8104237846e04d4006911b162908de2d4820b026a003c06780c30c22183c2e485c50b7a181c1f882ef046e461c248824f033e00bc2118085001a2bfc5788b1d15ee2be45758061059e101c01f817b01b623dc87283dd11e508de00785c90b7a0fc417785a9026a02f40648237078a0bdc24744e980c246a2247c5c90b7a0bbc11b86110c1e181c0cf848f05f613a42b38903229a2cf2274c607178e2e7459c8b6b059e12560bd88ee891f17ec302860717b62b7c5d88b2b16b62e2c167817b11e623bc47b815711f1108e2a58ff287e316a409a838f001e02f406780c30c0e06fc1cc83c521be0fc400c8047049e0f9a1f8c0bd019201ea1f3c60707e20bec2118a4107ce23fc24a8b9c8847181c24c864717322cd42b3817b12050fc65ed8b2b171641c45eb4399801a18443078b1d1fea2c6457b83e7160212440cf82cba0e22baa0aec0bd019200348408b00826b021400781a501a2435c8c290dd041604d45f98bb717f62fc4504835102ba2d7c07b82cb0ace2f2c8ea9187174a00fc00886350ec6195c05b80db171d0b2e2de8bb701a246145fd8bf10a6a003458485c50aa61844307860709d2293c0ad8935229a06720aecbb701a246145fd8bf10a6a16f42e285530c22183c09390c7171e1264274856717964754248817b033e249209ac5bd001e03448c285c50aa6033c06185c90c0a181c09a8bbf182a43d41f880d1230a305487a85bd0b8a154c308860f0c0a06fc608862322422b1417d815b17a624dc248819e826b003c06891850b7a17142a990d7010a033c06186110c1e1724303813505de108c1658235230e1244125824f033e09440ec8399091e2ee45ac8b8923ba2e7c1a880f702f600fc06d801102ba0262247c2cf16ae088c5b443998732123c3fe8bb8891f43fc1ccc60713fe287c0ad88f4859716f42e285530c0e0b2c1cc8bb917622f1417d8567169d108e2de85c50aa618443078607178e2dac60582cf183614cc4ff8a1f233e056c248819f11e90fc61778b63059e27fc51482fb06462f4c41c8a0687330b3c1f882fb16b50b2e30382cb064b0bec8ce4237801a2c0417d8324826b003c0689185019e030c30381bf046e0e64247813517ad003e007800d0abe2c22007c607001e023c14c824f0042108c30ec0ef082203522afc00f011e181c14c848f816a093a234c4371fd9108e303800f011e0a6412780210b52108c075809c85f30be430f8fea884708dc1f5c0ef0826035205ac0eb016908de2de85c50aa600343028aff163a2c3c7fa861d1631057659d864e816b008404ec01900ed00e6871809c801f17142de8607016a003c23281b105fa2fcc5db8bcb17f6439c2b3855317e213a429a815d149d003e11b8b790072003a11bc2fd0073439c01c40b5801a181405a85a908ca) (ReplayFast.packedGroup 6 0x195432c87610eba1a0c33481d702560b242628a04831700341038af100be0224302909502ee0744344874d0cb602dc200840509ca2c6207cc00d16022c0c56b86110bf618143068607031603fc575827f20ca09544ad895d037a258c4aa85610ad203e458c41cb813a2c220d0c09d162905d600782070b9216f417786110072028e1a282f2813b05d405180650c22183c03b908f017a02720bac0ff229a41920abc0f3027204aa01cc039001e055c0068b09014601a480f4157801e00e40348157228a00ac8328155060205d400c80bd00ed05d601c9189001a2c5458085a90ace2c720abc03900d2003c0ab80eb014601da0b8c02d0715055e164803905364624034800f040e00343028b1515ee2bc458080890356017c14785a9163a101c2b381751632188c0ab817114de09442ca874b0e9e1d443ae871f0d8a19a432e86a1016e08fc0e5800b0255055e2b38407051e00341038af100be2bdc0d580890c0a055c46980b70272036c576818b15d505d604681bd07d5055e32d874d0d82195c3b18635051e00341038af100be2bdc0d580890592023430383350662188c58c81bd21ce05d48a18b0f01e203fc57c835115da076c0218010814b00345824039801e00e400680a5161100e600782070b9216f41778039014b4084051c049011a1844307860722a502760d19094807305541808207011a0034302860715fe2c5457b8af100c20a4c04481ab059e16a458e84070ace2c04899918709220a64127825115f22bac01580db007e00e483283dd037a288c3118b18801f0274007800d15e6448c5ba8b6f045a2e0a007c09d001e46242d48464813b003c8c490b7013a028c5f990f717ba2e3c07181a7001a2c248c482d10c0a0a8c0ea820917e2018c1a880b70cb21d7436f84150b4a14b45fc8397074e419c5f740a38c2202741a2800f231200340518b1517ca2e4c5e98647066e0bec345804702ad028e007809d0c220d140ef820b01460bec0d082370116077c17d81a101da462430885c50c1a3fc429180a503c6080a11bd189046e055e034823c814703b4308834523120b440348bc917b62e2c19b80a3078a0bdc5c58adf0c22183c2fd86050c0e067c0ab8b2a814746245e48b8b066e0bf45eb80e3080e06c485b8605179e018c05b86550ec21a0c192808b0146136a192cbc91716018c19b82fd17ae18443078605033e455c2af42fd8c0a1264348420b801e0274308834503be06c48c482d1216e01a430282a303aa105407685a50a5a0bf410582fb047a06863038049008e068459e88ff12060f7447e423d81da181411e420b97922e2c8948bcf17b2038c0318351016e19643ae86df072e08b41d1820b17410bf60768611068a4624192823683bf4624006860716022c0c3108af6813b003c8c48069001a17142de860d053616a404e8b0917e62f2c5fd856705fa2fc42a48bf9042e14bc00c81e31fe22e942928bef0a2a2b4204ec5a9001e0a6c8c48069001a17142de860d0c0e027458a8bd3182a0bec17e8c030a92304c10b852f0032078c7f88ba90a4a2ff428a8a48813b16a404e800f053601a42e285bd0c0a077c07582fd0a92085c00c823d847a01ea17ec0eb2231077e8c48b21053601a400685c50c1a181c58e8b01080e159c17d8a4503be1d8c3a482fd161e164c58d852d042e0e6c0f18b0b0a462be428a8a4a85fb101c00685930a5e2c6a05ac0eb210102760079189216e01a400682fd013a2c245f98bcb171e2fdc0758405093216a45fd8b210ace20cc1ed8bf106aa1bac3b18657016e036c8408b2e813b003c14d918900d2003404e8b1518222f4c17d85a9182a188c52887fb17da070405a82e32289027600785a9073203ac14d918900d2184430785c50b7a0f7c0cf83e7071e152404e821687bf03ac192c06921010be688e824283ab107c1f04079811e3fa2007c00f00f22dc45ba8227170501e603c800f03aa2eda165c2a10b490a9e032820a847b10a426d420b809601ea0eacbdd044e2fe20aec49b09263faa03cc079001e2ffc0d880850c2217242de86050c0e0d140ae80c3019e082c5df8be5182a2e4c030833701c6075460881bf05de2d8c4b082cf13f2282c17d858d17a645c4356420b82ba033c0618611001e0d1403c86070416130c0df823d0496125413482a717122e3410f8b86854f09442e485bd05de2814249849b17fe06c404285fb05960cdc071896107be0be42b1855d064a2b745ac91bd054d0c9603086ac85f32f1c10f8bae859717242de82ef140a126c3038bb315c22fac89f82a712f23fb44fd860506462852153ca050926126c2fd86050c0e0be44b0423d8b9216f41778611068a2ffc303823d054e2e245c58b9d16aa0b3c19242a7940a124c24d81b1010a17ec3028607066e038c4b083df0cce017c05b865b0e9a1b0415385670ac6157456f8bb1059e27e450585d9238d0a9e0d88bc717b60b3c8aa423d8c0e0a9c8c691a684171844007834500f2082c1658bb3171a20f45f58be700c208f20aec611001e0d1403c8bff0c0a05745df8be51726018419b80e303aa3fec60841d5801a2c540328b93182a06c404286110c1e181430391cb0c4602dc52f8a350caa056c3b0890f0d0606840cf81d501ca13ac8018c0c82bb003c03c815d0c3e44c416542f98ac615744fc82f91415028e27380e5008e)) (q (ReplayFast.packedGroup 6 0x4ae02f812a87c702241f1409b8106026a222c5d50889110e2ea84428487021c12143e981120fa2312c5fd0c490bfe30182fe89471804251449f8c02127a181c603060511062ea84408c4f17f43134241810e090228ec5d30a39145e2e985168a33174c28c469980ce430a348c75f0ead1a363af873c8d171d7c38646898ebe1ac2338c75f0ce11a063af87308b271da42c9467b8ed21a8a331c75d0cc519de3b090b48ceb1d8437446738da21b3a335c6d10d4d19a636886808ccf1b44339465d8e521c9a32dc7290e31196639487048caf1ca437d46558e521b9a323c7530e8d18de3a9873e8c6b1d4c37c46338ea61b92318c7530e6515763ba855c8c5f1dd43a0462d8eea1ce2314c6c50db1188638f874e8c3f1d3438e460b8e9a1a222fdc7630da916ee3b8860a8b2b1dbc30545938ece182a2c6c76d0c1515a63b5860a8ac71d6c2dd455f8eb216ea2aec7550b7513ae17d81b1051e0cb2266c0f700be428a24dc0692289125e3009178892b17f431444938bca4172248c60520bd1196047903887df023c81843eb80d63fba054c08b01510856034821487cf02441f7421d80d2087210cc0690431085e0348216843701a410d424f811e093a123c08f048d092604782488497023c125424d811e09321f0c6050c650f7e302862e8613181c18443db8c0a18b21ecc6050c6104de033813680ff019403f40a181160282053c08b014d04c6033813080f7019403d430f8c0e0c3a185c60706150c1e3038306874302347f1416f811a05ba0b6c08d02d905ce0468172873b01ac1ce439f80d60e7a1cdc3d3001d0e662f285f0872b0d7c804438b80963fe21a5c0691fb90cc60068b18864b003458b4301801a2c5217ec00d161d0bde0068b0085a3003457b41d9801a2bc20e5c00d15d901de0068b1a8023004403b8f531f1e3a7c7bd8289010a077476b80e30396364412a817b047e1a7c38f8653013200cc01a804103b233d20e5cf8f0396077a03bc01100ee3a6479c8f77010a06c417d829303ba090c34f871f0cfa3b2c168914b1bed0b4604280f502f2057a03bc07705a2082c79842d38ea61a92168c07700220b44169822518f50b4e03382f722920b4a17bc28b03ba03d40c58179044a324a169c225189d0b461458067197a3a5476080e103620bec19b81e1229237a20f0c14502f2066e11b81d0825f0c5c13d40778022019c03b8e991e723ddc04281b105f60a4c0ee82430d3e1c7c33e81cb1b16066c765817b031603d40978df68337021407880fd02be05fc6fb40778022078403b82068333066c30b8198825f45340974077839601dc1138ea880ef0a2c0ee82d100ce087c09780bd229a01dc166804b031603d46ec42d181e203f40c582cd859a05ec0bc8d3c859b35a40bf8dca84af021c17d82430d3e1c7c329818b000202620c5c08703620bec0c5815e83c30a2c7988e95010e06c417d8ec101c6072c6be825502f6090434f871f0ca619f40f04237810e1a24342874d0ec61a7433b83d88397011c033908e802300440e58f531f1e3a7c7bd8289010a077476b80e3026a364412a817b047e1a7c38f8653013200cc02081d99fe23eaa0e5c1cb1d323ce47bb8e57010a06c417d80f70526077416782430d361a6434f875d0ec61c7c33486bd0cfa06848aa815f03863b2a0e5c13503960764103c21f22463c120ecc28b010e07740ec8e211a9206c417d80dd04aa090c34f871f0ca619f4718817b03c30264000815e83b30774043828b03b2356474580dd04aa0cdc11f86990ec61aac15541d9859e06d40ee808705160bec12186990ec61af48aa8335066e0bcc76841cb85163cc474a8e4d1afa021c0d882fb01ee0954120869f0e3e19f40ea815e834306c403082cf22fd03e619b82aa8023004410340b7810a0682008c01101f23ce47988cbd1d2a3934145808705f6017407081b101ee02dc16982cd039605940af84ad1d8204fc19b81791bd207847b281d90d321d8c34286bd03ae0cbc27382098c36136a0ecc04f010e0a2c121824103b2076c12881fd1ded07860438bbb177a125c10482430482078412b42098d321d8c32b820883970bec043828b0cf61d3434e8243048207640ed825121663bda05bc0b70362017417d8087051645fc33586690e9a1d7434e86bf04820aa48aa4175899e13348d6833281f305d40e58293010a06c411b82fb03ba090c34c87630d7a455407c833505e508de1058f768023081c00881751e723cc465e8e951afa0a2c04382fb01c200d412a82410d3e1c7c329809903ab05ec760401183aa081c04281b100223ce47988cbd1c9a35f414582fb00ba0954120869b0eba19a48bf80b7827e3b02008c1b1010a0184149823719b63ddc72b8d8b05f6077407b80d9006a090c34d86990eba1d8c31b868d0cae004410780b706960e5429684011f2608f603583a0846f0a4c0d8808504160bec0ee82430d321d8c35e9155044a0cdc649420b844a333a104c4cd016d081e7a98f8f03bf089467a41d59d2a072e63d82251d3106860b2818b848645cc33d4175859e395c1128c6a81f33e2c1128ce8813b1b1437940398ec219d2007c00f007202740524039801e00340e5800f001a068401c817523120b443088345001e02740448207001a2c0c87d8af115ee017c0da833701f22bb40798139031606f458c8405016e) (ReplayFast.packedGroup 6 0x2b406c80df1ad203ec05680df03aa0044110874b1d651d7e0ef8384815b03ec00880ad0ebb31ec1f88d5901b63a2a3abc121097e067a3a9c27321f11d2618d82b683431a4438a849c815b03ec0088749015a45b461880db192502b63a481d501f602b400883f103ba33d417d82430d3a46fc34d9113034203f43a7820f09d60cd468b82230a6232a468c829d22bd1d3e16481328e9307540ee80fb00221d1e3a3824107e21d2407a818b1b22036c76b47499b96036c69e424199ea09046274747859a0fc439f41a183ba33d463582fb034244f4121473f989e05e4649419b8b420f6a07dc0fb03aa066c35dc2291f09066e00880fb199e07540cd82231f09066e2478f0481f703ec0cd86bb03a91b0e015811a8d7708a475444c7867e18621aec2c9220d066e00880ef03350cbe1148fb08557460404d426f859a0d746a4817b1c61066e3ac80fb03aa08a47d8801103aa03ec110822904de0a340ee808700c20bec121869b0d3a43a488490bf215a182c8df919303421004155832f01fa0d743a381630002066c03a83350746131c8bd8ed0898f0bcc170830f11350d760bb86c51ae605ec759432f88023524718803502f6074c03a84e70d850aae1668747000203d403a8dcb074645ea137c2ab051a077417d82430d3a42b41ae874701ea383c027826f1e49066e17d819b065e13ac26882c91dca06fc09b435d82ee43ac75981790e9a3762155c7491e35096e02790f8846f16a475540fb802203bc0ea801101f631ec11b82231d5108de2478e9081f7075414681dd010e018400884c70eb21aec1558b11162633d464982fb0316095c3a782370486000407d825b0c96074c34e90e9013612c485691930eca0d740b142ab851a081c155848f1e3513a6253856885570a3410381dd055613a439f8699091e376239fc48f1c7d1aee049828d03ba05ec1668c931dae0bec121869b217e068434c8e30898f075414681dd010e018400887530eb21cfc67a8c3119260bec274808b046e090c63581d30d3a43a403384e7215a464c0b18401098e34540df86bb01aa342c14e840b1a311cfe0ea81dd0e7e36440c584e901ea352434c8d3c8ea700440ea828d03ba021c03087530eb21d5c67a8c3105f6022c121869b21d242fc8c981a1080231ac033875b81aa06fc68a840d0b5234623abc28d03ba1d6c3ab8d908eb705dc36a475383aa00443ad8cf518620bec3a982710616226a3adc759053a0a340ee808700c21d6c6c88d9f059a0bec024824321d2464c2058d95078a01ea3adc177055a43823acc1b1034e3b5a3abc2cd05f61a641218d490d3642fc0d0475382ee43840508c93009e05e462747418b5618620eac741197a1d4c6be80d9006a3cc474a80111ea60a3c17d81b103aa1d3c11b864b0c86026403a8251074603bc760819b03a60cd427382b70eab034c21741d59d2a1d4c0ea8d7c8ea71d0465e801101ce1d4c3a48ef68ea708bc7b34751802642923a7c2fb051e00e434b87470016090a3a6c04f21491d2e073874980a209ba3a3c2fb0362057a3a0ce9500221cfc7608d7d02f61d046be80db1e62081c14885a91ed11d062478ef68e7f0fc4008426f84de43e20cdc1a703351cf618a830a8e73074c04d8733a1e61a12398c41d04791ca620e839e8c9f198c327472786ae1074808420784b2081a36fc3350dbd1a3e02b868e8e3f1044808471d882210ba13bc1950c3109d613b82750c31065e074819721491c661ab83848e1b00bc1c347058cee425a37dc43f02291be681181fc8de700840fe46eb89720782374c05121491b9e80582048dcb012c80046df85920bca36cc41104791b5602390a484fb107c06a427984fa185413c46d1a01a146a361c3a3085d194e07490a486bb4114263849c840f00fc0ed809922c608fa0f0c5bb0ce60cea0efc35d06b61742008c0110592078403081df040e3e3c74c8f7717c22f8c6c5828f05f606c404281dd04861a6c34e90e9234a444c85691bf0ca6083c19985d71d9605ec06d81630316095c8c984d10002096c2c8862501361ddc25585928d57012480042ab82fe0902103c1e10556081a105c5950cba13b2103c20704150aae0f0828903be077436190e90d561b4474f8e8b1ab20cdc06d825505551b460f080110592077414481df0d86089c34e91bf1f6213ac19b8ee68d8708fc36182551ab11b3e07e81308d8b03f42c446c3848608fc17d82551b21077e0f0813503be336c1148f96899b04fc26641df826a078410581e1026a00440ef81dd05120b241128c9318f60cdc17d84eb04860cb687486bc848303d40c541e180220b2474a8f531e623ce417d828f03c235f412a82410d3a46fc27583371d81078674a8f5303623cc414782fb1e7200441648135197a03847608337065a078435e8de921d2013c1218241001609443618177015105f6034817c8d8306e40ba41e1834e078212bc28f04ad1afe2fe90ee83170a3c0c546b1810e45f21aac08906a91ab603191148d4f020c8c146a580aa406a0abc1a902ad1876035861c8d4700347fa46a180aa07f234fc5fd20a101d602e80748adf17fc2b7456d8bfe15b22b5c5ff0ad5128630084a0893b180424e451b8ba6146a0afc08502bd08fe043823e82c302140b04165810a05921cbc063072d0266041809887cb02241f24163810a058a107c061041d))) (q (q (ReplayFast.packedGroup 6 0x129c264849c948f0ddc1bf803082e3005c0b84a458af607dc154826094870c9c19d40a980a602a2520ccb71e860ea47a24a3d9e5e3d1c2b38f4e8fdf129c3f74a37896e044422144918bd2124251ac1f70a3928ce2f185f2945f17942f94a2d804e0852515c90709dd158e2b18a298cb21102511c15b092d287e26e83e0942b16141ef49ff8116023c13f82790b0627fa505cdbf02f634b23ebc1f70fad282628185188f6f1edc18c87568f8b0f7424e47b7818a009c10a8a0514121e7c3db8015017240043c687bb0f9e056c094808d1c3a315c10680730fb6124c3e24a098f9628243db47cb8f3e1e3408887ca94131e7c3dd8025002a046c502878d011a1f3c0ad81291b450b662f082d8888710cc23b84428eaf022c0128015011a1d5c0cc4a07802a009c0fe4a058186009409b4a03811602347408db50302353a500c58d0c62145a4ffc015004e080a34ec69d0ad927f6820877893f7132424f49f98eda11024bcc29f03d6085a095d1d1211a04aa4b9c29b12c116c62d885b708d907c60f881f30ba1258e389872309dd25860f1821692bb42ac18d90a492b70224202867692b308c47a6495581ba038c611495381ce099487c48198bae189a407c41f073d202614c826303ca091a28dc5030a3516ce2d9880906de20622d9c37106d6203a16ecd3f0286349a16ac2d50b660b7249bc49907c5249e12a8926926b015409049278132458c8ae4925835e03dc0af49078cba165237dc0450df5240e26f8d3c8cc30ecc21f866100e923fe07980f71a511986330811491fb160487c41098212418a47dc059006123e60ed825922b923de28688f58bda1742479c28703b6094c11f48ef881614bc1cb489b8376040c09b489984e6039c87c484d857a0c1a41ecfe50c4920e62808518906f10cc2398442906718b439648318a024212403c65d0ef91ff625d86188ff712ec22a47f78bce17ca092c0ff02d9047e0928017023d1fb634087448eeb15fc30c477186360e362c0861887070e0c00d838c8edf17c42df85248edb19642ca476b8c6a0ff23b4c4a709dd1d9e2b984ea8ec71bfc39785170b6e1102181c32306051d76380844086b7172c292852300b20d6c1c2475b8c5e1bd23acc72309d91d4e1bd902a8e9f13242504747810a022419784350e2a1c04221473f839e13ca399c50b0a1200c2362c2ad23bd1aee1898618865f12a419743538b4616841a946ad8b46035234ec6470b191a6e31a87168b23174c2ff876489d70224043833289a3174c2c643f188260d4e21680d48667140c2b7432f886a128a173c089080e19da166c01703f909be1ab83c12021090602990a4846f0bec1994209846e06bc1044237846e387c0db8ea0846f06d40d881b91c4508260d981b11cc9055e01e805f01b607540ab90b10c95081e72c83af1ca907560c08098838312f40d1411380760ea41cb835300e9010e02181128317367c29a8d94816b02d464980d91ad102d606f80db186102b604c873303a501be0da82cf0255004600880ad00de3cc405a86bb199d03ee02990f8816b3b24075916d1be601fc0a383cf1f0501be05680b500de02d4008875d016a03ec008818b01ae45b464980db1862013c3a9819722da0c0413b8753040e02820c5c1dd0e8d02de1e7807e816b03ec1468061010e02b400880b5001a02dc7458145029604fc74e8dbb1d4a388407e91a11d3e3a9c0d5818b1d46102489c90830e9e0a34356823683170f0c09982e70e3d02de00880ad01f602d4104832f04de02dc0e080fd03aa1d3c0c541d58eb207740308ed71dca075420685a91dd102de36780b683170a340ee82fb04861a748df84eb0386062a05bc75903ba018416681d5016e04fc12040b785f60a340ee8061010e38c405b8ee484131d6405680fb016a09bc1f881bf059a082409f81bf045239ca1f8c6cf08261d641668209029604fc12b8e6e8413077414682fb04861a748df8e3102860b3c771833309f20822166ced7027e398a137c26f028a08a4773426f8452383a12bc4f909b90906738840d0b5239d20c5c5a9051a077403082fb03620754121869b0d3a444c85691bf041e058c19984d10b223f4a05ac0fb03ba02b400880b518f6324c1208ce918f6062c67a420784e218620c5c0ef051a09bc0d3830103ba018417d81d50316090c635869b0d3a03f488991bf059a0fc4618817b040e095c65482510d8a0adc090833f0b561b0625f861887e3077414680fd059a019c20080ef01161d6a166c0cf053a04dc68c82c9041e1644199426f809e015461883f11951062e0ee828d05f6090c34e91bf01ee0b3c0c581c309d5090639f8240816b03ec14680ad002202d48b6826e816b03ac355828d091e03ac03280b500fe0b340cc83cf0d8210a423d892e8d8336641038f2287e305ec103426f891e3a2c6dd8e9107e235640c08206816f03dc16786c1016d03ee05680111d2a2efc07d8cbd00ba3b0406f8145029604fc7a38de91ec6393407e91a11ea63d94137840108123d6c1e1813320220b9e17082e70ec30d8c1b085d084df3b040d381d50016076c17c8ef702ee43ac13742f9810e0a3c84d40fb802245b407d41d5810e0a3c17d82f881f700442478ef703b63a546f480f51d8205e40c58f52815b03ec05681d5199e037c76441d5815a03ec0088ec901b60fc46c140ad81f6) (ReplayFast.packedGroup 6 0x2db40ea825116ae032c3798b61166e2e061108f0c8de7004c37940cb819602ec26382b696db01ac0348d7b0452365a5b3c4e70f2600340a280df03a62d760648177003e01ac006875102de2d523a8c1770ea12c9e0c080db013519e633186788f2b008c00984bb07091ce60c087388f271544032806b00ce31a4006810f192204e459384870f2a0e8c03580650046004c3c9838506d633fa593c06500d6019c6348d0d08c211d4687879509ee17c42e084568c9f00f406d864e801b0e8c06680bb085e2db45ae806b00ca00345938c4c801b2d9c5b6800d08d62dd25bdc46b03b12dd6033806518ce0e9c6384b6d96ea0ed45b68b5d0aa201ac7058b27890e2c9a5bac06b16ce2db40348f5904522dd25bcc57f14952dd65b38b6d00d63eda5b6c3af075200345b3806708d639a25b4c06700ca06b40db8c5896cf2d741d185510046004c243838496bf0c540b74b5d96ba0e8c011801f0026154425e84bb070a2d9c0918b5e96cf007c009812300d601945b38c4d0766380a5b3c3ad074a312a5afc06b00ca314470383a91c092d762a8800d098613f23ccc3ab076233fa3a4c7491f6a0edc7db474987660ed47e4412587520ebc1d68fbc801b2d742a88b5f024a1d245b483a307520eb45b383af001a3ef45a9861900d200843cc8f2904423db25b3cb6709ee3eea5b4cb5f024a1d241d683af00d23db41128f988e932d7c092806b00d21d247ae82291f911e6613686a08e9304945ab8125076e15445ae8b5f0f3213dc03580691ec208947ca800d019602ec00f80130e820cfc3a4811a96c30a941128b368f3301ac7e383b71f9504965af806b00ce01940928ce718c6118c67541258aa22d745af8b6100d601a40338065024a2db41d58c69197632440a08b690b52153468985310f312da6032806b00d232ec1138b6896db049403580651a22019c032846318e12dae68883a51a0d1e9e68183a71a3904960328b6d09ee2dbc6198d1d16da13dc5ba8065192a01a465f806b1a1a03242998b6b06260c6c0928c7d02f60e643d34b6b96da13dc5ba8615019602ec5bc8b6b056e2da25bcc06900ca089c65f4b7580ca01ac68683a30c3234745a983a71a052dbe05d801312ba0e348554b6980d601945b44b6d819a03248684b6b80d601941cd8ff7067e2da66708cd9075633725b3c0230026114c1c24b6180ca01ac6878d1b075634825afc55116ba01ac0328b5f09f2343c69083a716c234121cdc0cd00ca008c8dc839b06012d8e15e83088b6316c429b4b5f8aa22d7c1d4806b00ce13e47358edf027e1e2a5afcb5d0aa22d7c3c54b6188a22c9a5afc01f002641b403384f91cce04fc76d4b5d96ba01940358c4d1c12382c1db8e0709f22c725aec3a3019a02ec5ae83af075a385470b84f9085d2d760328c53163a01940338c3908c613e46284b5b8a0615cc28c4b598a0e149258acb1519852bb628085168aa30e8c576454d8aa216fc2a64b5780d601a47a282291f4d1d4605d87508c9f06043274b5596aa3a240bf8d6696ab06040bc8d5696a7008c009857f070d2d465a78c3d183a05ec61d4b4f969e308c0bf8c74969f06040bc8c208c9f026c3278114969b1cbc3854b4b895e13ba5a4c57f0a4528d62bd8a34968f0c5c15883489657019c0328b2a968b179c17885f2968704e464c4b418b06186259ec5e70be12cee21984409673118c71c4113869a044a59bc06b00d2019465d8b359dea08ac79b4b31843e088466e4b2f9c8232ac09f8eb49647393c09f8ec2963b2c8c5978b1d0be12cbe06680c9165d2c8e58e8b23166201a47b582291fad2c8e58e8b351662019c0348b231ca12cd62318b1d166201a40358f5f04523f2a598c06b00ce019468d8c6f08c6343a597c5e309c52cae5948b2b188e019c0328b2d8272318a595c067165201946454b29965204fc0a28daa9653371409d8e2a964f007c0098120963b2c745764b25827e3b4a590c06700ca31bc5928c96963b1e2c58180cd019212242718b2101920334271801f002604840338065163a31bc592c13918a52c760338b1d028a36ba591c2291cf52c860338065192e38d458ec01f002604ec09f81211b9d2c6e1148e1696332c647b78f5f0a5e3dc258ccb191f9614c47e64b198a6614d47ec483d907a1c8258bc3390eff19cc3bf4b15843e338257bcaf1206d0e2657b8388962714cc6204b11990a089c6444b0f845208c475d4b0b9d8a325c1148eee96130c441a24b0586320d12581c5e3019a032426e83d8960337e462282291bc11e3e3cc83930f1d2bfe11282211e112be62c1852a95ef01ac0348af38a0e153a578c7090e412bb606680bb085d2bae2d490488d8f1b1c19d4ae9849e092415e8ae586260c22571c1bb02612b7e0238ade879b01341e649278036008c014802f1fc2116233ececd044a3b1a143c0f502fe05820afc5eb07bd000e0f7821480030bec12a800302be00040058286800719f485691a50ca21ac4001809882cb12640b24287850e249a570c3670ba1083e146820e95bf039403d4125831a049256ec6470e2d2b6e09882ee95b30c444264ad79106239c08889d28e231c440c24ad18bc617c236cc607062218622f4c59b0bd20f6a1e8c6d907a12b0e024807c94a70dbc528c5030a2d293e2f583d884b71854309819f04b60672525c5070a45195e32b87349493)) (q (ReplayFast.packedGroup 6 0x30064e789d9128627444ea857709921d0a5e6c2bd061d1d0e5e6874317d928a65148a5091fb0dbc47e8a2994521cd23c0c57f0f011b868068a508c4318843704bff88e227e25fec37106de29e25b7c50b16dd2fee2bc837113f12fe610a854e97ef1a043654bf589522fce25a89c297e315dc2ca4bef8efa2fb62c385d70c492fae21a89f88ec70dc43b14aa1895212d42578aa097d305541854bb782222222199c23506652b665db873485d70af456c85e705e2081c1754be78e0618d41fd4be5899618925f1c47115a12f86282858716e52f7e26584ec97bb17341844bdb8ce645425ecc5e7091a17c24fcc5d513f12f5e094814d8e0e199c0a64bbd977a26ba5eac1c9038622025e9c5e3179f122c2f84ae188e22cea1b2c36515c125b62b9896c8f030f9c017801b0f012f3628285870ad52f2e2bb857512812f2607782b6978f12e44e04aab86222d8a4bbc97712df15ec2bc896e92ef25dc2be8aaa92db15dc2ba896c96d3092414c8b688f030d9c1ac8780978b15d42b989c69787006c8524bbf862621325dec58713552eee1898306977315cc3c54bb78cb211125c7cb8f23712ece3b6844497630dc459d4baf8c0e0af447b4b8b971627da5d2c32717492eb62ff85030ae62eae80685188d77181c35d4ba9899e12725d3c5d9174b133c35f4807900e13b25d1c5fd0f152e86403905a973f07244344b9d8e8a1a045284851899621425a9c02b005a093c06991b88d9b033c0688b52867b1b3419e4b9b8e261d625ccc02d00360482199c57306652e4e2ed83270c4d2e4632c8734971f0d9c1ac852283e707cc0f2852496a72d4c1274b8d8376040c0b74b8b864e26225c4c507170f17942a44b85886a29225c1c5e303352e0621a832f208e11025bfc4f116fb41143904b758036080a5b9c3930a6d2dc634887450add2dbe0f285288f830dbc813400d801a1f025b6c1cf10ad2da615085ac964f07ac14f824e961f178c1ec475d88661d743a24a538c0617fc4cd47518bfa17fc4fb474983921e2a000c28b000102b606d80ac85f306c417c473981b61ce233ecb0f0cf908de147823688cb173423241b38ae61d42092c1250e9105960d9816491fb15cc529486181d223f23a7c4a70e9d1ac614786b086ab100c1aa46a7806a1a9a0f6c1ed10c12b8e01e8b268a3715cc28d495582062b8a070c0e112a92d9e193869e906f12bc41b495d81d225723a3c4a90e8d28fe18883088aa702140448b7f203a2df40438b7323122dc451f8b850b8a16f42a94b618c0e05cc016909316bb03445abd1b9001d0fbe0de83ee874306f41d04197809e065a5a9c02f23712cde21082a101a9154e29a85530fb12cd62fe858c965717f4300883a9643078c10a47df886e128a2c8c487073113ae3e384eb09561f32275c57f0faa15c43ef84eb0c5e164248ec5c10be1241e2ab81f70af620e2397c29b04351a4e3978692916b00ac00b820288cb0c24187831308c9218616f82188f4f078c10c47938b9a153a3c7c0e9014d083e0ee820e8de712a4379475186e2146a379c4b7096a247236ac4bb08ad1a1634284a9096a22d2342c8bb095a21822a8c5ed0a0e15221f7c10b20c50e461e78ade8713039436a4183895a060a174c5d103be0a1e2878030840f07ac1f741d5966a08945c040cb91aa07dc47340bb8b020ada033c4bd0ee1016e2a6854905d204da011c07f00fa030400d9010802715e428b400d80ce0034011868500260eb41d78e788027019c0328c6d075631c2006c55100461d44342800d0746016c1d483af0176185400940bb89f6019c03281d90c322d4c7344013875e13e40338013017606b473d40bb80ce38da009c3af00ce38dc1d780cb0176019c009895d1a95032e0a280df006e13ec273806700ca07640348181015a094406586f303aa08941158e3883ab01ac033820680b7019c032802303b21a1402d87850722307c033806500460764342805b0f0a13e46378b6918b20034064801f007a036c63883a718ce0e24128831b062607540b6864b18ae00e426f8287093231aa1c4c0650046019c0348c5d0de60c961118c5a80b70e8c5a98b7480471a143c783890d0a0ebc1d4802300b613e419243898d0a1e3c011805b0d0a019427c846b1a0a0e9c69040cd895210d422040238746016c342800d021e033405d8023027610bc27c846b1641008e02d86850046121c3c740238ea2016c2f783a30d0a008c00983888f1f11ac58e438987121e3a39cc03d0e711e2e48384f28f0b13ec30c478183fa14a21c8c0bb00262572192c46b1f7d016e006805b02761e2a02dc05b08c61a1202dc68507221e4c032800d192a01a465f868500b60b3c67b405b8f0206a4032832501e60e8c02d8b2b2176036c61987850f4d2cae0348065197e0a2414a8cdd0b52347a3cac33d09e61b3632e86cc8f270194006813919291d46006810f16560e8c06680bb085e0194033875118c61a142318ceb08d613e4676478596a6033405d8013085e25743ca86188ea30e8c34283af00d601a47a682251f1a16a42a6878e8d0b1e4c342806900d63afc1148ee08d0b01ac0338685035206ac73046858746033405d842f0f2600345b386850ea20514035806505fa1e1425e8b6e8d0b1e4c0068145021e1a140e08b5d0f091a163c9800d01be00dc34290f300d6019417e86150c2e) (q (ReplayFast.packedGroup 6 0x5741758c9708fe0c544bb85fd09b637cc2b484bf0db215c46e785930e16284c2e985fd1b9e164c3bb856f17da22444ef45698bfa174c17583151cc625b42c985690e161c043a18e050adf17f42e9856e942738144f049778ba6325c4fb89e31be610dc7f689cc8cab195439a48b993de261c4418437206e1c2c3898a4907ba271a448c945092626d40ff81f70ab63caa3a1c9cf138611cc5d8415d88fe0574551896d192e1d4418a84db0e8627744f884cb138e22444f783dd0aca303a448c3150b2634643bb8b6714491d0e5348a6b14ae29741ee84cb1a32303c3a190fd203a0f9c20d8367170e299a0aec47f192e224425385d312da1d4418a89771172284c2648d190b261ddc5b384a70ba61d9482285930eee132418a85d914b63f6c24b8625040e05740aa858502d213fc2808309144e170c2a54a13894e174c3a88765208a27dc1ee8fda917325b44bb84a70ba61d4418a85930eee22e42648b67142615be281856f02bb129c3b290450bb2125c52f815c9173174c3a888b892ef174c3a8831512ee29642e983151a3226b252cc4a70ba6296428185d9086e36ac7f58a5f82aa0ae4184489188fe325c3a889a513c6270c25885d312da132c60681691121258e253847b12c63f6a45cc4a71172131476048919d82224252dcbe9092d284e0b48a1292ef296c52f897714dd28960b48a24907b20f42774ec1839e11ec5154ebf8a0615b2370c5ff0dc13aae33587369cab156c51442c385863952754c20d0a713a9e32d8bf09d4741242108b0e9d43308c23744198832137274ec32f04fb2b742b5406b80d609f274acbfd13f11b2e33886ca9d2339bc5154e8987ba0fea5c0c36f13610cce1ee8371019a2e0438181550c8e0ccc80c4e7593ba270c6d1c3711c5525de21b8da292db25b44bb4c75886e131463a8496975b174c5d64e599722147272ad049054209223b5c76b0e2d39460ce819f1c1f013c0904dd98546000a67fc52300b207f2675c4330ac511e623c847b114d22ae23a847711552fc62ff8bf088ff11fc64bc3151af53006068842e97df034c1508a1e97bf041c0994af795ee13b24b5c585209121466118fda8f0304e4277447f8f0227a43c089e108fe33ac64b831510a227dc4eb87e11ca211cc0aa8e0f17951e063c089db0f0225ac67589750ea2273c4f185d508e62f6e2c98bcb8e462f7a3c0c78119d625d423f831513a2175421a8dd88f031e0467589d90baa10d44e68df31fd92ac60e78bdb0b751e062648ceb062a2f2c55889c11caa0f743c084db181d2ac65e584a71562170c2e685f1169211c472c4ab18baa2f2c253875115612f9e18a830893f7411424f46f9839e28aa23fcceb062a11fc4db89c513a2276c1b5847513d20f7473a8b8088ff25d423f89cd138613244e589c10df233fc0aa89c917de27ea23fc57d12ea3a24748847f13ae0f7467f8c0088ff11fc5f34e918afa26fc4de84c907ba1d0c67f89ba9d1325d44f189cf136a0dac23f84cb209e409a73dc48d0bf139d60aa86f89ce31c5438080cc99ff15fc2f28b7919fe2d62737c4c3161d399e21b84c5206d3996261856b0b0a0f8267fc05906b633fc0fe485190a22c725f7c65b17dd33a6015802f08792f7612c83fc8df32f742bf8ce90a4a016437c4e63896212bc4e04e6186d6409a72cc3691951395e1b48b489563165432d8ab09cab270468c89d89bb31f443e9857d1c06165432d8dd902aa39462bf830919d20b0c1628a468a4f141c2934e0f8e2627ea550c57f16b125d6550897497cf10d41b58be7019a0f7437f8e0f0eb12f9e1b58be7088138e62bf852a95630c546018ab08afb2f2c2be894c956327ec19789cd07ba27da54dc019005e0e12544c6ff0b2618042da85ff1512110254cc5a109b925d64ba84b1094e2a624baca9b09562ac247ac50711e925ae4ba85750aee25aa4fdc43513f52a26552836b151138d630085ff156938c6154833899b7030c66d4e2b886627e25c0c4a91701388e0fe85249c3b36bc1834e15811a0c22707c4cb13ed35ee2f183d92092108426e80c31af5382687e8e078832106c1f04e05910e26246fc8437206d380e30085ff13c137e626289e09bef11e423d88789be7132c26289e29bb3276c4e28fe713d115f62be89ca9b9f12c425389c29b970c24185808f1b5d36ee046808f061536be16182c50061355e1858309011e170c6ab4dab8c021d9482284969b4713147f64a218c0217fc5104d7b837a336a6abd03d06160a841ef4d4b822a421c0e94d1f8eca41147f34d1987ba15ba67fc6070586142c2e84b9b898a2e6c7ed4cf7900e1892675c4bf062a181c3ba497592ea15f45524b178b8211242f84627962e189a674cbdd0a4533762a7854b083e404266dc0cf207915be25385ff0eca41142c686470e9e29240aa85b70ade08d41854ccfa01607f25d4c437175105a62f382bd062a05a2654c60117d505a6184830702ce05a41038ada992f12bc2538ab485d3181c01882c305d131f6265905a98f707145154c758e2a1a2c81b4c3388da308e3458714984315e42ca4c1b8962129c5524c198b021aea60bc57f081e2e3a551c4b1094e2a8a60ac29b0b5930362ed8c0c9827271425589da982316042914c0d864e1afa605cc0b138a12e44724c0b896212cc46f4c0580b2015422d4c0382aa0c225b7cb6f0491) (ReplayFast.packedGroup 6 0x42ea675cbb102b9337e2ea8bb2823b015c812811c99b7012403d4cd589fa12ec25e811e995312d473046ad80ae0e122d0c5a10d59325e1888342992b014c02b8198950704946818a831a39039607290f89827373c6094c8b8a120de42914aa3954614aa628c4a91951303e191898e981b051409c8c60980717342df82ec9803428432245438a8617420e0c3190381222e191888a97fb17b42a74bf58876418a5f9c50b03f214925f4c1f3049d2f760d1819f01fe24d25dec2c120c52e161408283055a093a596ce7117092ca611d825e91872ca46458b2d188d16d62da88c29763181c18a85ae974b06f40cc4991932612d44c84b9d84a60ce25c0c4a717352d761918e3080fb012c03e4b4d8172031415b4aff8532092a55ac0d315692b76026807c95b302f46004233855208ca55fc0cf21212ade2bf8524956b030415b475583ca09320f3c5cd03ce33fa05fc0bf0ea90b3601582cc8737016429143598736067c0d1808d153a03fc02b800f06b200c2553caa71b9a314409f8dac8013002433b4aa985620a0a553caa518da05147194aa5827204ec64a4aa3870a1424292423f8ace08fa54fc565001d2a76017802b16ba418a545c05121550cee191833a95130f9c0074a83874e343253dc5ed14de1742408c9d9019a278a28dc8110a3529c608385d094df0afc5374a0d80a642aa408ca0d102129be160803094d7104c2174a699f2233ec1128f5694bb31c42358d1094b7296c79e82311981296e113822919bd295e1518216945310bc20a85ac944b37cc4db4a2195520f7455f4a1b977a26b2506c22b043e32da504c3c913f717c44b8c5f912d3179c17949659f8e14cc7b548c399de3e341128f4c913b12fc7f08031022e115a410c31f113911e6239847890233ccc57f8cd4858f0b1c0ef470f80ae04822dac5b51e6608a466a46f5841a40a22dac227046232da2d7c4bd0c3110d621a84a90e1d0b0e2f0843707ba12ac26782c3184612720b4c5af02d2057425e84fd12ca109c27245af95a205a60ae848702d11576281856a8a37328477982251e110b0e2678437206905a6161816886670bcc2f942c382ba0c5425e860705860bae3a083448587057418a84bd0c0e18642e18bcf07060b0c3a8857105d6272c4b489d685d705742e18bcf07060b0c3a882bd0572174c28182eb13f62fd421a83330bb2158c23fc37117010cce2e989cd13160dc451242eb82ba0c5425e86070c32170c5e78383058615c415e89c113f612ac19942c3857a0ae42e9815d0586380c70482eb1396275c4c48371096a10cc2f085630a0212444f942eb8b862f3c18a84bd0c0e18642b882bd0572140c175847f086a2fd428185c3179e0c5425e86070c3215c415e82c51ca205548248b0f0b0a130c74e83dd104111fe5fa85d3130616d423f42eb8a06174c4e089811286273c4d985e107ba12ac21b836d0aba3df439686f505d50cce2e989a3130227642ec8ba485d72f7428d41698b5e25b40ae816905d62f9c0aa842911862044254843506662ff44fb80cd0dfa4114267849e866710a418a833312e210d425484cf104125c62548970902320444ec84cf141210dc506849f0e2a1a0428d8a1383ee250a506c9c106da26ca461c9cf13c216d42198bf51452156c4da416992da174c18a875102d2283450989f70ba6230a509ca9d156e12ac52d4a0d8ea22a9455a896986e225a2408ca9d156e12ac4084969896a38aa0b4c96d13f62f9c3a881550ba60c544b488c302d125462f38bce82d305a426784370ba6268c4a88a09895627024a8c49f0cb61df45b38bf112a125a621b8be702aa057418a8a5712d127ee3a8896d139e2fd4535497199520dbc2148a7a92d325c454f81f71fce1c54340851b06da10a45414965862a059c66d470f93f61d92312c5d90e1e1892461c4a914b509867558260917f17945e74811943622fc2678437142516be2d78835062a38540ae85e3179e05a430488c3095212ac54e89691422204453885e106a610dc26188b3025207dc2ad846f169a2822461cbf3139d20d618a81670611208624f87150e0203341b78a0d14262292409c36d0ab628d22dac37114d116ce2d183de8b5f178c2d7815d179e16cc4a6843712da0c544a1833312ca0dbc72a45b38b6610dc0ae8bcf0c0225b474a89d68b6710dc0ae8315179e0c240b381550c0225b470a85d30b6a2fc44fc865b0b66127c26183528b6b16d4261835314ba20422dacea7093d16be4b685af106a204c41085ff1b4516be18a830902ce057470a8353098617c42d7896d0b6a29aa2d7c15d091605a44b685d314de16bc2ff8e3514422a24461870b206929be4b68a6b9cea273a534c36f14e50d4e1a983da94b7133c52d4a678ad62b742504a5f89562a9a52ec5ff0956347a143c50d050d296e21b85950cb6296a387c70f08dd296e601849e94b31bfc5e548b9886e22e252bc333139919ee33d86c883670dc456c81b2949319d43254a27973a3afa512c5e10ac522e62f081291171284e2f08a129173131445c4a13825222e24bbc489151522e6750849e8d371a6c1fd447f8bc233aa0aec8b902ba11fc4f248b982ba27a40ae83151af627ac4ed85d3086e133c7f689c491230adc2d64743961e3a8c26e456f891a2b422b4c2f3146505760ae82eb192e11fc2b489f1099622e44ee45698ba6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e6e2ff8aef15fa2c1c16787ea8f271f4c3a481c915e91d2625987488de3025406380c50c4216942bf85ac8b33031406385a5004e08742cc8f628c43031437844e3812a027406282f50c421e4c27186f18afe1bc2271c4e30b3221223c9c08f011a33347af8c788b3314cc2cc46f18a0e17942a78b2116b11886519832d998e0bca192c7a90ab21e8a102c5c30f25025604a809d817200548004095840a027404a8b4d0fb614cc30d82c9018a022c00a808f004e023410b8203193632cc63b8c2703b6096465c8237065a1ac2102c09d012a0814192884f0fea2d144028323018a00540138217040632e41118ca2864b081404e8095169a14cc2ab80c5004e211c3f98b4510060c8c10b8cb8840b027404a8b4d018a00540478027011a0af418682050fb614cc2ab87b30fae085c64d409d812a2d340618025002a009c04e85990a661fa43cd8137040604a41924599818a031c2d280c5004e08740488cbd011e188204ec0c5004e0874048808f013a166465e86218de2331429788488b33186c0618091004a023c29988430fd204dc2ad879b0252317c6358c73051a100c1a885670b321884477409d90aa14cc3f480c3004a04dc3cd8129044e027242ac02501860314013821d10aa04dc62e4855818a009c10e80c7018611ac660846304ae32fa36ec5e30b860314013821d011e023418784e30fd6212442a87f90a660cac65c44e3940a0314013821d018e023c2d284e30dba1bc429987e9109e0cac3fa46f19966159c66246dd9992159c67e44e3818a009c10e809119ea31ac65e8d65059e1fa20abc17b03a502762d48c60812b12445a680630122022c0408029002a023c0468157140a30b427182090dba315c60f8c5f18de31ac24c840906a202541aa83e318e60fd460d8c6707920e1a04ac28f09320bec37886ef013a4694856865f02ca058c04a800b0d6123e62f287e68dbb055c5028c2d0a5a022c012808f011a11ac61a8c7f19a20bec1478c650dba43a485088f9124a32b40bb817f0b12314a632c0911a2a0d442018029002a0e5c1d183a7070e3412616c4e318ca11ac67c44e38bca138c3f3c4f90be1138e06380c309c5055e2f285f3011a023c5e68b4502ae1f9c3dd83230f7d055e00a80270406023c664808b185a328c12c82c9018a02e40128015044608b465c8cd705c60adc05d8c65050232340ab831b02363122663c7b7011e0234663430b811e0234189830a998f0c441854001836205ec00040e18116331c0708c2a998f037406d8c88985330a464e825d198d3d7e17d8cf2969b023463c808b185e031405c8015011e009c7af8b450406329c5a6827901760a04648831b02f61e7a5a6cb4d045a33627afc0c5004e085465d80151ebd3d8e689853119753d7e1118203194d306e06380c515a20e642d24abd811e33340488d0b1a26159c5c4884894bf306c52f8abc9ebb27940fb89469e7f43cc5714efd8a022802370c5730dc1299e2ba83dd0956299a754c5df1d51381e731872f0b592e3e7038b8e94db0c6c360470d80321c32518c1bd0611257e4af8a6d047628c258acefd162a32ba77ecefd044a08847894efd9dfa08ac79f4f5b80ba017c0318c689ea7184c30a819e804300bc013802100320c5470e4d4b81e606a46a54f3d8c26185c13f40e5808e039279cc05708a93cc659d8433207d0bfe19582bb05fd1f1621b87c49e4b175443e4f23897e116a6a7c18102f2353a150c2a1049d35ee2ef820d1af53c6e208839e9e0b3c1478c8f8d043e3d32782cf05045a088c7994f059e12089c7794ee986da004a521c77f14853a1e6b28f671f8614d47ea4d659aca3d6c2978f689acb14cc2988fc49aab35540bf81791ac935566aa81811d0d3b8e7718d3a9dbf3b7c697407b803601ea772cdb702f6371a771cdc902f636e276fcdb502f6370249dc98703ee24ea76bc04b199d28b651680d49da708946bf4ed19d420d12765c21b042e0b940f74ec9885221e2762c319033d07c60f882469d87052c0d381d09d8306a409f81d09d4f3a9c61c4ebf827e36c270bcdb11c2e11ac7054eab876e0eb47364ea788d6314a70fc1ab1c3d3a8e1c3802d02353a8619f87409d3b0a4c33b4e95877e459a748c35108060e5a73ac03500e924b600b892c981b06fc8834b03960630346224e71810e02146a8492d805a0e1a163c02f005a0b1a05bc0ed016d242e4968867039e242a14fc881099622220f5c1eb053e0852532c21b019e441a024c0490241105e20b835f0479243e7388a65114607144874e719ce224c40e188ca9ce3073c0e4886a825f16040974e638546086a3b4c4c50ed1398602c82049cab08440fe4e51896628aa71ac6ff0e4613ca269c4d308451dee30b84568c6f18dc3bd4e33862e4582715cad108e23a424fec5810db11a7e2ed89fd0d3d300601b80f502f2037c0b08c0100e938161df87269b9f03d40d381608cc300dc3304da989f229aa581c145027e36a23e8cb030fa12c762c090148fc717644fe84948fa31f8c3e88b1c9b9b1dfc19d47d189961f42676c4b10b252c9672f8b2519d936ae09f8ede83a3037c0e8910b00e9368e25f9032968704ec5a14d7b85760c7c16b4d1f8b020ac42d64d198252394a686c37b149508de0d882368abb15cc2ae4d038ae63afa528c57314a12fce2c18bf2953b181c54e4cff80be) (ReplayFast.packedGroup 6 0x2469d4249849e2b9412442898f4a0a2229fc5410a8e174214ac005220d0a2601582148217042c3fa8d4482170a14015810b049e34c41478d3682170094142801f051200b400b802b163e36bc08582170a7e150a085c02d004a007c00b8daf0512042c103cae5040e0c3a144cd2f003e0a546a28005082a0a223fcc1311a4d1f2e3e58d328f7f107c002829d0f7e1eea3f9c29d22551fbe06f814b00e908fe148823e877f03b403f40f78452350a002c0051a660efc60e80e1077e30741e783c51a7e34ec22f80f6800b350c002866f844e34ba1dfc3bf1a85133606f8d2a877f00140bec2291a5d04ae69382cf1a6d03261e18f1a8013407469e4005800a349c05e80cf0012307480080190f4a0852004c0051a4e033c69a80c905c62c82002c12b183a0024002412b817a1fba002cd43183a033c1178d2d1a6a2c841718d27000a34aa07bcd41037e118c69340c99a5a08bc6a14009827e34aa002cc1d01be069406780091a8a03241178d2d164225cc0be82c90a5a34ec1d7846b1a8206f469488ff099a04ac337900f1a721b8c3248075000a0e5c20189028193032460e4009983a0024064c2311a65002660e80df01ee34a40de8d41081a1fd40d280cf0192030c02e8b1f045e34b469a81e3164211ac4b982c905ca0b7c69d85410ba2042c3d98d3923a204ac004864282fb033c2a2896081ef1fd460e80f71a76102c1df817c81ef307407b83bf83c61fca07bc0f70fea30740be84071a7a1fcc1af81a501a2033c60e8b21059204ac69c83bf202105f607b8085034a033c0be47f5852e34da3f9c22f1a591fc621291968fdf02dc69f807f078a118c69d407b878a01ec7f947eb835634da3f4c10514e11f6e69e84171a751eb623587ac8faf03b460e87cb8462350a3dfc0011a851eee03280eb01a91ede043828f21b50a26144828d1a6647b469847b383be23ea3d8cd3505c6349a3d6c1371a4d1ea6696822d1a651e961718d348f47089c6a147a181c634aa3cfcd430446123c696419b8826066a3cdc6211042228a310c62111251e560a18149029636923c9c86d11aa04444a14787869a23ba11ec41f04791cf625987948de31bc478c8f4d044233ba378c6f10452088c65046f19de608bc65b46dd8dba1bc46158227184d1bc611482311aed1b766c68ed3186d19f60de90928c43222c44645518cfa2c4464c44ef976e23b224ec1e703fd0cf605b8094864b03a45354281844608a4658427d84fa3ab41148c8284fb08bc1118c84813b2c0404e8c55044a37b204ec09d044e310204acb150502025413e8b150502025464f42b78a2a2a02140cb15045a08bc1118cb484fb089c64d4239839e0cf4277421d8632047a070c0eb00fd02ee58b848c8123290c5b3402987ba15d413e849c800300040638029012208f204ec22904623782048c0c700520004808800107860e6200ec5c30b9a1522000c001018a02e40458025002a023c013809d003a08a411c8621012227fc05d828104061d5c08d80e10f76087415b87cb1bbe0bec6f242b7845200742f3809d0172031411c809113fe1d5c00a8025023602ec2f88027011e022c140820301c208743108af30f76023424483250ac2056c1d7880c843b02347408a031b6a05143c340e1818a009c07082168123007404e80b9018a0adc117823100ba02440458081002a023c013808d03fa08747848f0f1d1e3c346b78f01042e0b8c2018351075e03642968e3b1e160e5c0d7828f0c7908e61178231003a179c04e80c5017200540478027011a17cc11c8551056e07f47478f0105f63c2a2a8c2310116009400a808d0636046c2a8826d0f7e1e343cf81c31b86358c0bf8e828aa315443df4589941636ca2a8c015004a046c117808b011a1e343cf81c3065b357c73f817f1b7d08e611c830d0f7508e6117823100ba031405c80910116020400a808f004e023415b81fd043a3a3c7868d6f1e023c3c171840306a2036401a8e3b179a3c2c3fc81af01ee1eb4147823921310076196801c843b031405c8015004e0adc0fe8094803b007406180c7017203145168025146604dc27282291e9639242358f44813b2d146634095845208c41178ef08003025410e80010afe179c04e85f10aa2022c0128015004e02340cc85890d420484228852a8c430af470a45998a66344a2a8c7db002a009408d8027018a085c2a8879e8b130c6c3ab430d811e023415e830c8aa3022c0468b4f16261582185c17f1ac1000604a821d0a0e2ff400080e18b521542000c09d0bda022c012808f011a15fc5bc8aa1140e09fc308831b0be6162416f80e111ea2c5c3e58c49188a30746218c3d000230ea10ec0950c42087418580c50172331c15b430b8b320c2c3db4599812a027406380c50666178c36e85a50b322af22b0cb551dc5138e61484e3184a094c61544e384aa096464f421d812a0274663821d0c4220142cc8ad1161e13e406384658186137210ec095013a031401384e30de2178c10e850717f1087658784c3140a2b442389049018a0054013808d043a15fc27c87db0ac21cf43cd87930f420c2c2328e228f2715fc045808f0f261fe43f784ed0cba2fc43d6831b04fd1e6e586853315f51e4e2bf830b19d51cf6047808d0f4a1cf43f845618f3613e423887930fc215dc2b081c90fe20c2c3d845618122023c6498561190d)) (q (ReplayFast.packedGroup 6 0x32a438186330c6a0ee41de83ff0726156c04989f313de2f74550466f9396195425284b513ae198624384fc8b1b16344d689f7168a2624195858d135a27dc5a2898902520aec8a0869e8b1b19842c6466d8ba615542808579201a3ba22c6c429137a11f44f98429137a15644fb89f30bae1d444e58429137a16342bf83930cda275c1b584b522823cc2336c48719160e747e4458d939610a44de89ef0ba614042bc8ee90c62163425589e08cc327dc19189cb085226f42f2902d13ae176465486fd1fca4504825465f91d6181c5b08b771336056c4f043a187423b2a32ac4f90caa2b444fb4655873227cc32a861b085226f4394839309ee109c33085590cbd19862f885e713120e644f983930b4a0a8c2ac820d1ec1197e2d685f10bf2302426385e7135a2e2c7d746558afe16044f789cb129a10a44de836d0caa0e642d5842d13e61ca42aa83931f6e3e5407d870d1b2e398412e8f208cab121c4eb84b50f821c0c31888128c7b178c3f346218a1e093a23cc479115629fc23e88bc8c3f021c88f461d80ae114481281208b633af4724813f196d151e24385f88a87140414a42e580c60b922a0c47301ad125619184948a1b12fc0d18199062a2fd2278c1ff040616048cd44d58352074a266c1470df510d60a28c0088471774384862d0b61107e3b09010883726e4207c9b106e226ca205c8e913aa044444241f38afe07ca032c26300c90fae07a8660872f101449b4367833e013c0ce435d81fe05ba009c9cd09760d9c1ae801312ee0f742448a91116213140e2896280270d9c1ae84bb094a11c4009839713c60fac26289ea87f71d841ce43eb886e1f1438a87130d161c8c82c905b15990e5e23888c5053e234421b87c518464162009c36706ba113425d84a50c26004c52588c5053e23341b68112802715d42388a4b00262884565836d07f6140c37b86810ab63ba2009c1c5072e2b04281836d00e6156c1de865500250e5e1ee84c516fe3f6a1b3c35d089a12ec3098471159e2abc5638489152e234c26d81c5098a10dc27887250d16416456a8a4b15a60db476d435d9272248449483dd097624c4252847117350d56264883c85db22244c589eb18ea278a172c787081618f212dc58104b50986130851885bb0d9c1f3428185023dcc79682211a490a061408cc5045e3bfa14ccefb045232b214ac37100250a460e186ea85132d7c1834257896e2452124c02d0036046a121c11111c9083e4e7811111c5016e02d8d8d1aea094c6c3420189962aea0e3c1bd083105f615e8bbc82db39f4691813b1c31059618c834282c30c64188816c8257179c4aa82ec822712ac2ba83dd0d361f12081c5bf0b821d4a07bc23b05fd035e2198371096a110203dc3150c0e1b02035c6010baa10d2034c6210f360c9c195889480b7016c7bc82591e25016e12e82551e0d0026855801b07cd001606b8d43000a016c1188c1c800b34cc6a18009000a0004034806b1a5e040c2088d3b0a5e3514210807a80d701a400080050a6214cc6a28d3b053a01aa034c05b183a03dc034817c81ef000402d8c1d0012001458f8229045e34bc6968d35232e451c0f182e508020b7c26687b31a72104469d811301ee34aa085c1ef042d01ee6a0846b0f621eb202dc05b1a76002400280b71a7e118c3fc405b81da016a032c04b2329016e02d8d450f7e34cc20f8d430002019400280d5054619ba02dcd4300b614b42978d3b01da01ea02dc05b1a5e1e8c3cf8d3280b7016c3ec83bf223634ec2058d4320ce34e41d3834d072e1b8c0768063000234ac00289791a620a443f5865f0f421fc4699405ba23634ec2058d4320ce34e41d3834d072e43640318585000234ac0328009000a1534085804b03c600c4286854900b617b4693914703d606a46998d311a6e1e843db410b8b0a446c2a68d43077e03b400080050fe21ea2081c00501de465a07bc13f0f6102be0d6895a803f03bc3f9400981ee350400f8d3b0012349c002841308c602ba07bc0091a4e007c2358d3a815f095c69f406f8826095a00fc01f00de34ba00fc0af183a007c164802b09361f2a057c02d07d501be00f80090255007e208802d20220f1460e87cb0012349c078802d003e0a7414d82991a8a34bc69b8d3120220f0c6a18531041e420c1e2866d183a0b74037401f804a001430e40098012007c699829b1a5e1e7c07b8c1c803f1e8c6978d3505c60a52004cd37020634a408280f10056002400f90ad0216108420d80af1a81042e1448d2f004a350c0028227045234cc3dd8c1c815f34f40b282fb02c1007e00481031a5206c4042810b051234bc03080af0846009400f80050802035406bc0ef0fae34ca057c01f004a001406b912a8013040c69481b1020a03c400f8025005600146a2800901ae03542088413081e34ec6a08d3d0c46126405786ef06aa05861248d30815f104c6a0840f1a7a126405790ad0c3e058426a81c71a5500266a28009020634a4042810b03620a246978061040244e484182430a62350a121c2891a5e0414081802b000a0924698835d041d080620584070fb5002600280090bda441a004cd45020634a40d882891a5e01840838105021600b400b802b163e174428382491a620c3c0ee82fb00121ac412182510ace34f41008d2d200e07dc6a083db0c462932004c085021643a48c9840b080e) (ReplayFast.packedGroup 6 0xf743f646b197c631420edc2951722035a01fc03f04b2076c04c91630d611fa63f481308fa30c641a4400d8fa200322dacf271a3608847b545ab8b5616d23e8c4290fa1228e03390f8914308847234895a05a121c2e086d484fb09f475c8c9904423b1a449c55103021b72446c58314d9222e18f8b9d1fbd221e0ce895d0331215618d827a909f11443874849845632fa2e4c5cd0b8617242e7854f1bb20072423c2bb1309210e6068b0e907b12fc22e47538b7e1704244875283c7142c0f185248fdb29442c4c7ed0ab90cb619685889043248c26789308837106c4e9836b138d0cb6196818102f235323f8cdf30fe2276a409c66b0f35203682185ac900b06640ae90629007020c0448d588ff315e45d346bd9d9a36340bd8e9a86eb12ec22e42379fc2116a0d8c1b1046e0bec35e90a102c50be621f804506e904362e5810c82ff05fc17c47f580a2080a3f9c451023d06d652e8d20835f1fcc0d781a9036a3a123f9c7f3034e06c471647f39c3e386a144c289061d023e0478b368fe3133c4f547eb899e2b2a3f3c311060d1f8e8d082ee8fc33f047bf85671f7106de0d681b71c6d1f761a18abe8fb7021c0418d808faf037c06c8d668f77160c3dd8bf3148d09862bd82a903ee09823e5c57b0af225023e2c5550a023ba2370c5d30dc11efe0a08c388f771eec29144ef89de2762091c02d0036048a3ddc73303f614aa107c20f10fd1ede43a81111325043608682868f673f9440c47b19ba230f41188dc28f5b37445a18e368f53279447381c913510a3e149828f1e5d108e2118a63125e070c46447a5920a073c48b446d886e133c23647a387ba2e023d0c43718661e2a0abc1a702ad11162bc8444802712fc0094435834e10d23cfc5d917c91e6e2bb8b288f1712ac3e243598c0e0d620b4c51302d11e1e0678bee8eff08944ac45e9897617a2192c4f706491d8e06c8e74825f0ac4097473d82f2373a384c5810e111cae1e78ac28e2b020c7384713837641fa120c0e90481158e2ea856286b318441ac41b3896a06ca386c13d15491c2618b8aa88dfb15cc51346eb8622355a35fc35706c2116a339c1ff0406079479e466180aa414a0abc0db02ad165e1d3878689e706e4311859687f716fc2e685c507f513c608c8117050d108e21181c5039e2432211cb9f11410fce278828287a710c42e58e57088106264e583d313ae380c211818913d212c435f8661135a221c0e783f31c6a2cea211c3d313ae17540c489e9139612c435f8661135a1e2c0e7888687e706244f489cb09621afc1f98b9b13c10f4e33089ad031227a41e988eb0392272c25886bf0dd641744de84f30e421cac7f286730dfa1cf48a882a5129a160421189f70bb244ec5f244238d7e124482489f30b0a0e4c2ac84228dfb06246fc89e887a7221c4e586bf031227a42588661135a073c279872b0ce627845cd83d322a2253400786ef8b0229b2375c661135a06244f485e30bce27dc4c480918996024234fc55b0bc20e4c280820d0a75198637589f7168a26242ed86610b0a06244f486ef11d6221c35f84cb17422f92330cb450cc119be10b89730a161492330c66f13de15fc3308b79154216b48a38e950a9919864c4866f13de15fc4f9820d1c0e347c0c489e90dd627dc3a886610afa1afc2658bcb0d3e2f042c946eba09212444f986ef11d606244f48b45161e221c4c48e63181a071410681291c4d19be35f86eb192e1bf44f9818913d21bbc4758887038a0bc44c4820d02521c2433785e307b216cc606821b1c9d1c2644382f1131204a437e89f3041a06244f486ef11d607142ab85ef0cde0f642d98c0d0436394a337c5d30cc206244f487510cde27da37ec5d30dde23ac330818913d212443a889f7110e0714337c4cb0cde25bc51546eb831227a44cd86eb168a262444384910dee27da375c9f30bba1bac5a289888dd7266c15d89f30a02294c2e986ef11d606244f486eb0d221c5451189e08cdf19840c489e90cde2d142ed89888def04a434d46ef863206244f487dd0fc238cc1a2834302ba0ad44cd8aff05e2262444381290d3627dc5878491209230344f98e630b4208340de8e4a8dd710dc4f046e38b020ac42788aa88d8317945c48af316b20a8c59046bf831227a423d88868d3f062426d469b86560aec3f1409183920242337cd1f0b0a33da330c18914bd197e4838bf722a112060e78481169519562e986be85b30aec16c46338bb20c8c857877f209517a62438456820f121c09880fd020e1b522c6c1c30675111625a876287f312f427e43bb8a023aa20c4c18915a20eec24389d68777221c2388655031217a44f989cb085226f41b58ca907261c0c31980730ab20eea0c4c8870caa06244eb83b9897619820c4c429137a120c4e584b506d617543a8858d13ee0ee44d6865f176223ac0e18111088a2ecc37e8707208a19a40c483f91752278232fc9cb085226f42b8857f0b0227bc1b6865f13ae12d42418cdf02d2456232fc9cb085226f4243839913c227cc255866c877319541dc866f0c26198447589d7023e044432f466f877223ac1888607085226f432a87fd13ae047c4f0811109061e142678e1287730ee42b88bb08b1b16344cd465f9396197c47583bd129a025c3c78004877b160480943b98cde272c21489bd0caa12f418c84fd08e2121c03989d706d6))) (q (q (ReplayFast.packedGroup 6 0x15dc4a646d18ba61b42542cd551dca0012541c561075e2d4203cc07907bd2a0660683d894ff06f41ec4a7d9606370c644813b1c5129ee09d80048b431b1c2d045398a0214e253cc2a5227516ee2bc85ba94eb174c77e4a53896a2fea4f0cb2713c11e663cc8a5318a927a653a89e8854f10b41534a7594ea33c41d78fa894eb0ed41d38cf294df19642a045318a6214bc7a84201840229ba539c5d31755227e463889e94e345bc5604201840213145624a6f84022b3208ec45102390a6e14d800294c7216c195886a865b0cb45a84a3982f600fa3d6cb2f04422c8a3ccc7ad028a3afa092ca83024a1e6451c48939126027252fc56116a20ea46aa800514be05ec6db4a5f9b8e0ea46e44a5d9dba341c09f8e6894a72d0c638432d865a088418545998b3232ec2978cc4949b3bb468e813f1cf1291e24d8344909321245988cab044a3c42424cf3b10923be22ccc5310b3128ee1da8a46859f3e8472f82cf1e951f8651d87e1148f0ea451545898b122d6a521c037006a00120ebc0df03ad159e51d8567074e290a2b3cccb1a12159c6804a439a16344c2b38ccc9477345c66985671a4928e60928b6a945b3f647c385671fa128ae7e78fc30ace3e020a7c073029d1cde0fb8736944f2bc47334a2386de39643e0491f895a12ac48f490d91ee0a1c4864a2195be32da507c5050b0e3aa2505cadf1586068a502c1331185280e05f821a94030f2471c49ff841a26aa4fbc1f710d927ce258887a927b07dc49e49ef875233ba401cbd513dd1c4630286ee8c1f181c388446d8bb211b21acc60f06b11a7604288028cdf17fc34e412b85e204aa1aac4a706a90fae14d866e829305241f54029895600a2482cdbb120924868a5892093df2db447249e99f5e33ec1d48fac93c30a842a649d7939212d44ea49cb8266452c21d86d4937b16a41ef46a9866e1aa245ec4cb117926b65d284dc86173b7c6a7830b1d01266e26c83e08403133c10049898b0e06223cdd0671c7113ce113879a881b103427946f38de62f1c470494d857625324bbc9b1095626d24b9c1e303f925be50681c09227147c489496792aa05f4177473186362d0211ec23d0e620f6a21ec2cd20d207f421e900a8fc717ac3f18a4e92c7033c3f4495b8a0e2bcc1ab8cdc92b338cc16643818b46057a1bcc3790701190625886410f3d1ff625e90328703141c1c087fc92af0b843af412d825a0bba48dc2b11609095e12b82ad0fe9167e10b8a571829084e2f6859f0426152a48ac5750311231e48581c30392231a489c4490ba1079e2e681e6922301f456e852a83cf079c29248f185363b2a363c5eb0d8d233630388cc91d715e42b98aac91a715e467648bd8fd62ae245cd1b9005e091a44bc4570792116a1a3c42f01de0d1a409c0e914511b8e18b86e28ffb23ac48647f5884a10ac06a47738dfe1502375c6150b5909ee13d87f504fd1ac679c8456883f104420f467d949e10840af465f96c62554177421184222ff2329c5fd0ee512e609c8d4a8743161412bc6130b59068608389be827b095c48984b7095a29f2083c107168a1ac4083813d0bc6056c0c1c3d911a606f471986ea827b060c70489b903fe04f20c1c6b1020e181418b83a10b021ff40c18709025e1e1c12780190ca5060e35881070742160430283170ffa12444dc898f0ba622f40c18e09163a12943d388b5026606844be89b510f237dc45c43a18c0a1ac437781ff1372382430286ef027b210c49f897d136a21e40c489b103ee04a41ee8e3e820f178c3588605027a16cc2b48a4f092212e432f81070e86081e15e81bf037a081c1774107857a178c302848709b23ff408382ef0742081a32fc15b02b912e615e86ef17762b944bc8b8d05dd08de2e98a00834323c448a413d827a06844dc8491133e197c11b84b90aae26ea25cc93f03ee0aa439b8a93097222ba32fca3912ae225c51d84b9839e197a006c92d0019127e2bd8ab0846f259c5468813151d06860ad86b08307380c53a8a8d150a283c54784ab07ba10dc0d0413d8c0a1ac437789b9027a23744cf89b70392174c70189b11bee15e411b413d936a181437788dd027a263a0adc5e3205904f60ad84b90c0a12ec24386ef133e26c443c84fd086e070c26184d90cfa127c0838e0903121c6c1ee86691d4a388409e818291e3244448c88f1123621741ee8129041a39324a6c23b16e11c46377815c89471c4425149398476340a45cc15b117124de396862f1a0512e625684b914e5245e48b84b9096629d248bc91709622442498d0630d8f13641ec431f858e0e1a16cc31f039e1b1c16c492392aa0672490c89b0339234e46983d8846f39bc728400d801a08da047c00d011d0436006810c8cc3003433047bb801a1eea278c00d09e10a1e0068286803f003400f490d801a29ea399c00d0e6524160068e1c8b4300342d0489d801a22721a9c00d06a5240e0068a6e91ff00346e542e9801a0ba247dc00d23c91b1600686c487e300341f848f5801a40ea06ac00d01a900c6006803091d700347f048d395320f7a466c06702d123260888878918b12341cc48bd8af215cc53c44a985420f7a12bc4a904ad1cde39b8b5a834314140d046b18d6226c2409c90703ee0aa439bc8130e6d1ac635889b283430aec2ef869103421d1473246b1937226d41b885790d6122ae5ff83988fdb) (ReplayFast.packedGroup 6 0x3cca13bc3c30bf1017e0ba804f10c2065c5da82768073104c01d800100be051c07780df03523b048e88643007219dc1428f4101aa0c840de89251d25115623885f8882f0afc1e485f882eb05d408f425b84b618621afc71d14810afe15f817508f23d2215fc1750919091e22f84631e96468c724417581de05d4123871d085e29ac20a8f4b057e1cac52083e114490afe7a58f4508be3d22123c4891ffa051c26d829f1e9505d622885f8828f051c75e41638b523cca0a1ce951e89046e12a825d1e5e050c7794101823e046c0808454828f03bc0b18cb7028e392409c86ab1bc5051e0b18cb702ea378c0a381b19e920f3c077807e82eb058c65b80ef0d31058e0ba806d02963d245af8f4b028a378c2d880fd01be06c4749824702c6047c2288f430076046c124804f1af205ec1cb83e71e8d058e5f3817701a23a4c7a580fd01be213c7a1803b02660b240b18b991c1e35e41cb91b91e8d058e01d81771e8203440678e931e9606b406f805d089e0afc6bc819f072e0c6c0b188b91e8d0afe0bb8f41019e06b406f805d00da06540b18b6d00da079428d82650fb9091e0368b4c836301b44aa85b082eb01b40a58f4916be3d2c0a28de30b6203f406f8bb50b9e170c2e681751af200d40d882c9057a0afc7a0884f1e860d7c14689630efe3d2c0d680df02f63d0401a8f4b00ba058c0418247054209447a78099052e438a1afc0fd176a04c44aa80c31d2605ec1cb8f4706be105c330854b1de60a8401f8f2e85f703f44278f43006a01b41d18a41072a1c7c4aa8f4704923a4c0bb8396836301b40a28de3229616c20bac06d16be05146f185b101be01745b5914b03763a4c7a080cf009e3d2c0d680fd05920af415f811b02ee2db40b1cf2f051e0bec042817505f602140b181b1215a134a5b6c24704ca09a428d4b6b8b6204140984b5f9d7a2d7c65b477f92aa3a4a1dbc3b71e9903be0768cb701de1dfc7994b6185163d025afc5b1028a468c6f14b4d8b6205145a64b55a03a3d1a5a6c6cf1bc5069e0d381a91d262554724417f99a632040bf8c36913f377462a82211bd91d563aa889e9673181c366906484bf0c8c12f449788f6125a55cc0df0e09232646e88c9136507560ea8848900f132c403879e872f0d3c1fa83971492026a553c47708e6220242ac58110a9234e2e988d28ec318143b04a71900638aa014c437005129a62618a4e8d8700643614a63a0d2298628385e519ba2c8406982a320222e220b2c2f102c9197e6e684948bdb15fc1898bf30bce167c32f43798bda181c1bc82bd0ebd29562e989b8929f303c4cf41f983f607e40184633899618ca478c5bf0b9a23c4601493d89de001455c894e844b24f41128d11044e32ea112c231044a3d8249ecf9519b208a479b46bd95062d4418582250d7921665318858918f29a4463823104523cd2463ccd7044e32e23c0c0630112100c86d40498346067c07f80488efb3d740e7893d13511d5648588c7038a298232ec05900a62e12125c15d0495050e0ff857f0cba2ec43aa41418282050c64c465d82ba1d52312cb4d074e0ed464844af88e6132c25784330f3e18943bb877d0dfe19743c08442917b2dec19848a18aae140429d47bf99d2402a3cac8bd14e119ee0999107002e02f480041d5914207543ca821f0cf6118c62e4795994e118c62d41d583aa08ac1128b388e1b2a9c3ca87bf0e1a051c62c47bf8f2a1efc61e47618ec208f2450ca5508c638ec4508c60969f1e9436e85510e72027212fc2a904bd2d3676c83af191d2d2e80b8a6a81d716040754b439eaa33e41148fb2966f247422c40eb826a03ac03f4a7d91261e9442e4a558cf63c3251cce6320911e9653e8799013a154411882270272317230fc7a5038a070c52a440981be28e2146cf4508123d2a0eec1dd051a187a598c4890be92ca652b9048805313140144b27957e2ad42724b238afe0faa1bdc37b12e92c7e2c389ea963b17b45bc8aa112b6016472a4b158bb22fb431b8be0962709647ba4b1187f641ac2914b0d9352073c4414b078a1a3c8a580c21719d2042a469c5d513a51da62e988d2892f125c5be876891fb23f40c4483783ee24fa2dbc837209a2aba11bc9f90b6e08da555c1f712891fa612486be8a231fa4288813082570af40958aaa86cb0d941f34aff890e17d21b7c36f13812bf62198a528ac711d42b148fd886611d447e4afb8bfa2f6a2b1c4330bba158a418c5d310612bce06780d10b491bf611a86fc94e700bc5ba457b8af629ca578cd7f0a6a365a577cfaf0a6a3d5a572c8d9047623523d9c8390f661cb256ac4cf15992aa62b98188922b24544e346b188ae1ac475184548777155c1dd42c185822aa248fc4a7123d2b4e3a9905c894712b4251440d852e1032172c3a705c9231e19a88c6959f05dc10748f191e20bba566c43700512b2e00c8a4695732ae44764ac7a02e023a1a9c3f106a5197e15e865e958b04ec7174ac18b0e108a55ec7e30b9a2ada3c3c78704950a0e20a82ca81d703ac1414abb837a035255cc09713992ac64bc8306955f11ec63e4aad8de240847824299853208bc1118cc0955317ac096467b83aa32ec10f8cd884bf097c33d8e30926f24dc5ad4aa5907220cc1dd410d8b9a0432539c1f714e52a661068d18952f08340948e4495233ae4721813f195d2a3e077842e929b)) (q (ReplayFast.packedGroup 6 0x6b404480411bc6036c0c083f50246069a01ec08d00160104027803d1e46183c5fa404f82ee002c0778cb706be013a01ec00b1e8615947a3814715be35e41fa88b280773d240058f430aca3d1c0208de3000e0194749808f011210140d6801f007632dc045803c811f15947a3808900163d0c0038405035a007c01d8cb7078a0472045c1bb176a117c44d8f4508221c7c1cf836102fa23da032c0f502f21264266805f8cf21cf201cc00708be06c200fcb611e6616a47a782971e81002e0059067196e3d341d781428017002c00f8e93011a00e40dd8157009f15947a38007080a06b40208de3028e03bc02e803701be01d432186490db619d4057860b050a074c06a841508223d3c7a283511d2213142c583e88073001c724846b0285007e00385651e8e01046f18499086a055a005c0411bc605dc0c082411af1001e2b28f471e96001c2018f45001638147a1400b9e9600e42b28f47000e100c7a284071e9e002c7a480411bc6013c65b80370fde192430586450bf6190c34b80b3080203bc21f834f06e60fd41eb83d51af210d40458e93037a023c06a801f1e5e017c799817711e61ba4779404f9e9600e42b28f47000e100c7a283c50bee1ca201ec0411bc63d2421f85651e8e051c72480f315be075c6bc400b9e920e8c393817b1e85001e01c8f49000e0edc65b827700723d240bd8007800e3d3c7a081ab00723d247a585651e8e02240208de301de002c65b803701be1fbc11f864905160a3c3058f33011e00f40de8d791d2609940bc8149141a3d0a005c0071e9e3d0401c8f491e9615947a380411bc603bc02780a100160a2c1478f33011e01940de8ef31d2603d40bc90671e9a3d0c28a834f099a0be43148664814300e47a580631e8a3d240208de31c0a0f1438f8f43124e10fc405404f81c6058a005cf4b000e3d3c2108f41035615947a380890082378c07791390cee18ec341803d1af2022c023800b02ee05e40508e9304a206f406a829d01f23cca005c1ab0aca3d1c04486770d06051c005403d835601046f181470302002e0278162800f3d040d580391e9215947a380890082378c14b80071e86002c6bc803d01b603940ab823f80ba08fa072c0071e8600e47a48f4b1c0a3d141d58f4c8017001c7a18f4b01de2ed407283a308262834005824081cb3d0414b81ab00723d242b28f47011201046f180e5196e017401b80df047f41e43f740e5800e3d0c7a580ef176a104c50682410796002e18d85811fee10ba003cf41052e06ac01c8f490aca3d1c04480411bc6051c1b4843f007632dc005800700c63d140eb8d7901ca0e2441e83c51015075e1fa864e801715947a3808900723d247a081ab052e00ec65b80411bc6002c0728d7901b60fd40d3cf3f232503961d18ade801715947a3808900723d247a081ab052e00ec65b80411bc610fc1b48f4b0016036c0718d791e66011c44c8f4d01ca1b4c36d85971e8a0f141c583251de614ac22e82b681cb15947a3834f0082378c17c85150e963bca005c5651e8e02240d58297007632dc1a780411bc610fc022814721b6464c17386630dae43a4341837307ea35e4023838901ca05dc128804f0df63ccc0058953047e3cba01dc05d0766037c83c803a80733d2c01c80ef1b51063606d80df144235e20bacadf1af100e61e483a30aca3d1c0ba8f450806018c04480411bc6051c0778f4308260f3c65b8f4d01be47440008643034e19dc14280d5037a06fc7498e4902f200e20bac0ef083a13e48824123828e1e0a08ec45f1e89017e0a3829d1e663d04027c0e3105d01060ba8f450822063480881751e8a0474027804100be0d843fd8122831b10a402f417b87623d3201dc03b0fdd05d602782471e9104760278f491d2a091c7a2404f823a013c0ba868f1e8505d6077805f0d5632dc0c68d79006a0364273814709f613e475e8f4b035a0a347a38405069e0fd40bd8e9302ea075c155811b0dd90aae07f8f4700822ed41f281731e820cdc79985a9147a0c143a0417581b2051c0ba417b82f60e5a146c11d009e0e520c6c0ef00821d3208ec04f0082063408e8f42831b017c75e84f91e9606b407786ab196e037c146804f1e8a018c2738147075200ec03a8649221211ac3058e4903ae03f48a581310f221b1c7a090db065222c2027c05f0082121408f4041976a017c0208d7901de013c4514157a0ce32da020c1571d26063475e82bf196e01047a1805f097a2ed41558f4908a20f2404d42ab81b205dc27381471d2a3d141d68763055619220abcebd057e32dc0208f4300be139c0a381570d0e44243b183a30c3a0edc7a442bf808209de8338f4281371dd41c140418082036c75e404180be01047a4809b1c921cac0bb84e7028e32dc75e84d502eb1a1c08dd10923a23d3204dc0411e92017c0bb84e7028e03bc07e91a11e961a6465b8ebd035a074c343910905f61d8a020c1751c9205dc04d8f45074a01041fa85651e8d0106020814701de046c34c8cb681373af4020817700be139c0a3827701361944155c60b034e074a0bac4631e8a017c020817709ce051c155809b02ea1942155c3f51e8e10a41ca427787ea2d520bac60b09aa3af208dc76301b20aaa02fcf4d00be35e40ba8177082e3d0c15f83a3028e09dc7a2834d08aa3d243958cb70ec61a9c32182510db623bc7a785a90236) (ReplayFast.packedGroup 6 0xfec28486ad0b8a17342df875f0066014c00a8039015a02d40a2813b008502d600a84e70afe01d4214811d0a16141c008851f205e0fec28486ad0b8a17342df875f0066014c01c80ad016a14cc29780c50272167c64240c598e6295c62e40b5885216fc008902f0b8a17343af8053204a142435685070afe102c25e8bb103821dc464a9063126210b40678af3112102b604780b5015a0e4c46788c107ba22da056cc2f192231a46538181035202b4128825916d2333205ac3af045e08a42cf8ef4811f22a445783dd1149010e1178e2480731e640da8e170072037c06c8d6a807300e479582210b3e3dba01cc1b7007211ac0798d971dc23c840c081d30d0e198c02140399c8608842cf8e52802b10a42df85f3002240bc2e285cd0ebe409428486ad0a0e0fec28f850b09be047403a857f007200547e88fc300c711ac739403980a602d409889550266325434e8b0f05c62bcc743840b1c1a313c6ff8e1100ba103200ac015045208bc2cf8ef6802b3454685846b18d5004603a8b0f002a15fc2958b790a4616fc2f98429085a17c42e28785028e16b42c284fb084e40bc16e85cd09fe3c6c08e8af30b4a0b2c151803905de259c09880fd0022005c44390a5011e297c031886b10be2b54431408f91920272031c09d00e6102c2ac8d16807315fc29185bf0be213ec2e28039077a0cca01cc57f0a562a2c5bc85230b7e17cc21485f10b8a1e140a385ad15e6441c21385a505460b2c00a84fb05ba142c78d811d09ce1a8419982cd0ffa1b640b08011035e1e9453e86bd169e00e442d40158afe14ac5bc85230b7e17cc21485f10b8a1e140a385ad09f6109c81785cb1e36047403a84e7002a404c5a287fd043a2a2c07182cd161e04cc2d282850f4a023a00ac57f0a562de429185bf0be610a42f885c50f0a051c2d684fb084e40bc2858f1b023a01d4273801500ce09d413381fb0b3e0ccc08f8b0f018a2bcc2d2873312ce0a14078808f023e1b741128551013a231c031840301b6051420588c90ab205fa047c0890dba08944498551118e018c201885d10ce06ac3828559011d00562bf852b059a15fc2958b790a4616fc2f9842d0be217143c281470b5a142c2e6857f0b3e0ccc0fe80150b422bcc56d41478b7e17142e5826d067e0b3455f8333026223c20a1c68b08d9048e1cd8524823b10a4153879a8237088c61340c79aea35fc1108c3680eb031c31e8e33018e0fb42bf8ffb01a2003c03a8af3024616b203ac57f15422de41cc85e5117e28bc03a81fb12b6121c16f875e818f23e4063857f0c7a2c9c7fd8af30b59031e06383ed0afe13dc2d684f9001e0472063c0c702b223e457940c7818e136408d880d0b460fc2063c0c701861394037c06f15a1048e2bf904909ee13e43a08ffb0ede09b455f411d898e17e208dc4d709b223d208ac23b04bd03e60da8eab075a11847e540f587ba37a2077c31d0ee9031606280c70b4903960f28b6881c7000c14d8b9481bb27dc44140d58baa2602059cdb10a66369a057c111130102860cf836710c1012656f8048811f036c06e8ecc811b03cc844408b841a001a027c877009e21d203ac5070a4609bc3604065846a2efa02fc88115f62222027c8811e4a25d430187651fca12544448ad11c56073c792847112ea180c43f84c50415011e02385e70c06234c4a885f30be225d41788471009e017c57e89d080bf25d4301805f00ca268c3b6854080cb180c0e7859514de21f202fc9750c0638ac4ba805f134626bc2a084cb20a9017e30181e10b2a0c8c32c854113b1013e30189e513522c3432f8e2b13e1011e2bc8914807300e42b282f50bfe238c46a8ae511d2235c1ee85050bbe2f4421b894c808b2ad455f88fa8083292c5ac86c100b21c6201ec5e5066500ee2df833280732d1400fc5e51542298c2f8857f15422de4283837f078225cc2a7401b892228e2005c00b003634941158f2c803708c41168cb080173e6c671822f1e29001e75e8007035a15947a380411bc6051c0058f43008a007c01d801b07460f3c1e18cb71e8a037c03a91090f01006e0058f43000e06b42b28f470082378c0a3803d003635e4262808c803700ec005801b1e8a00e41c88a408073007c0208de300163d0c0228007035a15947a38147031a1e048848038807b00f400f85651e8e002c7a1834f0082378c0228007080a06b40a3804f1af2006c7a2818d0f02011c88491e707c60dac01cc075007232da00dc0ef176a006a027c34f07ea2b8c52483e280371c7c00d88610e3a42944ae85ae808f007c2b28f47000e10140d6808900c606348c9403d8082378c0058f43008a001c2b28f47028e00f474980f502f2126402f8114807b00ec0058f43000e06b42b28f470082378c0a38bb5007a139c0468d7900ca037c0718cb71e66011c44c878504e2013a032c1470082378c2b28f47000e06b40058f43007a139c0468d79007601947248391011502361fa87388117139c00f85651e8e001c20281ad0112051c65b805d157205dc5c64065807a139c0208de300163d0c02285651e8e001c0a380ef01e612e40eb81771af211ac7a28bc30e3d00f656c803c809f0644870403d803e002c7a185651e8e001c20281ad0112051c01e804f1af201940458cb700ba046c86d408b809e05d2032c0df1441013e00f800b1e8615947a38007080a)))) (q (q (q (ReplayFast.packedGroup 6 0xe64238805f10fa121c44084b115f5017e44185e510f612d402f8bcf10f2156c47e405f910612d41cc84710c3615e42e9805e8127024c056cbcf12d23ffa049c093110a220c04688890bb221ec43c87c50aaa1cb43168be10311024e44188bf10f2024c2c8887c812721ec1b6808d111217f42bc843308ea12d44fc408f802221ec28385e5110212c46fb8ab716f215fc248839900b2256c444848d03c6201c2268c1703fa16140078b4104da16b2046c0b5011a2f4c43c408d8aaa21ec1b6887f0312178c3c687ed0b0a16cc4cd8352807f144c24888850aae00fc43d404f89ce013c0c440758cda2212027c07512d6220443a85030ae6174c0468877009e023c4f9866e811f22044f9823b10da181437785d30bfe15cc5388880811b21d40b282f110ae2d1c259866f047621b203ac8810312140c2b985ff0ba604ac8248b0f10ee1614261807510ae200c2598e2a80eb0af40c48be710fe0554533887a80c7018c4428883085206242c385fd0af2174c320888080c7186c44185790ba6018c2ad88790bca0e6482e88bf08e225d402f40638bfa023403a8399110615e4047806309f6306406e408f88e221dc441887906da15e42e9888109621d2442b860f046e21f203ac08d0c0e0c441cc807503ea03741c6858105621c2427d8812811b220c30d85e50732417445f847110fa25d4440829f088a1d6203ac883007e2224095887303122d6c396862d141e2214444888303122d6c31885790ba6018c44084b11669018e1cc84710bca22fc81688cd10f221f43428a22807f023c4418579025641244398585007e0374031807506da21e42498aa51109018e8248585025621cc2bc887d06e2018a01fc08d007e21f2047c605110615e404781f501ba0c5c056887906da0e3438484a50922024c44283ff0cae1f12056c03f10fa178c82e408f90ea220c2bc808f015a02cc43e886d06e2412428e85850e5a18bc49c8188811f220c43c836d011e21f41c1803f03fe3c7a047c8830af221e41b6851d0e5a18b404788730d3e02d201fc5e3007e02d624888848167178c4418579015a21f41b8803f0a3a221439a88bf0cb2150444040ad90ea180c4418579011e124c43988850576177c106883910621cb4357862d05b6119c450408f8cfa0bc45988aff068d023609588730bc6023403a836d20ba21e2046c55b15a2122443c4075a09216142bc806380c6166c4424063877620cc576403f8a0215e418b84b506e20a5439686310c5a00fc43a83df0b0a018c1dd887280c7213437e8188807f180c2684039824610f201bc11f0e1900562c38a0f0c6e2e4a008c42900ea15fc00884df002a048c01c83b9006d00e60078038806f15fc00a801108522a6c2cf80ad09be048c0468063006e0da408e8075007e023c75383af15262a1c53b822901e9023e299839301663704620813f011d02b621480110afe005409184df015a0236007808c815b00dc08e8075117a00dc05a8393085200442bf8015024600e454d8ab7015a102a05ac429002215fc00a812315362adc46480ad897a1dc40fe408f811e22b445488a7115e2294282852f095615d4566856b08be1d72031c0370afe0054091801109be0da408e842900ea01dc01c803f112a02343cc80ad011e018c7e840ad8726233c46088b702260f74031408da04a04cc3fb85e712ad010e1708132806f15fc00a81230022137c08e842900ea00dc03b80391e3600fc7e18ee11a22382c44a8145204a023c02185f11f92179c09980f88087004426f80370afe10a400a8123023a01dc01c8f1b1f863b8401f8e0b1a2205140478895070a037c03a8fcb035a10140448fa7180e0da42f7875f0572010c1638bb10816456c342887b0a0a0f742b188ba80870b2417082df1cda3ebc7b080f3052633fa01cc57f145e0e642f2848712b61d7c16f8040806f15fc00a81230022137c2148001006e28bc1cc85e5090e256c1ad8041204a0b7c007890c806f10a403a803f112a00e401b84fd097a02b201bc4290afe3c6c08e82fd0f0a0054214857f023a3c6c17e803f112a0d6c01c8011204a00dc2f785d11536048c55b804305be07f41368224808715fc00a81230852047478d82fd007e225401c8011204a00dc2f78385058e0c441994037823a0bf42bf80150246139c2fc87f71d9e339c09980df028a00dc72e878512ba363c0c0808d09a900fe008842900ea187466a4039823a10a478d8011112a313454d857f0b3e08a46f340158022137c08e842900ea17142e685bf0a12142c283851f205e0fec3af85f30d5a409402980150262255409980cf192a2ba458782e315e600e42b08043015a00146268dd71b7237f46f887d7007d02b646485590815010e515915b008500e601c804311920e4c2054043800a31546e88ddd1b7a38042048df4807315fc01c8533081602b405a8c3e80730c2c01c840b12320ebc62040398a5e16646f783af11910056008902f0b8a173421485bf0ebe014c28486ad0a0e0fec28f850b023a01d42bf84e70072005402180ad1d4d02d6111859f188102b62bf822f0452167c6e94043989a08bc6eb401589ce15fc03a811d0a16141c008851f08520fec2df8509205e1ab42e285cd0ebe00cc0298015007202b402180b5192204e463440b5828a2b12021c4e70afe01d4214811d0a16141c008851f205e) (ReplayFast.packedGroup 6 0x409406780bd01a2185c10a90a520220d140088e3322d60cb409280cb119205ea01bc02908520efc01b411b823e2c642058c53163637aa063c0c7023630941148d6c823708bc08d400b85021cbc00541a982521a6c4cc41a79c2639dc09c8eea831b303427e406d825201b4636417f8bea0c6425e8921038204d4386414b98e2052c71b41278252049c49d8b2f1d6a1aac09c81ff1b5a376c094893a82fb1c34014416582ca07fa030c0611d3905ee61f8ddb1b7e36cc5218ec2815f21cc05788d6820707fc1668103126905de0bb808a82f311ec01441778e5e0d020bac1110051059609a804b0dc502d62fa839905621c2405a81351091058e3f4901082c317ac1898b63109a293c0de8ac707bd057e262892882b312ec36a837509fa10e41c381bd00a614320abc557153105263cc8028828f051c0a48ebb045a3b1a0a4c223043e3b320a3ceaf1d5a089c75c413b8252319a097c2ad0b4616b2095c47b15ed0406080845c817702ec2f841158aee045208ec36d06dd044e2398a588083010429340638c4a018a01dc03b0a4504164468583126a1c3c29440fd839e197a07ac4ab01e9010e082804281f3143c108406d80da1eb207ac5751d1103c62ea8e2a80832984834858319160102075c57f01c72de455086c106ae298206fc263050616b2062c07d01d502d63d3834b025d02ce2268382814f3184638822d044e316c5908c5c81270014719801f934e024c0c489c5003e279c248880313b61fc426d8437172e3fb2049c9c5000a160400f89e7092206244ed809313a229b43f884db15ce11a2049c189138a276c6098575003e279c1cc8471012626dc2ff836b17d5024e0c4801f13ce124404989e50732124c23889d113b61fc44e2878b208e035a049c5ff138a15d400f89e7000a160468689d116f20dec1b484331155007e00287d30a5a007c04985590aae26dc4f2858117e6167c053804713d5029e0c485050b0e06244e28ad513b5024e2b487f1003e024c00283130c0e269c4c289eb064e177c5b387770ef21bfc344868d0ab2155c10686f5136e279416a85b90b0218645698333094a27442df8b4906d22cec0c484630b0e14f2049c9eb130a269c4cb809317261de43448d7a812726244f5401f812626dc00f818913d61fc458a4093803e27ac2fe89a7000a00a40498ad320ba023c4f285bd130a27142e985790dde0c9c14888e4812727442ea843313b61fc44e28fed0311007e2b48189138a00142c0852d0fa6007c5f98b8f165200a402389b7122201cc05a8d16808f0e043dd82c10fe9007e0c48505138a178c4f2801f12ea274414a83710e6a196457085f0803f269c0028711100606244e289db1c120f747734005831200144f38093132e011c05385d3003e2792023c947047617942f9857705e2269c02389e5154212440fa825f13d5011e4a385e50be60bc44d382a90a261cdc2ad89b70926011c4e240a7800a279c4c280a713a2124c00f89b7005227947ae81ff00e6156c0948caf0cf6390a053c093132e211c4c28189000a279c4a3823b0bca17fc21985e1003e279428186910d6e1d1417f80b313d5024e00289e7012627945bc83690afe141c09187d31542181c1cc84710bca251c0c485770bfe0b3424e906905d2244c218897513f22742049c15d000a279c0c4894711ca271404b8513073211c40fb81ff012626dc24989d10052090c0d9409386da156c6ba80a91e3d00162968189128e037c4db8559012615fc053899704760014645839d07263e040f9824c800b062428289470aee25d44e885d5000a2c7c33740a78afe26dc2ac815d014d024e06f89b70ab206244f28f5d0126031206fc18901be27947ae80930aae03165d680c5132d037e0c489470aee17fc569897513a217542c980050eee27ac3f88bec800b15fc2f180df02ba00144db8559014f26dc4a389c511ca025c2968b1107261e3c6cb4005928e2714472809720ba00a44e8811f0486001421580a681bf2b4423890490b46161451985e30c0a0624282852d128e15dc2ff8997047615b43a286470e021a342ee80df136e41744e8843316760f4c2af83691d960ae44238e39059a1f8a06fc5dd0ab22dca049c9470476144c2828f5d0aae241c49b872d0b0a161c31689eb0126057c4c240c582ba302a05ac3dd13b502ce50a8938812725ac754408f8bce4172046c3990afe2de436083c106ae29845ac407595e23682031cee11dba0ea464c404f90a2399a01fc585100d00a602f802911062b4401f808d1102013c439887b096221dc2bc85d30312037c2ff850309121d9443c876914e21acc1b686c90e22183c368886d111621d2014c05f002200a202fc06310fa222443d80e31106017c44280c51d9212d43e08b910f89018e444887b00ea21ec5698489110610a403180b280eb21e4444807511020044441805f110a175c28087c50aaa1cb4049862d07262bfc29d820d10e501d64448df710f201d444184b1011e02d2071c0110189037e01480c5111100a60c4888110f6124482488850b0a1414014887e818b25d443e8881154e10cc062888301be296422040df86e221ea062c57f17961bfc59d8369149602d644281890b0e201a059c5d90c360a7c44084b10af21952031c5f10bce21cc289832b00c621d203ac87b0962144c2fe807500bf220c43d85790ba6)) (q (ReplayFast.packedGroup 6 0x83c04e40398afe181401c8ab6811315fc00886d902ba13043a98182810f40b44b48546810b095412e8f028107330c68885351a4901c62098aba80d70414834404f80d61e74038804f010a022404187cd0f7a024c0e48437094501c603580710f9a12b43ce4071810a022403884bb090e13f426180870e3612843e6408780d6013c04280830cd21ef43ce8087030901c6042808900e219fc82287df0f9901c6038806b010a020c3ce8185026a070c3cb4087838600a2040c5d30b7501e6008809280e3013c3de406b809e0504035815d0f7a01c40358085010e1ee43f2830306461ad4364833906760aa43d781cf0f1101c6040807100d601e4004871480f3178c03c408180e2071c587407180d6178c0428089010e01c403c8e9680e301ac03886050322064c275861880e3178c0448083010e01e46c1406b813e2c3c03580b1010602246c880890162020c03580711b3e027c0558d9a80e301ac04180890162020434e80710e26352404f8d9b08d611846ca8d9904de364c0a581090f2a160c525414b8d3a020c0448b330636203c1c683c7031e0a7c53d8c308213020c04480871b0615146be8d9d0a2a35cc40482271b1501c6040806b01621a740448083010e360c06980d100e102c604f808100d602c404380830e2a1c4c6a38d85203a11ac3ed40b1810218e40ac809f07c201ac04280831ab635746a980ab8c462104262883a813f020403580850106021c04f81bd0d3a354431c904909b5027e040806b08324014044808316661a74831810907de00ac2e884dd010602240438d8301a6108420e862101621f62040c56500d6020c04f831b01121a740b38d910e8602040d184bf02ca02ac26d8d9a815702240418623082a367a040c06b0106022434e8d9102ce181c04084e11b361bbc36281651b1635a419b87ff0992200204fc60700d602ac04f869c8163062c10b8d7c8157181c035831b07ce027c0cf84bf1731027e0c7877080d701ac0a58553010a0224043809f015629b41358e091d2d02ae4ba87c90f9a02140448601065e174c32d8c210f8d027e3ea809f00d6052c5f985e3010a02240438e0909523a5a04fc14b00d60bd430d8251015602c40428089010e382474b8e8b04ca3a643548e9e80d7052c2a9808501121bbc0b2809f00d6206c40b88150e9e1c5c3238767103901ae03585750af22112035c17100d5027e2a986ef0b02027c0428089010e159474b82690ede2a8c1e48af882e325d40428089010605c441589d1065e0dc43b541718ba60224041817110460dc41fe8635166905c6042808901061d3c38b86350c8e0ff43b38371104d01ae042883f105a2094264806a82cb2cac4ba8085011220ec40f88290baa0cbc82287650aea214a0a5c1930295050625e81410297052c3b841598d9a2d4c831414b8aa62a743038695049e003c06990fc8283022404180870282154c899864c8283013c21481410f7a1f0c3d5808300221f541cc87d90a021554130414188e2121c0b283150f921ee4219860300221f5452987c6809f013c01b848b090e052c18c84bd009205640a0816589d616ba0acc089010e019c303855305ee0c045a98b38829700dc238814b00521e7408887470f99052e0278037090e1f220a0c0870aa644cc17b4135896e02140418134809f024c3e6802901122d1402787b4826b05d40c34121980a080a081cbc503110406461802881ff024c0148803038a236a077ca4d0282052a05ac605098203ba036c5010aae15ea025cad703ee1e4a01bc39900960efc2fa804b01fe01b4568842b2002006410c8037005202d41e281010aae136c3ca8964820317d40258037005202d433d86ab15a2136c10081a681ff012c2bf80fe80db00dc01480b50bea012c33d806d025239e207fc76f122210ac372406d8096059401b8029016a012c09a85f50e1224ec794404b809601b42bf85f10ede16fc0918b4901fe2a6c71981fc81ff00a42fa806d0afe1dbc2f8807d0e1a38cc08140b588f6024a03ec959026501b6025806d02e21c3c2fa817a80db012c01b85f500fa01b445a893502f901b62fa803700fa03fc78d80bf0436012c23c80b503aa0ad40368121005103fe2fa803700fa012c1e88b9902f901f60999107005a0f4456c406d92763d7406e847b00d9012e0258b05009612fc18c85f10b7a1d02025c0ff02b204d403e804b091e2b4c33986a502022c5c22b415982b203fc2f885bd02f217d471982cd02f704cc0be41798d861a9422986a10a42404a0acc0ff0be22cdc2e085bf20561a9207fc02902b22b4407f85f502f611645ef817882f717d48a580ff15a205e601b85f501261fc423d8e770252235c0e28eea82b32b4401b80ff0bea419c0ac81790052024c3f8847b0b69057e41084cb02bd05e61cc872e82b305642fa85f1162e179410c86c30ef60d120acd067109200dc0bc8092824f3d7406e81c5019504860938e4081ff00dc80285f0806f03fc01b84bb0852004448e86b081ff00dc25d80ff0232048476280e91c6643e2090c3190bf200dc25d83f9037a03fc08b90651da103fe18c8037097610a41ba85e9033a25bc2e3873102b100de0148037097a17d42fc818d063210a4505817f16ca2e643fe8ea10e3e028407f893502422b2c0ea4037885217d419a811f006e226c09991070cf606340158017005a) (ReplayFast.packedGroup 6 0x2d144888a9f1b46039c0468f1b03ce0abc01284c7089e11342958b6f00fa1f9c56c879921262a0c0af814b00a900e601d8039006d00ee01d8031001615fc03a83eb03c62c745258aa106fe07f203ac03b0bce002c2bf81e700622afc03a82cd15b501d601d85e70be200c40058ab500222804547403b8afe00ec018800b156a004417985f907922a3a02acd0f1b5639aa023c84f140900c60188035806e27ea018c00b004a15fc2d68415016e079c01883c90a562de42918a0720d20b3454582cb0b9617142df81e915e6198409885f30b3e0bbc17987e7006a0c644498047118d00d6005857f03ce16b4012803107922de4295852303d2167c2df8af3059a04c417780a30be500c601a800b163a00c2023c7a510b100d60468031801600942bf85ad082a0044053400b80ea16fc2f98e330016141c008807905e601546f9802900ea17140058731006a15fc055831b006216a413f8197008e16fc2f880b717e6141c2cf8a5b161602740a28d20806301d428385bf0be2160c00585c51c6617cc1798035063600443ab8031010612343b88bf30b3e17340968256801709440088e3300f201d42e285bf0be2020c26080350b06186402385cd06ca02dc0558bf30a0e167c04482b3055a16a4136827107b614ac13e80c71d2a0f243f9902501b62b645ec842f02e604dc00584011eb6082414c8a2d1ede07747c3408980ea16fc2f88583016e2fcc283859f0b5a15442c280750022020c4ba85bf0be211c403c8e330112201c4874089808e2c3a041c0750b8a16fc2f880b717e6160c283859f1c6600444468083056603fc2a84083811201d42e685bf0b8a011c1b28e330be60bcc4468ad30022160c514842f01ae09b40418774811301d42e2888d006a2b4c0088ad9212638cc2df85f1016e02ac5f985830a0e167c295824108a209e415985a901ae0cb413e8281121e2b0448540758112160c292807504da30443088e33013202d409180110bce2f642e88c8b0172240a05ac5ad082a00440758569014f02fc2d240998022170405d4089982238cc5044075811201d400884c10b062a7c30c40898b06322c0448a890c310226608844d0be238cc4b840758b06048c6088bf30022419c3ab807519162b4c0ab889d111a12fc30e84db0662072c491829f03b204e41684075802238cc608807505e617e41e48e7a80eb004460885e717b20f242f840318a122fcc2c181f900621974295405188261372023c0110826119400884db0922011c0088b4a808f2fcc2c1812f042e38cc0238568806b00d46088051011201d42f2895a80eb00d42c1852500ea0c4c71985ed01be0c1c2e1833281130c4c5f9808904320af455840898b06048c6088313011207ac183890506ae1722044c583024630445f9830d06f1014601a8c1106ee160c09183131b7623fc48287bb048a05ac3fa40358a0e38cc2df85ed0665002e028800b099626fa005c27d082a00d40054051899627d201ac0c70ab2014444f81810069020e28385bf0022160c2f8808917b2113471c81fb01be020a044c01115a61302041c0c1200216fc2f885070b96034c08580111c6614245ec839d089a020c03184150846159c3f08a3b04520ebc7ac4083944a00a430f8b0a80eb0424719856880bb02dc2a840558e220c6c5ec87570111013e30084e8806b16a45e48a8f163201d40418251080206e402e803501b202643258125009e0a5c7b940518a622bba01cc011091900ce18d80c4804f27fc4bd4025804a055c00885e30be20f242b74025892215fc29590690a4616fc11e815b02ae004401c857f0a56281c29182cd0e6601442e585bf00aa066c07281e702ae00440128027016a0f6414481bd061d009e4d683d8804b15fc2958a070a460b3439980510b9616fc02a8011004a201453f8198804b00942bf852b0022281c29185bf059a1ccc02885cb00aa066c0ad802702c1009600881410afe14ac19a85230b7e281c166873300a200cc2e5805502b6009c01287f507b206940df83df0b52224c04e86dd0aa21e9406d81d1014e03cc8454161951e224c46e4039874600e20adc57f20ce148c2df86050a56148c2e58ed682b302dc2f8402582ae15fc008838117b2009c0f380250fea0b043f140278afe078c248859e804b12442bf8027004a281c2cf8abc81f729a410540e78e96039c07d852a82af178c2bf905d00222bac51480bd0e8502e605c8a2882970ebc1d38d0480ab01543028cce8283033c06985a3143d01864df832b131d013e0278060826b013c1724125809e19da08ecfa513de3e9a084c01102c103c608e840e8163186c00d83a30a2603c41c1810501ae124407683a31e3602c2082c63d161d03c630d801b074601bc0ad8ad880df01bc58740d7885e29ac5c140b1874610b401cc48d0249007e24380368037278c01c8107003e2d14421849100362774014898302ae277a00fc5e320ba2f3c4ba85f108e226944e189dd0052273c00f80d7209a1cfa01cc039136a178c3e780b1002241744ba89a5000a15f401489cf1c06073c07840b1892202242b440ab97e615fc5f482a1055a16b2044cbf30afe167c0234039936a38cc01c801109222c1459180890f0e178c5a28a810052027e4ca89df130625140c4823b152d00e656985e3002215fc2488605098200e42858a330be22ca4263811f079e))) (q (q (ReplayFast.packedGroup 6 0x2c0404784490896001403189e900521e6458180b10ab20cdc4af40b180e61df464e40ad814e027c2f585f30be22d140058aeb0702124408286050f52051c0858b2903da1b0c3b087b115ae023c22480ab80c60012053c09f0bd60562038c071020a024a051c09f0bd62bac2c0800b0c0a0c6c38888550f7e09ea038c5730ba6027c2f585f108e2005430084a701f501be4d1807912850116037804500e220d448d82bd0ad101c6022831300de04140388ad9014616a44de83e10b8628c2051c5810b5a2c3c315905c80e3041402284c1183101160378b0f008a178c10385f316120bca022c06f0b520f8406183df0b8602f40678071061e28fc022409f8bc617cc1798e33209216a400581ff006e124451c833c813b3c0c6b882551e19026e2c083f281331554002402183d6008410c40978af22702046c36b000902262458036810711d4002402b822228dc23b8bd6801b00ac00640818bfa31ea03ec00b070501ee00581fe80f3174c24f40758f6e2362036ceb71cfe1264759406185be0812024c6cf026210ec22d4047800a047400dc41102c5005600a89a500da011c0308029003600dc024848d13c6260c04986f70c1e2652024c0290036011c25e831900c200dc49084870092001403c8a1700e604a4638855b00e901e600d89c3000a0dac00d8047097a0c6403080371242121c0248005130601cc09481d90136319a00dc00b0036122c2fc801b00cb122c01b895105e5006e4ee83a30036186c0308065006e11c424480930fe200a44e785d9130604a4219846f0e161dcc4e14065802a2692030c015168a269200ac065002a02c44f18047130601844a8805f000a156c0398079132a01ec4a2831b00ce031403b407b80aa18fc5ae40798162017c002804708fa2332030c0b113c6011c0c48061128a2aac0ae8115132901860308995012602c44f185fd13861da43bb849480c3024c05889e3008e306430784a51386273c0898540802b02c44f18061002a0622030c9df0dbe28ba00ac5570029011e0148079000a018402380ac80f3018402388e3134a070c03d8487139e28dc383866700e601e203dcb3d08fa011c4d288e3038601844c1812900f6121c4e58011073227744ef85551cf101ee4e78acf029a28da03cc9cf159e120c0a940618016277405880791306278c03080930122238a03cc00b13ba02c402f85e70016277405889e30126238c03c800520ba00c44e7407991c6018404981c9001627741d1855b00e60efc64c4061934a011e5a2803708e2011c0028061090e238c4c18029139e2b3c51b81290e0e199c0a7407580162aca030c06113c601b6058806580162772030c047000a00dc238809311c6260c01481c5155e04a4392867100e60542023c3a30036011c471405583ee08ca023c0370912122c01489cf0062024a01ec32303c100c608885b6800b00144d980291c0610cc23b800b1372294c4d84005806226ec2c88093007a267c01481cf00aa197c4c78047000a01ec46e803d122e024c6fb8029133e132c55782390e420a941548fe5127e1e7c1d086ba807b2d1401e4047918a018201ec061000a00f407189b8807b00a40238005137e024c4be803d0dee263c03d88dd136a289c557403d807a024c02389bf136600dc23889b5136203c459683dd031100f601e8061937600c60188e3300c100c60c4800b137200c42ab873b00ca0154507897c8063002c4dc85d312ee380c018406580aa175c0308977001626e452a850100ea06242b9866f00ca01b203ac98900a901b64a7865280c3002c4bb8e03137201b449f40478016041a01dc60910321ecc3138779043e1a3429c4005801606840c4803b1376161c2828005133e160449f89b11372380c41b806d008e16241fb826080770e6400589b90b020184238816900760014701899f136224fc46e8081012e19ac52240618c2a1834309838d000a267c49f818900c226e40fb8107131e04544df40618c2618543068774800b06245a286130c1a15c400282f500160ef408389b9106e140c4df893f12fa01842ed80f705761adc35c86810d120b4c28c84f305ad011e30a86130c1a155c0234005806e11c4309860d00160ef44dc81ff106e263c0b48075000a068203ac9b9090e0e0c464811f01e23752002c6130c1a0ef42b88037007600a40058a55006e11c400288dd038a2e8a02ac00b0341011e3ba89b8807704f4243891680733c4c0708cae80632aa42c940258052237c08889c08017002c012801109b600ec5a2803100fa00e401d8a01006d00c602a804700762d1401c808d006e002c0128a0107862b4c16689350062123c2bf8e0701ce004415785a50236024c265893c80ab011c01d8031001600e401b8b45011a00945008a0711ea069483483c315a60b3449a848f0afe381c073801112ea11c4157824b19d646e40cc87510b4a055404987f100520624176857d161601545168b1902da027c0e689d50b1e04d45f54047884a00e601d8031008e15fc0088039168a002c012897d03ce244401b82af011a12347038a9f144a131c5a1844d00262dbc19587e7131d011e2bf8011006200ec5a2800b004a00e44be8911055e28bc10d86f1011601f454a8a8d09960b3a01cc029007215fc01d8b45122200dc00585f30b7e2adc29182cd008d00e601c803b002200dc005857f0062) (ReplayFast.packedGroup 6 0x20600189aa80fb000c4d44075800625ea027c0031319007e005801f1431002600488e0808701cc014403f800626ba01ec003007a01144d780870126002c4f8802908f6072425985d3008a1d445dc8188807b00dc01e80870016024c6fb84cb181617f40c480c509da161c39189c90ed227b201ec00b000600dc517839908e2121c01482f31816024c07f810300c62e8c0398af4806f023c24485f90057000c17940098006268c004802b13a200dc0488980806f01144ec402b820a276400489810006268c19380a90ba6005437987f91381007e2bc8a108013000c00f89d1134600a40e18009020a276426780148013007c4e8895100160414379802b13a600dc277800900e900de08289d90006268c0148993014201cc0a986cb0b1900ae00589d3003e27444a8800b016200ac01b84f51832284c0ff8eb8806f25440588eee80572544005802b070603c476d402b92a2181c2f383990016047c1038511077e05f200fc00313461bcc0e4801f09ce00a4022800b009e27644e989c10ed22f2a00fc11f0bfa007c59f4009800617f42e989a3012e00f2001c0030012022404980290056270402289cd0062237c18c8037145e17cc4e485e702ee25fa01bc02b001200a404480930006270402289cd099610cc4ba82f1025625fa015c009005202240498037008a002c5a289f10056261c01f815d035100de0c48575001200a40448093000625d401b84710ba6010c02289d9099600fc0408b4511c226040ae86f7132500fe00480890126000c4ba803708e200fc68f4043831200dc238800901120dc421985750bfe000c4ba89f8808302642a14009800601f401b8003010a047c2468009005201cc02080b7189501060148073006e02e454f82f10bde000c042811f091a002405b8c55015a3134064841f0086010404640b98006021408f8037091a00240148073016e311a042c003006e123418c84bd01721f4404287408173000c01b848d097a0c64505802905e2248405c80bb14ba03c4005841a8177000c01b848d097a0bc418c80b91242282c014800b011b000c0588073138e274c4c3808d027502e6001807c805700a404480930006274c47381c500562d144c340a98016274a04ec0b11469014e7a980e904b5007e02284ee8007000c01b8489013a014a001c00305e2441c01b8489003e2b6204ecadd0137114403dc0010291000e029800300f602a403d803700a6113418b809d0c3209cc1a4407b813601ea04ec053006e122456e80a4813700dc029844d062e002c2c082b1013627f404e407b80a6000400581ff0006007c78c81271da9014e01b80b7006e122400180530bca17bc02386170685011e05d804680a700dc24480530006185c5a280c7003602ac18b801f001607fc0938029001f003c5484053806e032c223801f09122d1454f80b90016014c38f841114e62a3c19e4053968a00dc0658489088e2a7c05c80ab018600dc244801f0016184c00180c1082a28a42a68d1f054a01ec05d812700a600e2065ca9f05d5031e8a58bdf08b5003e00780a7015a329a061c0370912007c5478344817307bc5234003953e12fc18c8002810b282c052406d899e1314465406199ca3c5c1158f8880a73c840028f1e809f11ec23b89d0809715e4025404d8286013a025c05d14e90066067905680230f7407a875b0ab9003e7588ca5027e38f2004c0890011003604689f8801338cc004801f00222b5c058804b03fe2b5c1c180f11e3d002625e810f0632246c0e08009160a003c3a040038e822c12000c00b018617948168019009a12fc0008a2f20ba183c74a80f900c2080c4f08003141a0e1c1ac81de80071dc442a859d151d000658b80c30bca3a5400080d3082a2e1c2a685c5000500060268019162e12fc061800100a60a1c27888970019014e58b80c30bca15242a782a300a6085202cc4e30172021202bc86f100e21c2029c02f16ae07ba026c0c30bca417400a80c30bca40b40268ad9125a05ba026c0c30bca40b456c80c30bca40b402284db20ce137c3518e95145e00640268387063e01840ef404d81861794816804509b617c483384df0d463a542288471162e090400c8001009a441c08685d1058a035a026cbaf070d006606185e5205a0da400b837d00b2013402b805315b202fc0228a2f0be23a544258b17089a137c00a8019168a018406c816f0d46031c2e884ff0196306403640cb89fe18840368279054a02c4480892b126618cc484406d923e18044b680cb00da1b443d440d9802e036200cc0c30bca40b41be85f11d2a02fc02c8019042a15342d4833c81b33254307906281af05bc06380d710d221943d1885e81af237c47688d705860622063cb5101721582062cdf7100d030e06180bb816a02ea061c3c920ba00dc4b840bb8162002c4f64087803e021a002c3a9000902e61d7800480e701cc00240b58ab20012058c55b000902b61d38004814f0ed400240a389060012050c47d0009027e1c98004813b006432e40958c2a184c0504085813a02146c082531b1102160428b1280e3116c3098a2880c7179c0ac405d86da0012022c189008a027c2f585f1168a002c5758381092204140388063213a07fc4b080a30f520172031c071015a029c022809f0bd617cc2f88b4500162bac1c08491020a181404a810b12f20b8c0f680a30ec2)) (q (ReplayFast.packedGroup 6 0x12c4e0847f0dc20622004c9890bae004400180b100120c8c01d40098002129460c89908007009c00080090bfa004c003801112a200a44ba8093000601e44a58989095d004e00f8029007a17c400485d908e200040088093039e25d42c08015098a0d5453c82388013000401e85f108e2001c02289d913ea14042ab81db1399001e00080450ba60e643a8818908e215cc00388bf12ea024c01480110df2131400a40078002004c0c48503073211c40588019005201cc003894303b62502003c0010bca02440c48503073211c4031807700ce002408f8c5503b6001a00cc00112ea02c40c480f10dc1004e289801104a20aa40fb81ff002602c40218038802700040228751002222fc4ba809300f200a2008c0450016000403e8189002202c4046847f14a21cd432c803f00320e64040808f00250066000808d08e2005e06680148027000403e80b1011a11fc528872d0c5a140c2eb809f0a6d004603e803f006a00040468471091625d40498bcb0dfe1504044400d896a10cc041800c801f0af400c400780020092002c00501c23442002cce100463e52000c00f008e00042f285f1092640b4003800b002e184c30b80b3000a00443c780e9085e1c74514841504ca00741834005800a00042f2902d0926006c07680e100e1004600084930bca40b400b85f1008a004c00580b30c260054023847100560e3c38f8411005a2a3c0b785ad0b0a008400880970bb20d543f587a11591008602380208023174c0028047000217942f88471092640b42bc805d00222a14026892e8057000424985e5205a005c2f88045001602cc00a804700a5005e00085e50926001400585f10036116c833892d0262026a002c047000a0d74007c001092617948168ad8800b00042498ac30002179402385f108a2124c227800502c602ac02380010bca40b40284005800217942f88451002e18545258493008e1b0c124902d0182034466d871f002a00ac20a80050a9a28a4007849a802f00042f285f1089e124c023802f02c6001c30386190002169c00b402f808e00042498249000e1c7c20a8017803a0c22000c087002e00dc00080ed085d005e01b802f000300dc78d8059002a011426d89550092015c0008eef00da005c0774059806e3c6c00a804509b6012402b84df00023bbc77384991d19015e00a804509b6001c307800b006e02e404b80c3013e02647e54049800e183c022800b006e005400280ab0172026404b4047800e00d4243860e803717042f88447091240b400a8b17008a011c024801b0016014e002800f004d014640180c480931704816860f000d011e2e085f109120efa017c0c100fd00ae0288b82800f0114003401788a200043cc4007806e001a002c4db01863f2c7df80051a41003e2f3902d077e000405580b1012d001e00380270bce40b40494007804e001c00784e70bce0efc00b82d10156104420f8047151e154200bc4e70159003e00a800709ce2b7400080ad09ce136c64c8eef00e601b2003c565006a005c273800712aa003c03d8f2315b22fd2007c11700b1001e2738ad909ce12fc00a8035002e136c351802f06361854003802b0332283405580491e46172c29181ff00de003c0368f2b195a029c78e402b89ce12fc00a8035002e136c351802f08a2112c08c86cf032a00aa017c0530c3100ae0138035002e001c055801509ce136c35184bf094e11c42f3819f0636002c05f86e7014207c403786eb0056003c2c28056800f009c01a8017097e139c00a84db01921c7c017802d08720d8c35f8059012a1a8c536806b000e084c050833c80b32b64831404f9a222b0c70540078176001a023c2df000d00f62f380268057016402d40278056001a010c03d11bd007e0328006802f2b7c1e6807f158602f458340078fee002c0038133116a005c5178a65155900665f3801502aa125a003ca2f0032017c049801f00ea00a4040800701161bdc010804e803f017c0528061012617e4244897500d2007c01389d4803f17e4244847101aa02dc44785fd003e1be2013c05f008e024c042802680d3017c02380a500c2024c2fc848912ea00a424087230dfe110c08788c280c3017c04984cb004f0184003c027007e28e40034061808e00640578061008a27d404582d900422672030c04511a2022c39787a7004201a403040b7808a2872057c045131502161068327010a001a052c05f0032011c00580a5015e07fc3778e7a815f017c0238a030de1011e05b85f8803317e405b8a2f0bf20064244810108a2113c023401980160062042c72f0f4e018200cca2f00be047c00c8dc50172025c2ab8dfa8033102c0578093041a001c51c821b09de0214265801880bf17e405b85f9090e031c08f81051186017a042c4ef015e0c9c04281750119031e2fc80b7018e2ec451780210b55031e2fc84870916041427c80c7019601a403988c3164a318c5cc846b0e3e339a065c5f9091633947ce80a71f45031e2fc84f9020a3a5406388c300d2396c7d0846b1f3d031e2fc848b0c39006600c8fa0818b00f404240c3898a024a035c06b024102ee16f853e80df02ec06e4003800601ba05dc0030ef902e60018754804f000c01340ad800603fa054c003161902860018bc8812f000c3d44069800601a2048c0030665023e0018a1a811b000c4d1408980062682042c00311b5) (q (ReplayFast.packedGroup 3 0xc005804513a627c42fe89c7122a0032002c003002214b40038093006a122c05a8029001601cc04f800912920aa478d8004801300040058f1b1a22013c0198ad6800f0004001800b13a601144f88989095e00a2001c001008a001c001800913b227d423f80290146005438186310025005600080451021004e02089cc8013000400180b1000e00440148073001200544a189d50026241a00ac009000600a403980b1000e004423f80a3002a252c28080170f96145a00bc7350cb2005a00ac0b1013a004e34980548013000400180b1000e00244eb80010052275423f80a30bfa23ac11b40098002000c2fe80b10012) (ReplayFast.packedGroup 1 0x801100060014003800b13a627b42f288bf0126011404889f1005202a401880fd11ce003c4cc40078002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31577 : (runProg 6 (evenMask 217) (s31577,get4 s31577 0) p31577).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 30] [60] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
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
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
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
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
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
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h43 h64 h76 h80 h84 h90 h95 h102 h104 h107 h109 h116 h117 h120 h124 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s31577 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4443,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z913 u84 84),(R Z5427 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1977,Z6628,Z1977,Z1977⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7143 u95 95) u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z194,(R (R (R Z4792 u26 26) u76 76) u90 90),Z194,Z194⟩,⟨Z1127,Z5666,Z1127,Z1127⟩,⟨Z2255,(R Z6777 u116 116),Z2255,Z2255⟩,⟨Z3458,(R Z7294 u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z422 65),Z4973,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1470 u30 30),Z5984,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2509 57),Z6857,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3710,Z7501,Z3710,Z3710⟩⟩,⟨⟨Z663,(R (R Z5317 u26 26) u90 90),Z663,Z663⟩,⟨Z1758,Z6284,Z1758,Z1758⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6975,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨(R Z3895 u76 76),(R Z7671 u116 116),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4558 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z973 20),(R (R Z5484 u109 109) u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2023 71),Z6715,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3230,Z7182,Z3230,Z3230⟩⟩,⟨⟨Z294,(R (R Z4834 u76 76) u117 117),Z294,Z294⟩,⟨(R u71 Z1171 71),(R (R Z5725 u102 102) u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2319,(R Z6796 u28 28),Z2319,Z2319⟩,⟨Z3525,(R Z7367 u95 95),Z3525,Z3525⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5011 u102 102),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1555,Z6036,Z1555,Z1555⟩,⟨Z2605,(R Z6881 u116 116),Z2605,Z2605⟩,⟨Z3758,(R Z7550 u116 116),Z3758,Z3758⟩⟩,⟨⟨Z703,(R (R (R Z5341 u26 26) u90 90) u102 102),Z703,Z703⟩,⟨(R Z1817 u107 107),Z6356,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 Z2859 120),(R Z7036 u116 116),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z4068,(R (R Z7738 u28 28) u95 95),Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4671,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1047,(R Z5559 u109 109),Z1047,Z1047⟩,⟨Z2157,Z6735,Z2157,Z2157⟩,⟨Z3341,Z7211,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4878 u76 76) u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),(R Z5827 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2396 u102 102) u109 109),Z6815,(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,⟨Z3610,(R Z7417 u80 80),Z3610,Z3610⟩⟩,⟨⟨Z553,(R (R (R Z5197 u26 26) u90 90) u102 102),Z553,Z553⟩,⟨(R (R Z1654 u95 95) u128 128),(R Z6112 u80 80),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨Z2655,Z6898,Z2655,Z2655⟩,⟨Z3801,(R (R Z7588 u28 28) u95 95),Z3801,Z3801⟩⟩,⟨⟨(R (R Z754 u80 80) u95 95),(R (R (R Z5363 u26 26) u90 90) u102 102),(R (R Z754 u80 80) u95 95),(R (R Z754 u80 80) u95 95)⟩,⟨Z1846,Z6437,Z1846,Z1846⟩,⟨(R u121 Z2956 121),(R Z7069 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4266 u26 26) u90 90),(R Z7817 u116 116),(R (R Z4266 u26 26) u90 90),(R (R Z4266 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4741 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1102 u30 30),Z5633,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u43 Z2196 43),Z6753,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3413,(R Z7258 u95 95),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4942 u26 26) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1370,Z5910,Z1370,Z1370⟩,⟨(R Z2451 u109 109),(R Z6837 u116 116),(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3649,(R (R Z7472 u80 80) u116 116),Z3649,Z3649⟩⟩,⟨⟨Z621,(R Z5243 u117 117),Z621,Z621⟩,⟨(R u65 Z1700 65),Z6208,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2729,(R Z6933 u80 80),Z2729,Z2729⟩,⟨Z3866,(R Z7616 u116 116),Z3866,Z3866⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1888,Z6509,Z1888,Z1888⟩,⟨(R u57 (R u43 Z3034 43) 57),Z7096,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩,(R (R (R Z4300 u26 26) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4470 u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R Z5439 u117 117),Z917,Z917⟩,⟨(R u7 Z1995 7),(R Z6648 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z3191 62),Z7155,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4798 u26 26) u76 76) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5683 u109 109) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u124 Z2282 124),(R Z6782 u80 80),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3472,(R Z7300 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z430 65),Z4985,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1496 u95 95),(R Z5996 u95 95),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u121 Z2541 121),Z6862,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3716,(R Z7512 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R Z678 u30 30),(R (R (R Z5323 u26 26) u90 90) u117 117),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1762,(R Z6300 u80 80),Z1762,Z1762⟩,⟨Z2837,Z6985,Z2837,Z2837⟩,⟨(R Z3983 u76 76),(R (R Z7688 u28 28) u95 95),(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4587,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z980 20),Z5502,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6719,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R Z3234 u64 64),(R Z7191 u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4841 u76 76) u109 109),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u20 Z1193 20),(R Z5737 u102 102),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u62 Z2354 62),Z6800,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3545,(R Z7386 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u43 Z503 43),(R Z5035 u109 109),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨Z1562,Z6052,Z1562,Z1562⟩,⟨(R Z2611 u122 122),Z6885,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3763,(R Z7562 u116 116),Z3763,Z3763⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5346 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1822,Z6380,Z1822,Z1822⟩,⟨(R u120 (R u104 Z2914 104) 120),Z7042,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z4104,(R Z7769 u95 95),Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4696 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1072 u117 117),Z5572,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2164,(R Z6739 u95 95),Z2164,Z2164⟩,⟨Z3355,(R Z7217 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4885 u76 76) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1341,(R Z5839 u117 117),Z1341,Z1341⟩,⟨Z2404,(R Z6820 u95 95),Z2404,Z2404⟩,⟨Z3615,(R Z7428 u80 80),Z3615,Z3615⟩⟩,⟨⟨Z561,(R (R Z5202 u26 26) u90 90),Z561,Z561⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z6136 u95 95),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R Z2660 u116 116),Z6911,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3820,(R Z7593 u28 28),Z3820,Z3820⟩⟩,⟨⟨Z774,(R (R (R Z5368 u26 26) u90 90) u102 102),Z774,Z774⟩,⟨(R u104 Z1855 104),Z6452,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u121 Z2960 121),(R Z7075 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4275 u26 26) u90 90),(R Z7828 u116 116),(R (R Z4275 u26 26) u90 90),(R (R Z4275 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4747 u76 76) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,(R Z5639 u117 117),Z1108,Z1108⟩,⟨(R u43 Z2206 43),Z6757,(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨Z3425,(R Z7270 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4947 u26 26) u90 90),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1387,Z5950,Z1387,Z1387⟩,⟨Z2458,(R Z6842 u28 28),Z2458,Z2458⟩,⟨Z3661,(R Z7478 u80 80),Z3661,Z3661⟩⟩,⟨⟨Z631,(R Z5258 u102 102),Z631,Z631⟩,⟨Z1712,(R Z6228 u116 116),Z1712,Z1712⟩,⟨Z2738,(R Z6940 u80 80),Z2738,Z2738⟩,⟨Z3875,Z7622,Z3875,Z3875⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1897,(R Z6528 u116 116),Z1897,Z1897⟩,⟨(R u121 Z3055 121),Z7101,(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4514 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,(R Z5454 u102 102),Z958,Z958⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6664,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 Z3199 126),Z7162,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4805 u76 76) u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),Z5692,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2299,(R Z6786 u80 80),Z2299,Z2299⟩,⟨Z3505,Z7314,Z3505,Z3505⟩⟩,⟨⟨Z453,(R Z4991 u102 102),Z453,Z453⟩,⟨(R u126 Z1530 126),Z6005,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2556 u117 117),(R Z6867 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3733,Z7518,Z3733,Z3733⟩⟩,⟨⟨Z686,(R (R (R Z5329 u26 26) u90 90) u102 102),Z686,Z686⟩,⟨(R u43 Z1770 43),(R Z6324 u80 80),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z2842,(R Z7003 u95 95),Z2842,Z2842⟩,⟨(R Z4003 u76 76),(R (R Z7703 u95 95) u116 116),(R Z4003 u76 76),(R Z4003 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4632 u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z989 20),Z5516,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2083,Z6725,Z2083,Z2083⟩,⟨(R (R Z3260 u95 95) u128 128),(R Z7196 u80 80),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4848 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u120 Z1223 120),(R Z5761 u109 109),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u62 Z2362 62),Z6805,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3575,(R Z7403 u80 80),Z3575,Z3575⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5041,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1578,Z6076,Z1578,Z1578⟩,⟨Z2620,Z6889,Z2620,Z2620⟩,⟨Z3778,Z7572,Z3778,Z3778⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5352 u26 26) u90 90) u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1832,Z6404,Z1832,Z1832⟩,⟨(R u57 Z2939 57),(R Z7051 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4228,(R (R Z7785 u95 95) u116 116),Z4228,Z4228⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4718 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,Z5580,Z1076,Z1076⟩,⟨Z2177,Z6744,Z2177,Z2177⟩,⟨Z3376,Z7224,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z331 71),(R Z4897 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1359,(R Z5853 u117 117),Z1359,Z1359⟩,⟨Z2415,Z6826,Z2415,Z2415⟩,⟨Z3620,(R (R Z7447 u28 28) u80 80),Z3620,Z3620⟩⟩,⟨⟨(R Z571 u28 28),Z5212,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u1 Z1672 1),Z6168,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2664 u116 116),Z6920,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3825,(R Z7598 u95 95),Z3825,Z3825⟩⟩,⟨⟨Z779,(R (R Z5375 u26 26) u90 90),Z779,Z779⟩,⟨(R Z1868 u116 116),Z6469,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z7080 u80 80) u116 116),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,⟨(R (R Z4286 u26 26) u90 90),(R Z7840 u116 116),(R (R Z4286 u26 26) u90 90),(R (R Z4286 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4783 u76 76),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1116,(R Z5653 u102 102),Z1116,Z1116⟩,⟨Z2242,(R Z6762 u116 116),Z2242,Z2242⟩,⟨Z3434,Z7280,Z3434,Z3434⟩⟩,⟨⟨Z387,Z4954,Z387,Z387⟩,⟨(R u124 Z1427 124),Z5964,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z6848 u95 95),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3668,Z7490,Z3668,Z3668⟩⟩,⟨⟨(R Z649 u109 109),Z5276,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1729,Z6244,Z1729,Z1729⟩,⟨Z2772,Z6952,Z2772,Z2772⟩,⟨Z3879,Z7631,Z3879,Z3879⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5407 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z6576 u95 95),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R u124 (R (R Z3118 u116 116) u122 122) 124) u128 128),Z7111,(R (R u124 (R (R Z3118 u116 116) u122 122) 124) u128 128),(R (R u124 (R (R Z3118 u116 116) u122 122) 124) u128 128)⟩,Z4396⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4530 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),Z5467,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2018 71),Z6708,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u126 (R Z3210 u122 122) 126) u128 128),Z7171,(R (R u126 (R Z3210 u122 122) 126) u128 128),(R (R u126 (R Z3210 u122 122) 126) u128 128)⟩⟩,⟨⟨Z268,(R (R Z4818 u76 76) u109 109),Z268,Z268⟩,⟨(R u71 Z1158 71),(R (R Z5709 u102 102) u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2310,(R (R Z6791 u80 80) u116 116),Z2310,Z2310⟩,⟨Z3519,Z7347,Z3519,Z3519⟩⟩,⟨⟨Z484,Z4997,Z484,Z484⟩,⟨(R u126 Z1542 126),Z6020,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2582,Z6873,Z2582,Z2582⟩,⟨Z3739,(R (R Z7529 u28 28) u116 116),Z3739,Z3739⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z5334 u26 26) u90 90),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1813 u107 107),(R Z6340 u80 80),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2851,Z7023,Z2851,Z2851⟩,⟨(R Z4030 u76 76),(R Z7728 u116 116),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4646 u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1030,Z5525,Z1030,Z1030⟩,⟨(R u121 Z2117 121),Z6731,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3325,Z7202,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4858 u76 76) u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1235,(R Z5817 u109 109),Z1235,Z1235⟩,⟨(R u62 Z2368 62),(R Z6809 u95 95),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3594,(R (R Z7409 u80 80) u116 116),Z3594,Z3594⟩⟩,⟨⟨Z547,(R Z5053 u117 117),Z547,Z547⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6100,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2635,Z6893,Z2635,Z2635⟩,⟨Z3784,Z7582,Z3784,Z3784⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5357 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1840 u40 40),Z6424,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u57 Z2946 57),Z7061,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4259 u26 26) u90 90),(R Z7806 u116 116),(R (R Z4259 u26 26) u90 90),(R (R Z4259 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4736 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1082,(R (R Z5604 u102 102) u117 117),Z1082,Z1082⟩,⟨(R Z2186 u122 122),(R Z6749 u80 80),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3385,(R Z7246 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4938 u26 26) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1364 u28 28),Z5878,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2437,Z6832,Z2437,Z2437⟩,⟨Z3641,(R Z7461 u80 80),Z3641,Z3641⟩⟩,⟨⟨Z606,(R Z5227 u109 109),Z606,Z606⟩,⟨(R u65 Z1692 65),Z6184,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u20 Z2676 20),Z6926,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3839,Z7605,Z3839,Z3839⟩⟩,⟨⟨Z811,(R (R Z5381 u26 26) u90 90),Z811,Z811⟩,⟨Z1876,(R Z6488 u116 116),Z1876,Z1876⟩,⟨(R u57 (R u43 Z3030 43) 57),Z7089,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩,⟨(R (R Z4295 u26 26) u90 90),(R Z7852 u116 116),(R (R Z4295 u26 26) u90 90),(R (R Z4295 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z4787 u26 26) u76 76) u90 90),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1123,(R (R Z5659 u102 102) u117 117),Z1123,Z1123⟩,⟨(R u43 Z2247 43),Z6772,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3445,(R Z7288 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z404 1),Z4965,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1459,Z5976,Z1459,Z1459⟩,⟨(R u104 Z2485 104),(R Z6853 u95 95),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3675,Z7497,Z3675,Z3675⟩⟩,⟨⟨Z653,(R Z5309 u117 117),Z653,Z653⟩,⟨Z1746,(R Z6260 u95 95),Z1746,Z1746⟩,⟨(R u62 Z2789 62),(R Z6961 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3883,(R Z7641 u116 116),Z3883,Z3883⟩⟩,⟨⟨Z897,Z5418,Z897,Z897⟩,⟨Z1934,(R (R Z6596 u95 95) u116 116),Z1934,Z1934⟩,⟨(R (R u124 (R (R Z3123 u116 116) u122 122) 124) u128 128),(R Z7126 u116 116),(R (R u124 (R (R Z3123 u116 116) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u116 116) u122 122) 124) u128 128)⟩,(R Z4408 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4448,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5430,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z6632,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7145,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4793 u26 26) u76 76) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1128,Z5671,Z1128,Z1128⟩,⟨Z2257,(R Z6779 u80 80),Z2257,Z2257⟩,⟨Z3469,(R Z7296 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z424 65),(R Z4975 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1471 u30 30),Z5988,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 Z2512 57),Z6859,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3712,Z7505,Z3712,Z3712⟩⟩,⟨⟨(R Z675 u30 30),(R (R (R Z5319 u26 26) u90 90) u109 109),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1759 u102 102),(R Z6288 u116 116),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u126 Z2816 126),Z6976,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z3973 u76 76),Z7674,(R Z3973 u76 76),(R Z3973 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4559 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z974 20),(R Z5487 u109 109),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u104 Z2061 104),(R Z6716 u80 80),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3231,Z7185,Z3231,Z3231⟩⟩,⟨⟨(R Z295 u102 102),(R Z4837 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1174 71),(R (R Z5726 u102 102) u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2320,(R Z6797 u95 95),Z2320,Z2320⟩,⟨Z3528,Z7377,Z3528,Z3528⟩⟩,⟨⟨(R Z491 u90 90),(R Z5029 u109 109),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1557,Z6040,Z1557,Z1557⟩,⟨(R (R Z2607 u116 116) u122 122),Z6882,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3759,Z7553,Z3759,Z3759⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z5342 u26 26) u90 90),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1818,Z6360,Z1818,Z1818⟩,⟨(R u120 Z2860 120),Z7037,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z4076,(R (R (R Z7739 u28 28) u95 95) u116 116),Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4676,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1049,(R Z5561 u109 109),Z1049,Z1049⟩,⟨Z2159,Z6736,Z2159,Z2159⟩,⟨Z3351,(R Z7213 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1279 121),(R (R Z5828 u109 109) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2401,(R Z6816 u116 116),Z2401,Z2401⟩,⟨Z3611,(R Z7419 u80 80),Z3611,Z3611⟩⟩,⟨⟨Z555,(R (R Z5198 u26 26) u90 90),Z555,Z555⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),Z6120,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩,⟨Z2657,(R Z6899 u116 116),Z2657,Z2657⟩,⟨Z3803,(R Z7589 u28 28),Z3803,Z3803⟩⟩,⟨⟨Z770,(R (R (R (R Z5365 u26 26) u90 90) u102 102) u109 109),Z770,Z770⟩,⟨(R u104 Z1849 104),Z6440,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u121 Z2957 121),(R Z7071 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4267 u26 26) u90 90),(R Z7821 u116 116),(R (R Z4267 u26 26) u90 90),(R (R Z4267 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4743 u76 76) u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,(R Z5634 u117 117),Z1103,Z1103⟩,⟨(R u43 Z2198 43),(R Z6754 u28 28),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3415,(R Z7259 u95 95),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4944 u26 26) u90 90) u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1375,(R Z5918 u95 95),Z1375,Z1375⟩,⟨(R Z2452 u107 107),Z6838,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3651,(R Z7475 u80 80),Z3651,Z3651⟩⟩,⟨⟨Z623,Z5246,Z623,Z623⟩,⟨(R u65 Z1701 65),Z6212,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2731,(R Z6935 u80 80),Z2731,Z2731⟩,⟨Z3868,Z7619,Z3868,Z3868⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5396 u26 26) u90 90) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1893,Z6511,Z1893,Z1893⟩,⟨(R u124 (R u121 Z3045 121) 124),(R Z7097 u28 28),(R u124 (R u121 Z3045 121) 124),(R u124 (R u121 Z3045 121) 124)⟩,(R (R Z4310 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4473,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z919 20),Z5442,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u7 Z1996 7),Z6652,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7156 u116 116),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4799 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5686 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u124 Z2285 124),(R (R Z6783 u28 28) u80 80),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3473,(R Z7301 u80 80),Z3473,Z3473⟩⟩,⟨⟨(R u65 Z431 65),Z4986,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1497 u95 95),Z6000,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u121 Z2542 121),Z6863,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3718,(R Z7513 u95 95),Z3718,Z3718⟩⟩,⟨⟨Z683,(R (R Z5326 u26 26) u90 90),Z683,Z683⟩,⟨(R Z1763 u102 102),(R Z6304 u80 80),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2838,Z6986,Z2838,Z2838⟩,⟨(R (R (R Z3986 u26 26) u76 76) u90 90),(R Z7691 u28 28),(R (R (R Z3986 u26 26) u76 76) u90 90),(R (R (R Z3986 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4623 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z982 20),(R Z5505 u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6720,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z3254,(R (R Z7192 u28 28) u80 80),Z3254,Z3254⟩⟩,⟨⟨(R u7 Z302 7),(R Z4842 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1206 u56 56),(R (R Z5739 u102 102) u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u62 Z2356 62),Z6802,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3546,Z7387,Z3546,Z3546⟩⟩,⟨⟨Z514,Z5036,Z514,Z514⟩,⟨Z1566,Z6056,Z1566,Z1566⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6886 u80 80),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3764,(R Z7564 u116 116),Z3764,Z3764⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5347 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1826,Z6392,Z1826,Z1826⟩,⟨(R u120 (R u104 Z2920 104) 120),(R Z7043 u28 28),(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,⟨(R (R Z4191 u26 26) u90 90),(R Z7770 u95 95),(R (R Z4191 u26 26) u90 90),(R (R Z4191 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4706,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1073 u117 117),(R Z5573 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2166,Z6740,Z2166,Z2166⟩,⟨Z3372,(R Z7218 u95 95),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z328 71),(R Z4888 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1352,Z5842,Z1352,Z1352⟩,⟨(R u43 Z2407 43),Z6821,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3616,(R Z7438 u80 80),Z3616,Z3616⟩⟩,⟨⟨Z564,(R (R Z5203 u26 26) u90 90),Z564,Z564⟩,⟨Z1659,Z6144,Z1659,Z1659⟩,⟨(R Z2661 u116 116),(R Z6915 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3821,(R Z7594 u28 28),Z3821,Z3821⟩⟩,⟨⟨Z775,(R (R (R (R Z5369 u26 26) u90 90) u102 102) u117 117),Z775,Z775⟩,⟨(R u104 Z1857 104),(R Z6460 u95 95),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2961 121),(R Z7076 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4276 u26 26) u90 90),(R Z7830 u116 116),(R (R Z4276 u26 26) u90 90),(R (R Z4276 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4750 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1112,Z5642,Z1112,Z1112⟩,⟨(R u43 Z2207 43),Z6758,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3427,Z7275,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4948 u26 26) u90 90) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1389 u95 95),Z5956,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2461,(R Z6844 u28 28),Z2461,Z2461⟩,⟨Z3663,(R Z7483 u80 80),Z3663,Z3663⟩⟩,⟨⟨Z637,(R (R Z5260 u102 102) u109 109),Z637,Z637⟩,⟨Z1723,Z6232,Z1723,Z1723⟩,⟨Z2740,(R (R Z6944 u80 80) u116 116),Z2740,Z2740⟩,⟨Z3876,Z7627,Z3876,Z3876⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5402 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1919 u102 102) u109 109),Z6532,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u121 Z3057 121),Z7104,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4522 u102 102) u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z961,(R (R Z5460 u102 102) u117 117),Z961,Z961⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6668 u116 116),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 Z3207 126),Z7167,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z247,(R Z4812 u76 76),Z247,Z247⟩,⟨(R u7 Z1146 7),(R Z5698 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2304,(R Z6787 u80 80),Z2304,Z2304⟩,⟨Z3509,(R Z7322 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R Z461 u26 26),Z4992,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u126 Z1535 126),Z6007,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2560,Z6868,Z2560,Z2560⟩,⟨Z3735,(R Z7520 u116 116),Z3735,Z3735⟩⟩,⟨⟨Z687,(R (R Z5330 u26 26) u90 90),Z687,Z687⟩,⟨(R u43 Z1773 43),(R Z6328 u80 80),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R Z2848 u56 56),Z7010,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R (R Z4006 u76 76) u102 102),Z7712,(R (R Z4006 u76 76) u102 102),(R (R Z4006 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4633 u109 109) u117 117),Z35,Z35⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5517 u117 117),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6727,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R (R Z3261 u95 95) u128 128),(R Z7198 u80 80),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4849 u76 76) u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u120 Z1224 120),(R Z5762 u109 109),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u62 Z2364 62),Z6806,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3589,(R Z7405 u80 80),Z3589,Z3589⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5046,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1579,Z6080,Z1579,Z1579⟩,⟨Z2623,Z6890,Z2623,Z2623⟩,⟨Z3780,(R Z7578 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5353 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1833,Z6408,Z1833,Z1833⟩,⟨(R u57 Z2941 57),Z7054,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4232,(R (R Z7794 u95 95) u116 116),Z4232,Z4232⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4719 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,(R Z5583 u117 117),Z1077,Z1077⟩,⟨Z2180,Z6745,Z2180,Z2180⟩,⟨Z3378,(R Z7225 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4900 u76 76) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1360,(R Z5859 u117 117),Z1360,Z1360⟩,⟨(R u43 Z2418 43),(R Z6827 u116 116),(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3632,(R (R Z7450 u28 28) u80 80),Z3632,Z3632⟩⟩,⟨⟨(R Z572 u28 28),Z5221,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u1 Z1677 1),Z6172,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2665,(R Z6923 u95 95),Z2665,Z2665⟩,⟨Z3830,(R Z7599 u95 95),Z3830,Z3830⟩⟩,⟨⟨Z780,(R (R Z5376 u26 26) u90 90),Z780,Z780⟩,⟨Z1871,Z6472,Z1871,Z1871⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7082,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R Z4288 u26 26) u90 90),Z7841,(R (R Z4288 u26 26) u90 90),(R (R Z4288 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R (R Z4784 u26 26) u76 76) u90 90),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1118,(R (R Z5655 u102 102) u109 109),Z1118,Z1118⟩,⟨(R u43 Z2243 43),Z6763,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3439,(R Z7281 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u1 Z389 1),(R Z4958 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5968,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z6849 u95 95),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3670,(R Z7491 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R Z650 u109 109),(R Z5287 u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1734,Z6248,Z1734,Z1734⟩,⟨(R u62 Z2777 62),Z6953,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3880,(R Z7632 u116 116),Z3880,Z3880⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1930,(R Z6580 u95 95),Z1930,Z1930⟩,⟨(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128),Z7112,(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128),(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128)⟩,Z4400⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4531 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z968 u84 84),(R Z5469 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2019 71),(R Z6712 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3211,(R Z7173 u80 80),Z3211,Z3211⟩⟩,⟨⟨Z269,(R (R Z4822 u76 76) u117 117),Z269,Z269⟩,⟨(R u71 Z1161 71),(R Z5710 u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2313,Z6793,Z2313,Z2313⟩,⟨Z3521,(R Z7351 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4998 u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u126 Z1546 126),(R Z6024 u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2585,Z6878,Z2585,Z2585⟩,⟨Z3741,(R Z7533 u95 95),Z3741,Z3741⟩⟩,⟨⟨(R Z700 u80 80),(R (R (R Z5336 u26 26) u90 90) u117 117),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1814,(R (R Z6344 u80 80) u116 116),Z1814,Z1814⟩,⟨(R u120 Z2856 120),Z7024,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨(R Z4032 u76 76),(R Z7732 u116 116),(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4647 u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1032,Z5527,Z1032,Z1032⟩,⟨(R u121 Z2119 121),Z6732,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3326,Z7204,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4860 u76 76) u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1248 57),(R Z5818 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2386 126),Z6811,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3606,(R Z7412 u80 80),Z3606,Z3606⟩⟩,⟨⟨Z548,(R (R Z5193 u26 26) u90 90),Z548,Z548⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6104,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2637,Z6894,Z2637,Z2637⟩,⟨Z3786,Z7584,Z3786,Z3786⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5358 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1842,Z6425,Z1842,Z1842⟩,⟨(R u57 Z2948 57),Z7062,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R (R Z4260 u26 26) u90 90),Z7812,(R (R Z4260 u26 26) u90 90),(R (R Z4260 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨Z88,(R Z4737 u76 76),Z88,Z88⟩,⟨Z1086,(R Z5607 u102 102),Z1086,Z1086⟩,⟨(R Z2187 u122 122),Z6750,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3386,(R (R Z7248 u28 28) u95 95),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4939 u26 26) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1365 u28 28),Z5898,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2448 u107 107) u109 109),Z6833,(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,⟨Z3642,(R Z7465 u80 80),Z3642,Z3642⟩⟩,⟨⟨Z609,(R Z5231 u117 117),Z609,Z609⟩,⟨(R u65 Z1694 65),Z6188,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u20 Z2682 20),Z6929,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3840,Z7612,Z3840,Z3840⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5390 u26 26) u90 90) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1877,Z6492,Z1877,Z1877⟩,⟨(R u57 Z3031 57),Z7091,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4296 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R (R Z4788 u26 26) u76 76) u90 90) u102 102),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1124,(R Z5662 u102 102),Z1124,Z1124⟩,⟨(R u43 Z2249 43),Z6773,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3446,(R Z7290 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z405 1),Z4966,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1461,Z5977,Z1461,Z1461⟩,⟨(R u104 Z2491 104),(R (R Z6854 u95 95) u116 116),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3677,Z7498,Z3677,Z3677⟩⟩,⟨⟨Z654,(R (R Z5314 u26 26) u90 90),Z654,Z654⟩,⟨Z1752,Z6264,Z1752,Z1752⟩,⟨(R u62 Z2790 62),Z6964,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3884,(R Z7654 u95 95),Z3884,Z3884⟩⟩,⟨⟨Z909,(R Z5420 u102 102),Z909,Z909⟩,⟨(R Z1945 u40 40),(R Z6600 u95 95),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z3124,(R (R Z7135 u28 28) u116 116),Z3124,Z3124⟩,Z4418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4452,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z915 u90 90),(R Z5435 u109 109),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1992 7),Z6644,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7148,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,(R Z5680 u109 109),Z1129,Z1129⟩,⟨Z2279,(R Z6780 u80 80),Z2279,Z2279⟩,⟨Z3470,(R (R Z7298 u80 80) u95 95),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z427 65),Z4979,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1481,(R Z5992 u28 28),Z1481,Z1481⟩,⟨(R u57 Z2518 57),Z6860,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3713,Z7506,Z3713,Z3713⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z5320 u26 26) u90 90),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1760 u102 102),Z6292,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2825,Z6979,Z2825,Z2825⟩,⟨(R Z3974 u76 76),(R Z7676 u116 116),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4567,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z976 20),(R Z5495 u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6717,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R Z3232 u64 64),(R Z7188 u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4838 u76 76) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1182,(R (R (R Z5728 u102 102) u109 109) u117 117),Z1182,Z1182⟩,⟨Z2348,Z6798,Z2348,Z2348⟩,⟨Z3531,Z7384,Z3531,Z3531⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5031 u109 109),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1558,(R Z6044 u80 80),Z1558,Z1558⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6883 u116 116),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3760,(R Z7555 u116 116),Z3760,Z3760⟩⟩,⟨⟨Z705,(R (R (R Z5344 u26 26) u90 90) u109 109),Z705,Z705⟩,⟨Z1820,(R Z6368 u95 95),Z1820,Z1820⟩,⟨(R Z2877 u117 117),(R Z7038 u80 80),(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z4096,(R (R Z7746 u28 28) u116 116),Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4679 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1051,(R (R Z5562 u109 109) u117 117),Z1051,Z1051⟩,⟨Z2162,Z6737,Z2162,Z2162⟩,⟨Z3352,Z7215,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4882 u76 76) u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1280 121),(R Z5831 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u43 Z2402 43),Z6817,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3613,(R Z7420 u80 80),Z3613,Z3613⟩⟩,⟨⟨Z557,(R (R (R Z5200 u26 26) u90 90) u109 109),Z557,Z557⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),Z6124,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩,⟨Z2658,Z6900,Z2658,Z2658⟩,⟨Z3805,(R Z7590 u28 28),Z3805,Z3805⟩⟩,⟨⟨Z771,(R (R (R Z5366 u26 26) u90 90) u102 102),Z771,Z771⟩,⟨(R u104 Z1851 104),(R Z6444 u116 116),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2958 121),(R (R Z7072 u28 28) u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z4268 u26 26) u90 90),Z7822,(R (R Z4268 u26 26) u90 90),(R (R Z4268 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4744 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,Z5637,Z1105,Z1105⟩,⟨(R u43 Z2200 43),(R Z6755 u95 95),(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3420,(R Z7262 u95 95),Z3420,Z3420⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4945 u26 26) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1376,Z5930,Z1376,Z1376⟩,⟨(R (R Z2453 u107 107) u109 109),(R (R Z6839 u28 28) u95 95),(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3656,(R Z7476 u80 80),Z3656,Z3656⟩⟩,⟨⟨Z625,(R Z5247 u102 102),Z625,Z625⟩,⟨(R u65 Z1703 65),Z6220,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2732,(R Z6938 u80 80),Z2732,Z2732⟩,⟨Z3873,Z7620,Z3873,Z3873⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5397 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1894,Z6512,Z1894,Z1894⟩,⟨(R u124 (R u121 Z3046 121) 124),(R Z7098 u95 95),(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩,(R (R Z4311 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4484 u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z926 20),(R Z5443 u102 102),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1997 7),Z6660,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3197 126),Z7160,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4800 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),Z5688,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2290 u76 76) u107 107),(R (R Z6784 u80 80) u95 95),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3501,(R (R Z7305 u80 80) u116 116),Z3501,Z3501⟩⟩,⟨⟨Z436,(R Z4987 u117 117),Z436,Z436⟩,⟨Z1498,Z6001,Z1498,Z1498⟩,⟨(R u121 Z2547 121),Z6865,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3719,Z7515,Z3719,Z3719⟩⟩,⟨⟨Z684,(R (R Z5327 u26 26) u90 90),Z684,Z684⟩,⟨(R Z1764 u102 102),(R Z6308 u80 80),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2839,(R Z6990 u116 116),Z2839,Z2839⟩,⟨(R (R (R Z3988 u26 26) u76 76) u90 90),(R (R Z7695 u28 28) u116 116),(R (R (R Z3988 u26 26) u76 76) u90 90),(R (R (R Z3988 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4627 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z983 20),(R Z5510 u102 102),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z6722 u95 95),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R Z3258 u128 128),(R (R Z7193 u80 80) u95 95),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4844 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u120 Z1212 120),(R (R Z5743 u102 102) u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u62 Z2358 62),Z6803,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3550,(R Z7398 u80 80),Z3550,Z3550⟩⟩,⟨⟨Z531,Z5037,Z531,Z531⟩,⟨Z1574,Z6060,Z1574,Z1574⟩,⟨Z2613,Z6887,Z2613,Z2613⟩,⟨Z3775,(R Z7566 u116 116),Z3775,Z3775⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1827,(R Z6396 u116 116),Z1827,Z1827⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z7049,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨Z4200,(R (R Z7774 u95 95) u116 116),Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4707,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1074 u117 117),Z5576,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2173,Z6741,Z2173,Z2173⟩,⟨Z3373,Z7221,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z329 71),(R Z4893 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1353,Z5846,Z1353,Z1353⟩,⟨(R u43 Z2412 43),Z6822,(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3618,(R (R Z7442 u80 80) u116 116),Z3618,Z3618⟩⟩,⟨⟨(R Z569 u28 28),(R (R (R Z5204 u26 26) u90 90) u117 117),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u1 Z1663 1),Z6148,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2662 u116 116),Z6918,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3823,(R (R Z7595 u28 28) u116 116),Z3823,Z3823⟩⟩,⟨⟨Z776,(R (R (R Z5372 u26 26) u90 90) u102 102),Z776,Z776⟩,⟨Z1859,Z6464,Z1859,Z1859⟩,⟨(R u121 Z2962 121),(R Z7078 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R (R Z4283 u26 26) u90 90) u109 109),Z7831,(R (R (R Z4283 u26 26) u90 90) u109 109),(R (R (R Z4283 u26 26) u90 90) u109 109)⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4768 u26 26) u76 76) u90 90),Z141,Z141⟩,⟨Z1113,(R Z5643 u117 117),Z1113,Z1113⟩,⟨(R u43 Z2210 43),Z6760,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3428,(R Z7276 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4951 u26 26) u90 90),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1390 u95 95),Z5960,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z6845 u28 28),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3665,(R (R Z7484 u80 80) u116 116),Z3665,Z3665⟩⟩,⟨⟨Z646,(R Z5262 u102 102),Z646,Z646⟩,⟨Z1724,(R Z6236 u80 80),Z1724,Z1724⟩,⟨Z2741,Z6946,Z2741,Z2741⟩,⟨Z3877,(R Z7628 u116 116),Z3877,Z3877⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5403 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z6548 u28 28),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z3059 121),(R Z7105 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4390 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4523 u102 102) u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z964 u84 84),(R Z5463 u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6672,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 Z3208 126),(R Z7168 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z261,(R Z4813 u76 76),Z261,Z261⟩,⟨(R u7 Z1148 7),Z5701,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2306,(R Z6789 u80 80),Z2306,Z2306⟩,⟨Z3510,Z7326,Z3510,Z3510⟩⟩,⟨⟨Z462,(R Z4994 u109 109),Z462,Z462⟩,⟨(R u126 Z1536 126),Z6008,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2576,Z6871,Z2576,Z2576⟩,⟨Z3737,Z7521,Z3737,Z3737⟩⟩,⟨⟨Z695,(R (R (R Z5332 u26 26) u90 90) u109 109),Z695,Z695⟩,⟨Z1777,(R Z6336 u80 80),Z1777,Z1777⟩,⟨(R Z2849 u56 56),Z7016,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨(R Z4010 u76 76),(R Z7716 u116 116),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4634 u109 109) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,Z5520,Z1023,Z1023⟩,⟨(R u57 Z2089 57),Z6728,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3319,(R Z7199 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4851 u76 76) u102 102) u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u120 Z1228 120),(R (R Z5764 u109 109) u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u62 Z2365 62),Z6807,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3591,(R Z7407 u80 80),Z3591,Z3591⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5047 u117 117),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1606,Z6092,Z1606,Z1606⟩,⟨Z2632,(R Z6891 u28 28),Z2632,Z2632⟩,⟨Z3782,(R Z7579 u95 95),Z3782,Z3782⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5355 u26 26) u90 90) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1834,(R Z6412 u28 28),Z1834,Z1834⟩,⟨(R u57 Z2943 57),Z7055,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R (R Z4255 u26 26) u90 90),Z7799,(R (R Z4255 u26 26) u90 90),(R (R Z4255 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4720 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,Z5591,Z1079,Z1079⟩,⟨(R Z2183 u122 122),(R Z6746 u116 116),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3382,Z7241,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4921 u26 26) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1362 u28 28),(R Z5865 u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2425,(R Z6829 u28 28),Z2425,Z2425⟩,⟨Z3633,(R (R (R Z7451 u28 28) u80 80) u116 116),Z3633,Z3633⟩⟩,⟨⟨Z599,Z5222,Z599,Z599⟩,⟨(R u1 Z1678 1),(R Z6176 u80 80),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2669,Z6924,Z2669,Z2669⟩,⟨Z3833,(R Z7602 u95 95),Z3833,Z3833⟩⟩,⟨⟨Z782,(R (R Z5377 u26 26) u90 90),Z782,Z782⟩,⟨Z1873,Z6480,Z1873,Z1873⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7087,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R (R Z4291 u26 26) u90 90),(R Z7842 u116 116),(R (R Z4291 u26 26) u90 90),(R (R Z4291 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4785 u26 26) u76 76) u90 90),Z163,Z163⟩,⟨Z1119,(R Z5656 u102 102),Z1119,Z1119⟩,⟨(R u43 Z2244 43),(R Z6764 u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3441,Z7282,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z392 1),Z4961,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1447,(R Z5969 u80 80),Z1447,Z1447⟩,⟨Z2481,(R Z6850 u95 95),Z2481,Z2481⟩,⟨Z3671,Z7494,Z3671,Z3671⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z5288 u109 109) u117 117),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1736,Z6252,Z1736,Z1736⟩,⟨(R u62 Z2780 62),(R Z6957 u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3881,Z7636,Z3881,Z3881⟩⟩,⟨⟨Z864,(R (R Z5411 u26 26) u90 90),Z864,Z864⟩,⟨Z1931,(R Z6588 u95 95),Z1931,Z1931⟩,⟨(R (R u124 (R Z3120 u122 122) 124) u128 128),(R Z7116 u116 116),(R (R u124 (R Z3120 u122 122) 124) u128 128),(R (R u124 (R Z3120 u122 122) 124) u128 128)⟩,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4539 u102 102) u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z969,Z5472,Z969,Z969⟩,⟨(R u71 Z2021 71),Z6713,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3228,Z7175,Z3228,Z3228⟩⟩,⟨⟨Z270,(R Z4825 u76 76),Z270,Z270⟩,⟨(R u71 Z1165 71),(R (R Z5713 u102 102) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2316,Z6794,Z2316,Z2316⟩,⟨Z3522,(R Z7356 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z5004 u102 102) u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1547 u90 90),Z6028,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2586,(R Z6879 u116 116),Z2586,Z2586⟩,⟨Z3754,Z7543,Z3754,Z3754⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z5339 u26 26) u90 90),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R Z1815 u107 107),(R Z6348 u80 80),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u120 Z2857 120),(R Z7025 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨(R (R Z4059 u26 26) u90 90),(R (R Z7733 u28 28) u95 95),(R (R Z4059 u26 26) u90 90),(R (R Z4059 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4648 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1044,(R (R Z5534 u102 102) u109 109),Z1044,Z1044⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z6733 u80 80),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3328,Z7207,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z320 71),(R Z4861 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1274 121),(R (R Z5819 u109 109) u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u126 Z2390 126),Z6812,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3608,(R (R Z7413 u28 28) u80 80),Z3608,Z3608⟩⟩,⟨⟨Z550,(R (R Z5195 u26 26) u90 90),Z550,Z550⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6108,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2639,Z6895,Z2639,Z2639⟩,⟨Z3787,Z7585,Z3787,Z3787⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5359 u26 26) u90 90) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1844 u40 40),Z6427,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u121 Z2954 121),(R Z7066 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4263 u26 26) u90 90),(R Z7813 u116 116),(R (R Z4263 u26 26) u90 90),(R (R Z4263 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4739 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,(R Z5626 u109 109),Z1088,Z1088⟩,⟨(R Z2188 u122 122),Z6751,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3388,(R Z7250 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4940 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1366 u28 28),Z5902,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2449 u107 107) u109 109),Z6835,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3644,(R (R Z7466 u80 80) u116 116),Z3644,Z3644⟩⟩,⟨⟨Z615,(R Z5239 u109 109),Z615,Z615⟩,⟨(R u65 Z1695 65),Z6192,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2722,Z6931,Z2722,Z2722⟩,⟨Z3854,Z7614,Z3854,Z3854⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5391 u26 26) u90 90) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1879,(R Z6500 u95 95),Z1879,Z1879⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z7093 u116 116),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩,(R (R (R Z4298 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4789 u26 26) u76 76) u90 90),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1125,(R Z5664 u109 109),Z1125,Z1125⟩,⟨(R u43 Z2251 43),Z6775,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3447,Z7291,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z415 65),(R Z4968 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1464,Z5979,Z1464,Z1464⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6855 u95 95),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3707,(R Z7499 u116 116),Z3707,Z3707⟩⟩,⟨⟨Z656,(R (R Z5315 u26 26) u90 90),Z656,Z656⟩,⟨Z1753,Z6268,Z1753,Z1753⟩,⟨(R u62 Z2792 62),Z6965,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3885,Z7661,Z3885,Z3885⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5423 u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1949,Z6608,Z1949,Z1949⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7138 u95 95),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,Z4420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4465,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5438,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),(R Z6647 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7154,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5682 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u124 Z2280 124),(R Z6781 u80 80),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3471,(R Z7299 u80 80),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z428 65),(R Z4983 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1495 u95 95),(R Z5995 u95 95),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u121 Z2535 121),(R Z6861 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3715,(R Z7510 u116 116),Z3715,Z3715⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z5321 u26 26) u90 90),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1761 u102 102),(R Z6296 u80 80),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2836,(R Z6980 u116 116),Z2836,Z2836⟩,⟨(R Z3976 u76 76),(R Z7685 u116 116),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4575 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z977 20),(R Z5499 u117 117),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6718,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R Z3233 u64 64),(R Z7189 u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4839 u76 76),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u20 Z1187 20),(R (R Z5734 u102 102) u117 117),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u62 Z2351 62),Z6799,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3534,Z7385,Z3534,Z3534⟩⟩,⟨⟨Z493,(R (R Z5032 u109 109) u117 117),Z493,Z493⟩,⟨Z1560,Z6048,Z1560,Z1560⟩,⟨(R (R Z2610 u116 116) u122 122),Z6884,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3762,Z7561,Z3762,Z3762⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5345 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1821,Z6376,Z1821,Z1821⟩,⟨(R u120 (R u104 Z2907 104) 120),Z7040,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,⟨Z4102,(R (R Z7752 u28 28) u116 116),Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4692,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1070,(R Z5565 u109 109),Z1070,Z1070⟩,⟨Z2163,(R Z6738 u28 28),Z2163,Z2163⟩,⟨Z3353,Z7216,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z326 71),(R Z4884 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1282 u90 90),(R (R Z5834 u109 109) u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2403,Z6818,Z2403,Z2403⟩,⟨Z3614,(R (R Z7421 u80 80) u116 116),Z3614,Z3614⟩⟩,⟨⟨Z559,(R (R Z5201 u26 26) u90 90),Z559,Z559⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),Z6128,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩,⟨Z2659,Z6905,Z2659,Z2659⟩,⟨Z3806,(R Z7591 u28 28),Z3806,Z3806⟩⟩,⟨⟨Z773,(R (R (R Z5367 u26 26) u90 90) u102 102),Z773,Z773⟩,⟨Z1853,Z6448,Z1853,Z1853⟩,⟨(R u121 Z2959 121),(R Z7074 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R (R Z4271 u26 26) u90 90) u102 102),Z7827,(R (R (R Z4271 u26 26) u90 90) u102 102),(R (R (R Z4271 u26 26) u90 90) u102 102)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4746 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1107,Z5638,Z1107,Z1107⟩,⟨(R u43 Z2204 43),Z6756,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3422,Z7269,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4946 u26 26) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1377,Z5942,Z1377,Z1377⟩,⟨Z2454,(R Z6841 u28 28),Z2454,Z2454⟩,⟨Z3658,(R (R Z7477 u80 80) u116 116),Z3658,Z3658⟩⟩,⟨⟨Z628,Z5251,Z628,Z628⟩,⟨(R u65 Z1704 65),Z6224,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2735,(R Z6939 u80 80),Z2735,Z2735⟩,⟨Z3874,(R Z7621 u116 116),Z3874,Z3874⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5398 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1895,Z6524,Z1895,Z1895⟩,⟨(R u124 (R u121 Z3048 121) 124),Z7100,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩,(R (R Z4312 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4490,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z943,Z5447,Z943,Z943⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6661,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 Z3198 126),(R Z7161 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4803 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5689 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2297,(R Z6785 u80 80),Z2297,Z2297⟩,⟨Z3503,Z7309,Z3503,Z3503⟩⟩,⟨⟨Z440,Z4990,Z440,Z440⟩,⟨(R Z1499 u95 95),Z6004,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u121 Z2548 121),Z6866,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3722,Z7516,Z3722,Z3722⟩⟩,⟨⟨Z685,(R (R Z5328 u26 26) u90 90),Z685,Z685⟩,⟨Z1765,(R (R Z6316 u80 80) u95 95),Z1765,Z1765⟩,⟨Z2840,(R Z6994 u28 28),Z2840,Z2840⟩,⟨(R Z4002 u76 76),(R Z7699 u95 95),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4630 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z986 20),(R Z5513 u109 109),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6724,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R (R Z3259 u95 95) u128 128),(R Z7195 u80 80),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4845 u76 76) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u120 Z1217 120),(R (R Z5749 u102 102) u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u62 Z2360 62),(R Z6804 u116 116),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3572,(R Z7400 u80 80),Z3572,Z3572⟩⟩,⟨⟨(R Z540 u76 76),(R Z5038 u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1577,(R Z6068 u95 95),Z1577,Z1577⟩,⟨Z2619,Z6888,Z2619,Z2619⟩,⟨Z3776,(R Z7568 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5351 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1828,Z6400,Z1828,Z1828⟩,⟨(R u57 Z2938 57),Z7050,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z4227,(R (R Z7780 u95 95) u116 116),Z4227,Z4227⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4708,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1075 u117 117),(R Z5577 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2175,Z6742,Z2175,Z2175⟩,⟨Z3375,Z7223,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4894 u76 76) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1358,(R Z5849 u117 117),Z1358,Z1358⟩,⟨(R u43 Z2413 43),Z6823,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3619,(R (R Z7446 u28 28) u80 80),Z3619,Z3619⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z5207 u26 26) u90 90),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u1 Z1666 1),Z6160,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2663 u116 116),Z6919,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3824,(R Z7596 u28 28),Z3824,Z3824⟩⟩,⟨⟨Z777,(R (R (R Z5374 u26 26) u90 90) u109 109),Z777,Z777⟩,⟨(R u104 Z1862 104),Z6468,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u121 Z2963 121),(R Z7079 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R (R Z4284 u26 26) u90 90) u109 109),(R Z7832 u116 116),(R (R (R Z4284 u26 26) u90 90) u109 109),(R (R (R Z4284 u26 26) u90 90) u109 109)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4777 u76 76),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1114,(R Z5649 u117 117),Z1114,Z1114⟩,⟨(R u43 Z2212 43),Z6761,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3430,Z7279,Z3430,Z3430⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4952,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1393 u95 95),Z5963,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2477 u64 64),(R (R Z6846 u28 28) u116 116),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3666,(R (R Z7486 u80 80) u116 116),Z3666,Z3666⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z5264 u102 102) u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1726,Z6240,Z1726,Z1726⟩,⟨Z2744,Z6948,Z2744,Z2744⟩,⟨Z3878,(R Z7630 u116 116),Z3878,Z3878⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z6572 u95 95),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u124 Z3107 124),Z7106,(R u124 Z3107 124),(R u124 Z3107 124)⟩,(R Z4392 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4527 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),(R Z5465 u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2016 71),(R Z6704 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3209 126),(R Z7170 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z267,(R Z4814 u76 76),Z267,Z267⟩,⟨(R u7 Z1149 7),(R Z5704 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2308,(R Z6790 u80 80),Z2308,Z2308⟩,⟨Z3517,Z7337,Z3517,Z3517⟩⟩,⟨⟨Z473,Z4995,Z473,Z473⟩,⟨(R u126 Z1541 126),Z6016,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2581,(R Z6872 u116 116),Z2581,Z2581⟩,⟨Z3738,(R (R Z7522 u28 28) u95 95),Z3738,Z3738⟩⟩,⟨⟨Z696,(R (R Z5333 u26 26) u90 90),Z696,Z696⟩,⟨Z1788,(R Z6337 u80 80),Z1788,Z1788⟩,⟨(R Z2850 u56 56),(R Z7020 u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨(R Z4011 u76 76),(R Z7721 u116 116),(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4636 u109 109) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1027,(R Z5524 u109 109),Z1027,Z1027⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6729 u116 116),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3321,(R (R Z7200 u80 80) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4854 u76 76) u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1229 u84 84),(R Z5785 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 Z2367 62),(R Z6808 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3593,(R Z7408 u80 80),Z3593,Z3593⟩⟩,⟨⟨(R Z545 u107 107),Z5050,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1614,(R Z6096 u116 116),Z1614,Z1614⟩,⟨Z2634,(R Z6892 u95 95),Z2634,Z2634⟩,⟨Z3783,Z7581,Z3783,Z3783⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5356 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1838,(R Z6416 u95 95),Z1838,Z1838⟩,⟨(R u57 Z2945 57),Z7060,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4256 u26 26) u90 90),(R Z7801 u116 116),(R (R Z4256 u26 26) u90 90),(R (R Z4256 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4735 u26 26) u76 76) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1080,(R Z5602 u102 102),Z1080,Z1080⟩,⟨(R Z2185 u122 122),Z6748,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3384,Z7242,Z3384,Z3384⟩⟩,⟨⟨Z334,(R (R Z4937 u26 26) u90 90),Z334,Z334⟩,⟨(R Z1363 u28 28),Z5874,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2435,(R Z6830 u95 95),Z2435,Z2435⟩,⟨Z3635,(R (R Z7455 u80 80) u95 95),Z3635,Z3635⟩⟩,⟨⟨Z605,Z5223,Z605,Z605⟩,⟨(R u65 Z1689 65),Z6180,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u20 Z2670 20),Z6925,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3837,(R (R Z7603 u95 95) u116 116),Z3837,Z3837⟩⟩,⟨⟨Z783,(R (R (R Z5378 u26 26) u90 90) u117 117),Z783,Z783⟩,⟨Z1874,Z6484,Z1874,Z1874⟩,⟨(R u57 Z3029 57),Z7088,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R (R Z4292 u26 26) u90 90),(R Z7849 u116 116),(R (R Z4292 u26 26) u90 90),(R (R Z4292 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4786 u26 26) u76 76) u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1121,(R Z5658 u102 102),Z1121,Z1121⟩,⟨(R u43 Z2246 43),Z6766,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3443,Z7287,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z398 1),(R Z4962 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1458,(R Z5972 u80 80),Z1458,Z1458⟩,⟨(R u104 Z2482 104),(R Z6852 u95 95),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3674,Z7495,Z3674,Z3674⟩⟩,⟨⟨Z652,(R Z5299 u117 117),Z652,Z652⟩,⟨Z1741,(R Z6256 u28 28),Z1741,Z1741⟩,⟨(R u62 Z2781 62),Z6960,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3882,Z7637,Z3882,Z3882⟩⟩,⟨⟨(R u20 Z877 20),(R (R (R Z5414 u26 26) u90 90) u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1933,(R Z6592 u95 95),Z1933,Z1933⟩,⟨(R u124 (R (R Z3121 u116 116) u122 122) 124),Z7122,(R u124 (R (R Z3121 u116 116) u122 122) 124),(R u124 (R (R Z3121 u116 116) u122 122) 124)⟩,(R Z4405 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4551 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z971 20),(R Z5483 u109 109),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2022 71),Z6714,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3229,(R Z7179 u95 95),Z3229,Z3229⟩⟩,⟨⟨Z290,(R Z4833 u76 76),Z290,Z290⟩,⟨(R u71 Z1167 71),(R Z5716 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2318,Z6795,Z2318,Z2318⟩,⟨Z3524,(R Z7364 u95 95),Z3524,Z3524⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5005 u102 102),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1554,Z6032,Z1554,Z1554⟩,⟨Z2596,Z6880,Z2596,Z2596⟩,⟨Z3756,(R Z7544 u116 116),Z3756,Z3756⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z5340 u26 26) u90 90),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1816 u107 107),Z6352,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u120 Z2858 120),Z7026,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨(R (R Z4060 u26 26) u90 90),(R (R Z7734 u28 28) u95 95),(R (R Z4060 u26 26) u90 90),(R (R Z4060 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4651,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1046,(R (R Z5538 u102 102) u117 117),Z1046,Z1046⟩,⟨Z2151,Z6734,Z2151,Z2151⟩,⟨Z3333,Z7209,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4864 u76 76) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1276 121),(R Z5822 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2393 126),Z6814,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3609,(R Z7416 u80 80),Z3609,Z3609⟩⟩,⟨⟨Z551,(R (R Z5196 u26 26) u90 90),Z551,Z551⟩,⟨Z1643,(R Z6111 u80 80),Z1643,Z1643⟩,⟨Z2652,Z6897,Z2652,Z2652⟩,⟨Z3789,(R Z7586 u116 116),Z3789,Z3789⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5362 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u104 Z1845 104),Z6428,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u121 Z2955 121),(R Z7068 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4264 u26 26) u90 90),(R Z7815 u116 116),(R (R Z4264 u26 26) u90 90),(R (R Z4264 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4740 u76 76) u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5631 u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u43 Z2194 43),Z6752,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3390,(R Z7254 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4941 u26 26) u90 90) u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1369,Z5906,Z1369,Z1369⟩,⟨(R (R Z2450 u107 107) u109 109),Z6836,(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,⟨Z3645,(R Z7471 u80 80),Z3645,Z3645⟩⟩,⟨⟨Z620,Z5242,Z620,Z620⟩,⟨(R u65 Z1698 65),(R Z6200 u95 95),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2723,(R Z6932 u80 80),Z2723,Z2723⟩,⟨Z3861,Z7615,Z3861,Z3861⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5392 u26 26) u90 90) u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1885,Z6508,Z1885,Z1885⟩,⟨(R u57 Z3033 57),Z7095,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R (R Z4299 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R (R Z4791 u26 26) u76 76) u90 90) u109 109),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1126,Z5665,Z1126,Z1126⟩,⟨Z2253,Z6776,Z2253,Z2253⟩,⟨Z3451,(R Z7293 u80 80),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z418 65),(R Z4971 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1469 u30 30),Z5980,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2507,Z6856,Z2507,Z2507⟩,⟨Z3708,Z7500,Z3708,Z3708⟩⟩,⟨⟨Z657,(R (R (R Z5316 u26 26) u90 90) u102 102),Z657,Z657⟩,⟨Z1754,Z6272,Z1754,Z1754⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6969 u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3886,(R Z7665 u116 116),Z3886,Z3886⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5426,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1950 u40 40),Z6620,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7139 u95 95),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4439 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31577 ok31577)
