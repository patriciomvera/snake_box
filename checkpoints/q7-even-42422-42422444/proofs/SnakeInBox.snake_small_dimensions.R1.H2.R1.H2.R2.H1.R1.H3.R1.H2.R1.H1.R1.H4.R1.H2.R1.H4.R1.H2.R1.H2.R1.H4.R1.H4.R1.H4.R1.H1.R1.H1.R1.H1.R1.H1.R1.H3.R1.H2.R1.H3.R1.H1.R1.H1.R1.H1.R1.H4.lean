import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s39174 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 882806692101259286) (lf 57349)) (node (lf 352291) (lf 9150359765465805717532) (lf 352291) (lf 352291)) (node (lf 954873085387358340) (lf 7822320312737077985344) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 135805189808295) (lf 138002265882656) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 221195) (lf 819740903416971292) (lf 855775195645329446) (lf 221195)) (node (lf 3288703019) (lf 1008906378532012072) (lf 3288703019) (lf 3288703019)) (node (lf 119860392116362) (lf 126458065109076) (lf 119860392116362) (lf 119860392116362)) (node (lf 2023669) (lf 134702925938750) (lf 2023669) (lf 2023669))) (node (node (lf 1812127763) (lf 119856096297012) (lf 1812127763) (lf 1812127763)) (node (lf 1387172460461703188) (lf 8412553061706957799468) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 47834326425623) (lf 1103473177297993736) (lf 47834326425623) (lf 47834326425623)) (node (lf 3187075) (lf 8191102041038283653128) (lf 3187075) (lf 3187075))) (node (node (lf 50031738740763) (lf 14227767307) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576148511) (lf 119853881704500) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025195679) (lf 1103500665894404116) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195179) (lf 8191048000041778364428) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597573) (lf 3457381) (lf 6272640667264605274138) (lf 1597573)) (node (lf 6778429485) (lf 900805694495195164) (lf 6778429485) (lf 6778429485)) (node (lf 127007083520195) (lf 125357211287616) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500509225) (lf 1130512369261789222) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 774704907479523466) (lf 10470121500) (lf 999900284157935664) (lf 774704907479523466)) (node (lf 1062952877763674252) (lf 1117002666804314152) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6375989323) (lf 125351439925334) (lf 6375989323) (lf 6375989323)) (node (lf 2007157) (lf 1130522267282505802) (lf 2007157) (lf 2007157))) (node (node (lf 46732801122323) (lf 1008906378532012039) (lf 46732801122323) (lf 46732801122323)) (node (lf 135802505339063) (lf 119858310889516) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426865737) (lf 1130525561388253192) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260681) (lf 909828288926007304) (lf 3260681) (lf 3260681))) (node (node (lf 8043618171440365453450) (lf 119853881704459) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581121) (lf 837769592020877366) (lf 1581121) (lf 1581121)) (node (lf 15101313244) (lf 1103486372377247766) (lf 15101313244) (lf 15101313244)) (node (lf 3522869) (lf 101164465848332) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630585349) (lf 3244399) (lf 891803990382395424) (lf 4630585349)) (node (lf 127005875364007) (lf 1008892085552283676) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745223) (lf 981894677043822664) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315742765) (lf 1130514568553513002) (lf 7315742765) (lf 7315742765))) (node (node (lf 1302673) (lf 9329000488) (lf 108864000032838) (lf 1302673)) (node (lf 16040468655) (lf 119853881704488) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 1026943867457142880) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 7305541231908302716936) (lf 16712130743) (lf 16712130743))) (node (node (lf 47832446984211) (lf 102263910383674) (lf 47832446984211) (lf 47832446984211)) (node (lf 136902151184567) (lf 1008906378532012084) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909905947) (lf 1130494775330652172) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227925) (lf 891787499989942280) (lf 3227925) (lf 3227925))) (node (node (lf 846763051944411276) (lf 1117018061242564708) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5033730115) (lf 1116992771199778870) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 1103473178505953306) (lf 1876069) (lf 1876069)) (node (lf 3506497) (lf 693635713455046676) (lf 3506497) (lf 3506497)))) (node (node (node (lf 581639) (lf 3539321) (lf 118754235842592) (lf 581639)) (node (lf 1400875) (lf 94563771711528) (lf 1400875) (lf 1400875)) (node (lf 119310502125705) (lf 1117009263874195540) (lf 119310502125705) (lf 119310502125705)) (node (lf 1949932) (lf 134703329247300) (lf 1949932) (lf 1949932))) (node (node (lf 139277) (lf 981879286095626284) (lf 7969903275824812474438) (lf 139277)) (node (lf 106114751766673) (lf 864785690750517292) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544308436063486509076) (lf 134700107522068) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1007675) (lf 693629111553441800) (lf 1007675) (lf 1007675))) (node (node (lf 14564139159) (lf 1035937874518523976) (lf 14564139159) (lf 14564139159)) (node (lf 9224227824150619963546) (lf 116554004594740) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956382669815962) (lf 1130488178797658132) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522845) (lf 7305577262904345001996) (lf 3522845) (lf 3522845))) (node (node (lf 6375858207) (lf 16644104312) (lf 6375858207) (lf 6375858207)) (node (lf 8338874188302428700867) (lf 954865382698156090) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616135) (lf 134700510019610) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211601) (lf 882786897804951572) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548869) (lf 3490139) (lf 7305766419586253045782) (lf 548869)) (node (lf 11476983971) (lf 1026906483658752028) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276696404100) (lf 8265096213702441074752) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1108012517094375590) (lf 138003608223776) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1269899) (lf 954848892238331932) (lf 909818391173873702) (lf 1269899)) (node (lf 7315234859) (lf 102260353220648) (lf 7315234859) (lf 7315234859)) (node (lf 614413) (lf 1008926169741606998) (lf 614413) (lf 614413)) (node (lf 2007219) (lf 1130514570298343492) (lf 2007219) (lf 2007219))) (node (node (lf 10134659219) (lf 125353654517812) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 9150449846254446313516) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151174) (lf 1130500272620437512) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260675) (lf 7010528434717234380808) (lf 3260675) (lf 3260675))) (node (node (lf 85232590957989897477251082) (lf 123151745466379) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11732412989545260630046) (lf 1035951066443415604) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1008928926708908190) (lf 1130534358286712852) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326251) (lf 891789696731185164) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597575) (lf 3408231) (lf 828755800259641370) (lf 1597575)) (node (lf 1368103) (lf 981870486714236956) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 136352327729216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 59930565173291) (lf 1103503965637296166) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 385041) (lf 102258474024967) (lf 891817192172601406) (lf 385041)) (node (lf 3288719399) (lf 1026937269984591912) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 868438) (lf 7449862223) (lf 7449862223)) (node (lf 958517) (lf 1103503968992739416) (lf 958517) (lf 958517))) (node (node (lf 10182836931262867980292) (lf 1026920779927552054) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015642841255) (lf 9150593961442522431532) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709622493385) (lf 1130534357481406472) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195149) (lf 7231979435594699227144) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236557) (lf 14630469643) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926223028256) (lf 900819986804178998) (lf 175926223028256) (lf 175926223028256)) (node (lf 6913040483) (lf 1130512368188047382) (lf 6913040483) (lf 6913040483)) (node (lf 3359035) (lf 8191327223218675843084) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 891809487940616224) (lf 4630683653)) (node (lf 1035927981531652230) (lf 9150611967044938924060) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7047028805) (lf 9150593976835685220424) (lf 7047028805) (lf 7047028805)) (node (lf 1941733) (lf 134701583761450) (lf 1941733) (lf 1941733))) (node (node (lf 1433739) (lf 327691) (lf 999917876880851032) (lf 1433739)) (node (lf 12819226791) (lf 123152416636968) (lf 12819226791) (lf 12819226791)) (node (lf 5839151171) (lf 9150621011627589025888) (lf 5839151171) (lf 5839151171)) (node (lf 13872496543863466164312) (lf 666607513789169672) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10256777044238822162438) (lf 12482723851) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1531963) (lf 102260353220660) (lf 1531963) (lf 1531963)) (node (lf 12765696389844703002650) (lf 1130507969470382092) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3277079) (lf 8191327221019652587528) (lf 3277079) (lf 3277079))) (node (node (lf 8117414155484147122316) (lf 15301959780) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5570650179) (lf 8412724203990356328502) (lf 5570650179) (lf 5570650179)) (node (lf 7315693667) (lf 1130496975293464602) (lf 7315693667) (lf 7315693667)) (node (lf 3162439) (lf 101165002129428) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1630343) (lf 3391869) (lf 765703203097755686) (lf 1630343)) (node (lf 90067113590792198824411146) (lf 1116987273641295912) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 972888033719779464) (lf 9150566961834990714964) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1933488) (lf 134703731900490) (lf 1933488) (lf 1933488))) (node (node (lf 3288604689) (lf 94567328989228) (lf 972886378143219782) (lf 3288604689)) (node (lf 864788446912544912) (lf 1008900880973856812) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121510330671253) (lf 138003608412254) (lf 121510330671253) (lf 121510330671253)) (node (lf 208915397509228) (lf 7453178234893030866952) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 14564139145) (lf 13422911560) (lf 14564139145) (lf 14564139145)) (node (lf 12685107373) (lf 116555346772020) (lf 12685107373) (lf 12685107373)) (node (lf 15101305045) (lf 1130494775867523092) (lf 15101305045) (lf 15101305045)) (node (lf 3277089) (lf 666609717644263436) (lf 3277089) (lf 3277089))) (node (node (lf 12819095703) (lf 85765396955164) (lf 12819095703) (lf 12819095703)) (node (lf 5704851525) (lf 12482953274) (lf 5704851525) (lf 5704851525)) (node (lf 56631493189671) (lf 137999849668640) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342673) (lf 693636808134836246) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286739) (lf 3277151) (lf 8191327228716233981974) (lf 286739)) (node (lf 15235113123) (lf 8264961085922410414108) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 105560230510656) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273498697) (lf 1130496976098770982) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 24740957921293) (lf 1008892087766876188) (lf 999890383721447462) (lf 24740957921293)) (node (lf 103915728511147) (lf 12482723880) (lf 103915728511147) (lf 103915728511147)) (node (lf 565261) (lf 1117012562409111638) (lf 565261) (lf 565261)) (node (lf 2023603) (lf 1130514570432561222) (lf 2023603) (lf 2023603))) (node (node (lf 10403111059) (lf 1105972) (lf 10403111059) (lf 10403111059)) (node (lf 65424633159703) (lf 8412670155297269645356) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348821) (lf 1130507969201946632) (lf 53332287348821) (lf 53332287348821)) (node (lf 3350935) (lf 8191120055436793167880) (lf 3350935) (lf 3350935))) (node (node (lf 120407060603027) (lf 136348770959446) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911309487) (lf 1035953265466703924) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510338137) (lf 137998775877654) (lf 6510338137) (lf 6510338137)) (node (lf 3244337) (lf 828753600296828940) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335443) (lf 3309929) (lf 882806692369694746) (lf 1335443)) (node (lf 56628540153895) (lf 1116978477548617756) (lf 56628540153895) (lf 56628540153895)) (node (lf 1646665) (lf 954873079279550536) (lf 1646665) (lf 1646665)) (node (lf 58830516477995) (lf 1130500274902138922) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 647179) (lf 116557561364520) (lf 104465953521726) (lf 647179)) (node (lf 4228243499) (lf 14227767336) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 123159932829786) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 1130534363252768862) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670547) (lf 12214919222) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968320663) (lf 125355869110316) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564368585) (lf 1130484879725854732) (lf 14564368585) (lf 14564368585)) (node (lf 3326221) (lf 855758702970912776) (lf 3326221) (lf 3326221))) (node (node (lf 1279039888305635340) (lf 1117015861950873696) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691389105) (lf 954863182332723254) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913024067) (lf 1130522263792844822) (lf 6913024067) (lf 6913024067)) (node (lf 3522875) (lf 675621314945531924) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000375941) (lf 3506547) (lf 122058139484192) (lf 10000375941)) (node (lf 7046766631) (lf 1116978477548781596) (lf 7046766631) (lf 7046766631)) (node (lf 57729259970569) (lf 125357748158536) (lf 57729259970569) (lf 57729259970569)) (node (lf 61030076833871) (lf 1130507971886301232) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1695879) (lf 819749693805658123) (lf 7969885257028256448574) (lf 1695879)) (node (lf 35737416622121) (lf 1117018059967332392) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916691) (lf 136354475212896) (lf 14295916691) (lf 14295916691)) (node (lf 136905775325369) (lf 6272568599774962565128) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12282159251) (lf 1116998270033264704) (lf 12282159251) (lf 12282159251)) (node (lf 32439015923739) (lf 105560230330420) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733373595) (lf 1103500665357533196) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195163) (lf 5682263784414951669772) (lf 3195163) (lf 3195163))) (node (node (lf 2214846487) (lf 15435874315) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 123157516910646) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280644) (lf 1103486372645683226) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293511) (lf 972858889278324756) (lf 3293511) (lf 3293511)))) (node (node (node (lf 79791760605864921497911300) (lf 3506557) (lf 882806693175001126) (lf 79791760605864921497911300)) (node (lf 102816082665643) (lf 116553870114856) (lf 102816082665643) (lf 102816082665643)) (node (lf 6107553867) (lf 1008922871877861460) (lf 6107553867) (lf 6107553867)) (node (lf 974899) (lf 138003608961118) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 11543085067) (lf 1071967769371410506) (lf 11879456909)) (node (lf 3557187603) (lf 11543150636) (lf 3557187603) (lf 3557187603)) (node (lf 9003002017000365523092) (lf 1103463281693196296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007277) (lf 891787497707929608) (lf 2007277) (lf 2007277))) (node (node (lf 972878684649324680) (lf 1008922874092453972) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12684992669) (lf 123151745466420) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 138001058529300) (lf 1826911) (lf 1826911)) (node (lf 3309861) (lf 6125012663782550487052) (lf 3309861) (lf 3309861))) (node (node (lf 53330676293663) (lf 1026906483658653724) (lf 53330676293663) (lf 53330676293663)) (node (lf 117111478853827) (lf 119859250413626) (lf 117111478853827) (lf 117111478853827)) (node (lf 108203214782563847118798886) (lf 16443179040) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473749) (lf 747680004065984534) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 855768595756744730) (lf 1106053)) (node (lf 3557138473) (lf 102265050841116) (lf 3557138473) (lf 3557138473)) (node (lf 98531217785703672605851654) (lf 9150593972437638709312) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273269289) (lf 101166210834470) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 95118293082253) (lf 1116978477548142603) (lf 7453340383171314171946) (lf 95118293082253)) (node (lf 846773498580123788) (lf 954873077803057192) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 647239) (lf 123152416637014) (lf 647239) (lf 647239)) (node (lf 1859795) (lf 134703462809670) (lf 1859795) (lf 1859795))) (node (node (lf 14161240211) (lf 900819990092513334) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 11543429164) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769431) (lf 1103492968507588616) (lf 66526963769431) (lf 66526963769431)) (node (lf 3383707) (lf 792708308187611144) (lf 3383707) (lf 3383707))) (node (node (lf 120409073868947) (lf 1138774) (lf 120409073868947) (lf 120409073868947)) (node (lf 864796144299327646) (lf 15435874356) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1585320401457315872) (lf 1130496975025029142) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3375413) (lf 855785093665898508) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1089541) (lf 3506539) (lf 8191327230915257237530) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 9150566931048665137180) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 40136939708425) (lf 109958277021768) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288167125515646877738) (lf 1103489672254357546) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 647215) (lf 125351036780555) (lf 972885284000301124) (lf 647215)) (node (lf 7449600047) (lf 136347495612456) (lf 7449600047) (lf 7449600047)) (node (lf 6510207049) (lf 1117012562409242714) (lf 6510207049) (lf 6510207049)) (node (lf 7986798679) (lf 5682227753418909384712) (lf 7986798679) (lf 7986798679))) (node (node (lf 117108525670533) (lf 1008908577555300359) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076626847213796245654) (lf 136350985551916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711950553) (lf 1130488178260787212) (lf 16711950553) (lf 16711950553)) (node (lf 3260687) (lf 882780300735184904) (lf 3260687) (lf 3260687))) (node (node (lf 121506572230805) (lf 15033171979) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115624304816) (lf 116560447045686) (lf 106115624304816) (lf 106115624304816)) (node (lf 15369789635) (lf 137998776467478) (lf 15369789635) (lf 15369789635)) (node (lf 3350935) (lf 7010456383720266088468) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3424633) (lf 999903577189629984) (lf 1105927)) (node (lf 3288670217) (lf 819749693805658152) (lf 3288670217) (lf 3288670217)) (node (lf 57730333745161) (lf 1008922871206690900) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911055) (lf 1130525564072607792) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600842271574581133446) (lf 864785690750451723) (lf 7969885260326791331908) (lf 7600842271574581133446)) (node (lf 11215908654132681342992) (lf 868392) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48933972254741) (lf 136354743648356) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905573990584) (lf 7305586267904576503816) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 12416376981) (lf 981894679258415176) (lf 12416376981) (lf 12416376981)) (node (lf 105015911276699) (lf 109956934729780) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956933029675210) (lf 1130534357749841932) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3375389) (lf 6493920523659648335884) (lf 3375389) (lf 3375389))) (node (node (lf 4228112411) (lf 868359) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 12214681654) (lf 14161600707) (lf 14161600707)) (node (lf 1099008066820260036) (lf 1130512368456482842) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3342667) (lf 747678908983590932) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13490069641) (lf 1105931) (lf 999900283486847014) (lf 13490069641)) (node (lf 837765199746654346) (lf 125351036878888) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 58829979607107) (lf 1026937270387376212) (lf 58829979607107) (lf 58829979607107)) (node (lf 811091) (lf 1130514569895690302) (lf 811091) (lf 811091))) (node (node (lf 1543675923) (lf 116553870114827) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 8264961094718503436332) (lf 12282388643) (lf 12282388643)) (node (lf 52232775720983) (lf 1103466580228128776) (lf 52232775720983) (lf 52232775720983)) (node (lf 1941693) (lf 6494001586253917896712) (lf 1941693) (lf 1941693))) (node (node (lf 50029859676187) (lf 116557561544788) (lf 50029859676187) (lf 50029859676187)) (node (lf 35738356244511) (lf 136347495612468) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332690001999) (lf 1103490770289606676) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260711) (lf 7010456379322219577356) (lf 3260711) (lf 3260711))) (node (node (lf 10625756950164884652048) (lf 774704901304713244) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 117111478853765) (lf 125356808634426) (lf 117111478853765) (lf 117111478853765)) (node (lf 127008828350631) (lf 134703328296992) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424599) (lf 7969741119849947774998) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 90117) (lf 3391835) (lf 972878684648833046) (lf 90117)) (node (lf 2886000675) (lf 94568469331996) (lf 2886000675) (lf 2886000675)) (node (lf 1026930679425286276) (lf 8265042170506912530496) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1108016365720846534) (lf 134704670638112) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 352267) (lf 837755301926486044) (lf 7453376409769309945894) (lf 352267)) (node (lf 26941055131661) (lf 1026920777309929512) (lf 26941055131661) (lf 26941055131661)) (node (lf 981897982089117834) (lf 1117009263874359380) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056437) (lf 138001460822078) (lf 2056437) (lf 2056437))) (node (node (lf 3422740499) (lf 123151745187851) (lf 3422740499) (lf 3422740499)) (node (lf 1499191) (lf 837764095804915756) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 1130494775062216712) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195139) (lf 747672311913824264) (lf 3195139) (lf 3195139))) (node (node (lf 50031738707987) (lf 119855827861590) (lf 50031738707987) (lf 50031738707987)) (node (lf 96111964126363120197550110) (lf 1117012562409111604) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123160269373646) (lf 1103503964429336596) (lf 123160269373646) (lf 123160269373646)) (node (lf 3244331) (lf 747674506507845644) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1138823) (lf 3506533) (lf 828753601236353050) (lf 1138823)) (node (lf 6778429445) (lf 9150485866255372320796) (lf 6778429445) (lf 6778429445)) (node (lf 127007486189767) (lf 1035933474525855808) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282128667113555558440) (lf 1130514568285077542) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 774704907278172292) (lf 94560953106443) (lf 101166881767472) (lf 774704907278172292)) (node (lf 1062952877965025420) (lf 13422362664) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7449731147) (lf 1117018059967332438) (lf 7449731147) (lf 7449731147)) (node (lf 991349) (lf 1130525565817438282) (lf 991349) (lf 991349))) (node (node (lf 29139004465157) (lf 1008906381149601846) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717107859607) (lf 8412724198492798189612) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769417) (lf 134699302060040) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293449) (lf 972878683709308936) (lf 3293449) (lf 3293449))) (node (node (lf 8043618172539877081226) (lf 119856096428122) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356162593) (lf 8043618185729653817398) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101313240) (lf 1130507970141470742) (lf 15101313240) (lf 15101313240)) (node (lf 3359031) (lf 882782499758440460) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 91266444738592) (lf 1409392645)) (node (lf 819750800901554310) (lf 123155772080156) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964745) (lf 119860189937736) (lf 48933166964745) (lf 48933166964745)) (node (lf 893029) (lf 1103500667370799146) (lf 893029) (lf 893029))) (node (node (lf 1433745) (lf 136347495235595) (lf 1071965575314260038) (lf 1433745)) (node (lf 11745452199) (lf 14630469672) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 9150612004428334268512) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 8190984947447971807240) (lf 16577781943) (lf 16577781943))) (node (node (lf 47832447049751) (lf 1116994970222805003) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622839) (lf 1026920777309929524) (lf 16711622839) (lf 16711622839)) (node (lf 52232909840411) (lf 1130496974353940492) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 8781541966586139164680) (lf 3162391) (lf 3162391))) (node (node (lf 990878240020267148) (lf 15301640199) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5570601027) (lf 12214517814) (lf 5570601027) (lf 5570601027)) (node (lf 59930430972003) (lf 1130494776270176282) (lf 59930430972003) (lf 59930430972003)) (node (lf 3522881) (lf 8781343814799604269076) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122439) (lf 3187075) (lf 122052770775072) (lf 1122439)) (node (lf 58827026571307) (lf 981879282806915112) (lf 58827026571307) (lf 58827026571307)) (node (lf 119310502109321) (lf 14227783764) (lf 119310502109321) (lf 119310502109321)) (node (lf 15973843120) (lf 107764488560708) (lf 15973843120) (lf 15973843120))) (node (node (lf 2214731785) (lf 1008900880973791243) (lf 909835983359918150) (lf 2214731785)) (node (lf 12953460909) (lf 954857684640104492) (lf 12953460909) (lf 12953460909)) (node (lf 117112149942421) (lf 137998776573974) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056411) (lf 7010456377123196321800) (lf 2056411) (lf 2056411))) (node (node (lf 12416360585) (lf 1117002668079775816) (lf 12416360585) (lf 12416360585)) (node (lf 9224218816401005428890) (lf 981901273039798324) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101305051) (lf 134700106776596) (lf 15101305051) (lf 15101305051)) (node (lf 3178785) (lf 7453151215494289850380) (lf 3178785) (lf 3178785))) (node (node (lf 10671579287) (lf 16643981323) (lf 10671579287) (lf 10671579287)) (node (lf 1613893) (lf 116560715481146) (lf 1613893) (lf 1613893)) (node (lf 61029942616103) (lf 137999044902938) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244369) (lf 891794097059708948) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 155659) (lf 3539291) (lf 7969849206241004863510) (lf 155659)) (node (lf 12013854883) (lf 85769020932124) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 9150539929242110165056) (lf 1630279) (lf 1630279)) (node (lf 1108016365720617126) (lf 16442523680) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1400971) (lf 85771235803164) (lf 8781559997477323096102) (lf 1400971)) (node (lf 3288702989) (lf 981886979388424232) (lf 3288702989) (lf 3288702989)) (node (lf 5033730061) (lf 1026940568519524438) (lf 5033730061) (lf 5033730061)) (node (lf 2056439) (lf 1103500669115629636) (lf 2056439) (lf 2056439))) (node (node (lf 10403094675) (lf 7113965579) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 105564659515436) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151126) (lf 134702523547656) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3285391) (lf 7231889363602151653384) (lf 3285391) (lf 3285391))) (node (node (lf 85232590957989897410068490) (lf 123154631229526) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691405495) (lf 123152416636980) (lf 106115691405495) (lf 106115691405495)) (node (lf 123160269275294) (lf 1103466581167652886) (lf 123160269275294) (lf 123160269275294)) (node (lf 3457325) (lf 909804095509102604) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204363) (lf 3457383) (lf 7453250302382673575962) (lf 1204363)) (node (lf 30239321546787) (lf 1008892084881113116) (lf 30239321546787) (lf 30239321546787)) (node (lf 1035937878814244998) (lf 954873077937373256) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 59930564976683) (lf 1130525563401519142) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 647185) (lf 105557411561483) (lf 909831590682116158) (lf 647185)) (node (lf 4228259887) (lf 1035944469373550632) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 16643981398) (lf 13893198023) (lf 13893198023)) (node (lf 2040053) (lf 134704670769240) (lf 2040053) (lf 2040053))) (node (node (lf 10182981046450943836164) (lf 1035927979182309430) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015642841239) (lf 123156845821996) (lf 105015642841239) (lf 105015642841239)) (node (lf 136904298930389) (lf 666609718516678668) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244301) (lf 7305766411889671651336) (lf 3244301) (lf 3244301))) (node (node (lf 15944730714125) (lf 14630871130) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441187619047604256) (lf 8265042165009354391606) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7181475939) (lf 1103492969447112726) (lf 7181475939) (lf 7181475939)) (node (lf 3391803) (lf 972854492306014220) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9463472261) (lf 3359091) (lf 96764002959392) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 125354795368476) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4899512329) (lf 123158724870216) (lf 4899512329) (lf 4899512329)) (node (lf 1941677) (lf 138000118644778) (lf 1941677) (lf 1941677))) (node (node (lf 1695883) (lf 1138728) (lf 118759604682840) (lf 1695883)) (node (lf 16040452263) (lf 1117015860944044072) (lf 16040452263) (lf 16040452263)) (node (lf 5839151123) (lf 126458870415456) (lf 5839151123) (lf 5839151123)) (node (lf 1693419988264583272) (lf 7231790284410349322248) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10256777044239291965446) (lf 12483387450) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34638576115755) (lf 1008908577555300404) (lf 34638576115755) (lf 34638576115755)) (node (lf 12765696388194831515674) (lf 1103490769752735756) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293463) (lf 972852293282758664) (lf 3293463) (lf 3293463))) (node (node (lf 990895282651824268) (lf 126453166194790) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 6644392003) (lf 8486511180285328752694) (lf 6644392003) (lf 6644392003)) (node (lf 6778806341) (lf 1130500273828397082) (lf 6778806341) (lf 6778806341)) (node (lf 3211591) (lf 855765297221861396) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122313) (lf 3416479) (lf 828759099599880230) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 11543085096) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 118760746303624) (lf 119860995244116) (lf 118760746303624) (lf 118760746303624)) (node (lf 1007735) (lf 138002266783818) (lf 1007735) (lf 1007735))) (node (node (lf 270353) (lf 1116987273641295883) (lf 999907975907491910) (lf 270353)) (node (lf 1466419) (lf 1026915279751774252) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 138004682154094) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056429) (lf 747672307484590088) (lf 2056429) (lf 2056429))) (node (node (lf 101165137297544) (lf 116554004594699) (lf 101165137297544) (lf 101165137297544)) (node (lf 12685107357) (lf 1117009263874179124) (lf 12685107357) (lf 12685107357)) (node (lf 15101304989) (lf 1103475377126588436) (lf 15101304989) (lf 15101304989)) (node (lf 3326241) (lf 8781316788803793485836) (lf 3326241) (lf 3326241))) (node (node (lf 14966579351) (lf 837755296490520604) (lf 14966579351) (lf 14966579351)) (node (lf 6778593349) (lf 8265123232001670463546) (lf 6778593349) (lf 6778593349)) (node (lf 61029808136231) (lf 134701583253536) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375445) (lf 828747003898052630) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 999881587628425238) (lf 548883)) (node (lf 1017911383730471075) (lf 9150404801462079504412) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 56630687883331) (lf 1116998268757917760) (lf 56630687883331) (lf 56630687883331)) (node (lf 57731273498665) (lf 1130500274633703462) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1946263557) (lf 1026906486276390940) (lf 855785095679164458) (lf 1946263557)) (node (lf 97318390292621) (lf 1008911876090232872) (lf 97318390292621) (lf 97318390292621)) (node (lf 1495254454881517580) (lf 14630469718) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 2056419) (lf 1103500669249847366) (lf 2056419) (lf 2056419))) (node (node (lf 12013723795) (lf 425995) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 954857686116761644) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106603593) (lf 1103489669972656136) (lf 48934106603593) (lf 48934106603593)) (node (lf 3449251) (lf 828759097586614280) (lf 3449251) (lf 3449251))) (node (node (lf 120409073885339) (lf 704519) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911309471) (lf 125351439925300) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690018337) (lf 1103473178237517846) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260721) (lf 747674510937079820) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597587) (lf 3359083) (lf 999900282681540634) (lf 1597587)) (node (lf 56628540203047) (lf 10469687324) (lf 56628540203047) (lf 56628540203047)) (node (lf 4899528773) (lf 9150539933640156676168) (lf 4899528773) (lf 4899528773)) (node (lf 109412288176133265261609034) (lf 134702523826218) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 385031) (lf 9060401192) (lf 1071961177267748926) (lf 385031)) (node (lf 7449468971) (lf 119852807929896) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 1026940568922259546) (lf 16040714439) (lf 16040714439)) (node (lf 8121147495) (lf 138004682096744) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537312389) (lf 12214951990) (lf 10537312389) (lf 10537312389)) (node (lf 7010591510958326464662) (lf 126455380754476) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885013) (lf 1103464381473275916) (lf 16711885013) (lf 16711885013)) (node (lf 3162383) (lf 7305793433487435923464) (lf 3162383) (lf 3162383))) (node (node (lf 1279038238836817932) (lf 1117015862219309152) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115557171377) (lf 8265096208204882935862) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913024035) (lf 1103503964563554326) (lf 6913024035) (lf 6913024035)) (node (lf 3244351) (lf 6125012668180596998164) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 12348882976) (lf 13221601413)) (node (lf 26940786663433) (lf 10469851164) (lf 26940786663433) (lf 26940786663433)) (node (lf 7047159881) (lf 126457259802696) (lf 7047159881) (lf 7047159881)) (node (lf 13503516619794991923246) (lf 1130512369932877872) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433759) (lf 819749699509993516) (lf 8191246185913173721150) (lf 1433759)) (node (lf 35737416605737) (lf 15301640232) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569875) (lf 126459138850916) (lf 14698569875) (lf 14698569875)) (node (lf 136905708437720) (lf 828744803935240200) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 12282224791) (lf 12886007872) (lf 12282224791) (lf 12282224791)) (node (lf 11585104751532957909034) (lf 1116998268757737524) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610245066955) (lf 1103503963892465676) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244315) (lf 666609712812425228) (lf 3244315) (lf 3244315))) (node (node (lf 4228128799) (lf 15436177510) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 8486529194683838267446) (lf 14161584323) (lf 14161584323)) (node (lf 1099008066820260036) (lf 1130507970409906202) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3342663) (lf 81370840039444) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9740205152082650513412) (lf 3539325) (lf 891813892429758502) (lf 9740205152082650513412)) (node (lf 102815948431523) (lf 5771788328) (lf 102815948431523) (lf 102815948431523)) (node (lf 7181262915) (lf 9150593983432754987092) (lf 7181262915) (lf 7181262915)) (node (lf 1007715) (lf 16443179112) (lf 1007715) (lf 1007715))) (node (node (lf 11879456905) (lf 11543863340) (lf 999917871512141912) (lf 11879456905)) (node (lf 3959873587) (lf 7379517379178834346028) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834291348) (lf 1130484879457419272) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007261) (lf 999873890375434248) (lf 2007261) (lf 2007261))) (node (node (lf 118759605059720) (lf 1026937272601968724) (lf 118759605059720) (lf 118759605059720)) (node (lf 1564735) (lf 125351037157428) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 1103486372243030036) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162407) (lf 6272586616372495335436) (lf 3162407) (lf 3162407))) (node (node (lf 53330676293661) (lf 85769020833820) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907571876035) (lf 1008908578226700346) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214755541699262988326) (lf 16845832224) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490133) (lf 891795194289324054) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 891797393312579610) (lf 1138821)) (node (lf 6778363945) (lf 8043645193033766928412) (lf 6778363945) (lf 6778363945)) (node (lf 98531217821732469624815622) (lf 123158187999296) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738633) (lf 138001058676774) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 6346382602072256233604) (lf 1116978478823964700) (lf 972870984980430890) (lf 6346382602072256233604)) (node (lf 1062952877965025450) (lf 1008916274136809512) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 778319) (lf 1117015860944044118) (lf 778319) (lf 778319)) (node (lf 1859763) (lf 138001997692998) (lf 1859763) (lf 1859763))) (node (node (lf 7748434236364146507923) (lf 954863185889493046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 8265123224305089069100) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882121) (lf 1130514566271811592) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178761) (lf 855785093397463048) (lf 3178761) (lf 3178761))) (node (node (lf 6862900449933387776138) (lf 1008926172627337306) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 864796144299262110) (lf 136347495776308) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025212121) (lf 1130500273559961622) (lf 123710025212121) (lf 123710025212121)) (node (lf 3391797) (lf 882806691430170636) (lf 3391797) (lf 3391797)))) (node (node (node (lf 872488965) (lf 3539307) (lf 972862188887408666) (lf 872488965)) (node (lf 88859811120685952419553286) (lf 119857237147676) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5973286983) (lf 1117002666804428872) (lf 5973286983) (lf 5973286983)) (node (lf 1941613) (lf 1130511270018580522) (lf 1941613) (lf 1941613))) (node (node (lf 81605370723245044590002182) (lf 125353654517800) (lf 999906881764573252) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 704552) (lf 11879702699) (lf 11879702699)) (node (lf 794697) (lf 14630600794) (lf 794697) (lf 794697)) (node (lf 7986798647) (lf 630578716770140168) (lf 7986798647) (lf 7986798647))) (node (node (lf 954848892909928580) (lf 1008908580441292858) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 900819985864507444) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885001) (lf 134699569905676) (lf 16711885001) (lf 16711885001)) (node (lf 3293455) (lf 7453376393276635529224) (lf 3293455) (lf 3293455))) (node (node (lf 121506572230797) (lf 15033524320) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115490054320) (lf 981884780365398070) (lf 106115490054320) (lf 106115490054320)) (node (lf 15369789603) (lf 1130534358420930582) (lf 15369789603) (lf 15369789603)) (node (lf 3375425) (lf 7305604288900155785236) (lf 3375425) (lf 3375425)))) (node (node (node (lf 73735) (lf 3449251) (lf 891820483057057824) (lf 73735)) (node (lf 7046832169) (lf 837764092583575592) (lf 7046832169) (lf 7046832169)) (node (lf 99135754527523827993837576) (lf 1026937269984608340) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040911023) (lf 1130534360165761072) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 954857684640038923) (lf 891820485338775620) (lf 1187857)) (node (lf 11215908654132681310224) (lf 16643981352) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12544308436063486623812) (lf 15435907174) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056315) (lf 7453160220494521352200) (lf 2056315) (lf 2056315))) (node (node (lf 14563860629) (lf 1008916276754251848) (lf 14563860629) (lf 14563860629)) (node (lf 105015911211163) (lf 1026930672914726964) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029675162) (lf 1103464382010146836) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3391773) (lf 828743704692031500) (lf 3391773) (lf 3391773))) (node (node (lf 6375596059) (lf 868363) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 136351656640566) (lf 15235342531) (lf 15235342531)) (node (lf 134156258156740) (lf 1130514567479771162) (lf 134156258156740) (lf 134156258156740)) (node (lf 3457357) (lf 999900282278887444) (lf 3457357) (lf 3457357)))) (node (node (node (lf 900799099506311300) (lf 85771235426332) (lf 101166210678822) (lf 900799099506311300)) (node (lf 837764100167843978) (lf 126450682724392) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 99740291233317385788735498) (lf 9150611997831264501844) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811059) (lf 1103500668712976446) (lf 811059) (lf 811059))) (node (node (lf 1812111379) (lf 116557561364532) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 8412535047308448284716) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 1130488177992351752) (lf 48934106488855) (lf 48934106488855)) (node (lf 1810621) (lf 828753600028393480) (lf 1810621) (lf 1810621))) (node (node (lf 50029725442067) (lf 1117009263874179083) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356211759) (lf 704564) (lf 35738356211759) (lf 35738356211759)) (node (lf 105784551419033653416149022) (lf 1130512368053829652) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309863) (lf 7305604284502109274124) (lf 3309863) (lf 3309863))) (node (node (lf 10625756967207516225552) (lf 774704903586414620) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125907571875973) (lf 126456320278586) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805726941383) (lf 134703462531104) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490135) (lf 747680008495218710) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 999900282413105174) (lf 155653)) (node (lf 3422871587) (lf 85767678754844) (lf 3422871587) (lf 3422871587)) (node (lf 8412670170696942895236) (lf 9150485886046581620800) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720846502) (lf 138003205521440) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 614411) (lf 864776894657298443) (lf 7969885243834116915238) (lf 614411)) (node (lf 59926672416811) (lf 1035927976698888232) (lf 59926672416811) (lf 59926672416811)) (node (lf 614469) (lf 14227947604) (lf 614469) (lf 614469)) (node (lf 2007267) (lf 1130534361105285182) (lf 2007267) (lf 2007267))) (node (node (lf 5570224147) (lf 123154631229492) (lf 5570224147) (lf 5570224147)) (node (lf 34638307680295) (lf 8412580083304722071596) (lf 34638307680295) (lf 34638307680295)) (node (lf 65427317907479) (lf 1103475376321282056) (lf 65427317907479) (lf 65427317907479)) (node (lf 3227907) (lf 8781397851398063046664) (lf 3227907) (lf 3227907))) (node (node (lf 85231410240267290920763402) (lf 119856096297046) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732417495893935505438) (lf 14630469684) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1008928926708908190) (lf 1130525562193559572) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260715) (lf 765688905285763084) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1204359) (lf 3539301) (lf 8191102050933888303130) (lf 1204359)) (node (lf 10773132750418941853700) (lf 954848890023739420) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 127007486173379) (lf 126456722931776) (lf 127007486173379) (lf 127007486173379)) (node (lf 13282196222757367775272) (lf 1103500667102363686) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 139275) (lf 9328558120) (lf 8191327243009885143088) (lf 139275)) (node (lf 1433647) (lf 116554004594728) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 15301640278) (lf 6375989319) (lf 6375989319)) (node (lf 958565) (lf 138002266128458) (lf 958565) (lf 958565))) (node (node (lf 46732801187861) (lf 1008906378532012043) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669479) (lf 8486511174787770613804) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691792317210438565960) (lf 137997836943368) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3326217) (lf 999900281473581064) (lf 3326217) (lf 3326217))) (node (node (lf 1286173) (lf 1117012563684425818) (lf 1286173) (lf 1286173)) (node (lf 1441187619047604256) (lf 8264979114614571089974) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101296856) (lf 1103489670912180246) (lf 15101296856) (lf 15101296856)) (node (lf 3408183) (lf 891789699013197836) (lf 3408183) (lf 3408183)))) (node (node (node (lf 106501) (lf 3309935) (lf 101166478606368) (lf 106501)) (node (lf 1035923583015338118) (lf 8486529180390187106332) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259986953) (lf 8486511190180933402696) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693613) (lf 1130522265135022122) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695889) (lf 136348770959400) (lf 972888582535184458) (lf 1695889)) (node (lf 12819226795) (lf 1026943867054456872) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 125359358771296) (lf 6107603027) (lf 6107603027)) (node (lf 136356019617974) (lf 630578721601978376) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 10256632915856606773254) (lf 1116994971498381370) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711688377) (lf 100062672109620) (lf 16711688377) (lf 16711688377)) (node (lf 50033349713947) (lf 134702523580428) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211543) (lf 8191264170624869285896) (lf 3211543) (lf 3211543))) (node (node (lf 990895282651873428) (lf 15301927012) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 6644342851) (lf 981884781439172662) (lf 6644342851) (lf 6644342851)) (node (lf 57731139264581) (lf 765696606900404250) (lf 57731139264581) (lf 57731139264581)) (node (lf 3547567) (lf 747678904554356756) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1237127) (lf 3219847) (lf 828755801064947750) (lf 1237127)) (node (lf 58827831877675) (lf 1026915279751708712) (lf 58827831877675) (lf 58827831877675)) (node (lf 118760746303684) (lf 8265123246295321624660) (lf 118760746303684) (lf 118760746303684)) (node (lf 15973843120) (lf 134703463465030) (lf 15973843120) (lf 15973843120))) (node (node (lf 3288473609) (lf 1008900883859898412) (lf 8781560015069509140550) (lf 3288473609)) (node (lf 11879686289) (lf 94563771777068) (lf 11879686289) (lf 11879686289)) (node (lf 121510599237829) (lf 138001460928574) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056379) (lf 7231817306008113594376) (lf 2056379) (lf 2056379))) (node (node (lf 14563844233) (lf 13422878792) (lf 14563844233) (lf 14563844233)) (node (lf 9224227823600260169882) (lf 1008922871206674484) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832853205) (lf 137998641659924) (lf 14832853205) (lf 14832853205)) (node (lf 3211553) (lf 7969660049559096819724) (lf 3211553) (lf 3211553))) (node (node (lf 12819095707) (lf 16644137080) (lf 12819095707) (lf 12819095707)) (node (lf 4899512387) (lf 1008908577555529786) (lf 4899512387) (lf 4899512387)) (node (lf 57731273252903) (lf 1130534358689366042) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260753) (lf 972858890352525332) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 286731) (lf 3211615) (lf 8191210135125922136086) (lf 286731)) (node (lf 15235080355) (lf 1116978477548339228) (lf 15235080355) (lf 15235080355)) (node (lf 47833655337027) (lf 116561118134336) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076870067985174806694) (lf 16845176864) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1663115) (lf 981870490002604060) (lf 8191327237512327004198) (lf 1663115)) (node (lf 7315234829) (lf 1008908577555300392) (lf 7315234829) (lf 7315234829)) (node (lf 7315480589) (lf 1035947767908483158) (lf 7315480589) (lf 7315480589)) (node (lf 2023651) (lf 1130525565414785092) (lf 2023651) (lf 2023651))) (node (node (lf 12013707411) (lf 9329000500) (lf 12013707411) (lf 12013707411)) (node (lf 65425170161703) (lf 900814490588217388) (lf 65425170161703) (lf 65425170161703)) (node (lf 103367511405016791359471638) (lf 138001058430984) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293443) (lf 7305676339897124077576) (lf 3293443) (lf 3293443))) (node (node (lf 87421711769747) (lf 125353654517846) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115691405471) (lf 1117015860944044084) (lf 106115691405471) (lf 106115691405471)) (node (lf 122610177917086) (lf 1130488178931875862) (lf 122610177917086) (lf 122610177917086)) (node (lf 3178801) (lf 972854491231813644) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335435) (lf 3539303) (lf 765696606027989018) (lf 1335435)) (node (lf 30239724216359) (lf 1026906483659030556) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035941177416278150) (lf 8265096218100487585864) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61030076801067) (lf 137999850209318) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 253963) (lf 109960223064104) (lf 972881985465417790) (lf 253963)) (node (lf 7449485359) (lf 116555346772008) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 8412724223781565628506) (lf 14966972619) (lf 14966972619)) (node (lf 2007269) (lf 134705073422430) (lf 2007269) (lf 2007269))) (node (node (lf 10537312403) (lf 100064887128118) (lf 10537312403) (lf 10537312403)) (node (lf 105015642742935) (lf 1026915280154820652) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272277) (lf 1103463281961631756) (lf 15101272277) (lf 15101272277)) (node (lf 3260685) (lf 7453340364479616499720) (lf 3260685) (lf 3260685))) (node (node (lf 18143888187405) (lf 1035951068658057312) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926222913568) (lf 900819988146356278) (lf 175926222913568) (lf 175926222913568)) (node (lf 6778806339) (lf 1130514567211335702) (lf 6778806339) (lf 6778806339)) (node (lf 3440955) (lf 999876090070286348) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000343173) (lf 3391859) (lf 107764488110112) (lf 10000343173)) (node (lf 3288670247) (lf 1035913683316555804) (lf 3288670247) (lf 3288670247)) (node (lf 57730333745221) (lf 1026930673317609544) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676909) (lf 1103512761998884906) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302663) (lf 94561490010123) (lf 122058139566174) (lf 1302663)) (node (lf 16040583343) (lf 15033172008) (lf 16040583343) (lf 16040583343)) (node (lf 14698586323) (lf 1117015860944126048) (lf 14698586323) (lf 14698586323)) (node (lf 1693419988264583256) (lf 7305577260705321746440) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 84023517546408279781031942) (lf 954868679756480523) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638576115739) (lf 102261695397940) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610379350219) (lf 1130512367516958732) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326231) (lf 999873891047030792) (lf 3326231) (lf 3326231))) (node (node (lf 1302559) (lf 1117019160754192486) (lf 1302559) (lf 1302559)) (node (lf 97322144410151951708749891) (lf 1008906379203444790) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 59930430971973) (lf 134702523695130) (lf 59930430971973) (lf 59930430971973)) (node (lf 3227975) (lf 891794094777696276) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740061023700435124228) (lf 3441021) (lf 792724800862027814) (lf 9740061023700435124228)) (node (lf 90068884532267570048622602) (lf 100059182432296) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 118760746287240) (lf 8412724220483030745172) (lf 118760746287240) (lf 118760746287240)) (node (lf 974947) (lf 134704671424600) (lf 974947) (lf 974947))) (node (node (lf 401425) (lf 1116987274916986924) (lf 8191327257303536304202) (lf 401425)) (node (lf 3691421747) (lf 94565113954348) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406036) (lf 1103458883646619656) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056413) (lf 765686706262507528) (lf 2056413) (lf 2056413))) (node (node (lf 118757323341960) (lf 116557561380948) (lf 118757323341960) (lf 118757323341960)) (node (lf 12953559213) (lf 14227767348) (lf 12953559213) (lf 12953559213)) (node (lf 14832803997) (lf 1130496974890811412) (lf 14832803997) (lf 14832803997)) (node (lf 3195173) (lf 5682272791614206427148) (lf 3195173) (lf 3195173))) (node (node (lf 14966841503) (lf 85767678656540) (lf 14966841503) (lf 14966841503)) (node (lf 55531042054213) (lf 8412697184591615311930) (lf 55531042054213) (lf 55531042054213)) (node (lf 65427854647335) (lf 138000118136864) (lf 65427854647335) (lf 65427854647335)) (node (lf 3391829) (lf 7010456384819777716246) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548899) (lf 3408225) (lf 747682203089240090) (lf 548899)) (node (lf 3557105699) (lf 100066027552796) (lf 3557105699) (lf 3557105699)) (node (lf 56630687948871) (lf 119859653066816) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500755017) (lf 101166210785318) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 3020136461) (lf 1035913685531148316) (lf 909828291207708714) (lf 3020136461)) (node (lf 103915728511117) (lf 105560230330408) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 1026943867054456918) (lf 1695823) (lf 1695823)) (node (lf 2056403) (lf 1103503967784779846) (lf 2056403) (lf 2056403))) (node (node (lf 14161207443) (lf 1138740) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 116559775957036) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426882133) (lf 1103490769484300296) (lf 66526426882133) (lf 66526426882133)) (node (lf 3514795) (lf 7305703361494888349704) (lf 3514795) (lf 3514795))) (node (node (lf 102815008776339) (lf 1106006) (lf 102815008776339) (lf 102815008776339)) (node (lf 7084410014100092207262) (lf 1117018059967332404) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6510338081) (lf 1130494776001740822) (lf 6510338081) (lf 6510338081)) (node (lf 3309873) (lf 828755799320117260) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597603) (lf 3441003) (lf 8191210137324945391642) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 8265123215508996046876) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166964805) (lf 116561655005256) (lf 48933166964805) (lf 48933166964805)) (node (lf 109412288176133265261609002) (lf 138001058709546) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 385055) (lf 119856096297000) (lf 891820490707484740) (lf 385055)) (node (lf 4228243495) (lf 123151745466408) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 125358956118106) (lf 16040845519) (lf 16040845519)) (node (lf 8121147479) (lf 5460866824533992112136) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295474325) (lf 900822189384204346) (lf 14295474325) (lf 14295474325)) (node (lf 9076653869361651925158) (lf 1116987273641803820) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930377) (lf 1130485979237498892) (lf 136904298930377) (lf 136904298930377)) (node (lf 3211535) (lf 7969876220142187741192) (lf 3211535) (lf 3211535))) (node (node (lf 1279039888305586188) (lf 15033171975) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 869299194305118384) (lf 8486457137089800208438) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7181459523) (lf 1130525562327777302) (lf 7181459523) (lf 7181459523)) (node (lf 3277119) (lf 6272586620770541846548) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221666949) (lf 3375481) (lf 891817184522125344) (lf 13221666949)) (node (lf 57727649128487) (lf 136349911810076) (lf 57727649128487) (lf 57727649128487)) (node (lf 5973286921) (lf 13422641224) (lf 5973286921) (lf 5973286921)) (node (lf 1648378493627121710) (lf 1130514568956166192) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 1695903) (lf 837764092583575559) (lf 891817186803892286) (lf 1695903)) (node (lf 91880723694654925561987088) (lf 1117019159478976552) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1744981) (lf 1117018059967381604) (lf 1744981) (lf 1744981)) (node (lf 136905708437688) (lf 7010438362724686807048) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 819742003734659206) (lf 12885426187) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11585104751532957909018) (lf 12885426228) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610245066907) (lf 1130525561656688652) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277083) (lf 6124985642184786214924) (lf 3277083) (lf 3277083))) (node (node (lf 6375612447) (lf 136347495776267) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 125356540198966) (lf 15235326147) (lf 15235326147)) (node (lf 134156258156770) (lf 1103489671180615706) (lf 134156258156770) (lf 134156258156770)) (node (lf 3490121) (lf 1071938082556870676) (lf 3490121) (lf 3490121)))) (node (node (node (lf 9740205152083120300038) (lf 3383707) (lf 909828290939273254) (lf 9740205152083120300038)) (node (lf 6862972516324592599178) (lf 119852807651368) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7181393995) (lf 123159530176596) (lf 7181393995) (lf 7181393995)) (node (lf 1007699) (lf 1130511271360757822) (lf 1007699) (lf 1007699))) (node (node (lf 96766755176584) (lf 105557411659787) (lf 1071975465952804952) (lf 96766755176584)) (node (lf 3691405347) (lf 7822239236948668891180) (lf 3691405347) (lf 3691405347)) (node (lf 48934106587159) (lf 1103464381204840456) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007229) (lf 74773770272776) (lf 2007229) (lf 2007229))) (node (node (lf 118759605043336) (lf 1035944471856726100) (lf 118759605043336) (lf 118759605043336)) (node (lf 35738356244535) (lf 126450683002932) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690034767) (lf 1130507970007253012) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211559) (lf 6493947545257412608012) (lf 3211559) (lf 3211559))) (node (node (lf 53330676293649) (lf 1116978477548240924) (lf 53330676293649) (lf 53330676293649)) (node (lf 125908377182403) (lf 123157785346106) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143526599) (lf 134702925594656) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539285) (lf 82470351667222) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 909811792090497050) (lf 1204357)) (node (lf 3557105669) (lf 9150449837458353291292) (lf 3557105669) (lf 3557105669)) (node (lf 98531217821735768226848774) (lf 1026926275271098432) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500738601) (lf 1130507971215212582) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 702640716170477700) (lf 10470088732) (lf 855785096081817648) (lf 702640716170477700)) (node (lf 1062946280693907596) (lf 1026930672914726952) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 909391) (lf 15033172054) (lf 909391) (lf 909391)) (node (lf 1728691) (lf 1130534361642156102) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 100064886964278) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 981879283881033772) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332425) (lf 1103500665089097736) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211529) (lf 882806691161735176) (lf 3211529) (lf 3211529))) (node (node (lf 8043492070650799079562) (lf 1026940571136852058) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 864796144030826654) (lf 868404) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709958095064) (lf 134702523662358) (lf 123709958095064) (lf 123709958095064)) (node (lf 3424565) (lf 909828289194442764) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409359877) (lf 3162479) (lf 792724797103849504) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 8412724189696705167388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7047028807) (lf 13422477384) (lf 7047028807) (lf 7047028807)) (node (lf 7315742821) (lf 1103490771766001706) (lf 7315742821) (lf 7315742821))) (node (node (lf 1187979) (lf 126452897726504) (lf 107764488405060) (lf 1187979)) (node (lf 11879702695) (lf 1008926169741606952) (lf 11879702695) (lf 11879702695)) (node (lf 794641) (lf 136354072559706) (lf 794641) (lf 794641)) (node (lf 7986667575) (lf 6272523563778688778248) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 1026922976333217799) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 954863182198259764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867454554312) (lf 137998104789004) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326223) (lf 7969885227341442498568) (lf 3326223) (lf 3326223))) (node (node (lf 103914386137229) (lf 125353654567012) (lf 103914386137229) (lf 103914386137229)) (node (lf 1597507) (lf 1008906378532274230) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 134700509429786) (lf 15504007363) (lf 15504007363)) (node (lf 3408193) (lf 7453178241490100633620) (lf 3408193) (lf 3408193)))) (node (node (node (lf 188423) (lf 3473785) (lf 107759119400992) (lf 188423)) (node (lf 7046766601) (lf 864785690750451752) (lf 7046766601) (lf 7046766601)) (node (lf 119310502125765) (lf 1035944469373567060) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407076245678) (lf 134702926594110) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1140957193) (lf 954857688331354156) (lf 972885278631592004) (lf 1140957193)) (node (lf 11879702701) (lf 819749693805723692) (lf 11879702701) (lf 11879702701)) (node (lf 12544308436063486623764) (lf 136354877866086) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1007723) (lf 8191029983444245594120) (lf 1007723) (lf 1007723))) (node (node (lf 12416376969) (lf 1008916274136809483) (lf 12416376969) (lf 12416376969)) (node (lf 9224227824150620029098) (lf 1035937872303685684) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029609626) (lf 1130485979774369812) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3440925) (lf 7010429357724455305228) (lf 3440925) (lf 3440925))) (node (node (lf 4228112407) (lf 1138794) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 864793390150582330) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 1103500666297057306) (lf 1892455) (lf 1892455)) (node (lf 3490125) (lf 101165002719252) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1138699) (lf 774704907143184412) (lf 1071957877524906022) (lf 1138699)) (node (lf 837765199679471754) (lf 136347495333928) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 113263322349706) (lf 125358553464916) (lf 113263322349706) (lf 113263322349706)) (node (lf 679987) (lf 1130522266477199422) (lf 679987) (lf 679987))) (node (node (lf 3422724115) (lf 5771788299) (lf 3422724115) (lf 3422724115)) (node (lf 12550824099) (lf 819749697295401004) (lf 12550824099) (lf 12550824099)) (node (lf 52232641470535) (lf 134699301470216) (lf 52232641470535) (lf 52232641470535)) (node (lf 1126034063100707004) (lf 7305658325498614562824) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 50031738724379) (lf 1117009265149542484) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356211743) (lf 1008926169741606964) (lf 35738356211743) (lf 35738356211743)) (node (lf 12913153249393756454942) (lf 1103492969312894996) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326247) (lf 7453178237092054122508) (lf 3326247) (lf 3326247))) (node (node (lf 1335331) (lf 8412490002516081475612) (lf 1335331) (lf 1335331)) (node (lf 125908377182341) (lf 12483117114) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805726941351) (lf 138001997414432) (lf 135805726941351) (lf 135805726941351)) (node (lf 3227993) (lf 828755799991205910) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 286725) (lf 3473755) (lf 101165136936982) (lf 286725)) (node (lf 6644097059) (lf 1008892084880834588) (lf 6644097059) (lf 6644097059)) (node (lf 1026937276495052932) (lf 109964048269376) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1071983720075411622) (lf 134705073340448) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1155211) (lf 900805696709787676) (lf 891803992664358950) (lf 1155211)) (node (lf 3020251149) (lf 12214255656) (lf 3020251149) (lf 3020251149)) (node (lf 893003) (lf 136353669906516) (lf 893003) (lf 893003)) (node (lf 2007251) (lf 1130512371275055172) (lf 2007251) (lf 2007251))) (node (node (lf 3422773267) (lf 125351036878859) (lf 3422773267) (lf 3422773267)) (node (lf 34638307680279) (lf 864785693569187884) (lf 34638307680279) (lf 34638307680279)) (node (lf 65426780905495) (lf 1130496974085505032) (lf 65426780905495) (lf 65426780905495)) (node (lf 3252619) (lf 6494019600652427411464) (lf 3252619) (lf 3252619))) (node (node (lf 85232590831888008332066826) (lf 123154362794070) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11732417495893667069982) (lf 1026943867054456884) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123160269373598) (lf 134700107366420) (lf 123160269373598) (lf 123160269373598)) (node (lf 3309867) (lf 855760899175350284) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335431) (lf 3359079) (lf 6494019610548032061466) (lf 1335431)) (node (lf 10773348923201055637508) (lf 116558702215196) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 927851487757353094) (lf 12885770304) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 61030211084331) (lf 1130522264866586662) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 253969) (lf 100064886702120) (lf 882809992917844030) (lf 253969)) (node (lf 3288719403) (lf 1008922871206674472) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 15435874390) (lf 7449731143) (lf 7449731143)) (node (lf 958549) (lf 1130534361910591562) (lf 958549) (lf 958549))) (node (node (lf 46732801122309) (lf 1008906381418037302) (lf 46732801122309) (lf 46732801122309)) (node (lf 135802102669463) (lf 1008900881645305900) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691900407449987498056) (lf 1103512759717183496) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3178765) (lf 101164197412872) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236565) (lf 14630838362) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926223028272) (lf 837769593363054646) (lf 175926223028272) (lf 175926223028272)) (node (lf 1859683) (lf 1103490770423824406) (lf 1859683) (lf 1859683)) (node (lf 3522871) (lf 8191264172823892541452) (lf 3522871) (lf 3522871)))) (node (node (node (lf 172037) (lf 3342703) (lf 891806189405683744) (lf 172037)) (node (lf 1035927981061849222) (lf 1026906484061798428) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5973286981) (lf 1008916274808094792) (lf 5973286981) (lf 5973286981)) (node (lf 892973) (lf 1130525563669954602) (lf 892973) (lf 892973))) (node (node (lf 1302667) (lf 1105960) (lf 111063023288394) (lf 1302667)) (node (lf 16040452267) (lf 1035951066443415592) (lf 16040452267) (lf 16040452267)) (node (lf 6107619411) (lf 1035951066711900256) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 5682263782215928414216) (lf 2039929) (lf 2039929))) (node (node (lf 10256777031044682629126) (lf 12483354682) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 136352328261814) (lf 12214255668) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765696389844703002698) (lf 138001058463756) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3227927) (lf 909801898499457032) (lf 3227927) (lf 3227927))) (node (node (lf 990895282651873420) (lf 15301640203) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 5033746499) (lf 119858981978166) (lf 5033746499) (lf 5033746499)) (node (lf 7047258211) (lf 1103475377529241626) (lf 7047258211) (lf 7047258211)) (node (lf 3457347) (lf 765693303332274196) (lf 3457347) (lf 3457347)))) (node (node (node (lf 1368199) (lf 3375485) (lf 7453250308979743342630) (lf 1368199)) (node (lf 58827831894059) (lf 94565113888808) (lf 58827831894059) (lf 58827831894059)) (node (lf 110514207752328) (lf 981901274113589332) (lf 110514207752328) (lf 110514207752328)) (node (lf 1949872) (lf 138001998348358) (lf 1949872) (lf 1949872))) (node (node (lf 139273) (lf 1026915279751708683) (lf 8191327255104513048646) (lf 139273)) (node (lf 12953460881) (lf 981879282806980652) (lf 12953460881) (lf 12953460881)) (node (lf 119311307415701) (lf 138002266234954) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007725) (lf 7305604282303086018568) (lf 1007725) (lf 1007725))) (node (node (lf 14564139157) (lf 13422362635) (lf 14564139157) (lf 14564139157)) (node (lf 12953559227) (lf 1026937269984591924) (lf 12953559227) (lf 12953559227)) (node (lf 14832853149) (lf 1103473178103300116) (lf 14832853149) (lf 14832853149)) (node (lf 3244321) (lf 8191020978444014092300) (lf 3244321) (lf 3244321))) (node (node (lf 14966579355) (lf 774704900767809564) (lf 14966579355) (lf 14966579355)) (node (lf 6778560579) (lf 102261695627322) (lf 6778560579) (lf 6778560579)) (node (lf 61029808365639) (lf 134701314785312) (lf 61029808365639) (lf 61029808365639)) (node (lf 3293521) (lf 999880488116797460) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 548875) (lf 3244383) (lf 891795196571336726) (lf 548875)) (node (lf 12013887651) (lf 10469408796) (lf 12013887651) (lf 12013887651)) (node (lf 47834058006599) (lf 1008911876090413120) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500755045) (lf 138004682096672) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1155085) (lf 1008892084880637963) (lf 972868785957175334) (lf 1155085)) (node (lf 11068532859376786292748) (lf 102261695397928) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 892997) (lf 119853881704534) (lf 892997) (lf 892997)) (node (lf 2023635) (lf 134703328591940) (lf 2023635) (lf 2023635))) (node (node (lf 14161191059) (lf 136347495333899) (lf 14161191059) (lf 14161191059)) (node (lf 65425170161687) (lf 109962706092076) (lf 65425170161687) (lf 65425170161687)) (node (lf 1777753) (lf 1103486371437723656) (lf 1777753) (lf 1777753)) (node (lf 3318163) (lf 7453250292487068925960) (lf 3318163) (lf 3318163))) (node (node (lf 102814874558611) (lf 9329000534) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691372703) (lf 15033172020) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843297) (lf 134700240994326) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 76972793528332) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597579) (lf 3228009) (lf 855785094605422618) (lf 1597579)) (node (lf 56628003282983) (lf 85769021210652) (lf 56628003282983) (lf 56628003282983)) (node (lf 1035941177349128326) (lf 8486457146985404858440) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076604459) (lf 1130534359494672422) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385035) (lf 109960491499560) (lf 999903583229689918) (lf 385035)) (node (lf 3154468903) (lf 1117009263874179112) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 1008926170412744794) (lf 16040714443) (lf 16040714443)) (node (lf 2007253) (lf 138003608305758) (lf 2007253) (lf 2007253))) (node (node (lf 14295408787) (lf 1116992772475125814) (lf 14295408787) (lf 14295408787)) (node (lf 135802505322647) (lf 9150611975841031946284) (lf 135802505322647) (lf 135802505322647)) (node (lf 136903762026697) (lf 666609718919331852) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293453) (lf 8191210127429340741640) (lf 3293453) (lf 3293453))) (node (node (lf 1279039888305635348) (lf 123154631311456) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115691421873) (lf 109963377180726) (lf 106115691421873) (lf 106115691421873)) (node (lf 7181492323) (lf 1103500666028621846) (lf 7181492323) (lf 7181492323)) (node (lf 3506491) (lf 5682272796012252938260) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221568645) (lf 3424627) (lf 108863999754272) (lf 13221568645)) (node (lf 2751782921) (lf 126454307012636) (lf 2751782921) (lf 2751782921)) (node (lf 48933166948361) (lf 9150611991234194735176) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 1130534359763107882) (lf 1957999) (lf 1957999))) (node (node (lf 1433735) (lf 94567328546860) (lf 130854232637544) (lf 1433735)) (node (lf 1450033) (lf 125351439925288) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 15033253984) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988130267224) (lf 666607518621007880) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10671546515) (lf 105560230330375) (lf 10671546515) (lf 10671546515)) (node (lf 34638576050203) (lf 12482723892) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610379350171) (lf 1130514566540247052) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162395) (lf 5534689831825006821388) (lf 3162395) (lf 3162395))) (node (node (lf 2214846491) (lf 15436144742) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 9150593966940080570422) (lf 13356277955) (lf 13356277955)) (node (lf 7047258181) (lf 138001058578458) (lf 7047258181) (lf 7047258181)) (node (lf 3260743) (lf 909808493555613716) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9740205138888510980100) (lf 3473789) (lf 855785095410728998) (lf 9740205138888510980100)) (node (lf 90068884532267569981440010) (lf 109955995041832) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663051) (lf 8486511196778003169364) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 134705074077790) (lf 974931) (lf 974931))) (node (node (lf 9731940489) (lf 11543830572) (lf 972888577166475338) (lf 9731940489)) (node (lf 3959857203) (lf 1116987273641361452) (lf 3959857203) (lf 3959857203)) (node (lf 9002984002601856041108) (lf 1130480481410842632) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056381) (lf 101164196823048) (lf 2056381) (lf 2056381))) (node (node (lf 118759605059732) (lf 981901276328181844) (lf 118759605059732) (lf 118759605059732)) (node (lf 12953559197) (lf 119852807929908) (lf 12953559197) (lf 12953559197)) (node (lf 1008927827197329564) (lf 134702523645972) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3227941) (lf 675616916899020812) (lf 3227941) (lf 3227941))) (node (node (lf 999903581552459926) (lf 1008892084880736284) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 6778691653) (lf 981886980462428218) (lf 6778691653) (lf 6778691653)) (node (lf 108203214782563847118798918) (lf 138000520839200) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424597) (lf 8191048005539336503318) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 765696601867157530) (lf 77978150488493595035746308)) (node (lf 6778429475) (lf 8043618171436002656284) (lf 6778429475) (lf 6778429475)) (node (lf 98530627489893313900199942) (lf 8412724209487914467392) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500754985) (lf 134702523793446) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 80999653353768227677749252) (lf 85771235967004) (lf 101166479114282) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 12885426216) (lf 130304007577741) (lf 130304007577741)) (node (lf 647243) (lf 1035951066443415638) (lf 647243) (lf 647243)) (node (lf 2056371) (lf 1130525565549002822) (lf 2056371) (lf 2056371))) (node (node (lf 12013756563) (lf 837769595577647158) (lf 12013756563) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 1026915279752052780) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287348809) (lf 1130512367248523272) (lf 53332287348809) (lf 53332287348809)) (node (lf 3547567) (lf 7453277314084833198088) (lf 3547567) (lf 3547567))) (node (node (lf 120409073901723) (lf 704523) (lf 120409073901723) (lf 120409073901723)) (node (lf 864796144299327662) (lf 15301640244) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6510288929) (lf 1103475377260806166) (lf 6510288929) (lf 6510288929)) (node (lf 3326257) (lf 8191120057635816423436) (lf 3326257) (lf 3326257)))) (node (node (node (lf 7158066364012550996100) (lf 3457387) (lf 882790196339834906) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 981870487788011548) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259987013) (lf 1008916274136924232) (lf 57729259987013) (lf 57729259987013)) (node (lf 109412288176133265261412394) (lf 1130507971483648042) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 647199) (lf 123154362794024) (lf 909834889216999492) (lf 647199)) (node (lf 7449468967) (lf 125351037157416) (lf 7449468967) (lf 7449468967)) (node (lf 1071978770998051014) (lf 126458467762266) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147447) (lf 5534653800828964536328) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295408773) (lf 981886982677020730) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925142) (lf 11543593004) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272265) (lf 1103466580496564236) (lf 15101272265) (lf 15101272265)) (node (lf 3244303) (lf 8191237149027105013768) (lf 3244303) (lf 3244303))) (node (node (lf 86322065875085) (lf 15033491552) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115624304824) (lf 9150539923744552026166) (lf 106115624304824) (lf 106115624304824)) (node (lf 15504023779) (lf 134700241584150) (lf 15504023779) (lf 15504023779)) (node (lf 3309887) (lf 828747003763834900) (lf 3309887) (lf 3309887)))) (node (node (node (lf 882786900221427845) (lf 3408249) (lf 972881979022753824) (lf 882786900221427845)) (node (lf 57727112241161) (lf 94561490010152) (lf 57727112241161) (lf 57727112241161)) (node (lf 7047028745) (lf 136352864600136) (lf 7047028745) (lf 7047028745)) (node (lf 1648378493358686254) (lf 1130522265537675312) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1695919) (lf 837764098019508268) (lf 8191327250706466537534) (lf 1695919)) (node (lf 11215841098488869093392) (lf 15435874344) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 46734814781461) (lf 15301689444) (lf 46734814781461) (lf 46734814781461)) (node (lf 1121531563521802424) (lf 7231799291609604079624) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10134659209) (lf 109960223178824) (lf 10134659209) (lf 10134659209)) (node (lf 11585104749883086422042) (lf 954873077803057204) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610245001371) (lf 137998105378828) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293467) (lf 6272559594774731063308) (lf 3293467) (lf 3293467))) (node (node (lf 2080595991) (lf 136348770959466) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 126456051843126) (lf 13624729795) (lf 13624729795)) (node (lf 134155788370116) (lf 1130511268944838682) (lf 134155788370116) (lf 134155788370116)) (node (lf 3195211) (lf 828753600833699860) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13490004101) (lf 102263909990407) (lf 972878685722574886) (lf 13490004101)) (node (lf 783720904639398026) (lf 123151745187880) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 58829979639883) (lf 8486529211176512684116) (lf 58829979639883) (lf 58829979639883)) (node (lf 1007667) (lf 1130512370872401982) (lf 1007667) (lf 1007667))) (node (node (lf 1204243) (lf 109955995041803) (lf 1204243) (lf 1204243)) (node (lf 12550856883) (lf 8043600165833586163756) (lf 12550856883) (lf 12550856883)) (node (lf 52232775721031) (lf 1130485978969063432) (lf 52232775721031) (lf 52232775721031)) (node (lf 1941725) (lf 6272640657369000624136) (lf 1941725) (lf 1941725))) (node (node (lf 1269787) (lf 116555346771979) (lf 1269787) (lf 1269787)) (node (lf 35738356244527) (lf 7114244148) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690034719) (lf 1103489670777962516) (lf 53332690034719) (lf 53332690034719)) (node (lf 3227943) (lf 828747003226963980) (lf 3227943) (lf 3227943))) (node (node (lf 10625612834976808796176) (lf 10469310492) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125908377215173) (lf 1026922976736215098) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143526567) (lf 138001460477984) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359063) (lf 828753600967917590) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 972862187813208090) (lf 1335429)) (node (lf 6778429481) (lf 8265042150715703230492) (lf 6778429481) (lf 6778429481)) (node (lf 98531217821735768159698950) (lf 9150611986836148224064) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731139051561) (lf 1130511269750145062) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 774698310208405636) (lf 10469212171) (lf 882806693846089776) (lf 774698310208405636)) (node (lf 8707709976289488486540) (lf 1035937872303685672) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5302214727) (lf 1035953265466703958) (lf 5302214727) (lf 5302214727)) (node (lf 9224480056518695862450) (lf 1103500669518282826) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 29139004465171) (lf 981884783653765174) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015777091735) (lf 9150566939844758159404) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769429) (lf 1103503963624030216) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227913) (lf 891813890416492552) (lf 3227913) (lf 3227913))) (node (node (lf 8043618172539944263818) (lf 1035947770391609434) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 860289795624386718) (lf 16643981364) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123709958095064) (lf 138001058545686) (lf 123709958095064) (lf 123709958095064)) (node (lf 3506485) (lf 972878683977744396) (lf 3506485) (lf 3506485)))) (node (node (node (lf 73733) (lf 3211631) (lf 101166210138144) (lf 73733)) (node (lf 127005875298467) (lf 8486511165991677591580) (lf 127005875298467) (lf 127005875298467)) (node (lf 4899528713) (lf 8265123239698251857992) (lf 4899528713) (lf 4899528713)) (node (lf 893035) (lf 1130512369530224682) (lf 893035) (lf 893035))) (node (node (lf 1187975) (lf 126453166161960) (lf 999907981276201030) (lf 1187975)) (node (lf 12819243183) (lf 1035947767908483112) (lf 12819243183) (lf 12819243183)) (node (lf 1513262256589701136) (lf 8486529217773582450784) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 16712130791) (lf 7010393326728413020168) (lf 16712130791) (lf 16712130791))) (node (node (lf 47830836371475) (lf 1026922978950807610) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953526455) (lf 981884780365135924) (lf 12953526455) (lf 12953526455)) (node (lf 1794139) (lf 1103473177566429196) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 8191246156226359771144) (lf 3195157) (lf 3195157))) (node (node (lf 121506572181645) (lf 1117018059967332363) (lf 121506572181645) (lf 121506572181645)) (node (lf 4765294659) (lf 1026920777310191670) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 137999044313114) (lf 15504007331) (lf 15504007331)) (node (lf 3440961) (lf 7969687075554907602964) (lf 3440961) (lf 3440961)))) (node (node (node (lf 319495) (lf 3506553) (lf 108858631045152) (lf 319495)) (node (lf 57727649128457) (lf 954857684640038952) (lf 57727649128457) (lf 57727649128457)) (node (lf 110514274869385) (lf 116555346788436) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960177) (lf 138001461477438) (lf 16040960177) (lf 16040960177))) (node (node (lf 2214731789) (lf 94563771711499) (lf 999906876395864132) (lf 2214731789)) (node (lf 12953460911) (lf 837764092583641132) (lf 12953460911) (lf 12953460911)) (node (lf 12544308434414017740820) (lf 16643981418) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1007707) (lf 675614717875765256) (lf 1007707) (lf 1007707))) (node (node (lf 14563860617) (lf 1008916277022687304) (lf 14563860617) (lf 14563860617)) (node (lf 9224227824150620029082) (lf 13422362676) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224362949183415074970) (lf 1103466581033435156) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3490077) (lf 7231790286609372577804) (lf 3490077) (lf 3490077))) (node (node (lf 6375596055) (lf 16643981319) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 900822187169611834) (lf 15235375299) (lf 15235375299)) (node (lf 57731273482311) (lf 1130525562596212762) (lf 57731273482311) (lf 57731273482311)) (node (lf 3178833) (lf 7305793440084505690132) (lf 3178833) (lf 3178833)))) (node (node (node (lf 106507) (lf 85771235524636) (lf 8191210143922015158310) (lf 106507)) (node (lf 1417261) (lf 426024) (lf 1417261) (lf 1417261)) (node (lf 119860593516682) (lf 1035944469642133588) (lf 119860593516682) (lf 119860593516682)) (node (lf 111830139851395718072385586) (lf 1130525565012131902) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5570207763) (lf 119852807651339) (lf 5570207763) (lf 5570207763)) (node (lf 12550824083) (lf 100067101294636) (lf 12550824083) (lf 12550824083)) (node (lf 52232641470487) (lf 137997836353544) (lf 52232641470487) (lf 52232641470487)) (node (lf 3162371) (lf 7453232278088559411208) (lf 3162371) (lf 3162371))) (node (node (lf 50029859659795) (lf 14228185172) (lf 50029859659795) (lf 50029859659795)) (node (lf 34638576148527) (lf 1026940568519524404) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025195727) (lf 1130514567077117972) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162411) (lf 7969687071156861091852) (lf 3162411) (lf 3162411))) (node (node (lf 319523) (lf 774704904928591900) (lf 319523) (lf 319523)) (node (lf 1026937276696404162) (lf 136351925076026) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 131407143297191) (lf 134703730999328) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277145) (lf 7453250300183650320406) (lf 3277145) (lf 3277145)))))))
set_option maxRecDepth 524288 in
private def p39174 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bb4929526f8f9a1062936c3cf084d49ae0a2801104d549a60ae8cfaa4cf21643df526584120b0c13e52638b1e160a930c2bd0485497e365925d8dd2215c4358868a4b7007402581cb034149663778163076d495e327860c8e2b1c543f94817902e166292ac6e507620e5a929c59309f215c42cf8c98900721ac401525195b21a0c34986eb173a087c2ea8cd690b3216c42c524f8e7602ea926cdd322ee368a925c33f076d49268bb8dce8fdb21ac3f652478d520bbc1805245890639e2888c27d1c6d1ea61d087a922212f7637287a917b9490e02f86e522f208d48ef8dc88f532f641ba8c268e330e9c38c87a8a48339e42518e84a47b0224372923ca47f07941cf523d84f609e401880d30f4d45de0f19176a473022437186e5247148ee04486e30dca00ec01e8d491aea48e608581b703411cfe39f88650e3948de6e4862f1bb5161e2c38cfaa46b0b3c919c6eb0cd148c625a8588a45f0f1c00b5219894a128490c522d8dca07a418f839ea457042c8c8516f8182031c8b74d61a456358469881a71a7135860d681a91ac148ae6b28dbf035634f2914ce0103a236b2902d2051b1a073c6c85227839a37b40e781d11b9245dc6cc5225828a040407c8d60a43709ac05d91a10f011dfe431877e8e0f1b8c72091331c7d1c0602f82ad01761cdc38387770e661c043c6921aa35b022c16286e504f209f413f81fd2359486e372921b22f1488e05d91c322f148864298776a43f1d9c90ec8530e3d480e02f82532405486e181839707420b6a90cce232266388290bc05d017647140a6521181ee0404908521581da02ea909c8750f5148468c88dc2a41f03541cf520d8dc6482e046847ea41303a40728cfea40f021c04f520583a2075c6df478f8f021e3c16b5203807a01b2900c8650e5145ce8b982d6a3ff1b8c6e18ddb0bd644cc6ec51038cfe1ba4881884aa3fb020c02f820323ba09ac8fdc77523f321943c051c3a3861dda8fbc05f23b947d625891d6a3e7014c04f51f1810e012c04d51ef82ae07128f6c4a3094e3a42388c7d301761c4439e470f8ee61dec380870f0e361f448df51eb8e6e02ea8f4c0bb0e661cdc38087070e361f348dfd1bf00e1479e05d84190e6e479642987cca3c71dec40987d0a3c3017c0308e20a3bf07f413e51dd840608da8edc6e308fd47661e38503083d475e371858ca3ab00c413e5177811245da8e9d1331d2d47463a38144a39f37648998ddaa39b040438551cb80da00140a2478f90ca1e3a8e4d1c501751c2e38580baa38f214c3a351c58e8e470e42987368e171c2c39c47958e1e1e528e0c1d703b636d28dfc009083146f63178daca37702040418dc8a373218c3a151b780ba00fc07191b580da45c605d91710e351d564218754a367087c64a51b1a3461d8a8d7c6e507620c741cb470b8e161d240a251ad8552017c37280bb22ea1cdc1d08707072e1ddc1818234a357021c04e5187a30e1dca8d4c1d70289469e4318772a34b21943a851a390c61f228d0c8650e69467e380919d8ec607e2441c6ef0dda1b940438089038e225c1328882a3371b941cd80d9074212548ccc1f7017645c43b151978dca1b8c6c4c089033d35666c481a9010e35628cac39f057e0eea8b4c6970d160194033833922d1464e06082e8a32307943d3518f8e9246364218778a317051403691898e86461e431871aa30b1d948c1c8650e7d45f6372808b22f94606387877aa2ff1dec05d870f0e7545de37286e322ed45f61628278a2f702248bb5179840608d28bbc111034545d616a917381761e348b8c8630e6536260d281a7035236246ac916f80a2026a8b6c6e3094a12848b5ce9d22663a9a8b4c6e5019a033c1cf51678dd619828b2c069079e10aa433c8670dd11e9e37286e3073302240d143978732034c1cb47178e2e1e9a8b1c20b041a1a7a7fcc2311ff1458635583450dad457e355852f0da51c5638a885ea2bb1acc30a86c8a2b7215c3cdc86b0f351c4e42c87130f7e0e9a8acc6c122af1aac1a186d4a2ab1ae42088508a2a71b043ddc6ab06861b5a38cc7190f751e8e43a87a2a2a314ec8a3514f8dee198288cc1f307511e7618086e922321e72366c6a30d99213e427867ea29b1d743f7c85b0fdd200640088750eb1452e3f5914990ea20028a3c6ab0da5451633f880510b6213a3fbc8750fed450e372835f06c20bf413b514190b61e7289fc2e705be036289ec36f0df944ee1628274a2730b0c13b481790b2216c40b45d38d5a174c37b84eaa26f1a9c28984c309b544d600e8033080144ce04684ab07ae120a898d125087a3cf2897c2d7225b1dcc431878c86c71b941b48362a2571b941b15129896207ac2c2512786da1bf2892c45308763d02891c069084d000600480050002126421d84fb082e051c890c7cf223f210c3a4511d8196034401b511b8dd2207c88cc85b10d9445e03484ab084d445633086690582444e25a80d88db31aac36c51118dca2ff2887c7c9221b218c3ef510b8dda16922c3cd1b0a8634822c1c58701aa160a884c6e9074e21a443587bca20f1b7c23a863f220b151c3748801220721d4433481d90d62072880c6df08ea152a87fc6a30c42148c36750fd8d461adc36644d1899e134401b50fb8dc20bcc1ba8352a1f31b7c2b984c70a8d43de87b8ba90a462ef287bc5190a362eaa364c6a30d91) (ReplayFast.packedGroup 6 0xe8c0d08e31034a0ba4081827f012d1ca60738141237e07940e6805b0e52001491d814505624722394c0e71d6605048df81e5039a035406980cd018e016c37186e50e520684018803301ee120c0a2874910861ce43e780bb05620acc1228e791d0a17742ff91d91ced43fe15882a71ca11ca60d28eb3237e49440f381e5039a0354069805b0dda1b9439480e7020602ec15882b304ce37dc742865d0bfe168473b8be58b2a140c5f24103828246fc0f29177039a016c37186970d161ccc39b873910c6214c421871b0ec61d1c036806f028a03e40819175257607e45e3833706862e1465e86a90602456c87f51759a7a48e46b24729834a0a1c06e8eb3028246fc0f281cd01aa033402d8097251e1cac394843110a621943a38735029602ec28182b1056639dc74285ff08593ace94b8141237e079c0f281cd0182034c063805b0dc61b9473f8e091c8e038c04182b11d6602ec399873710c6214c39387630e8e4acc0a283a1074603dc00280f91cb206846c282e9034a48e413f80971aa93ace0f386e325ca3a8c89984991d2d05068df822903ce07940e680d501a60334063805b0dc60c0c7598e2b1cfe382494b80e31c8e020c158803f040245d48db806d0e36218c3e486ff25ca3a8c89984831d2e00d41de83d10496005c74685dd028210e420d52e581aa034c24f84a31d2e3ac4971c5ff0cb945d675981e704ba3aba759c22903ca073406a80d3018e016c37186e51d664a6c70e8de924324b749708e11247a09f413f8031006a068424181a51c46021497188650e52025c6a092a31c260e8c155825922e94b8e39a876501760dec0fb52e184524b7490c81e51c3a4a6c0e6805b01060ac405d873310c61c6c96fce2d08ae01ba96ec03b007a350491c8d68a5b3016c020845100dd486637192189d67035406980c70dc63acc968c4a1095212948b6865d0bfe11fc7484eb383ca016c75987c910c61c6c01f92d11bee038c036825d1d054b4601f8eb30f92218c38d929700b64b646f680e325a201b296dc2b91c9d4b6675987cd10a61cdc0e6805b01060ac496bc0e701754b561d182da9d673acc94b8303237e07940e680d501a6033406386e3048600d42418e011cf2390404182b1236e09747524eb3a52e46fc92881e5039a0214759862f1c6e37b415c92d3a36e4b4612e8e4a9d670c0c8df8eb3010a4a5c8df81e5039a035406992d30cba021494b805b0bba47642ff8e771bfa4b4471f52d39d0a383c72792d1856246da759c0d3019a016c12485dd23b24b3c12e8eb2a59f17fc12e8e9aa59310e420c51bfa2ee079c6da92b703ca368c1148d95252e36641588d9101c6073402d808301761cec40988450e6e214c3e6873310c61c6c92880d501a6033406386e3259246fc6dd862f1b5a120c01a8657259b177412251bf81aa034c02d865d0bfe17746d48db9088a46fa965c595097d4b268bb825d1b71477e06980c70dca45e411a91df1b314b1e06980c70dca45e411a92c5a3be37b28c5c05b2396204c3bd82350022001c8c552c3a3be391a8e5c05b0e461d2c8e5422b895245b2114c24f045645dc0f286970d1608a419e8a86a387470c11d52c18dc62f1a95fce01226637f295dc7690e920734063805b0dc61b940a2814b01ee15cc0d081a503f14ad642187b4a5670734063805b0dc61b940a281f701ee4ad2115c1e504560c2c95982571d054ae623f8e78845707948bb805b0dde36446d180e3056a08ac1dc92b104a60e8c4aa91771b2207946d183a303ce36d495b81cd08e702ec39988630f1a0b6a115d177257634d401d81e71b6a4adc0f28da3056a364407181cd00b6034c95c80bb0e6a2194381873310c61d8c38d872724a2030406386e30dca01b41158473034206940fb809707424af613f82e888e745dc06a80c70dc600cc07b8483002e11cc6d652bba2ee079c6da92b703ca368c15a8d9101c6073402d80d3257202ec39988630e3648e46ae803d049e01b295cc08300fe36649518d34a56f1b8c25084a51b5a44cc6d452b383ca034c063805b0dc61b94185923b1bee038c036871b0e3a218c43287330e861ca495980af05520abc7288e37247a4a8c13e827f1a9200c404b92b5834a0682959c1e51bee038c0f38e7f039a016c37192b31aea03e40a385031cee44cc73c8085094202ea959c1e51bee038c0f38e7f039a0354063805b2472352403f80bb0942476c73c52b19ca20c2c6cd52af855e080c04187390ef202ec11e85dd0ca219748b68eb0a55b1b9415f923ea557471c3a951a1802e02ec8d08702a553204c3c352a7863e4952952c2c10cb91f4e3dc87d2a547021c372829304f14a864098756a53f1cd405d510d817612fc8868732a53b0b04330473f807a016c07181a700de1cfc094529b81c637a294cc0fb01f2370c8bb8d94a44b1b8c3729225028a022407b81a0a52f022c9325295a4ce0eb2949d21f03ed4a461a78184a51f016c06e809700de4874395528d82020512945c34f04d14a2626385730a914a1e372928583ca4a0e15f839aa503020c134419f81121bbc37686e30dca0af417480c101e2067c3d3810b039549fe16983aca4cb1b94932527d8d261a0c37585d4a4f745dc34b868b02d648ac19b47ab90d61eaa93cc05b01c607440fb814524ef471c3b352758a1e167a939c6ed0dc649c62d28582a4a7)) (q (ReplayFast.packedGroup 6 0xadc02d80e508e51c0615480d501a619742ee8237225a0b6a1e5c2d50e1a38241d28d69020636fc1e5918d0e020aa41578def1bda4aee171917c8e03040c6df8081039a035406980c700b61b946f983b11bde03943808e0f0cba177416d879110a61ddc11b91dd2589444613e8dec8e0337bc25491ad0e0237b21d2c2d502064b6438683a51b7d1c360f68df6874b35a416a83a50797095c70643a581a604f416a92d91c120e846b480d5018e1b8c372918d25d20e9415482af258e4ac21e4c429086201c21d2d2e906220c24888810100b60f2411b877b10261f441e58e790942150c1d243cb81aa031c3719133090639dc1de8503094a107a1e4c0d501a6177432e8e850bc63a0a1d2cce50102073402d86db0e761c343ab80bb030e03940d292bb074a005c3de83c907962136435884d0cfd4ba688881cd00b64bb49748234a5db035406980c70dc61b9415482af1ca24b1e71b827d254600d46a48483091239e28c6c1011ad20b54069805b0dca0e5c181918d1c024b1c15482af1bde37b495192eb891234f2963c05b039a4b1c974c77b10261d2c946518d839a035406980c70dc61b9489984831bfa00d4281827d029a37b43a482af231a45e296ccd6905aa040c94d8dbea583095c757529b86160ad40e6805b251a1d244218779049e4b1a908c203069e472e13f82689d6702ec3998e2790c6160c3ef8e1f8b1e12fa6b4c2d51bd1286637186e525820dd45f8440f8dc6305216aca19081e0b546b491cb0606495470d4d69881e07b450c82d51c56484407181cd01aa034c02d86930d16384c8b3865d1c5a182412f8eb300ea01b496c843108b200e401e8e1f1c4e35a41e784e708013ace38d871f10c6214c3a18767028e4a6c0fd42d58dca3acc0718103039a034c063805b049e08a438d871f10c6214c3a187670f2207ec0fb92e91b960aa416a827f050209e46e452e9834a07b40e68101034e06a40a3929b1cb235546c282a905aa09fc8b7529b8dc615cc5614eb39d660c0c0f680e3039a495473882290e3e214c3b3859503f5498e38d822980b608a2207c0e30206073402d840f24c6374c946874310c64b4438d929aa4c70734207926301c64b9e15a824f23154b8617183b8a4c7103c09e810303de286407181cd01a6016c6e18e1d02024a3493192790e8e35040d281a710a635a43d9916f25c238441588793869e0e0a207c13d020607bc50c80e3039a034c02d840f1b86387404081011c36498c6a08793034a069c6b4916f04fe4b8470882b1069e059c01f82011c4e09a43c1878110a6219438f87470eca01bc0a3851703f54b8613f805b2546384c1558259007e0b5403692dfa43a1e423c9d2631a82040c6e18a1901c6073406980c70dca07dc8ed876906fe0d3c4218e110f2609e4951827f1c26096416a52638206370c0408a1901c6073406980c70dca06a40fb91db0ed20d3c4218e110e5a09e413f803b012d476e080808125320612207c10301c6073406a80d3019a016c37786ed0616374c88880810202476c0d281c724c607dc1dc87670ed24a8c42988431c6e1c1438f87470e720abc0a380bb007e01bc00b8431081e0ef42138e76a3b70c2c8ed4a198dca0e848e58303072e2864185926323b54b760818dd30202020409e81ef01c6035406680c700b61bb4371806f0e36218c37f8017077a120c2c18e790b4a0f041e38e751cee117421351dba5a2040c09e81ef0dc64aec2c1858f23b54aee06080c7007200ec04e8d48a3b7040c6e980e3039a016c037871f10a61d9c8ed81f8a223034c06386e503fa080c88851db8182031c0d381a91aea476c6a452638dca0c0c1cb830b01c607340d2926303f21d9c429871f25764b4621880d5019a10fc2258e7724da39d2931c1030dca0c0c1cb813d03de1b8c93152bb81c64ace02d929b807e01ba94cc6e30ea221943b2923da4c607e250cc3a10dca472c181839701c6040c0e6805b0dde1bb46e18e1d010204041ba8e1b143206940e28185026a059c3a9875117c6389c42988650e8e1d940a3851103f128660818dc30182031c3728a19034e06a46b48d4123b7014404e51cb81c6040c0e6805b1d66370c946874310c61c6c01f92dea2eb00ec8ba51c981aa034c37186970d261a2c24e92191c5e38ac32e81ed067a387496087a908ee388c89986089d673acc0718103039a0354069805b049e07fc8c591cb056e204c6f2877b2391474607182530552462a759c05b039a3aca114c24f0451472611c91bf8bba19728bac1a9012d3ace946874310c61c6c12780e300b608a601f806c8283035406391da8207073406a80d3018e1b8c34b868b0dca45dc0f281e7045246fc0a08103067a4a6c70e8e2b1bd24b749708e11247a09f413f8031006a068424181a51c46021475983a32582384c95d92a31086350439680969d674b7494d81f724f21da494c88431ad21cb491c80971a81040e8df81e701aa034c06386e3252e3acc39492d102051ca63768083010a37b438385030b4216544c441039d664a5c0a091bf03ce07940e6805b0e5238dc6f680e322ea02ec39b810310a600148e85175a52e37b406a80d30dda0ae4727865d0bfe168471f85950a063272081d1bf252e37b407181e51c6e3acc0a081cd0182034c063805b0dc61b94399873710c6214c39387630e8e051495980f70742) (q (ReplayFast.packedGroup 6 0x389e22280d501a619742ee805b0dc645d42b881ed17ba463420c8e270f914636004801525b945d6919814122ea39fc8d78e70a2eb111406a80d30cba17740e6805b231a07a48ba916d820245b28c6c0d5018e1b8c2ca84bf0fc6214c3e68419077a0f1c9225175a466050408181ef235e367a8b6c05b0a06051c890841ca2230ac41a78013002a062c23c826e9d4f48347484e9d80b647a2239c0d5018e016c3718ea32266120c74b83bd07a211ca187c30f060e440a716d1331d45384e28192169ad347b474e849f1d4d2f7673f81eb1b450e1e39980ba861b43fc1558e3682830c346f480e30206370c0408141039a016c1c38e2b243202ec39988630fbe38b4380c59508ae12fa186c14101aa034c186865d0bba0e1c081805b0e02377c704808101c635a45ee8dd781aa034c32e86e30d261a2c3049133092e3a8a6b4c701070e4b025eec1cd01761cdc429877701a6031c37283a523ba4b0a380c14101aa034c186865d0bba040c0e680c700b61b8c372824f0e0236fc0718bdd17de09f401a81fd09060e940428dda97df46ec6e4820307492f7637184a1094a473a380c24f02820354069830d0cba17740e6805b0dc602043808bdd01ce0e9425084a5257d2f7606980c70dca07f410191108e030204127814101aa034c186865d0bba0734063805b0d261a2c37280e30c12102c38081fd000e080c13e8707094246d2380c49b07490b5637184a1094a39e48998e768283034c0a081e9070e0b5408186ef0dda2f7415a82a9055e49346fb8e7f1c6e39449518e83038e35242d082570e012f76069814103d20e1c08186ef0dda370c6f48e1d1c560ac41558e111c264a8c71681c71a82168412e8701835216544f7430d828207a418683c987920adc15c8e1c879338bc15a8e84861b039c1c38103039a016c1868e2f1bca3ac48b6808101761ccc4319262861b039c0a081e9070e040c371830d1c5639fc6ef83c91c8e0d3c38084a3094e28ee8e98ea28e030f2472382030206377c04081cd01aa031c02d86e301761cd439b886510a61e043e6826f0c5e3a8c89984831d2e0ef41e885eb08e74b2474643c98206377c04081cd01aa034c06680c700b61b8c372827d006a07f42418ea3049e00fc25183a5017617742f587331d2e218c1e4430d81ce05040f481cd00b61bbc37184a914760ee41868bdd010202ec39b88530f9a1c042398de91c3a388c5f78e1288e707fc127847297df0e8c2a18c1488e712a40e6805b010202ec39b88530eee1bbc0f483b9074a08d42f583031ad22fbc2398e010a8628626b4c5dd01aa034c06680c70dca39dc71b827d006a10ba5f7c47307462fbc50c4473810212a43718c1508e62fbe2a18e5497bb1bbc0a081e9077212a408181cd1b86374c6df8dcb04a60e8c4aa8472861b05040f48a3b0952040c0e68083061a370c6e98dbf1b96094c1d18472947712a40738103039a0354063805b0dc628ec9288dc317ba46ec6e49237017618bc89984830e6e47fc6ec83bd07a2214c6eb87cd25912f7608181cd01aa034c06680c700b61b9413e92a3006a07f469c807f0076093c05d83a50e6617742f588631bb20f2638d83c8947712a407381cd00b6020405d873310c61c6c51d82291bd128ee25480e7039a016c04080bb0e6e214c3e6830d0e021ccc431871b0206034c51d80e7045128ee37786ed0dc6388c70885432546071c6a081a914751c0606a80d3018e016c37186e508de120c01a83bd07a209f471d8e110e021c1a186c4a901ce073402d808101761ce442187b5028207a406a80c70dc611fc18647018bd64b22186c1cd0dc60c343808e78861b1b8c36d86e5069e2fc41c48bfd0a86150431686271c46339c182c30d060a440a397c6e30dca1cbc6fb47738c5e2fba397ce01069e18bc2a18bee82830b540818d8d070e36d406380d50dc61b9406981411b3209f401a84831b5a150c6ca824f0dda36442d0859515790e968bf823682830b541c38db5256e36541e581031b1a02040e680d501a6016c15781411b7619742ee83a5046e1dec409873b25ad050616a83871b6a040c6c686e3028236b4380c5430c5e32ea1c3c2d503d636541c383a584ae36e21c3c2d503d636540f68da31b221a5c345833d070e1ea450c83cb0206363404082b501c6073406a805b074a1dec409873b017611dc9068dac874b0ad4372823506ea2a421c3c2d503d636541e581031b1a02040f68da3056a364407186970d160cf40e680d501a6016c3718387046e1774380865d1b3636ec2f58da9226636b425180bb0e661cd443188650e4e1e041d28d99069e18bc13747018796040c6c680811b22038c6d181cd00b61bbc16783b917ba1c046dd865108e50f2e06980c70dca07f4101827d1b310e1e02d82d503d607b46d181031b1a36546c880e3070e0ad43b988630f1a0f2c16d92b0879707ac16a81031b1a36540f68da3056a07343bd88130eee214c3d9872f074a36641a78384874b040c0f58d8d0102364407180d3018e1b9413c92a304fe45d469a438781020ad40e680d501a6031c37186e523be1dec3bb881310a61cec3d980bb07060d3c6cc827d006a120c24b8dac85ab0b546b483a5070e0f2a896c30b25cd1c3637184a3094e4afa1c3c30b049e4a6c15a8103039a034c06392430eee214c3d9838687970f2c16a8df688e7) (ReplayFast.packedGroup 6 0x150c31686e3061e35a673c82cd245a39aa316c54303020204372834f0c5a4b1c0459265058e09f40fe87010e1b1b9404582c704fa00d437184af09051c0602d8e911c4612cc073849b056a093c32e85dd074918b61a781810c4f12942a180810dc60c3c115c05b1c82022c93280e7045511ce304865c861f0234257847e845710fc711817b856a02ec127803f02831cdc90e80708207039c0a0810301aa034c371847302f6376489992e3248506266d48e3f1cee04041a7818a82f705ec239810302824a5c8dd81cd01aa034c02d86e30dca08ac0f681eb0f52189c380830f226618b40c4875110ca1cd471680ba8313061c0c48101069e368a316c0d301aa050423981ed0f52040c94b91bb039a016c316870d01751c06313822b03da05ec06a86e30dca36143808d69226638b639792409ad348346b447019b0a189c06980d5028211cc11581ed0f5207ac0bd8103252e46ec0e680c100b61b8c05d87330e6a218c432871b0ea21e043eb87011c1e44cc716810103160d3c73c92d124323a16004806e9c5b368c6d691112431383e73b834f2395361631380d301aa0504239822b03da1ea40f592970c5a4a6a313c0d301aa0504239822b03da1ea494b92e31c7e0c3c73b834f0c4d08ae11591669ab34a5c71a4ceb8e72210c4088ded1c8e16542be473d8dc61b94397c34f17e11c067078e851ab20d3c13f818b002209a2115c14108e608ac08192972376073406a80d300b61c046c287e903d21ee43d484278e7a02ea1c2cdb50a8636b20bdc4730282073406a80d30dc60e140f681eb02f61ea43978ceb061e44cc9719241069e35748ed84269abb36ec2518dac861f07ac0f684730206050494b91bb039a37f494c830e99d74a5c71f92e30c591ea63d482b1056639dc9718e848f534a5c71b8e3f25c647a2397c17b070a07ac0f684730206050494b91bb039a0354069805b0dc602ec39a88650ea21e04187913325c61c3439781850022040413791bd1b751cbe1c2817b0e1a1ccc431876303da0734371834f247a37da386c73710a61d1c39988630ec607b40a092971c6e47b46f6430f9b5238fc73b8101252105ee0be830f0172189c0bd84278e1a383a0bdc141252e11cc31680b902f605f40d2810323760354066805b034e06a439784a3241a35fc6a78e9122de09fc01f820104d21e0c42987050e3e005c03783bd0862109a397c47122d518b638384a31c9d189e239810302824a5c8dd80d501a6016c32e92e31d3638fc22b91cb0f06214c967872e861f0e140f581ed02824a5c716830f23d24b12187c38503da07ac716817d034a11cc0818141252e46ec0e680c1018e016c37180bb0e661cd439b886310ca214c38d87630f021d1c94d91cb22660c3c7078e010c5e09b404a827f014234f2187c17b02fa06940f581ed08e6040c0a092972376073402d86e30db6069c0d48d5d256e4a3426383030b06163c0fd8ceb0f52189c316862f1cf2339c18747a98206050494b91bb00b609bc3d4800725a201ba675c3030db633ac742916b0f5218c4315830e9abb4afc6ae51cb834a37f40d381a91af6472c6a6529b8206050494b91bb039a37b49698d989c5b11cc0818141252e46ec0e680d501a619749718dfd1b5238fc73b82b1259e46da1c2c38522ce36169198141020607bc8d7847301aa034c9718e668e5f1c7c03a4385828211cc1159297258e040c8dd81cd00b607a4964834f056202ec397873510ca1d443c08185002209a413f810302824a5c8dd81cd00b602ec39c88430f6a48cc06080d325360e12115c0d501a61b8c6b8822b1d2e4b947164d71a5c6126c74b472f834a050494b8473258e07a496482b1069e040c8dd81cd00b61b8c05d87330e6a1ce4431886510861f7c3c087b50e021cbc74b8eb11c1244cc0d381a91d4636146aa862f22de09fc136472fa5920ac41a786e30a8645ac1c28d711bfa44cc3974d718dda1b940d381f317ea167c0b0815b1ae145ae371916a8e0311cc0a080d501a64b8c74b8dfd0e023a6a964c6e31cee39fc89985431cf14b1e38385431c8d4b1671b82b31d0911ce2399166a587140c64952c19bda069c6b652bf9b3234d48e5d16f0402472a95bc05b028d4ac612482e906060e841c1529b87420ba2922c01f04892fa637186e517e22fa42a185031b59490e0a09297020648de92892371bc94866317847aa3ff0304063809ca3db040c0a092971b92073402d81eb1b324a348ed837503ed47a615892da9c4f0c0c121447389320354069865d0bba0504081929723760734063805b0dc6389c2398e4b056210fc05d873710a61f3423f8419078e3a92239ce2701aa034c32e85dd0206050494b80c700b61b8c222847323d210641de83c7090638028f4d1bb039a1f3442987370176477e1588dec88e7016c06380d5039a050494b81032376034c32e85dd1c4e11148c686e323be12fc2c784730f9a214c39b80bb0562160c723447380b61b8c20c83c70b0611ca8efc05b018e03540e68141252e040c8dd80d30cba1774713844523a7463496551cf84ba3a728c6c6e30fc61fa442987b90f9a1cf420c80bb077a0f1c15884831c8145d68dd8dc9056245b62ca910c9c4f48cc0a081031c4e374c8d78dce9c4f0354069865d0bba07347138e8303d207b421f8db922da3aba713ce271bee48cc0a091af1be5)))) (q (q (ReplayFast.packedGroup 6 0x125c51d4d579a9a08ac0bc81031aae0f2496286e3226602040ec805b017605e43728e870e5e1ce4421881103b205e49084e878e6a21943a8873310c61c6c0ec81790102016c743834f2396062a743c6e3226601a439c8843102207640bc81031d0e15f46218591257e1c1c722845d090a38ea962c6e30dca2fc44d3834f1c7e4afe15d92989aaf05e408186e30dca11cc160865d00d244cc2ee92991aae1cbc7084d5783b205e404081030dc61b9415a92b908ae3a947258489069e355c49b80f101b14ae602d80bb0e66218c3ef929b04ae3abc951d2cb1c194a6e02d80bb0e66218c38d8071000e0e9294cc6e5011609e4948c2e501b135361158d4d1cee12cc8b34d4989123522932ce37091215046a452119d0e12ec2be4e879d46391c2a0916e9a9b08ac02d916703b2125404084af09663a4471082b501761cd44328781056a03140658081090a12247438d4d0a82014c71f9211013d08ae205822b248711cc8b3422b845639fc70e81db22ce1264040805b095e39e4921817f0bca3a0a921c7cd10a61cdc05d8489055e35242a08e36845710fc24c808100b6076411583c901761ccc431871b2565490602d87350e6e219442987510f9a477420b422b895e076424c808100b6490405d82b1056a08ac70885411a8312246a05241895e10fc24c840b02f2040c02d806b0dc61cd439b886510a61d443e691dd082e189c91e922f08d6310a91ed23d0bca38ac2818d94a47b3abc2818db8a45f034434b868b245e05540b08334a45f076406b80cb01021b9401880f7021209f40c58187069e4b028eec1d902f2020400983c703160d3c11551c5817647140a3417982f21b8c08191dd0b1948b6165910ea44705dc37281cf240a37dc906c32d073d47ce07891c0a21f126432e85dd221d47b63718483811a120a887c41d221e12fa8eec17923b712d48b351c180ce0af406c44738d261a2c23951bd85964b8a8d6c6930d160b0432e91f50c113a6e03a921f03f53a1637181030b12163c9198e2d857a4b8c25f84571d35361602d8e8488e70b042394ce98206475a673c30b23151c0624c84971d2118b63718545896a16322a0c2bb25450c3e05d873b060b204c4228656850b1bb437285a11c0216545fa4179a2ce1b8c187817882f712bc90641798a823a8c2a28ce90c5a020402d86db01ce125c0bc82a505820b2c16682c71cb238ac73f8e4704a6080c0ec80bb0e6a1cdc43288530f021ddc8b9826f22f20a14318830482f31504751849702f605e4723870117d3073c70447018cba17742a08ea3092e039c040810300b61b944f58e7f073e1c040bf8e9725c638ac75782af0406095c1d2417f892e016c1e3817e93d719742ee849701ce020402d82b101761cd439b886510a61d443c087cd0eee44443138e9725c638ac8ee8eae8c4f016c0bfc43f083105e62a080e70c5a0204081805b0dde1bac372808b24ca09e413e8e2b04fe009c06c82e5049e396415182a922e602640bc89ea82f7150475180cb018a12cc74b83c7087e05ec73f817f1c8e189c8de91c08c4f1b94081839b0a823a8c073862d0102016c31382a71cb20ec47384627892e189a380c3031d46125c073808100b61f343e7885310861cdc3a480bb055e38ac196928d070905fe08186e5073e0c0c073808100b6499413e8e2b03fa093c01f80710e36218c37f801702fe46b20bdc54109663a5c21f80c50196125c073862d0102016c0ec817b1c8e0ac4313c0bb0e6a21943c08475090a12241368e8d1aaa09fc8f9417b80b649940bd8e2a8a831c0416680d70192150c37192b90e020b2c16082a501ae03242a0854303b618b404086e30c4e11fc5f44141828202ea5f4c05b0db6339c72a8e2301ce126c101825301760e9439987350e6e218c43288530f1a1e043bb82d704de08d432085af0609189e38082c70a86076c31347018dc62fa49058be90c5a1c042a181030dda1b9473c839b246635a42d08e011277165449d4d69a27e0ec48b44be98c5a1c042a184b3095e3a446b48be88e031b8c18787010562476c2a181db0c5a020402d83850202039c24d80bb0e661cd439b886310ca214c3ef87510f021f343bb81851b0a19742ee91e91d224b8c711830b040608f26c2c49b0196034406284b31d2210fc7168d8504d1476e31686e30e020ac4187854303b6020402d80e7093602ec399873710c6214c3ef87cd0eee476c32e85dd23d23a449718e231d4a477612b91dca3d3126c073805b087e12fc2b9841ca3b702042a180e703b6016c24d80bb0e6e214c3e6873510ca1e043a8873310c61c6c03280cb018a12cc748843f1c5a09a46c28185239700140374e2d80b607f400a820308324b347114d85834a09fc05080951a9d1c062a181db01021c0438686278c4e1c1a380c6e51c82126c045926504fa08ac0fe87008c5b06040be81831b0a18b48e582cd1c5a39fa8e5cdb502061b947168e7f073e0e6c18183a124f23822316c6e3061e18b42a18d85030605f408186e5070a39e4166839f07360c0c1d092791c0136160c181811b0a38b473f82cd237b48b473851ad8102125c8d68e47055e488a8d6c497010246b472c92a322df12246aa4e2d81021b941a78e4701164994163870d04fa38ac75181fd056a093c01f805b01ce125c1d280bb0bba1cd432e886509661c0c9178e969b0b) (q (ReplayFast.packedGroup 6 0x38826b6c179096a12bc23c86e31ada376c7519177258636b26b6cd6d252e05e425a8d47092a034406580e70582040c02d86e30dca3a148bb81a3006203dc12285dd02fe1c443e782b11086391c6cc874924893a160428d6d252e10fc0bc84b51a8e1254073805b1b920ac405d873310c61c6c6f1803f04ba01c26b6c179096a351c25784950196039c16081030dc61b948b58e231d0a376c75182b5010635b28b5c179096a351c24a80cb0582040c37186e522d645dc0d1803104fa46b415891d5856a38428d6c3c7010a10fc073805b0e2202ec39b88530f9a48f420b516b82f212d46a3849501ce370c15a87111c2717946f1447981ce0b040bc81030dde1bb437186e508f2374c044919703460094085847f02f249346e9923b24a2016c24a84af096a12cc73c8e7f22d639da383c089232e068c012810b08ff475406c447981ce11e40bc81030dde1bb437186e508fe1c1c8de8dd90112465c0d191c102164752383c6e301ce11e4239913308fe0b0432e85dd0e0e0ac40418179020646b46a38a3b1ab2388c7528457257111fe16080e708f219742ee87070562020c0bc805b0dc612646748d4701763564399873710c6214c3ef87cd23d2377c751808908fd11e60bc84b51a8e12cc257849501a2032c38382b10106016c05d873710a61d1c23c8e13244705e4081805b0dc61b946ec9177034636a401880f7028a0c0c9304e1382f2040c02d86e30dca35646ed8ea322ee068c6d680f7248911e63838083056205e425a8d47092a016c05d873510ca1c0c25984af0196384c041817924a2040c02d86e30dca37647108e910346080c23c80f70216005c01e8d7a9c2705e425a8d47095e125406581030dc61b946ac8ddb1d46388c6b6d177034636b407b830b1c251c1e160817902061bbc37686e30dca039c38392971b921dcc04491970346042c6b691c123ab03c40e54d6d82f237248bb8d990dc61b9404481030346042c6b6803d24a2016c25784b509663a147238e2d22d711e4758c43f0a0601bc20b8ea7a3461c6a383c0e7058205e40818ea708e61974034840b0bba4a643838e111c96021424b82b508ae47d46a392b89d4f0b0406584af1ab23a12716c17902061b8c3728dd91c5a38fa742c17902061b8c3728ddb1c8238b68ea81a29ab311d49284d4783ba07846da91771bbd1c4602d80850e2205fa0bcc0e702f128668d287ca881f286420749eb869e0c2c5d147a99cb2140c6cd422b834a02720bcd233045605e43b9c4950932127424b916b237a3a9a0bcc22b057a040c0bc81d924451cbe2ca899a82f31dcc6ac822b02060af4372839b0e5e05e437192a31ad20b8c4d1826511c11dce397822b057a0204081805b13d61ea405d873310c61f7c6a38e2d0ee639fc8fa8e768ee74a5c0bc81030dc6163437186e51d2e391c7589133069e1dcc7514e2da37a3a1474b4d478102016c397822b057a27ac3d480bb0e66218c3ef91670e5e08ac8de8e2d0b2a37f24f5c72f1a8e459c11582bd252e33a473f81790dc61b9472389eb069e49047514d479a8e459a966c34f0b2a37b26a3c1791a8e37dc8d7c5712395351e11582bd0e5e19742ee92970ae210fc0bc808100b61bb437186e50b4246bc8ef8ded01760d3c6a39241926e11fa8d7c6e30b2a4b2c4cd918c8e5f08ac39791af2482459c2598e66a58b49dc0fd5241a482459a95fc3c72431356611591af1ab14906397822b235e12d4738872f0456040c15e86e5073e0cb425a837324464a5c0bc808100b61b8c8ee924101764a8c1338cbaa5471b8c3728bf0a48312bc397822b02060af4372839f065a0dcc911805b0e6e214c3a392411b5a0404922c503028d490639b88530f9a10fc397822b02060af4372839f065a0e6c06280cb00ce016c1e3817f082e17742818489248a34d4908c2e3013d477637685a10dc637b46cc85950a063222397c72f22cd1cf672384b11c7d1cbe115929702f21b8c37284b50966475c39e8e770e5e38fa8ebc1d903b639fa8e5c6ed0b2a16848eb473da39608ac94b8e351cbe05e439e51cb895e12d411582bd252e019c0bc808100b6472c05d865904920c8c8ee86e324820ac46d192111d0549063718e4b1b324846281825d1565477e8ef8df6a397472c115843f057a019c6a385dd04920c8c6fb8e091b22140c92051cb84564a5c0bc808100b61bb42d091cb0176475c2ca91dd9cfe0ac472351d78dc632c28e5c22b087e0af4033805b0e661cdc43188530fbe1d1c6a385dd04920c0c19192cb251a36d26a3c73710a61f3439a88650ea205fc31391dd1cf108ae081822b092a12648eb8a3a8457351c11586e5057e040c1cd81790dc626ac6b44d479a8e459a8e1d1c30175351e11584b517d212cc37282bf02060e6c1d88d471ccd2fa60ed8be89a8f08ac37282bf02060e6c1d88e1b096a08ac37282bf02060e6c1d88d471ce13a1e15791789a8f08ac25786e5057e040c1cd83b101023a1c1578e6b0dca0afc081839b0762122471a85411a8d3a1e21f8103057e1b941cf830300b602ec399873710c6214c3ef87cd0eee3a1c313801504793a1e2f292a2845708ac08186e323b616326abc7df097d1f5e43287d69a9b022c15d80d8845702041158d4d1476355c73f8e1d1cee076c034916702060b0432e92990bba3a0c71b8457055e4ae251dc6e30936) (ReplayFast.packedGroup 6 0x235e0f78178902305e4069893b0182033406386ef0dda1a0c34b86930d161bac37281eb11ae150413c827d0baa071c171801f1022057403d833502ae117c2078d610a86292c75785cf1d19235e0bc81eb1276102c5d1834f0c5a07ac46b4ba38dda16843718ded258e391c2ca8cb097431bb42d081030dc61b942c38d2119fe16545f549178dc61b9448b4ab38912350a49dc93b02f127ae0b181c4927703549214917974e11d45d1417982f2459a39ec30b128105e60bc85411c5a05e448b84b304c21cf49328e78922f1b9404582bb04fa009c94c473d81021cf40bc808b05761b9413e854102f61c0449d891713d6388c6d68e911a9e3a8c15a830b0202140c070921693d705ec3458697067a1504372808b057609e48b7854305c6103a4a0c4891a6924ee08188111a35245e01880270d2e1a2c0ae833502a92046081848919dd05e60bc91670e7b20446e9873d1a8d20468eb873da3ea05ea142c543070a0c2c7154179a2ce1a5c3458179067a040c16082851ba633ec03180f3102212cc39e48119b863634185817b1bb2396c6ef428582f20a1449d8069096647d416086970d160cf440880f301b2021c48b8d491cf1245e37186e5069e245c49b8941070a11d41858e2292771a5c345833d0dc611cc0bd893b1cf2387473b8e7f1b46140c2a18bbb156608c432c8c8c927705ec372834f25460e1449d8e231d223a8c1858503174124ee37283850a8638ac1858475174d204634b868b067a040c37186e51a0633dc688858713d50a1616086970d160cf408186e31a0e38dc7208e111b32018c079830b050a12cc06c892d08ea247a142cd990dc605ec71f8e470a06150c5dd417982f2459a131c34f050905e6160806508f2040c0bc8cfb1b7e03cc07582630e7b3a1406c417982f21cf423991f51022235e0818d2102ba39c2408c6ed23ea168420582c100ca040c37288110b0e4b242a180f3069e380449d80d890231bb48fa85a10582019408186e325460d3c6888df701e616544cd80d88e7b05e423c84b504c615f4397870701d63822397c0eb1c011c1e1a7862d8a864a8a2bec0eb1bed11fe08180eb19fd05e6720862d1c9e128c708805f0206341c0798dc908f246ec37786ed1bda05e423f80bb01be350c043804b013b47bc04e447f8dc6163472784a31c8e150c67541799bda390472784a31c22017c23c817901d602ea0bcce4f0946384402f81031a0e1cdc42987cd02f21cf41e3847f083210ec0af8e4482f31ce442188110e6a21943a88ded094638dc2a1857d0b2605e2316c2c10206341c0798dc91c82019423c86ed0dc637b407582630c5a03642d08e470a861cba23cc47905620abc70e4479a3aa38da131c4b323c212d424a91bb0176098c23c88d706061c1c9288dd31bb635b623a840e9ad3150c7384707892a12cc8f080bb0e6a21943c087510e66218c3ef84b5018a0b04174827f0e0e0d3c6fb8e7f1cee3a0c5f2c43d2595235e24a84b323c202ec39b88530eee235c6e18dd90406384c11e48d7892a12cc8f080bb0e6e214c3bb873510ca1e043a884b323c212d406282c105d209fc383834f1c3a39dc74182030bca08f2383c2690022080c0c58e230a8638aa23cc4b502061bbc1db9269020611e4081834f02ba161c951447982ba3442131c7391086204439a88650ea2125471b8e411b9238fc7238ded0a8616542bd84f702f348bc7224103a2ea11e40bc810305921b941cd86ef073e0c741dd4179a3d211e48ba81030dca0b241cf830307360e8438391db0dc61b940448103034603dc8cb81a522ee05e4131927903be3822131cd9103aa36d20bdc4b508e505e60bc817b22cd05e6073847922ea040c37282c9073e0cb418e92971ada1b940bc810308f20e7c035927a82f31b9423c8103073605e49288eb11b920a9c13382631b962f946b482e311ad2f966df8d8d0dda1b9425a84b31bbe16845f28dd89adb11e48ba81030dca0b241cf831d07361bbc8f483bb0dc61b940448103034603dc0189197034a11e4164839f065a0c0c1cd83a1252e019c02d87071ada031424a8083233602ec7138d90a3d311e48ba81030dca0b241cf831d02f2373a8d6d287255a0ec419c5175a46611e40bc81030d2e1a2c37282bf07360e7c1d89249067145ae02d8e27017543fe24a849f237a39da713c05b0e6e214c3a38e270289396e2818bc29b7709fc16b4bef97de36ea718ce551c6218bc72d447988f248ca186d0ff061a38c2383c6ef0dda1b8c37287069d6305e491b4e218106485a6b6cd9924f237b2674c4891a7111e623c916697df18bc6cc447f9c9e17ac708447982f2040c37786ed0dc61b9416080e708f2374c044919703460094085847f02f249346e9923b00b6125425784b5096639e473f8e77078e3ac223ccd6d02f2040c7428ce917de11cc23c91f514752fbe0bc810300ce46f48e0913f1bb20b940cf4479858235b432e85dd08f2039c0bc810300b61a5c345847300d247d494c913f1a8e103c19e91771b86378c15a825717dd33a62058499087e11cc6748e209d0b0224043808d1c5b34e42448dda9c4305e46a3929700ce039c081805b238244fc172819f1bbe45d46df4d6d9ada05e425a8d470966125406880cb01ce0b04081805b0dc61b947168dd901060ac48bb81a3017636a407b873710a61d1c0a292230616))) (q (ReplayFast.packedGroup 6 0x58c34586d30f2603cc025808924211b4e37786ed0396465c0e6925122ee022437786ed0dc61b9445481cb034203dc3698e231c0236b46bf8d4f061606b450a46d38f0202145f7849701761cdc4298747028a0c2c708862f1c5d11ce39d874b0176051407c80eb1ac909b6160817922ee1a5c345833d08fe494404486ef0dda1b8c372826d0a820f8613e80310342072c92c81630f6909b6160817922ee1a5c345833d08fe03cc031878102ee494437786930dd61a5423c87510106084c36983b705d2103c1509239009605bc03d846304da11841f08d4708e6447424a80f710ee1f240a2874910861ce405d84750e5d1f261858e1a8da711fc341868b02d21f2436983468f9311fc0b4816322ee1e041d087c91c4648a4700872f1b5a35fc750830b01f2165c96281448f9311fc07980890f92012c908487781061e046ca8d911b7236a410180eb04a217941d247c985821d4492886ef0dd60a843e4826508ea4a8a3e4c6e308ea2c823dacd6d1cd51e4e8a383468f03017402f8d948ea345dc7208e111bda489c6cc808500be0c2c24b80eb01761cdc42987470eee051402f80f700221e9c11e80d5237d11fe928917702061b8c6818d1b19ee0c2c23a8bc68313021402f81030dca0b0423f849701761cdc4298777031208f40fe820304fa341a0c4c2c10206177432e84b31a4a179468b41798312376c0bc9297246e2a2c6ec83c7093e0b2c6e98dc9056246ec6f1843d1b7e01840e980eb01761ccc39b886310a61f7c3e684190bba197425a92cb1bbd1cd60a8811a8e0f0304062858c84db1b8c29b8582831348cc8b3818902f20af40338103096a2a2c32e85dd04da344473c8df721fe15f473b8e8301e601841e3843d08321f2443187df097e165c2428e7d0f2639d2136c17903122a2c94b91bb0dc607641368e410e5e3a4475282b100c2126421e8eb284db07640bc82bd031212d432e85dd15164a5c8dd826901e6125c38382e904fe1ed4158834f10ee09b40758dfd1c1a0f1c21e84190f9621941008781251509b61a782b104fe125c0ec80bb0e6a21943a8878104d921de54584b50dca017403088771b5207ac8e047b5892e4a5c0338ded1c9638fc075843d00c20f1c20c87c910c61f7c25f8597090a391471d8793809e118c03d470782f22a2c24b929723760af40c484b50cba17740ec82690dde1a0c34986eb07420edc17185d50e020d3c3c987070f6a22a607580e11a791ed607986ef0dda2502383c2b103b202ec38387371bfa383442983c7087a49ba3c9c6e5115224f410d88d48e0f0ac407981d900ce02ec39987350e6e1ce4431886510a6210c3b187510f021f343da91110f260c0c930801f005a01ec8e0843103ee1064707470195164a5c6f687011c9638fc075843d00c20f1c20c87c910c61f7c25f859702d23912134c1031a0e11fc68b8d250562125c03083c704c710f48f34189831224ec73c418982f24a5c0c48ea304c639020c4d16723ae05e415e9297237628ec0798a8b12722af448b826905d209fc0c4870701d637ca383c0bb0e6a21943c087510e66218c3ef8e710a862e846f68e3f17ca392a0c4c2bd01e60ba413f9297122e24e48eb870701761cd443287510f0206225d0c34f251600440c54189a3ae4a5c0c48e47069e09b6945826d002211d40c54189a3ae4a5c2a1840f06460624951834f23b909a694b8917157a2a2c49c870704d1245e15891df122e391a55ec2bd092a127c6b84707a52e03ac6f687071c1124e637685a10dca018471f8e971bfa0d3c2ca8938951712cc8de426981e6475c94b91bb05c61a4c34186eb0baa02ec39c88430f6a1cdc42987cd0e6a21943c087510e66218c3ef86ed0b424a5c37186e51742150c1348a8b259a2af25d0c2bd252e019c7238eaf069e444495885dd0bfe3a5c21e841884d31b8c372854317420d3c100826904362fb25d0c6e31bda392c2ca92cb0c3e32b251dc1031a0e0d3c5d0494193d647c249dcdf71cfe245e2a191ca82f305e491948d78e7202ea408c15d06790a1624b92148457125c05d80ed01d637ba0bcc1790456374c6ed8285246e150467442859b860ad402f8ddb010a073406a80d3018e1b9432e8de30bba125c408854104fa34e40fe8251050920466ed849701a6035432e85dd010a370c0e6881101d636fa408cdc904060ad402f810319f602ec39b8dcf10a61ddc0ae823d06163632142c0e1074908ae11581031a221bb4371828519d6397a142c28511ad1cf602591fe850b08ac0bc893b081604f40f58bdd1bee4b248d7422ba2ce24ec04081790d2e1a2c1158e231d4a017c15a8285067a36b41858251150d0a1620581cd01aa03340f58e010e5e3a8c51d80bb0e66218c3ef92cb086211249368e88845705e406980c702061bbc37686e30d2e1a2c3728811067a08ac2a0827905c6103c14281c7122e1cf46818ceb1c35245e207891702fa2852142c54301a6035432e85dd010207344a08d55050a375c7158eaf04a2017415a80e1238508ae34b868b10220cf40bc8081039a0304063810308f22e8c5d38beb069e35046ca8d031bd20174080804b092e03ac05d873510ca1d4411581849a83040c37686e3122e0c2c67b8d9f19d705a49384beb8182033408186ed0dc6341c025858300f62eee29b85a4974f2acc1a7891712820c2c6a04ba39022) (q (ReplayFast.packedGroup 6 0x31c0c4819f03da02140d1822b01764baa115c6e502f20afc1d8839b0dde1bb44f5873c8177035490287810dde1bb40e380eb02c648946b087430e92218c42187630e724abc0fb91c90175068e37786ed0dc637246f68e470a8605a40b1859f1c8a07149608593146906260818d031a0e0abc31781891a51067e0bc86e5057e0ec41cd81ed01aa4a9c90287810dc636546c68d91079636d41c284a10346067c65d41a382f24a9c37282bf07620e6c0f68d8d070a338c6c882cf06e61bbc37686e30db615040e38d350352286c2469108833f02146cc8bef055e19742ee80eb22fe08f20bcc1a31cd605e40cf81a30d2e1a2c8bb833724a21bbc1da8d6d1cbd068e0cf817902ee040c16a9297061a068c9268d111cf237dc728805d03a2058c04280e91aea03e40b48e7d0456079c73f840f08ed08ae0bc8177249a37dc0cf8e511cf2074402e9297061a0a148cb41a38dde067c1dc817922ee040c37681a31a3639547008dad02c603a41d181691d4208ac0f38ea30b3e13e42c98c0e84573a848bb8dad1afe03e402e8e012452465c0d281f70ece214c3a3814709f249cc75141a3833e0b5494b830d0dde0ee40bc831102c605a4136805d03ba068c06981e7081e08ac6b28e051c1203e427c847884571bb42cf81dd079203a41d1822a881f1284972422b80ba021404486e30dca08ac0d081a523310f2672b8e5909f2164c64e422b80ba019c01880f704860c0c1158144834705e40cf9297061a09b40ee805d01121b8c37281a301ee125c1e4840f08f3051c115c74910861ce4115440f9c0a13e49398e08879305e48cb81a5033e1bbc1dc9297061a0c4413681dd00ba02141e480e9074646621e4c1790dde1bb48cb81cb01de1b8c3728089034603dc0188085033e4a5c18691771cae0f24718925324e639621e4c06705962a2c06c82431ca612d418187a901d6485a136c085033e4a5c18686ef077205e48bb8d911b360e8c1e4826d093e35745458da887934a5c030894f1b522a2c5f74311810a45dc0818d09241233dc67f805d03ba0e8c1888cf301f20f240f38d21094202ec399873710c6214c3b1874703f605140a383030ae6103a1e4c10322ee33dc02e80850dc6465c0d281f70ed2210c39c80bb092a12842c68d208623040c6838d090dde1bac91c8cef053e0a0c58542d5833e05e48bb817702061e04188924d1a2239e470e8df71ca207440b1808501d20aa46ba80f902d239f41e4919703ce39fc16a847789f247121e4ce7d1bee387415481d10f020a160d280e9010a0a142cb919f0e650c460bc91770f02067c08183111a36388c72a92291c0236b40b1830b01d20e8c6bf826902d21d0c75088630ec6165c0fd431182f2067c8bb86970d160cf437783b91ab2103a115c085045509b68bb8d911b36074c07483a301761ccc431876303f607dc6d88593034a36d40f3919684d303e40a2419f84da05e40cf8e791cbe05dc92681031a221cec03380f302c635d407c81691cfa01ec2188df703a201742be84970b2e09a4930803122ce1e9c54580d503ce39dc73f8503245909a602e8303028a1d0c4318d56833f09b415e929700ce05e48bb86ef0d2e1a2c3758311076e0cdc0cf925124c209241508269003e00c42ee923901e201ec3d3816f086203540e681e708c239ac928840f0112021423b83c900ba37cc7338e7101d6474a1e4d177011236446da8da901d64b2c030918c862305e413680670622498401887a724a209a400f80c102d2058c01a91670dda1a5434184ed00ce01ec34986eb151611942ea840684d309b494b81790206346c68382690c5e34a2188c26d252e05e48bb83030622058c1e492291c8236b46bf82b100ba03e40a2874910861ce48bb8dad00ba4a5c720808324521cbc3b980ba88e7173c64a43c98dd6198418881790e7609b403380f302d21bb42d28085057a0cfc0cf827f02c61a0c34a84ed00f610c4181917702ee1b8c34986eb1516125c23285831a8e13d423f85d508f2035432e83c90bba0174239870110261e1c100826a89eb1b8c0bc9177062209b40b4858306864a5c15891df1b32392c7228e470e02164c27c8ab50c2e326a23fc6e30dda16948bb86951516160c24b8085057a1a0c27686930dd6175423c80d50cba17741e4805d080e0ef423f88530e6e203c05d80eb1c0a382427c859108ea15ea23fc05d0f9a1d1c20c814501f235ea1e4cd9101d60f2223cc0890dc61b940d183e18066101a1e4c6e30dda16942c18d911b6236d46d4859300c213dc8874311860609b494b817922ee040c68d8cff19ee341c04281d300ba0ac41348d29094618bc19f819f04fe1954420884710a61ee43a3878924d509a60818cff03a6021415e929700ce022437186e5151609a42ee865d048a035401881a28613040c686426d82f209b473c81031a22022437786ed0dc61b941848541057609f401881a10396058c72f4309810a37dc0bb924d03a238748bb878124a211e471b862b0c6215f424b80bb0e6e214c3a38e5f03a2040c6888ce50db6058c0b48d751cfa03e40a2814706120c4427a910284db05e48bb86970d160cf423f925101121bbc37686e30dca09b42a082bb07c109b60bc91770d2e1a2c19e826d07921bbc36983b70ea11cee026873a8ea31ed4928473b81121bbc37686e30dca496a369c47f02d2) (ReplayFast.packedGroup 6 0x165c0fc486fa23e005a436d21310cd21ae1e7912290d30f3c2004865806a100a431c6ab0df9216e37c866890a7164c27c81f924ee051a428c2a90bc6213e89782369097140c0a64849870e4672423c4d9025521161e781a2908717740d1483da43a01c241bc4b3079e10a2419c7010f3120c61df8418905f012c8d5482b859a0a7625980d885330a7437c8298904f0b341ce48218a12207e3c0867e8e57025c395921d00d90f5637487a907510f4e1ea83d30d3d206e0368819a3121b4a409c3130f461e623c7c2a7050208043c7826a8edf08943b78782901f13141f484da86771b543bc911f0da50cce19986910675202611d91e308311ffe033916a870b016c1c243a580be0e923fec05f23851c4624f87108e1f018438747fb83a246da04ec05f01391fe6041928a8fe7126c96547298ae21ca23f4c2ab25a91f7604292188fb7021495f47d98942476239fc0fb0e7d1f5603f928e84d3074413447cd83a24ada3e4c1d123a1189e24c86268b0f0abc8fe41038206161a3e3c455224901c602d807080db016c036407380b601ca037c05b00dd01d602d80748c6f1b7431b46398dba18e231ac6dd0c6918ce36e86328a8f1b7c2a341858102061211ac05f046909ae041826a830f02040c3418b8102062a20dc061083510660308418812f01fc04b441780c2105a20fc061083d1076030841c8473017c11c423d80be08f211bc05f046d08ee02f823a829b01740a6414780ba051a0a4c05d0291052e02e814a828b01740a243018d520c02270c6a709c1137e35384de89bb1a9c26e426f810609ba23dc08508f51b2e35186ca86a71b841a9454b8dbe152a2a4c6df0a910d5e370835686ab1b841aa46cf8d461b3a26dc6a709b5174635285d08f8b216c42747c390b61fe23dcc85b103d1c2643587088eb721ac3ad46ff90a61bfa3dbc853105d1ed642987fc8edf214c3b7474190a61d021c3c863070d1b6e43186da8f63218c41e47a98f8a1f0a3d0c7c50f611e4e3e287a08ec31f143b0478b903620623c3c81b10111e0640d87fa8ef7206c3f9477790361f723b9c81b0fa91d7e40d875e879b21241e64771909220da3b6c84910551da642487da8ea32124410470190ea1c023a7c87510651d2643a88268e8f1ee442347438f721fa239ec81310891cee40988308e73204c3b8473790861ffa399c8430ed11bae43286ea8e5f21943b646e990e61ba238fc8710dd11c2643486e88e0b21bc374470390da1ba233fc8510cfd1c06425867e879b1f1c1e640178e12005a37fc705002d1bae38180168db71bfc00b43cb81c6016c1e546d7869e076415883828dab017c74346d3820201748d443c9839e0f2234bc06724c11a0e36f92888c63022c89c462d811644ea051c0870145175635685d48487019c121447d811a11f2240c08d0901092e033824a848f019c123424580ce0912124c067049109f6045827c84eb022c13a4277811609da13cc08b04f109ee045827a86bf1b941af44ed8d5e13b22adc6e30ab51576371855c8abf1b8c2af45598dc61562214c0690851055603281548137021c04d40a1810e02822edc6ad0bb5175e35685d68bb31ab42ec44f38d5e13ca277c6af09dd13ae35784ea89e31abc278407b80c601ea2cfc6ab0da915f635586d686cb1b941b243618dca0d821aec6e506b90676044819c833702240cd41a1811206822b0c6e30ac110ae034842a885b01a4216404588de01122a0c6bf228d13d61eb9116891b040c690447f8206346a23cc1031a2d11de0818d08885f040c681440f820633da1e5d29300d90f2604080fb034e06121c2c59708aa3a6a188c8490f150c3638f88530f224b52184c0e52405070e1b6829a8383070c37d81c085ab0b540d481a71ec50b567c581ab1f9d0a1612682d684db076402f830b251908ae1d182d8813f021c13f809e834701a4217419fa38e1eca0bdc8130f6d02ee950877a813b0ad40ec834f22f20e243bb88530f6501160bc86970d1601148bb91ac808b05e43728045072e4aec9288179008a49546e7804502f2027492a86e5072e38d417186e325460994590409d82f20afc372839f03da49546b4404582f20afc34b868b0dca011419c81e907364aec0d1868b0d2e011419c809d02f61bbc37681c702ae02ea04ec68b0d2e0ce4079808700961bbc376809c82f705e43458697008a0ce40f4819f23ea05ec8b3419f99d21bbc3768179038e068c37282bf0d161a5c022833903d20e6c371822b033e09b4704419f8dde1bb40e386e3033e09b62a1888d02ae35820cfce47033e3552115c22b25d5099e3dc87d8845705e45f481a30d161a5c022833903d245a411581790d161a5c022833903d20afc8b481a301e6036437786ed038e021437186e51c6a459c25988a923c2055c6b08a1704ce466a115c2bf01e62fa404285431c56391c6aa805f055e06a406f919a83470114184419f83520b8c441887c817735845294045860649440cf81790dca0afc1d8839b03da4a9c9028781010a1bbc37680bb0a8245f40e3827f008a058c9128d610e8e214c3a98ce9010a040423a8186808b040c67d8cff0b0e33bc08080450352037c04b81870e4e0626431874e817705e437282bf07620e6c0f680c7254e48140c480bb03460abc1338dc30c5a38aa0d1c22b156502ee3728179057e0ec41cd92a7240a))))) (q (q (q (ReplayFast.packedGroup 6 0x1bec06480c7073e0ee24bcc6e10d4624b488886b70aca158c4bc86471ae10ece127824d1e0d0d4e1a289e5120a3fa41a983b3068a27944828f751f6a465c7d78ffe86a737141a289e5120a3db469b835311423ed67c2826513b93e160458fb51f0a06a40d58fc69f0b3ed4043808b1eae069c7c24d37811a022437e868722fa157c7f48d371fff240410c88b49fd321fc10c887a9a6f021c044817d1a6e357c0d68dbc9edb0324063808d073e05e21a9d1971f5e058c01680c90486021c04483531102229c48f817d1fd10d4e8cb8faf1eda0d4a7bac087011602240be80951eea0a047b94f6d811a022c044821b10f622d4460817d1ed90d4e0b191971f5e0474046808b06a60ec4324899d1ffe26f21a9c3b906e6021c044835304ca225c46091111fd302547b8824f1d710d4e17983530f5e1d7c3248893133a022c044817d1fd206ca888d111112d375e351851f0e3e1c0c3bd8dd6920b0dbc043808922ea07040e3811d026a159c47d92470f261b84351919c91f71b84351890511f62404323916ea33b191c374519b88ea151a84cc4c509b9419e26e84c5123d3ebe04680890aca3eba7ffc26508ea42647ff830b20cd466626e902b8602409e3c987f49fd30a2c8134faf899a157a7b6c26508ea40aa436c86d06163ebc7f481ad1ed93716063802b02a921b60438089202a3ecc0d68f7086af1b84045808906ae3714436513b8c960a7a80bc7050ea217427dac087011602247b99017035a3ed26a1c49f1a85367e6cf8634a22305f44d150198dc21c22486c8cf0c8224327e5c6e122213e1e04380891ef33de489d8fcb03563e1a7bccf7920313ee63c98fb8a32f00ac00d813aa31b1e841aa51878c8224b28bfc2ef0f3945f6015801b0d5e04ea4bcc9790a3e26ba8bcc91b0a3e249a8bac087011215ac0e3516f8a3e13148b5cde90e0545a671884da9f7321843654f799f7206b47bc513b834e06a47ae4f8d83563e3289cc2c304120912897d1890289449655483eb1531445e33686790a11444e354828d0e114446320826510ce484c1a9420f841e084434f510f81060a9c92750ff82023a1a81ac25f20f53fbe15a81e123d53fb60788293240d3f3e0f2835b03353e2e259842c9d670aec13b4eb19f42010c7ee4eaf891212147af4ea78d463a9692e90fc9a23344420b4d3d893210fc69e841c8f1f18bc3c74ea38e8e1e22750c1d70202061274dc2bf07293a5e3c5871e908f012442346558c5e1952748c08b058a0362746c0f902023d42744c6eb0e393a1e02e91c49d0b075c0c292ab028d0a0e141820325013a0e1008287250139fe25385e1083139f606b80c5048a007c03d4e7983c604440aa4e518956394273bc1e506b60b141ca462d86b618b273ac38b05ee0d72738c5390db139ae261851109b9399e2b486fc9cb715a42754e598216066a72bc2c50739395626684ea9ca714ac7174e5187ae10a2727c7610365392e32486689c8b192437e4e3f8d5610261b8864b0df90ffe1ff8021081138ee34986fc9c6f451c71ac68d0ba938c63bd871e9c5f159426684ec9c5b18f46ba4e2b8fda20742e8867909b5389e26684f09c47190431bc8670e9e18da70ec51f0d99384e1fb84f29c231c143b886389c1f1a642ea4e0d8f5a45049234e098ae2156a702c5151bde1372700c5671bed37f63af871e9bef064c2ad45d387ee174a6f9c2eb060137be3bd8ded90be1b326f4c7ef09b9378e162839a9bbf215c3664dd790b2137433786cc9ba716ec2dc80369b9f13342ac4dcb85ba4a426dfc3690df936e693383a89b6b216487e4db18a5a16726d6c13509d936a609281b29b4714546b84d9f8ee21c126cdc167038936563ae876110b21ba433586cc9b23219c177921306ad363692e86c89aff0b8c3324d7b85de0d5a6bac0850106355a6b8d25d0d9935b66ac875c9ad3020403f8d6583e606c26b0c6831abb20146acc8590d99355e2d586389aab13142a54d4f80be1f448f2918123d6003411b494f879e1174891409783ee253c04b4d4980a646aa6a3cd4903ae351a6a4cd491fda077c81a4d4983ba07640f08fee9a8f076c0ec900c9a870f1c2228d41883234f675380709a73017428187d92242053269ac04300ba037c694826923721c9a694c1ad012d0e0e15583a30705349602080e504be11440384d21a49e05ec1c14d1b8ad6072a68bc04108721064688cea700dd04a602381289a1b078c088819a9a1314dc2d14d07812e253c0fc4d0383ba0c2c0a2465f80a6481a087c65f0df90436019810d021e068c2fdc5f50bf61a7a67fc6f90cc133ee12786d499ef0a5437e43db8ada1bf21ecc3db07b21a7a679d187046d09b6185826d231e08d2677c3d3080133ae0ff8229230e08d2094c219025133a624d838699cb01940f480d899c70ec41744cad87661bf2607c45500de2fbe3928bed8e8612fa5f5c051240d2fa68dc919c97cb07a415f83b1063e0e52559c39b073a0dac5594bdd85820ba25d3c2b323d52e8e29f818a974300648d54b0b80a246aa55ec39d15670bdc8954a3b86e2192c1504a3583da245a50dc3bf082d285e084815493d71774214494fa4021d924a0c03b03520f2a49ec237002a106249dc4b1034524e615485e30ca5245e166911291ab487c0fc48a9879e220e258912290ef0bbc1a948758e0a21ce3b4849290e3) (ReplayFast.packedGroup 6 0x1dcc42f5111856a339a305c443206643ca303c60b0d1a181a87fc1d11e9d425e85a84452179406e273853c974302fc5d04f7b9ef6406c0d58f889ef706b40d38f7aa12b46e40a24ee186d60e6a764c0d1005211f2763c1d721fd3aee75d8ec91d6a06a47634ebba12a3aec0d58ee0a12b06b40d38eb8a0d33fc478f4ffd80d2018c767843d1d99350600a80071a8126b6034806500c63b7c21e8ed8924722dc4d689231ff9419e1748668915b22b48198960915b259429d88aca09704740b5504586d640b27ffc36d05c60eea7f8c43f089642d268bc6c10682167a4b0c06900c6255e4ab90eb08ae3cfa4abc43f087a3d3248cc64d0df922b681988ac9167130c26d48ad916601a403380631e924234873843f208a01a403188ac916701a40318919116e22cc28b88ad88d622b248cd15300d2018c235895700d2018c014801912323ffc21d8455088e100c799491980d2018c3e389190462258435f8fe892b70efc68b495780d2018c235904b00d2019c4ad85972082019c032895709f63fc2825c06900ce018c21d84551df9411612b90f29fff24642a08ffe9247248c4d68231116d40f6034806500c63d2476e84fb1e7d40ce06880cd0b1540be11e918f02993c661268f18a05b159c0c981c4a0531bf42b684009ee7019c03190291ee63bd2814c06700c640a4775c2511dd540a612b825f207940862b386fc9fff08c44b04ffd80d2019c30c8411210d3fae32685da9fd301a40338fcb8b6e18226c2c7210f9e10fc6c284168707074c1c14fc985520e92387c70f046d3f1e13e82771f6f0bdc7dac36906bd3e561df8435082d3e1e0ff8f77856e08da41ec83d0fc53dd625984289ee7412c12990429edb0b249064f07818a030c32e4e9787a2120a2aac555073139d62a1818a9a6f078415c838899e701740ef924e97d7155c89949af855e08f24d5c0550806101c273846a929704540aa494181de01ea3c4c26b0f121d1c3294933895e0f7c23e492d8e0a1dc431949278ee2201a48fc3671ce9200640081b0923b1b941b386fc92371acc364490d8b56174247dc66f0ce24662479c56b0b4123b637c86f7038e2fac0e248d38b6e17621f9c3f307f600da1f0c01d07c122862968e2e9137419483a862f20f9222e118907a90ff34dc04843578a6615f2132ccf300e1072624290708123252c43f809111e60ecc450835303920d4c4d58563011a02241ab409190fe0ecc048835311da226c04a888b04ca275a445c08701163e5243fc353012221fc476808b111623144eb8265212e0944832487f9332234c43f48e9839e2502469c36f06a60324063839f076d233e35f859e90ff0d4c06580c7011221fc2c288cf206626ac0be88a0919f26ac2b989ba912f0f1c8d0488b81922226016824290ff0d4c2cf80cb018e0234044868f0b16158243ece970b310d5e2af868f051314e42be4091812224ca0e4c17d010e022404a8f76812307240488353051222844ee82650c820bcc043808b06ae3e540d4904485130ecc493828910f90e0633f877b09b50a261d9808d01163ebc4cd89af04ca11d484a40918392021c044809105120e041b7887e8703072404882891f5e223435186e10702219c8a488971116220623a90f88703190444b42898702163c43e8288851b0fbc26d428986a60e0435b86a30dc2021c04588890a3e1b3442b8709051a0a247ca487d85e61a8c370808701120dbc0e381c10ace047447d83010f2646721c0c58f0d461b840438089230e22041b7838122f2246c38f877b038e07042b3811d20cd0e061b789048123072435186e110fa02448c3891b10ce3ebc8a4891f02fa1a0c48e40919b8a0d4c0e486b70d461b84046808700fa022c04486470e12215c3668519131e0bcc1328fcb20523ff47ca909507020dfc048849721fd21f60e486a30dc20d4c28f887d119e1adc36688570e12190432289bc919f147c35191870e12215c36686b5123921f628f887d0ef613540d286e1010e00ac00d88cf024a04ec26e866f0d9a3d6c8898856919f147c35186e1119e234c045892d04ca425c30b892b11cb192446ec5b70ba9234e87e8857121a1c22467c51f0d461b84467870910ae43f445348cf8c82230243ec6a30dc2217c38f90fd230d07261a988d303922374472887d010e00ac00d8089119e04ec0928fc91f6e06a47ad48e58d6e0dbc1d988e50a3e1b3442b87ed1e0d072646983531b8a0324043802d01123ebc470824311d207244698dc50192031c044817d1fd6408c185839f205d23a67d788e105e61a8c37080890ada21f40be88e91fd6408c374830b2319072643e836f03910d4e1a98d3711e53c26180879310c21b32783c0870112071c0e08567023a426447048e98c7e23a2436cf851f0e0d3c4364eed8a5213aa69bc36d010e022c171913a92f30bb4180435386a6252a482c087011221fe2b681c9826a07221d9c36f22e90d4e1a289e51b8a021c0458089120a0d4c1d9887b1f0a465c7d788b502fa02547b943b3819200b4121808b043225e443f83b31dee097483443b3810e022c12783b31da23af41d88f091dda0c2c0d4888090ff058c7c2887e92f3022c044902104a240b21a9c3531b8a0d144f28905019200b412182651a6e0ec437086a3125a225c4bc886d023a191c04a8e4f9c9e1ba2436c087011221b47c34d3786a6)) (q (ReplayFast.packedGroup 6 0x23f247cc6f70c76242c32489071aea20e43bb808500fe124c1f588f707de23e41f1883510b21334275850f0a5e243c8db88fc9e7b020404283e307de23e429484eb098213342a588fe9e670af41244d419a8208e250bc69b0c111c3e50b817485b33504387409f8fc60ab48f584bf03e2027c16c4589896a07b42c449af840626ba22dc45b1f1a407a78fc56909d93c5635c86b519b93bbe77791308f8f3bbc3e38f4a9ddf10fc8be472b80761caa2aac1190aa9245e03180ef122d3b4e22a8597097d20be077882e9d9b13342ad4ecb8d3e0f4c6fdc5bf006d37b61cf839d1b770d9c8954631841218c2395c0dd0e55282625689f98aae16224f4c9e9141227e410f89fc9413086410d8a0893d3279c4f8822113d132b632582e8881315ac2044ba1857a09124d8c0810202075c8d049ad8c8617424c3c2ed2205103e2f58f7685070a0c21f840f1359260e38d806c92c3131426d477390ae13143b9492383fe425a368c4891e8d103e368840f086200a400c913b0506034406684bb130e140c2c58960916f155c0ce4439860639da207c40f0871025e0d680df012d1e061d8839c8ee71fb426d46d1a2ea0a0a22dc1ad034e3dfa207c43f05050f960ef83098a06051a14bc1df02890a0e22d840f00d2019c368904f20820a0c824830907ca0a5c12780bf003246ac0348dfb00c611e4656856b097622da1f2c0bf0032481a184c06900ca3fcc07c8067208200f42188059005200647c4807f01ba0c2411481ff0e3a1bac8c183e50256416c26a8400861301a47c480dd00ca3fcc0339041007a06947bd830920aa07748964309804a03340cd8349019e02fc03483b11f9e411c95e806700d2410410182af01ba4a043c1921d00da095c82f4283881e01a403286d11fe603e4033904108b60334012830905521c6c3bf91b91a0641543b981a50f023e247bd8fcf0336411c1a482828f03103c22d86d100d21dcc0d2806720820c2439187950552094c07280bf003236ec04d477380d201947f980f900ce4104184871d230600f4218812b09aa40f41f4905a8da312ec22d845708961b4420780e3007a10c4034802900321dcc07c81d103f21d9c3a0812b09aa100486d477380d2019480746d1881e069422d8457035a01a45d08fa48973130c35a85090f0237b222dc06300d2019476c840f08b63bc40e880f9028e471c3b380eb097607e40d281ad1d82018c03480651db2074407c81470e961e5405f8019013609fc25c86d11e1912e6075806300d2019476c81d101f2051c8e387670e8a47e40338efd019a009404182af04063a1c94084b9069207e40cd81a71dcd1b4605f8019013609fc033806900c63bf41498f15049a0aa407482d688b7018c034845b0f8e3cf223fce2f0801116e22d852d086200a400c84010871116e03180691e3e019476c847f1e7a3bc4218802900321dcc2ca845b0da214cc1a18439080a3fa4491445b80c601a40328ed908fe3bc43b985950a0a26c422d83e30871116e22d8621116d1dce034806301a203342c58f3e88b71b243b9845a88ff13e428b851b115a26c221cc06900c610e479984491e8110e621e84331e71103e21c847f00d2018c207918d1e3d103e21c919f00d2018c20781671d99103e23f84391d96467a081c57101a20334032806300520094371840f23da1e9c281810313053b2e7698063086e3b2a769c06302ce3b3a765c1671d95235646a806c88733bbc22884391fbe3b4c0348fe29fbf11fc0348ff09ddf10e423f919f00d242d40b38fde99ef19244694439888a10e423f919f00d23fc40b38fe088ff467c23f843f086200a400c840109ce3ff2656c0cf017e32b467b82e888ff11fc034806322f111fe23f8ed382ce467a23fc47f230e46ec0318571087e3bbc2ca85a100c601948d68ed2a30f018c03491871e3d46ee218919f005200642728400a36f1ad4366519f88fe15c403485a322ea467a8adc6cb22b60c028d7c0e504a60aa41c38e870e3600140365175887e10ec8ba519fa2fa467a8d6c503130d467e034806500c63bc479e85971db213e44c3517580d2018c8988f4a88ff467c21f847e9e3b080c1d2460b855e3a0a23fd1750c1611fc8cf845500d210c42258f1d21b146a615791f699d7093c675519f88fe182c8ba843100d2018c8cf8f3d088e3c74799519f80c610c421d84331e6a3c7678e85a4a33b488411b5199872a3caa84bc24d1f913ee67dc89789e3b00a400c84e9080111fe8ba860b212e46640b3852d0866018c78e843120790116022847ea333425c8cc9174a12f112c3059175086201a40b3852d207a425a8c3c069087e115c860503d80520064200501b91aa08a2305d175230e182c81e88ad00c6406c0b3918d9e4e10dc78e501b8862406a81ec8ad086201a40b3901b1fe1182e8c3903d088a182a81ec4bb01a203344c3858b2079461e8ce9175231a461c03481671fe146768ba918d233301a403181671e3d463603480632332463479e5199a30e01a48c6844b21b1461e25d88ad1362461c8ba51978ce20c028c6c4bb115a46344d85187a30e463628d8986a30f10c401480190802139c03480631e7a45f622a845721d145d6034806322ea45e676684571fc545d621f8ffca27714b420051138aae3a5a102c207040a1c0278cc7cf23ca447c8f5800b028d3c0e78c8f028ee7) (q (ReplayFast.packedGroup 6 0x49bc524526b8c7e1b74353836924d649bc60f526b8c7e1b74353836903e649c437481250f521d8485a81b502ee023c1b0829f06e649aa938c6dd0d4e2e547f7926f8e3e0fbc3bb92529b731b745168e050a3e36e431f92549b731b746dc8dd796aa04946eb4db986d236e48b5d16b24db0b3c14d4db983e6147c353836908de36e42a88dbf0d120d741b986dd0d4e18fc37486690f5249ae16783aa9b730d84895837305ee36e45a19269925a49963278660a4ab1a9c38f87091ae21dec42b866f0d9e136c2e78a4a9baf18fc6eb52538926493604782a0945b4744516521188fa48262578660a3a317544998660a2d7049428f88fb22d53f5604683f30bb53f0e7e18fd503523daa8ddc5631b7d45ae28f81f32421403e26981990ab537a63cf87930ef61ba433a84de97232e4c7778b90945b09842378a2d18fa44b46424a3d8d5235c2516d2650d52098470283690dca11bc51688630ac628f428785411bd244b46548511199d37a66f48eef194214446604eef8c7e3bba6f4ccbf0a22327a51ec261147a44b48e84a3d99ae098452586dd0d52049431f8de8945b499435482611c0a11bc516912d147a337c28792551c3b158c2ce4a3da25a294c0928cdf11f61b3442b879b20824932516d2651c0a11bc51e856324ea46ec36e86a91c3a04945248a2d0c7e403a70ec6dd0d523874651863f098645aa51ed1bb0d52098451e92552412330a8ddccd5194246ec5234a3d84c228f409292531c3b1b743549268947b28f431f8e1ca4d323ec31f8d70a4cf0fbc459526588de098489886a7173a40f45cb52618c7e18da92ec3d724b712ac23e52598c7e384292ac51f0a2a326481e8c94a4a7481466f524d8fda1aa426e84db024a49241f78a46a4931b7431f8708a48b1194027846a9c0b159c0c98e04957b067455e52438a2a28aa920c6ad1b7d48f61a3816a925b1b742d5863d125948ee28c8c8ea473023426884eb09da0f440988036a46f1abc6dfc6e51b7d48ce06a839ca45b0f44916522f906a1ee4486522d8a6613aa914c6a30d4a2e52913c3751b7148961418964a44705f46bd4e758d6a39d290cc031006609f406b8482a3e3034c06a91f0a42b07941cd51fd805247f2908d2950d99483628a8c949aaf18f46ab52098a22328a902c6a9207a3362901c1771aa947fe30e8ad8a3fb034424151f78dc245fe354917e90471dec41151f587be0f442ec4211842217528f8c27d006a120a8f7c5150a4230e28f4c515193120ce176883312f1479e0f181110339478e366904790ae1e6c3f69046a3c3409c26e51df87c617626b6cd6d216937a670887030cf237a28eec3732231387636e86a9207a1c247088a4910ae19b470e51db8e121c0c42b9141232e1b2a8ecc5b723a938c671884dea3af0e4c19b51d58d7e180a8e9c53b08c9474656c821f19ad3bbe2d78e10985714642918c2a8f8f3bbc3e3514b898a35548a584daa3970eb493386caa377130c8dd51c9895e19928e2c51f09c11c3e387817285c30b8415151c38d6a2dea8dfc1251cd546f60678036a37704946ac4e058ab61a1c3718dbe9ab31ad470247bf8d6a14646ac87bea35b1fd43c989789b7336e487e519f8dd238443c9867b0601461e8a08300a2fb1a8c3538b6a9c231b747085179867e0cca8bac8570d9144ee0b7846302d544c65b38b69225b1a9481e50b583e606ba84bc4c3130d416e03d816aa0ab0b1c331504f84120b0c13e4c3b8a3a147c2888c3a9ddb3bb4824c5910b2e381a81ec6dd0c7a40f2823c4dd208319f41804d918dc2364281ec5ab1c21393e35381251c9d407e92e86cea01f1ad46b84fef972a18f45cd4f6d83e6242a5a6c6e10dba2d327a3c51f0a222de2776ce030b2a3aa231bc6dd0c6d3b4e1a38e6c9d0b1b745ce4e758a3235c26f2c1030df9235607188d49b2b1a8c6ca4d0781be341a429c1d510a50e1607383849bb7039c7694d8581ce3612445c6171115376602f8fee9b93038c0fc4d3d81ce34f269cc1df1a7109b615a826c821b12cc086485184aa2142388c0e70e21245e04389169b87076c73a4d2982023a12504c0431a511fe615887f88fe703ac3f947e981d21fa23edc49f0fb51f6603087d88fab00ec3ea48ff8ad23bb247bc56711ed22de2b288fe904f079c504470d83ce22da345c1e91ed918360f6882684d30174134448d81021b8c0428ddb226637640418dc9252e370c3868de50d261a2c30644798dc61b940d080331b12035424181e502f1040e066806300d211e437180d102061634246455583ce15524a0c04b1281028e8d580531e8d02863258ffd0146031405092071f1a008424040a38c963ff4905847d1f1a00840514ffd9e7e3fa49034df7a41611f426683d109e109ee905847d006a0f746fb827a9fd3007c0108fe184ee035c23e4fdf8bd60b6241ec83d0fe523de0c9855c9173192c45c88f69f1b1be437b8f8983263dfe2ad869d225522e632488b9043e08644734f778102020c6bd4f478042014471384809e7f030c0628277006a11f279ec4b5058e036245cc8b90442228a78bc24d049e3c5a306c5eb0c1a27426bac4b1129d357609a84f092171ba43b081b092071b7c4d448ff83263b3247ec2f7066923e635a8d5d21f123de37b863b010a01fc324890b120e35d441c87770f0e124c1f588f71e7a240c47c88ff21f2) (ReplayFast.packedGroup 6 0x1be4325864908de45bc90580d701aa1204019803504ee024c36e83491566247c6da91bb1dde15d48ea4eef8dba29145954db58d4e36d466c40938692069455e80931dde4752049c093173d4836667920389763152146c8570fda0a322e2c5c5220545ae8b58b9ca3d3415465d8cd719be333c36f84c50a3e47228f1c64323930fbc6f94b0f965612ec5874f7f949608845014ddf898a37ca41fc2ed109a377a2bbc3ef1c5515d628f863d098a1b74353892d225a1c0c43382b310b21fbc8a4891b09ba151c6aa81210aea15dc32b8185234a20fa6daccc51b6a2f52559d20b01ae120401a827701aa18fc36e86a7011a11bc8e48867229247546aa8f7f02ee0dac5599142a3ab33648e88b38a39332d48ddd1d1164145be8dd8af0a057145464e4fe9996a13148838f8d8ae632927bfc6dd148618fc28f92549ddf049436e86a71dde19043818867228245244bc822117aa32d490190fc9ddf1b743538b3116422cac31e916e9c9f0284904920a957b067455e836090eb193c33343118a063d9a108c2191551028618880a10422192463e82210c962c52188c0a116d90a3e1308d5681430844325846f1f1a028452986490c96335c8b58e8510e9028623786dd23aa291405041b5a0561382050c2110c92192c7c68a4b23924754108864b1f1a028445c86f90dee18ec04a81250dba1a9c807846f0e0a1c7c72783110ebe05dc0da855b1efe073c07583dd04c218c47f4847d1dde0a3c09d849512463d528eac2112392475432591e1843e29aa8eac6490c962cc28e8c6dd148947268e482110c962bc27c6c6f70c6e3e328e4c46f042219248ddc6dd148a2e5a8d6c2ed0d761c028b4c63d0c822baa898d29d0cd140f695286689ffb46b47354fd589863e268f089789e7f0f8c2ed4e238a2a148461b4df38d4e45a26ebc3010cfa19c426f85cf0d9536d6381851f1b6931de8fa8c76875714d48a34211842232148e88211075611bc4fe8b670d4a49a24fecb15044231f23b7c64f0aa30b3c333421184221dbc2a88a5323a20eac108876f0aa227f436e846f148a292a4fec6a708de49a44fe4a4587de18fc353871f207a1ddc14384928edf159c1b58f888aa347441d58551233e11bc74291d110e915468e88a4504220eac31f81250dba1a9c37487930ede1bec2a88df322551dbe3b786dd0c7e025472781771efe156c1b383dd18ef31dc23e476f88de1dbc5984d218a2a147c64a4a45a3a2291263bc0d7018a3812522c46f0d4e49a45cb476f8d4e49a2049cb970d4e40f41f785ab0dba1a9c38f8703125a1ddc3dc82b3092626b404a809304023a0c30e876e8c6f3ff41b58193038d084631b83ab1bae084463b8c850d5218c4130925d08de291263bc46f075609846eb82110c6e44c2522c6dd225a2c447778e2318ee193c30346379e7e291469083ab1bae0844318925d0c6e294a70ec2cf0cd129162b38193123a1a1c2ad463784c211bc31b8567225a292a31bc6a7123a1a1c34086850ab6064c896863f1dde18dc92b8a449a433cfc1d58dd704223fa413081a50276348470e8fd5233f335c8b5c221166d3f56130846f0dba0494353863f233d38762378e8510ea1a9c92e846f24c2496481e864f0b4e2e448ea8b949a4318c4130925d08de3f5470e9055024a1a9c7fe863124ba335c690855107de37a44bc8bd921fb0d9c17b838b06bd34861d08349123a1a1c6708d791ace360c696855b0dd20184252807f02ee0d6c3b08793035e35cc4bc81d501be0ad469050558c86191c5964e1d824a098436e86a7207a18fc38f8e110ef619e426e850f0a3e38749064fd59d0a21d43539261207a193c3038b909e7f0eac79f8fd508fa00d47f0c277057641527eac0d71c0b0ba48e448758d4e21d26ebc03100663f8243acaed1726191c1f7809510e908467f491f508fa084488e490b95da191c04a890a999b147c516c1251ab10eae1b486e51c0a28b41d588630aa20d8489582f7199a375c6dc839c999b030406a847d004246ac1504c1383e60f521d5c3ab190a38141d58a27075628b46dc8b6d181a43f435486dd06d218fc37487a905360b3c1d681f318e9246e307891a875738141d58c1314a633342b18b9d024a3f5466f4ccd999a2e2c09291e91ab1304e1d58e05145a11bc60986dd0d4e0da4521856323761ab431f871f0eee45ac52483ef24a545ae93a92549827304c87ec5630b413f5693a8d5991f6478a609c3ab171e334409286dd0d4e18fc3748793060219f46ac8c9c8757381451683ab14a636e46138cdf06d249aa1d5ce051b72163c1d58c129baf030c06b82dd08fa0a7c01091aa9b730b8c3344c1394aa1b7428f8a0f0c7e28f435a8a3287571b745168db90d4e0eac6eb8b530c7e049438f877b1cd6304a6ebc6dd1bad0eae36e86a706d207cc1d58b9f024a18fc3748761249a06d21d5c36922d6147c36e86a70c7e1ba43848857097643f41d582fd05ee0bfc4888fd516750eae3b087a903e60da41b1835d02ee0dcc6b283ab011e0b3c14f4db9945a38142378db9199e1a9c1b486dd0c7e490c9378cc2a48718fc36e927124864952938c63f0dba1a9c1b492710dd204943c9830105d60a841b1808f02ee393a938c6dd0d4e2e1c31e926e9b7328b470283691b72337c5298c2724d745ac5ce4db98d4e28b4702836908de1b746dc863f24d6)))) (q (q (ReplayFast.packedGroup 6 0x48e04986af0aca1034266855b02ee22dc3208123233e2d445058b8b17263a140f986a51215132608e85331c5d028e0498565099a156c0bb88b70c821abc23780a3123a18ec32586490992282c57692291d0a2b82264c6af0aca2474324864b233d028e32080a3173910363258dbe8247192460f40a38c82024c582840d0c96337c1b48565099a156c80788b70246143c71784eb00aa0f4423e80c5223a028c13982a08247294c6678c2702ee1594266846f0992047471784f107c6335c29882170245132685a8d6d0ce21d72206c64119be024c32084cd0aca22dc2ad8177160a4154667840d0a1e1464717811d145e132485a81b3012a2c1a264c6a90eba1d848a086e90cee0c02206c0930c8222dc5828ccf14a641542b284cd0ab605dc6138d9516522cda1e6c5190a4630e2091cc2719be335c52989db13b231540f9861b0a461b3c42b885d10be21843ad878b0f5242d46b2859922320eb408f812301c2078424d82ab253e1bac65485ad099210341e6464194ba482c32086f724112af626385468c832974049864109020f749164a5d812613342b2864124ba48b423e84af01422af42998a5c957b14bc71786d902c611aa439c2bd0cc519064398b9f0c8212041e883dd01263574320920b095e2e446bf8369090200cc06a80d710e611bc55e8261240a19045c884810c9647d27b6d0f919552e4632088730902446c5248cd896ff1b0c2df869e949308847bf48738c822924439920b095e35fc7f48f6d172d21ce0498df70c8212041e883dd012621cc5bf8d5d0b5618f41b484810066482c06a80d70d4611bc7f74b7f8c8212041e883dd012635743208a4924161204019887306d2035406b8abd0c7e192c24083d107be1b742378b9111ba2dfa5c8c2610d4611bc5c891d18c961762439c64109020f441ee8033006a482c06b809304ee21cc6aec56d1ab921ce06a80c501ae21ca8e5c63106b9465e895835f058a09da5bfc6a310ce45245bf8b8721f22dca524c64101262924240803507a20f7401091fd232e15b491c84f10a1e047431f86dd16131a8c5845197a41612bc6bf8481006a035c13b83d107ba00cc06a8367033a44ac17584af229e18fc36e84f1023a1a8c3ce51878dba38163518d70949319040498a4909020f441ee856d0dba18fc7024a49a41612bc5598a48a2d31acc35a8ca69fdf2af41308e109b1b1a8c6c64e058d461c0c8a084eb09e2143c08e9197147937de2b48db095d707cc8e54a49890200d490580d704ee00cc06a80c510e72af437c8e04902f205c36646418dba024c357846f099a159445b855b02ee190448e863b0c9619245758873245228345708aee90e72bac04985650c821abc48e86490c9622dc4398a0104422922439caeb0126159432086af123a192c4398df71eff087c5344df781261904575822110e71aa426685650d5e2474324864b0c761b742378b2f012a37dc29884eb0e0a0f8c4394df794ba313c29684bb19852bae04988b71bee283c6fb8641012613342b2855b0d5e2474324864b0c7605dc36e846f15d6192c7b6caf118ef086c53f4aeb8d462bac63b4df78c82024c6fb85650d5e2474324864b116e3dfa751c61d13ed37de32080930d4613342b2855b0d5e2474324864b0c7605dc36e846f1bee08848f04df795c22cc263bc7050dd21da43b0924294bb159426684eb1c5e0f4402a84028c83024c2b28a5d0c81307e6df864918ed2ca604a8d64961328f438186718ce2461a582c64918ee19248e94a5d8c9231dc3249236923713d430346418c82024c45b91d5099a15942ad891b160a29741108a0094bb024c2668565116e156c32091d512362c1452e82211611297604984cd0aca22dc2ad8db10c82475448d8b0514ba08845944a5d899a15942ad817723a1190604988b723aa13342b2855b12362c1435486dd165e190460f8a4902ee36c452e8cc2960b1b749148fef15de28345a981771b622e3452ec0951ed924b610c8ac49237024c45b91d512363dfc8ea891b08de024c36e84cd0aca156c0bb863f1b6224b452e86a3160a2b8638f80950ebe1ddc921492d8c7e1a8c04986dd08de1c7c384875f0eee1ef4570892d0c9e37dc741c221165537de0f9855107592b8626685650ab605dc2378ae1249a2c8a570c4cd0aca156c0bb81f31aca0eb41458b309237246c04988b7141d246e8ea8093099a15942ad834922d21a8c0bb86dd08de36c4381871f10b21d7c3bb925315c2359485a8aeb023a24b489684ed1bee0acc28784951236195c7518e8295c34934570525395d2493604a9243892606cc1f1811d09e12bae04a8aeaa3d3192c8e951d58c96024c8e9c565246d474631f86dd0d521c7c3af90b5023a13b425d91bb8a62315a8b7c53109d93b2e3618ecaa23719248fa40a18c921982049c0a101263fa632489fda3ea1202049cfe9012602849058b6d095e27f46bfc64b1afd1c4e38986ca9fd3028490580d7018a12bc3308cad0ccd3bbe38f878721f2318a727c4c718c136d62618c9094bb088410f8a5c961f06ec1504ab38c9619822bad11b1219024e72786f70b42393c05084810c920f4431d9133012632ec66b920d0dbe13141f784650a1e37ca049c0a11c9e024c3258649090244cc1e8846f0aea474c8e88b0e8aeb1a9c7f48cc48127028472786490c9647a40508e4f0c76) (q (ReplayFast.packedGroup 6 0x15ac1b58c2ba32e44ac80781c7003e3fb41dd88f782ce169231bcb7906d6321c13d8c2b1c9e2de41478c9084f70dac0c9912b04f631941b580170ad6064c8cb81c5225618c401a86370afe169423e815b02ce157c347833884f7005c2b580d50b0209ec47b5237802e48be2b585390b49482636083aa997332e443352058a6e11b28e4c6bf075532468e48c82985730ac6484e4f898a393a493c927220139d63518e74a3c314645b951d384422c7257ec2211c222bf288dd13f077529862638a6095ff2bfc58a4d958dba36526fdc5bd1bf53db630e8acc95fb282c57e4b298a322ca263bcf6d044231da57fcb21098a1a8c578883f15fd2cfe58a822116d92bde7088b1d15ee18f45054b2b8c8a1a94110911b167d18d69178634907f1adc41f428d89860a32440c7f710a9137e81384de802f2cac4408017164624b45c34a458dba29128e5c2f7239623f2595c8811656450e1108b8ea12f0bb435e87c49edb47845784b198a22499a570c345076d22065708017110232d466b8ca5172e131c2b986a9220d220600b8ae11eda2c243528a5d10ce452484b8b3711022c6284bc6a514ba219c8a49097226f08845ce509788ea43e41108b7aa0af1afc8ab4f6d95c22c84777c2211709291623a8a449caf04d429984ec8c6b16ac31a4ae18ace064c1b58e570d3a465c895801f0c6e2b842c580c5240e071a31bc567032618dc2ae4e578ace064c1b58e010abe2b8482c45758dba15d2708c6df0dba2c726b0c6df0dba32ca2f8c2310be10a76034829c9047137c411890c851f11d41f7896122961fc40bb8771051e44aa615c3ef18552e461f789d8961318fc82a45b587b2068a00bc36b0b6a159c3728b09002d2ca635a8d608b6b2ca42da8b9c96532ca42da8b84965338445c885b506d62d9435384c5165138462da8b9116da16d435384c520ae441a6d1c4ad241534a68c187ca997345242a44b9b8a7616b22dac01706d61b942da8567161116d632488dd06d6005c65c8a5d17361aa45c891590c7e1c7c2da878702ee34a465b8c6b178e324c2d786bb212d34a6341920518c532e65cd836b14ba1aa46ae871f0b6a1e1c0bb8cbb0d0632a2632d12b1cae0d7a604c6490ba92e6e1b585b5032647d40bb86a917222aac38f8787199e2e6c9028cb09737319488084c718b12dde062858a802f2ddc00b4b8b873a450a5bcc6dd19bd2dde2b38b7696c712b423e4b3587d244da00bcb91002e45f49168b3517062e445b1911b040a2dba59acb91002e2cd45b58b8d22fa13145cd8b79220d2cd600b8b9122fa2cd45b6851f1722005c8be922d16da446c38f877b0f0e482259acb9116ca48b488d820516e12ca6916911b0e3e1e1c5c581770b6b19248e94017802e16d465e49b585da1e722dac6a919722cd438f878719be334423a8f6c802f005c2da467b84021bfc3c192808b6b2ca42da867b0a3e2ca43548a5d136a19bc6b849b59652147c52e8df307c626d43598cf7196d26d652e8a3c8cf72e4463545b5a3ea2e4463286a9040a322200bc5b5002e147c6ae84c50dbe1aa438f89d90ef61e1c1f184dd023a19ec0bb8683220232a233dc36b1811081635a8da2802f333c555867b0d521b7c38f8787098a4404040870310ce1e8c0d283491c22145469489b517a20bb435b83170f3a081402380169c23282c5e8467b85ee1b7c3548aab0e3e1e1c66784c506d611d4880817722560984708867b06d61e7408e923723a516d62da8b9124721b7c3548c8508ea3bba2dacb9118e9005e36f91070f8a44040ed85b501f6005a59fcea5167d495e35b9242a4ab0f8c929c6490bb54936323863f15f9477e2d391dea48737bc4b04017830a1d5400b52398c8e18fc5895209a45a0dac262920913b213740bb83e3023a302660485d9246f1bdc0e2522d8c7e191c57652099aaa11d45ce5205898a44028fec01f006a10028fac6df0dba32ba8eac66f1be5474e60485d494bb1b7452e4b298c7e2ca2555c63f0c8e2c9a54ccaab0c2a185c54c4c2f87d2312a555cc2f0c422aaa8e6c6df0dba319a61dc6b70d662ed2616c2ed0d6e0c4a604c69b0b76465a600cc090a463002570c0c715c130ae2618df28a2f30b461d8c2b0a2d388e830859521e531ce6d8835c985b30b471191cc985b3164639851b1859473662485131935145e63085171865467e35b86b317ad446e36f86dd17012de62b98b78a0b312b42c55057970a15cc5bd500f86d607125c5cb7d22022e2a7f7c6a3203d3fa61af8361011636c27bfc08901160d82722c5910b2e41626efd0570b2a435a6d8c2fd05fe00da3cec6a90f3932e636f86dd19712f1636f86dd178936564339149220135b61e8847c9abb18fc3238b36983f14642918c3c972701748e64b358c7e191c59a4b918ada2dde1b586ad0dca39125a8c56d026a14c42794b298c8e2c72584c64910c52c1630486050966448a570c0d303da450a52ec6df1975282e35b8a3c93b31b7c6ef490b87a2120245bc6b717b11906584866b0cee3c22091c0510135028e0498df70146482c2578ab3116e19040518481223641545c5846f17261a945c086df024522de051920b095e2acc32080a30902446c82a846f116e32ec35486df10ce452487c8ca8916f2c9c1108cc08247219c8a490f916ed028e04985651b62024c05181230ce314cc2d6c3450db1) (ReplayFast.packedGroup 6 0x642937c64d185539562b28e54a4531aa491451918dca4642144c6c106860a2204fc791013d261e35489868e170174385501b81c6406a78cc05d1e3136160e8926e9a23112c020806e8f9b361421f911f0f9a004c0028d10a4d34a2400b5241824a491a915d13f22361be433251bd80aa1002750d1a51d41465e2968f1ea18b07cc2cc503da07a1982170c09905c142e6044808d0abd3e7e0a883389e471a3c348811a9e2b03bc90343f58b720fd42ec4c319862176a727c0c92379332634d868d066d32368d2871c985f17f434f4c078d861822081c10324560dc4603813516d130ae2dd85d4953f196c13e410391ca040a3b9c5e5153d040e9158371180e192435681031b7e1dca57ace4f1851040e2b59269180e48ac1b88773020648ac3249240820748ac1b88c0702061dce32482a105461dcc2ea472b8b763022081c1030ad6159c603872b15ea14f428b8f9f218a122c85c4af59b46024a54cc037031e3fa2395c649185615ac28b86492456301c1b88401054244e402781030ad609fc0d2853d1e461cac12790768ee70b742dd827c8207040c929451d831e06e60968734820748ac1b88c070c92040c94680352515040e28e83e302060d1c2b5856724560dc460386490d5a0bdc0dc8401009e145c15082a322720b3c29e8a990d9a215c3b987ed185d2a6678a8af48ee7215c43087ed0f520e9c1b9835f02ee33243768a990c2e136c4b084c319191bb67a5824f211d06e61a382f70ad61bb41b8802107a60c841af81b9232e01ec1728f248a3b040c2b585670a3a1dca946c3710c92100400f928b85420a8c16e827ca03f188480f52898dca0dac576528785020e9a93dc6e10dba2ff25f8c6df0dc22fc293cc089011644aa938c08d24e149de0f6835ea4eb0dd45a34af78c42185456b419183222bda2aec58b0ab92cfe06b8b3ea45748ac72552738c422b0a8c9c0d3232548ae32488dd020602845eecf0717b92cfe06282e88207301c3248b3f0ad6040a59fcc07167e19242b681038d5a0dbc08150a584a6429259fc36f180e19243568b3f0207247437e86930bb2040c0e381cb01124644085922b00aa05e4938c3d1006d49a69348cd0967f301c93880a10c9223742b385d50bb619a42dc913505be100432e80d500aa2cfa938c649180e0dbc9358016a4df03e40a3526b85c60a8a934c4bb18ad4986162827ca46b48d423b5191806a00c437183992322035492cd1ed02f1252e0f4894aa4871a642af517d8d5245f291bc33502c20cf28f7c2c90489474e166865ca35f06340e24ec78a063b1a727cbff06ea2f6a5c8c0f11e491dce5c88772985f32c463a8c2f12c1301e6039252967b159c2698191167a36d65b1855e967b159c59e855b08fa064488e4c699c9e36d463451978dca0d1c17b853d07a60c9c0b650bf84fe35743844c078c92301c85f515d8d86366c34f50c78c7e321285fc65f01e219a2850c03d00dd425e6298617154541565438a9106ea2a5a13cc27f04f1414608a869ea0532584561500f818603041cd4f419b360cd2792cf070cc93c4e74287089ddf14f40ba4ea58a5a16926b8c6a3233e35c26cdc2f91b3530560f58172970730545c14d9b85f600da6c8cedf0a063d02664cabb15b62ca45614c9185960912644c05f235d320e30b8ad898c341e479290a1200a1f248284c31880230ae2dc85d4980f014c6034c1989b625842618c88982b09641268efa980f0dc432486ad0baa1a4c2dc9028980b26dc4d385731329300e4bf8511132930067cf848921892e960a9816c9723301c1f48c0c8e573c8c3958f9e97171aa46c8451d97163014605851d18312e2e60085210a3e300a3b9cc29184a301c6068c150ee645725c1d06b049e3c4a5c0c56b10c52da62b681ca968b431c2448fa0967f0e640e04b3d8ace1562595c2ef05da2e9258fc411217d2bfe565823119912bf635a8aba95ef134c2ad4af58d66329a576c56b0df92b9e258846a916f315428d8ca88ee347bc618851b18bd19160c9855e84f709ec00b86378ad616922c0c0c301820e7213dc0170a5a09ea147c5ab0c6509ee13d877104f616041478637116e2c7c5b483ef2485160600b86450d3a1602147c5ab0dba005c13d8637051e1a7417b858115ce2d1457f4ae785ee2bd2147c5ab0dba09ec31b86450ee22bfc3228b3d16560dac147477186d630aa322c193192109ee573827b05ee18dc3b8905516d22bf436f864515d92b9e59f863d04f60bdc17586370ee22b9c1108b9115ed2b9e36e85ab0d4a0fbc5a28ae715ba131435b8380968b291459547718dca005c2b5868906d61dc437e4b3f84f60bdc31b8af58c7a1b7459e8ae314162bd259ec63d0dba1a947528221167909ee8b5836b167e09ec5a2828f16412d1659f836b051e09ec77746458d4a1914752822116892da68e98b80963f2da41108b12900f1b7464246378c6e2c7c5248b9e8b0315ac0c9855f1d920ecc2b5836b032638042c0857f100e446a58fc0170a721a448a3477185ee1a7400b856b06d6064c700855f0b0202345c580c311d918de91b87710c6e337c1b5828f163e08845c14c2b8716492a403cd9b0b4918de00b8b09246e18dc1b5856b032630aa3b8cb09246e18dc5bc86a518c2320c2d58c9102ee064c6348e4f08ea440440288070ee2355c130891f176e425c5b54c91802e))) (q (ReplayFast.packedGroup 6 0x174437480d859609223e4c5730b311c5638a91b68f5b21548db470d8d5220fa362c6990ab6157c1ef8b6286270c4c18b81dd028d033637180cc8af715ec0c391a510191ac61b692e08cff192c48e44ff80ca3fa408880368997150c81144138c8633520a0c05b02810c8601e80fb034e038c0c38c8d00dd0a0e2528f94842b127c1e38416840f03ec0e78186840b164c0ea8dc883ef044438641f583ae051a0f8c1df109503462b28ecc819b159c4314059a48e409c735402981ca01c200cc91101a200a400c81f7132a0c8428789b7236e21843d482830d6a019c032805902ce24c44b288c7139e0cfc298895312fe333444e80cd05ee411419e8c05134e0dcc0fa8817074e07c416884ca819b033c066839b253101660688029003207dc4ca832102ce143c4db91b710ae1fb414180cf019a019c032805910f224c44b288c7067e14c44bf8ccd116622741f18205180a41141cd8947067a1b8434d8e75043e4af2102d1b710ae1fb473581270242130c42a87f70d6a205c285850904d2104c3a282150dd50346181801903ee2654190850f05061b1c4b281670a620d1c4db91b710ae1fb44bf8e6b024a227414186b50742231c1b78205128e40b406880cd0b1626dc6028206840b46dc42b87ed11660f8c26186a30dc220fc102821f0b4e4af2190c50f236e215c3f68283257225920fbc9e1003214ec91240bf8f9e447c0a3401980320194031816c803300a44888019017e26540fb811d136e019c0328135113a451c4f086b51e1246dc17582ed10c224c43d4833f067a47744a941f7936e01a4032851913c222b427c84f70b263fca05fc06500c605ca00cc9951222047401489b700ca018c0128019180625fc09d8e6b0fea1dec3c9885f02e6265406880cd0b16033c923894706d646dc4f088ad22c20d0c602839d1c02064c34e835e80531a3c19080291cae26dc60181f6805307dc287806500c605b401489b7064222b460281f70b2640cc340868f019e033405f8025003204ec2b2855b033610341748f73118d0c864db81f70f5a27820fbc1f7064222b44f04321932a0c840fb89e086431b0435f89310506259429d89cf00ce01948428ff883ef07dc6028911136e0c842b284ff199a25fa190c32103ed13fe44e84ff118d0c8634785711d9107de4db802901a203344ca81f70b16254c18186b10d9a21843d4806700ca018c488867f07520e9c1678c61064241fc79787c9201919fe35886cd10be1e2c862889d03ea0c0c42a87f7118e13fc4d384c71652142c0eb86d309961d141bb8ea089ff1a042b38219043e23bc4e283710c9a3792265c6cd10aa1fdc42b8803098e2ca487c850b0102125c5c941f7922224c435886c70052019403181f683eb21843d481f501da0eb2116c0f90996142a0fbc2ed1e12047491e40299b5a07dc06880cd0b1613fc48889b725561b1c1d086b100521b1429e84310cfe24c4103c6cd10aa1fdc42b88030fda1a8c02c899512fe269c4638e6b0986205c36f90f90d06049c41f850b0a1203ac0e883c7093e05dc8018207045a26c233fc0290d621b0c19f917907162fc4351899512fe273c4a384c3256e0bbc3f5877b0cfe1fdc42f91170bbe1b22362c06500c61b14498833f02e51b160318f4900ce423436290c921ae0ec485288c680530344066858b0d1e02fc034806700ca018c02c8029004a006491284310a6242348088f4921ce1f1424191ab033a43b47d49039010a0f1c24f803b01ba075c037871b234646e41c3841904661b4a6d6d2ab0f5a26da3e2c56d1b5907de4db92ab03ee1eb628c89948d8b019c032908d061640420fbc1f701a203342c592a683ef4a4c0bb80d1019a162c27f8911136e4aac36383a10d6226544bf84c30f5a45e436292251262177421886cd102e215c42a87ed0fee39ac459850b0a1204941df8143093203ac0fb91b108311eb626186a30d621a3c1b992bb0d860e2c4e789470dc20bbc2e587ad10b21f0c3e286c90bbe142295dc0cf019a0e7c7008a2d11394a4e06880cd0b161a3c014847d0ac145e6033806522f145be0be8682a04b2c24702500380ce018c780902500de069c9494edf824a25e2320c56d026a45ba2e5c2ef06a913fe4ca8edf09fe26dc9558519180a244435186b10d1a1a3c14191b712ca215c3cd87ed0c82251c37082ef248e213408e9003113a159c95d897f116608141f185cb257b18ec2ec89c4a57713c41fb89c50c8639d2320d2ab136e14648db88570fda0a0c4b28c050ae22444340868f1c0222748018e6b0c8225fc31d92b18aca2472801c11d024a4ac44bf4edf922226dc95586b1132a14648db88550f46400c19f8931118e0bb418b806500c6093c1288edea007265495589b70a3246dc42b87ed050625940329003257314c495bc9b700ca018c4bf904ba09639aa958c5311c5d4a9e34792a6a55f0bcc18952ad81c607dc90f806ea55727845cd92249ff33fe446352a78aca3b267648558a10b01a4033850309f2273c463823121094a961fb85d6902f147c40b52a380ce019434d868d06714a8637082ef0e013a267448070a53b0bcc1ba8312a53301a40338065252f1b0c603869b06794a56324929187ee234a947c2c7041e3f1a946c5ff19210a3e31e828e8c8b159c3224e578ada395a486c63d1219245e0f689169413037c50441918ace) (q (ReplayFast.packedGroup 6 0xd4c14389e48c171a4450b4287819603240638023017a00ac00d808b011201ec44491510a762e6c0aa86910d7e1b641ce836502c6182c14389d28c17021c04481c11252224c436893e8a57173c7af448b8b16158c2af435380fa279436080bd003601ec29d87ba865332b4330407d80fa274c4e482878c26232a131c0c901961974064802d0496023477f808b04c63c142f089ca817f1a4406480c7011602246f689dd1b8a0324016824b0196022c32e80bf04c617944e942639dee18bc78240bf819200b4125808d1e5a3b6c77f8b93061624aa03ec0c9018e022c044807d017e1a443618dec817f098c30580bf00fa0a1c06480c701160224194869b1bda455c04689a513ae264428184751e890ca603e80c9005a1824194860906a601f2131c07d011a022413185610d1e1a6434e860906a70d4c2cf89e484c701f43ec808d0112158c2af868f0d321a7430483531f76167c4e088c50c3e258a05fc0cb018e0234043802f003602fc1318eb71db6182c7d7858b09163b5c7dd840484c7098c03e4437835207e2131c0cb018e0234015808902aa162c2c6832d0ac6490c60340bf817e01f4063802b04c60554046831f1e41098e03e8263018e00ac23a81550d860c7c2cf89d684c7031c0158155011a0224361831f065a301c34c85610b3e269205fc08d1db6021c2448eb680fb1774143808d010e01f4045808913ca415c6e280bf0a56351c21b8eb71da23b7476d82b1094a0f1c03080e104c522fe8f284188a57415c6e280bf0196031c3058faf0a5622fc2c5808b011a3c3c0438ebd005e006c8e4840509163c2a45fc60b1f5e0234043802f003602241a78eb91dd21f648e4840509163b92295c60b0196031c2c5808d011602248e485630abe1a7421e8365126910de82b8dc5017e07742ee8061011a021c03e808b0a563d147618f11093e0ac421b91e523d6037c7794437811a3d141e3849f005e006c20c8431086e100c79b452b8a06266205fc5dd011a02247968ee30a563b5405f8f2e8a57023479680871d7e1afc017801b0fb24724295840509163ca23ecc0cb018e162a05fc1d70202140c05f87d8915f21fc0458089115d22ee045808906d20d82457c36706c1229e3ec8a191b850a1e453828713c9182e06580c70b190d4e06480c70116022418e8dec850f1afc2cf83430d7e1774064808b005a022412186090d360a1c6dd8352850f032401682431dfa022c7868251050e47ec8d4428781163c3410180891dce021c76080c9018e0a1c30587f906924662453c8bf21da439c45d86130c220324063802b005a09144578efd068605544538ed906163cac5cd839c9177032401690e5117543b64e0861311893eee017801b08d63eec23350e78b3e032c064802d0d8219741258f439e86178c77e48bf917e032401690e5848a094477e4f3b81163c340468f3b1e8618bc4eb91d913954326325886298e70da4864827318e5432601b81991fd142e632683fd0bb1429615080f123550bc6178811f060124361f7890ca1172c8c6d78d851c0542261f78b6a96e31aac3578b7116c1421696f82da847307fc12782389e8f31ec10f8aae9d07292c10f89f698db0d1c7394b719e8e2dc262dca77170e086c5744b2398da316c28786f30d563d1c2d28b70925b3a0c4968b229947087c4fa4c6d98b61ab43558c6d0a3e2ae410f8ca298db1bcc28786ad0b4a20b68d98ab48e2f1c5c4164c5b8d5a1abc5528c5b043e2d825b2c6ad0d5e31b4553821f16c9420e0738d108aeb18f42ba507f896a180a836c0d903ce3b3281cc50f0de61ab428f861d0b4a3252819c12513dd40b637985a4a0231bcc34380cb21721612801c6af14562dc40928c589d2b13ec27c8e949ff31b0c19e45f18d7617c27f9c80d1e66198a7f1c37521f60e9c130926c9fbf1b742d589869fa31abc1b883da87bb0f742a984829c5738ac8ba4865803e2192194c32904853f3632685d49f8b079c93b4ecb9b363b2a7dfc231255d3c0e781824f04b241b27ddc4070a52100a7d9c6f70df2071a7d4c035005a009c00f836b18e53c5635786e30aca1bf2580c5630ad6067256fc04b1e29296e5808adf043e296a7cad25907a205e27b9c51f24ad3dc602a84ea9e13131c8cd44f18ada13c2766c6f50de60712764c1ad034e3dc2750d0a90bca41ba722c2b5047537962f288789bbf129c7ef4dad81ba01c266ac1d301d6109a646c2c704f9318635d823125391c6687d83750e31301660290a3049a41ea602c25b04a241aa601c6a70e1114ae2959146972b2e4c84490e30bd643c25c9cb93210617848454b938bca178c8724b2996523d8256ecadd1ea92d0e7b28fbf03523f42594cfcd03523eea56ecfb303523f12534cad114fa088453449e18432086c5ca49cf939e2d0c10c8afa939f087c10d8adc9113222406c49c584be01d2192c249048a0c948b149b78202051a13ac36f038d083e1078274936312b488949a7895a3a5a4cac1d1255925fe7f385031fc5259629f819c8a4b13ec2924953878e127c20c4947807601ba498c5691d490d56179835492231e543f448ef854e0b6a438c0eb10e1231e7228dde915b08241618242913b12ac1eb81a290f3353c20c886f801e00541d2484b8d8a157c2ad85d7107f0f445b14817990a14b4667431780ba017c18b41c38c96070a189c3170626) (ReplayFast.packedGroup 6 0x7746758e7b063a38924bac6ab1da525c628789698de625662d28936928b039c6074937964624be35586af126e24bc288851916d524be49b86ab125e2d9249bc6ad0d5624dc5b285151986087c56549378d5a1aac35785110a323d1a494c2e5003a24dc03d82e30d5a009401586850d021aac35782dd0c9619844a2865901b2053c4b489290c12256422f8461068e39847368e170b9e09445548ad10a2a2ada494c01d00f619840a7896900621bcc34086890dea17fc34b8971205a25d419b8163125246bc4b789851b5e36047548eed0a06400a4c2d04912e613ec27b8db292eb00c434b8025005628d418e8e6d209225cc6ce8e650a0639ba4b9c6ab0d5e316455a9039193525c60a786810d121a1c0b48165066e079408d4969839a177421880f711c236dc18181450e9a1f4c4ac85ff1d32126420e841909f60efc75584631d1d256634086890d0e3fe419c81e502c6046a4a2c64b05c60b7417289370cc2009401580310d021a24122894511c2054419e83391b6e28d40b48ead1d5613e4591494592b20b74018824505c624dc34086890c9625a44b6894502a205a419c49458c960b9400e893712d225124b7cda71d263a54591496d8d560d1c73285e51c2d25a6330803312c525663258661006625644b1c4b30345256617289370c96256400e807b0d5a118c0b4815f02ca24a47308e6f1b3a39942e78503193d2566172801d126e251603d86ad0d5e0f84232493791960b944a2893692a31aac1a38d0a928b04b4019801d0d5a1abc20391ab1a26124467649378d5a0b8c172801d0066009401586af05ba24dc2038d13090a124468c8ced095a41b48d5493f829e046a49bccf119fa03ac37985a11a3e1fcc2ca87e30fca471c39981d501ee00740fc81a7126e3734685811100f636740b783e508c2399249bc6ab068e0c0c0a8826919ea2d940b48125211636bc497c515171920f601f80e7003a09fc41e806f0e3a1c949008743125e381c50491ab1aa524be019801d0d5a1abc3f991ab080e34ec2488df8907b039c6c38d631b06097441e4929804a00ac3448687222a07ac0f3811a922b12240d68dfe921344e4150490189521fea470c6ab18d9232e4658449088e112c7558d2302d239ca465c4310d5a1abc1ff8e8f08ae114c6898e8b02d23982462ce871e3223060098416916b22d483d824f1e4d22d6128825d1df522c61b181e506b922be0f3854f1b11225612e8eea911b2ee45f1837518191e7e781825b04ba094477c46158cd21576079854d809e01ea22dc54d134d008e011845b11ca274a16ac63f1b29008e011861711820b5423a863f0b5e00b406485dd048a1b7c35180cb011a00bc433874f0c66193c0d18b9488b7008c465861d13910b5616a845b0c2a006c015813b0ace022404680871f66157c34c879f0bb215742c788c50b491e7e00d802b0276021c0448567011a157c34c8fb3005e175420346159202006c01582d508b604ec04480871f66225c470896f023a008c110888d133a1e7c46e85db0ef6267c1f191c50c2a266c4ac88938ad62eea446c45b12020224043801b00560b5409d8fb3023a225c4708221133a1ab49349247126d116e0118faf08b619247d7802311ca176c4cf83f7112521ee43d85150a3e262a43dc96d0a3225c216ac87b00460b5422dc99d0c3a22d216ac87b1202268c011889505aa261428d851912b222bc4cd42d5810e02240e0888d05aa3e1431586dd08b614b44cd8e75130922560438089038222344d1889512dd224e30a895890f7224c43d8914912b0494494487b91ca008c043808903823ebc43d8895024a35644948515131d225601188b10c2e25d243dc02310f6185c44a48a58ac61692449c0870112070401188931f5e008c48488a5024a2512452c8a500452426011892f114b2294484492f925e0b547c28faf004618ac49f894592e6187445848c5939226ec29b88c4927f1b743518c030e3e1c0c42b877b228213746eb898c89bb130c28a84dc926b04943ce492f804626f430e88c0925711d489648a58c3a229222dc45b16852316011861b12d10b56046808701120b54462901d035a3df2294c5290b49224e449861d10f524a64628f850196032404380890c5e3f0c472865c918b0234043808905aa3ef2457c5690a52384a44bc087011628ea443c5291e3d008e01189e48abb032c063808d01121572011c023019600bc44381a291130ac43854887819600bc011912310ff1afc8a8486d810e00ac00d8089038e04ea3ddc36724f11526348869b0c050d4e29b846a8047008c12e88ca850f127c44b4263898e1522011c02322b2279205fc08b01120bdc1b1407d83563e0a011c07d017e032c06480c7004602f44448fcb0d7e279205fc35300fa02fc06480bd011602241748649115e21fc1d7912b0d36175205fc07d06a61eec0458089017e21fc45d83630762098c348859f139902fe03e864d06a61eec06580c910da0a1c05f865d04c63cea143c0870112451c2cf915102ce070475d82868f771eec32680cb207921b6043808b068e21b41b482a08f77032405e801b00f61eec174486d8192031c1ca802d049624bc4a88945139a0dd475047d99ef62ca23ddcb9b13c90d4e03e80cb0192239432e86490cc5098e06480cb0cba00b41258f430bca098a143c87b112a1864443407d80fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2eec73685971501041e34486810d560b8c3258347067a19840498069052612cc0a481e5020e33d46828d2319f2094419d410782c63b34417410591961a2434282930426024c05386810d560b8c13f86091566041c1a3833d020a09440a78cf51a0a34540e882af01d612646f2414f810e1bcc3438063009625040b48917006e2eec232896f07a224dc2f28e9f0ab2390c2c38475157d04166918e491b6e3a640b18083055e07440758499020a361a083c6810d0a1824344833911c225b41288a84820b03e43854093829e038c08382e30d560d1c082831f063a0c0c0498293007e029c13f88cb25661c6c38e91b9234e1cbc0ac8ceb04720adc12785dd03fe1b541138e490bca173c7268e3d1c7212cc42241598d5e364c13486d31ace37040db8970829f041c17186ab068e041418e830301260a4c01f8deb1bce093c36a91a70e36266a082c2e30d56041c1a38303007e053c0b08167020a37d46b18d8f03ba03e40a2911f0e42232c705825d00e504160ac81070d560b8c0a78161020a368415881d301c6080404186890d020d1c19e8067012600fc13f88cb1b6e4acc12e871b0e3a05043bf872f092a1fe411381491b16173c0f38da51b6609b42508daa820b038c0ac820101061a2434082e30d56041c1a3814f02c20cf40338167060600fc350827f03a210146708d73133a0ac46af88cb1b0e4acc12e871b0e3a1fec3bf91b90e5e125494081450296089411381490696041492385c703ce1e646c185050e01101607182e30d56041c1a38303007e20f4134415985c61aac0838347029e05840b3830301260a4c01f8d971ad637ac4c58268829f0b8c3558107068e0c0c0498293007e01ac05386af133e05640b68971036e053c48a825d1c91053e049806b0d560b8c0838293068e267c0ac816d0d5e029c4b881b7060609fc100840501c6053a202cdf51b1e10146de414f812601ac35582e3020e0a4c1a3899f02b205b435780a712e206dc181803f029e36846e8881b04ba3a020a7c201012601ac35582e3020e05b435780a712e206dc1a3830304fe053c6d78ddd080b1ef4369414f8402024c035816d0d5e029c4b881b7007e09fc2028d8b0ff21e0c90e814e880b074c049806b0d560b8c083816d0d5e029c4b881b7034a0d1c181803f1346372446a876704ba471c20249a383a60b8c3558107068e0c0c01f858f125e20f40a54159860605641918d631ad635cc6b380e3056233aa4cfc2e30d56041c1a3830301260a4c03586f3023a05b419189591c06390c71280e3055e33aa444c0831111267610083030da61d143a591f923021fe46b9831d19f6359a3dec745079747e43fc4185803e46aa083c10704ba39ca083cdf101c6024c1498e330402021c01f82e5059e192c13f806d0e361c743bf81890e5e089c112899f034a267408e81b71b9a1fe40e783cb074e1ef43cd92470602041c0c2499d807e37c4071806d0e4a1d0c035816b00ca3b340f1899d0d5a1abc1ff84310fe64454737499f9a92267673085cf1ce5266e4658072922b371c6cb8deb01c6206a049c03f05c6232c073806f0e3646e40498d450d560d1c48a83031a5a266c0b08d3b04d234ca4cdc6f312b2354248ac6ab068e0c0c379816702b2354469985a5133a34ea049c8cb014e09fc3ea84910912266c17188cb04fe1f540d280e7007e01bc248871b2372029c37986ab0d5e0d1c1818915012604ec0b3815900aa16946fc8e8b1b4a267649781d10295024e465827f0faa06942448491014e1bcc35786871aee024c6be4915834a1bcc3578687035a24540498df89337069437986af0d0e3984734809387a2024a4ccd1a724c5263e257847c812711f45b1848101aa024c0cd855a930b126c2c8894492e3014409d426d80a61ab4357826c8fa30c143e84929892a079c0a4481980aa04ea136c3d1080d05c66ad8a091a65052637a82e50c96372c6a68109810e0a82053c6ad0d5e0f84494803f05c61aac0b883470606029c096810b021200741728819029209b412e8e8e9033038c06e91ab1a75052617186ab02e20d1c18180a702ce042449480f70de61ab43578819089e4acc38d91b90b4a24bc0a48db704ba173c5548ad10a3e2b1240cc2e30d5605c41a38303014e059c0858109125237744658daf10324aca202cdb70da63782136cdd5103636920b8c92902e2038c6f84171814e042449486ad04da00940158dcb092a01ac019801d0d561abc0b98971080a39840b8844b130909b605381091b3a042c6e6892900621bcc34382dd04da07b4737855b1be2038c4cc8e6102e2263c38d81ff2372385c36983030d2d266635686af07c1263e49480a70212042c6e68df101c63674040803f00b603dc0b8871b23721b6c1f283c11cca44cc734426d9b3a1a0434483371cba090c70b824f03fe09b24c5c0e3107b447c390814f919601ba053c98b0d121a1c0a7811b0d56079c05386f30d5e168441e853c931b4a34330483d93161a24343814f023624a40f386f50de646bc17284311079262e49480a7004a00ac6e580e7092a1aac357803f12e2232c03789858e4a1d0c70f853c92e324a40358033003a1ab4357864b12e2101c2334971896619820b8c8cb2565029e4b8892900d603dc171803f12ea0c0c0a881711b5e029c0a2911f0e42232c039825d1d55029e18180b5014e) (ReplayFast.packedGroup 6 0x25a44b6c2571ed125a675a8303015612547b28d311a5a05d4193831b063e3d7424c84551ec201d42da871b0bba469c7224959892a023424c849b093a3d847b38f6b07ae448c03c8a3492a33d6c1918f4e926f07447a78159122924ce3ef87f2925f08047a7492988761d1248ac15f1ec9242620c88e18bca3da21e5c20905321264030827f1ea603ac470836d05421bdc0e583cb07623d6a3f0c1551e9d0f2e1048f570106082c0fe80311eba0d743f082b103364a7c1e58f5091c3082414c802d01e6007c03d8431057a3d5c0418067195a0a841b491151ece0e6c3f98f5d0e860ac466a48cb84120a647ad888907621ac2458c49d1ed52226104829901e60af46568a8b19fe0a82106c851003e01ec7b4820d08be175c2958ad290db3d5c7ac8299050221b2428c20d04123d5c06280f31eb20a64140885108be3da42eb852b10db096c5324851806a448a420c461107b448c062807a862328d4188482d81da12fa142c28105091f860e98f528fa30c8c7ad478985661e223dec31d1eb51ec63698f5087830f1c1e08f611ebe117c2a6479981063c723c1cf570eff39dc7a8472d84aa3da2250c5eb094e03b43968eb51eb605a47b28f5302b210ec3f191e5083210741de83c709ee12823a2cf650e5f05a47ad472d81da0adc129843f1bbd1bd607481d504f11b562ab920a8aab008c7b4420f841e3d5c8d4877d0e8e194c3178beb1ec5083e25881ed00c634c469682c51d220d6c2aa8f5303a23d3c8bd8d0d1cf2153c1978171041d09e62f18923010602040068f571ea221441ad82c504f11a867a980f503a628d47ae4265800600341324689810a125c94d468789ea3d8a340c0751d69171e6738f4e8b0f44e47ab401584b60052282c3a31eb900562f0843d055a126400a87d10831005615685e1093200544208656802b005415680ed0a0a0b5c13f85e1244208dc7aa82810c623d5a282c5e1055a12643c687b10cad12867b1847396c63d9a202cf5b067705740b08eb508863d92136c4a712663daa109cf53039e39e47a8420182ba3d6a0b8c3710132072a0a7cc2517f60dd45eb414997aa30841ba8bf8820f0da44584105981628740928b52814f1244049c4851ec50006049800119fa0004053816912d2380a053cdf10003024c05386ab0d5e0b94171800106060d1c4a88105009a055c03d813b02ca367421881a512ea0744075859710e21dac3a18159097e399424b925d1cd1041617186ab00020c0c1a38d6f04fe04146a2809312a21bcc0838d9d02be25644ba410794121cb439981ad00861aac1a386af03a2341c438858f12ea14f42318106820b0b8c355800106060d1c6b7809312a2018c37982e50c960a4c4a0804b1c662eec0418201126e011c4ba815f08c2118c6ce81711cca398402e81d101f239740758499077e0ac48d0400181260b8c13f800100ce053c136895119ea03ac0e8810502d633c418e8d3501f209a46878ced0e8a0a4c8fc8d05040222243fc8495093633e40a481e71a3d0416171809304da053c67a8951020a000403380a70d021a2437a82e505ba192c0b38337042610144848245067600d424a81a2880b08fc4c642138d021a240a782e3012609b44a8810502ce0cdc67a800100ce029c1728d1509320cec00082e3012609b44a8864b0dea242411f806704250cee0e880eb0d5e021c1498971036e34140d28cf901060404369870b238e0acc3b38d2703f228d42ca8d1e84db04140b28001020a05a40a786f50c9609b445686971b3a35bc1508e3303fa017407c8269008e2504041874508c2118c3758e65077e3982136c001020a05a40a780670d021a2437a82e505ba192c19b8171003e012c12282138542198432c8a9f072605220b8c1690de601ec5dd846108c619840b88e730426165473742138d5a36747328e611cde140c2394171946a07b4808414f820a024c0af826c820b1bcc2d2810501261bcc356814f1a3a16944978597105a2dc20a7c163029e25a46c0414f82c61aac1718001068e0c74191806704fe25a46d782131cf6074407c8269052625043a2874d1c8610c48fc874304021fe46ee80eb0fe622244948ea88003024c34086890d560b8c325827f000234040a78e251c2e0d1c0b1815d067a359c6c98b231a6a13e469f8e29122e19820a7c1691c2d00060498001029e05c4136c1611a1505c604989691a39053e000815f205a0574082c9371cd9000613f810504da00040a781691b3a34d40b281691add053e0b48d44800309b40a78105014e0b8c13f833b000205c46a58da71a6a35e20b8c0eb02b21f8c3f091c7240205c41a5c1d109f6052a000c6af02c6013409d81a51a8a367473281d10b2e0004683433b8d021a244ba821302c60ce2136c14f020a024c340868905c609fc4a88cf51a2a33b419c81d101be34d467881671a3a13ec0a582258e9a1d0c0acc4990b2e10ec25f414f820a024c37986810d121bd435586af05ca0b8c325827f00d2053c1a3833d044a33d46768d3519e221b40b38d1d0b4a165c68e86611a4628d40ac8d1e844b04140a7816302d2089211cc0210851089613f8969042735446d78d351b01056627c8972829f024c340868905ca0b8c13f833912a235146ce8d351ade013403d845f020f1244730410581261bcc340868905c60414083833912a223844a0846104a2)) (q (ReplayFast.packedGroup 6 0x82c1068f6102963d3c7ad81691eca13ec7a984419ece164c2d18ab482973d5c0f481e303d6057c7ae8f5106ca3d9c7b2834f09ee2a22013c0271e9e08040544027804e052c0544027915a3d5c04180d3048600d400f824900ba0304054807b1ea610c422085ff1082009c7b58f651eba0acc24e80eb0b2e2fb466a444181a6090c00f80c1015201ec2188f53115a3d5c04182490bba07347b08f5b02d23d9427d80eb0932107446287cf0562447c7ae814703ca3a320a5c14b047e04f47b4898d0837096c7ac414b9ea60304069824504920c0c7b4825b1eb63d640b4833f05d23d944448a171ec102a67b4825d1d6900269468f6108823da4069824302a63d3c00485031ece07b47a9872f01510026069824302a63d3c7b48303048a17740e6814b0e9a447c3e987210e5e3ad422280730012106a220c0d3048a3da49468f6104860c0c2ee81cd1eca11040a98f4f09f6052c3a687d309321072436c503083904fe32783030182034c12188ad04923d5c04182b3130621b409f8eb493070c0c4568f570566020c0698243003e07340608f5b07ba01ec106816908623d847b284a709f603ac462494b81021c2a1eecf6901533ad412e80a91ed63ad40718f5d039a0354069805b1a6234b44a58303007e203412188ad00da17742fe85ff1eae48748b18f6112d2350c2528f6307ba3d9a4a5c0a91ed63ad407181cd01aa00fc40d806d1ea21c6c0f391b91ece052c28184f91ec23d942ff894f113a07be0498f5e81533ad407181ef1ea2079c054825d12951fee3fd88ad01063d5a4a5cf67095223243fd41ef8152073475a808103de3d842f084a7088a473a0f7c13d02ee07bc04080a901aa3ad46988d2d129600d40d1825d0c021fec8b184a307ba3d8a4a5c0a91d6a12740808081039a034c3ff40a981a63ad405482b305723d5c7ae820903d207947a78f51007e097440d89398606090a480c3a5070e001c4c1482b80d2008c06c8e91054a0b2415f8f571eaa3d64101882b046e1df43a389390c5e232e92e8f628caf0adc24a8656804f08fc6988d2d0bfe18047b5813f1ed2458c75a802712963d3a013c03f04ba08247ab82b301060b24016802710da036424a84b11ece077c22b80e7028121b60f68f5312023d9a09fc209059216fc01a802d003e01ec09f8f611082108c22f8f6919ca175c295816f1196338c436413f803e01ec21882091eae3dac1598083047e0b2401885dd094e04fc20e89bb08e63d3a4ddcf5303a203ac78c413f806211cc7a7813f0a0607b47b3413f9e9e13ec7b285031ece07f4016802701b212b47b1813f0e231cbc75a413f878e018401f817f0e221f2c09f86ea862308247ab802d004e26ec2ff82d706223d824ddc2091eae00d4016802712c63d842818f67146a26ec07a4a1984123d5c01a802d004e0acc7b58773146a3d9c2818f610bfe258a3b9c2b31ed60a9c7ac82d7137511ce0f48154877b0c0c03580610932039c239871b243a468c8d383bd0ee63d3c54f8f55063a44e47ae8a191ead2a7e22282570bca35023b9c06b08e61c6c8d183bd088a102c19181611eaa11ac12b877288e710fc07392b2877b126475a85dd087e189c0bf841d077a3d8c54f8f4f0a0611ca55fc8ad1ead2a7e75a843f01ce1774313800900de1c943a181611eca05647a94a3b895a3d9a50cc1dd12d126367a78f53126e03cc15e8f6900460c0c03382450bba1b0c226807b086226340b7913b08c23d7c7b083bf093210643e7911f0da6052c0a28f510a0603dc7b3803703ce16f483f8972931b03cc15e8303067e05a46568f651ea6285c4c68f60942f03ac112834a889b3d6c7b4804f1ebe05a47b2844d19ee14ac03b8c5093bb10c42288429079e3d7a415c0230bca178c7b0882b1ed50c162ee82c31eae0af47ac82cb1ed601741528305221d0c3e1618f5701060af47ac82cb1ed6017415280ed093a0c3a4ebc1dd00ba0c2c4e991eb242e4884008823c93a7002c006902e93830b242508f54926f07440e987979e9e0cb47ae42d7810617fc7b080611ed2036c06280c1018602f44e08eb512e63d4c7ac8499054e0a0412d917305ae1e5c3a18936938317fc7b08f6901b600fc222825d00e2270438d49c985020b5a4e0c9c1093212747b085ff1ed527067a980db018a03048dc91a3007e17740418d311a5a27047b0843f1a7a189c03980130e421ccc4e480b505620acc7ae8f6b0bee17f44e58f4f0a0605147b383030c1a162c1d089cd8b1e07ea4e5c32d02aa044c82849c980b61fec1c38f4f039e074c7a88f5d065a39e24e0cf53018a00fc7b4845700e6177439187250e761d0c7b4825d08ae188c6ed852b129e3d924ddc9c101b603cc75a8f5313763d5406189cb1ec2272412249cb9ea603cc75a80db018a030421f87cd0a064acc7b387250e86387c2c549c9806a03140d149c1892e12644decf63113a3d824ddc08303a20abc1278ceb0ff64444181849b093a3d6c7ae8f671ed626961d8860c9347140c3f0499f83aa3d4a4cec2cf00f203d24cdc49b22d9262e4e28f688917122c2c6497586b6413a4b9c06301e603620fbc1f70aae346c1b5917a92e3074c155838692d3020c15891ea92b325644b4896f82c23d6a4acc15d00ca126424b849d1ec23d8c7b5808d07ae227427a89590d8617fc03b8f4092d33ad40ba83231eaa) (q (ReplayFast.packedGroup 6 0x18060888f5103b20dcc1068f5500be044c057803104ee3d5c101834f0c0209bc7ad862f02ba3d8c75a8627049e1e62313c033092a11f2300c081015e03dc3c291f90eaa4a7c0c584a7094614fc7b08365a2663d8a13bc27d1f6a09da106c7d104190cc62fc86010d3d0b5e1a4827c841b00c412140af815e0a940188243015e0b5c7b582b904190536313814c85af02bc15280f700620b5c25984b5095e3d847b38f6306ca092c181868b06623d3c28181f10c4f448410a4331806202bc1528365049634c46968111022a0cc41968f5d251e189a345c43f12523ad21b2c2d709663d842578f63078e12d47b380af017203dc019801d004a00ac6988d2d0bba3da421e84190f9646941b283491b62370c35081191ea10d9616b85dd095e3d8c25a8f6709663d8405782a501ee00c4004827d1eae0ac47ae839f0d160c0c69c8f4e85af02bc1528025005600c400480d906ca09f47ab82d704890d9601582a5004a02bc019801d006234c46968db106ca0914350c5f7185d0d960198349015e0a9407b8009022a134c08c8f4f09063d447b1865d0bba17fc7b088a70b1a3d9a059cfb50c620d92057c2a5004a00ac01880091eaa0aa41578f591eae02bc6e58276815f3d541578f57054a00c413e82b71ed612bc7b184b31ec20f1c25a8f67055e3d5c15a8f5d017202cc05780f706920d6c7a88dc30ea647940ff86ff007e3ad449489088caf178c15b8257046e1df43a38656805b00c400487e1093a07d42ee803500ba1a1c0168f5504123d5c04182b3249e1cf4329862f24b63d8a016c68703ea07f40168009056e1a8404180851eae3d8c15d84ab12e63ad41278999046d1a8615b805d093a07d40fe800923d6488411e830b1eb63d7415f87808d0f07447a9462785623d5a005c1dd243a01740fa89691eae1c6c8d1813d0016004c1c382b505563d547ac86871d6a44e42ee85ff0c4e3d82343c209131a22b22c3c1dd00ba07d401f86870e3648748d191b9028a002c009852b1ed62a2c7b084990c4e25a42ee85868d0f07d4311c06f08ae3da2295c49d057247aa014c253005114167b085050bc23da2282cf61077e12642188385883247943f187f2861307d418481591ec10c2621882590fe63d9a12cc4310b2e20b424e8f6b00d20b3c7b4802306121a8412c43099ed2096c011843100d2117c7af852b06123d744ce8a3486131fa43c887b70c4617741844259859e3ad407a8259146a14141c2455589660024160855512e507be15480e903fe08dc8c081ef1ece126c67980850d0d07be27a8d7503dd1106071806e87bb020c140917286973c6420b4319910608ce1eb8232827f002415282ad12e63d62004c13f1d6a002421880c11eb605a47b2854d088e3d7a09fc009027e3d8406a845508961cbc7b2402788c213d2004c009027e3d8424b88ca801307347a980091eba07a40f281ed1e9e3a347b380271eca13e40a381e386321d32013c34b0e2100260fa802706963ad40f18f5300123d5402f81cd056a0f747a781eb13363d9a1eec0091eaa017c0fa81e3039a0ad48f59221061608f4008870a83c707d409f8f6100123d5406a8085010202bc7b18f5107ae078c0f281e71e9e3d747b389d709f2448c2308f6486973d4c0fa80091eaa3da412b84411ece01d439283198e861fca0fac0eb1ea5009e2ee813f1ec2009c75a81f508be3d7c09f8f610613227405341f5827e3d8406a842c804f177409f8f6101aa009c0fa84291ca208ce1e781ee804f00247aa82b5046608bc7ae87b1004d07d62ee80091eaa0c247b28f6904ae07d400183dc861304fc7b080091eaa073422e8f691ebe095c0208141010a0c2209fc0091eaa017c0e6813f1e9e07a40f181eb1eba3d447b38f53056a020407583191d6a10fc4cd4319827e3d3c18c815f069522262198a1a869704fc7a78f5303d63d9c2ca8f650b4610ec27b8c36863304fc7a781e31ea202040e680091eaa017c7a980eb03d23d7415a81eb1ece10c44cd413f893200247aa81cd1ea603ac09f85031ece07b40f38f5d1ea23a3415a830b129508963f184be827f3d4c24c80eb0f9a3ad43a28f5301d608940048f55069604fc18c484184023ad23d8d18900e91cbe4a78f5e83eb00247aa825708823d9c22c80750e3648748dc8dd91eba07a40f28f4f1ea213e474681f487bb00247aa805f039a46d40408f5103c607941ee444180123d540e681eb03da3d3c8888f5c87bb171c7ae431986163d72188c27d09060d245d14309913a3d8a0a5c0e91ea504fe0e681e903ca07b47a78e8d06123d9a013c1e903ca1ec47a740098012009c75a87d10295009e01f80091ea6038c02d81eb1ece07a47ae8027039a01b490e813f115a3d5c24d8968827f1f44004c13f001108363de8f5c80133d3c0048f52827f1cbc10640099d6a009c071813f1ed6002401f806d0e3646e41ee81cd03ca0c447468146827f3ad424e803f004e04fc07181cd063201b4005912e8633016c01381cd01c604fc40d91b51ea20ae40f28f5c841b052c0138319041a00244c68666863305bc7b28f4f1ea6009c7b084fb0882052c18c831d004e034c0f3884104123f1a420c1e71ea23d744448f568297009c0698243115a082c1068f571ec2052c7a78f5b02d23d9427d884103da079c7ae8f5111130d941a78a889083009c45680d30486) (ReplayFast.packedGroup 6 0x8d610985dd005202ec7a7802500120c2c8d48f5d1d223d5a109c033034602ec7a780af01ee125425884ab1ece3d8c0ef808503ea3a1c0fa80bb1e9e017424a84b11ece077c05784ab1ec602141c3871b006613e42158f6508ba11847af8d111d6900a601484b11ece02ec7a7849503be07d407b80af09563d8c042870a805300cc891843106a2447c39083091d6a00a47aa82131eb2052c4c542138062084c15e82d680530c2475a8351223e1c843a59181086202bc01482351eb202ac109430986a21d343a184611ea63d941848f59042615544584235886202bc4b6823500e100a61298029046b001c11a435181763d3c343835086cb163c2c5435181763d3c07b8144867717fc333433184ae09943fe421381763d3c07b821305820af415f82bb1ed63d547ae8f571ed2178c4d791810e96340a186d18f135d084e05d8f4f015e03dc012802b001203644b980db1d6a3d4c0e881450e16447c00187210c4505ee04180bb1e9e02bc07b803103ba05ec7ac82131eaa0af4169870b05af12747b585ff04890b4e15e826f806224e2109c0bb1e9e0774041805d015e0c2c1378495096212cc46b8f671ed64ad469b420d9ed21f2c8c5417b81763d3c0ee808300ba02bc01982d31ec608347aa830b02f6084c24b91ea82f7125425884b3221e3d9c0bd8f6a841b08347a88119022e02ec7a781dd00ba00c46988d2d06620b5c06b8495096212cc125910f1ece3dac181817b82f634da16bcd2d1a6208347a8811702320cc41a842d3841a3d4408c8117006634c469684ab05a610147aa42d3895609be05d8f4f03ba02bc019830b04261ecc1c44213a442210c4d7420d81ee02ec7a781dd041a062c29f826f04263d541858033034617744d78779256a0e0c7a9426f896212ac7b385431ec5084e05780bb1e9e077402e8213221e1cf4019826f1ed60d442ee91331ec618bc32942778606091a109c033092a084c137c5ff0345084e7b584a306c9083605d8f4f03ba020c02e80af0eaa235c08a8f5503b3125401981a30bfe22c208ac75702f64aa43a9922104060c2c3fc823505a61b5a05dc03304263dac05d8785041a084c7b582c11eb20b2c7aa8115059a3d740a580af1eb6057475a833b00ea0c347a9411584a6210205dc20d04263dac1658f55058e3d5c10182c11eb2052c1668f5d01ae04447a88115022602bc6988d2d0bba17ec7b08f6904aa076405d8236842708341098f5905760af47ab8f5504de1dd413b85dd05ae46a213bc26f041a084c7ac82bd1eaa017c0888f5104ee02040578627253e080475a80e31ea50d4601981a284df04447a8820d04263d6415f8f5d05763d5c1a782bd1eaa080c13b80d7015e03dc01991f9234a09bc0c5862f0fc1084e10680d7022a044c0198d311a5a084c7aa83511ec2101619881a286a3084c7aa814b04023ad425383511eb604447a88277010202bc0188323048e177419d8e9c86a3097c7b442138e5a084a188c0750862448a109c49d00be052c13b820d02223d4404080af249e1e548c082131eba1fa47a9421381ae030c1628f570406103c1098f6084ef04442f48f50842700244158f68841b3d4c1a88f6b093a04447a881cf080a09dc7b1847b00560094004821301b2036c1068f5500be020405780f7006600c446b87550f320c447ab4405880a3d8413b848b9ec6177444e440586a23dac23d802b004a002410980d901b608347aa81111ea202bc2f584a7080909de2f68f6106a23dac251846f08f600ac01280090426036406d82771eba08347aa81111ea2045405780f70066068c2ee84fd09163d9a2f6c3511ed608347aa85eb0bd90d4610982771eba045408980331a6234b48e985dd0bf63d841a885ed88f600ac01280090426036406d820d1eaa04447a880af093e101620285e9839e3d4a202c40510f113f602f808103b61ff446b83030eaa0e7c1a48dc288f700ac109820d1eaa0d8e3e58f6886a311f47b142e9863e3d6a109c2771eba08347aa8111022603140fa821306a21cb47ac8f5b17ca0ec41b182e886a307d41098f5702223d4408a83511ec212c425584b31ece15847b18f6b0a8618bc5604351841a3d540fa82131eae080c24a805f02223d4404080af01ee34ac69786011ed612d42578f671ec6076c2a1868b078e235c8f58427074a1d548f282670bd217b46e1821508f60d4427e862b22051806101849502223d44057840f0bd61df43cc87d303b618047b383c7095a3d8a16bc96d1081084e13b8f5d05ae3d6c18f821285af0b5c2568031014609f2300c4950c010b5e0888f51010202bc24a820d1eaa017c46b875505ae3dac8f591e501ee00c47b1827d0692370c7b384b11ec217ac1e38601880a106216bc0f7006212d42578f671ec60b5c6e1427782223d4408980f700620dcc30087470eaa09dc25a84af0f623d9a13bc7470eaa18040fa81111ea20dcc1068f55022a044c01580311a6234b43db85dd0bf63d847b487cb04ee07660ec80af01ee00cc1a787991107062c24f87e18a7e120c7b147cb8012095412b8f5912e63ad23dbc65d0c011ec67b18dc3069e09da3c2c9631ec11d1e30081f502223d440ec820d1eaa017c0408115022602bc6988d2d11ae126424b8f611ec617ec44e460183ea180213bc2771ead18067b5820d1eaa1804397c5e31ed1189e25384a31379)))) (q (q (ReplayFast.packedGroup 6 0x68a055cf33014b3d6c035c30306460c747a785871eb90176129814b243a01d2014cf4f03ba171a012c03300523d840128f5100ba1254252849f01563d9a02ecf53023201ac7b5811503ea017405d8f4f015e03dc0e88e8680d702947b3811903ea01740148f6101763d3c05780f7005600240358f591ea607443e68eb512e612b47b180851d0d01ae0148f61022e3d542f581f500ba02ec7a780af0e5a1a1c035411980ba045c7aa80291ec202ec7a780af03ea04647b585eb13ae3d7415f89c11eb1046602e81171eaa02ec7a780af01ee0b341638f5d1eae07741858e2080bb07d405d8f4f0d0e045c7aa80291ec2067c7ae805d057e0b141668f591eae3dac04182030bd61cb47e4405d831602ec7a781171eaa04647ad8303033e3d740148f6109f63d9402e80af001247ac90e81f1042608d43c08f58846b094c16d4213822e3d5405782d683e308c420880750e21067e05d8f4f022e3d54185811981763d3c05780f703161c2a055c0ab1ec5045e0528f67022e0b0c7ab82cb1ed6020c05782bd1eb2052c05d8f4f00ba0b247ae81dd084e099c08c83870ec6035c0048f53074607744e68584823300947a880291ec214fc2ab87db1ec5045e0fa80251ea2046408b80bb1e9e02bc07b80311a6234b40cf8eb51ea607440f88f6b0d42045412583030e1507c60148f61017600c41218f69131a00547ac419f81763d3c0fa80af01ee00c40c587ff03ba3d740188212831702947b380251ea200cc0428f6302f712b4055c557090502960fa80291ec203dc05d8f4f014a077c28180af132e485a052c0a51eaa0b4c7ac814b060602ec7a781df0062091c1828242814b05ec7ac80291ec2062c7b585eb033e02ec7a781df0a0600947a880af001202ac04180a513a63d5c4eb83031eba3d6c1d8835b0729067e0148f6101763d3c07b82bb057e3d5c7ae830b061a07c2055c1f50155062e0bd8f5901763d3c0ef80291ec2140c05780f7058207d47438115804a3d440198031010602147ab81151ec505ee05d8f4f03be00a47b08503015e03dc0a58f5303163dac743803101063d5c0bd8c8c8317052c05d8f4f03be00a47b08503015e17ac396806a82f700947a880291ec202ec7a780f706920d6c7ae830b03e2067c1c14115895e09f40cc8482815702ec7a780af03be00a47b0850301ee3a1a035cd4f10de107a012c0291ec202ec7a780af010205ec7ac814b004a3d9c2528ec6804b05ec11a806b017605dc79180291ec2009424f8f6304da1822012c0ab1eba00ac0bd8f59022a0094004814b04ee036405d8f4f03ae020402e80af01ee4a7c8d2830906060e7c1a4818b0a7e1c1a184c08100d63d5405d8f4f03ae05ec7ac814b046a17740148f61015e03dc90b8f5b0ffa13ec1298f6505b705a475a40ab82f63d640358f5501763d3c18580aa82f705ec7b5806b1eaa02ec7a781d7010200a47b080af01ee07d424c8f5b1d8e1c2c7b38303061626947ae427782f63dac05d8f4f03ae02040148f6100ba02bc24a84af096a109c7b18f670fa60b6a11ac17b1ed602ec7a781d7010200a47b0805d015e3d640a58277084e1f4c11a84af096a3d8c7b382db878e140c3458416846b00240bd8f6b1eb204540158025046909de7ac811502f63dac012802b0012125411acf0701b102ae0a580ab005212647b04115829605ec7b5806b1eaa02ec7a781d700523d8405780f70066035c16682c71eba3d5c185834f022a220c055417b80d63d540148f6104ee08d40358f5501763d3c15f8f5d061607d40bd423583ea00a47b0806b1eaa08d413bc4a11eb108d605d8f4f00d63d540bd8f5b06163d7411a826f80121e020bdc02902f63d8211ac0291ec2129c05d8f4f03ae020405780f7060607d4385406b806201ac11a814b17423d6211ac17700d608d40188277015508d60148f610176009401580310012125425384a51ed63d9c165824b01b20bec08d84d30e0d084e3de824282f7129c055c0bb1e9e02040eb80f7015e1c2a035c0291ec2126405d802902ee01ac16581f50bee3d3c0eb80811ec2017405780f700660074012802b006200246988d2d11ae447c13781f11ece12d42c684d322ba090a035cf230a92180c34c811a805302ec7a7868702f63d540558eb512da02ec7a7802906163d7405782130bba01ac1818f5b046a3d641d881f50f323d5c73b8f5101020b5e0ff83a4846b02bc0a5806b042617740558eb504a61e647ab80bb1e9e00a41858f5d0606248c11a808107421dfa11ac14b12460b6c006919d0f2105ee0558eb500d600a418180bb1e9e01740188697115a090c7b48f591eae0b240a5825f1eba07740bd910f06ea1e5447740ab84261774014830301763d3c0188f5303a208d40558f5c846b08d405d8f4f1ea607440358213004a00ac004842300f23da406c81f5059a0afc1648f6b1eb209e47aa42358066007441e41d9818a448a035c1d900d63d720ecc0b704261774014830301763d3c01880ab86163d54187824280d701ac75a8495004a00ac00480ab01b20b3445840ab80f20c6424d8f6680d701ac24a8029060600ac01880090156030c7b4825f04ae3d648e08f548157090c4b68f5480d701ac055849500660c42035c06b092a00a418180bb1e9e1c6c8d3849d09363dac7b381d91eaa3da41858257046a3d747ad89a501e9) (q (ReplayFast.packedGroup 6 0x3da2038c62f0f11019645682a080bf10fc039402d849e07fc01f8073044e1ce4391400f801a3ad400785dd0156003c01180090bc617947b58f6105820a72007c00d1d6a003c0338f5504ae22f4007802d0d8601a4033860b00ca0ce47b0800d077a3ad2016cf5b001e00b4067826e805b003475a80671eaa095c03281f51eba0ad4014400f801a3ad412e800f1ed6008c0068eb50012017c0168f550c0e024c6a680d91eae07d415f808323523d7491091a70e3601d40068eb508a211647af8f651aea12746ec8f66805b017c0078f6b004600248e0802d1ec207d4038402d804a12c42128f67016200e488e823f005902c60068eb508ae01cc39287430fe63d4a02fc00d1d6a017c055c0ab1ea9029e8b1824480e3003475a8445007e125401280091a8601c47b1871b095a468c7b3841d10da25444d1405f801e3dac0068eb500120adc0498d4d1eae07d48d491a70e36029c7b084a700bd029e0068eb513ba00343404093801a3ad40ff865680bf111416c400f8046003475a8009058203642578f6309663d840bf87d30e4a115c0fa806f001a00fc75a400d8012018c7b4802301263dac02f800f001a3d64160865901b10036007805f0bba00347b080931ed63da401180630012126421e80a705960364257818b1ec61f8c1e388be801f3da40798f5904b6017c0498f6b01623d542fe85f71ed203cc7ac800d1ec210f424c8f53001234c4696800f1e9e084c41687e70f2a1fa44e58f5c801f02c47aa8f6901e63d640068f61087a126406d805f0bba01847a98063004a074408c882d0fc61f9c3ef91e50f2a10640cf841d0fd2003c1e38f5f1eba0e1c7b1804f143249c208cc0c51ea600242c785950b163d9a058c00d1ec23da421e849901e63d6406d80c50186017c2ee80231ea61f2c154813f0161017e0068f611ed2008c7a9805f1eaa179408c80c3018a036c07987cb1eb202c41548499087a04fe10990ff10f104660068f611ed2017c7aa85e501263dac0118f5300c600240538f59058208cc06c8f63093210f425a83c7070a3d9a053cf55001a3da4011806300120954053811901b1029e7b48255001a3d842f280931ed63d4c16382cd1eae3d7405391a880bf00347b080931ed63da40118f5300c60024165880d2272324449b8f57003e017c06c807b08620f2c7a980931ed612d47b3859503ea1254041800d1ec2018425f899b0fca0a9c3998f5903f60e8459f405f810600347b080611ed2036c0798f59054e0a0412d849922e5003600680931ed6017c2598079085900360498f6b0aaa3d647b485ff1eaa09542ee805f1ea608047a7899d03de3d942cb800c80bf024c7b585551eb212cc7b480231ea6018c00480d9054a0b2c16382cd1eaa3d5c7ae82550406017c2ee8237014f48843c887e880bf3d4c0498f6b059a3d740e982c71eae020c2aa8f591ed20b2c7aa825500be0a940a587e90f1a0e1c24b8f6307ae258a049cf69012617847b085e31eaa177405380c310a20912053cf69012617742f08f61093a07d42f18f5522723d5c15980231ea6002409f843108be11847af8f650b2e12fc05387e709561e548e08f5904b6272209fc07b1cfa08e204ec2ad23d5024e3a2809313a202747b08f69087a07d4253806100463d4c0ac87e30e86479420c841d078e13dc27d8f631ece3d3c0fb84ad027e109a049c09d1ec23da400a8f5901e610f40fa84a70c9e008c7a980090c0e470410780931ebe118c7b281590fc6479420c841d078e13dc51d8f62812702747b0864f0c0e083c7b48023001200547ac80f323823d4c2828f67095a024a107cf69002a3d64079844d00f5027604e80c509563d8c107864f013a08d47a984b11ece165411e92650c961924592821b197d08d67a984b11ece165411a8ac7047b453c2d0423589563d8c062820f88461534757409d9ed2027420d8f69004604fc7a98063001203cc6a6897323823d5c15f8f550106080c1008f5d00be3d3c0e9830b047a07d4910852a813b3da40118009013a3d543b78f5901e6470204ecf53013a3d9c1078f5d04b23d6411a87e884b302747b38f5303aa12a47b48023027e018c00480f31a9a3d5c0fa8798841f12a47b480231ea6002437a8f59057e25ca04ecf69004604fc7a9809d016e074c0e78f5d041e3d4204ecf691ea602747ac814b046a1fa47ae849d04f108d63c892211f0d02767b48023027e018c00480f31a9a25cc7ab82bf1eba0274185892e813b46a43bc92b50eea1f5c0798025001202741c48f5106920e6429f85571ec6128c1e087dc81630aa424c843d0bca20b43f191e5244224f2006c00d1ea60744154805f1ed2052c011806308a6266c7b3831900f202c424e8f6b146a09647ae89110fcd02c6154805f221900361548f69010a02c40068f6307ae12ac11a8f6508a620b43f19221108608da11ac085004e3d8a0f8c49903a210ec27d81f1001e23120f8c43b03e108ce25782c112e507de7a9800903aa073c7b38f51095a07dc4fc42139ea6165c48a41f183a213ec1a5419f893210cc418418b9ea6126425a8f671252165441641199ec23d5415481f5092a12847b584b51ece1a2c4cf88e110f1045e7b584b51ece01840fa849504123d5c153899f07b904567ac814b096612ac7b58f63048a08247ab825b0f1d03de0ef81e10f2d02ee25880af8466) (ReplayFast.packedGroup 6 0x129c2f5880884cf020c90d42658f26410212fc475124e18ca05bc5a9016d097635b82598d46497a12ac6e105e6213211ec519236d08de0f5858a846b118c1ff4067896a0b340f68235046e022411e836f0396019c88d88f7096a0b3411a81ed046e08f41b780670112446c9188193067e0e7a033c2cd03da08d411b823d03da12d42c6806900ce07b416684b503260e7c19f92a3180e474a11ec2cd03da08d411b84b50736064c2c6423b89321f3211cc1d103f108de0e382751dc108d62b3856b0b1108ce34d82fb05f20fcc2eb419b833606840f385588453074446a422796b608561f78b568427449410983e91539084e1f79124841f0d9c1c583b6840b113c102921f088108364389185108d0826042828684031c0c33985d083ef0fbc41141f59f7e1c5c2f841ef8c8618fc66b406d86da01b20c5c10b033905c60b8818b0a6646ea0eec3d90855062e0b88569097614cc668417182e215a46678531240505c60b8856514ba1594287863f08ea14c46218c930d6a49cc6c641718ad205c40c585311895062e2b281710a1e14c462188f9187905fe551861d18a105c62b28a5d0a1e12ec31f85690d46407c566414d895e3a5a0a5c64b11d905061ef8480827f1aa488441198232225412e82510b2a3c0208cc119049e410c2ca909082333bd42ca8f4c822f14ec08ac6c10af903de0a982f723ad02ee3258db8816f0fbc4d640b586e20712058c21f158502be3258668815b1a3c34e833681570abc3cc40a987ee13bc34c85d6814b181c48d8421084611f2035c36b00d5027630e8ab481271454933406b9c0201ac322407386e201b63258f1480d73f1482c405d9eda3312014c1ed0b1500961b586e50d5e0f6a00ac69b0d1a0cd2007c0e9013900360f281c0801703ac674400980a649c2003c009060600a47aa80151e9e001c0078773157d00260148f55000e00547a7800f00121dcc7ab400980163d740148f5500e600547a7800d1d6a003c06d80250012082402e8f51007e206a005c00f00e600547a7800d1d6a001c05c80b501b60ae401f8f6b00da1c6c005909480bb0d6c7e7862d0732159c0b84029801a3ad47a9800f01b608a43928743000e02e406280091ed2115c3f984bf06ca3d9a003c00d000e03d4007400780ba001c05b80151e9e003c06d80c5018602f40068eb5093a3dac24d80291ece3d547ad89a51eba0d8c888405d800e02dc00a8f4f001e036c06280c3017a003475a8303005208347aa402989323d8424d849d1ece3dac2ff80ba800f01cc00a8f4f0d0e01740038f5500d600a4007406b810602047ab89751ea1001e049800f01b601ac7ac80a507424214049800f01b6003475a806d0152000c00340a58126017400a8f4f014a1a1c00340a9802a1a1c7a7400780d63d6404980151e9e003c06d80c5001a3ad402d838723d646d4644871b2442001c03a8237086210442ee842d1ec1029600a8f4f001e036c0068eb5010602040568f571ea210e48c5406b8126017400a8f4f001e036c0068eb51ea607448c58f5b06060ec4035808301021e0a035c0151e9e003c7a981d10053036c062800d1d6a016c1c391b50e36010403a802900d63d7a049c00f018a030c05e836280d710fc7b2894f1ec1017600a8f4f001e036c0068eb51eba0774035805d1ea901ae00a8f4f001a3ad47a9806b0ff601ce00680a880d701ac7aa800d014a3ad2035c0151e9e3d740ee800f01b6003475a805d92da4442014c45500e90056012800902aa00541748f5c802b00a47b08025001205544ac830300ba3d54470800f01b6003475a82b51ea6074c21f801480bb009400487d102a900a64b78f65004a00240aa89590606003c06d80c5001a3ad46988d2d08aa3d4c0ba806b063e0c9c18d8f551eba16d415a81d30bba00561988f68801f024c7b08029001e12c44cf8f66801f024c7b0800f002a3d5401480731e9e07747ae800900d23a447ab82a9029601743918795050901ce0498f61001e00547aa82a9001a3ad4129802500120554181805d0e36469c11d85dd015d01760498f61001a3ad400780151eaa094c0a5807300ea3d7c218886a805300a40498f61001e00547aa82a9001a3ad4129814b00ba3d7c020844b02820994042848a80bb02c47ab808b0052024c7b08069001e00547aa82a9001a3ad4129814b00b600241e7805d23d602147b184ab01b20b1c7b580ab0bba0994067c43109e902ae00a8f550e5e274202ec0931ec20174891805d01263d842558f63010a10ac2ee80aa816300a40498f61001e00547aa82a9001a3ad4129814b00b6020c3cc910f23d6177439e921d00e63d7c1e7805d1ca23dd47b186551ed501760068eb5001e00547aa843100b901ce020844b00e502ae014800f002a3d54154800d1d6a094c0a5805b120100a624d8f67001e00547aa82a90296003475a8253015600a47ae80931ec201a424e84971ed63d8c0468a3481570094004895902a9024e00780151eaa0aa40068eb504a6052c21f849911c20b6200ac01505961544007401580ce003c167800d1d6a00247b4802304be115c06c8093022a3d8400a8f6b022e12d4257824b1ece3d8c18180f712a2140c0a68215000a1f4c392805e81273da400782cf01260cec7b040938bba003475a8457001e052c00a8f6b095e3d8c0bf87d30e4a2712007cf59001e))) (q (ReplayFast.packedGroup 6 0x1f2c13486cd10ae1fb401180a301660cd40cb80d900f20ea42fb8a8b08ce0f8c25b84c109b60bcc3db9186896f1564379869e8753008c67f87d30ccd0e460bf80f505ee1f2c1348d090d9a215c40187ed016605dc3de82b500ba1a0c0498cb4859b0b3400b43358cb2108c25b42cd81b21c5c16642699a12027212bc811066903d60bf8d0901ea078e93d809d03c31f2c0f78e0481eb05fc3d38d09013a1b0c3e5830300460bdc05181e106e61f441c8807904ae1ec43de87cd236e215c42a88610fda1fdc3d483a707520b3c37880f5056a078c60384670d32014c2b081990ea9078e3728431081617ec26085090a1a13740f182688f63181434c914f0f610ad6558861d18f9095e0bf8a5d00461e9c3e88079072602743e58257013a1f2c3cf86cd10ae1ef45668ab115a61fb458c42578e2e40920f0c6c301460bdc372817f0f4e342404e87cb0bba008c47e833d246e05740a986cd08d611b43ee885710aa196c3f687f701b2036c0f085fb09821e5c1f184db18b2046455241e19cf63aa47128e9f1a3a078415a82568fbb008c3028cff0cce16fc1ae87171d651f6e1d387cc813b02743de851918e91f5e93d8e04813b348428a851f01391f4e1ae87170c6108de361823706791f461c8839301b11bc637886688f9b2a5c30e8c208f971ad43decca50c3a2aea310c6f50e11186e2df86990b7a04dc276417f82fe188430d43c183ca0f0230dc61b15a51ede31f82f28f673dc427647b18ab2156c05192148f4f196421186068f3307b406c47978d86130434c869d180e0cf4205813d0a191e4617d8f9e8f1f146455b478d8dba335a3c4c6dd17ed1e1e08e897917391e1637b86628d131a2461a4783843e2a8a3c0c12522b508a601f82288eff0bdc0f581e701660cf23bed1e706791de635290168eeb15cc43e46f58c861bd22a5c8010a951dce3b98489090a3e6a3b9d0b709223e723b7c3e30c011d5e2b68ea48a0b1ad412c4019803214121e0c019078115d600c8574826f006409b4459803211621c1c019070508ce00c82328eab00646fd4009803200223a6c01918e51d2e00c915c8e8f00646e94745803248aa193c019064d1ce600c8d9a8e6b00646d8472f80323fa21f9c01907e51cb600c8e908e2f00646e54715803228d2388c019227d1c2e00c911481b3006406c4037803200da268c01909a11bd631f8c4c8daf1a2c70245c592fe3ec22e1c5c50b86173419846a19be619bc7024381870245d2345c6dd18a9191634e86448d13145461e468798660fbc62746858dbe4412340c2ed023a456a33ecf49049e423232bc4bd2341195626183308c6b102490346338aca389a1a9c499082d01a63268fd080c70dd494390fa80334894034806306a60062316c6df0e0513e627c900c860b190c18246238a2a1c5431145c58b8a37ca315c1d503f1189e2968e5a8b3b15a42ce46238a2a22ca304c4f9201514a62b4852886371acc35b8a8486030c6c18086770cfa38c22ebd1470d1a175a300c56d09e5174e346868f0a5e174a2fec6490a6638da054c531015117c6177884d0bdb169c60445e9809a01ea2e3c92d18b5072e37b81ca844f089c1f48b668b13404c8318fad1a6a3f9a2c3c59720c507060e08017073107661e7845f03b1161686e843321d1067e134819f0e99027e24e809e8aef0da41ae43898d6a0e2227cc5770a0613e48684577a1a613ec86b4575826e13ba2aac56b01690f0634c83c08aa3127425f435786861b041ab45498dc22ffa2a3c4110fb114ae6c88f4c89a70664269811a8a0b022c79e425784ae115c34444fd97562f2c2088bbc895315cc61e44a786ce0d72251c0a30675077e0ea81df1fe912862c88e22892b086c10f8af08917013c203448396f614545b6447b896a1992239c31b0601116632685db24de0fca228cdfd2169113e27b84f9201111360f384ad0f4e00cc8f644458d221a6c3024439898e05f412f44378df62eea213c2fb0e6910968139098883f1a942ba441d8d46476a20dc6b30c2e1b2a153ca430a3e289a133c2a701d2099a207cea3149510162d785f087bf0d1c0b7429986d20db4941829887bb00cc010813a87b744d440c43cba4ea2d3a1e0c11b1bf50a666f1829886ab0dd41aa43bd824a45fa158c2b5056241921cac1771c11044e089847287131adc5e143858d7a2f6a09bc12f026e00da1c1c1511d950c360e7830c8703190c2bb4321839e0c82102c041040907c607581f082b303ac0ac40e581ca271218cc03106310b861b782e084f7170413d425384a640d21b2c5310575077634281dc822f0d0c08b4363893222221a8c08723e50d3e06e894683870b8c0e1434b807636b2141c4f70505081e0d382068623192c188433b8aca373a04fc0e9013d0cc63538380864f0dac54c43238c964a2a18dc6a71bd10c6600e8b3c86230db4935430f8c7a18d217cc2f916fd0c3606f843683af075c4db430980a60f44201426d856e09b20eec68d0d361a4c0ee42c985920922182c3ef0a3e38aa179caad0c3a31e2174c71f13b21e1c242854685b714c470942d98c963f4216bc6bb1f7d0b4e1738e4a859b01e404c80f4858f11b4422846a833f1f4c0cf42c386de492a15dc13707f213ba14ec3f109d50a1e290880e850b1ab448c42818c764a2213cc6af1ccd09de30c8231210d09be25a903c84db) (q (ReplayFast.packedGroup 6 0x14545b942f382fe0bcc294847304421e3c562447394ee146453942f389ba2b3c5ce89f305e60bb409283ef08e5137635186dd0e06450426e8a7104422aa226ec4dd13e23b7c53c44dd8a3e143c1108a77148a229453a44d3888a078c7534445808a111425cc045139d111653682211505078e36e91ff0f1905fe0bf81e282eb1a8c0ba86cc884704940da43918d5e19fa1c1c6470c7e2c320cac195127d0d4619b86a082ff23940bf43378cea136a196c6e10dba2c0a096d13902590c9635a8b60859b16dc7e583cf16090af636e8cda832f1b7456c412d848a0af414d4045832e011409682cd053319243308337096a3422119c9f70c2e293a0c6c3f716a104b602282cd032e0a643248325065a17542dd868d0d32008c1198151025a046c0c6818f207a035c122839b06790ce61228c9110e50cb632480230bb61cac1f94299859a0114324829905870fdc29882c28533065c14c832986520ce428c83508653147c28a8c970c2e2ad214cc32901aa031406b8045059a0cb40cb8023046619242ed85d50e560f8c1fd8d490d1a1d1c1228151067a0dcc1cd916907221b3414c885710c20a8c3f687a9059e0e0c1d38c0c878318fc63343b582c611b21c8c6cd10ae1fb402280230baa1d1c0a883832472201c702438392c21384459811d09a62dbc5168a2886cb45a419a435198de185c553433998ba185c55243378c9240f219ad27b1aba3812196c045032e0b34192c33f24a60fec324832518110ca60228649032e40f2192c023033e05443a3431f98ea1464631431d9556147c91c42eb8c7e2e72166c19703c50b0e1fa80230bb21a642dd8574833f1a6c0cf426987fa1d1a0cfc68d033d09062b98cca833f0ce40cf8336847f16ec09b4237857a0c920f1caf7212d067e61591ee832f23940224175a492215a0a9c5630df904be37087888167035432e4045808a017602e8ad30c2e334a056c5190f790176307861d15ad0116022833f015a0e3c09786590cc21bdc02e8bbb02fd017602280ad067e0e3c09786590cc218ec1c5805d013a1f2c3eb40ad808a0cfc05683b7086e05fa056c6c3008a0cfc05d80ad06ce472a056c05d008a02743e580ad067e008c059871102a61b0c19b82eb058649ec35182b50f7a130c2e181e281eb40cc55340ad808a0cfc32c8cff076d0176022833f01ea03541c78153076e017419980ad19921bbc2ff817f0a620e4207ac045067e1b0c07a812f80461c4442d83ba81eb196433086f702fe008c29884230c36180a059c85b076901760118cff0e8a0e3c1db405781822dda022c0b302fe03d402281ed04d207b411b819e808b03d40bf80b30a62008c02b8045047e2a2c196831d08ca0fc409b816e808b05fc05980f500ae196c32c853100460114222846b180e182c3aa807902a204bc1e080d8808b05fc05980f500ae14c43578023084217d40ba81e501a244cc02e845f174a04dc27182f9008a48d202ec17f016603d402b85f502ea054c2108d0906e614c4361802308da01dc39c833902c613cc37b8669059e1ef402e87bf0fb505d60bf80b301ea015c32c865b0a621abc361802301b20e6c03c86e505ee11b434f84e301ef05b418f817480af14c407b83290a6203dc8b386c300460e6c333819f00ae11ac4b984a3032d067e011853101ee199c8b386af0d861e9c30289730d3216fc2de846d06ca0e0c09b816c81ef1b0c0118241057e18143c2861a81eb05fc05985310046067c07a865901ee07ac1a88529252e11142c1823f0bee1344371839081eb03d41208667059a08de0118241046d067e0bf80b30a62008c19a86590972054c1a8924508ca4a5c1f88f95047e17dc0cf44b982fe02cc19a86591a12196c29886af0046036403c846b08da1084545835107f23e541c187cb0f7a017428c823d11021e5a222c53100ee0fe4234435188422a2c7fc869d06ca1ce219ac17f016611141208329088a09048b385310d86008c33380570c0611ac30d89730aca050419a4057847e090421084230bf204dc1a88973033e0fe402b44458d86008c30284450d320cf41b281510ea912de0118717015d0e46357802308ca49141f8874a833f1abc268874a816702cc0bf819f03da0e44134c65901ed08de33380f7018a0ea20cfc237047e02cc2b8817f0d86177418183910cb22a2c07b877f096e02743e586cd0f7a09a442b885510be0ad402e87ed0fee1e2c2cc84c31cd622cc0cf850a896f030421b85371126169423286f71a9219a41919192872308dc12080b300460e4406280d50cce0ea6656870a872305fc11b80b3048203dc194c667059b03041944237816608dc0f6817f0f4e03da11bc17f0f4e02cc2b8802301ee07ac7fc82fb0c16102c210873900ee08dc04e82698f7a12e415a42378a6e224c902881902d903de2c5858d0a6e229207ac7a7088a08dc8a78bba816705fc68480f704d20e44051833502fe1f2c1348d090d9a215c3f680f501660cb418e80230fa201e43de82b52096017207bc0b301ea09040bf80f701aa0cd4051839a81ef05fc3e5826911261b3443087a901ea02cc18e837304821b0c01180f7201e48540a58e1d0fb503de07b82cc872349ec3e586cd10ae1fb43de82b500ba39d445985cd03c72e5c5168a4a832f196421183350282180a059c17f1a12078c07a824102fe1b0c17b83910dca) (ReplayFast.packedGroup 6 0x2b245058c6123ea2fcc2ec856703261b121c0c64d0d6e009436588570fda147c79f8350860b1adc36588570fda49541a8412f8d6e009436588570fda0cd4052830503de04ba182cc9901263302097c6b7004a1b2c42b87ed060a3284735811d1cea04bc8228d60866b029419a8c8506fb1b1c1214335814a0cd46388c5f04b62e7435b80250d96215c3cd89791cea047437091cd208a2f8219ac0a5173a04d435b80250d96216435181ef0c5a0cd42878e2f19750cd651e927b208a2972195c0a5184d0ca628f84c51ee60c8e8ef870c863f169c2ec41098116042218cc89302050bf61768780851f11d414742b398fa1454652428f9c5a0a3c6ab82b30cf50b0e862839521690ade3a38c08820f04d41b49279020e04da0a1c37d02860c5215ac3e30c650aa623a849282730bb409c429d8d960a5642b818b8d464922083c2fd04e644ac083818a8523159420640a5804a029209cc7ed098622cc8ef884c814b18fc05240d1899a36d406840a58d6e1b7412c4063804a018c09c82190149018e5338063151d097e56782191659096e3218c7884a331e410f8aac82731adc389824d185904c609c81310e8d090e1798102847712ec59340ab844202aa04ec09d148d08ce2d78651082a17ba105c64716050826354924884031aa495040ed81da15420ffc6b5070907de071823a82270cac08941f58dba367a0f1c6a50401078635d81f4839b016c744419580c208220c2c64303ed05fe0ed857a82eb18fc12f40e981d225c2005c1d50015043e35491ac81833dfc27f40ad91761d32055c06317ed02961ba8b02813b00941c08a2480ef192c13c40718d12146c2908c6280bb1a8c38182590f7219b435a86b70ba22efa016c02d02ea2eca016c51f0a322ec2012c0ad02fe00b432582c3004a0172032c1a90fa9009605680bb005a192c0bf92910bba1abc02286c7068e01941b8856d03c6009423983971cbe01c2012c02d015a192c012806480e3043c325827f10b601c2032c045015a02ec0c28397005a192c0bf929108e61b1c1a3807710b60a547cc80e10522424c0328659096e07342ee809d20de09440558489093242ac92e90a8813b011405680bb030a0e5c016864b02fe4a4423986c7068e01dc42d82951f32019432d8659048600d423e8489215501de0328659008a02b405d8185072e00b4325817f252211cc36383470bba02741728f15241642ac03b91ab0569027613f8071a13a082c0f080ed04b641bc0fe809c80cb011405680bb030a0e5c016864b02fe4a4423986c7068e199c0528045015a02ec0c283970d8e0d1c016864b02fe4a4423990b3093a199c17285dd0046019403891ab0e2e41bc7cc81cd056e09440ff807f01c20e92052c2dd2166192c948801f01821a5c05290aa830b02b41ef82e506d21b9401686af0c9605fc01181e30cb2043c38b818523560a8413980230a6206542748421026d065629884d109de0fc439a8195006d06160bf802d00ef0fe4298807708d9030600f83f904fa1a5c853909320de173c3178251159d0276154884e806714c42768531053a04da016c0c1015a09fc0bf80450d8e008c05d8347030a0274356845924de007401982470632120411980d701aa0e7419381790812011406b80d5073a1704929832907c601148cf86cd10ae1fb4016814f111a185c814402d886242b48378463005a3c6a15ac4891f3108ce15a818591ca027606081850a1e18dc04e420b915a0a6a0f1cab3015901c63338023015a1c5c16e85dd017609fc02288ad0486082c01a81fd020e11f42398397215642cc849849d00e10786646829a830b078c0f041758a2a2ef209dc31f0a3e40aa060c0ad0276030406284b6827705fc09d80ad0c960114032802302ea0ca406a870b0a1e168a0bac17f015a008c0c28459003a46ac022813b0c9602ec363834702ea19842578537180105d602280ad02fe04ec1ef82cf0046061422c801d235601941918045015a467c05d86cd10c21ea41b4927b1ae208cc0ba83ad06690c8e02280ad02fe02ec363834701ae03541ce802308b200cc00e926f24a60c8c3a6872f09fe062c89d43df815e02b20c2c045015a05fc09d805d00cb035c32586590f4e33fc121818500c90f7631f8cc0866b18fc54a8617184504ee09d82b5815a192c81e413b91ca02b4325817f008a1b1c0118335068e0ad405786610a6e40b4684871703d6442c1ef817307ba01dc245813b021a119215ac1e3008a0e2404e86cd10ae103c15a87bd145a300c31185cd172d0cd605d80ac84df1f642f2807d95ba3b2403e901482eb01145eb8617150d02b60bf80ad02ea2eec37b8d0904de19820bac17502fe0bcc056805c85e70fdc929417585e605d215ecbcb0a3e2ed20bac0ad1aba01148cf8d7102ea320c15e42f3865202b60bf82f3112605fc2228335252a02b42e344b98c921ab489e442188421192222c2f302fe224c4728444866b0114179801707120cd2222cb0905e6005c93d809d08890eb61d383ad06ea07cc5fa4473808a052430e87cd08e60dd45434473952218745fc42f391ca2c2417984730c3a2cc2239c4730d6e279c5328a5714ce3f7c17686dd02ea24d43ce850f023a297c7178a6114c511ce0228afb0c3a2962222c0451c0a1adc25c8a8685e705fc269844505e6187410c84730a5247845c3447396ce))))) (q (q (q (ReplayFast.packedGroup 6 0x103e20784219d0a09620becb6f02fa281220acb5d0a462e22209c68b1fdd103e3238a56866f0cdc38443df8efa3ed21eccbdd0cc10f36323923912c218fc58e420b8c7e082a1d6c0d508f90af615e8fee874b18fc20942bd857a0962162c64b05ba0b1414d4277882209da1cfc1f30ee90e5657382c6863f0c7c343405f807e017a15ec6b30d6e0af21c4c3e918a10e161ae839d06ba079489543819f1619821bacc150e1d0d561ec911d0b690d4606b9232866b1b8c810432d97ea306c1ba8bd086570cac22984470876436a195c585089210f486c43299e6210fc86a4323a14a0a6a18fc3eb07d231ea18cc55b0ac21bdc90841538dc6054a18bc87b12fa26cc2888990861713140c2430599a232f42b98caa85e3331c564823117990b6e41b87c6856b1b44762407d80fa3aea153c43f20bd0946153845304a10a9e128844708aa3ce2128c2510892112c7a5424d849a10ba148c6490b76176203ec24f00f9096e12d8efa850f15a489342818502178c2f290c2850341cc2f0907c84bf12447d0425b887e41ca128d0dd08ae3cd211dd05d206e3e8c4748f38842f42bc802830b20f1071662184a91895050e01e803b000d0346068906882731d243f540d19fe24632055c0d7241d02960f6802901ae0e7a04ec4cd01a20f442af40638d6a14646c6405d80c601745ec40638c7e009435186dd0e0621641c486ca80bb02945ce802500c6086435b82ed22b6017404e89f3024a2ab204ec9310155018e0528b9d05da009435b809d22b6017405589ff024a24c4589405d814a02745ce86b7004a0cac365885710aa21843d587a30f52018c02e80ab014a2e7417680250d6e0cac8ad811d0eae15ac356836b038a0a0409c412f863e0952055c0ab014a02745ce86b7004a1b2c42b88610f5221543d187ab00c62c1c10c8a948157029404e805d173a1adc01282ed22b6047400b80ab0c8e18ec59389ff199a2c4c143823b070502ae052809d00ba2e7435b80250d960bb48ad811d10ae1e6c00b825d015608640978143014a027402e8b9d0d6e0094176915b023a0974055821913e5050e76f8aac825f1adc0528025173a027402e82ed22b6047400b825d0156086436f8ac1014a2e7417680250d6e02748ad811d00ba005c12e80ab0432159416d868b014a12ec56440ab964e27fc7088ccd1626159416d825a80bb1adc09780250d96215c3cd8859013a02943518b9d05da456c08e80ab028601745238edf18f2228410b8cb280bb0bb401286b722b6047436588570f361a8c11089ff1dbe2c4c29685691142465c2798e1109820f8c42685c900b9050e0a182ed004a1adc8ad811d0d962164822825f0d46088458e8217961218b20a1c6b7004a1b2c42b87ab10aa1e8c43087a900c502ae052809d173a04bc58480ab002e050a055cb09004a1adc36588610f52215c3d580ab004a0cb412e412f814a04bc60e41e38d96215c42c881d03c504be052809d226e2c1a04ec6b7004a1b2c42b879b025e02943638b9d042e02741288edf0e5623941a38aad048e222c63f4251814a04bc10b809d0d8e1cac47289f3068e091c4458a4c813b1adc01286cb10ae1e6c5ce8979103a216404e8edf04a10276012809d148e289426c864303c5085e498832b004a02945ce86b70d96215c3cd86c7042e0a9c1488edf18e22bac39588e5059e0d1c556824718090a4614880a5025e1adc01286cb10ae2e7415386e7042e19343f68a41144a147c1918a2e854f085c32686b70656009436588570f3602945ce8979023a04bc14382a7199e1adc01286cb10be1e2c0f983cd244e431425d857118722f7c3e484a318810a9e52084bb14410a4610b812f014a0cac14886b7004a1b2c42b879b0c9a2e741538edf18e2387457542a7804a0a9c1828a24852300940528b9d0d6e1b2c42b879b12f2047410b864d050e1ab442c86a30c5a406412e825b195e0a445f942878a620fdc2ec869909dd096e25d868a842f04bc0528b9d0d6e0cac01286cb10ae1e6c0a18643042e291c76f8c78842f0294097832b02861adc01286cb10be1e2c3218a47198232840f98519244e1f245fb91e91965050e35b80250d96215c3cd8b9d12f2011c42a87a305da0c5c43087a910be1e2c40e8859042e096c1788edf12ee31c463c814318bd096e153809c842f1adc01286cb10b21a8c31688570f362e744bc811d103a0974339825b042e18cc71783e30a62174462884bb1981085e35b80250d96215c3cd82f104ba2164351862d12f2011c42a87a305da0c5c43087a910be1e2c40e8c8f23ea32cc4d081438a32050c88c90c503c6085c1bd857907ce195a12dca47146e0ad40f1412f86561adc01286cb10ae1eac09780a50f361e1c2aa817706aa49443f683710d8e0ca418c86430c762fdc13c88930326096c37a828719650ca609780a506561adc01286cb10ae1e6c3c385550eae04e635b80250d96215c3d5817706aa02943f688590d46224c3b8862d02720d4412e83e90d1504e65f0819318cd04be097864d066a1adc19580250d96215c05286a307021b9c1948c990a2a04e45ce43298c9a1adc01286cb10ae1e6c3c388610f521fb43d583710a3e2e747f1832906462f9c8228c8e8647130c19188b287030cd4097864d0d6e0cac01286cb10aa1e8c42b87ed014a0e0464c851511660f8c4698b9d198e) (ReplayFast.packedGroup 6 0x15a433f819e82db1e340b68c7c80c7018c55d420180c632920e1c3ef16d9070600a8b970c8629fc30e8e850315067e1b6864b05c6070c1888279209e20bc12684768317470c12c41319f8a162a097c56b0766192c35885a105c21c546bf412d96622e5c10c8ad280e304b400a8070825b125400a8b9704322cc2038ca6b15a6088453f406d86de0cd2016c52107d201c200ac8e500da062c097889708b21cac604864d002a00b40cf868d0d361a641b8812d02a206e419e92850261067e604869b0d32225c28e845883170a440364131a4c20a6a04ec6df0dba48ec8fa406d813a01b4179802522d21b2c42b818b116d027603682f3004a02748b4829d2419027603682f3004a0274098927b1fde45942c791690d92215c3cd84d505d618fc6548cdb18aa2ff42089247090e047440b859d1142269c870409d80da0274098c6490bb21a64313409d80da15a4356840d1aba00948b4809d14ba096204ec06d07fa15a47d782b703320272038c6a300e2215c364866b23a901c63f6833680db01c409d806c80e345a4097864d004a1ab403686cb10ae21543d581c104ba01c4098826d0782067c1758c63190a18a4100425d86d2054c8638130838301b428a9169004a1b2c42b879b025e19340e080710262097417592411465097631f8be680e31ab40a9843700e10706036851524a604bc326836903820b3c395812d0d5a054c01682f722d2005401286cb026221843d4825d074e0dcc12183de84bb18fc608406da4a6009412e9169004a431c036426d8c7e2f8212ed16907c61b2442b87ed11660972100c4c7040109765198a2d16f5070612e82a2833f2f8c5b68c6b2446289a097c015025d04c652e82590d66293c5cc816d190104be32483d91c9501b66c686dd1d0a201c1788a52802b239403682f30029025634c813109e1005604a802d067e01b4449836f08620c0c01286ad0c92302405d82d324a61cac00a8335067204bc4fe86930d361a342dc865f07f60e3c3c881c107e644741aa815b02ae21ec8e990e9116a43d484790ef078e09b204ac02d012a01b40cf8cf707ee237431d8295071649ec09d8298833f01b4179802d052a01b472583b1075e02541c5838f0c923024929872b067204bc0cf86990d1a16e41fd87911a1a15bc88e858b06310a56472802d067e00563248c090e560ce400a4095852a01b60368095126201c40364095983e0254625406d80da0a46363810280db239472582e3005a01b4324833f06ca0d9c1c5891f21fa3c5431891e7066501b672582e324a601b414883db1c961b1c173854d1ddd0a4603691fd0522392c01682e705be153412282bd075e005460442bd9aba1ab432481531812169c33088b50c9e27dc5488abb15b210e456142919c9600b448f8eb323fa0a4212ecf251a91090e3468c08841711ec2c5419f8d5a38ec2ea412f833e175204ac51b193901b619f802d8d8e00b4121805d01760254356802d00ba0dbc3248335178a23940368025249a0af204ac0950176017204ac02d06fa2394324809504ba01b4016801717e21adc01286a30d960af47dc88572472082c18e87ed079a0f8c26b812e812b01b401680170d6e0094916809484bb00b42b3805d0dc612e204acb4d04b101b6016806d06de0172036c6490d5a49f4576402d80ba0254036802d04ba2ac410c8b1484bb017412e8095812a0c4212ec06d005a239461d802515c6191c210409585a63524929402d84ba1454290806d012a2ea414a802c84bb097404a8025142a0bc609288fb208e1b2212ec09504ba148428f8b3b052a2d0212ecb9d0c7e11ca04ac09504ba0baa14cc0251fdd025612e802500ba239439582470532111447280250a3e281c53b8b8905a6494c1188d4906223e4c04a8ae88533009412e82990d6e1b2442b87ed10ba1db45ce88e50c92494c33083e30c9e22cc5ba840514e50a66290851516b20a56472829884bb239402e802504ba1adc36488570f363b7c42a87a313ee293c1188219185a280c1b986b084bb017428a825d017627b410c89fa84bb009435b82fc82db049420e413d824a137c76f406d85e6097402e836d1262009414a831105c6250403683b906e643dc28786b705da1b2c42a87a3062a04f4340816c80db017412e831112820c6c171806d052a19341b68931004a1b3c42b89fd07720bc41c1820909762eb21c1c20917990bc61b980250d9e21543d18c2d1e2e009436788550f460dcc61688e5233e215c178848709761b5a178c20905e10a564988295168212ec59d4295804a1adc365829517390c6e01288e506361b2c42b838304122b621c1c93114ee12ec537425d92620094207838308261054287821904b910564988413070601744728649081e009435684150d661a8c20d825910ae21643458523085d104e1c180250826114c57884bb004a1b3c42b893104122c9a229c40f0432114a239c025088b1a8c22244538d460e0c01284458d9e3c4c42b442fa03218b45a592b116f90e0e1c184bb12622aaa12ec42f0a461a2c12e8af2885f2be435b8fb904ba047436f8e2f1635103e01288e50636103c324842f04b21b7c33b86dd22b604742228e2f1581111636f86dd023a114c34586e112620174356844488a718cc560444589ca247425d8a8c885f0094472831b0d96215c351842f0c7e299a217c6e7217d)) (q (ReplayFast.packedGroup 6 0x41dc08a907909ee039208ac1d9006641dc28b811320e610ec61e839f022a0dd20ecc1651df600cc81f815b1fee14f4089907307fe07dc28190790c92028425a88cf2079039661e844301c9044e019805510d100ce08981d902e600cc00185e883b3044c83b81d908aa055c77d41d9822641dc01981d920e60be483c8591026a13d411242f9915239548944225a0ea41e419d8c3f23ce132a0ecc11320ee10ec019903f0b2e312a01dc597207d00ce09a8431022641dc26a8003006641cc232846b093235240ab8f91207e3fdc07085970a4a1ed41124033826a044c019846d1caa20bc8998772806704d483d81130006138c2748d4908be3e44019889d072100ce77d803b004600cc83b8e171c360be41ba898520f1044e2739071000604d4078cb0b06f9039603d8efa80bf12241e89074805b074c0e8906f02263fda001c02d20e612640ec8f91069241dc1aa8efb207e03c4835805f06ca0314072844100060d048378707114a00a21a0c05b01d20d02072c02d20e612641a4907706aa3bec81f87250e86376a016c34b20e20d5477d81d91f2240fc078906b00be0d941e7893b0bba41ec5c180e50e461e5439d87e90c4a41bc022802d0b010d2e1a4835503b23e441f1834b090a41d423684f486ab03bc7c8835504a50e9e3a18158873f13ec1c7c1571fed0d2602f83491f22122483a8491107e41c21c1c30d0912408c4d8907486930d9407780f11df641ac1cf805f069241cc077903f01e241ac24c836501b6031439187250f2a1d0c25f858f17061fa4014906e869703bc1f180f106ca119c5c18aa28693017c1b28d7520e241ec1a48f9101de03c477d8b8320d6349439184850e7641d444e85dd004a18921a4c05f1aea094e248907080bf017c83c8595207d017e02f8f9103b30e4406284911ada41c202fc1d920e641e407880ef04a63bec5c1805e84a71c943a183650936036c25f41d9a0f20e0c0ec907507ae094c7c880f10691094e83c838303b241d41eb82531df603cc1a4d06b055a263c83e425389360d9406d8bef06ca0d3a0ecc49b06ca0e3c3f1921d03b241ac07880f306923e420ecc365074e3e44242907104a6076477d425384a60d2a1d3c36501de3bec1cfc0e520f50e3e1b284891f2203c4416906a870741e424d83831f2203bc078906b071e3bec81f836501b6016c3f187df243a002c001806e871f0d944164383a07e01fc83c838300160e3c1c8c48920e90e3e02d8efb00f213d21c1c36501b61c6c248848920e241d427a845f128e3bea1b2c0c508620d9483b8447087641c4435907286cb0d940628383129e41c21c5c1ad17d236121c1c44b1df603bc1bec4911f210db6242907486cb096c839843320e20d5607783551f210d760af8ff686ab03142448d6d20e90d261a78efa86831f7c6ed424f9d9e093c7ec419f898a04940cf43018d4e0c0204ac09502050cfe071884885b70b6c1284337942604945db429d853a1822192c4f706490cce01e8944864b10d414187cf0e6e149a18ec083174d0a9e153843d08ae3bc2033c715010e019a18dc765234a04040c383198a7e160a17eca6905fa27845248aee862b153c2c142fd95a22784597420f8682083a178c5330a810a5e07c82968287050c03742a7854e3bd2175c7f31fe901c6346869b00e23322170c0e300e90b7e16f8ad5154227d42a38ab885bf01f4500821914190b4e07584be84230184042849f23d5078e588821116cd01ce012813503c601cc09a8a5d0c86018a0f1c5c1161245ac36e806383c6018c7f742c3872e05e215ec6130b5217ca15bd1b92346140c25288c107c90a7622784f88533115c21e8f2a852b3aec21f87d8852341cc2529078812b0fdc04a85d8851f44e48f7835c84f31a6485c84d0847f1b7c1cf40a98c924a9405483f5047d09b60ee91650bb109a6134809484cb2b6c3098cdc84bb049455742599be619e43bc424d8a26130c35c8330844709cc7d440b381a602ca0f7d195076d070e2ca85c6831743542f59080823f08cc08f8045031614140e1411f823e00543c641c3823e0054652418b802a07ba0bec3f909e5047e119817d008a00b40e1818b0466011432183490d46088410081e3044604741f183e70c66297412c88670d6a1d3c51989931952324c08f828e8317190c5078b5503c60f8c1f58b5f03161b7c3358b850d9615942668e550c66215c42f88ff0a1e04743ad878b05862e3a0e1c233008a070c0228643043e09720bec233049a08cc0228b9d169a099432180450d46107c12c8fef07c619bc35a850f1caa2d245b7817d05a90996321841f04b20fbc192424d8c86087c02281e304020f8c08e82650c662fc412642658c86011412ec1e307de2ac20e1c6430386078a119c02d00b9078e35181e30cda19ac80b4201883a19ac33b915a83971ae411941c18ba6457a0cfc6a91065061636f8cb882db1be40e5412f8ae21282038c237067900b6012802c80c7143c3b7402d805a070400a8071032e2b340f7806280e3005410f878d198a07bc100402d805a04bc038402d805a01c40b6818524f6067c321824d95fa09620cfc071033e05b20c2c569072105b601681c1043e27dc5588ad9024a24340c28265104900b60e08071002a2b4c0b6875700e2070400a8ad302da07bc63e802d112631420b6c01503de292c0b6819f8d5e) (q (ReplayFast.packedGroup 6 0x2483a8d75039100260028fd7207e00240708f90801340fc004907101d6008425584ad20e641e4013843303aa16540fc81a5105e027a010c041207e00840028fd700d20124839913309ea2fac29f846120460c8477d40498082008400280491df620bc56f80b90b36048c05a40b980923bec56f882f0082001441380b50ace482a024c499001241c41df806100d201042b8903f01d600147eb804908de385470c908312b61c6c8d1818906c61ae405c858f104e408c04080fb039e069c39f818707921b6c55e84c705de16cc8a240b9801241c484187210e6612640308041207e03ac04680051fae000c01980d9054a02e436a9022817302040e781a7067d010681f80eb001241c483c81d50b2a009c0fc81a5105e3bec2258040804f002483880210ece48748418efb0172009c83940b9801241c43b3921d21063bec8f2907900a20d8a034c00920e210c421984f520e500260028fd7001204347c8400987a200840298069001214c420340098006197c93780091ada014c00191ab095a0644485406980a6000c8d5865f07a2386c20080690611008600281131f2203c40258021017241c422f80e48173051c0898f9101e2012c00191aa8043044c7c880f10096000c8d5802120f241dc83984f7052200147eb80cf204603ec0d280b920e216440bf853f20f6053414086070b46325a078c02101e241e2010c14b00422d8a0a5c83f20e2044c7c880032356051e0d2903f000a3f5c83b80cf204603ec0e7820c819f033c83c81238aae368a067d0770b22048c81f81d501d607e43b58743019e1fca091c1131f2203c40d2882e822b0da48644113800a3f5c086c0e1207d04060028fd701c306b407040f1a0ee00147eb8efb007a2612072c3d108fe44ca067c43b019e41ca070c2530722038406780f120ee40fc2cb80e51df6117c27a40e181e241dc839848920ea0f4481f848920ea03842cb81590fca1ccc0fc830d03aa408c0bd907881e3094c078800308c61532078c0e1000a3f5c77d849120e203c41a7871b0e4a12240c4874320ea04048398499097e163c0869079104e269c811853f040e40fa086c7f3207d040622e84f481e3096c067839081730a0c694884680bf3fdc07c83e480a313dc281835d20ed00ee244840100a63e42019c0051fae07ac0f38ff7207e408c0d38238800b00cc839800520ee00ec0018499087601443f187df243a2c2c7c8834f1df6055c7fb903f09f607440094051806641cc002907702b240fa019c0511f2212240194051800600ec5854005800a014483884e700a241c401d80031a9246f402f8f90800b14dc002405181e200ee70d8e17000a00ec7c8800300a218d201dc005034a163c248907100763bec81f80b901cb03741a781010e4241e4399862a817315ac2d288f31aea096a01dd03f000a1244838803b02ca41dc0d2858f0b4600fc839843b09320e3c0e8823909f6004c3b1403f88be22a201dc0df207d00ce92e907480171d8c16881fa800b0014005803b20ed00160199071001641dc0728431207e001422f815720e63fdc27d849903a2004c3ef81588027468c8dc84170026051a002d03f017241e4019907101ca10c477d8005007e04047c840059df640fc05c9079006641c400580e5086204047c8800502e504061a787210e660e0a002c1a51df602e483c800b20ee039421881b72046073c43887670eca48748d28441000a061c29f912908d502e681f800b006641c407280b91fee10c40b9845f20e60adc49940b981ca10c40ab809f9df601063f980eb0fc648749594033801641dc0199079207e027c7fb81571df60104102409f81d6027c81181010082214a04fc0f1036e0df2019d03f07c6002c07280331fee055c2364033806603c201fc003161500ce0e8800b20ee069443884911f2206dc18d90228017039421880030a1e05940ad903f1df63fdc02d803320e61174838907b2106008c391921d0f2a02e483c803f20460204005906b170612443f48f9120de014404f871520f902e684187210e6603ac2ca823900830694078403f904e0db2005d0830e3a1c6c8dc8023008241cc0e8805b01d6000c70b8e151c32386c040810103ae1b4c35e803f00160e1c83c849d092e41f483a8715021a0f5c837830701721bac0fe8037026603c205cc3c3078a208201fd0830e3646e436987250e86010400182a5017200fc83782d30b2a41e42588798807f000c1bd82b1132a06940d48f910526048a007c003001e0aac83e871520dd00ce0b28efb207e056c7fb81d101d603940fb850320f2044c02a811520460204218810120f60f8c2808507081614ec28780331c2a386445a82e10e36468c8dc86d3007e052c83a83d108b6269c2a9884b1355052e1e38953039a177c17a83310e021eb4557407580ea3bea08ad07b1df6016c0728431104e079c83a811500eb487403a4115804612640018211054a036425a907d063a0ab4244906520d63fb47c8411382ca102c23380e481e3000c0784075916a01d2072c11300060394585837d20e1044e08980e520e20df40018e1b037a06dc0df814b10c5044e08980330a79044e83b80330a2e03948388003022617a42429075095a30542c54113a0f21b1c83b80e520e2000c81f8593064a1504839842b085a15f401080d50d8201ec38740e580060154089907303b2) (ReplayFast.packedGroup 6 0x18c3b48ca10552322a05cc0b90a32190c1ee40b98c7e190c65040b586e21bdc587405183260142059c2ed102625e2050c53b09762a8a04fc649068a38d42cf409b8dbe067a04ac42512f101d617d81b880e312b405140538d5e0a1a01fc05311ca00fa029c24322a100fe665864d01762e3c0388347070200fc029809518ea01d435c86bb177901d65fa80750c9a0e04595807124de091c04d83970bda027c0508ab50c32062a050c09f156a18640f0409f8dc209341f18fea81372fd403a86e10d5224844928a81177a13f430c8513098643ac84390e90be208bc0b0816902ce20a40ef8d910b8a417c5e6812503960cfa04ac0bb00e217f41a340758dc21aa45d58a9b187a311435d82d70f4a01d42f8403f97ea014c05d8b8f00e20d1c354803f17562a6c61e8c45188e1aec16b85af0f4a095403ac4c30bfa31d201fc64d017601c403a805300ae00fc0b4854d065501d630681ed1d36198a029cfeb00a60f3c4b180a080a702ec5c78071068e0f8c1b9807124de091c32686ad065a0da42068c090bfa38dc2d3869b18ea058429d816902ce15dc1af8315199601d45408bab177a18643cf821d0b8a14ac149805280eb0bb46678c4b193a1b741264071a4de091c001805d00e2090c2cf407195fe2f3a037c6490129003e00785630c9216842bf807480d30494180405380a6038c06e8f8e80a7014c8318fad202606b40e8901b06724242029c1df00a6140c07c8fa520be06b40fc82291a0e1d9c3a0812880a73dbc7fa81ad20360ce47fd40338a060e2a016c3e91879003e32485d5016614b404d86491862494c05985390136040c05985390b6e005402985b9013614b48de801d03ba16ec34d809f0c9200b41888fe1016a003c0d0402d816614e42db801519ba014c2dc809b0a5a46f40ee81410b76027c324803302d6479c19c8069005900ce00a80530b72026c059852d237a00742db86491c1e14e404f806f0d5a05842d08669068e1a4c11b8cdd03ba0504038802d00d20794580402d93ea294451c8a230066186401640b586220ce416f40b380de168a04fc09b00de192435685d524a61a4c34d868d009e37dc677409b80de342203ec2f707bd01d6472903c80df02842a288e5016501a603e87d919ba2ae42088aa080bf31dc096405b985233440f98a5480a31914895404986de0a7c13a82730009010606a80c501ae032c1d4403f85320ca201ec17706e63eda01dc231000500ce5188411144500b623a90e2804f0094282402194e6086c5724019825e161c711400f894e0e340ce400999ba2bd475090b08007000c81f400586b64982001c0051fae000c00781d5020203ac2ca8f91004e41c46a481a503f21d9c8e3800920e6008402f400982023e44013907100063524029920706e2006400490751c360f3c01d84030ada0a12010d073005a096c21d8020805b002483a83c7243a479407580051fae0d4c01690a11df500660049075039200cc839843102023e44007859503aa00147eb800308be3bec0208018806710c40808f91001e0754004907500060f1c0139071006641dc27b83530f9e1ccc0208870806710c40808f91001e165407581d50006118c03a8767008207e2016c051001d00860af9076803300f4220921f1b91003e0049075092e003c83c8021009241f4016906f03a6003c83b9079001241d404280051fae000c01f8efb007a038c220805b0e420ac439980190b2e00ca01fc04920fa00b4837800f20f2001400180eb007e01a4158801903d605ba01fd079001241d40309073007e0722034d079009241f425a802d20de074c0079077001241d404280051fae000c927879502023e44043804b00d206940d3809b204609fc0f380d9058208ac835406983a6002483a8085070e1d8c4384049809204047c8405b80b601a2024c00f20f20084016906f0572074c0049075010a00147eb80491df6016c01e80e300d345c42204049804e41c4016906f0572003c83b9079007e41cc03081d3001241d4042800301d6165c4248041834a3522016c00f20ee00147eb8597005a0ccc77d402d801e41dc001907902023e44043871520fa00842cb802d20e6002483a83c720f639fc8f287e302b100b600180870e2a41f40f6800920ea12c402080d9054a0afc83580ed0fce121439e90710ca60f3c22f89ea804341dc2188447087641c44549072801f41e40108049001e0404016825a80830024001891703da1cb444d402d92823e42007c0051fae41e40348efb007a038c037871b031246e490e8041001241d40109073093e018404281011f22014c0168ff701f207440a28387001e079c0f6902320de0dfc1e4402da0f201040808f9100a6021c0248c3d004241cc0049075093e0f1c0028fd700d23bec01e80e300de1c6c8d184190d724874030850f010a000c70b8e151c32386c0f5800f039e00b40e9902320de044473c8715065e41f41e985e7006e07f436d80fd01fe207c116400f810e002483a849f00c202140018387054a003c06c906b096a41f418e8fed20c901a6020804900061532024c0410862002483a802120e60f1c24f8061010a00147eb800308c63bec83d80eb007a01bc01180750e361d4c8d191b908320a0438a906f03a603a44b490650032079c0f590231fee03ec0d383c9132a1c640a24041a0e2009e004836c8043)))) (q (q (ReplayFast.packedGroup 6 0x1a64372926f001e1934356806b064e063c52e845904d2176c053810307c6013c8ac91470a1e02845c78ccb18ea306465887eb098a043c5e840a182320282024c0bb01f20d4406283690d32028c3269159009202a42b0835b054235242ed404986d21a6c93c86990206012422c40a98d5a10341b4869b24f2003c07b80a90add03de35680f901760d448ac840d001e03dc0b8853c81ef02ec00786ad081a0d442dc869b0c9a03f433180b101ee041c2b740fd8d1a1b9435685b70d32035c05380bb001e0d448ac85b90d36193433480b101ee0b6c0838aa3038a145c33e40f98b6e193481e40f18c7e337a076cb911a910276031809c80eb0da437280752191014e42b805280770d1c01d40eb979604f451f40e9801e028454040e38b5e05d2058c55d0bb5011601688570d461c2436f80b0805b01140164005800a0c4a06dc005253d033600286fe81331be42ea88e50b760ce2042ce4f048900ee01d8cdc80530d44014406187d60852019c0e3064d004e0428cbd0066310c00981c10131004e0308cb5001e31ac6588c930a222b0c0588bc70d7a021465e801300c232d45c282ed04322c842eb8fcd07c629742d386548027021465e8033002502c60428cbd0066045c6214085970a02c400a8cb480672b0c0198085002a32f2042c08511ca02660308cb4810b2b0c0428032812f0dac5c04085996e2b0c218864922b23fcc5e38c9304da09da019c033196901865618033843e2e12009c53b1885002e005894109ea2d12005d0c1012e126482980f32146036c4a080332196165c21d8aa300c2055c80384fb03e20744009800a80c3414c7d08fdd013228241d387308067001404b849900c2414c07990a301b625047d0815f02ca401c7ee81d10066433404c80851a6a28241d083a306061c9c85883870c1a0ab48674099a1460a2c7d0403383a2165401940978a9a42f44a0825e810b25040b28fa11d62025c7ee408384ba29f2040ccbf158a08c45e4403b978200ec55c407f801e0e92002c07f13b600140128081106a216401640818102274447289c68103021404185af0c7e18e203fc913043e232203ac00f0add014e012802d804e1b3a002c053005a22ac029802d11ea001410c88d880a7001402988cd000a014c45180cd000a014c03a88e31ad21d743f789e300fe23441ab88db237e237a03fc00500a6033403a88e31ad21d748a089e31dbe087c46d85fd11cd01d60298005001e239c10f88a280a72324066808100fe014c0d8875f0f8249fa029c219019a07cc5c782190436003c483400580a60014040808500fe26a444f807513023554405876101d101d603a8931137101d6002889f005a014c040808500fe26a44aa81f30a96131c4cb4053922602644a48369005a25540668053137235a4075875d13021fbc0928e6b132d014e04c894906d2278c0028053117201d2075c8b91e290336002889e8133001444f89e3019a02644dc8e53023a03aa04cc08100fe260404c87af0ebe03a66d48912819b03346b4875924260262066c9e3000a00b4040807f110a23d47bb87af0ebe36a40d984c9129901d62b18862800b278c91780048093063c03a4005800a23c4489821911910016042804900fe001407480ed01e23e9a024c04900fe001404180ed1f2e03a40784049819a03a402480ed01d20014040807f1f0203c64cb89b90ae626a2076c0e90b05033637280cc81d703c44894005800a1234066c3710c960b640668903010202144d489810d4e35548a480ed10cd02667bb8912800b06ec0028e3e809347c490c8398800b12348c886e30dca0124002827d02f2035c9054049891a45dc04280831b323904394844d1c8d00b6016804900cf14e42d6405388f21232024c02d01fa22e44ea802d1c5a20ec41c87a100ce23ac0758049128625ec372805280cf086c461404980922264040807f0ebe36a4487404993aa243c07f80f9005a15ac08089bf1c5a20ec3d08f771286192c1718049013223cc03386648203003c01640ff91d6243c016822101fb003c4df40f9921e1ac44758219118503ae7bb890e805b03ac4dc802d13c503c67068f76805b26a42d685330a76143c040808501e225ac016914a81e315cc26383450b5a14ec29980f1100a1f0c28788cf13a245544b340f1810202146aa90f912d503ae040807f13c61aac2d680eb171e14ec299898912ba31d445c806d111e36a48a68b3481d703ac35580f1117201b444f40f186ce22e478a8913130216b4287808100fe04946d4875d0fde1384735853b005903ae07589490b5a020403f8913113e3ddc3d7875f0a6636a44c040ed8c7e276a075c6ab06de22e419a40e98ace1b8c71f40938d6a024c28a8dee80e7047c039822102762e3c5bd8b6d051a08f2072c6e50585038e111801681c307fc65540598432087c4968a5b00b22c42010c0cf00422dca067c21f019d03763e3916504a102e61b78ae0813b329c5eb8c8118a6130c2898f8880c7293c0928c80804f018c0138757023d009e05c8515100e02743218026813b02e428a8807013a31e431f8026817332a404e802509060acc631863d083e1364100409d801e018e09d8063026a047a031c11f0a1e38bc04e801501722c24012802700c62dcc55b80cf84322c5a05cc0150a1e18041f18e2f013a0094351837116d2023c05c8705004e) (q (ReplayFast.packedGroup 6 0x5c042c6e500ba03c40418085003a03ec1b5801506c20d7c130869d00e6023c237912c81e301cc00e80fb01221a9405084c501ba441a075c10b12c903a604f8125012d0386033800f017603e2049c4ad0125014e03f805281bf00bc03f84ec817f037c03780bf1505037e54280b517a5037605485730159008e225802281b3115c01140bf8c32008a05ac61f004502be22480228147104401140998a7e1632049c53f2415004e2ad8012811f157c00940858326004a041c567002501fe2b2801280fb158c00940718dc6004a035c63f00e500f6228803d182501965588a87010a29fa028c4650656008a014c0dd0045005604880730dba007403280bb06d2192c035829b0542023c16e82e5059e042400a807f00a20e14014869d06b2028c2b040518fa201f4038805080ff01cc00e80fb0b561b7403280bb06d2192c035829b0542023c16e82cf00fe0e1403e836900d6007403280730dba03ec2d5807f225602d401d407f81d20bdc05380e1130e027a03ed17d06e60bdc89586e9221205dc3b0809901be06ca035c01d00ca03f4167807306e602ec36e9229221202f202bc26112550056057864b06d201ac00986e500ee015c00780bb002a03541c981e903ca07b41a385a300fe020c03e83e1103208d40b540839a1203aa03fc64b06d201ac905401585ca0da416280bb073a02fc06c864b06d201ac00986df00ae003c07d86e500ee01cc03f85ab0106005407887788107003c07d86610cb203da00ac073002a087c0498083061503f61308073003a03ec2d5863d245221d40fa4091813e001c013c0fb043e0312003c00706e2009a00ac015012103ee00a8cd8808b00540224007802a001a03fc01500fd020e00a808281c30054070405b802a016a07cc01505f903de00a826481e3005484440eb802a0c7a074c01518d1039e00a854881bf005408240d1802a2de2064c01513c9031e00a89de818b005456d40c1802a2ce205ec015185102c600a8bfe815b005465540a9802a3342053c01517b5028600a8c86813f00545cf4099802a287204bc01514a9024e00a8aae80e7005466f406f8c22008a032c015074900be26680128057078c09289e8804f2414037402584a2008a00ac01500562e5c01280270056329435a86c910ae082466b402b846600bc015811f06e20192000c0010025014e2ac80128057047c039802b0c7a2cda015c0530d4600ac93d870880e701cc110875716da024c5bd402b8056047a048cca3141902367418a0e8117144c01140898976008a043c4c505d101963258064810b27dc09e84c3157501f685d90b70a8640c203ac3eb004501b68e48ca680030004036406b8002054a032c00106690176000840880af00049444049800236fa022cb9f05de2ffa021c7bb012101060688022807f0fb4011403b80021032017c6430089000637880010d5a017a011c023001231443c18b5e805b1b9404b80168057009c13d402398ae008c00a8c508047315c119802d10ae1704351868b0c41002e0b4800a80370f241314009813e19244728e4b07b23f34346801b0076193472580b124de16dc19c91470142002200dcfcd0d1a4542004c01d001e456401f400781e200742a4800924de1934003801b04f22e7c35486e90f422ffc8fb811d1f9a176c34d868d07fa1d1c213815102ee172c6bd837304c20cf404c8322803700745cf927b17fe03c452a83bd190d001e4728009060600ec007827f003600bc05e80cb0046068c015807b24a6001c3e3801912bd001e011808d010e022429e84e7168a001c14a8957054e1654448402b91ca00bc06581a324de00ac00d8085001e02ec06480c700120c0c01d801d04fe01048e8869b0d1a010c234839b04ad010e06480c7073648da020c43100460234043802b011602241fb8317103201045a2800782d205840038589056a039c0a1871b0e4a46e43a1829705d5010684790e91f56426c81d90f320c243bc7f280df00860abc10181db01f60652004c0bb003a0d1c02e926f11ca3f3412385b9000633741cb8af5001242c44b185e32165001e0038ecf1f8201947e9403b8176003c32688e5207a0354020820a803b007401d869b1f9900ee1b4926f11ca0a3a00ec00f06d2007401d80570c9a40f4065804880af182c30384b50261012600e800f00ae193481e80d50e1500ee1b4800f0c9a12c42c58131018e1a4434d82ff08b24744166826c803b19342ea868d009201ac37286ad0b6e1a6434d857704e2007405380151f6a0da493c8459033201f408581110176003c1798075060a0d1c5cf8217066e3f6a00ec69b0b6e012400e868d0b721b9435686990aee09c405380150076167c8a381690141027604e8b98807702ec215926f001e193401d85db009e0ff429e87c718ad00ee66e842b06d20304056833d060a0d1c01d8b1f18ad00762dc85b7085601ac34d80490aee09c41b4868d0d321b9493780bb001e193435680a7003a030419e805d0152451c2998c30815333746248acb193609dc5e7401d801e19342ed8015009e0ff400e914719ba312428b8acb0c321bb200ec00f0c9a176c1fe8c75003a206402783e3171e14f48ac80a9194e130c07540a98a1e003c5c780a9024a108c1768baf01d2186412740a9943e27bc5158277142101ae34d80490aee09c47da836924f216dc2dc868d0b4e) (ReplayFast.packedGroup 6 0xeac00340759cae001a039d151000d01be0008c6480db0004306406b8a6a001a034d147000d019e360800680cb1afc003405b8a5e001a02cc001072d015e0008b5480ab0004610405390fe001a028c53b000d013e03680068027004c003807f00e20452004c009000d012600080070086037c020804500920d0c2a0804f167e0b1a027c0070a82013c3cf404982c60112021c533000d010600380410013002402f4041800e0144558804113ee0b6434a8e56808300040038ad900122b4c31e864b032e01445588abb14fe1aa40218acd152e0104609804906ae4152028cabb00862b342618511001e065c8f18ad28087065c0078ad30086224c0078ad3008601443ab8ab080a3001c0078ad300ea29fc56c85ab05122a1c1768abb0d7a022a023c539000d010e003893115620fbc29c915300c9010603f80110a1e08fa016c007171e0024662821f159900ae178800680432ac45b68007043e002463e4017a2b2001a000c007068a00ac55d802b008e2ac4003802100562e6c000802d0012005a016c0410056000402887f50f263b7c4fb4021800e0104015804700ce01442d6850f004200b2020c02b150e345c0034017800e01442d6850f002d00b67ea8c748057001c0048001005a02ec003805100ce011c10c85c7019e078c0158ffd00b2083c57d402b80a2011c015402d843e0142010c0e10002014402380f4802f22cc8df803f13e1005601f81b4801b10a40204001801a001c1b7806701723ffc1dd8001000e0b9c15f88ed002e345c91f4001800e3ffc03380530012000402383ff063200540108212802b41340e190ba801b001c1b78d170176167c348804300ce02e41dd82bf05ce005c0558ce5000e019c0298d1701720dbc1dd80bb05ce005c00488cf0592003445a8047014a084c1ff83a102d604cc9038015038e08ec01e80830ae6171a006c00706de02e468b80bb00a616b44a08165001a05b401681ee80a72e6c0034051800e2e6c003800900a6011c5b68051008e0ffc5cb8007068a398c2d6850f016a190c12c4053800e014402383450b5a143c5398a7114f222cc3f88751119e29ec03780b680a3011c0308226809f001c004866705962a2c125846b08ce007c01a852f080d01364678006808f19c4003403d81b202bc79b40318492091c069803102a900560f281ee8023001c8a3868f0db215b400880070dee16b400a803d00f244c4833403d800e00548a386bf0dee198423584b3058d005600391470d7e1bdc1c080150dee18540284037982e087c54940198a82001a008c0070a821bdc01e80ed0df61bdc151803d0022157400a4011800e1bec37b8357002200f42a083232272042403f85690632002427483e30b5a0fc402380d506a219844b1846b02ba013c01b896504e6013400c88c7011a09bc0a7404f800e11ac0ae864f228e1a4413083190012150408d8177009e00645c78055197e014c64a4055861e087c564404f800e00242a08055009e001c2a08ad71576131c0718ad880ab334c6528053898e038c66b404f8d4a184c653801d0c86131c0c24047800e1504023404d800e16b4196829d1939011e37b903c808b1b64003403d800e13bc36c91470d7e0ed4012c1630051004615d802509de01340084025809e005600391470d7e00a2008c0550049003e0048007808e0044003800e802301140548011012e014c07d8643001e02b402b86a500d2030400a80e70162219c8a4916f00fe00bc01e853109d500f6007805300d2030400a80b10022025c02280a9015a03ec352864301ce219c8a4916f0e3e1d7c02d8057007a06bc08e853101bd00f603580fb0c86004404b80450152014c352806901820054073871f0ebe1ddc058800f015a219c8a4916f00fe00bc1f1803d00b60f540d5834d0f3a027a01ecd65007a124a034c27f01f1011602b8529001d0046078800f00ae00440548045013e039c07d86430f3a047407c888706e21a5403b401181e201a4058806b06ee0de407380fb0d4a190c4339149001e02b406380570a6204d432080df01fa027c0088471097a036a034c0f101ce01ac07d86a50162190c43391490dd21e842c7800f0ada02b406480c700ae14c409a864101be03f4034809f01ba3c24131847103fa04fc1ea887701ee0604133406b80a602f2034c531099e134409b817c80af03ec06280b500ea0402029c0bb008d009e0178052801f027c007802700ae0284035917d0dc21c7c3bd80ad116614440544027804e03c4058402780ae01ac0508069012d003e04f800f004d015e05080570c960f8c1f785db01f5015e1f1925301f1011e04f80c104320312009c02f00fe14c406f84eb07e203fc009403d82ee11bc0474011a30647e48fb80470a6213540d287c5031a04ac26080fb0022060c880822104d62e2a00ec241194d004e0478b630025005600a803b0122007201dc07d00750076054803d010a007407d80730c7a0344053809e807b02f40428097003a03ec039863d01a21a9401e4015802a05dc00e80fb00e60344042809f012203a431e86a50dd21e4c82082d4802b01cc00a801d01f60da402b8360814f03a4053403d81d200f2053c9b5014d03a607480a0820303ec20f807281ff042c0cd83ad1cb103f6260802f0ae61a12045c08b0ca903de110809e81333f1404c40f181e2021400780f881e3))) (q (ReplayFast.packedGroup 5 0x9400c8001001a0c6400380108037007c002802319a5000600083fe801700046404009804a0004010801714962f540058005003e0bb409e84230986143c00c8ca6800b003c002802500a900160078005002e009c0048025149623cc001805d01260242002c027004a292c0128cc50002009463e80050a223292002c001004a31f400b801f00820024354800313862f5436f809505da049c0908005091e3e34043400584621aec26286df09b60cc43f587ed0b6216cc8a487a3102a03340028c610ea61f242b9801a804f0004010801f024a01040048025001e005c5ea86bb046202cc03e8027198a00ec04d85af19ad009e0008021001e04947fe8ca4804b007c011c21f0081007e020801f001e2e5a00fc001003e170402f80230c96009c03f806b00ee19842d1869101160e5403684b5004a012c04c85a500ae22bc7bc8a0e804f00043258023171e005c0288ff316da2d1c5bd8b9904621444309908e804701940398001003f02d45ce8061083d000e0388002802b000401040138002329c0318ffc802300f486f80231e9900060158931002600040218015013d0006014801f0026000402d801100d213ac3d984ed00ce1a441f882c708d6032c06a808d12c600cc0758cff00dd007e00f8027113a00a402d846a803f007c014c0430051007e02d839480271a3c02180688003005c000801f0b1e00b418c802f00ea004c024402d80020bcc00f8059006201f401680568063016c463400180860044034868f00ca0004276402d843e023a012c019002a0e5200fc931005900060128000802b058c000400d82d20002005c03f0711000600b8000800f00dc65240018082013400080450062057c45a400381060212000c04d008a01440208001001e22d4124824701ae00d4432800c80030114021800700a2003c1ff8089171e31d400580c301e601e4124800301020fbc04b8000801701140218007001601444a0800f07fe022463a81a500f6007c01c8247000602041f79001209a3e6c0e891431a0d002e0228043001e001c02680a7001601040508021008a143c04e82ed01463ff400a80a48147087c652409d971e2e645bd8b9704621aec0518e6b02720af2005c0a7009a047405480410006011404e80bf001622d204ec231013902a612482470186007c82d40a780a20112052cbc91faa3252050c041168e087c5ea409986d2026401d409f802213b2025c0ef0096224c8d54097a14e427c1d1904c80af0f2c02b40378ae600b2000c001006d024600080e4800f39c4003408f80024152046c00106a1022e9178006810b38fc003407fa412001a03ec001029101e6000858080ef) (q (ReplayFast.packedGroup 2 0x332c00f807f009e2f5c26183ef027a224c5274003800e000c000800f000a014c669400380020014001801700a200645eb40038002014c00280150d4e007c0018012800f005428785110032001465340038006088459940038b1e002c00186df003a190c0434001801e0094096801b0032011c00480030036) (ReplayFast.packedGroup 0 0x40298005001e000c000800b19a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39174 : (runProg 6 (evenMask 217) (s39174,get4 s39174 0) p39174).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h18 h28 h30 h38 h40 h46 h63 h64 h76 h80 h84 h90 h102 h104 h107 h116 h117 h120 h127 h128
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u82 := (R u18 Z864 18)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s39174 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,(R Z7249 u28 28),(R u1 Z3 1)⟩,⟨(R u18 (R u1 Z817 1) 18),Z4935,(R u18 (R u1 Z817 1) 18),(R u18 (R u1 Z817 1) 18)⟩,⟨(R Z1760 u102 102),Z5588,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2659,(R Z6328 u80 80),Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4064,(R Z7603 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u18 Z1077 18),(R Z5095 u84 84),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R (R Z1922 u102 102) u117 117),(R (R Z5782 u63 63) u127 127),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u121 Z2949 121),(R Z6594 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4284 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5229,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2204,Z5978,Z2204,Z2204⟩,⟨Z3318,Z6815,Z3318,Z3318⟩⟩,⟨⟨Z615,(R (R Z4587 u63 63) u127 127),Z615,Z615⟩,⟨Z1565,(R (R Z5393 u90 90) u117 117),Z1565,Z1565⟩,⟨Z2431,Z6154,Z2431,Z2431⟩,⟨Z3519,Z6929,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3780,Z7320,(R u65 Z23 65)⟩,⟨(R u18 Z882 18),(R Z4998 u117 117),(R u18 Z882 18),(R u18 Z882 18)⟩,⟨Z1794,(R (R Z5642 u63 63) u127 127),Z1794,Z1794⟩,⟨Z2686,Z6424,Z2686,Z2686⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4120 u63 63) u127 127),(R Z7694 u28 28),(R Z297 u102 102)⟩,⟨(R Z1127 u82 82),(R Z5136 u84 84),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R u7 Z1992 7),(R (R Z5803 u107 107) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2965,Z6660,Z2965,Z2965⟩⟩,⟨⟨Z450,Z4341,Z450,Z450⟩,⟨Z1374,(R (R Z5291 u63 63) u127 127),Z1374,Z1374⟩,⟨Z2256,Z6020,Z2256,Z2256⟩,⟨Z3355,(R Z6842 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z650,(R Z4635 u117 117),Z650,Z650⟩,⟨Z1606,(R Z5422 u107 107),Z1606,Z1606⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6198,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3570,(R (R Z6999 u28 28) u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3821,(R Z7416 u80 80),(R u1 Z39 1)⟩,⟨Z961,(R Z5038 u117 117),Z961,Z961⟩,⟨Z1826,(R Z5683 u117 117),Z1826,Z1826⟩,⟨(R u62 Z2781 62),Z6472,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4176 u84 84) u117 117),(R (R Z7752 u28 28) u116 116),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),(R (R Z5168 u84 84) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,(R Z5839 u117 117),Z2083,Z2083⟩,⟨(R u121 Z3048 121),Z6724,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z509,(R Z4408 u117 117),Z509,Z509⟩,⟨Z1427,(R Z5320 u90 90),Z1427,Z1427⟩,⟨Z2308,Z6052,Z2308,Z2308⟩,⟨Z3415,(R Z6867 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R Z699 u80 80),Z4688,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u1 Z1666 1),(R Z5479 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,Z6242,Z2560,Z2560⟩,⟨Z3618,(R Z7066 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3864,(R (R Z7484 u80 80) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R (R Z5064 u84 84) u107 107),Z1023,Z1023⟩,⟨Z1853,(R Z5759 u107 107),Z1853,Z1853⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R Z6538 u28 28),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4224,Z7819,(R u40 (R u7 Z338 7) 40)⟩,⟨Z1222,(R Z5195 u90 90),Z1222,Z1222⟩,⟨(R Z2162 u46 46),Z5883,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6764 u80 80),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z582 76),Z4494,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1497,(R (R Z5373 u90 90) u107 107),Z1497,Z1497⟩,⟨Z2347,Z6108,Z2347,Z2347⟩,⟨Z3458,Z6894,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4730 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1706,(R Z5547 u117 117),Z1706,Z1706⟩,⟨Z2619,(R Z6286 u116 116),Z2619,Z2619⟩,⟨Z3690,(R Z7150 u116 116),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3739,Z7258,(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R Z4946 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1764 u102 102),Z5610,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2663 u116 116),(R Z6340 u80 80),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4084,(R Z7621 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u18 Z1083 18),(R (R Z5106 u84 84) u107 107),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u40 (R u38 Z1928 38) 40),(R Z5789 u107 107),(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u121 Z2953 121),Z6608,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4292 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1355,Z5245,Z1355,Z1355⟩,⟨Z2210,Z5988,Z2210,Z2210⟩,⟨Z3323,Z6820,Z3323,Z3323⟩⟩,⟨⟨Z623,(R Z4595 u107 107),Z623,Z623⟩,⟨(R Z1579 u63 63),(R Z5398 u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2451 u127 127),Z6168,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3525,(R Z6939 u80 80),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3786,(R Z7333 u28 28),(R u65 Z27 65)⟩,⟨Z917,(R Z5021 u107 107),Z917,Z917⟩,⟨Z1814,(R (R Z5652 u63 63) u127 127),Z1814,Z1814⟩,⟨Z2726,Z6438,Z2726,Z2726⟩⟩,⟨⟨(R u7 Z305 7),(R Z4133 u84 84),(R Z7734 u28 28),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),(R Z5151 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6690,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z461 u12 12),Z4348,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1378,Z5296,Z1378,Z1378⟩,⟨Z2279,Z6028,Z2279,Z2279⟩,⟨Z3373,Z6848,Z3373,Z3373⟩⟩,⟨⟨Z654,(R (R Z4647 u63 63) u127 127),Z654,Z654⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5445 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),Z6208,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3589,Z7031,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R Z7437 u80 80),(R u1 Z44 1)⟩,⟨(R Z968 u84 84),Z5045,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u40 Z1830 40),Z5691,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6486 u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z7763 u28 28),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),(R (R Z5174 u84 84) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2097 57),Z5845,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3092 u64 64),(R Z6733 u80 80),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4419 u63 63) u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1447,(R (R Z5331 u90 90) u107 107),Z1447,Z1447⟩,⟨(R Z2318 u46 46),Z6068,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3427,Z6878,Z3427,Z3427⟩⟩,⟨⟨Z703,(R (R Z4692 u63 63) u127 127),Z703,Z703⟩,⟨(R u1 Z1677 1),Z5488,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u18 Z2567 18),Z6248,(R u18 Z2567 18),(R u18 Z2567 18)⟩,⟨Z3642,(R (R Z7072 u28 28) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3874,(R Z7576 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1044,(R Z5071 u84 84),Z1044,Z1044⟩,⟨(R Z1868 u116 116),Z5766,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R Z6546 u28 28),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4240 u117 117),(R Z7828 u116 116),(R u7 Z342 7)⟩,⟨(R Z1229 u84 84),(R Z5201 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2180,Z5942,Z2180,Z2180⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6773,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4512 u63 63) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u126 Z1535 126),(R (R Z5378 u90 90) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2386 126),Z6120,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3472,(R Z6899 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4905 u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u38 Z1723 38),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2629,(R Z6300 u80 80),Z2629,Z2629⟩,⟨Z3696,(R Z7173 u80 80),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3754,Z7287,(R u1 Z15 1)⟩,⟨(R u65 Z856 65),Z4959,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,(R (R Z5621 u107 107) u117 117),Z1773,Z1773⟩,⟨Z2669,Z6404,Z2669,Z2669⟩⟩,⟨⟨Z261,Z4096,(R Z7630 u116 116),Z261⟩,⟨Z1104,(R (R (R Z5114 u63 63) u84 84) u127 127),Z1104,Z1104⟩,⟨(R u40 (R u38 Z1937 38) 40),(R Z5794 u107 107),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u121 Z2957 121),Z6632,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4310 u63 63) u90 90) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1361,Z5271,Z1361,Z1361⟩,⟨Z2243,Z5996,Z2243,Z2243⟩,⟨Z3328,Z6826,Z3328,Z3328⟩⟩,⟨⟨Z632,(R Z4616 u107 107),Z632,Z632⟩,⟨Z1590,(R Z5403 u90 90),Z1590,Z1590⟩,⟨(R u40 Z2459 40),(R Z6176 u80 80),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3547,(R Z6961 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3799,(R Z7354 u28 28),(R u65 Z31 65)⟩,⟨Z926,(R Z5027 u107 107),Z926,Z926⟩,⟨Z1818,(R Z5668 u117 117),Z1818,Z1818⟩,⟨Z2738,Z6452,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z310 7),(R Z4152 u84 84),(R (R Z7739 u28 28) u116 116),(R u7 Z310 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),(R (R Z5822 u63 63) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,Z6708,Z3018,Z3018⟩⟩,⟨⟨Z473,(R (R Z4366 u63 63) u127 127),Z473,Z473⟩,⟨Z1387,(R (R Z5302 u63 63) u127 127),Z1387,Z1387⟩,⟨(R u76 Z2283 76),Z6032,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3380,(R Z6854 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4666,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1637,(R Z5464 u107 107),Z1637,Z1637⟩,⟨(R u57 Z2521 57),Z6220,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3596,(R Z7051 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3840,(R (R Z7450 u28 28) u80 80),(R u65 Z66 65)⟩,⟨(R u18 Z974 18),(R Z5052 u117 117),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1834,(R (R Z5697 u63 63) u127 127),Z1834,Z1834⟩,⟨Z2837,Z6500,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z329 71),Z4195,Z7778,(R u71 Z329 71)⟩,⟨Z1187,(R Z5181 u84 84),Z1187,Z1187⟩,⟨(R u121 Z2119 121),(R (R Z5852 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3107,Z6752,Z3107,Z3107⟩⟩,⟨⟨(R u76 Z522 76),Z4464,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1464,(R (R Z5348 u90 90) u117 117),Z1464,Z1464⟩,⟨Z2330,Z6086,Z2330,Z2330⟩,⟨Z3443,Z6885,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4707 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),(R (R Z5493 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2581,Z6258,Z2581,Z2581⟩,⟨Z3649,(R Z7078 u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z164,Z3878,(R Z7589 u28 28),Z164⟩,⟨Z1051,(R (R Z5078 u84 84) u90 90),Z1051,Z1051⟩,⟨(R u38 Z1873 38),(R Z5770 u117 117),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u57 Z2941 57),(R Z6560 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4251 u63 63) u127 127),(R Z7842 u116 116),(R u71 Z363 71)⟩,⟨(R u57 Z1245 57),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2187,Z5958,Z2187,Z2187⟩,⟨(R u126 Z3204 126),(R Z6786 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z596 76),Z4564,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u126 Z1546 126),(R (R Z5383 u90 90) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2401,(R Z6132 u28 28),Z2401,Z2401⟩,⟨Z3495,Z6919,Z3495,Z3495⟩⟩,⟨⟨Z768,(R Z4915 u84 84),Z768,Z768⟩,⟨Z1740,(R (R Z5565 u63 63) u127 127),Z1740,Z1740⟩,⟨Z2635,(R (R Z6310 u28 28) u80 80),Z2635,Z2635⟩,⟨Z3712,(R Z7189 u80 80),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R Z7298 u80 80),(R u65 Z19 65)⟩,⟨(R u18 Z875 18),(R (R Z4978 u63 63) u127 127),(R u18 Z875 18),(R u18 Z875 18)⟩,⟨Z1788,Z5636,Z1788,Z1788⟩,⟨Z2676,(R Z6411 u28 28),Z2676,Z2676⟩⟩,⟨⟨Z287,Z4115,Z7654,Z287⟩,⟨(R Z1123 u82 82),(R Z5128 u84 84),(R Z1123 u82 82),(R Z1123 u82 82)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R (R Z5798 u107 107) u117 117),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u121 Z2961 121),(R Z6646 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4322,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1369,(R (R (R Z5284 u63 63) u107 107) u127 127),Z1369,Z1369⟩,⟨Z2248,Z6006,Z2248,Z2248⟩,⟨Z3341,(R Z6837 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z644,(R (R (R Z4620 u63 63) u107 107) u127 127),Z644,Z644⟩,⟨(R Z1602 u127 127),(R (R (R Z5411 u63 63) u90 90) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6188,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3563,(R Z6992 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z35,Z3808,Z7392,Z35⟩,⟨Z941,Z5034,Z941,Z941⟩,⟨Z1822,(R (R Z5676 u107 107) u117 117),Z1822,Z1822⟩,⟨Z2744,Z6462,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z316 7),(R Z4167 u84 84),(R Z7744 u28 28),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R (R Z5163 u84 84) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u40 Z2035 40),(R Z5833 u117 117),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u57 Z3032 57),Z6715,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z484,Z4393,Z484,Z484⟩,⟨Z1391,(R (R Z5312 u63 63) u127 127),Z1391,Z1391⟩,⟨(R u76 Z2287 76),Z6040,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3386,(R Z6861 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z685,(R (R Z4671 u63 63) u127 127),Z685,Z685⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5472 u63 63) u127 127),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u121 Z2541 121),(R Z6228 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3613,Z7059,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3860,(R Z7458 u80 80),Z88⟩,⟨(R u18 Z982 18),(R Z5058 u84 84),(R u18 Z982 18),(R u18 Z982 18)⟩,⟨Z1838,(R Z5754 u107 107),Z1838,Z1838⟩,⟨(R u120 Z2857 120),Z6524,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4203,Z7799,(R u71 Z333 71)⟩,⟨(R Z1206 u56 56),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2151,(R (R Z5862 u63 63) u127 127),Z2151,Z2151⟩,⟨(R (R Z3123 u116 116) u128 128),Z6757,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z575 76),Z4484,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1485,(R (R Z5354 u90 90) u107 107),Z1485,Z1485⟩,⟨Z2342,Z6100,Z2342,Z2342⟩,⟨Z3451,Z6890,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4717 u63 63) u117 117) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2611 u82 82),Z6268,(R Z2611 u82 82),(R Z2611 u82 82)⟩,⟨Z3670,(R Z7105 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z3971 u63 63) u127 127),(R Z7594 u28 28),(R u76 Z185 76)⟩,⟨(R Z1073 u117 117),(R (R Z5082 u84 84) u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1888,(R Z5775 u117 117),Z1888,Z1888⟩,⟨(R u57 Z2945 57),Z6580,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4275 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),Z5215,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2196,Z5966,Z2196,Z2196⟩,⟨(R u126 Z3208 126),Z6807,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z603,(R Z4576 u117 117),Z603,Z603⟩,⟨Z1556,(R (R Z5388 u90 90) u107 107),Z1556,Z1556⟩,⟨Z2406,Z6142,Z2406,Z2406⟩,⟨Z3503,Z6923,Z3503,Z3503⟩⟩,⟨⟨(R Z780 u12 12),(R Z4921 u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1753,(R (R Z5576 u63 63) u127 127),Z1753,Z1753⟩,⟨Z2655,(R Z6318 u80 80),Z2655,Z2655⟩,⟨Z3719,Z7223,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R Z7253 u28 28),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),(R (R Z4936 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1761 u102 102),Z5591,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2660 u116 116),(R Z6334 u80 80),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4068,Z7612,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R Z5096 u84 84),Z1079,Z1079⟩,⟨(R Z1923 u117 117),(R Z5784 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2950 121),(R Z6596 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4287 u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1341,(R Z5231 u117 117),Z1341,Z1341⟩,⟨Z2207,Z5980,Z2207,Z2207⟩,⟨Z3319,(R Z6816 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z618,(R Z4590 u107 107),Z618,Z618⟩,⟨Z1574,(R Z5395 u90 90),Z1574,Z1574⟩,⟨(R (R Z2448 u107 107) u127 127),Z6158,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3521,(R Z6933 u80 80),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3782,(R Z7322 u28 28),(R u65 Z24 65)⟩,⟨(R u18 Z884 18),Z5000,(R u18 Z884 18),(R u18 Z884 18)⟩,⟨Z1797,(R Z5643 u117 117),Z1797,Z1797⟩,⟨(R Z2689 u56 56),Z6428,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4123 u84 84),(R (R Z7695 u28 28) u116 116),(R Z298 u102 102)⟩,⟨(R Z1128 u82 82),(R (R (R Z5137 u63 63) u84 84) u127 127),(R Z1128 u82 82),(R Z1128 u82 82)⟩,⟨(R u7 Z1993 7),(R Z5805 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6664,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z457,Z4342,Z457,Z457⟩,⟨Z1375,Z5292,Z1375,Z1375⟩,⟨Z2259,(R Z6022 u116 116),Z2259,Z2259⟩,⟨Z3357,(R Z6844 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z651,(R Z4636 u117 117),Z651,Z651⟩,⟨Z1614,Z5423,Z1614,Z1614⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6200,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3572,(R Z7014 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R (R Z7421 u80 80) u116 116),(R u1 Z40 1)⟩,⟨(R Z964 u84 84),(R (R Z5041 u63 63) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1827,(R (R Z5686 u63 63) u127 127),Z1827,Z1827⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6478,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4183 u84 84),(R Z7753 u28 28),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),Z5841,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3059 121),Z6728,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z512,Z4415,Z512,Z512⟩,⟨(R u76 Z1430 76),(R Z5321 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2310,Z6056,Z2310,Z2310⟩,⟨Z3422,Z6868,Z3422,Z3422⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z4689 u63 63) u127 127),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u1 Z1668 1),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2561,Z6244,Z2561,Z2561⟩,⟨Z3619,Z7067,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,(R (R Z7486 u80 80) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1027,(R Z5065 u84 84),Z1027,Z1027⟩,⟨Z1859,(R (R (R Z5760 u63 63) u107 107) u127 127),Z1859,Z1859⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z6539 u28 28),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z4227,(R Z7821 u116 116),(R u7 Z339 7)⟩,⟨(R u120 Z1223 120),(R Z5198 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2171,Z5886,Z2171,Z2171⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6770,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z586 76),Z4508,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1498,(R Z5374 u90 90),Z1498,Z1498⟩,⟨(R u126 Z2377 126),(R Z6110 u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3469,Z6895,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4731 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1712,(R (R Z5550 u63 63) u127 127),Z1712,Z1712⟩,⟨Z2620,(R Z6288 u116 116),Z2620,Z2620⟩,⟨Z3691,(R Z7156 u116 116),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3741,Z7261,(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R (R Z4948 u90 90) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,Z5615,Z1765,Z1765⟩,⟨(R Z2664 u116 116),(R (R Z6342 u80 80) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4088 u107 107),Z7622,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u18 Z1088 18),(R Z5107 u84 84),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨(R u38 Z1931 38),(R Z5790 u107 107),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u121 Z2954 121),Z6614,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4299 u90 90) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,(R (R Z5246 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2212,(R Z5990 u28 28),Z2212,Z2212⟩,⟨Z3324,Z6821,Z3324,Z3324⟩⟩,⟨⟨Z625,(R Z4596 u107 107),Z625,Z625⟩,⟨Z1580,(R (R Z5399 u90 90) u117 117),Z1580,Z1580⟩,⟨(R (R Z2452 u107 107) u127 127),Z6170,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3531,(R Z6940 u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3789,Z7337,(R u65 Z28 65)⟩,⟨Z919,(R Z5022 u107 107),Z919,Z919⟩,⟨(R Z1815 u107 107),(R Z5663 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2729,Z6440,Z2729,Z2729⟩⟩,⟨⟨(R u7 Z306 7),(R Z4139 u84 84),(R Z7735 u28 28),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),(R Z5152 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6694 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4352,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1379,(R (R Z5297 u63 63) u127 127),Z1379,Z1379⟩,⟨Z2280,Z6029,Z2280,Z2280⟩,⟨Z3375,Z6849,Z3375,Z3375⟩⟩,⟨⟨Z657,(R (R Z4648 u63 63) u127 127),Z657,Z657⟩,⟨(R (R Z1630 u30 30) u64 64),Z5447,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u57 Z2512 57),Z6210,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3591,(R Z7032 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,(R (R Z7442 u80 80) u116 116),(R u65 Z62 65)⟩,⟨Z969,(R (R Z5046 u63 63) u127 127),Z969,Z969⟩,⟨(R u40 Z1831 40),(R (R Z5692 u63 63) u127 127),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6488 u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4188 u63 63) u84 84) u127 127),(R (R Z7764 u28 28) u116 116),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),(R Z5176 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2099 57),(R (R Z5846 u63 63) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6740,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4420 u63 63) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1458,(R Z5333 u90 90),Z1458,Z1458⟩,⟨(R Z2320 u46 46),Z6074,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3428,(R Z6879 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R Z704 u80 80),(R Z4696 u117 117),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u1 Z1678 1),Z5489,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u18 Z2570 18),Z6252,(R u18 Z2570 18),(R u18 Z2570 18)⟩,⟨Z3644,(R Z7073 u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z141,Z3875,(R Z7578 u28 28),Z141⟩,⟨Z1046,(R (R (R Z5072 u63 63) u84 84) u127 127),Z1046,Z1046⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5767 u63 63) u127 127),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u57 Z2938 57),(R Z6548 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4247,(R Z7830 u116 116),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1235,(R Z5202 u90 90),Z1235,Z1235⟩,⟨Z2183,Z5950,Z2183,Z2183⟩,⟨(R u126 Z3197 126),(R Z6780 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4555 u107 107),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u126 Z1536 126),(R Z5380 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2390 126),Z6122,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3475,Z6900,Z3475,Z3475⟩⟩,⟨⟨(R u71 Z749 71),(R Z4907 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u38 Z1724 38),Z5559,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2632,(R Z6302 u80 80),Z2632,Z2632⟩,⟨Z3707,(R Z7178 u28 28),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R Z7290 u116 116),(R u1 Z16 1)⟩,⟨(R Z859 u82 82),Z4964,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1779,(R Z5623 u107 107),Z1779,Z1779⟩,⟨Z2670,Z6408,Z2670,Z2670⟩⟩,⟨⟨(R u38 Z265 38),Z4100,(R Z7643 u28 28),(R u38 Z265 38)⟩,⟨Z1105,(R Z5120 u84 84),Z1105,Z1105⟩,⟨(R (R u38 Z1949 38) u46 46),(R (R (R Z5795 u63 63) u107 107) u127 127),(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u121 Z2958 121),Z6638,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4311 u63 63) u90 90) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),(R Z5273 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2244,Z5998,Z2244,Z2244⟩,⟨Z3333,(R Z6829 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z635,(R (R (R Z4617 u63 63) u107 107) u127 127),Z635,Z635⟩,⟨Z1591,(R (R Z5404 u90 90) u117 117),Z1591,Z1591⟩,⟨Z2461,Z6182,Z2461,Z2461⟩,⟨Z3548,(R Z6969 u116 116),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3801,(R Z7359 u28 28),(R u65 Z32 65)⟩,⟨Z935,(R (R (R Z5028 u63 63) u107 107) u127 127),Z935,Z935⟩,⟨(R u40 Z1819 40),Z5670,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2740,(R Z6454 u28 28),Z2740,Z2740⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4154 u84 84) u107 107),(R Z7740 u28 28),(R u7 Z312 7)⟩,⟨(R u7 Z1145 7),(R (R Z5157 u84 84) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),(R Z5824 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3020 57),(R Z6712 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4368 u63 63) u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1388,(R (R Z5306 u63 63) u127 127),Z1388,Z1388⟩,⟨(R u76 Z2284 76),Z6034,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3382,Z6856,Z3382,Z3382⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4668,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1643,Z5466,Z1643,Z1643⟩,⟨(R u57 Z2522 57),Z6222,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3609,Z7055,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R (R (R Z7451 u28 28) u80 80) u116 116),(R u65 Z68 65)⟩,⟨Z976,(R (R (R Z5053 u63 63) u117 117) u127 127),Z976,Z976⟩,⟨(R u40 Z1835 40),(R (R Z5701 u63 63) u127 127),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R Z2848 u56 56),Z6508,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z330 71),Z4196,Z7779,(R u71 Z330 71)⟩,⟨Z1193,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1193,Z1193⟩,⟨(R u121 Z2128 121),(R (R Z5856 u63 63) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6754 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4466 u63 63) u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1469 u30 30),(R Z5350 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2332,Z6090,Z2332,Z2332⟩,⟨Z3445,(R Z6886 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4708 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),Z5494,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2607 u116 116),Z6260,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3651,(R (R Z7080 u80 80) u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3879,(R Z7590 u28 28),(R Z165 u12 12)⟩,⟨Z1054,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1054,Z1054⟩,⟨(R u38 Z1877 38),Z5772,(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R u57 Z2942 57),(R (R Z6562 u28 28) u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4252 u63 63) u127 127),(R Z7849 u116 116),(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),Z5210,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2188,Z5960,Z2188,Z2188⟩,⟨(R u126 Z3205 126),(R Z6790 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4568,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1553,(R (R Z5384 u90 90) u107 107),Z1553,Z1553⟩,⟨Z2402,Z6134,Z2402,Z2402⟩,⟨Z3498,Z6920,Z3498,Z3498⟩⟩,⟨⟨Z774,(R (R Z4917 u84 84) u117 117),Z774,Z774⟩,⟨Z1741,(R Z5568 u117 117),Z1741,Z1741⟩,⟨Z2637,(R (R Z6312 u28 28) u80 80),Z2637,Z2637⟩,⟨Z3713,(R Z7195 u80 80),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R Z7300 u80 80),(R u65 Z20 65)⟩,⟨(R u18 Z877 18),Z4983,(R u18 Z877 18),(R u18 Z877 18)⟩,⟨Z1789,(R (R Z5637 u63 63) u127 127),Z1789,Z1789⟩,⟨Z2680,(R Z6412 u28 28),Z2680,Z2680⟩⟩,⟨⟨Z294,Z4116,(R Z7683 u116 116),Z294⟩,⟨(R Z1124 u82 82),(R Z5131 u84 84),(R Z1124 u82 82),(R Z1124 u82 82)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5800 u107 107),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u121 Z2962 121),(R Z6648 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z436,Z4332,Z436,Z436⟩,⟨Z1370,Z5285,Z1370,Z1370⟩,⟨Z2250,Z6008,Z2250,Z2250⟩,⟨Z3351,(R Z6839 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z646,Z4624,Z646,Z646⟩,⟨(R Z1603 u127 127),(R (R Z5413 u90 90) u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2481,Z6192,Z2481,Z2481⟩,⟨Z3564,(R Z6993 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3809,(R Z7393 u116 116),(R u1 Z36 1)⟩,⟨Z942,(R (R Z5035 u63 63) u127 127),Z942,Z942⟩,⟨(R u40 Z1823 40),(R Z5678 u107 107),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2772,Z6464,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z317 7),(R Z4168 u84 84),(R Z7745 u28 28),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u40 (R u38 Z2041 38) 40),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨(R u57 Z3033 57),(R Z6716 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z491 u90 90),Z4396,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1392,(R Z5315 u90 90),Z1392,Z1392⟩,⟨(R u76 Z2288 76),(R Z6042 u80 80),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3388,Z6863,Z3388,Z3388⟩⟩,⟨⟨Z687,(R (R Z4672 u63 63) u127 127),Z687,Z687⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5473 u107 107),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u121 Z2542 121),Z6232,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3614,Z7061,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3861,(R Z7461 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u18 Z983 18),(R Z5059 u84 84),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z1842,(R Z5755 u107 107),Z1842,Z1842⟩,⟨(R u120 Z2858 120),Z6532,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z334,Z4215,(R Z7801 u116 116),Z334⟩,⟨(R Z1207 u56 56),(R (R (R Z5192 u63 63) u84 84) u127 127),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2157 u46 46),(R (R (R Z5865 u63 63) u117 117) u127 127),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3124,Z6758,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z576 76),Z4486,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1487,(R Z5357 u90 90),Z1487,Z1487⟩,⟨Z2344,Z6102,Z2344,Z2344⟩,⟨Z3452,(R Z6891 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),(R (R Z5508 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2612 u82 82) u116 116),Z6272,(R (R Z2612 u82 82) u116 116),(R (R Z2612 u82 82) u116 116)⟩,⟨Z3675,(R Z7134 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4052 u84 84),(R (R Z7595 u28 28) u116 116),(R Z190 u84 84)⟩,⟨(R Z1074 u117 117),(R (R Z5083 u84 84) u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1897,Z5777,Z1897,Z1897⟩,⟨(R u57 Z2946 57),Z6586,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4276 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),Z5216,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2198,Z5968,Z2198,Z2198⟩,⟨(R u126 Z3209 126),(R Z6808 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z606,Z4583,Z606,Z606⟩,⟨Z1558,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z1558,Z1558⟩,⟨Z2423,Z6144,Z2423,Z2423⟩,⟨Z3505,Z6925,Z3505,Z3505⟩⟩,⟨⟨(R Z783 u12 12),(R Z4928 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1754,(R (R Z5580 u63 63) u127 127),Z1754,Z1754⟩,⟨Z2656,(R Z6322 u80 80),Z2656,Z2656⟩,⟨Z3722,(R Z7225 u116 116),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,(R Z7254 u28 28),(R u1 Z5 1)⟩,⟨(R u1 Z825 1),(R (R Z4943 u90 90) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1762,Z5596,Z1762,Z1762⟩,⟨(R Z2661 u116 116),(R Z6336 u80 80),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4071,Z7614,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1080,(R Z5097 u84 84),Z1080,Z1080⟩,⟨(R u40 (R u38 Z1925 38) 40),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u121 Z2951 121),Z6600,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4288 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1352,Z5241,Z1352,Z1352⟩,⟨Z2208,Z5982,Z2208,Z2208⟩,⟨Z3321,Z6817,Z3321,Z3321⟩⟩,⟨⟨Z620,(R Z4592 u107 107),Z620,Z620⟩,⟨(R Z1577 u63 63),(R (R (R Z5396 u63 63) u90 90) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2449 u107 107),Z6160,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3522,(R Z6934 u80 80),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3783,Z7329,(R u65 Z25 65)⟩,⟨(R u18 Z885 18),(R Z5017 u117 117),(R u18 Z885 18),(R u18 Z885 18)⟩,⟨Z1803,(R (R Z5646 u63 63) u127 127),Z1803,Z1803⟩,⟨(R Z2691 u56 56),Z6434,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4128 u84 84) u90 90),Z7727,(R u7 Z302 7)⟩,⟨Z1129,(R (R Z5148 u84 84) u107 107),Z1129,Z1129⟩,⟨(R u7 Z1995 7),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6668 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z459,Z4343,Z459,Z459⟩,⟨Z1376,Z5293,Z1376,Z1376⟩,⟨(R Z2264 u12 12),(R Z6024 u116 116),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3359,(R Z6845 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z652,Z4644,Z652,Z652⟩,⟨(R (R Z1627 u28 28) u30 30),Z5424,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z6202,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3574,(R Z7020 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3824,(R (R Z7424 u28 28) u80 80),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z966 u84 84),Z5042,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1828,Z5688,Z1828,Z1828⟩,⟨(R u62 Z2790 62),Z6480,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4184 u84 84),(R Z7755 u28 28),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),(R Z5172 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),(R (R Z5842 u63 63) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6729 u116 116),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R Z514 u12 12),Z4416,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u76 Z1439 76),(R (R Z5323 u90 90) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2313,(R Z6062 u28 28),Z2313,Z2313⟩,⟨Z3424,Z6871,Z3424,Z3424⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z4690 u63 63) u127 127),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u1 Z1669 1),(R Z5484 u117 117),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2563,Z6245,Z2563,Z2563⟩,⟨Z3620,(R Z7069 u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,(R Z7568 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,(R Z5067 u84 84),Z1032,Z1032⟩,⟨(R (R Z1865 u104 104) u116 116),Z5761,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z6542 u28 28),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4228,Z7822,(R u7 Z340 7)⟩,⟨(R u120 Z1224 120),(R (R Z5199 u90 90) u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2173,Z5918,Z2173,Z2173⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6771,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4510 u63 63) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1499,(R Z5375 u90 90),Z1499,Z1499⟩,⟨(R u126 Z2380 126),(R Z6112 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3470,Z6897,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4732 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u38 Z1713 38),(R Z5552 u107 107),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨Z2623,Z6292,Z2623,Z2623⟩,⟨Z3692,(R Z7168 u116 116),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3752,Z7262,(R u1 Z13 1)⟩,⟨(R u65 Z853 65),(R Z4950 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1767,(R (R Z5616 u63 63) u127 127),Z1767,Z1767⟩,⟨Z2665,(R (R Z6344 u80 80) u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4092,Z7627,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u18 Z1095 18),(R Z5108 u84 84),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u38 Z1934 38),(R Z5791 u107 107),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u121 Z2955 121),Z6620,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4300 u90 90) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1359,(R Z5254 u117 117),Z1359,Z1359⟩,⟨Z2213,(R Z5992 u28 28),Z2213,Z2213⟩,⟨Z3325,Z6822,Z3325,Z3325⟩⟩,⟨⟨Z626,(R Z4600 u107 107),Z626,Z626⟩,⟨Z1582,(R Z5401 u90 90),Z1582,Z1582⟩,⟨(R (R Z2453 u107 107) u127 127),Z6172,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3545,(R Z6942 u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3792,(R Z7341 u116 116),(R u65 Z29 65)⟩,⟨Z922,(R Z5023 u107 107),Z922,Z922⟩,⟨(R Z1816 u107 107),Z5665,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2732,(R Z6444 u116 116),Z2732,Z2732⟩⟩,⟨⟨(R u7 Z308 7),(R Z4142 u84 84),(R Z7737 u28 28),(R u7 Z308 7)⟩,⟨(R u7 Z1139 7),(R (R Z5153 u84 84) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),Z5817,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6702 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4356 u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1384,(R Z5299 u117 117),Z1384,Z1384⟩,⟨(R u76 Z2281 76),Z6030,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3376,Z6850,Z3376,Z3376⟩⟩,⟨⟨Z663,Z4654,Z663,Z663⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5450 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2515 57),Z6212,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3593,(R Z7034 u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3835,(R (R Z7445 u28 28) u80 80),(R u65 Z63 65)⟩,⟨(R u18 Z971 18),(R Z5047 u117 117),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨Z1832,(R Z5694 u117 117),Z1832,Z1832⟩,⟨(R u126 Z2816 126),Z6490,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4191 u90 90),(R (R Z7766 u28 28) u116 116),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2115 121),(R Z5848 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6741,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z519,Z4431,Z519,Z519⟩,⟨Z1459,(R (R Z5336 u90 90) u117 117),Z1459,Z1459⟩,⟨Z2323,Z6076,Z2323,Z2323⟩,⟨Z3430,(R Z6881 u116 116),Z3430,Z3430⟩⟩,⟨⟨Z705,Z4704,Z705,Z705⟩,⟨Z1680,(R Z5490 u117 117),Z1680,Z1680⟩,⟨Z2572,(R Z6254 u28 28),Z2572,Z2572⟩,⟨Z3645,(R Z7075 u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3876,(R Z7586 u116 116),(R Z162 u12 12)⟩,⟨Z1047,(R (R Z5073 u84 84) u90 90),Z1047,Z1047⟩,⟨(R (R Z1870 u104 104) u116 116),Z5768,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u57 Z2939 57),(R Z6554 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4248,Z7837,(R u40 (R u7 Z344 7) 40)⟩,⟨(R u57 Z1239 57),(R (R Z5204 u90 90) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2185,Z5954,Z2185,Z2185⟩,⟨(R u126 Z3198 126),(R Z6781 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4556 u107 107),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u126 Z1541 126),(R (R (R Z5381 u63 63) u90 90) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2393 126),Z6124,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3489,Z6901,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4912 u84 84) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1726,Z5560,Z1726,Z1726⟩,⟨Z2633,(R Z6304 u80 80),Z2633,Z2633⟩,⟨Z3708,Z7179,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3759,(R Z7294 u80 80),(R u1 Z17 1)⟩,⟨(R u18 Z866 18),(R (R Z4965 u63 63) u127 127),(R u18 Z866 18),(R u18 Z866 18)⟩,⟨Z1782,(R (R Z5631 u63 63) u127 127),Z1782,Z1782⟩,⟨Z2674,(R Z6409 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u38 Z267 38),Z4104,(R Z7646 u28 28),(R u38 Z267 38)⟩,⟨Z1116,(R (R Z5123 u84 84) u117 117),Z1116,Z1116⟩,⟨Z1977,(R Z5796 u107 107),Z1977,Z1977⟩,⟨(R u121 Z2959 121),Z6642,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4312 u63 63) u90 90) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1364 u28 28),(R (R Z5276 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2245,Z6002,Z2245,Z2245⟩,⟨Z3337,Z6832,Z3337,Z3337⟩⟩,⟨⟨Z637,(R (R (R Z4618 u63 63) u107 107) u127 127),Z637,Z637⟩,⟨Z1600,(R Z5406 u90 90),Z1600,Z1600⟩,⟨(R u40 Z2463 40),Z6184,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3550,(R Z6972 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3805,Z7367,(R u65 Z33 65)⟩,⟨Z938,Z5029,Z938,Z938⟩,⟨Z1820,(R (R Z5671 u63 63) u127 127),Z1820,Z1820⟩,⟨Z2741,(R Z6456 u28 28),Z2741,Z2741⟩⟩,⟨⟨(R u7 Z314 7),(R Z4160 u84 84),(R Z7741 u28 28),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),(R (R Z5158 u84 84) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),(R (R Z5827 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3021 57),Z6713,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z479 76),Z4376,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1389,(R Z5308 u117 117),Z1389,Z1389⟩,⟨Z2285,Z6036,Z2285,Z2285⟩,⟨Z3384,Z6859,Z3384,Z3384⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4669 u63 63) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1654 u128 128),Z5468,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u57 Z2524 57),Z6224,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3610,Z7056,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,(R Z7454 u80 80),(R u65 Z70 65)⟩,⟨Z977,(R (R Z5056 u63 63) u127 127),Z977,Z977⟩,⟨(R u40 Z1836 40),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R (R Z2849 u56 56) u63 63),Z6512,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z331 71),Z4197,(R Z7780 u116 116),(R u71 Z331 71)⟩,⟨Z1203,(R Z5185 u84 84),Z1203,Z1203⟩,⟨Z2136,(R Z5858 u117 117),Z2136,Z2136⟩,⟨(R (R Z3119 u116 116) u128 128),Z6755,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4467 u63 63) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1470 u30 30),(R (R (R Z5351 u63 63) u90 90) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2334,Z6092,Z2334,Z2334⟩,⟨Z3446,Z6888,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z714 7),(R Z4715 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),(R (R Z5498 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2608 u82 82) u116 116),Z6262,(R (R Z2608 u82 82) u116 116),(R (R Z2608 u82 82) u116 116)⟩,⟨Z3658,(R Z7081 u80 80),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3881,(R Z7591 u28 28),(R Z166 u12 12)⟩,⟨Z1070,(R (R Z5080 u84 84) u90 90),Z1070,Z1070⟩,⟨(R u38 Z1879 38),(R (R Z5773 u63 63) u127 127),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u57 Z2943 57),Z6572,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4263 u90 90),(R Z7851 u116 116),(R (R Z386 u80 80) u104 104)⟩,⟨(R u57 Z1250 57),Z5212,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2193,Z5962,Z2193,Z2193⟩,⟨(R u126 Z3206 126),(R (R Z6791 u80 80) u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4572,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1554,(R (R Z5385 u90 90) u107 107),Z1554,Z1554⟩,⟨Z2403,Z6136,Z2403,Z2403⟩,⟨Z3500,Z6921,Z3500,Z3500⟩⟩,⟨⟨Z778,(R Z4919 u84 84),Z778,Z778⟩,⟨Z1746,(R (R Z5571 u63 63) u127 127),Z1746,Z1746⟩,⟨Z2651,(R Z6314 u80 80),Z2651,Z2651⟩,⟨Z3715,(R (R Z7200 u80 80) u116 116),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R Z7301 u80 80),(R u65 Z21 65)⟩,⟨(R u18 Z878 18),Z4989,(R u18 Z878 18),(R u18 Z878 18)⟩,⟨Z1790,(R Z5639 u117 117),Z1790,Z1790⟩,⟨Z2681,Z6416,Z2681,Z2681⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4118 u63 63) u127 127),(R Z7688 u28 28),(R Z295 u102 102)⟩,⟨(R Z1125 u82 82),(R Z5132 u84 84),(R Z1125 u82 82),(R Z1125 u82 82)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u121 Z2963 121),Z6652,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z440,(R Z4336 u107 107),Z440,Z440⟩,⟨Z1372,(R Z5288 u117 117),Z1372,Z1372⟩,⟨Z2253,Z6014,Z2253,Z2253⟩,⟨Z3352,(R Z6840 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z647,Z4628,Z647,Z647⟩,⟨(R Z1604 u127 127),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6194 u28 28),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3566,(R Z6995 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3818,(R Z7412 u80 80),(R u1 Z37 1)⟩,⟨Z943,Z5036,Z943,Z943⟩,⟨(R u40 Z1824 40),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u62 Z2777 62),Z6466,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4170 u84 84),(R (R Z7746 u28 28) u116 116),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),(R Z5165 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u40 (R u38 Z2045 38) 40),(R (R Z5837 u63 63) u127 127),(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R u57 Z3034 57),Z6719,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z493,Z4397,Z493,Z493⟩,⟨Z1393,(R Z5317 u90 90),Z1393,Z1393⟩,⟨(R Z2289 u107 107),(R Z6044 u80 80),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3390,Z6865,Z3390,Z3390⟩⟩,⟨⟨Z695,(R Z4680 u117 117),Z695,Z695⟩,⟨Z1659,(R Z5474 u107 107),Z1659,Z1659⟩,⟨(R u121 Z2547 121),(R Z6234 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3615,Z7062,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3862,(R (R Z7466 u80 80) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u18 Z986 18),(R Z5060 u84 84),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1846,(R Z5756 u107 107),Z1846,Z1846⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6534 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4216,(R Z7813 u116 116),(R u7 Z335 7)⟩,⟨(R u120 Z1212 120),(R Z5193 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2159 u46 46),(R (R Z5868 u63 63) u127 127),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6761,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z580 76),Z4487,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1495,(R Z5358 u90 90),Z1495,Z1495⟩,⟨Z2345,Z6104,Z2345,Z2345⟩,⟨Z3454,Z6892,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),(R Z5517 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z6278,Z2613,Z2613⟩,⟨Z3677,(R (R Z7135 u28 28) u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z194,Z4056,(R Z7596 u28 28),Z194⟩,⟨(R Z1075 u117 117),(R (R Z5086 u84 84) u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R Z5778 u63 63) u127 127),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u57 Z2947 57),Z6588,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4279 u90 90) u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1279 121),(R Z5218 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2200,(R Z5970 u80 80),Z2200,Z2200⟩,⟨(R (R u126 Z3210 126) u128 128),Z6811,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z609,Z4584,Z609,Z609⟩,⟨Z1559,(R Z5390 u90 90),Z1559,Z1559⟩,⟨(R Z2425 u63 63),Z6146,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3506,Z6926,Z3506,Z3506⟩⟩,⟨⟨Z811,Z4931,Z811,Z811⟩,⟨Z1758,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1758,Z1758⟩,⟨Z2657,(R Z6324 u80 80),Z2657,Z2657⟩,⟨Z3727,(R Z7228 u28 28),Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3738,(R (R Z7255 u28 28) u116 116),(R u1 Z6 1)⟩,⟨(R u1 Z827 1),(R Z4945 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1763 u102 102),(R (R Z5597 u63 63) u127 127),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2662 u116 116),(R Z6338 u80 80),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4076,(R Z7616 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u18 Z1082 18),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u40 (R u38 Z1927 38) 40),(R (R Z5788 u63 63) u127 127),(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u121 Z2952 121),Z6604,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4291 u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1353,(R Z5243 u117 117),Z1353,Z1353⟩,⟨Z2209,Z5984,Z2209,Z2209⟩,⟨Z3322,Z6818,Z3322,Z3322⟩⟩,⟨⟨Z621,(R Z4594 u107 107),Z621,Z621⟩,⟨(R Z1578 u63 63),(R Z5397 u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6162 u116 116),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3524,(R Z6937 u80 80),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3784,Z7332,(R u65 Z26 65)⟩,⟨(R u18 Z887 18),(R (R Z5020 u63 63) u127 127),(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R Z1813 u107 107),(R (R (R Z5649 u63 63) u117 117) u127 127),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2723,Z6436,Z2723,Z2723⟩⟩,⟨⟨(R u7 Z304 7),(R Z4132 u84 84),(R Z7733 u28 28),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),(R Z5150 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6672,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z460,Z4344,Z460,Z460⟩,⟨Z1377,(R Z5294 u117 117),Z1377,Z1377⟩,⟨(R Z2267 u12 12),Z6026,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3372,(R (R Z6846 u28 28) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z653,(R (R Z4646 u63 63) u127 127),Z653,Z653⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5427 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2507,Z6206,Z2507,Z2507⟩,⟨Z3579,Z7024,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3825,(R Z7427 u80 80),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z967 u84 84),(R Z5043 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z1829 40),(R Z5689 u117 117),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6484,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R Z7757 u28 28) u116 116),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),(R Z5173 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2095 57),(R Z5843 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3071,Z6732,Z3071,Z3071⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4418 u63 63) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5326 u63 63) u90 90) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2316 u46 46),(R Z6064 u28 28),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3425,(R Z6872 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z4691 u63 63) u127 127),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u1 Z1672 1),(R (R Z5487 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u18 Z2564 18),Z6246,(R u18 Z2564 18),(R u18 Z2564 18)⟩,⟨Z3627,(R Z7070 u80 80),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3873,Z7572,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1038,(R (R Z5069 u84 84) u117 117),Z1038,Z1038⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5764 u117 117),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z6544 u28 28),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4231,Z7827,(R u40 (R u7 Z341 7) 40)⟩,⟨(R u120 Z1228 120),(R Z5200 u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2177,Z5930,Z2177,Z2177⟩,⟨(R u62 Z3181 62),Z6772,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4511 u63 63) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u126 Z1530 126),(R Z5376 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2384 126),Z6118,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3471,Z6898,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z746 71),(R Z4904 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u38 Z1718 38),(R (R Z5555 u107 107) u117 117),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨Z2625,(R Z6298 u80 80),Z2625,Z2625⟩,⟨Z3694,(R Z7170 u116 116),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3753,(R Z7276 u116 116),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1770,(R Z5618 u107 107),Z1770,Z1770⟩,⟨Z2668,(R Z6348 u80 80),Z2668,Z2668⟩⟩,⟨⟨Z247,Z4095,(R Z7628 u116 116),Z247⟩,⟨(R Z1100 u30 30),(R (R Z5111 u84 84) u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u40 (R u38 Z1936 38) 40),(R (R Z5792 u107 107) u117 117),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R u121 Z2956 121),(R Z6622 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4307 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1360,(R (R Z5257 u63 63) u127 127),Z1360,Z1360⟩,⟨Z2242,Z5994,Z2242,Z2242⟩,⟨Z3326,Z6823,Z3326,Z3326⟩⟩,⟨⟨Z631,(R (R Z4608 u107 107) u117 117),Z631,Z631⟩,⟨Z1585,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1585,Z1585⟩,⟨Z2454,(R Z6174 u80 80),Z2454,Z2454⟩,⟨Z3546,(R (R Z6944 u80 80) u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3795,(R Z7353 u28 28),(R u65 Z30 65)⟩,⟨Z924,(R (R Z5025 u107 107) u117 117),Z924,Z924⟩,⟨(R Z1817 u107 107),Z5667,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2735,Z6448,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z309 7),(R Z4144 u84 84),(R Z7738 u28 28),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),(R Z5155 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),(R Z5819 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6704 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z470 76),Z4364,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1386,Z5301,Z1386,Z1386⟩,⟨Z2282,Z6031,Z2282,Z2282⟩,⟨Z3378,Z6853,Z3378,Z3378⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4660 u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1634,(R (R Z5453 u63 63) u127 127),Z1634,Z1634⟩,⟨(R u57 Z2518 57),Z6218,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3595,Z7037,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3837,(R (R Z7446 u28 28) u80 80),(R u65 Z65 65)⟩,⟨(R u18 Z973 18),(R (R Z5050 u63 63) u127 127),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1833,Z5696,Z1833,Z1833⟩,⟨Z2825,Z6492,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z328 71),(R Z4192 u90 90),(R (R Z7768 u28 28) u116 116),(R u71 Z328 71)⟩,⟨Z1182,(R (R Z5179 u84 84) u117 117),Z1182,Z1182⟩,⟨(R u121 Z2117 121),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6746 u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4453 u117 117),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1461,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1461,Z1461⟩,⟨Z2325,Z6080,Z2325,Z2325⟩,⟨Z3441,Z6884,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4706 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),Z5492,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u18 Z2576 18),(R Z6256 u28 28),(R u18 Z2576 18),(R u18 Z2576 18)⟩,⟨Z3647,(R Z7076 u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3877,(R Z7588 u28 28),(R Z163 u12 12)⟩,⟨Z1049,(R (R Z5076 u84 84) u90 90),Z1049,Z1049⟩,⟨Z1871,Z5769,Z1871,Z1871⟩,⟨(R u57 Z2940 57),(R Z6558 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4250 u63 63) u127 127),(R Z7838 u116 116),(R u71 Z361 71)⟩,⟨(R u57 Z1242 57),(R Z5206 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2186,Z5956,Z2186,Z2186⟩,⟨(R u126 Z3199 126),(R (R Z6783 u28 28) u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4560,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u126 Z1542 126),(R (R Z5382 u90 90) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2396 u102 102),(R Z6130 u28 28),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3491,(R Z6915 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R Z754 u80 80),(R Z4914 u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u38 Z1729 38),(R Z5562 u117 117),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2634,(R Z6308 u80 80),Z2634,Z2634⟩,⟨Z3710,Z7185,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R Z7295 u80 80),(R u1 Z18 1)⟩,⟨(R u18 Z873 18),Z4971,(R u18 Z873 18),(R u18 Z873 18)⟩,⟨Z1787,Z5632,Z1787,Z1787⟩,⟨Z2675,(R Z6410 u28 28),Z2675,Z2675⟩⟩,⟨⟨Z268,(R Z4108 u117 117),(R (R Z7650 u28 28) u116 116),Z268⟩,⟨Z1118,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1118,Z1118⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5797 u107 107),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u121 Z2960 121),Z6644,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4316,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),(R Z5279 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2247,Z6004,Z2247,Z2247⟩,⟨Z3339,Z6833,Z3339,Z3339⟩⟩,⟨⟨Z641,(R (R (R Z4619 u63 63) u107 107) u127 127),Z641,Z641⟩,⟨(R Z1601 u127 127),(R (R (R Z5407 u63 63) u90 90) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u40 Z2472 40),Z6186,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3551,Z6979,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3806,(R Z7375 u116 116),(R u65 Z34 65)⟩,⟨Z940,(R Z5032 u117 117),Z940,Z940⟩,⟨Z1821,(R Z5673 u107 107),Z1821,Z1821⟩,⟨Z2743,Z6460,Z2743,Z2743⟩⟩,⟨⟨(R u7 Z315 7),(R Z4162 u84 84),(R Z7742 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),(R (R Z5159 u84 84) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2024 u104 104),(R (R Z5831 u63 63) u127 127),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3022 57),Z6714,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z481 76),Z4392,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1390,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1390,Z1390⟩,⟨(R u76 Z2286 76),Z6038,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3385,Z6860,Z3385,Z3385⟩⟩,⟨⟨Z683,(R (R Z4670 u63 63) u127 127),Z683,Z683⟩,⟨(R (R Z1655 u80 80) u128 128),Z5471,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u121 Z2535 121),(R Z6226 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3611,(R Z7058 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3859,(R Z7457 u80 80),(R Z87 u82 82)⟩,⟨Z980,(R (R Z5057 u84 84) u90 90),Z980,Z980⟩,⟨(R u40 Z1837 40),(R (R Z5707 u63 63) u127 127),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R (R Z2850 u56 56) u63 63),Z6520,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z332 71),Z4200,Z7791,(R u71 Z332 71)⟩,⟨(R Z1205 u56 56),(R (R (R Z5186 u63 63) u84 84) u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2145,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2145,Z2145⟩,⟨(R Z3120 u128 128),Z6756,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4478 u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1472 u30 30),(R Z5353 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2336,(R Z6096 u116 116),Z2336,Z2336⟩,⟨Z3447,Z6889,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z716 7),(R Z4716 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),(R (R Z5502 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2610 u82 82) u116 116),Z6264,(R (R Z2610 u82 82) u116 116),(R (R Z2610 u82 82) u116 116)⟩,⟨Z3663,(R Z7097 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3918,(R Z7593 u28 28),(R u76 Z182 76)⟩,⟨(R Z1072 u117 117),(R (R Z5081 u84 84) u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1885,Z5774,Z1885,Z1885⟩,⟨(R u57 Z2944 57),Z6576,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z387,(R Z4267 u90 90),Z387,Z387⟩,⟨(R u121 Z1274 121),Z5214,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2194,Z5964,Z2194,Z2194⟩,⟨(R u126 Z3207 126),Z6806,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z599,(R Z4575 u117 117),Z599,Z599⟩,⟨Z1555,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1555,Z1555⟩,⟨Z2405,Z6138,Z2405,Z2405⟩,⟨Z3501,(R Z6922 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4920 u63 63) u84 84) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1752,(R Z5573 u117 117),Z1752,Z1752⟩,⟨Z2652,(R Z6316 u80 80),Z2652,Z2652⟩,⟨Z3716,(R Z7217 u28 28),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,(R Z7303 u80 80),(R u65 Z22 65)⟩,⟨(R u18 Z879 18),Z4995,(R u18 Z879 18),(R u18 Z879 18)⟩,⟨Z1791,Z5641,Z1791,Z1791⟩,⟨Z2682,Z6420,Z2682,Z2682⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4119 u63 63) u127 127),(R Z7689 u28 28),(R Z296 u102 102)⟩,⟨Z1126,(R Z5133 u84 84),Z1126,Z1126⟩,⟨(R u7 Z1990 7),(R Z5802 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2964 121),Z6658,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z446,Z4340,Z446,Z446⟩,⟨Z1373,Z5290,Z1373,Z1373⟩,⟨Z2254,Z6018,Z2254,Z2254⟩,⟨Z3353,(R Z6841 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z649,Z4632,Z649,Z649⟩,⟨(R Z1605 u127 127),(R (R (R Z5417 u63 63) u90 90) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6196 u28 28),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3569,(R Z6997 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3820,(R (R Z7413 u28 28) u80 80),(R u18 (R u1 Z38 1) 18)⟩,⟨Z958,Z5037,Z958,Z958⟩,⟨(R u40 Z1825 40),Z5680,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6468,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4172 u84 84),(R Z7751 u28 28),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),(R Z5167 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R u40 Z2055 40) u56 56),Z5838,(R (R u40 Z2055 40) u56 56),(R (R u40 Z2055 40) u56 56)⟩,⟨(R u121 Z3046 121),Z6722,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z506,Z4400,Z506,Z506⟩,⟨(R u76 Z1426 76),(R Z5319 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2295,Z6050,Z2295,Z2295⟩,⟨Z3413,Z6866,Z3413,Z3413⟩⟩,⟨⟨Z696,Z4687,Z696,Z696⟩,⟨(R u1 Z1663 1),(R Z5475 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),(R Z6236 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3616,Z7064,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3863,(R (R Z7472 u80 80) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z989,(R Z5063 u84 84),Z989,Z989⟩,⟨Z1848,(R (R Z5757 u107 107) u117 117),Z1848,Z1848⟩,⟨(R u120 Z2908 120),(R Z6536 u28 28),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4219 u107 107),(R Z7815 u116 116),(R u7 Z336 7)⟩,⟨(R u120 Z1217 120),(R Z5194 u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2161 u46 46),(R (R (R Z5871 u63 63) u117 117) u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6762 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z581 76),Z4488,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1496,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1496,Z1496⟩,⟨Z2346,Z6106,Z2346,Z2346⟩,⟨Z3456,Z6893,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4729 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),(R Z5528 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2616,Z6284,Z2616,Z2616⟩,⟨Z3689,Z7145,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4060 u90 90),Z7602,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z1076,Z1076⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5779 u117 117),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u57 Z2948 57),Z6592,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4283 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1280 121),(R (R Z5221 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2202,(R Z5972 u80 80),Z2202,Z2202⟩,⟨Z3317,Z6812,Z3317,Z3317⟩⟩,⟨⟨Z612,(R (R Z4586 u63 63) u127 127),Z612,Z612⟩,⟨Z1564,(R Z5391 u90 90),Z1564,Z1564⟩,⟨Z2429,Z6148,Z2429,Z2429⟩,⟨Z3517,Z6928,Z3517,Z3517⟩⟩,⟨⟨(R u18 (R u1 Z814 1) 18),(R Z4933 u117 117),(R u18 (R u1 Z814 1) 18),(R u18 (R u1 Z814 1) 18)⟩,⟨(R Z1759 u102 102),(R (R Z5586 u63 63) u127 127),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2658,(R Z6326 u80 80),Z2658,Z2658⟩,⟨Z3729,Z7232,Z3729,Z3729⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39174 ok39174)
