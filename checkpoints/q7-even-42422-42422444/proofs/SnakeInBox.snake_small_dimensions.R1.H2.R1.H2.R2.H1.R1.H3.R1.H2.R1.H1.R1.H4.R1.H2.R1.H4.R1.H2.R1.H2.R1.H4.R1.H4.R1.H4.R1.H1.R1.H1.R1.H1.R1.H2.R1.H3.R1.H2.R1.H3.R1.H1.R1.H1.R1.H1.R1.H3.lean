import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s27077 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 119858310889516) (lf 286739) (lf 286739)) (node (lf 11437512780695877238806) (lf 1144026463994478644) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 140202833862815) (lf 138000521101360) (lf 140202833862815) (lf 140202833862815)) (lf 3408183)) (node (node (lf 663601) (lf 125358016593996) (lf 663601) (lf 663601)) (node (lf 106115557171361) (lf 105560230330426) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076870067985174806694) (lf 882795691481792520) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391859)) (node (node (lf 105563922088088) (lf 105557411708968) (lf 105563922088088) (lf 105563922088088)) (node (lf 1486246156249423938) (lf 9150566957436944203852) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 2007251) (lf 738671708118220820) (lf 2007251) (lf 2007251)) (lf 100064886702132)) (node (node (lf 95668988559498) (lf 9150485875051465343020) (lf 95668988559498) (lf 95668988559498)) (node (lf 1827027) (lf 137998105182220) (lf 1827027) (lf 1827027)) (node (lf 1810621) (lf 891800692518862880) (lf 1810621) (lf 1810621)) (lf 900803493189976088))) (node (node (node (lf 7158066364012550996100) (lf 15435874356) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1116998273120780440) (lf 1117018059967332404) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 123710025212065) (lf 1130534361105285182) (lf 123710025212065) (lf 123710025212065)) (lf 3522881)) (node (node (lf 10182981044251920580612) (lf 136354072559706) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 13624713411) (lf 1117012562409111610) (lf 13624713411) (lf 13624713411)) (node (lf 109412288176133265261609034) (lf 96762392346632) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3506557)) (node (node (lf 12013854883) (lf 1117002666804314152) (lf 12013854883) (lf 12013854883)) (node (lf 100344827939107644646129676) (lf 8412724223781565628506) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2040053) (lf 999880487445594132) (lf 2040053) (lf 2040053)) (lf 136348770959418)) (node (node (lf 103915728511117) (lf 1008900881645305900) (lf 103915728511117) (lf 103915728511117)) (node (lf 15101239497) (lf 1130494776270176282) (lf 15101239497) (lf 15101239497)) (node (lf 17249067201) (lf 1071957877390688292) (lf 17249067201) (lf 17249067201)) (lf 9371765728147973521432))) (node (node (node (lf 4899151881) (lf 12885426234) (lf 4899151881) (lf 4899151881)) (node (lf 69823350956087) (lf 1144014369366425654) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007331) (lf 101164465094664) (lf 15504007331) (lf 15504007331)) (lf 3539285)) (node (node (lf 18143619768329) (lf 139654620758136) (lf 18143619768329) (lf 18143619768329)) (node (lf 117111747289283) (lf 9150593972437638709312) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906676909) (lf 130849266335752) (lf 15906676909) (lf 15906676909)) (lf 1116976279800709144)) (node (node (lf 125355869642914) (lf 1144034160575987752) (lf 125355869642914) (lf 125355869642914)) (node (lf 16040714439) (lf 1117018059967381604) (lf 16040714439) (lf 16040714439)) (node (lf 2023655) (lf 108863999754262) (lf 2023655) (lf 2023655)) (lf 1035944471856726100)) (node (node (lf 16040452267) (lf 1116992771199516724) (lf 16040452267) (lf 16040452267)) (node (lf 9224371956933029675210) (lf 1130507970812559392) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178773) (lf 909820588586516522) (lf 3178773) (lf 3178773)) (lf 9371900836136794882072))) (node (node (node (lf 1302663) (lf 126456722931776) (lf 1302663) (lf 1302663)) (node (lf 1144019320927797406) (lf 8486457137089800208438) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 9003074083391570215076) (lf 91262015422472) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506533)) (node (node (lf 981871590588432522) (lf 105557411659816) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 179227241013314) (lf 9150566955237920948296) (lf 179227241013314) (lf 179227241013314)) (node (lf 1941681) (lf 891813890684928012) (lf 1941681) (lf 1941681)) (lf 15436177510)) (node (node (lf 22542605918217) (lf 1026915279751774252) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728659) (lf 138000118136840) (lf 1728659) (lf 1728659)) (node (lf 2056411) (lf 828753601639006240) (lf 2056411) (lf 2056411)) (lf 10200973336)) (node (node (lf 3959873587) (lf 1026926274868150324) (lf 3959873587) (lf 3959873587)) (node (lf 15101305045) (lf 1130507971215212582) (lf 15101305045) (lf 15101305045)) (node (lf 3457321) (lf 909835988728627270) (lf 3457321) (lf 3457321)) (lf 13422362664)))) (node (node (node (node (lf 1204357) (lf 11543593004) (lf 1204357) (lf 1204357)) (node (lf 135802102669479) (lf 1035944469373550644) (lf 135802102669479) (lf 135802102669479)) (node (lf 140202699612367) (lf 138001461477438) (lf 140202699612367) (lf 140202699612367)) (lf 3359035)) (node (node (lf 1812127763) (lf 139651667968076) (lf 1812127763) (lf 1812127763)) (node (lf 141300197630113) (lf 1117002666804314170) (lf 141300197630113) (lf 141300197630113)) (node (lf 2040039) (lf 101166210138120) (lf 2040039) (lf 2040039)) (lf 3424633)) (node (node (lf 123158188531864) (lf 119852807700520) (lf 123158188531864) (lf 123158188531864)) (node (lf 8043708269824413548682) (lf 9371972922318135263308) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023603) (lf 792714903646765076) (lf 2023603) (lf 2023603)) (lf 126452897726516)) (node (node (lf 24741897609229) (lf 8412634126500250615852) (lf 24741897609229) (lf 24741897609229)) (node (lf 2023623) (lf 1130488178797658132) (lf 2023623) (lf 2023623)) (node (lf 14093884496544902529118) (lf 7453232293481722200100) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 774702702281457688))) (node (node (node (lf 4630814725) (lf 12214288438) (lf 4630814725) (lf 4630814725)) (node (lf 34638576115755) (lf 136347495776308) (lf 34638576115755) (lf 34638576115755)) (node (lf 1153045214564941984) (lf 134703731048522) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3293511)) (node (node (lf 954846693886673028) (lf 15033253984) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 14161600707) (lf 1144037459110920250) (lf 14161600707) (lf 14161600707)) (node (lf 1941613) (lf 111063023042568) (lf 1941613) (lf 1941613)) (lf 3408255)) (node (node (lf 1351717) (lf 1026932871938015272) (lf 1351717) (lf 1351717)) (node (lf 121509793800333) (lf 1026940568922259546) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523817079) (lf 101165807435798) (lf 8523817079) (lf 8523817079)) (lf 1116998270033264704)) (node (node (lf 6936768500368374268044) (lf 9150611975841031946284) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1117015867118911640) (lf 1130507970409906202) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2105537) (lf 828759099599880230) (lf 2105537) (lf 2105537)) (lf 1143997876692008984))) (node (node (node (lf 1269899) (lf 14630469690) (lf 1269899) (lf 1269899)) (node (lf 106115691372719) (lf 864791191127326774) (lf 106115691372719) (lf 106115691372719)) (node (lf 55531981545509) (lf 738671705165299720) (lf 55531981545509) (lf 55531981545509)) (lf 3277151)) (node (node (lf 101715631349909) (lf 864785690750451752) (lf 101715631349909) (lf 101715631349909)) (node (lf 125908377247941) (lf 1144019866924957760) (lf 125908377247941) (lf 125908377247941)) (node (lf 201218077835366) (lf 738667307118805004) (lf 201218077835366) (lf 201218077835366)) (lf 1138740)) (node (node (lf 125355869642884) (lf 1144037459110920232) (lf 125355869642884) (lf 125355869642884)) (node (lf 1728595) (lf 138001460928574) (lf 1728595) (lf 1728595)) (node (lf 206716307161204) (lf 107757508788246) (lf 206716307161204) (lf 206716307161204)) (lf 1008926172627337306)) (node (node (lf 1450033) (lf 119852807700532) (lf 1450033) (lf 1450033)) (node (lf 9224371956382669815962) (lf 1130525562998865952) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277079) (lf 101166881570864) (lf 3277079) (lf 3277079)) (lf 9371954879332323426328))) (node (node (node (lf 1695903) (lf 112163608428616) (lf 1695903) (lf 1695903)) (node (lf 175926223028256) (lf 1008906379203444790) (lf 175926223028256) (lf 175926223028256)) (node (lf 13208400242012121219142) (lf 111055640641544) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424615)) (node (node (lf 12819095707) (lf 119852807651368) (lf 12819095707) (lf 12819095707)) (node (lf 1646665) (lf 8486529204579442917448) (lf 1646665) (lf 1646665)) (node (lf 974947) (lf 909804095912099852) (lf 974947) (lf 974947)) (lf 17046790270)) (node (node (lf 1333091880732508168) (lf 1144008871808237612) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 51132995625029) (lf 16845832200) (lf 51132995625029) (lf 51132995625029)) (node (lf 2105595) (lf 7305703374689027883040) (lf 2105595) (lf 2105595)) (lf 109961363914776)) (node (node (lf 100067571941522) (lf 1144019866924613684) (lf 100067571941522) (lf 100067571941522)) (node (lf 1826911) (lf 1130534359494672422) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 130854232637520) (lf 3309867) (lf 3309867)) (lf 15033172008)))) (node (node (node (node (lf 1335431) (lf 475188) (lf 1335431) (lf 1335431)) (node (lf 1107989974287311026) (lf 1026940568519524404) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1843297) (lf 134705074077790) (lf 1843297) (lf 1843297)) (lf 3211583)) (node (node (lf 14161191059) (lf 126458065109076) (lf 14161191059) (lf 14161191059)) (node (lf 9445602264933595480224) (lf 112157300195386) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 2040009) (lf 792726996127137800) (lf 2040009) (lf 2040009)) (lf 3539321)) (node (node (lf 6644080675) (lf 136347495383080) (lf 6644080675) (lf 6644080675)) (node (lf 981897982089117834) (lf 1144026463994724428) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859795) (lf 101165002522644) (lf 1859795) (lf 1859795)) (lf 1116992772475125814)) (node (node (lf 11068532859376786292772) (lf 8486457131592242069548) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 2040021) (lf 1130507970007253012) (lf 2040021) (lf 2040021)) (node (lf 140203773386943) (lf 828759099465662500) (lf 140203773386943) (lf 140203773386943)) (lf 954846689523826712))) (node (node (node (lf 11074183301) (lf 116560447045686) (lf 11074183301) (lf 11074183301)) (node (lf 11585104751532957909018) (lf 918834384642457654) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6778806339) (lf 138003608223824) (lf 6778806339) (lf 6778806339)) (lf 3391821)) (node (node (lf 116558434312324) (lf 15301689444) (lf 116558434312324) (lf 116558434312324)) (node (lf 8338874188302428700867) (lf 139646433312826) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7315693645) (lf 882809985133166600) (lf 7315693645) (lf 7315693645)) (lf 3539327)) (node (node (lf 55528357437477) (lf 1008922871206674472) (lf 55528357437477) (lf 55528357437477)) (node (lf 1062962225558880396) (lf 1117012562409242714) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523800631) (lf 101166075904022) (lf 8523800631) (lf 8523800631)) (lf 1144024265575612488)) (node (node (lf 8707709974640019669132) (lf 1116987273641803820) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51133398278219) (lf 1130534358689366042) (lf 51133398278219) (lf 51133398278219)) (node (lf 3252619) (lf 101166210482214) (lf 3252619) (lf 3252619)) (lf 864774698452910104))) (node (node (node (lf 112711552835717) (lf 868410) (lf 112711552835717) (lf 112711552835717)) (node (lf 140200686117023) (lf 8486403093894271664182) (lf 140200686117023) (lf 140200686117023)) (node (lf 13134604253569890156580) (lf 101165002031112) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3440993)) (node (node (lf 101165808427156) (lf 1008900880973791272) (lf 101165808427156) (lf 101165808427156)) (node (lf 8412670172896167502018) (lf 8486421118188385828936) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911023) (lf 828750301761896460) (lf 16040911023) (lf 16040911023)) (lf 13422878792)) (node (node (lf 1324114368224616482) (lf 139646433312808) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 6107586579) (lf 16441851912) (lf 6107586579) (lf 6107586579)) (node (lf 17249018041) (lf 7453232287984164061210) (lf 17249018041) (lf 17249018041)) (lf 1117015861950873696)) (node (node (lf 11879702701) (lf 7114014772) (lf 11879702701) (lf 11879702701)) (node (lf 6241869901) (lf 138001058660388) (lf 6241869901) (lf 6241869901)) (node (lf 3522841) (lf 891809488611885104) (lf 3522841) (lf 3522841)) (lf 1035911484293300248))) (node (node (node (lf 270349) (lf 125357748158536) (lf 270349) (lf 270349)) (node (lf 106115691421857) (lf 1026920777712959542) (lf 106115691421857) (lf 106115691421857)) (node (lf 16040911047) (lf 101165807435784) (lf 16040911047) (lf 16040911047)) (lf 3441003)) (node (node (lf 1318945) (lf 136347495333928) (lf 1318945) (lf 1318945)) (node (lf 44535120437257) (lf 9371981927318366765128) (lf 44535120437257) (lf 44535120437257)) (node (lf 1007699) (lf 6272586620770541846548) (lf 1007699) (lf 1007699)) (lf 116557561364520)) (node (node (lf 1342104577746755618) (lf 9150404810258172526636) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 12544308434414017740820) (lf 138001997414408) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2105589) (lf 882806692772347936) (lf 2105589) (lf 2105589)) (lf 123155503644696)) (node (node (lf 11363716796102272647188) (lf 1117002666804314164) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101321435) (lf 138000118448170) (lf 15101321435) (lf 15101321435)) (node (lf 3522861) (lf 909831583702794302) (lf 3522861) (lf 3522861)) (lf 17046683688)))) (node (node (node (node (lf 1597579) (lf 14227767348) (lf 1597579) (lf 1597579)) (node (lf 106115288719513) (lf 1026943867054456884) (lf 106115288719513) (lf 106115288719513)) (node (lf 1585320401457348640) (lf 1130512370872401982) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3375425)) (node (node (lf 1220629) (lf 123159932829786) (lf 1220629) (lf 1220629)) (node (lf 4765294659) (lf 1144030862041055290) (lf 4765294659) (lf 4765294659)) (node (lf 59930565173291) (lf 101166881308680) (lf 59930565173291) (lf 59930565173291)) (lf 3391869)) (node (node (lf 11476967587) (lf 1026926274868150312) (lf 11476967587) (lf 11476967587)) (node (lf 42336231399437) (lf 1026937270387376212) (lf 42336231399437) (lf 42336231399437)) (node (lf 991349) (lf 882786896194338836) (lf 991349) (lf 991349)) (lf 119856096297018)) (node (node (lf 97318390292621) (lf 8265123224305089069100) (lf 97318390292621) (lf 97318390292621)) (node (lf 1843353) (lf 138001460477974) (lf 1843353) (lf 1843353)) (node (lf 9445881521099197104318) (lf 882806693040783396) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 1143997876691959832))) (node (node (node (lf 1368199) (lf 126456051843126) (lf 1368199) (lf 1368199)) (node (lf 12886450348) (lf 1026920777309962294) (lf 12886450348) (lf 12886450348)) (node (lf 15504023779) (lf 720652908340805640) (lf 15504023779) (lf 15504023779)) (lf 3391829)) (node (node (lf 152835740327954) (lf 136354877866086) (lf 152835740327954) (lf 152835740327954)) (node (lf 46734412161093) (lf 8486457142587358347328) (lf 46734412161093) (lf 46734412161093)) (node (lf 1941733) (lf 107757508788232) (lf 1941733) (lf 1941733)) (lf 954846692946640920)) (node (node (lf 55528894275589) (lf 1144030862041055272) (lf 55528894275589) (lf 55528894275589)) (node (lf 13893198023) (lf 1035951066711900256) (lf 13893198023) (lf 13893198023)) (node (lf 16712130743) (lf 909820588183601174) (lf 16712130743) (lf 16712130743)) (lf 112159515033676)) (node (node (lf 12819243183) (lf 1008906378532012084) (lf 12819243183) (lf 12819243183)) (node (lf 52232909840411) (lf 1130496975696117792) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 828759099868315690) (lf 3449251) (lf 3449251)) (lf 8486421091800106762264))) (node (node (node (lf 112161729912970) (lf 116561118134336) (lf 112161729912970) (lf 112161729912970)) (node (lf 1144019871287656622) (lf 8412634131997808754742) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15369789605) (lf 81369229328392) (lf 15369789605) (lf 15369789605)) (lf 3375461)) (node (node (lf 120407194820755) (lf 1116987273641295912) (lf 120407194820755) (lf 120407194820755)) (node (lf 8412670172895966150788) (lf 8412670170690432434248) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1144045712428351662) (lf 828755799320117260) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 14228217940)) (node (node (lf 1035923583015338118) (lf 900814488306352172) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14295916739) (lf 137999446966280) (lf 14295916739) (lf 14295916739)) (node (lf 1007723) (lf 909811792493494298) (lf 1007723) (lf 1007723)) (lf 136348770959466)) (node (node (lf 1466419) (lf 918839882200645684) (lf 1466419) (lf 1466419)) (node (lf 12839366271999406669900) (lf 1130534359360454692) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3211559) (lf 104465953325118) (lf 3211559) (lf 3211559)) (lf 426024))) (node (node (node (lf 401417) (lf 139651399532616) (lf 401417) (lf 401417)) (node (lf 106115691323553) (lf 1144014369366818870) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143526599) (lf 87966299193352) (lf 131407143526599) (lf 131407143526599)) (lf 3260783)) (node (node (lf 106113677910169) (lf 1026920777309929512) (lf 106113677910169) (lf 106113677910169)) (node (lf 1646791) (lf 8412670172889455689804) (lf 1646791) (lf 1646791)) (node (lf 679987) (lf 720657309608706068) (lf 679987) (lf 679987)) (lf 918828891312324652)) (node (node (lf 96218878664867) (lf 94565114003500) (lf 96218878664867) (lf 96218878664867)) (node (lf 14832804037) (lf 16844980232) (lf 14832804037) (lf 14832804037)) (node (lf 2007277) (lf 999900283084193824) (lf 2007277) (lf 2007277)) (lf 136349643374616)) (node (node (lf 34638307581975) (lf 1008918473160097844) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101321423) (lf 1103486374122078256) (lf 15101321423) (lf 15101321423)) (lf 3473717) (lf 105564659515436))))) (node (node (node (node (node (lf 1161964990027153412) (lf 123156845821996) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 105015777091763) (lf 981901273039798324) (lf 105015777091763) (lf 105015777091763)) (node (lf 14967070927) (lf 1130525564072607792) (lf 14967070927) (lf 14967070927)) (lf 3424567)) (node (node (lf 1543675923) (lf 126457528238156) (lf 1543675923) (lf 1543675923)) (node (lf 106115557105825) (lf 1116998268757737530) (lf 106115557105825) (lf 106115557105825)) (node (lf 1892581) (lf 909817289648668680) (lf 1892581) (lf 1892581)) (lf 3252619)) (node (node (lf 123156108132504) (lf 109955995090984) (lf 123156108132504) (lf 123156108132504)) (node (lf 113813212455107) (lf 9150593979034708475980) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007219) (lf 6494001592850987663380) (lf 2007219) (lf 2007219)) (lf 105562444922932)) (node (node (lf 1417261) (lf 9371846803936382615596) (lf 1417261) (lf 1417261)) (node (lf 1728711) (lf 1130525561656688652) (lf 1728711) (lf 1728711)) (node (lf 9445858999802391134396) (lf 909815091028377632) (lf 9445858999802391134396) (lf 9445858999802391134396)) (lf 954846689523728408))) (node (node (node (lf 1409359877) (lf 868404) (lf 1409359877) (lf 1409359877)) (node (lf 136351858475160) (lf 1144039658134208564) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101321377) (lf 134703328395332) (lf 15101321377) (lf 15101321377)) (lf 3547567)) (node (node (lf 117108257235091) (lf 139652607492186) (lf 117108257235091) (lf 117108257235091)) (node (lf 14161584323) (lf 1144034160575987770) (lf 14161584323) (lf 14161584323)) (node (lf 109412288176133265261609002) (lf 104465953177608) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3539325)) (node (node (lf 15235080355) (lf 1144024264971190312) (lf 15235080355) (lf 15235080355)) (node (lf 100344827939109294114897932) (lf 8486511200076538052698) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2007269) (lf 765696601867108374) (lf 2007269) (lf 2007269)) (lf 900825487650652224)) (node (node (lf 130304007577741) (lf 9150593961442522431532) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101239449) (lf 1130496975293464602) (lf 15101239449) (lf 15101239449)) (node (lf 2105593) (lf 891802891542118436) (lf 2105593) (lf 2105593)) (lf 864774695634288664))) (node (node (node (lf 4899282953) (lf 13422362682) (lf 4899282953) (lf 4899282953)) (node (lf 69823216705591) (lf 8043645207327418089526) (lf 69823216705591) (lf 69823216705591)) (node (lf 1035953273856082082) (lf 909804095508938760) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3359067)) (node (node (lf 18143619751945) (lf 94561490010152) (lf 18143619751945) (lf 18143619751945)) (node (lf 125907840311491) (lf 9371954901322555981888) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906480301) (lf 7231790286609372577804) (lf 15906480301) (lf 15906480301)) (lf 1138728)) (node (node (lf 1026915284114751620) (lf 1026943867054456872) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040845519) (lf 1144039658134257764) (lf 16040845519) (lf 16040845519)) (node (lf 16577781943) (lf 12348686358) (lf 16577781943) (lf 16577781943)) (lf 1117009264881107028)) (node (node (lf 12819226791) (lf 1144014369366392884) (lf 12819226791) (lf 12819226791)) (node (lf 9224371956933029675162) (lf 1103490771094913056) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162391) (lf 855785096081817648) (lf 3162391) (lf 3162391)) (lf 9150566928849641881624))) (node (node (node (lf 1433735) (lf 12885770304) (lf 1433735) (lf 1433735)) (node (lf 1581121) (lf 8265123229802647207990) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 96760244649992) (lf 1892455) (lf 1892455)) (lf 3539301)) (node (node (lf 10805829787) (lf 109955995041832) (lf 10805829787) (lf 10805829787)) (node (lf 15503777987) (lf 9371927884122838220872) (lf 15503777987) (lf 15503777987)) (node (lf 2105521) (lf 909828289194442764) (lf 2105521) (lf 2105521)) (lf 1138794)) (node (node (lf 26940786663433) (lf 1035922479140732972) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698569923) (lf 134701985955848) (lf 14698569923) (lf 14698569923)) (node (lf 1007725) (lf 828755800662294560) (lf 1007725) (lf 1007725)) (lf 100065759117336)) (node (node (lf 3959840787) (lf 1035933474257109044) (lf 3959840787) (lf 3959840787)) (node (lf 15101305037) (lf 1130514568285077542) (lf 15101305037) (lf 15101305037)) (node (lf 3195179) (lf 108863999836230) (lf 3195179) (lf 3195179)) (lf 13690830888)))) (node (node (node (node (lf 1335429) (lf 136350985551916) (lf 1335429) (lf 1335429)) (node (lf 105015642841255) (lf 1117009263874179124) (lf 105015642841255) (lf 105015642841255)) (node (lf 17114587343) (lf 134703463465030) (lf 17114587343) (lf 17114587343)) (lf 3391803)) (node (node (lf 5570256915) (lf 119860995244116) (lf 5570256915) (lf 5570256915)) (node (lf 7121298999747529801888) (lf 954875276826345530) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1892553) (lf 882796790993436680) (lf 1892553) (lf 1892553)) (lf 3449251)) (node (node (lf 1335331) (lf 123151745237032) (lf 1335331) (lf 1335331)) (node (lf 927853687049044106) (lf 1035940071595622476) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056419) (lf 855785094202769428) (lf 2056419) (lf 2056419)) (lf 126453166161972)) (node (node (lf 59926403964965) (lf 918828889097732140) (lf 59926403964965) (lf 59926403964965)) (node (lf 135254830104774) (lf 1103472078591655956) (lf 135254830104774) (lf 135254830104774)) (node (lf 14093884496544902529086) (lf 6494019616045590200356) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 8264916047727113371672))) (node (node (node (lf 10000375941) (lf 105565330604086) (lf 10000375941) (lf 10000375941)) (node (lf 34638576050203) (lf 139646433312820) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 138002265931850) (lf 1859683) (lf 1859683)) (lf 3457353)) (node (node (lf 116558434312338) (lf 136354475212896) (lf 116558434312338) (lf 116558434312338)) (node (lf 15235342531) (lf 125351439925306) (lf 15235342531) (lf 15235342531)) (node (lf 7315742821) (lf 12348686344) (lf 7315742821) (lf 7315742821)) (lf 3441023)) (node (node (lf 29139809902627) (lf 112157300195368) (lf 29139809902627) (lf 29139809902627)) (node (lf 130305886822541) (lf 9371972930014716657754) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147495) (lf 87966299193366) (lf 8121147495) (lf 8121147495)) (lf 918844284475113544)) (node (node (lf 8707709976289488486564) (lf 9371972904725949218860) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1794139) (lf 1130514567479771162) (lf 1794139) (lf 1794139)) (node (lf 17248821441) (lf 7453277330577507614758) (lf 17248821441) (lf 17248821441)) (lf 7379562404179991855128))) (node (node (node (lf 1400971) (lf 15033172026) (lf 1400971) (lf 1400971)) (node (lf 106115691372703) (lf 9150449851752004452406) (lf 106115691372703) (lf 106115691372703)) (node (lf 59930162274341) (lf 747678904554258440) (lf 59930162274341) (lf 59930162274341)) (lf 3318163)) (node (node (lf 10805780629) (lf 918828887084204072) (lf 10805780629) (lf 10805780629)) (node (lf 117111747289221) (lf 9372062987713613070400) (lf 117111747289221) (lf 117111747289221)) (node (lf 201219084509286) (lf 765688905285681164) (lf 201219084509286) (lf 201219084509286)) (lf 12214951990)) (node (node (lf 1368103) (lf 1117018059967332392) (lf 1368103) (lf 1368103)) (node (lf 6107603027) (lf 137998104625160) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161204) (lf 111056043720726) (lf 206716307161204) (lf 206716307161204)) (lf 1035947770391609434)) (node (node (lf 35737416605737) (lf 123151745237044) (lf 35737416605737) (lf 35737416605737)) (node (lf 1810525) (lf 1130534359092019232) (lf 1810525) (lf 1810525)) (node (lf 3293463) (lf 7453340386469849055280) (lf 3293463) (lf 3293463)) (lf 1026904285038542872))) (node (node (node (lf 1695919) (lf 116561655005256) (lf 1695919) (lf 1695919)) (node (lf 175926222913568) (lf 9150593966940080570422) (lf 175926222913568) (lf 175926222913568)) (node (lf 13208400242012121219110) (lf 5368889352) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457383)) (node (node (lf 14966579355) (lf 123151745187880) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453701) (lf 9150611991234194735176) (lf 44535120453701) (lf 44535120453701)) (node (lf 974931) (lf 792714901499068436) (lf 974931) (lf 974931)) (lf 9060122664)) (node (node (lf 1333091880732491784) (lf 7527091331768779194412) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 51132995624981) (lf 134702925594632) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056429) (lf 7453277327278972731424) (lf 2056429) (lf 2056429)) (lf 112160387203096)) (node (node (lf 29140480991253) (lf 981894675969933364) (lf 29140480991253) (lf 29140480991253)) (node (lf 69825498701915) (lf 1130500274902138922) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391789) (lf 7305793463174249873470) (lf 3391789) (lf 3391789)) (lf 15301640232)))) (node (node (node (node (lf 1597575) (lf 12885426228) (lf 1597575) (lf 1597575)) (node (lf 1107986675685277862) (lf 1035947767908483124) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332690051105) (lf 138003608961118) (lf 53332690051105) (lf 53332690051105)) (lf 3244351)) (node (node (lf 12013756563) (lf 14227947604) (lf 12013756563) (lf 12013756563)) (node (lf 9445602264933327044768) (lf 1117004865827602490) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136354878750920) (lf 101166478606344) (lf 136354878750920) (lf 136354878750920)) (lf 3187075)) (node (node (lf 2886000675) (lf 139646432919592) (lf 2886000675) (lf 2886000675)) (node (lf 1679437) (lf 9372062994310682837068) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 999900282278887444) (lf 1859763) (lf 1859763)) (lf 105562444922938)) (node (node (lf 11068532859376786243596) (lf 954857686116761644) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1745049) (lf 137999044263958) (lf 1745049) (lf 1745049)) (node (lf 9445881521099734106334) (lf 7453277329477995986980) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 1026904284635496472))) (node (node (node (lf 13221666949) (lf 119858981978166) (lf 13221666949) (lf 13221666949)) (node (lf 11585104751532957843482) (lf 954863182198292534) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7181492323) (lf 138004682096720) (lf 7181492323) (lf 7181492323)) (lf 3457357)) (node (node (lf 30238247673875) (lf 136354743648356) (lf 30238247673875) (lf 30238247673875)) (node (lf 1613893) (lf 1144050653250650170) (lf 1613893) (lf 1613893)) (node (lf 7315693613) (lf 891817184522125320) (lf 7315693613) (lf 7315693613)) (lf 10201653272)) (node (node (lf 29139809902597) (lf 1026937269984591912) (lf 29139809902597) (lf 29139809902597)) (node (lf 1062970472097464460) (lf 1144034160576118874) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7986798647) (lf 101166210138134) (lf 7986798647) (lf 7986798647)) (lf 981896878281670732)) (node (node (lf 8707709976289488437388) (lf 1144008871808679980) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51133398278171) (lf 738678307671015456) (lf 51133398278171) (lf 51133398278171)) (node (lf 3260675) (lf 7453367402570055188518) (lf 3260675) (lf 3260675)) (lf 9371810764144247308312))) (node (node (node (lf 94567463469188) (lf 16643981370) (lf 94567463469188) (lf 94567463469188)) (node (lf 140200551833775) (lf 900819988146356278) (lf 140200551833775) (lf 140200551833775)) (node (lf 107598678076771388835266596) (lf 882786895388639240) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3490145)) (node (node (lf 1269787) (lf 1026915279751708712) (lf 1269787) (lf 1269787)) (node (lf 7822338331541218279556) (lf 918844282260521032) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114718415) (lf 7305631306099873546252) (lf 17114718415) (lf 17114718415)) (lf 13422911560)) (node (node (lf 1324114369164140578) (lf 819749693805723692) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 12470404363979179180050) (lf 16844505096) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2039993) (lf 7453250302382673575962) (lf 2039993) (lf 2039993)) (lf 1117015862219309152)) (node (node (lf 12953460911) (lf 136347495383092) (lf 12953460911) (lf 12953460911)) (node (lf 6510321749) (lf 1130507971080994852) (lf 6510321749) (lf 6510321749)) (node (lf 3195163) (lf 909823887121399856) (lf 3195163) (lf 3195163)) (lf 1116976278525526040))) (node (node (node (lf 401421) (lf 126457259802696) (lf 401421) (lf 401421)) (node (lf 106115691389105) (lf 9371972910223507357750) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040911015) (lf 882793492458504200) (lf 16040911015) (lf 16040911015)) (lf 3457387)) (node (node (lf 4362346521) (lf 139646432870440) (lf 4362346521) (lf 4362346521)) (node (lf 1477224663142154308) (lf 1117002666804592712) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1007667) (lf 6493974571253223391252) (lf 1007667) (lf 1007667)) (lf 123154362794024)) (node (node (lf 1342130966025822242) (lf 918828887084318764) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 102762974726246480931749908) (lf 134703730999304) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2105581) (lf 891813892027105312) (lf 2105581) (lf 2105581)) (lf 125354526933016)) (node (node (lf 1387172460461588500) (lf 1144024264971190324) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123710025195727) (lf 1130525563669954602) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375413) (lf 909834882237677636) (lf 3375413) (lf 3375413)) (lf 11543150636)))) (node (node (node (node (lf 1335443) (lf 14630469684) (lf 1335443) (lf 1335443)) (node (lf 136902151184567) (lf 123152416636980) (lf 136902151184567) (lf 136902151184567)) (node (lf 1585320401457250336) (lf 1130514569895690302) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3408193)) (node (node (lf 46732801122323) (lf 125358956118106) (lf 46732801122323) (lf 46732801122323)) (node (lf 5570601027) (lf 1026940568519524410) (lf 5570601027) (lf 5570601027)) (node (lf 59930564976683) (lf 882802288551657480) (lf 59930564976683) (lf 59930564976683)) (lf 3416479)) (node (node (lf 12013838499) (lf 105560230330408) (lf 12013838499) (lf 12013838499)) (node (lf 59928820162629) (lf 9150611997831264501844) (lf 59928820162629) (lf 59928820162629)) (node (lf 958565) (lf 7453376399873705295892) (lf 958565) (lf 958565)) (lf 126453166161978)) (node (node (lf 103915460059277) (lf 8412697176895033917484) (lf 103915460059277) (lf 103915460059277)) (node (lf 2040009) (lf 138002265882646) (lf 2040009) (lf 2040009)) (node (lf 17249067257) (lf 891813892295540772) (lf 17249067257) (lf 17249067257)) (lf 819738698957897752))) (node (node (node (lf 1630343) (lf 12214681654) (lf 1630343) (lf 1630343)) (node (lf 1564735) (lf 1035927976698921014) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 738667307118723080) (lf 15369789635) (lf 15369789635)) (lf 3424597)) (node (node (lf 1253401) (lf 139653412798566) (lf 1253401) (lf 1253401)) (node (lf 55530505183301) (lf 981890278997311552) (lf 55530505183301) (lf 55530505183301)) (node (lf 1941709) (lf 1071964470836232200) (lf 1941709) (lf 1941709)) (lf 1008889888475185176)) (node (node (lf 125905692565667) (lf 1008926169741606952) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966972619) (lf 9150621011627589025888) (lf 14966972619) (lf 14966972619)) (node (lf 17114783975) (lf 909823886718533654) (lf 17114783975) (lf 17114783975)) (lf 1117004867103031372)) (node (node (lf 16040468655) (lf 1026920777309929524) (lf 16040468655) (lf 16040468655)) (node (lf 50033349713947) (lf 134702523744288) (lf 50033349713947) (lf 50033349713947)) (node (lf 3514795) (lf 7453277332776530870314) (lf 3514795) (lf 3514795)) (lf 918817893981454360))) (node (node (node (lf 1302667) (lf 119859653066816) (lf 1302667) (lf 1302667)) (node (lf 1144019871287656606) (lf 918834386655871030) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 125909316706469) (lf 999880487445102600) (lf 125909316706469) (lf 125909316706469)) (lf 3391845)) (node (node (lf 86871821664394) (lf 1144008871808172072) (lf 86871821664394) (lf 86871821664394)) (node (lf 8412670172896167501956) (lf 9150539933640156676168) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1958125) (lf 828759097855049740) (lf 1958125) (lf 1958125)) (lf 14630871130)) (node (node (lf 1035927981061849222) (lf 918828887084269612) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14295916691) (lf 134701180551176) (lf 14295916691) (lf 14295916691)) (node (lf 1007707) (lf 828752502127362080) (lf 1007707) (lf 1007707)) (lf 1144050654123114616)) (node (node (lf 3691421747) (lf 954868679756480564) (lf 3691421747) (lf 3691421747)) (node (lf 15101305051) (lf 1130496976098770982) (lf 15101305051) (lf 15101305051)) (node (lf 3227943) (lf 891820490707484740) (lf 3227943) (lf 3227943)) (lf 12214255656))) (node (node (node (lf 663561) (lf 116561923440716) (lf 663561) (lf 663561)) (node (lf 141300197744817) (lf 9372062982216054931510) (lf 141300197744817) (lf 141300197744817)) (node (lf 127008828350631) (lf 765702099425329160) (lf 127008828350631) (lf 127008828350631)) (lf 3285391)) (node (node (lf 123705863954585) (lf 1035927976698888232) (lf 123705863954585) (lf 123705863954585)) (node (lf 1646789) (lf 954875278302806092) (lf 1646789) (lf 1646789)) (node (lf 111830139851395718072385586) (lf 6125057704176870785044) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 954857688331354156)) (node (node (lf 783720904639398026) (lf 1116987273641410604) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14832803989) (lf 138003608223752) (lf 14832803989) (lf 14832803989)) (node (lf 2007229) (lf 1071957877122252832) (lf 2007229) (lf 2007229)) (lf 139648178307096)) (node (node (lf 65425170161687) (lf 1026932871938015284) (lf 65425170161687) (lf 65425170161687)) (node (lf 17114603743) (lf 1130507971886301232) (lf 17114603743) (lf 17114603743)) (lf 3506485) (lf 109962706092076))))) (node (node (node (node (node (lf 1106053) (lf 125355869110316) (lf 1106053) (lf 1106053)) (node (lf 101717107957927) (lf 1008922871206674484) (lf 101717107957927) (lf 101717107957927)) (node (lf 17114587355) (lf 1130534360165761072) (lf 17114587355) (lf 17114587355)) (lf 3506487)) (node (node (lf 1812111379) (lf 13691076684) (lf 1812111379) (lf 1812111379)) (node (lf 106115288670369) (lf 981894675969933370) (lf 106115288670369) (lf 106115288670369)) (node (lf 16711999717) (lf 90165322481672) (lf 16711999717) (lf 16711999717)) (lf 3375481)) (node (node (lf 123158188531870) (lf 112155286781992) (lf 123158188531870) (lf 123158188531870)) (node (lf 120410416455883) (lf 1026932872340865100) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056439) (lf 747678907372978196) (lf 2056439) (lf 2056439)) (lf 123154362794036)) (node (node (lf 26941055131685) (lf 7822338316140471222316) (lf 26941055131685) (lf 26941055131685)) (node (lf 1827015) (lf 1130534357749841932) (lf 1827015) (lf 1827015)) (node (lf 2089087) (lf 6272640672762163413028) (lf 2089087) (lf 2089087)) (lf 1026904284635398168))) (node (node (node (lf 1409392645) (lf 16643981364) (lf 1409392645) (lf 1409392645)) (node (lf 1116998273120780440) (lf 126450951569460) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101304993) (lf 1130514570432561222) (lf 15101304993) (lf 15101304993)) (lf 3211591)) (node (node (lf 117108257235077) (lf 125359358771296) (lf 117108257235077) (lf 117108257235077)) (node (lf 15235326147) (lf 1026943867054456890) (lf 15235326147) (lf 15235326147)) (node (lf 109412288176133265261412394) (lf 107764488110088) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3359103)) (node (node (lf 12013887651) (lf 954875276826345512) (lf 12013887651) (lf 12013887651)) (node (lf 121509793849541) (lf 9150593986731289870426) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007253) (lf 909811792090447894) (lf 2007253) (lf 2007253)) (lf 954868683447631936)) (node (node (lf 103915460010125) (lf 8486529189186280128556) (lf 103915460010125) (lf 103915460010125)) (node (lf 16711852185) (lf 1130500273828397082) (lf 16711852185) (lf 16711852185)) (node (lf 17249018049) (lf 909817290051633188) (lf 17249018049) (lf 17249018049)) (lf 1026904284635545624))) (node (node (node (lf 40134926082057) (lf 13690830906) (lf 40134926082057) (lf 40134926082057)) (node (lf 1432179870104240182) (lf 8265006136212335362102) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 1876069) (lf 76971182751752) (lf 1876069) (lf 1876069)) (lf 3391835)) (node (node (lf 1261025489527685140) (lf 819749693805658152) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 125908377182403) (lf 9371972915721065496640) (lf 125908377182403) (lf 125908377182403)) (node (lf 1957999) (lf 7453151215494289850380) (lf 1957999) (lf 1957999)) (lf 11543863340)) (node (node (lf 125355399856260) (lf 123152416636968) (lf 125355399856260) (lf 125355399856260)) (node (lf 53331750395977) (lf 1144050653250650218) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023607) (lf 122058139484182) (lf 2023607) (lf 2023607)) (lf 1117009265149542484)) (node (node (lf 16040452263) (lf 109955995090996) (lf 16040452263) (lf 16040452263)) (node (lf 9224371956933029609626) (lf 134700912476192) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211543) (lf 882806693846089776) (lf 3211543) (lf 3211543)) (lf 8486511163792654336024))) (node (node (node (lf 1695879) (lf 136352327729216) (lf 1695879) (lf 1695879)) (node (lf 35738356162593) (lf 981884781439172662) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808136231) (lf 12348211208) (lf 61029808136231) (lf 61029808136231)) (lf 3359079)) (node (node (lf 12819112095) (lf 112155286732840) (lf 12819112095) (lf 12819112095)) (node (lf 15503843527) (lf 8486511190180933402696) (lf 15503843527) (lf 15503843527)) (node (lf 140753462198448) (lf 101164465651724) (lf 140753462198448) (lf 140753462198448)) (lf 16644104312)) (node (node (lf 26940786647049) (lf 94565113954348) (lf 26940786647049) (lf 26940786647049)) (node (lf 14698569875) (lf 138000520839176) (lf 14698569875) (lf 14698569875)) (node (lf 893021) (lf 7453250305681208459296) (lf 893021) (lf 893021)) (lf 10201022488)) (node (node (lf 12282388643) (lf 105560230330420) (lf 12282388643) (lf 12282388643)) (node (lf 14832804045) (lf 137999850012710) (lf 14832804045) (lf 14832804045)) (node (lf 3244331) (lf 1071965575314260038) (lf 3244331) (lf 3244331)) (lf 14227767336)))) (node (node (node (node (lf 1597573) (lf 139649520484396) (lf 1597573) (lf 1597573)) (node (lf 855785096552530086) (lf 1144030862041055284) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 17114587295) (lf 16443179088) (lf 17114587295) (lf 17114587295)) (lf 3440955)) (node (node (lf 10403094675) (lf 123159530176596) (lf 10403094675) (lf 10403094675)) (node (lf 9445602264933595545776) (lf 981896874993221690) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 2040037) (lf 909818389160312840) (lf 2040037) (lf 2040037)) (lf 3473785)) (node (node (lf 2617548835) (lf 125351036928040) (lf 2617548835) (lf 2617548835)) (node (lf 981897982156300426) (lf 9371981929517390020684) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056403) (lf 882806691967041556) (lf 2056403) (lf 2056403)) (lf 136348502523956)) (node (node (lf 26941055082509) (lf 9150503889449974857772) (lf 26941055082509) (lf 26941055082509)) (node (lf 1843413) (lf 101165002874900) (lf 1843413) (lf 1843413)) (node (lf 14093884496544902398014) (lf 828755800930730020) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 8412490000317058220056))) (node (node (node (lf 11074117765) (lf 109963377180726) (lf 11074117765) (lf 11074117765)) (node (lf 32439015923739) (lf 864791188308705334) (lf 32439015923739) (lf 32439015923739)) (node (lf 6913040483) (lf 1130525565817438282) (lf 6913040483) (lf 6913040483)) (lf 3490121)) (node (node (lf 954846693886673028) (lf 139653010145376) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 14161633475) (lf 1144039658134208570) (lf 14161633475) (lf 14161633475)) (node (lf 7315742797) (lf 122058139484168) (lf 7315742797) (lf 7315742797)) (lf 3473791)) (node (node (lf 55528894275619) (lf 1117004865827602472) (lf 55528894275619) (lf 55528894275619)) (node (lf 1062970472097464516) (lf 1035947768177016922) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8121147447) (lf 765702099425329174) (lf 8121147447) (lf 8121147447)) (lf 1117002667811340360)) (node (node (lf 8707655931444491223180) (lf 9150620983040286703660) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52233044189259) (lf 137999044706330) (lf 52233044189259) (lf 52233044189259)) (node (lf 3195139) (lf 855785095410728998) (lf 3195139) (lf 3195139)) (lf 7822284261949826400280))) (node (node (node (lf 1663115) (lf 15301640250) (lf 1663115) (lf 1663115)) (node (lf 140200686117047) (lf 8043681236124437119030) (lf 140200686117047) (lf 140200686117047)) (node (lf 13134604257418382426180) (lf 765693303332175880) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3342687)) (node (node (lf 12416393365) (lf 954857684640038952) (lf 12416393365) (lf 12416393365)) (node (lf 125907840311429) (lf 7822338331533634011208) (lf 125907840311429) (lf 125907840311429)) (node (lf 17114718439) (lf 792710503452557324) (lf 17114718439) (lf 17114718439)) (lf 1138746)) (node (node (lf 56628540153895) (lf 1144039658134208552) (lf 56628540153895) (lf 56628540153895)) (node (lf 5704933443) (lf 134700106678280) (lf 5704933443) (lf 5704933443)) (node (lf 206716307161204) (lf 6272613645666841002010) (lf 206716307161204) (lf 206716307161204)) (lf 1117012563684425818)) (node (node (lf 3288703017) (lf 125351036928052) (lf 3288703017) (lf 3288703017)) (node (lf 6510321755) (lf 1130500274499485732) (lf 6510321755) (lf 6510321755)) (node (lf 3326231) (lf 7305793455477668479024) (lf 3326231) (lf 3326231)) (lf 9150611964845915668504))) (node (node (node (lf 927837191354269830) (lf 119860189937736) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 106115691421881) (lf 9371954895824997842998) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504007367) (lf 909811792090447880) (lf 15504007367) (lf 15504007367)) (lf 3359083)) (node (node (lf 14966841503) (lf 125351036878888) (lf 14966841503) (lf 14966841503)) (node (lf 40136939708425) (lf 1035937872572366920) (lf 40136939708425) (lf 40136939708425)) (node (lf 974899) (lf 101165002047508) (lf 974899) (lf 974899)) (lf 112159246352424)) (node (node (lf 1400875) (lf 8412535047308448284716) (lf 1400875) (lf 1400875)) (node (lf 12544308438262509879364) (lf 138001460477960) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2056413) (lf 792721500716531744) (lf 2056413) (lf 2056413)) (lf 116558433779736)) (node (node (lf 1387172460461703204) (lf 1026930672914726964) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 192420978090074) (lf 138001058709546) (lf 192420978090074) (lf 192420978090074)) (node (lf 3440941) (lf 882809985938522174) (lf 3440941) (lf 3440941)) (lf 868392)))) (node (node (node (node (lf 1204363) (lf 13422362676) (lf 1204363) (lf 1204363)) (node (lf 1107989974287311014) (lf 119853881704500) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 53332689952801) (lf 134706147819630) (lf 53332689952801) (lf 53332689952801)) (lf 3277119)) (node (node (lf 14161240211) (lf 136353669906516) (lf 14161240211) (lf 14161240211)) (node (lf 9445602263833815416992) (lf 1144026463994478650) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 61030211084363) (lf 909820588183601160) (lf 61030211084363) (lf 61030211084363)) (lf 3219847)) (node (node (lf 3422904355) (lf 954868679756480552) (lf 3422904355) (lf 3422904355)) (node (lf 44535388921925) (lf 9371927890719907987540) (lf 44535388921925) (lf 44535388921925)) (node (lf 1728691) (lf 7305793440084505690132) (lf 1728691) (lf 1728691)) (lf 112159246352442)) (node (node (lf 97318390292645) (lf 9150539918246993887276) (lf 97318390292645) (lf 97318390292645)) (node (lf 1843401) (lf 134700912082966) (lf 1843401) (lf 1843401)) (node (lf 9445881521099734106302) (lf 792723699739787300) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 1035911484024455192))) (node (node (node (lf 13221798021) (lf 123157516910646) (lf 13221798021) (lf 13221798021)) (node (lf 11585104749883086422042) (lf 981884780365168694) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6913024067) (lf 1130534363252768862) (lf 6913024067) (lf 6913024067)) (lf 3490125)) (node (node (lf 1252030384833749010) (lf 139653278580836) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 46734143692867) (lf 9150485886046581620800) (lf 46734143692867) (lf 46734143692867)) (node (lf 7315497005) (lf 909831583300042760) (lf 7315497005) (lf 7315497005)) (lf 10201686040)) (node (node (lf 55528894308389) (lf 1035944469373550632) (lf 55528894308389) (lf 55528894308389)) (node (lf 8707854107422429315212) (lf 1026943867457142880) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114800375) (lf 909818389160312854) (lf 17114800375) (lf 17114800375)) (lf 1008918476045942860)) (node (node (lf 11879702699) (lf 9372062976718496792620) (lf 11879702699) (lf 11879702699)) (node (lf 52232909905995) (lf 1103472079396962336) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293443) (lf 891803991053746214) (lf 3293443) (lf 3293443)) (lf 9150485864056349065240))) (node (node (node (lf 112159649513604) (lf 17046683706) (lf 112159649513604) (lf 112159649513604)) (node (lf 140200551833759) (lf 9150485880549023481910) (lf 140200551833759) (lf 140200551833759)) (node (lf 13134604257418382180388) (lf 891794094777597960) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3514795)) (node (node (lf 155035032051730) (lf 1035922479140667432) (lf 155035032051730) (lf 155035032051730)) (node (lf 8412634141899923931268) (lf 9150503904843137646664) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114718383) (lf 720652911562194956) (lf 17114718383) (lf 17114718383)) (lf 13691347020)) (node (node (lf 127005875364007) (lf 94561892728876) (lf 127005875364007) (lf 127005875364007)) (node (lf 1745107) (lf 137999044263944) (lf 1745107) (lf 1745107)) (node (lf 2056315) (lf 7453277323980437848090) (lf 2056315) (lf 2056315)) (lf 1144037459715145824)) (node (node (lf 12953460909) (lf 139646432919604) (lf 12953460909) (lf 12953460909)) (node (lf 6510321741) (lf 134701180911652) (lf 6510321741) (lf 6510321741)) (node (lf 3244315) (lf 882809992917844030) (lf 3244315) (lf 3244315)) (lf 1143997876692402200))) (node (node (node (lf 663565) (lf 13422641224) (lf 663565) (lf 663565)) (node (lf 106115691389089) (lf 9371981917422762115126) (lf 106115691389089) (lf 106115691389089)) (node (lf 16577781959) (lf 891800691847462920) (lf 16577781959) (lf 16577781959)) (lf 3244397)) (node (node (lf 53330676293657) (lf 100059450884136) (lf 53330676293657) (lf 53330676293657)) (node (lf 1477224663142137864) (lf 1144024264971468872) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 811091) (lf 828750302298767380) (lf 811091) (lf 811091)) (lf 136348502523944)) (node (node (lf 1342130966965354539) (lf 981879282807029804) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 12544308438262509764628) (lf 138002265882632) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2105565) (lf 909828290536620064) (lf 2105565) (lf 2105565)) (lf 126454038577176)) (node (node (lf 1499191) (lf 954875276826345524) (lf 1499191) (lf 1499191)) (node (lf 140202833862875) (lf 1130534359763107882) (lf 140202833862875) (lf 140202833862875)) (node (lf 3391797) (lf 999906875724660804) (lf 3391797) (lf 3391797)) (lf 100067101294636)))) (node (node (node (node (lf 1597587) (lf 15033172020) (lf 1597587) (lf 1597587)) (node (lf 105565532897432) (lf 1144037459110920244) (lf 105565532897432) (lf 105565532897432)) (node (lf 1585320401323032608) (lf 138001460625470) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3440961)) (node (node (lf 46732801155093) (lf 126458467762266) (lf 46732801155093) (lf 46732801155093)) (node (lf 5033746499) (lf 1035947767908483130) (lf 5033746499) (lf 5033746499)) (node (lf 61030076801067) (lf 891809487940616200) (lf 61030076801067) (lf 61030076801067)) (lf 3441021)) (node (node (lf 15235063971) (lf 1035937872303685672) (lf 15235063971) (lf 15235063971)) (node (lf 44535388872717) (lf 9371981933915436531796) (lf 44535388872717) (lf 44535388872717)) (node (lf 958549) (lf 891794095449096212) (lf 958549) (lf 958549)) (lf 9060565050)) (node (node (lf 103915728511141) (lf 981879283881033772) (lf 103915728511141) (lf 103915728511141)) (node (lf 1646745) (lf 16844980246) (lf 1646745) (lf 1646745)) (node (lf 2105599) (lf 909828290805055524) (lf 2105599) (lf 2105599)) (lf 7084369463003828371480))) (node (node (node (lf 40134925950981) (lf 136351656640566) (lf 40134925950981) (lf 40134925950981)) (node (lf 35738356244535) (lf 100062672142390) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789603) (lf 765688905285599240) (lf 15369789603) (lf 15369789603)) (lf 3473749)) (node (node (lf 18143619768341) (lf 16643981418) (lf 18143619768341) (lf 18143619768341)) (node (lf 55531042054213) (lf 9371927879724791709760) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941677) (lf 108857020432392) (lf 1941677) (lf 1941677)) (lf 1035911486239457304)) (node (node (lf 125905692565637) (lf 119853881704488) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040714443) (lf 1117015860944126048) (lf 16040714443) (lf 16040714443)) (node (lf 2089207) (lf 104465953177622) (lf 2089207) (lf 2089207)) (lf 1008922873824018516)) (node (node (lf 11745452199) (lf 1035927976698888244) (lf 11745452199) (lf 11745452199)) (node (lf 104576584825608357357961290) (lf 101165808181280) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3547567) (lf 909828291207708714) (lf 3547567) (lf 3547567)) (lf 9150503878454858579992))) (node (node (node (lf 1433739) (lf 123158187999296) (lf 1433739) (lf 1433739)) (node (lf 1144019871287591070) (lf 9150503894947532996662) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15906676933) (lf 1071938082556772360) (lf 15906676933) (lf 15906676933)) (lf 3424613)) (node (node (lf 119857371897994) (lf 100059182432296) (lf 119857371897994) (lf 119857371897994)) (node (lf 1630279) (lf 8265123239698251857992) (lf 1630279) (lf 1630279)) (node (lf 2105583) (lf 855785093665898508) (lf 2105583) (lf 2105583)) (lf 15033491552)) (node (node (lf 1035927981531652230) (lf 981879282806980652) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1794259) (lf 137999715434504) (lf 1794259) (lf 1794259)) (node (lf 1007675) (lf 7231862355198526914592) (lf 1007675) (lf 1007675)) (lf 10200875032)) (node (node (lf 3959857203) (lf 981890277923356724) (lf 3959857203) (lf 3959857203)) (node (lf 14832853205) (lf 1130500274633703462) (lf 14832853205) (lf 14832853205)) (node (lf 3260711) (lf 909834889216999492) (lf 3260711) (lf 3260711)) (lf 475176))) (node (node (node (lf 401441) (lf 119860458373196) (lf 401441) (lf 401441)) (node (lf 141300197744801) (lf 981890277923356730) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407143297191) (lf 792723697592205320) (lf 131407143297191) (lf 131407143297191)) (lf 3482023)) (node (node (lf 123708011454623) (lf 1116992771199516712) (lf 123708011454623) (lf 123708011454623)) (node (lf 1663051) (lf 9150539935839179931724) (lf 1663051) (lf 1663051)) (node (lf 2023669) (lf 6493992585651732906004) (lf 2023669) (lf 2023669)) (lf 94567328989228)) (node (node (lf 95669055742090) (lf 8412580083304722071596) (lf 95669055742090) (lf 95669055742090)) (node (lf 14295802005) (lf 138004682096648) (lf 14295802005) (lf 14295802005)) (node (lf 1941725) (lf 7305793446681575456800) (lf 1941725) (lf 1941725)) (lf 774702701744554008)) (node (node (lf 11437512784544503578662) (lf 112157300195380) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101321375) (lf 1103490772168654896) (lf 15101321375) (lf 15101321375)) (lf 3522869) (lf 112161729380396))))) (node (node (node (node (node (lf 1138821) (lf 126455380754476) (lf 1138821) (lf 1138821)) (node (lf 105015777091751) (lf 1026937269984591924) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967070879) (lf 134702926594110) (lf 14967070879) (lf 14967070879)) (lf 3522871)) (node (node (lf 5570207763) (lf 136353133035596) (lf 5570207763) (lf 5570207763)) (node (lf 141300197695665) (lf 1035937872303685690) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504023753) (lf 1071946878649925640) (lf 15504023753) (lf 15504023753)) (lf 3408249)) (node (node (lf 1008911880453079192) (lf 116553870164008) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 120410282221763) (lf 9150611993433217990732) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023651) (lf 828759098391920660) (lf 2023651) (lf 2023651)) (lf 125353654517812)) (node (node (lf 26941055131661) (lf 8043699245025388494892) (lf 26941055131661) (lf 26941055131661)) (node (lf 2023647) (lf 134700106694676) (lf 2023647) (lf 2023647)) (node (lf 69826438225983) (lf 828753601907441700) (lf 69826438225983) (lf 69826438225983)) (lf 83569997578264))) (node (node (node (lf 2483200005) (lf 17046683700) (lf 2483200005) (lf 2483200005)) (node (lf 136352328261784) (lf 1144040757645852724) (lf 136352328261784) (lf 136352328261784)) (node (lf 17248821409) (lf 138001997496390) (lf 17248821409) (lf 17248821409)) (lf 3260743)) (node (node (lf 83572884127876) (lf 126458870415456) (lf 83572884127876) (lf 83572884127876)) (node (lf 13624729795) (lf 123152416636986) (lf 13624729795) (lf 13624729795)) (node (lf 109412288167125515646877738) (lf 108863999754248) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3383707)) (node (node (lf 15235113123) (lf 981896874993221672) (lf 15235113123) (lf 15235113123)) (node (lf 112713566560397) (lf 9371954915616207143002) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023543) (lf 792721498568917014) (lf 2023543) (lf 2023543)) (lf 1035933476740448320)) (node (node (lf 130303739076749) (lf 1026915280154820652) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101141145) (lf 138001058578458) (lf 15101141145) (lf 15101141145)) (node (lf 2105569) (lf 7453250308979743342630) (lf 2105569) (lf 2105569)) (lf 83569997725720))) (node (node (node (lf 1155211) (lf 14227767354) (lf 1155211) (lf 1155211)) (node (lf 1432213955031851062) (lf 8412580088802280210486) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 59930162520101) (lf 720657306387382280) (lf 59930162520101) (lf 59930162520101)) (lf 3342685)) (node (node (lf 1261025489527668744) (lf 94561892663336) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 125908377215173) (lf 1116998268758081600) (lf 125908377215173) (lf 125908377215173)) (node (lf 69826438324327) (lf 666609716033650700) (lf 69826438324327) (lf 69826438324327)) (lf 1105972)) (node (node (lf 1026915284114751620) (lf 1117015860944044072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6510223433) (lf 137999045009434) (lf 6510223433) (lf 6510223433)) (node (lf 2039929) (lf 130854232637462) (lf 2039929) (lf 2039929)) (lf 1008926172358901850)) (node (node (lf 16040583343) (lf 112155286782004) (lf 16040583343) (lf 16040583343)) (node (lf 9224362949183415074970) (lf 137999447359520) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227927) (lf 909828291610361904) (lf 3227927) (lf 3227927)) (lf 1008889886529028120))) (node (node (node (lf 1433759) (lf 139650862661696) (lf 1433759) (lf 1433759)) (node (lf 175926223028272) (lf 9371927874227233570870) (lf 175926223028272) (lf 175926223028272)) (node (lf 65427854647335) (lf 107756703105032) (lf 65427854647335) (lf 65427854647335)) (lf 3408231)) (node (node (lf 14966595743) (lf 116553870114856) (lf 14966595743) (lf 14966595743)) (node (lf 8486430125394151096454) (lf 9150593976835685220424) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1007735) (lf 891789697402585100) (lf 1007735) (lf 1007735)) (lf 16644137080)) (node (node (lf 1333091880732508196) (lf 1116987273641361452) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1744981) (lf 16443179016) (lf 1744981) (lf 1744981)) (node (lf 1711434936395595868) (lf 828759099197227040) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 105563317338136)) (node (node (lf 12282388627) (lf 1116998268757737524) (lf 12282388627) (lf 12282388627)) (node (lf 1008927827197329612) (lf 1130525563401519142) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3260715) (lf 111063023091786) (lf 3260715) (lf 3260715)) (lf 14630469672)))) (node (node (node (node (lf 1204359) (lf 12214255668) (lf 1204359) (lf 1204359)) (node (lf 9076653869361651925158) (lf 1008926169741606964) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9371954918371161129118) (lf 16845832272) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3522875)) (node (node (lf 12013707411) (lf 125358553464916) (lf 12013707411) (lf 12013707411)) (node (lf 9445602264933595545760) (lf 1026932871938015290) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1876169) (lf 91264834125832) (lf 1876169) (lf 1876169)) (lf 3506553)) (node (node (lf 2885984291) (lf 7114014760) (lf 2885984291) (lf 2885984291)) (node (lf 981896882577490058) (lf 1117004865827848268) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056371) (lf 891813891221798932) (lf 2056371) (lf 2056371)) (lf 136348770959412)) (node (node (lf 59926403915789) (lf 9371864818334892130348) (lf 59926403915789) (lf 59926403915789)) (node (lf 1745097) (lf 138001058529300) (lf 1745097) (lf 1745097)) (node (lf 14093884496544365527102) (lf 7010528450110397169700) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 774702705905336344))) (node (node (node (lf 13221601413) (lf 112162400469046) (lf 13221601413) (lf 13221601413)) (node (lf 11585104751532957909034) (lf 900819985864540214) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7181475939) (lf 1130534361910591562) (lf 7181475939) (lf 7181475939)) (lf 3293515)) (node (node (lf 116558232961156) (lf 126459138850916) (lf 116558232961156) (lf 116558232961156)) (node (lf 15235375299) (lf 136347495776314) (lf 15235375299) (lf 15235375299)) (node (lf 7315742765) (lf 130854232637448) (lf 7315742765) (lf 7315742765)) (lf 3506559)) (node (node (lf 29140078370853) (lf 1144026463994478632) (lf 29140078370853) (lf 29140078370853)) (node (lf 990904631520952460) (lf 9371981937213971415130) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523800679) (lf 792723697592205334) (lf 8523800679) (lf 8523800679)) (lf 1117002668079775816)) (node (node (lf 8707709976289488486540) (lf 9371981911925203976236) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52233044189211) (lf 1130525562596212762) (lf 52233044189211) (lf 52233044189211)) (node (lf 3227907) (lf 882806693175001126) (lf 3227907) (lf 3227907)) (lf 8412580072309605793816))) (node (node (node (lf 1155085) (lf 15435874362) (lf 1155085) (lf 1155085)) (node (lf 140200686117039) (lf 8412616117599299239990) (lf 140200686117039) (lf 140200686117039)) (node (lf 13134604257418382426148) (lf 792714901499052040) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3408225)) (node (node (lf 12416458905) (lf 981879282806915112) (lf 12416458905) (lf 12416458905)) (node (lf 125908377182341) (lf 8043699260418551283784) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911055) (lf 7453178237092054122508) (lf 16040911055) (lf 16040911055)) (lf 12886040640)) (node (node (lf 1324087979945549858) (lf 136347495776296) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 6107586627) (lf 137998641561608) (lf 6107586627) (lf 6107586627)) (node (lf 25233924212) (lf 7453205266386399789082) (lf 25233924212) (lf 25233924212)) (lf 1035951068658057312)) (node (node (lf 4362477609) (lf 126450682773556) (lf 4362477609) (lf 4362477609)) (node (lf 6241869909) (lf 134702523777060) (lf 6241869909) (lf 6241869909)) (node (lf 3490073) (lf 882802289357127728) (lf 3490073) (lf 3490073)) (lf 9371972893730832941080))) (node (node (node (lf 106505) (lf 123158724870216) (lf 106505) (lf 106505)) (node (lf 106115691421873) (lf 8486529194683838267446) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007335) (lf 792721498568917000) (lf 15504007335) (lf 15504007335)) (lf 3391851)) (node (node (lf 999903581619609754) (lf 126450682724392) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 44535120453641) (lf 9150620998433449492552) (lf 44535120453641) (lf 44535120453641)) (node (lf 1007715) (lf 891794094777614356) (lf 1007715) (lf 1007715)) (lf 116557292929064)) (node (node (lf 58827831877675) (lf 819749697295401004) (lf 58827831877675) (lf 58827831877675)) (node (lf 12544308438262509879316) (lf 138001863180296) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056381) (lf 855785095008075808) (lf 2056381) (lf 2056381)) (lf 119856968712216)) (node (node (lf 1387172460461703188) (lf 1035937872303685684) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 192422991355994) (lf 1130507971483648042) (lf 192422991355994) (lf 192422991355994)) (node (lf 3457325) (lf 891817185193279550) (lf 3457325) (lf 3457325)) (lf 16643981352)))) (node (node (node (node (lf 1335435) (lf 13690830900) (lf 1335435) (lf 1335435)) (node (lf 1107989974220161190) (lf 1144034160575987764) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1585320401457348688) (lf 138004682702958) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3350935)) (node (node (lf 945853788618653843) (lf 139652204838996) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1597507) (lf 116555346772026) (lf 1597507) (lf 1597507)) (node (lf 61030211084331) (lf 93463857414152) (lf 61030211084331) (lf 61030211084331)) (lf 3375485)) (node (node (lf 11208532131) (lf 981890277923356712) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921869) (lf 8412724220483030745172) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224480056518695862450) (lf 7453367392674450538516) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 119855827861562)) (node (node (lf 103915728511147) (lf 9371900847131911159852) (lf 103915728511147) (lf 103915728511147)) (node (lf 2040033) (lf 138000520839190) (lf 2040033) (lf 2040033)) (node (lf 9445881521099733975230) (lf 855785095276511268) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 83569997676568))) (node (node (node (lf 882795696851353733) (lf 125356540198966) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 12953559213) (lf 1008906378532044854) (lf 12953559213) (lf 12953559213)) (node (lf 6913024035) (lf 666609712007053320) (lf 6913024035) (lf 6913024035)) (lf 3277139)) (node (node (lf 152833727062034) (lf 15435907174) (lf 152833727062034) (lf 152833727062034)) (node (lf 55530236715075) (lf 9150503900445091135552) (lf 55530236715075) (lf 55530236715075)) (node (lf 13429720636300764741676) (lf 104458973855752) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 83571943735320)) (node (node (lf 55528894341157) (lf 1117009263874179112) (lf 55528894341157) (lf 55528894341157)) (node (lf 1062970472097415308) (lf 9371972933313251541088) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2040055) (lf 792726996127137814) (lf 2040055) (lf 2040055)) (lf 1035940073810214988)) (node (node (lf 11879702695) (lf 100059450884148) (lf 11879702695) (lf 11879702695)) (node (lf 52232909905947) (lf 1130494776672829472) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326211) (lf 909818389563260966) (lf 3326211) (lf 3326211)) (lf 8412634115505134338072))) (node (node (node (lf 918828891447050372) (lf 112163071557696) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 864796144030826654) (lf 9371846809433940754486) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15369789637) (lf 909808493555515400) (lf 15369789637) (lf 15369789637)) (lf 3539297)) (node (node (lf 155037179535378) (lf 94565113888808) (lf 155037179535378) (lf 155037179535378)) (node (lf 8412670170696942895236) (lf 9371864833728054919240) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140203773452495) (lf 7453232280287582666764) (lf 140203773452495) (lf 140203773452495)) (lf 14228185172)) (node (node (lf 819750800901554310) (lf 864785690750517292) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698586323) (lf 134700912082952) (lf 14698586323) (lf 14698586323)) (node (lf 1040507) (lf 909828290133966874) (lf 1040507) (lf 1040507)) (lf 1117019160754192486)) (node (node (lf 105564995961004) (lf 900825483422728244) (lf 105564995961004) (lf 105564995961004)) (node (lf 6241820749) (lf 1130525563267301412) (lf 6241820749) (lf 6241820749)) (node (lf 3277083) (lf 891817192172601406) (lf 3277083) (lf 3277083)) (lf 11543085096))) (node (node (node (lf 270345) (lf 136352864600136) (lf 270345) (lf 270345)) (node (lf 141300197744825) (lf 1116992771199942710) (lf 141300197744825) (lf 141300197744825)) (node (lf 15503777959) (lf 909815090625380360) (lf 15503777959) (lf 15503777959)) (lf 3211631)) (node (node (lf 6510092321) (lf 900819985864507432) (lf 6510092321) (lf 6510092321)) (node (lf 13490512069) (lf 9372062992111659581512) (lf 13490512069) (lf 13490512069)) (node (lf 811059) (lf 7305631310497920057364) (lf 811059) (lf 811059)) (lf 136348770959400)) (node (node (lf 1342130966965346338) (lf 1026915279751823404) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 14295916741) (lf 16442327048) (lf 14295916741) (lf 14295916741)) (node (lf 2105533) (lf 101165807829024) (lf 2105533) (lf 2105533)) (lf 10201415704)) (node (node (lf 34638307680279) (lf 981896874993221684) (lf 34638307680279) (lf 34638307680279)) (node (lf 123710025195679) (lf 138001058758704) (lf 123710025195679) (lf 123710025195679)) (lf 3424565) (lf 11543199788)))) (node (node (node (node (lf 1597603) (lf 15301640244) (lf 1597603) (lf 1597603)) (node (lf 136352328261814) (lf 1035953265466703924) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321437) (lf 1130525565012131902) (lf 15101321437) (lf 15101321437)) (lf 3506497)) (node (node (lf 46732801122309) (lf 14630600794) (lf 46732801122309) (lf 46732801122309)) (node (lf 13356277955) (lf 119853881704506) (lf 13356277955) (lf 13356277955)) (node (lf 61030076604459) (lf 909823886718533640) (lf 61030076604459) (lf 61030076604459)) (lf 3473789)) (node (node (lf 11476983971) (lf 109958276907048) (lf 11476983971) (lf 11476983971)) (node (lf 100344827939109294114947140) (lf 9372062998708729348180) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 958517) (lf 909808493958610964) (lf 958517) (lf 958517)) (lf 9329000506)) (node (node (lf 97318390243469) (lf 8412724198492798189612) (lf 97318390243469) (lf 97318390243469)) (node (lf 2039961) (lf 1130491477735243802) (lf 2039961) (lf 2039961)) (node (lf 17249067233) (lf 101166076264484) (lf 17249067233) (lf 17249067233)) (lf 819738702179123224))) (node (node (node (lf 2751668233) (lf 139650191573046) (lf 2751668233) (lf 2751668233)) (node (lf 69823350956091) (lf 1116992771199549494) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504007363) (lf 792710503452475400) (lf 15504007363) (lf 15504007363)) (lf 3490133)) (node (node (lf 13745439023113) (lf 17046683754) (lf 13745439023113) (lf 13745439023113)) (node (lf 55531042086981) (lf 8412724209487914467392) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676941) (lf 111056043720712) (lf 15906676941) (lf 15906676941)) (lf 1116976279532273688)) (node (node (lf 94569074278532) (lf 1117012562409111592) (lf 94569074278532) (lf 94569074278532)) (node (lf 14966972615) (lf 9372063005305799114848) (lf 14966972615) (lf 14966972615)) (node (lf 17114783927) (lf 107764488110102) (lf 17114783927) (lf 17114783927)) (lf 1035944471588290644)) (node (node (lf 12819226795) (lf 100062672109620) (lf 12819226795) (lf 12819226795)) (node (lf 122610379350171) (lf 138001058627616) (lf 122610379350171) (lf 122610379350171)) (node (lf 3383707) (lf 882798990822244394) (lf 3383707) (lf 3383707)) (lf 9371864807339775852568))) (node (node (node (lf 1695883) (lf 125357211287616) (lf 1695883) (lf 1695883)) (node (lf 9371810785588483047582) (lf 9371864823832450269238) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15369543845) (lf 90162369576968) (lf 15369543845) (lf 15369543845)) (lf 3457381)) (node (node (lf 119857170497674) (lf 3892740136) (lf 119857170497674) (lf 119857170497674)) (node (lf 179225227747394) (lf 981894677043822664) (lf 179225227747394) (lf 179225227747394)) (node (lf 1958065) (lf 882806691430170636) (lf 1958065) (lf 1958065)) (lf 15033524320)) (node (node (lf 26940786663461) (lf 1008900880973856812) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728707) (lf 137999849668616) (lf 1728707) (lf 1728707)) (node (lf 2089211) (lf 8781388857392947822624) (lf 2089211) (lf 2089211)) (lf 94568200896536)) (node (node (lf 3557187619) (lf 1008911876090232884) (lf 3557187619) (lf 3557187619)) (node (lf 14832853197) (lf 138001058676774) (lf 14832853197) (lf 14832853197)) (node (lf 3309863) (lf 107764488208452) (lf 3309863) (lf 3309863)) (lf 12885426216))) (node (node (node (lf 663585) (lf 123158993305676) (lf 663585) (lf 663585)) (node (lf 106115557171377) (lf 1026926274868150330) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805189808295) (lf 101166075904008) (lf 135805189808295) (lf 135805189808295)) (lf 3359091)) (node (node (lf 123708011454617) (lf 1144014369366392872) (lf 123708011454617) (lf 123708011454617)) (node (lf 58829979623499) (lf 981896876067078220) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007267) (lf 828752501322055700) (lf 2007267) (lf 2007267)) (lf 1116987274916986924)) (node (node (lf 94569476931722) (lf 7527172396562072010796) (lf 94569476931722) (lf 94569476931722)) (node (lf 9003002017000365523092) (lf 1130507969470382092) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1941693) (lf 882793493264105504) (lf 1941693) (lf 1941693)) (lf 83566373699608)) (node (node (lf 11437512784544503578646) (lf 1117004865827602484) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 140202833862863) (lf 134701986218032) (lf 140202833862863) (lf 140202833862863)) (lf 3359031) (lf 116559775957036))))))
set_option maxRecDepth 524288 in
private def p27077 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e9c0748e828c1330240f189bf1692078c2af8a790aaa077411886090d4e1a142c6855314ed1636294854a8a9b1a6c32241e383c614c40f087ed0aaa2894344851f04621824306860f0d4e1a2c31185f30c061ac40f681fd026a05840a68a150b1a15341118b68942b15547288a15090a158459683eb072e2ce250ac56116520fac1cb8b348d13078c5128a290aaa285472886890d5128562b08a1507d60e5c50d4a258a62155428c854b0d0e1a2634d860b1d51078e0f085550abe078c5a285190a5a398a0f1c1e10abe28ac28f855f0fda155411886090d4e17cc2a98c09174e03a413081c3037228ac5ef8bf702be07b2070c7ed0aaa157c1318259169203840f082310c12183c35386230be61a1435881e31bf21a245128a2b03da04d42468b42944b15540f082310c1a1a2c30186090d4e17cc5a487ed1d6a38cc0af814d03da122451246898aaa157c5a28e510a9b157c5a2856116620fac1cc8b3c83c7157c1318259043a3022070c55f04c609646048ba900922e642b081e30f3e08942a68c1f01d603840468b91017e2db22a6c56114ca157c53c83eb072e29a20f1c55f14f21fb4131825917322d242aa80bb14e229dc2948e61046208cc08a81e31d7e187434586890a993afe13381cb02e602d460b85e49cc3157c53c852904c609645a48e6094e3157c13182590fda2d242aa89bf03ba08c430486a70be607b409a848d14e13af634586888c731a6c31c4ebb8a3e07740f74eb983022fba745c1131d1626b25d1c9ad029e3a1c5d14eb784e62e9a30cc61904613ad6754861984ce18643044eb381822d52758c1dd03d93abe07482609d5b038c7394eab8092158404680de9d53078412182308d4b1a9c3528e5a9d4f14640ee8e6297572e8c24f8baa9d4b38345aa4c0f9d4a02046074be9811a2fa2751c55f1d453a8628f8ea09d4b3a740e38bd91d213a8e130821904b93a860ee8e989d3f02d4044808317113a760e48e849d37057c0b18b5c9d3307b472482309d2f1a9c3044e9580d20982749c5611c5e309a748c07d00f22d62747c51f03da39642a54e8d8abe143c28280e517b2084c1304c2597c611946124e699cd2163273dc44f09f639ec32c4e8b82e61764744c6950bc53a1e08581809d0b15ac2b484e49d0739cc5d34c178d06171a2d8c5b10b8e02e2602c02d027d1a4e26389628cd3011c33445c38d26170a5e5c1c30072081c0ab45b98b7230144c18bcb00ee2df25c2c273042516e65c285b90ade15ac0e481ab037e01f45e58bd9182d2e165c285b9033e301403c8b7c9d03070c1094b85970a16e4740898300e22f2a740c56f0ad639fe0d781b3009606fc5fac1190301260e072855f037209e412e45b9982e260c2dc8c0504e6075a5ecc55f01ca09d412e45b982922fd42dc818517b2061c5c28e7d805a39e6023805297d303a473349838b7205245fa805d037230140c2818717b22e142eec02d00a517262e4867b0bb916e673e8c1704e630144c187d70b72157c0a08bd902be2fa473c820704c139f64c1855f04ba39e63eb85b9038606e45f48c0502be05045ec49838ac2143428280ed01d230d44c18e789cf71a9c33f41498096052270cc04d1c3139e66178e779c5e0e2a73ac6a90cdf1a6c3374149837e05f20a0c14100160522739c56101bb012406e49ad8226053a4c1cbb10ac20ee440046698056014a332c37d015916e62dc8553182d16fe01c81c3022e05622dcc48f0b7e157c4da89b10aaa08ec4c08b7d090626b4219852f0cca19a42dc86ab0b15199673984688b7f157c2aa823b1ce216fc2958483135d16fe11d85551ce2157c24789831366152434285bf0cca120c4d7843308d22df4739c2ef186539c6294858b1cdf37fc2a44e6d801a007c09f4e6b8b1639a635285bf0d2f1a5c2b34e678ac2380602480e084b714a4700425984b6019c12c4e6580d20972303c59d099a16522dec5bd0c0d398e1188e618c1216fc342854a9c93392430441218242048c28b4e5f86de18fc2a685bb8b761a3a72ec52b0a91396e2948e4c9c7f38fc3044e598d0e395e34d85f49cab1a242dc861d04cd394e0e482668c3316fc30c4e518a621632727c0f504d117fe35385fe9c9b155c2c645f78bee09a42dc861c9c971a94724c6a70be5391e0f7811d8ace04742fb4e458976160a721c1db029a07f231dc68b0c7539062af85350b29173e2dd85ce9c7f1a9c3424e3d8b72180c0ff4e399c72145a71dc68b0bed074e0e9806c89b7136c2c14e3980360074221417b837a05ea71bc4171c6b1a2434586509c6714c412081fc9c63002400e82d29c5f013419c82a7062138b6053801b028938ae2af85a11c5308dc2c14e2780d2040a313c6271c4b19ec2e44e2380760ce423ac2e708da11d428b4e2180be01940104e1f8a36115470ec5670cba0476345869c8237046c08e85169c3701345bd8e1986760c4270bc553019e0ea270ac34300d9384e1f183329c230f8c19b4e0f80c20412706cb7507722dea210c0e70202040c2d584210b05382e2b382670d321a6c30d464387a2156c17f84ad077a159c32186a70d2d38260e0817c894b156c25682ff0949381e28c854b089e3816343865b8d36196a701c3e30b0538062a5858b1bff1a146fec6a70d49153e28c854e9bf714646fcc52d0a9937de2ae81e1047a08ba2a4c5190a91) (q (ReplayFast.packedGroup 6 0x1584077c04d0621010e07780e100f201bc03d8c0101f608ac5c0804700860fbc16f8e930ba5177e0fc849f1479174e11d850f0a0a30ac5ce8be5042e07e426f8a3d093e30ca1f7c33f184d010e077807700f603842b0855f0086103c2118bc685bf00e41f7404381de0cec02140fb970206d45f8404380f601bc03c80ef01f630ac6008b81053a06d45f8822b093e000434a862505be010c48740018ba6178c00045b9809a1584188801307df06dc03640018456127c00040fb868630ca077c0ef01f506d60da8b92800305dc00080d482fb260c5e340ef8ac203bc7178688823316e461040ef877203ba07dc07b186103be03d8c2a81c3397c03d8bad00f6038403480670ac237e407280e701f63a4c1f781190bbe05f460f8c2d186a08ac077417d8bbe0fbc03d80fb1d2637e407285610abe184c54f8aa30c32161c0be461981c2019c034807b01f6046461946139bf2039403d85df045630722efc0e100f617d45f841198232309a1f7c0fb00f63a4c6158df9077201ec0738c3081f703ec6fc42478ac2306460f8e2f0772306a0bec49f183505462c383ee829f2eac5d841198abe398207dc2dd0a0a1434073838a81df127c54f40e181c201ec5ce40e18a1e141403b817d11ea054411d821700f207e408c80e1011208ec72f8abd01de091c07d810d029d091e11d8e5f01de304c601828511fe28b2070ce5f00ce016c53e8ba30bb61a0c30982470b0e2ec426f80e08233397c5348df902c2058c0fc80e701f62e846098285180503ee03380fb04562f2c08c8285105504665f6811917a103ee2b080fb146905460be8077173e2f040a8816302c230245fd82850c31054672f8b9f175201dc5e0817d00ce2f4c53388f5175e30245eb81511842137c5dc41519cbe2ea473180670ac201e45cb891702a2177c3258629179201bc60d8b7f07722e4c55d849f17dd245e2b08465183238bc60d83b9122d2f5e1428bb980f22e5a5cfc06717712e0e0ea814891eb01dc72f806711ea2e0c5d48e8d173d2f4e07380ed17812e0e47a826302fa019c5c1816302c218645dcce8d1bf118660338bfb17a618640378b7e970701dc47a82630a1e14145c18217178230241318bb8979301a402d85611c5e0c4460c829705c12ee60678bb78aa60882340c69b0d0213ea5d7ce630112053e2e5814e970705f403b80670abe3a3412c81f501122ee42e5c5df0c96172c05c4a67983e3a345e448f584c605f403b850f0a0a08ec0fc821714ce2af45d088f491ff019c1158bf317262e0a47ac55f11fe08fc47a4ba180ce058c0b08c0317ae18645c1c06f17052af60738bf694fb2ebc0738b9e94cf07e411d8e5f07d203bc533855f01f6290e11f883e81f7157c52083eb146e03ec1ca879b008228ba0bec0771cbe019c2b0850f0a0a14345d08bb71d1a039c10b8be117ce05f474f85610abe299c11e8241154505f603b8bb701ce2f9c0338e8d17c2143c28282171cbe2e84034805b0ac22f7c5ed818102fa007c1888be30772290c0ea807917b9290e2b0855f14862af41218a7c97bf01dc5db80e717ce019c7468be11cbe2e842b085050a1a08ac5ef8e9f14f92f7e03b8bb700f22f741428bde9d3f0ee473b8be29d3303340534e8784560912741c06900ce157c24484d89cc7019c02d810b02263ae2730c47d09b12ee6033805b135a053c7438bb894cf15842af8a67047e28d272fc0e31bf1185633d86149bf301dc5fbc07b178d2e5e5fd81f9172d2fd62af81b91d5d2fae044822b03f2035459a85d5982e17525e6c64b0bd12f2e5e68beb032b012c5fa4119823206525d2c119035d2e6614882269727011c0cc817c97230c4c02a4b89850a089a2fac04b0be90656025819502fd2d261398216968f045c5e54b35811202d2596c55f01d206e412e458d8a3216320b3c1670d1929de0e5826a8bc308fc13341678cfa17840b347978d52182e34d860a846b19ec2f3403f96aa00fc070c079174900fe5aa803f1d6e00fc11a8b4701c2143c282855f1726084410c821b050a2e7c06087d50f4e1f4c3cb81dd03de17f431186910b1929c601881171493075409f403f8fda29c401f8a4894e3260c03b8b9e949308d45c480e10a1e14145d48a49019a0842524c55f149118660cf81d6846b08d45d380cf0c3129a603d8bac8c3329a45d380e1046a08642aa855f1046218c45f885103ba08fc30c4a69973e038411a8ba704321fb42aa882310c621441328ea11752057c1038ba08bbb011c0cf85dc94cb3af430e4a498faa1e9c11f87b0846b08d45d38a258aa6089a11ac23516a917d608f81bd030108d60708ba7043602645a3855f144a1f543d387970fa608d434d86870b1908d60ee8b4701c207d43f685550bea182c0f68235025604bc0b985e50d062e4c2e38e9e944b02fc5c94a1b904628563bb809d112526fe0db81568a97152c4b7c5670d0e1a6c34c479f8cfa1782070c83b01c22144121855f117d1a26282850d0715191628c834b079e397a2ddc5bb0c7d182671a841881c3038442841e38abe09cc12c40e18aaa078c07081291d4226fa070c6090abe03840f186450d1203a413081bf149209cc3f6856f0aaa15ac0d589bf12de147c0ee812f1d311a26524827304ea2e7c34481c71d091a262b08a650abe29e41308b9301da2ebc1f58a6907323acc3cf46458c12) (ReplayFast.packedGroup 6 0xa8c28b40538192014a2ecc59f0a7a0fec2c945c38b8602da10ac6750ca6105a06aca2d01aa08540fa8dcb12ea355210ac2150bd1014e01580528527151410b4215945a035414981f5022608540b18c6d18d208ac47f4215822626b42ec8e8902ee08ac03c8c6c841b08342848214848b179c30a82448d33155c73446958a5a3a9a23ac03b08e91a2e1538e2284b7155c12d4683806238b233fc55d1d5119f60218ea48cf7155c73846738aae394232ec5611c3519560218e0c894f156425344a38ab2128a250c55909410ef62ad83bc88a3146c22844538a36114a0f8c51f03e107be28f81ee83e7147c0f943718a3a0dc21bac51d06e90dce28e837286df14741b741ed8a3e07b22c4c5570b1108be2ae822e8467157411942318aba08c21b6c51d06d9162e2ab858a8b1f155c2c744558a361152226c51b0899113e28d844e8c071a2c30146478d161972318c69b0c8d188e34d86308bd71a6c2f545af8d0616ba310c6230c41183e311860e8bfb188c2fe45f18c4617c22e8c6230ba1194e32a86528c7f195431f46358caa18d2316c6550c5919b633e86728cd719f433546338cfa18ca315c67d0c55197e33e865e89f71a9c27d46178d4e19b21ecc61707b1193630b864c86a719ec1a946498cf619222d6c6950b59159e35185668ceb1a842b346478d32159a31bc69f0acd16de34e856689f719fc27d44b78cea12da1ecc64707b10d4e31b8352800716dc00145b58b6a000a2d9c5b3000516be2d780028b5b16b40014a41837e06024dfc039137d28f628f8eb08c0f157c303417b809605ea184c04d0611015e023805682af00e40ab430b809a0c2a187c04d061d056e01c815a82b300e40ac415d807205720c0c04b030105fe025817e8b33157c2cc45958abe16522c9c55f0b25165e2af8596878715841e143c58ac20f121e3c561078d0f062b083c085cf00ec1734055808e015202cc04700b11186291846086ff14941bf40db8092036a06fc04901bd0f262b083c8807f0bf401f4a3b80862df251ac04316f1192e0218b708c23010c5b745ef80862d7a2f1c04316b9176e0218b588baf010c5a945cb80862d3a2e3c59f0b050a2e25f858282eb17e433e85ee80a7011c02a8053020205d426181b5846e06aa0bac04700aa014c0818101098606942d58e028217130c0d540fb83f22cd206ac5cb051603ec6d38d511a6a08ac04480d50456175c33d85e702ee05d4085810f030630146c440fb836a03ec63680791aa903ee51a822b022605dc2f285e30d061a542e385db0c2226b474380fb04c6192c69d8b350176087251ac5e91b750a2e2e5828b036a28b66d5867780f23232145c28b0b9619dc6d58da71a6a335c1158089030e16c40ba46778cee25d66dd8d3b0456044c47fc08911eb05dc2d8c5b10bc919de2f4822b022605dc2f286830b8e176c4d6864b82c631a4317c089017117a603c8c948b97372c149c07919690a2e6a88c6d1aaa333c6a98163030e3a2a11ac40f06ba0f1a0f1c2350bad06d60fc8d3b00f231a20a7c5750b020a3207dcdc702c632a2070c2930aee0a2a01fc0010a1e141407080010abe053c12c8b83036a00fc00081b9029e078c2b0889f0002157c13080ed01f506d6000814f03c62e9c0a78001036a078c2af82590ac22fb40ea884902de20020dac0010372157c13080ed03c603ea0a7c50f0a0a084c0a780010372157c139825d01da010c7528561113d053e00089830b9606d4021814f16b1172e02185ca800300042e9cead0621172e5b084df093e2df2264c04316d1053e0388b4a800319943128a2d045600040a78e848603045c264414f829e132400585f50602011c2b7856b0992045c0d580528993071401c88f48603010c5b28b750ade15b42b0856b035e2d2c0c3897912ea0ccc2e54001829e0c4426f8a2d045617d40218b7516fa174c00083850d2a2dc433b829d00862de403a8b4b16fa127c38f81b7007223fc0eb818302ea13242f484630c960564317800b17220c02516c14f122f17d42dc48ff80860a145b448f588e6056238bc04316e91a260258e088ccb010c5aa462983821362312c04316d9174e0218b611d4a174c5bd45df80862d920a7c14f07dd172e17f897287df010c5bc808116c9053e0a781b5048f010c5bc80751695053e26f814f0b720fbc2e58c1b0232127c1c282dd0ac2091c44f45cb8a1e141410b855f0456177c5f18b9b185e044c04481f9148228f426385cb02a50fbe2dc84df0a0a142c24083ef0a0a137c28584810b72053c2878217045618945f18b9b185e30940fc8a3a8c4b16e426f814f0bbf08ac2878505042e177a30cc829048221022efc04316be2d4c2ef8b7c8b73010c5b043ef87de306a0a7c14f007d0fbe5f08c190232119424f88b68623010c5ac807f16f103ee1dc8c1281c32cb45c28bf48087010c070807b1ce62eb2021c07900f6300402180770621010e070804300f201bc03d83ef0ac2142c282855f1802307461980fb0456174c54f8aa31862127c2638c2b153a38bc19d85b909010fbe03d806f00f2010c0708561180230745c080fb037608ac023871707de01b2309c0330cc916e62dc8c2a8ba715842af822b0b0e2a8a1f7c34106861a22188c0e10abe06e412e827313062efa186c04d061905f614281008087010c03b807900f630740be8c0085bf))) (q (q (ReplayFast.packedGroup 6 0xd2c32184a507d213142cc4d858d861b140c7804d00961b7c1ed83e30dc605bc36d86d505fe36f25f8c63f06d9063e36286cb031e32d436d83cd0a3215745f88d83895e1b8a0c7c6c30d9614b428c855d008e012c36c83d30d9215243438e570c6228f40c7818b19b11ce625a87389acb1a1c72b8eba8d871b0c6b24d6b897634ea37ec4ad0df9359664186c49ab313142ca4d57808e001c0258017028a06c26aac047009606bc0d484c1188535362278d258cbe17e2641c237008e012c0ea8c829a47076c0f746c38d861b32678ce3b147933a602580490dc605bc6918cf1017a3532361cd250d86005c0c18007027e355402e801702ae012c6c28ce91b16058c63d4ce98096017400b815704e633a26aac12f0d91354e0e484e484b71464121825a9aa303fc1114d4f823a28f2674cce90d95352e3438e57147934ee0268047066534e6217844e9a6b013402483f5078934960b786e28e7312bc39c4ce99b1e34b40fc8d8499af0d2c1b74cb5809a01241ee8cb4894f0bfc2534ccf86de330e0f78cbf8bfa190265ac357078d327e0038017027d32562d08596991b08dc02380070096005c71588f591ea06c2641c4bd035d31de31b865f089931b633684a298d310e428b4c43800e005c0a24b6f96de128a61ac04d009230ce1ae8405079130c62ae86309833157460c4c2d8a5a30b2617ce3d0d5530b60ff8c2b8a9216f62de8690985301340248c2786ba0f1a612c1ef183b17f460e4c21846e075414a4baf975e0db260fc5190a921a1c32d863109de113a60ec6910a91306e0de811f02b1305e0db8c16983312bc0b786971d2e08ba093c125024e145a60bc11702b12d3e14f8b4e98270a140eb4c0987be2de2602c07900f63652601c52f0b153006072806c97f734441788d0c8d4b1a943424bf79c0a15225fac317062a330a5f9c2bb05fe37ca5f8c96f1bf52fbe1a0859297db0e14155859308f20b9a5f5c1b903ad2f9e329867497cb012c0df806c97c7117c0a24be18b3e164a5e3c461097e130402b4173821e06140b94b8386722f1a20bc3d31706105a5efc38d072a0b4a5eece3b0c392f6e1218dfb1bfe39325ebc42d089d2f4e2168e7a97a316942c14bcb87c2160a058c08d01b502ae058800901552f26159836c978f0a9c1734bc18c8e19c25dcc4b90b050b6e25e858285a30b4400682da8b47168c2c14bb183b617f40f64baf8c7e19d25d6c3eb079a10625d5c6390cb6113427a836c97530d5c1bf4ba785920dfa5d1c54507152e860ed824103fd2e7e1648460973b15141084b9b87d20f0a5cbc63f0d1e15225c9c1bf04b92e463438548970b16a42c14b838c9e194431c8ebd06de13ac2a44b7d96fa07ba5c0c2b308992dfe21e843b00412df6276854896f70d5c1e04b7986ba0f0a5bac1d100d92dce26a806c96e329941344b6f8cda18da5b6c56709ce15225b4c4050b2d2d962a48ebd0ce12d8621784a696bf011c0364b5d801204fa55dc3df078d2a8e017805494d30c3407782a11c212896018814491eb148c0a2469f88060d741e045b18a7a1652115c45f05f60b52089c35d07b60fc41e040fb811a038e07180da8193036c06e80950781014e02980fb01923254089869f1ac9044e6de80bb050a2892064c0fb00a6032403b807b00de360c6748de71852010c05d82851a9602fc68f8669034606845518108819331b45ae8c77022629a40648052822731dc53480fb00a632a462b8c69010a2aec0728113196a08ac0fc88f4819332a4089828518d232fc0448075188619a40648183196a05cc0fc85b0957702ec0be45e980ce04022e0c1a10b050aa615582a90a2d0a261f1832c81f703ec64a807b1b8103ee2e0807b1ab2170402980fb00f601dc6c1807b1bce039413c85e881f7170407d8a6882ef0a24141858281f701ec0898df1045605dc2f28c1701f6352a2e0cc6d14d2014c55d85c1195209cc0648b5e8b83315c5af8279010a06e408985c096bf31dc5aec07f197d2d66269859296ab0d2c1de4b5386fa0b5a064c0e501912d3e17b82e6969709fc2c14b2d8a7a167c1fd85968b83170459681d6966b068473c4b2d830605ca55ec3cd0b6d06ee0dd81d6957729a465a8beb18d12a8e2d38a7d884a160a534cc8d00f636da12bc0ed04ad299e1f285828bab03b4533405380a6371c02985d51b79299e0e38e148bab014c2ea8d568d3f030469c40d583ba08ba029c0d500a6327c34f80771ad528b600f8144935b046c0a24975816e1a8e71285b28d3f09d407285e9819e0402029c0530bd1069e0d381a50b0509de13b82268cef09dc2c140538cee01f402980cf1a9d19de33b89750d3e17546368d2501821e1a34fc0d500a61a8c6a745d580fa014a2e1c0b70baa035a2e0c5e5182e1a7a050c0a10b861702350c6a104ad25d60b18081197d0326064810080a701e402948ff86821a9e14f82e68d470394351405398ee014c06a8ca901ca02ec351c27502011a860e3859280a701cc62180811b0619dc06a86a3005a014c0c18e7880a7035433b811302e6179460b8ca916e61c5c07280530d42315a351cb730e2e039408986a318ae014c65446a3990606140b985e5182e1a86042869f816e31a20d6c53d0b2506a60d6857f03511a7614f82f705ad1a6e01681a51cf1185670e84528bcf117c16b42a58ace188413442a3854a) (ReplayFast.packedGroup 6 0x3c01d8b4b001e032c70286f298e700ec633cc7318f20bac63a4c5985d6323a629cc9b05d63282623c03b16973b44653475598ce0bac63546f398a63162065c6f305e2032c01d8de31c0a3472379c03b001e032c6ed8e051a29105e346854e82fb0fb432685cc81970bbc176800f0076346469082ef05da003c3aa80771b5d003e1748013000a003c1698393000a0ba4009800f0196154c1698377082e0fa401d838b0a8a088a007c0cb001e0014379817d0b96032c1748c5b18b201bc663832906561c1403c8d088e0b018c14381d70b83138c2e04287850e2d2a0bec70501960bbc030807f0102311c62780cf02f91c1601d87051a3a00ec03d8c549d670a0408047058e0a032a74cc16f1bed16ee2dd854e9c7b00ec28885070715032e01d80cb06fa1d1e6288d0f05de3442065c7471a2232ac06580771aed1d1e3a382ef1d6631423a3c03b1d66343a065c0cb0e8d2f6628a850907150196032806300260b7c5ec80009aff349422a46a58d4a1632682c3e305a53406002805499af001473c4c5b80260014292852305ad307601f87168e7b0f3c66b4417882e1cf462d4755871a38f23a8cc1d1d751d3e6be82ef1afd1d1e1be8e3c8e0b0df4382473d871a3aca382c0cd1c791bce1be80cd0151105e62d841705d238943a88d010de61d3c29585490d0e395c31c874705da341438283a90d7638a475b470587261cf41b884f903de1c123a3cc5b001e001474c84171c4a1d44379874f0a5615243428dfd0d0e18e46808c5b00723224656846519560bac652837d0e7a0dd41e785890e8e10143aa46f398b60ba400980051d9a105c62d8d010de63b3c768cca505d632aa767ce0518b51bce1748013000a1bcc766c37d1d97120c16b4ec782c2367a379c2ef0de534160668d048de700ec37980450d7634860668eb49a03316c7598d01082e0e4c6824d0198b600ec7634cf98d0e395c6914c5b98b600ec62a807b1a39316e62d841719f20bb41778d011a31341635d80450de534066828eb11a01341601c8d0502c21bca67ccc5b05de3484211807719f13b261cb8e2498b7316c764839918a20ba462c83931c2e01fc6234ec99d92108c623807f18b13b266288c5900c201fc0408c47189e0a140834ec58a9213ec342441788220d1c20b8c5908223b12763ce05194d3b167498347082e03346554ec3885e12ac2274ec18a9e1afa316c54f05ea18b43474ebf89c23ae6271858304fe089a6d7c061020635fa20bc4171b5e38160668e928ddb395c0f94417868e00ec68e834705da346420b86ed1d7238146804eb98072341471281610dea153c347865300ee106a376c0391a0a3894164845f1a02058437a86ed0a9e0f5471b441785d20bb468c80391a0a38942f38d0102c2105a706c0cf1c5136be1a38d111b5e032c7144daf85d238946d780bb1c1a0bb41d48eb786fa34fc0608d709b5f36bc3594eb59bc637161768dde9b5f0e4c75946ef9b5e058c6e245e7802600142f344178dea105c3774eb3801e00140574eb188be38120a1c45f033e050a5dcc52317713ab62178ea99b12153a753c3551d4b0f945d34ea18a82124a74fc0cf0205396e11f8e5a9d27003c00280a69d1b1a1c745ce5703d93a261c982269d0f04d451e4d659aca153a742c1370966115273dc013000a12ec22e82d49ce739c4653421589660852629c03b18a60bbc1788d1498a700ec62a82eb18a539c617782f11bb539a6009800508ba0b5a731c4c11c55398626085829cbf02741ba4e519a4a07b2375c6eb013a1bba712ce2501760e4471485531c7a34a66948e5118a202f46324e5198e234a669480c1018633b2694ccf5017e34a271ec00f000a02b2716c0bf1a8535e60608d789c5301840814d13995a351405f8d129c4b0e7c3594e2384ce388631086b09b17362c3594e1b997e3aea70ac04518e1383601d8d41194e03046b94d9182c605846c84e0982c61ada702c0050022051247ac57b11e937e671082e69be70d041734b598b3a2d626f8c53f0b29372e1af82af0a2d1a7e1ef83050d3d371e04480bd0b853706167803108c136f65b8854e9b770cf4157830a9b5718dc33684a09b4f29a47094d958c2e17ca6c7c81f0ee602744474d8b8d8e027436b4d898d0e196c2264d85899a14ec2c94d8386aa35ae2a285168da712c43694d4f8b5638a269ac2bd19d310bc2264cd98a8a0e746144ccf89d613b46674c958a7e093464a4c2986ba0f045c1838a8da70aec22646cb879a0fac1de46c5805e015a361c51f1a9d190e6418052831f156438f40538d9a014c1cb818f0dcd181e29d8606877308ec2ca4053831e014c373439b831a336210ac13108a9014e1c880530aba1b7c1cd86d907a614743628d83042a1b4c02680470032001c1a286d5091a12ec16b833080a7190c3658c290db61b0c02680490096014c02d8015000e0ee41c8839f020602a43628ce90d6930a629b86db07221b142d281e107d21b7c36c83cd07d61474374859704763062361c05d002e055a321c5a50d86017402d8c29186a0e7c2c0826102060a3a2cccbe70831063e0c786ca894b0f8c6b5418f8d8a063c2528cb50dbe1b6c1f08d830a5a14642ae8d6b0daa0f442a544a58d8a063c6c286df0db216a42528d6b0da912966c181e10a3215741eb86970c2e1b8c0b78c190476090c3748d350db6)) (q (ReplayFast.packedGroup 6 0x14745054c5b83aa0a623b8c09d0ee11b4600786d098b332fc0f94c5381ea1d82623c5350b2d311621c8c288d2b08f434a4c418382139261ccbc30c1930861b784f903dd30062ab85290a952fb64b7854e97bf15742ac89d097b7155c2ac8a2a97873af42c64b4b87122fb259ac53117b508ae01a822a8d2b157434a48f58af223d23aac4ab1a691d0e2928d828e7f06e4600470d8b523082382c2410ce51976021865c8d6f168435b406588de019237ec4b50df9063e2ae818e8deb16746c246eb8b36390235fc30d06160d5c35ec2a106fd1aee2ab86368d73147c2ae86368d6f09346f846b3826212cc5eb464d836e0572316c11702b5189e1a180ed0b22103a2edc40516f117362cf859689c300c40574467879e0f5c43e442786ae0f0a1f6c0eb01610cae2208020853b14a431342998b5213920bdc4711be5050e08f817a814302840a187f3026a20120a1c12f0262207a050c7d70fd604dc3ec406f801a029a032c50709fe142c2888121036e0562020c02f1cf1008e258844c802312c4703400f8022003c011804100ca32f463540659c1a0bbc050400f804601bc0208065001e3ac462f400f804601bc17480110bae01040328c5b1696154c00783991d7e318c01c8c6102be1adc1c686ea80df0ba4020802300ca0044177806f014301dc695406f9696316c2138e7b019e175c38240658eaa0bb41778d488047008c008804100de0bb417780650aa60ba40a18043053201e414e8dcf1bea138420f8eb8804700440378553001e02fc011829901410b861f2837e853b1044007806f017e01041768299010602dc1c685cd072e1ae432686bf07da0a742a7406f801e0a6403286b3017a0b84030810318e5019614c8011001e0acc195855300ca02f435f862d00ee01961748013000a019476580110aa60a64007832b00de176c159846705ea18ac3468ec088cf003c011838d001e004414c832b00de176c2a980a185d20282037c0650022154c1748299001e01bc01180bf08ce0e34050446780260014765406f80223ac4032855306560acc14c803b00720bd46478c850c561a3471484230a8238f424084df0a9e32840af86f480cb0a6403780651c520e3419582b3001e02fc17a862b0d1a00e40088c8f0aa6010435d84670a921d0c04e870c80cb0ba4008806518b601bc2a9832b05660a6400780610d7e1af429585490d1a18ac17a802301422d2c1c684271cd2334a037c0110aa60cac15982990082003c17485db0d7e1af429585490d1a18ac17a802301422d2c0374709879e0d2c1b640a181060ea41b380a08bb702fc63c406580ca176a35dc73f013a1c22359c2990d650a7634383cf06960a72313ce6f0b110cae14c800f0026001419580bd068e1aec5ef8299001e189c1648d8a8c4f003c19580bd05320ba41a386bb002600141c682d68657010417782e918b60a6400880750c4e38a42ed8c3918ea0caa313c07500820ba414c80111696189c2138c5b1cf60194382c06119a5189e1778c3905d2176c62d8b4b0657348431342e1871a362a14cc01106560a6459a8bc300ea00441958299166a2f0c17080cf072601fc3824c239caa153a382c2e91cd2316c61c8c750e0a189a5e1c0cf1786308a5f3cbe70839308e17082e918b6033c63c8c4518ea01f46908ca0966b0a641748013000a2cd41c982d2966b0a641958011019e0c9c59a8075178701c463c4b35865600440678c4500fe30e2313c08118dd179e28084fd0715117609f846085c3018c0308ea300010a66020832b0532314c00880cf00fa31ca14cc32b0022033c639829900fe32e214cc0410656003c26f85e708ba119405d8083053202dc31382e08bcf33041758cba88bb00e462c8c8a8657010400880cf08ba01dc037c2e905da0bbc0a1803b0e9e01bc0218d0106561c1403c8d6c88bb010400882ef05da033c174803b00ee1d3c63a806f80de335214ec63906d9050e62d8c22804b16742c14011801e0044020802518ca0bbc7164025801e004405f8c470022003c04c8d290176018408080250022003c05f82e9099202ec04c8d2916ce2d2c5e18c41028605dc0398c9882870e347344025802202ec00780991c5234a2008c041001e00140088b3519560bac652808119320a7401280271882050c63f429d88ba2cd4174800f18ca020c655804105d6329468285c519ae00e46448d090bce31fc08685ad053a32a4193807518813426030838d0726040a22ecb3505d232ac02082eb194a020464c8cd716ce13240308013000a0b4c16a837908ba05dc70783a30201341659a800f0346319266bcb35195601fc6384b3580f201041778dc900de010417784c905d200ec0028eb5181a339463a84e109c62cd42c14c75802600141948d048347020c05b40418076010463a807b1bc5010663a804103452f0e03080050202040c73c8055084a0cac6a741a398ea01ec63a81a30076033c5e180391b6a38246e84cd39d66160a5e1c2850aa6033c11341a398ea00ec6848d731a2a35a46698d0119ae068c01d8bc30c961c141948d1c9a4313843824cd3807601bc6694d1d9afa0bc46c04d1580f231d2684c07718e934161bc82d2997b0d1c36e4c758076329c6828c7500fe32f2682c0cf007601840808285193a020465e4b4b802600141f08d048de714441bf40cb87ca0d541bf400f8196) (ReplayFast.packedGroup 6 0x10fc1954f078a5a3c1a229c4b308a53c1e21784ab1e0d105e20b844e88a7146c09b85b70c8e38ec0f981ed013213dc229837e9f5312ec19b4fa78bd6186a4d8c4b3095626c27d2c3d30a362fb27d1c59d0b29105e32f84169f4316746f84e3d9c7a3e6a7cfc55b1ec13b162968ec49c8b16747224e0583b63812780c1371e0225a2229c2b308a53e7625d85a29f3710bc2514d39826a34e278bc5591e2d17c62f886629f3304c43bf4f97857a1c2269ccef31a4a34e27cac1371f27394469c4c6d8c6e10bc6364f919c9e3e3e5ee81ee93170534235431f85fe0c7a4c4c98913153ade28d8eb686eb02741ba4f8d8a323002746c0f51d1a159a7c5c33b06193c361af8516875b0eb47864f8985fa0acc1964f878c761c227c2c55b0ab22bfa7c1c4f91ed5330e04e8cc30e793be61a28ef89f030f541e989f48b1318c435485889eff155c2ac8b449efb0cec1854f7b813a1cf27b2c3e90b2d18ce1a582ff05720d141b6831f0c6618f271bc5591ec12c162968b970e1127f671b8548930b261425a84ad1325261657d84af1309259658289fd12c90b4e005801f05a52ebe2758bae98d3148c6344b6d8ab23d922a5cb6d0bfa07b427984ed0a953de6296852b14c13dde0ed852d03f93dd60e5826694eb14a4296852b14e927f625a89fc9ee70f541e689f69c8f147c7234b318ab615645984b6d8d222db2012c523097200927b8c529184926ce4d984ad095e263a4d9c9b3096a2c427b7cf6f095a12bc4c64f6f936212d45874e09869213e47044f6d8972168a711ce230b153dae09781ec875b163460086851bfa0eb47854e099c120dfa7b4c1291d1d3d9e08d813e9ecb155c2ad8b329ec704bc7794f618a5a3b427afc3d511093d76150830e9def166c77b4d219a42139c2798c249eb716347acce070d0e13dc7454f5789da39427aac5570a523d4e2588f3c9a0b34142a74f51826a1fb27a7cd2517ad269e25989a6964b22c4259880891a304dc09a88d096072c941e883cd16052c9659283d516013d361f58f0a934f04dc4d344418a86110428b4f4b826e04d446c4f4991560f344504f4793f20f445074f458a322fb27a1c81d079a206a690c5191a413d0643086ab8d563c2a4cdc4af13353cfe42d83cd10b93cf628c854a9e771524294852b11752c36294852b16193ce607a8778928704bc4a14f37895612bc4024f358c8220da799c88707aa22aa798c2411bf638a434284131bfa19ca797c8a507aa2202796c85d1e570f5442b4f29915a0f544444f27903a0f5440b4f2587ba0d5c791c03500620dfa22ec4b908b9269e28f89a69e4312b42558af898b712e4186830f067a316c22e4f1f87d639d278ec4bd18b53c6e78d888a9cab39542a44f1b879a22325fbc4ab17ee33a273acbb11cea3c2a78cc4b30c612fc65f88660919304dc09a88c89e2f38746744f15879e0f5c4fb436f813a0dba789c2bd06d93c46323861c9e1f00d416b4f0d9a6a2ec2785c4c70a5e1622762c1db1d893c2615f8baa9e0f04c47034f05879e0f4c44c4f03813a30821baccc306e93c0609a88da9dff0f4c41a4efd83b614cc27d4e538476394a77dc48310c13be607a8be69d1b188453b4c698a8a31a22f4c5e903ad2ebe28e8bae93d302743b446419d1a37ea2e8c3d31039031e32085d1018d26f672e8dfb1379278e4f189e88d271a4c4b44ef78a6a164a77ac1371de7076c0f64ef18c6e19b45d849898956262222ec01f001a11725d8c433098e1282582c4af095a256a4d3cbb10acd262e4d384b30962262a4d3c9a7096a2c124c4c4af095a262222ec2af05421172777c461091e0b4a5b2cb6509413bb6776887b07aa2232776c3d707a621fa6a9c4c51aa53bae01680549dd312b4773c52b1da13b8633086630bfa18fc77081f0999f07240d54c21999e3082772c35d17453b8e241882093c7131c4f14ee189f20dca76fc4ad09562c1a76ec51d17d93b6e25684ab11013b661858ed7867a139276ac13517ad3b4e24588ae9da3147c2a54ecf854e0ce41854ecd898e300a765c33d09b13b0625586309d7f0d2c6c24eb78ab210bc2558eb59c3a113a746c1db1d193ace0e384e49b57156421784ab1b55150621c85410a2d39262af8e489d633aec0f781db147139ee68285489cdf07646a44e699cb2153a725c55717cd1af60268021014e1af2724c53d0a2d39061c980a697a308dc5e84e3d8ce2191c6744e358a32146c5104e2d847a2dc2623c59b188d1cc600787308e5b003c3964723801e1c8a714c24116e1383e074825c9c1b007400680ac9c1302640f74e05813a07ba5b0c4ab16c137d61138bce9bb714c4120858a9b6b0abc0774daf8a8212026c2c559086614ac7624d839c9203526bec23f0b1a38fc06a4bc39d7639642c646ab97861aaa6b4ce4b0b1530862a486871cae18e46104d499d1a153a69ac52916c934ae343854e9a4318c42db86871c762df268ec55318e131760228c5c9a2b0e7c50a4bfb97f63142684c09d0ef5341637686869a030d8428b4cf990ca219c43084c70cf5335e04e876699ab144404b4cd386c2025a65ec3eb0d4932ee1358a650a91168e29085a2997300340a24ca98b4e10a2647c4fd0b05322e19e829897a314845e8410780ce041a642ce350a9d31d6031802098e733e46fd4b7196e237ea635c2cd18c304f42304c5f8a32)))) (q (q (ReplayFast.packedGroup 6 0x12ac69c4abb90960f4c4234363803a0d8c55d8ceb0781420e44a83d3115542062b29052a0ff0f4c447507d90920f3c42345c78abe171a83dc849079a212a83cc3d51095318626082cf18c141de02a81b0a0eb10140d64e21847e38847ea5035847e40d47ea50738af615e40258047035e014a47ac0170096001c02388f500a541c62588c1e97ff01ec516c07917fd02d604180b4943322d409a87f092bf23ac50c813112bd250e01a8a2d05ad23464688943133d41be09a87e8a0db04d43f744f789ee07b2835c5230141415e2599056a0d310b463b4f1789563c5a833c40b16b1419644a809d1049418e1c5838f1be5418609a8d4a931714cc4c5505f847a37dc133816d199d417604c8d64a0b72aec82cc3ed07810ee626283b8a0af04dc60f4bab97562e42105c517090204840e1820b02ad41560158056a0a704d460f4d019a02008263cc53d081a165a2dec2430a5a07f42de858c855b0d7415641fd829a07f22a8c07918f109de2a8827698f301f40408c789adb01ec03b8d6c944b045c5124d9d8a5212cc6ce50518a4a15841ee8582a09f147c412495592ee255409a88c6a09b0c241508000a097090c0f0822e8f23147428f87908123023404883c2a09307040c050278a66053481350478b42093c2cb5045929623c409b88d8944304bc0988a20a087410c4dd812f12d9410e09a813112a541065ae80a6841305740ac820902413eee7dd80a6a07f002481f423183c208c2675c0eb01b5318e6758c63189d051e01a8021058a051a81fc01d05a90a8e00f801d054506f6453877501ea218208fc11f037a055a81ec867115a03d43bd406580ca305c23046a385423df20dac4bd036902de35180b69eb30f6c1fa83c29eaf07140ae4ec587ba176a60fcc1f09d23d5a60fcf590a91091628f8ec4828f00d40a342018a36307c27484e71d6902de05b8200845303e412580e0822b08a408a824502e1408e217865f0cda408c2274fad846e07547d64c6d8a3631b2617c531185e19ca587cb4109622c3a13ec12102b509c613e82710b0533ae06180c119d540d681a861a884f0f742134f659eca106281dc4bd1c5540e611d8f64a06f0f4c6104d79847a40ca20dc6910c421a3c32980f708363516040826a995b35146bc8caca06b182c819c1dd046107f60f081fca063034c33f46098c123972817c35d080a0e2a816c5130a0e084a815c55d03ba13ea814ce570aba077427d863107963822813c1e1047a07f2812c4ab0cb619bc5eb90239e3604a40b681aaa003144c10b4f9b8de61182250c4ab09413c6e2558f9a804b157c0124f059e0a3c6a635c4c318d533a62558ce8973f12fc5cf4a0387b6280a71ac55720010cc628f8e34865f0cc42be832e9e33146c78c502187a216da054ce310151407e200842896e7134c5b9501d860a0f0280dc3ff16b1093e128824f00d93e3e7c78fd4a0330fac3395017808e013419a5015809201341e3501397060cb2680c0631a013dce28a8b9c9e8f3dcc7a349c5847e271263ac05d18e9318e06180bd18c5260e4c180008f3708fc3cd501181da0972807c4d103013f5e7eb8acaa01b0c34000500b887a3632786c5451e193c560d881b303a206026b4c23f1ad228f26cac16f0321280e1f88b7893eb3c5450183d113e9128e0b78fd31b2a128a607cc0f0bbd40260ee8ffca00f0e64113500585920cda801c133147940062ae855915610d66162835906fd3ffe25a84af15213f962768e4c9b9f3fdc5184db9847e373a6c6c4b91fc90e6e6dc839b1b192f9e25a834507aa2f9a7f5c04d1fd53fde2b08ff69ffb08fc1184ffb8bbe303c0004ff980ba075a7fbc0631ad70d746b54235846a0f1222ec45d06153fd603581d69fe705bc1174ff180ce075a7f7c45d01dd3fb60748e0096bb006c5ae4feb854200827f4c30f08760a842304fe79f92071c74a4fe58016007c7774fe383aa06ca7f0c5a903aa06ac7efca41052128a6514896686130b7c00042ad855a0c222fbc5f703d90ede3058681076e08c262fc51f18bd3f767e18b9d1fb7070c0ac4fc9838e136219fc33f05cd26d67e489b49fb314c45d04fd7956608f453d4fd5847e09a26e7cf7517ba28f2650cca11b9e0bb46e84fbd9efa0f1a77cced7061936a64908947068a24b22a1c54300c6145a541cfbd150536461ea8ef89b0f36a463f8d911b0d3f4e0978a3c9453274c0b78a289f932d140b78ab29a0315146804ebf8a323afa031c1e51fa5018601c806300c1361628c8d849b533f246d44fd383ce00827e8c1c502b13f3e11384c89f9b03d47e5c3d51f952a0e541824314953f2e1a2841c93c7278c4f24633895a18ca7e4c16502be32227e3c54506c2079c28b4fc58c4e0a4a7e1c54504253f060ee8d489f7f08fc11747a9847a1ea26d4cda91b223262151c1e905453ef6120823f147d3eee04780910a2d360e51e823f1b053ee60ee81db146d352e6a5858c9c6705347194fb789be06aa59dc947029a2cea030c06104ba0832709c36306150c0e7098a69060638627adc2bd1e2d36866bf81ec9b3b04dc7ad449f9b1a368424f8d9c894310bc250425f8372097a7dac24104cd3ec615f8fb09f670fec37a45f18be2064a710ce210b153ec615e8ad49f5f0aec10a4fad8b520a42600c5191ec230045394e779f1639da7d5c0991c8d3d5e7ab844e8657) (q (ReplayFast.packedGroup 6 0x165c72490cb81d2405a864c4b1218f12b44584a479cb622d23d9c7b3148d2e6e0698b9aa18b0d74202853d16f6430e767838aa1831424281850f0a2a17225f7c40b17dd275661289d49a6f34dc1e350bf8126037a85ec2430ce53c262588f0888d714bc2354f1381ea29921b1c3d31e250c1e18383629b2b12bc6ca4bcb8b522f2a4a0c41112810a2625d82889adb01e46b641b583aa06d2114c219045138f625e8e3c96f70f745bd50678a7a419a1dbc55d076d0eb628c83ac9fc312f47f04fe3897a3c527c9c4ab1f25152e28f854a9f4b156c7d24eef89723bba7cac4af1f2935ae2b08d6a9c7b08dc7f14c8b895638f2319c3cf0c6511060f28440834712ec645417d82fa068a85dc02f05420c9c16a4be581d22f9213dc26f04f6160a739ce731bc542e60e1815ca16f1ddc07a886297570f5415f8baa94cb3f54532858c9b132ebc79e4a2b8d0e182c11841fd8a6607f24f2c4cd0d6d05a60a6816889df3cf42a484ef1b11274651589e50d4a08fc4e850b587c6171a859c439173d3c261eb8f089cc3148c7304e1d8aa61c326c6c4bd1a9d1b4e28d842d096238743694a0f8a4a283a6bdc5a707c610a26a3c9651e79332e11b85a91b1930fe61f8ca298db35ec6a380c1195d0cd61ef84bf060e0b0c19a4b538126038a235c433098e11aa56cc51b0a3a2b620c2c37d18d900ce0198b52809f013c0c28ccaa16334e415450af8c361782054c03306fa02a2108c53904361adc1268489042208340f28fd0a15b0df405550ab8422084c0e182f69a67358469980c1191142a62968f3ca14f04d46db50a58aba07843404dd3880a0f7c66c40d783d63ff404280d688271a942098dbc81af03547fe80d702e536de28f86370ace197c2fe84f7089d2e8611f8f8d0b1a1a943488413174130be11f86990d492e863108fd48d6330bc35486b11cae182c3108db71d751a661f4841316f2034c81a460f8a6209040ed851f0aae18c42b386991c8e180430d860f07d62e846dbcfd51b8e3ff26d2cdd31b4a057c6db50a1813a216284eca3d03e602744234da183ba368282cd05909561dda82cc75d026a12243ba8bd70cc617f451e87649eb712ac7ad4fa38a4631ac7fb4e8f849e33145b94e0d88e63d5a26bc4d70b25381e2958e8e9c070cec8504d3781b6037c07583c098db00cc70682d6809f013c0c28d2d031a34da5f6c33707be03bc19746a18d42165a5a1c4b1095a2d0a5e5c237097a4142599d059184d2cbe0158054964f0f745b688bf0722230428c83e5111212b41e58bec964714f47d14b218902131414e4a7b950629ea58ac135214a07ca2f8c5f1089d2b8e076860694c707747474a178976169c7014a0f8b4e2f2a4ccc4b109562bfa49dc4ab18d90b2e16582e08e9313bc7034451928211442958b230c0e250449d89410a562c8c5078a17095214b44a08a6308a209543a486dd1666149c25989990b3a419c5ba84e4941f250450789410a562c8c8298a1789062c824a0c45116661762228c52b0a5213b42748b27165e42745958a17128204d40f685f90cbe114458a848b15c542966928450a13b14a42958483165d2cce84e85290a562cbc59984830a52285c5958529128212ac27681351f252c5615e838d1629428e19b833321430a84077509d8a56133444e5097881a2e8a037c01d00dd418e04e881a9faf0be423b8b829a87350c68880bf195536360ea828c9a5f0d5c294837f05662fda0f1c4c108c1047608e8f6281af078c06b4cd382de412a666c5130a0e083a3d1c0bb015634a23d0c3271eb91e6e3cd87a10482090c3d14cc7807601b400c82e685ef04840ac429f853e0bda61bc1e719a511fe23d847f0a2d1926663807b186d1726093818089971924265415382a6172431746798b223f22324c6490cf10bde17b817a953f156454f4a7f896612c44c74a7386aa418a523ca73158a08f455647b38f66291c1218a7e8f67090411f8a388f530e241c185168f431e6c3d487b28f371e6c3d04cc995063f5a0c4cdfb14e506166648189030a3332664ccc9030e34ba3e0d08d0f81347e0318b9c9a331d7c3ff809d0fe533162ce8c78953f156c2ae8a9e97eb2fd468c42d985b2347c18c8cc685b30c7418a8cc48247007c0918d8d05b1423e0ea9097213a423c5ab80cf212e2d9a84ed09700fe2dda5e2c07b1789425e84e852103aa425c113509f86163df4187806901b60f0a6fac5211be902be01980aea13b01ec606509b9b1e1d8484cc1350eb9425e03d8077178a033c60650958a42087c5b350939836305c0d85091844e2e72847c521044e2d9a3cec7751122027441043bf81d60efc06e479b8f361e72846cd09104d4226844875c946f08fc1208a36a1170f4c3f250898fd203d43ef50878a5e3882842c40f046a01b280bc09301b524660ac821691c32384464891892ff12c44bf4f8f8016007c16b46d587a21b52082c05b1906041239ac4bf0e6938fe6fd8e3f1bed1b6636c83d707a61b5425286de8e6b0f9416490168e33156c2ae87188e673e3c39a83cd0e653e3e1e883d50e9136ae0ee8cc2846b158402f805b009a012411a4c918312061c67e4c7d849a2cb263dc51b1b5530fe6b780c11a7930f60ee8f8e987730f463d8c3b030a30fa63dc187031231f261ecc3d18f606346484d39803e00740f446f387ca0b243798b9e99d7) (ReplayFast.packedGroup 6 0x15fc23884e481b30d740aa857b0ade16041708cd908822de40668399073a0e7c5d183c1046e05f419c82a705ba00ec0699015039206840ce8b7501b2008401b82b308da1a2c0ec8479109a207c459854f0d0e1a3434286910c1618ac6fe8621206621c442f823f05e6291c1358415166d11e625588230fda04d486a8e8b168a2abc8578ac685c3154c3d242af82aa0d742c08b7917460f042bd856f01d2405c17c868a82fb15141ae85810af615dc20290750bb6165c866825507820cf415780db1746006c5a58479091e110a0aac2370b0215dc0aa84050e2a176a0aac005046e0554170817d0a6308f4521417d8b0215dc29880f102fa0e1e1f8842882fb00140be888d000a0b84298817d112e08dc0aa80f50eda20c41cf84cb112905f62988387046e00140aa8565075605f481e839f03ba230441f8c21185a37ec6e38a2a82fb14c41c382e1046e00140aa858101ee07741d5883501f60fa45bc80d31af2183471d860303de3f6405e817c8a6308dc0028155070e0b842b2835d07561604134861b0c3e182c329903301a6280c1e183e9083222b407d8834870f203c11b800502aa0e1c2658826870f0e1c1cf8824870f0e1c1cb8824870f08dc084800501560b8411b815504b208f43b0821d070d132e29882430b021a942a483e90d0e2de4305903085c308dc002815506ba160417082371056132c1cb868289970014265823702aa09640848867046e090c055821d070e1d9a34fcac509562b22265c39f09961a0e11b8864899708dc00281550b020d74170c82b0a5a1524343868510ce182c6fe82430cfe2e6c339415582aa21020fdc55319e905562b281fb10220b841cf815510510b860558197176e0b8223ec0f510950b86084825919ea342c81e879b01ea28da0fdc259072e0e6411081fb136e28cc51f822b832e30820fdc8110156076c0cb8ced1a1607ec12089d51565065e423809d0ec9055642a884b10a603dc71440fb847a0784358870481230d74584840520ea36ec86640058722001434f8581071e0d742bd85770456024420290cd16962e8a048c23704561ee4030856f0af616040028307032e15141ae90150f9a0244165802100c6347c109809702aa383a048c7cd0f7216041158393012208dc34180fb0fa9054623f821281f703ec04c846307560e141708b79195a02c4074820d14be11f46368587099605423eac005046e08ac3dc80610aee1604183869f06ba40542bf838d1746101c5ba87cf0352014484284e5038e347a3e7cb930bea08323e6c38f0122124a3dcc3930f4b08dc11342e185c212ac41187d30f4e2f0c3ea42e18f261f343e78bc30f4908ae11b821f046e15dc3dc8259012208ac1708a5f81760e340848c3e85c31ecc255882305c222fc3f6906110a108ae002839304550b865418b448457160411b85770f722dec12c879b0456297c07dc10901f6280a115c35d05c20e34193810904552dee12c835d20b6044c1c981091a521e6c52fcd6f00ee328a3dcc4051d8a1c5629e85970d5703a435043879a1635bc05e8d3c845709643cd8d6f00e233720cbc54506ba07940908212800b02441ae8581071e0e1c04c837f0e2a02441c8838f1d4202442c0838f06ba0e1c04c837f05420b54002822b2176065c0d490c3053f0d7480a8403080e2dd20cbc58106ba0e1c04c837f0aee0a842bf81971efa0d7404c837f07160a7c2724387870e0e147678b7a870f160418d90c50722221c1c3839306ba2e8c355837f166601bc7be46ab8b0202441c7835d0d561c5681f8d368d570c6c8628391110e0e1c1ae86a317450e1e40b884503ba2f0c612852d14bd02461c982370636024416485810722431416282cf06ba40542bd838d06fa0e1c1f486ab1112221c3528857047e090438a8dce8d570fa416484391d261eec3df87bd0d561ee2749c2371b5b04241138d28870f2dec04882c906ba430c11b838d021202441be82c907220c6c2a282211a521daa048c35d0b020dfc1c98dad0a0e0e1c0484dad8b020e3c1c8835d06fe0e341c990151d2610e46148403080e36b2749c57b0ade31847dd4dad846e15ec2b78513087a10e422c8dad044e42aa6eacc7100f635da6d6c23704420424749815b16ea361c8448cbf9ace01e463847b5a16e22a218dc581219232fc1c88313218a0d7480a82370af60c6c1c6837f06b20e4c16784570212375411087b504b2042422f8483211234a43cd8ca31b2e05940b08dc30c9a36b26eacff7044e01823dac259044235bc694879a863716048648cbf07220c4c1c790c506ba2ccc1c6839306fa01bc767831b06ba3df45d1431b846e088412c810909062e0c18d909f207a2a0c6518dd7187e375417687b4a13f09646388d731ade35c454182ed15ed0c6e53a85490d0e1a3c72b8653046e042404c831b213e20747dc81eea13f12b411b90b68123318404880a6863715946388d731ae20c6c176841d10dd32fe864848d197e434c86484ad046e16042bd857f213e120c86b90d921b604a422c90d4a1b71184283854f18521a141f484051bfa218c72d88bea1b312b44284dbb9b760f0286bc4ad1179427e65f831306ba16047188d370542427a06bc23f01ae178286ac6411a9207640ee8d6b105132fe24790c883e332fc0f850d3895a208a868c23f0d49433e17c838aa19b0d7420285db0a7a))) (q (q (ReplayFast.packedGroup 6 0x18c7fb847f012e0caa19cc2a7046e2f0c4094335854e08dc42e42af97422042153c58106ba00ec1e183e9054e106c2c642a78b020d7401d83c307d24344425403b800a034c01d83e907da0a9c1578f8d046e160419a881d1096217472d879720110cd6294835d07aa0cd442b800f06fe3a9c159885f17ee218a19ac3d3066a204440c8f1307261d8219ac3d50a520d746178abb108a0dfc75382b3109a2fdc42842af854e15ec2b7835d0076101c80b851708560fb411b817d000a16041578f29115a0f4c44b837f1d4e0acc75488b4855f08dc0be8855054e0014154c55d1e890a9e06b823702fa230401d83e901a6035c11b8005054e0e4c4298865104a40d479c88aa854f155c62f90830c621a5c3548e9710a6219411f8fe51ff900ee06980d7046e05f4002803b071e0e7415390831182183c0be88c10aae274c1548a0a854f00ec1ce838f046e042406980d702fa0014153903d044e02ac3d187c119e90a9e2ab858d1f1a1a1c55d800f17420bcc1578a0480770cd41ae858107820e2c15383390076034c11b817d000a40542bd856f185211d4236854303b2018c341854f0d0e395c34581ef01321a547c6869905e6003c1658ece8d332aec83c82cb10891a5611b817d10aa026411b817d000a0d742c090150aba3d147948fa3059622d4829908b12911a2e305882705f6272c7fe89de8d0708dc0be80d301ae001434188250c1e2302341c0d7046e3a24841460f8aae147c34b8e9710ca402442941518af615bc0a84543854e0ce47eb84752196083219ac35d07160be411b817d0b02034c06b8c2909060cd44128543143a26e426589ca8a8708dc0be8827000a08dc17d4335846e05f471a80d7000a147c19a85431165176e34c860e8a87150c23c8c008a872a9455f82f3166d0cd60be8e35066a22ac2a18aa915861a5453645439f7216047c68529184a02642a18abb1a5e2a9a2a1c2f30996291219ac17d0756160419a847910a620f443288c10d3203ea23cc4790a5a1524343860b0a8621546bc88668a8719fc798884088f320a441f82f310550cd634b85b71d2e3af42a78335147e29ec819433590a619fc6bc8aca863708f411842fb90222e84409417d8b0215dc20285db0a7a05f206bc2370b0215dc29b80d7080a176c0bec59702fa1aaa154c2af0c361d84413881d0552204a157c51d0ba218c2154c23f1c9d0556007823f1575035e11b800501ad036628990aa81af0e5c1cf8109072202ac2a98581092214dc1ae857b0ade12342448c291a520fa42038791053e309c17e80d901ae208c3cc8e750f29036600787af0f561eb47ad87b081af035c3e487c51cea1f1a06bc7910552035c06c815485531e0c3c087870f0a422c7ad429fa02e38e406d420583ba04d47c94155912639d444840d99c6a03640aa83d3115239d445341558a3e159c31085e100fa3f5206cc8511cea213a06bc8971c6a22b41e990a7091a22d2007c85907a62172002c005092203641f4815502fa0c6c11b800f000a123c06b8581060e0364203840307d205540be835d202a08dc2bb857f040a12ac4e88479117e0a7435284c5047e139438e8b74840b123c1f485770afe081426284e503420bec5f64205853a22d206bc0050073123c0484013855211d2007c857111200e44434005801e004c002839f012322f425588b2800b160404880d9080e100c1f8815502fa1514002835d202a0ea47128b751c4a08dc2c08307202a15ec2b7857f0aa61224855820500c50246007801301b20fc4002831b110e0e7c05582370212154c69487bb09561eda007c00f002601862a3849280734344422400f8026160406c83e902aa05f42a2831b075608dc2bd85770072003c28980610d4a08ec237821680c31a7c45a84ab1046035c0ee8ab08073215c01c90d1012212ac5884039909a12ac548400f81b20e141f481550a8a16042bb857f001e0a7459084c500720a7c272400f8b020c1c11b80d9080e100c0aa817d06ba40542bd856f0afe21e400780610a862dd4102c7cf00a206a401a833680c316040aa857b1ad603641c2840708060d7480a82051b5e1344036401381b20e142c083f107d205540be854506360d7480a82370af615bc246806100260abc19a868318d210e41028fa316421cc2341c47f0d0622b420d854e8d071a9414e823f10a2131c427447f90ce3d0443143358ade15ec2c08237063605540be80d900260abc1f8835d202a1cb47d184391156219442988bd1172230429784c701ee3882157c88710ae0abc422401382aa0d742c0857b003e004c00e800d087634dc7f583351ad50abe1f482af08722c342a486851bfa396c44442af86ba3f1c7be8d3680c3001406c83f1091a0ea42c0840702aa05f42a2831b06ba405411b857b0ade01841578513202e079c6138335054202bc7d180d101e2221c42b884514ca222219ac51301b20fa40aa817d06360d742c09015046e15ec2b785770afe118409481a7027a018c19a847f13b2271c50090d113fd11fe7378886855f31a485540d981b20d742c081551746151417c84831851036606c815506ba16041e08ba3055e3f5c10640d79046153c34386911cae182c31081ef03da214406b813512a111e6255869f158e2a04830891a85e730e480442e18af615bc23f821681b305541ae858105c2036466c8ba30aee) (ReplayFast.packedGroup 6 0x176c117843903c508be45886070dea08ec1f4822f09360ef2088c54f0d0e14640c1852b1b0a1a0408885af096d176e00285810afe20e437088af1106078c288843b087a404c19b909700a2037419580208a8721c40f188750872361443944cb832e025c1c980b5000a222c29884cb112d14c61f590d08997065c002803b012e0e4c782817d1062151423fc0f708f3153c34786530aee36f4223d0390831066e3298f64832f025c1c9803b111a00ec04b8393000a3c1405a81dd0aba22641a5854f1e8a1a1c31c87091a920acc094844b114a078c45484391b0a229a04bc0970132151c11b803b1b59025e3688097016a07742ae817d013200142c0856f0ede1d8c1e681970ee6066c3b681df0f3a10e42a786871a9218e409487090566078a0efc34b1b0a1dda0cdc6b506aa0dfc1ac8ea7059e1dac0318c690eea3ba43bb4197a132352204bc03b0ee21b7405a855d02fa026400282370b0215bc41a888d0dbe22641aa837f012e065c45282cf06b20b24031887f18d20f440de8ee7095a22a20cbc03b016a07748378d48812f16041aa837f05661b7c36e857714ca22b46de823b18f237c406e84cd114e3974343865b012e229467488a8812f16041aa837f0af60b3c1ac80631c92025c5bf40b58076212c002803b20f608dc42080b5072605f42bb876501ea21244148545032e106430486510cae213c75e86210b1a393c42a823b099a37c20cbc3e907d621542cb823b1b7902d64088847000a212401d884b016a210c247884d1f4a12ac42840b5908e0014424834b0076212c04f809b02fa065c05d858120f615fc2a786870c720db41b182b305720ad44268483108a213c4288d8503be07ac2d785ad0bca171405a83370306066c0d281711a5905f6223817d000a00ec83d884910222c142ad834b0c823d84159844b048a04a4426842b03c5111e11b817d1082001401d907b03ea15dc425884707261d946fd80f50d1e2dc471486530476215420c853d18f2111a236c4331315111e1f486a082fb00ec002823702fa3cfc2ae852d08da216c409834b0c823d8412285490252111c215868710be18e45e481e288db08dc0be88590b0208dc01d817d000a0d5443180990a5a3cfc2ae8f3d095612b442c885f174e215a0bec23d1bf62dc4348862102f9106e2fe86911bf5104e246877320b21d821f6c25d03723aca1b8d08d112d0ce62488842866b0e34055432b8a26335201dc399007503ce02e806301e50bee01a845f0d3908ae30c80d78a62035c43342219c6202ba079c5451d02347a06bc243105500ee0028397072a0e3401d80d7044208ac294854901e61a443b2862114ca0bce03e85e0845722840a88895054e214a079c0f320fa08ac42342219036209440c8811102a14a453290d10a9203c41f486870c721c2415c8d7b102d03ee134861b0c3a395c75e8b7c81af00ec1c68397000a16042bb80d71036209c41288190a7a0fec2cb80fb0c8a14ac37a882081f703ec11d82fa81af0e5c01d838d000a16042bb8221112e211c44a853d07f6165c11d82f301ae152417dc6910c4209a4078842881af14ac06b42f38ea214ac37a88908443104411088a10ede212422890630ea108861e782210456214a110c2a704420542153ce1b0e7908861e78c211a1214f41fd8597047603ec348862104d205f603e826681f7397406bc6f50f3900ee1c68397000a08dc42d885910ca204c3b383cf1e05001611b80d702fa00141c6803b01f6219c432884110261d9c0ee90a11ee103ee1cc8004807700141cc838d1406034c11b817d0076088407d82a7032e02741798896844300ec00283991406034c11b817d01f60884153c827102203ce0798a64844308dc0be80051406034c01d8581071a0e541f8857b0442359442a42218b1a3dc4179868709f207640ed8847108618e41b88829057a15146b58c45109903ee3bd876105e61d9201dc0d70b0200141c68399072a280c1f8823702fa0d74460803b0a8a2e8c614822701f50546832877881f702ac0a88b531a521de201dc0ab04b2088454187791a1634f405f8ca2800b08dc06b80050076151407d82a70aae0cac19a82fb174220a412084131ec10cd61538237000a035c01d854501f62104265882a86570a9c11b800501ae00ec2a280fb1096132c41a42a7846e05f4456823702fa219c11b83ab000a035c0be803b0a4e151407d82a70a622152153c82710ce215441f855d03ba3d843a8847916e2371c61640fb82fa23044558581104a21941d580fb10a6176c41e403b81ae08dc0be800500760a9c460817d115a215444b855d07a63b72153c03b0b02035c11b817d000a0a9c1c9838f0a320d74456882710aa219c3bd88790aba364444488bf1aca02641bf8ea705663ab445a42a782fa230201dc03b01ae08dc153832b10c903ee429882501f620f2195c32b0b02035c002857b0ade214c1ae83c307d2413c613901507560e4c19a86e51e660c1c455823f05fa20943bc88bd03ba03ec7c88e75107a026445c82cb08821af40318096866b155c4558f390b310cae2c0835d078608dc00280d707d2317c2ab908310ca22ac07b8598854f08dc00282a70656003c7c6432b854e08dc4208335054e16041ae803b184e08dc0be8005067202641bf838f05423e3479586d1059616041ae83c307d240542bd84cb1056)) (q (ReplayFast.packedGroup 6 0x4d44b442a78b3a13920d3c3d710d5065e44a83d7110d05ce648864881f70f6c1f983c4818f0ccc020832c812f025c58384b51351025e25984b1131902464d889a9095e2d0201dc1351e9e3a1a01cc06f0d7d00162c0856f000a00ec04b80fb032e112c0638f491156214c2ae81dd007222540b98091034e03d41c98778834f026475d8e570c3617ec32988ab1e9215dc61e8269118208ec29e8f64812302441c9877901ea0e3c43b835506fe1b9437388531d4e0d641678887056a3f2c41e8657047a188472741739156147c33a865302e622cc1c788771c8e02641c98ea70ef23f3444341738a3e16dc32388b91f5610b41aa8b8106fd00e6063809710a6157401d80051e92065c01c81731166429c3f741738072031c04b88530aba00ec0028f49032e05cc09486c282e7031c04b8173110e0d9c1538151000a228401d88ab117a18cc1ce887682e7065c28f80c7012e00ec429855d000a3d2401c85b70c7605ca01cc0c7012e0014450834b032e214c0ee855d01f622e428f85810af615bc2bb80390252069c51e85f3117a10cc25684fb110e14bc460906702f900e60638097007222cc179863f082605ce1538099012e031c07d88b9000a228437286e710a6112c0cb85810afe123c38482b303c61fbc19b805102e62dfc05a883c80730bcc31f8005018e025c450834b007622ac1b1803910ed0bce302861f0d5e031c04b8853089603ec45c87ef204e0bcc41e4413a1ae221a179c0c7012e00ec45585450896001445086e50dce214c2bb84471182419c179825304aa01b2179cc7916e61652153c0c7012e214c0cb82a70bf63aea153c097000a031c450863f0e7900e60638097007107ee29783eb1c9907be3b48dab108505ce11e834b03b6156c28f8533204e18043018e570c161a0430e8ef303de400c6fb8437086a10cc133809b02e616bc2f240c7873e07ec1538005007615dc1c88f050a6e112c0cb847d018e211c3b682f31cae3aec84e8135067312346c742f381ea186c0ef82f2818f065c2258391054e07ec23e8339018e104a05ac0b50655031e07a80451ef60274063447d8fba1d746d587e4867311f423f8cc303ba0ce223fc49110d511f6248876883f7112c153800500760e440cb8237073e07ea23cc48d113507ee445810901561dbc07a809d03f50a9e002803b032e22641c8884b111a0a9c1cf87708897001411b885b046e025c225886507222162225c097046e219411b819710820e7c66b82a6883b156c2ae89c8832f065c01d80051e8612441c8881510321474246881f1eb6208a170c48d103d025606f80dd012a007403482e70715066e28d8f16832f025c412417d8b0215fc85140eb81d6037207dc00501f6025c24488a081f7025c01d819b0916122404b823701f6065c17086d110a61b9c3bc8877072622541a5841d0c361aa4223817d1181111e2bb857f07d608fc2f08d530b1d107631c8363090622ca170c0f505c209a411d86070912214c7ea88c085e7211c7ea889685c30f3430f8653175a10641f486f5091223020cdc4891155065e04b8197091220920cbc097091220f404b87ef090622cc67588bc81f712244324097832e025c6b2803b1096001401d907b032e025c07d8c21108d03ee11b8841000a00ec0cb80970aee212483d80fb08fa0e4c3b240fb81f608ec1708c2503de149c29485fb03362152170c4ed03b61524414868f0a8a194c20c8bad07d2165c42a422f8a56284a0cbc005103600ec40e8811046e204c7a18531104e14f40cb822f0ec1065e6958097000a206c31c873d072620620bec6f50c0e419c206825300d903de0728c78816b037c04a801d01ed025e04b8005103600ec04b817d0a8a00147a18237016a204c40e853108fe209a0bec09702fa203a07bc545217e037403480eb174603a417082e6812f05f404c8005046e16042b7809701ee065c1aa837f071e0d6416786cf0e4620ac15ac35500c61d0c6348b7f0656037403480eb05ce2e8a0cbc237012e216411b8005012e216c1a580f7016a07740cb81290a9e1a1c31c87090566078c21c88631b0a21820cbcfc1016903de04b80b5046e217c3ef81351f81025e04b839d01ee14f4002803b012e0e3c78282b5032e1dc215ac88d0eda08be07a847883bf193c30d80f5088e393a0cbc0f7012e02d40ee800506ce0f4c04e839d0ede1d740ef879d1a560d2c0ee855d0a32395c305854d0c6228f409a8487045d03de05a803b01ee22b4088ca650b1a1a4431082f281ef153c05a8005007603dc29883cd03ba1a1c34786911cae194c3108a3d0222351420e4111807608dc81e8393112e044450c40f79132027e07b88a2812f02d40ee8005032e132c04b809f01ef03dc532409f90f2228c1a5809f116a04461a5854f1a921a1c09486390e120acc0f18439117e361445d409f8b760d8a04bc4cb000a00ec04c809707263c1405a81dd0aba05f404f883310da153c6a48f450d0e04a432d8111056a0ef644d81350fcd0ad6002889f000a227436d853d0da215ec2b78d85095a0d2443e9067056a0b0c16682e700c6425c28b80dd06562dfa15ac0050b0215fc0f18db50659044644f87550906226a04fc4cb0da2027c04d80050076026404b83931e0a02d40ee855d02fa0d2c2a78d491e8a1a1c094860b0c72153438482b30896150c15a82b90222) (ReplayFast.packedGroup 6 0x147c8144b0b8ab22dba57cc519209d17c625985f095d70f4c79e4ae5846e3f8249dc55912751d262b187488247002c091444d8a3e3bf2218c55d0d850ade15b843108992b6e3da84ab0ee7217c3b980f511492b6641a80f50ec52b4e629881c8daf153c3438e570cb6156421786d719d1191e442864711251f1625e8a0e81631eec185806901621f122e6c5150b9a3d62568c2b319d10da628c842f17ee0da427d4acd800238bc701838a959738d47a24ac9879a226a562c831079e20ca561c89f07a22212179c5730aee06aa0cfc4c705e5015e0cf8056956302642c748a791220f4c453487f879a21fa42ec85d11212aa640c83d7102d2a9e44983d7110906b620681ac94df14b42958a6e929308dc25e894903692a962ae8559121d2a0e3f184ad0fd9281641784ad107527e67c08a0507ae27e253dc89707ae222253cc85907ae215a536ceff10610d8e1b187e294cf223c1eb888087ef03f41fb4a5f9e6e2c92523c82f07aa20d2522cf5f1151290e2ab855914f1277e41883d7105d26be4d787e49263277c845893093730f6c4dc4a37849e3f224dcc507137128ce26183588b9b0fd42e64a2b98563dda2e6d0cb0b991ee63298fca880f0e4c11143c186aa0f741e083c70f72101c80b4a1d91360f444404a0389e23622324c0ab0c9127f61278b2c89e313c41b649df87a61fa2456c3d3115927564a481aa93a337ec3488621139738a403e8fb4938f14b40ed809d184926e628883f51b76183a4d3cc1b134d17462e88818936f10141ee8c2884a7094c26a8fa0936313046a749af87ae1f8a4d3c159036e06aa4bfc12f1a9519de29589ae84db09b433b43f787ee10a24afc7b7000125463fd84b510d1252677581ae91f7018c3a148d1836e0822437c5131fb9218629f82550802165a42ec3d71105210625682ff1de11f5625884ab1615034e0698c088f9f0f6c2c147818aba1e023e6c0a119fd1f267b982f68f8f0d541c547c5884e0cec3ddc35707ba2cca3dcc5250ac20d5c28b47b7983a303a3d8c00503610fce0d583f3035d1ebe8478ff08f57150c44546958d2a21c23d2c529079a0fac4fe479b84760c223cccc9506861ada3cbc3cf11351e560f382128f2328f45ee85e08f0f0f541e98af88f07155c73547818ab22aaa3b8c24b00d91c1603185168d171c1443641a78d16069c566476783b63da23a8c5ff1eed1cfe43b86cf8d9e21c4421881520c21f82398d019175a08ec0788fac8d9f008c43c46738956408a118c2431bfa3a5c33983e90462034c213403980723df234fc12702fd176e2598e8c8047008c1c8887710e2194434f85db10e2008c367881520ae1fea367cbcb10d9176e367869f049a176a367c7310d9e21c430c882d0ff621bc40a83cd134d1cc634f80230a4a40ec1e58619215220b2396c1db1c0d1a7e43b859d0046157c438873f09521cb4398869e8e5b157c2ce84b109521cb4434473f8e7e21c232bc3ff0cad1cfe40a90530fc11cc611c83588e5b00141ac47238a7a2da238ec16f1e351c5632c86171e351c161e888688dcb21bc1ea88688dbf1014304440b881601b218ec6df062b0c7418b831519bd0c766ee831d19c51b7e6728de70632377a26bc53d0816135a36ecfed18f2380236bc2b30da3382412241df8c62077a367c38d0045176e303849288fb419c23e44358bb610d2079c5db01e51b1e2ed8be488fb176c23e46c58bb6347a35fc5db16fd1af62ed9046828f176c0a3424f8bb6093a358c5db16e51abe2ed8fea80c7176c03146ab8bb61cfa34cc5db16e9199e2ed8b5e8bab176c2ea41d38bb6074a036c5db00d900862ed802086cb131414fc23b164507be333898a81d337cc1c5402383de008c29a85210abe0a7c1ef835d080a311c37a80e921860f2214fc69903dd03a607480db06ca0a7a34ec3f51eb2384c1e2402383de008c1ef8699880a1a62011c86b03de1a2c34e8871080a1bd401146a59d9e0f22011c61915b21a542db8ebd00462b6430d8f1715e5008e72e8ad100462b9234fc4b312fd1a760f783f507b61a6637a86088d2b12c42558ad28d170f5c43440c981920f12341c4c31c55149e2028c9489d7130c5e8402387ae0afc29384e909d62fc401146479e122e420f7c86b0c8e21b440a839f03dd195e2ed84a5097616742008b7516e613921b7ce871a4a1aca0f8c3cf069602740f8836e8c8f191c4354651895621d20dfc181209206fc2ca464790e2191c1e7886c8c8f21d425586191e8a21da225c2ff089519162958f3c8c3f0b3c6e0837e8c3b015c362802b06fd186e56d8fb115d518662ac88748c1f0fd45f046098a7a30a2302c4bb1c21176e76485da8c0712ec1ac45e5813a1d422edc6d1071e0e541ce86dd0dca362c36b83d318421b1a05ec0c1017a2d322ddcd03189e058467e45af85da36022c7c3dd17510fc61f88c288a87156c8104531898606ca293c4b11755147603b8079197513862d384e4899712b47a244b78a5614b447d449b837e4302243d00f092511fe12a8cc488fb3a3c1278b22889733a4223cbc1094110de83f88a480eb23444af407380e633940408cda80e701cc03a8dc8886b3c3468040af89c202bc230441386522a8a1f9c02d02890d8e1ea87e8819b0334856422b867a0c2a06bc22b01ae21521acc52514cd0bce6fd8dff1bb50ad678088f30262))))) (q (q (q (ReplayFast.packedGroup 6 0x152434886210d0e182c2ac8393010e3cf4255884d20be04a4320881e810f17440438436889302cc22483930732003c2ac87f9095e3d12224c0b307321124059852d0b16125443385490b9e173224ac3930a5a120c24a85490b9b1a343358efb08da1f7a24ac59d0a7a003c2628b230b2608ec1f486470ab214b42a48f3d0d0e12542a685cd16aa27722e6c6850bfe3bec2e68f768c8f14b44ed8ab9122a15240a687510d09162e224800502860f7c012852d0a921a146fe88670b9e035c2c545cf898e3bea224c0b307320a2400785590a5a3cf4255885e884f10cc263898a828702cc1cc8142876712b43d5434f897a355a1a6c34f016d050e29681430ab202cc05d82891dda3cf425688171bf61a142ff86871cae156429681db0c82348c013848310f6026c3f18883025610cc226814d069a02da144c3930165050e1d9852d028615647768edb1e79050e14488811bf61a1c72b85590a5a12ac5fb844902850a262ac84ad084e42a414483cb1e4e1b5c79744278ab2109a144c5591e4242a44fc8087051117360a687de8b6b12b454745098252417a24cc52d0a3238fc24c90a489371424824849b0b2916ce25689728a3b16042bf8f9a899732d43994427895a0f5c854441787aa22621b3c9971ec624e21b2c81707a2206a1a9c5cd0a2d066e1ab8fbd084d05c6159819a816702cc41d80b30a5a15240b886871cae0d4c4118ef3025e20221a9c0b30fd905c60598547044a0d94002852d0a921a3c32986871cae208c7798d230fda04a409a8099142a22c437984c1091e0d4c0b843658166218a14dc92b0a8624f2135c1351de502ce0598763053602cc13587db0fea203c2a786910c421a343cf81cb14ee04bc0b580c31a0909ae059826b037a203c05983650aca3c0c4184365816615647a283cb14da2b142d38561000a3982135c547044a09ac25e836484d70d9c14d81090a8e089405986d1000a120c2a786910c4209ac25e87db0b6618b42a786910c4209ac6b0816318e10d9e05981bc853f12ac41b41bd901e20dc0de87da853702cc41541bd885e12ac09a8416833f04a404c86f282d314b47798e5502be3dda059c0b3053e067c14d81bd0ec214b42a487d90d1a1e7c3f98815039601140b48ee2837b067c0de852d0a921a1c72b8d2309963d8c1c68d1885370d9c0cfc1bd0a8e089414d851d0fb214b42a4868d0cd63b8c219898b033e13142ec88268a3b14b42a4868d0cd61a1c72b8d230906132c1c6879d0866262c0cf84c50a3a17643e0451d9c0a176444b44cb9cae0e343ae8e050fc90a6e29685490d0e395c40984b905360d9600283528537348c134ccd721421eb20dec52d0a921a44310868d0cd61a1c1b28367099606f45698a7704d238a42418963047625a4219829b131506f6084852d0a921a4431086871cae151c1128ef3090606f4135816518e1132e2a3851921120ea43ec8e570ab23bcc691812901321bcc3f087e90fc62f9c3eb43678a5a15243438e570fbe204c7b187f886cb042425c85230a5a152434886210d1e194c2a3822506ca04a4265864115a631c424183a90c5a00146b083671d4e14740b1826a8a3b23ac3bf88e31f9a2392265c365025214b42a486871cae3bcc40943658a8e0ea42418109097214b42a486910c42151c11284cb0a3a0d94569800504d616ce2d98d5a86cb042429685490d2218843438e570a8e089477981bd000a16d20dec52d0a921a3433581bd0866067c0a6898b207a0d9451545b584d616ce0e4815f0356047c6b0451d8212151c11290890a5a147463844cb902614b42a486871cae348c04c86f307673cb42ac84cb10ad0a7e24780b284cf072426f829f04cd070e0ae8f5703862c8a1b3cbbf06f6160c27185b4816714b42a382250a921a1c72b83b301660d9c6c78d23103d0d9e40f852d0a921a1c72b8ef30d2218842a3838d02121dcc1c7826b1c522dc4638849304760594303894c85131e1c58b40b3876614b42a486870cb6151c1128ec3016602842a3852d0a921a1c32d8ec319d20acc2d98367095619bc2ac8225051242a21b3c22502122b4c6ea40b38a5a1524343865b19d212ac72b855906ce0e3422480b302122b4c0028bbf1682180c2718cbe8b6b01e46b34289897a169c1e58aa90512181417e84a10992131427281a1211e160a2d9c135018b03143f240878a5a1524343865b1d8633a433784ab0c16395c2ac8ed11dea031404343b38a5a1524343865b10be3b0c40981350fbd0ec62ac8f4486d32324470813112ad0d4e2648a0e8537131459141f99b8e07fa0fbc647116105c643a877711523f3444241439e4e42a2062c4ab1bf61a142ac852d03b60da476840b386aa14b42a4868f0b9e1a1c72b865b0ab21464255842f19d23b0c85482b308920f2c1c6837f15a604247a180991b7a0eac3b08029018a02cc0fc81f71a661a040a1829b06a6358c08785b2810f00a421785591a4604b4122829b010e16d42d98bcd06a60ec41d98b61063605c25a0c4ab0ab21464599cf270c61102e206840a965b12d41eb82b914050dae1b58d8493d327a440a4449a1520f2c2244ad99ffe25e243fc87f10f91b4656c882a8893190415984490da12c965928b4a87ef0f6c1fb47498a3e40aa091c4e70e91045e08b81228b9b14242e64b258a7a2fba183c3df060d21862cf88609643) (q (ReplayFast.packedGroup 6 0xe3417a80270a4623ac47188e5068a06d42d48bcb11d21e9447983550a7a049a17ac2f50fea0bd44858ac50ffa0f5456a90a892170bd4315cac90ff90bd656c82f513b60e3455c84b5095e296a17ac7d70fb60e3456c8483096e15243438ae11cae348c04c868f0ca61a3431583631e8a280c2ad855d0ab224f4159890b120a0d147e5807705e9242e2ae890a95c312d43f14ad9871a3c9c4b28a4797be3d12279c5490d0e395c7b18f6b148e13cc79e4ad58ab215744bc4ab98a9e396455c4ac9895a2022562c38d10052ae60978f63148e152a49ec58f12792ab65ef8f3c951f3e344134a7f81fa1ac251ac4c1036502c603780b092273e347a2855d1225105e75e85430d0e156420b863094571dec4138e5f112d28166eb8dd905de328a501c6190dca3d124fcc8190ffe3d8c41849db825e19024c3c7e3096a1f5a278c4f10c611d462d387509193119c46489850e12261c256899c93a326cc7a249cb9836361a4cbc5ab0ea1241e4838709121125ae25884b312d525ce25884b3119525a654784b512ed24a629485570b1a3cf434388d31e3212c446545b395b23ffc2d943c387b60f0a469c8d3096a24a24abd07910891f0e37c8f448f7b1f0c17f87bc927f157c722419183223e9c7ba47158e2a3b0a48ac16f18320ee45854057805a015a300c6310c02409a0dfcedf161d049e2af8127037d074625e81d109c923ee098833c83df10bc81281ee81b701a406d48c9930a12d4257870915fd191e56488a4893332843238498916f0d74724461b8dfa186a30ac51b0c2922b62ae8559155d052634481490b2920d607285969057318c6798c6f017e349a3efc669066d1f3e233852b10b9119e28c8f3d0a9208f655384671d7a08f23cbca7f0f2d0fb607683ec816b3f1c1c780b48f8322b444b47ad87ba0e3c36f43cf8ffe0f3c40047ab90ca03d44554797961212d44d5474f8a3641a22d7cc670e9e0bc42d7478795e62b5417f8ae0809f013c05f8c3a8eff12d4440473989b21392395cc710e5635c2158c515056116262ab85888dfb1dfc3c38b1a87670ecc44a46f98e721bf437c478785720af4583477f85760af457e46a5870a1a923a8c5610f9d1cae1768d72867b146c75a4307867a31c211ac30707be08d401046d78aba2ab236ac4b908c11b460268047063a1caa34ec52d15d5195e1fe83f903a50f1e1e3894e85d7195c17582ed05e237ba32bcded19620bbc6f5464785e20bbc6e642d985b22fd468b460f9892057c62545cf803a0b5a2e6c30d1f162d622e1ce9b0bdd16fe25c843d08c10bae65982eb196d162e2df8c17051914266cd82ef1b3d0cf619e8d7689eb019c08144a19f1a24e2223c4471d85126664d82eb1939112651a861105d6192a1b9ce7306e63714655442b897e0d62158c51305610f1e49682ff127d0ece1e788a086e739c41758ca486a301ac74a433d85e235c218dcfdb04250a8635f88fa853f195c65442898daa1b6a122c3d507a2226211ec3b310f507fe3fe83d1100107e642283d1109107de430853f07b60fd430780c9067a0c2c34e801d01b506f640d83cf1031067e3f383cf0fc905a632d866f19d23e2425041338f2e223a059c35703360a841e340a5990a3f2a013c0a5004e20ea052c0a5073202ca06bd0570fe902960b480d70266009c536802701660b240518129106a0f34407883315623412051c7350de62e7c05180a50d7d05a601381bc81af156406b8f45004e12bc3fa40d7804e203c0138133051205a4002854f0d0a20c406b8483107210cc414852b0e91035e1a5883307be120c0128839107e131c06b867a82d3009c2ac829f1e8904ce0138a470265050e0ee8ebe8267009c2ac8a051e89021e44983d31151009e0438027104614b42a486871cae03a64048f630fd9022e82b8808804f14b404381430a921a142ff86870c16208c320812903b6309401380e90266130c44988510aba08f418d8e2d011607e2099c1db0a5a30940cf864081d3021c458852d0a921a1c72b8823016f09ac3f6409b8aba42a2013c133010e050c29685490d0e395c41182890ac607dc2608d230c82009c09481db0d0a17fc05980bb1126022c04d8483113e1fb445b816902560534719848f06ba08ec05b88bf16460a5c29e840501d104ce0438289154e22140438133112507de04380b30a5a0e4c0fb41e189ea0dca0a1c08710c504ce29685490d0e18e404380b310463d8450182b9073a1862045c34b160a0914159842b08c1021e22480b301760e4c043839902661ffc401852d0a921a142ff86870ab22bac04587f6826714b42a486870c1615642578e99157642a2045c23d0115021e05981430892021c09985090176078400284bb073214b42a486910c421a1c305881d06a2212a0f0c52d0ab22bac2a486850bfe1a1c06b808b13a22152045c60b0a5a078418d849903fe022c1a585c28a13001425d852d0ab2120c01283cb07be3cf429685490d221884343860b0a12417c24c81290696190440d45099022213c424849583b63afa1a8c5090c810d360258047036104ce1c981330a5a152434886211396225a099c005072602ec241802507be14b42a486850bfe206444887e51116076c3208d85025604cc0a683510699021e22480b3092a0e6429685590726021c79b8f3c892b02cc1cc80b30286112425d80050a5a) (ReplayFast.packedGroup 6 0x151c0f1828e8093012402683c4851f0e54249425586e61b42114c3d705720e6a0f1c483014b029412a81e3071a0a3c1c987ad04523e1443f8f44845314642a784170212151c52287b51e8a089c5de40a5891e09541c9854f0d1e194c1c6828f0452215c0f180a50a7e09542a7859d110a12bc348862109520d5429187fd000a099c09381aa845312b43da88a91f9621d20f1c0a5051e078c12a85450a46151c1c9822701b1078e0528255071a12e4147854708c20b3c16283c10e86079403184cb0726089c0f1822887830e4c7e7439b8a320e6c343854909ce2eba1cdc63909e10b4e285846084ab0b4c80582550a8e0a3c11380a503c700142918fe303c6151406c425585a60014052900b07320fc41cd82550b3a00947f183e7008e1ac483a439b87323bb4565828f05a60e6c80583c087e3001426089a70526144c0f18fe28783001426089a7014a15147f181e30a26085c11d8a41199e308a0f1caa303c50e6e42b84ad10c50b4e169839b091e151c1d442d38972148c14783c1091e0b4c11ec5190a9e08f419143c184721d421cdc48f07320b4c7768f450aba15644284323953e3d12169c98512a2153c343862b0c7212bc5968884852b01ac73240d98a22142c06c428f891e013a13dc2cf058a0a8208fcc5b130502d600082730991013e241804f03aa013c0528295009e12e408f8523078208a41e584c904f605dc05a422984522b2a05ac2d3009e029408f85a907360f04114852306460a3c16782c50ade02a41f880b50542132c31143f1996a1b121e0c5a90972148c139827f20a2316c5b680010b060f2c1e0852913a10f061148f3c87370e3408f42299cd208a2169c393023f013c0ea82d3023e029425c900b10de1182191c28f0afe11840328ccc85a7047c05286d50a0e013c139850b0a4614444689000823f0fc4052804f023e0a5626f86b68453100c315411f9c6a3bb47a2811f12ca18ac2d9897f136507fe16985be809f120c02740e18162163a027c229014a013c2608237035606cc07085a1049a1adc64a8799052207040b9c0e70ccd03861c680e1098208dc0d58ccb064616fc52040e18432130411b81b30b521a8c572800b00a9013e11480a5081e187c027824d01c20e3427a8b9d041a07940ac404f8a460294114840f0b52101c30f851509723fec3518295078215141aa851d00b207fc02780d90da9013e1cd8523058a0b3c05480b502e60a8402786b4878315141aa80d90781187e1c98228881f029410c8229097216a42038515081e157c129824d0a7e19dc2c086e9153e029429183550412085c28986d50c3e0b1403187330f8519de29f824d04a6157c29185a906aa082435290010da9103e28a80a5043216a420382290db21ba4207451d8d120a62207c1ff1c6a0294207851d0132153c3438e5708063d147938ebb20f507fe0ff85290ced103e1aa856f0a4602a416282cf016a0a8402d805f169e103c5d146e98b0215bc29180b106ae34dc28e84571f8d1b660528219097216a428a86a3052216a41148407047616a425c85230d4a1b542858583164e19ec26282988d4b0de47fd8bb88d4713d471387388a2b0e3411441ff9c6a07fc3158f3c880f12e476b845c880725942d984af096a3f4c495432b9fd20002114c547014a0cac20383a9201612e429182291fba145428981e7202e1184057840307ce03447ee850f04e208347e88298880716a429386a517461a8c2018c2709ca3f240a744078a8e0cac052821907510cae25c84070b56118421e832b046e06ac1b5d04909c90cae29180a5080e118428985070a161444855836b080e0294230821901561b64283832b01ba0ff404a46d9880e029463e80ab08c210ec21e8059006e008436c86f90c473e34374436b86d60292203caa31c7a0fc60528c7d06d62db415983f114f60e64203852b0a921a1c31c8a2a8a870a045dc44078f3a2c746108a2687e314a42c686870c7223221b5c54507b60fc2191c23705eb2a8c0d9411f935e261c48940a5823e029480582f50906009c3f281d502b6151c19142f58906047c0528f790a921a1c72b89f90fc9029608f80a50906402c0ad80270a8e0bd40ea83230fb50bd617a811f014a277c241836b091e20bc15c882c86d70dac34385490a5620e21b5ce570c720db43ed8f830fe90bd640780a585ea0294241811f2016056c013854712ca208c0ea84ad11ca0c8e6c38223019e2b9217ac0a5023e2aa452340a58906047c805815b004e029417a852d0a921a1c72b900b15063d8c31581d51b0e123c70b8ae485eb14b405285490d0e395c241811f2016056c013854715063d8c31581d51b0e0e6411140a5823e0bd477684832016056c013848f014a38dc3f640a5a01616a4052823703aa06d46c38e171fbd02964ed87fb100602943fe42f583b614b4241811f05ea2a9c42e836b18490bd62968483023e009c2a486870d1a395c335848f1f1a0bd41cc85d9098a348c7028a150f3a11b43ae42f58a5a152434386850bfe18e443c87f11176222415c814d13b628ac7bb880d01fe08ec7d640a58572029208fc48f023d02961ea854f0d0e188c052834500e20c8a08fc543004e0bd42a381b503aa047c2038d868a871f6c17a80271796238c1c683631506150c7cf89268a872a0c24184b70a923af417a8027179614642a187e691c7))) (q (q (ReplayFast.packedGroup 6 0xf5c05b83b119d60a7c3f843b1905207747c981350fb50c8e191852d01ae0f5c00883a10d1a1522191c0b70e02103c4e140d787ae0ec419184ab0ab2035c29681db1f2a200c57587fe86470c8c1d8c0530762103e83389fc876302dc1d8882687af208c1eb883a853f130c1f18c8d053e29fc78e43d79ea219021e0c0b7104d0ec682b880c86471fcc408880f10322074259855d0d3902de2c680b7064608dc00884c306c61a321d0c23709860d8e0ea84f086a7332c6a88fac816f20ec411858d0d0e395c05b43238b1a1a1c32d844501423b0c045c08b10450c161e084a507c612ec14c80c7060a074a15fc801079a200a14dc52d0ece02c2008c29b002202c40948641105d0a6e40b801180220916058812920e10046407852d016204a4411842f002102c60f180b11102091414d838d0162078c79783b111610aa62ab86d6848b0aa405881e314ce0afc5238d21048a363a15fc0b103c6103a154c0b103c6299c14d881f1a420e646c7429b8162078c86342458162078c4478229073a280a0fbc005047104465978f148163044405881f7048a0a6c829836309ce348415980990b1e3e147a242458162091214dc0b1102d07de1c68111816207dc7768110847b15642558f4483ef13a414d82a90aca29ec0fb823c855302c4088c8850956044214dc0b1053615943158aa885373e34122c4ab110904461548844816312c4274829b0162157c29f8111057e0f441a98323048a29142a78d650d0e026432d841a864707dc4a08ac30a922fdc21783a0857f044414d84b11a42139c04c82b30b1e0c8a088c0b109d204441e883d71dda07dc4454111853612c482984e7057e1f92058c29b0136044425080b10b5613bc5fb8529071a3ca2277c38d148902c642a81f912ae02c4428411189de12841eb8a7b0222211a03ec23f14ca01f472a44ef896229e47c68866853713a45ef829b09de3c9c0fb836489df12c47a2429b904612c42778a8f1e4e0d9441380b185360e8c05843538a4a07e44ab835713720d4a2d5c2b3071a3ca41228ab117851286258905309ce348415980990942163c28acb6d1e89128625884e7057e1282277c4b115523e3428a84e689d3026c01344e78a3213bc27484e718ed13ce86989fa896f0aec6d0449b8aba0cf220dcad10b1d105e7c683711a41101e2cf901e87ef091443f429f87c60a7a1f8c125093502ce1ee80b283370f740cd43c18b560fda1d3c559108100e619d803885370f74697428f83aa25220b9c53d136d026e04d829b1c7a0a3c1268c950f32094c0b98fac851f0a6c04d81b50a8e078c14783a706c60f040b68f1d098a133449d8aa5096e3d4c49543a78536026c0da816d074e0f0409a8f1d098a133438a905309621f543968a5a8783151c14d809b03c60a3c78e84cd14de078c3c08f2f0bc90e9e0f1829b0136151c14781d5074e12f411b83c1098a133441186730d1a26f21e0cf1d01350e9e79389cd13f626ec2ae852d21a63cf2147cc831e3a133453f870d074e088a04dc29b03c6101c04d828f13ca26241e08363154a0fc482b8ee711a90fc632288ee878326244f290531e4e2f7c279864512c5026e147840703c6026c1f883c106c6106a1f8c3f120a5026e0f1828f1e4e105c1e088df0136237220bc28f1e4e078c20383f1082e13ce0988200882f254c29684168837415c463809b1189105e79e82010aba04c44aa43f187e2106c4b544078536078c147840713ca1fac7978989082e1e0428c8f3d0ace13b429585fd1ed6269220bcaad0a56287a203c1e3051e3cbc20383c1121a026c47c440783c63cbc30f84070a5a29644b69043147212d4218440783c63cbc30f84071e5e3cf42798416880f3cbc203861f92c227ec4dd89cd096a026a147c29b1f660a3a20bc55d12ed101e4b4854903ba1a1c72b8f6b1009100e5fb83a18d0e1a141598b2085370a6c1d0840311121fc425890528743101c14dc3a10536100c30f86890c562f2c7c6841706c51a2630f8403095612c43f190611521187e14d81e31e5e103c7c645e59e7a103e76d88b08537100c1d083990c3e0a6c2f2840f0fc51796294876b0d1202742f28e7b026a2412344ca8b20c2249214dc61f0742100c0ea84bd0b56163475e82370a3212c43448a0f1796103c77c829b0e2e0bfc3f34689896218ae82989af1f19187e1d084030732078c30f840f0fd5187e6c78bc31099145615f8a0c8807100c41344f19e3a1314339440f846e12f40ea81b5141e17d42e185de88070e8420184f11e4e103a278c237097a07540da84f1141e17d42ef85e30bde057c3ec44f19552103e7aa88168807078c40f43a183c6103c1d084030f2e415c82988da8807209c1d0c40f03c60e846ce84f11196262420144f19b3a1f5c2588d9d08050e8620785150742163431586868743103c2788515102e1634343865b0fb23ebc1d088148a2b256c2588403118513c620781e30c3e13c46ce840309621ff2278c4f10b1a1a1c2ab8f190fe5103e0f188b503c6201428a858d0d0e155c28c877f071a103a28ac1e30a2919de82b88268c57155c7938f188c473494742461f935e24a228ec2bf08a91456533877f1f1913c68408aa8882f3e348298f46881f3cbc318440783c622d2201d0530fe50fc6259896b096209ac4ad43c192e6234a1d3c3a709250e6e69c8dca851f) (ReplayFast.packedGroup 6 0x39e400483c280e71324138404181ee166c665804100e5166e25c85230b4e09d41408751084a2ee4285800108c23d741938ed714d10cd61c6833502a2166c3f7405f80ba017c26c46d189c229fc63e864289c312e427040f78b4e12e407b84e482030e340a886d081ef120c3bf85a701ee04023bfc40902011df642788211a9622ea3b3c22706e50e1e1ed83868e7f002400e8b5d1ddd1ce64448817108a35f442b46d18e8e21da367c1290161150629185408d5f117c73e8fa88cf3410c46e88c5026e23e215ac2b5129a26ac0978a228bbb209445e88b3107a33ac3f7441b8836177232ec4bb018d19260a886488c1b148c4d845f18b3a17b625d84e48bd7053412b41cf839e1e42273c23f0cf50fc60ea84bd046e09343cc8c950a7e094c7d680e707e2139a08ec51f02390a7e216829e8bbb1e343c9812f0f0917461f180b0880736dc20145a39a6231fc0608d5a8b3733fc683816518a113ae0028a34890b0c74496814d14b910de1a1867881bb0eac06e43d3868601b212bcdb100f63222009c2f907120e0c00941cb8b3614d477b82570b29064e78886b282ab04bc6dc4087880a1bd2038cd9519e217b201dce7f05190096129806c801f0f2c7828eed0ac2003c01284370022420c25d85a30cba1744498800f004a10dc008908314da09ac2fc865f0d661224453402580763bb41e5807121062aec78285610ba213ac1e980250f82003c536808719a6183471d8f63126101c601d83cb1e0a15842d48bb9046e0f4c2e88abb004a1b3c3e0403b801e12340139082804b009421b848307963c1424786de804b17440078011210612244538565157600ec498400f9dda3c1401284370ac20f2c0078f9d210601c42e84025810e009424188a6804b3c142b08eed0796003c7ce9083004a1f045dc85a9098e055433d4071a10224c2007c5d10cba003c24288a71262072c0978193086e10b435985f100e2198a0c9c485114e064c34385dc832712144538931001e04bc0e585650bd6064c03886910bbb39742ee40718c4201c453b400f890a003c11b85d1157624c40ee83d3114e3dac2fc85fd0cbe1a443598e5d086e17762469082890b177400782370ba212144f287c0890b2aec1e986af086e121484186cf9a9604bc49846af957607741e98f95010d17762ee865d800a0f4a2eec18304c608e22b7c65d18390fbe4f4886a866f321c03b8d5e862300043db8b47099106c60d8824703320fba0d8c50b18d615bc2b084c1066e06c45e3810b0f42260c18843378ada130422f83370bba0fba312d00d0b05078631f81e087e316a42fa83f1042d064611f81908b7b147c61845b98a4611842b585168aab363c0088150881f123401143bb8a32123c24186d112a225ba116c92d13fe04bc4c641c59bd232bc1778de482bf057c82241579e96055a0afc15714423d2c4b34157929628844d44119803e04640ab895f0ac2003400e801f1c5e1abc22441578ad215ac4df8157038a139208cc5bd0ac215542af801d003e1b3c39f848902b617bc39c8119149e23dc5298a5714a212ac263852f1476137c74190490bbe399c2dc815f0cca08b420784470776293208cc01f02b617bc08c8ae9123a2bb467589ee82331ce42af814d123e248c263824302323f9c3124739945e240c0a68a868d9f123443b45bd90861b3c2af882d0fc221e42de848310e51cce0848cf4894712bc251472d839605d60978d9502ea3f4a382c51b0a3e27b2380c4ad17611ba621388228da315242c686d08db3209446088531b06219236bcaf7156a08fc54446d18a562bc2362c875095a21a235fc83d117205343f746b5938a275a352c13d02760082351c55706e22e3226ecaef15ee131c57944738906123c5c14209838a11cc104436986d223844f0812f12f9136e26e84da8d3b133c24046898a523cf21d3c3d1074d035e2d383e30976035c272442381ca039c62343c38846038c1e14191839606422e7c0090b9d19ce0f38e38814b1bcc05246458cce06ca032c4c1183601944ea42cd859a1182031c54500c642aa079c5e501e60562315c4c1087a04ec230461f8ac20f7c27545e58a8a1e521bbc52308ae0dda08bc4b900ca045c0ac411f8972148c0bb8561023d16ae1ab85610a4a3c947b345398aae156c59542cd806e1afa161c2c3059a018a1bbc2cf06ee0b1438244559dc21152282ca1b0b9513c609a8eb681930f7c06443d387a6200a277c823026a208c09b88d6841b14e429087c90419106e20d877d026a1e22274cdcb061d0cf6259833c89cf199c0d7433d826e0cf2250c4bb00da068c063441b826e3e62207c51b17a50f4e1e987fe86d311141b4440980ce01a426c44039d6e208a1ebc40920390f062828c8e8763007c65c43238282026a14fc4b311f500460088026818b001451940b7888a0282008c0b70022031429283e5053e130c71583b100220a7c26180c507ca149471580b707ae0c8c217855917ee0acc2a486871cae00441f2851b1c121a040ed883e8647004414f84c3018a0f942928e2b07810a7e14f9057064614b43fa432387ae0a7c82b80c506461fda1d8c52d107d0c8e21784ab0806152214fc3d7101e1fcc78387d881af13140b440c587ae0a7c06b8ceb0189035e06b83d7095615645368edd10610a7e06b83d7095615642e890a9101d035e191801101ae)) (q (ReplayFast.packedGroup 6 0x40643d8891111612b4295843305fe17642628b648153015c1c6848301c602a443d88911116045c44b40a981c6015c241848f015218fc3478f3a815302a408082b910f221b4439811785fe34d438041018ab214644448b0d10fa1f8c44184c706963974219867b0d0e1a3411d86810cd60764213846b105e052c14940a981521c2443e40c78e122272054c4ad0e1208a44364057871a120c246848f01c622e402b88bd110e21dc44a88a103760ae43808f870ce1015e02b848d1181015e02b848d071a038c833830d07321fbc0dd815101561de40228c5680af12342478876809f0e341cc80ab008202a40e2848f091a0e641c4817b0bb2038c1c6848306062e0c02780091c62015402b8f1d0e7e09942898b490445015e11385e5022d013e247848d073202a40e2817b071a038c027805700aa01640f1802f1e3a05441138bfb10ed013e1c6848d18be010403980a9038a169c2478399071205ec2ec84290796120c5c180e30606072425c8221009e3c74132822304e6040410b81d9050e05d422f81e3117221dc3f780c718b905d65b682cd05b204a40ba819d16022bf40f889fe82eb24bc4c78827152a05d4588428796da1de40f1812908be067416c87be84cb2db4694877903c61da4094845f17f606741b84221844e34a43bb876f0ed61dd41d3877a838b13840bdc48f091a01cc02085230b4e137c0bd842907120aac1af856d0b020e6428b811f1ada154464c411f8446080c5cc40a98732123c246838d01c6010408f8545044635cc6538d410182378c3b48e7108be02a40f181c4823f0e34246848f00e60e2c5ec80e30a46192c27480410156047c0f181511a36315467b8cef0182069208fc48d0156120c22f811f1a1e0dcc1f7411f8252192c1b080ab06be148c2748223044e325402786a5023e06ec0a88d1a838b0544687419d833a14a450d8d19095e119a0ddc8bd11420bfc44341a58f7a1f4a08fc11f16da1df429585490d0e395c0d2819d08ce261404e8964834b0dc40f98826823f1df43af876f0ef61ddc25783ac822f009c45c848504ad040668c8a1b02a20dc42578f8c81f7117c15886a480e701cc08b80e31f160fa425c83fb023e120c02c80fb03c604a45ae829d08be11641c680af07320dc416c882710aa2c3453140fb891a0fec03980fb0cae123c071811f090622e402c83f9022e010419a81010c520e341cc81510c9202ac3bc87ef1056011440581871899040603980fb0cae138207dc11700e6047c24680fb0376069424783850732089c0e2887681f70e3424680e3090603ec0f1848f10ee038c0f185a709721394247826511fe0884246848f0732089c0804265891a0e14123c3990ecd03ee1fd83f901c601cc08f84830b4e12e42728fc9091a01642478b6d0082117c1c68e6d048e0b9c2d782eb093203ec1328864823f0fe41fe8699000a038c25c85a700da31044ea407381c63e2c25c85230b4e012c0238073000a1ec4188828680e7038c24683fb091e013c144800716da005c241813f03c61d5c3ad873b0eb21c3c394851f00e5013e025828f000e005c09f804f0dcd045e08b84c50972169c2728483091a0fec003805d0032005c1f480e30972148c2d381590ade047c0f18a491ff20014143c41f0b05047e3ab875b098e1d6208bc4c5023e069424683f907fa1a6414384831172038c7c58117070a095c2328de3062e378208bc48301c606dc1c68116862f01646708317110d0a1e143848d200d0c0e0db8116850f195c08f41a5891e038c7c581e3062206941fe83f90d31069607181e300ae0694241845f1cda0cfc2ec80fb81c6151c7c5900701f5069624180e303c639b419f81a51f16107c07181e308be148c25c8057050e03ea0d2c3ff0802074a0cec58d0d0e395c0f9836512ca3e320c8c4c71179047e2d384c509721392077ca61126a28247b1899081c701046bd83e30972148c2d380e301de1d442c183c10a1a142c28781b10b72380c32e40ef808235ec2d383e3000a197408f833b1cf200341c380ee823f01042d38d7b09720e1c18140e381c6117c30240e381c60f8c0d286ae81c70f8c25c85230b4e047a020c4b90a46169c020845f01c60f8c302869b023f160c0d886ae81c71094071411382de0642071c19d023e1b442d384b9033a123c08f80411dd60eec3068e6d1db22ee4140845f09060e8c07182e7022603ee18e83c281c70674020848f1dd60eec30683a30b4e12e408f8e6d1db22d740718bb90502117c07d84e5063a05ec1e1c37312a21a2c7c68ad68777158462d83108747123424188b9033a123c08f84b90082117c2d38e6d09ca13140bd833506e611242a1433595122bcc4c089f112420a0e21984a2833b010425c85a7033a1394141813b209200144ea42838972148c14182390b8d0a0e2d384b9033a1394020848f08be120c246877f1cda05ec13886190746091a138c0cf06e5091e247827110ed067602085a700ae091c5dc819d073217a2138c1a7077503f63a5870b0e6e1c6c1e884308083123402040f789ba2bdc55a90871511031e45e84c7118101061cc804080e7131c29784ad074e39ac11f8aa0808301045c480c7008217a40028072818f010414180738972148c2d384c914f9010625c852301ee03f42cd833503c6174425280731996010425080c708c2181403585111b6a) (ReplayFast.packedGroup 6 0x7d42f186110bae00a406582971d56199431780890b8a16b4086810f122e17ba065c4c90ac215a41aa80cb01c238640008207086e307427240e1899215842a28355071629cc71780011d3a081c60e85de8197175c26485610a8a07d423180cb071638bc000820717d217bc332810d02a5032e2b0850b0a8a0e1470c8001040e189c2404095934e09dc10b403b80420d5401d85410e860e4c04a80050982032c21e83910a8a089c4d3831103690256010803b0e86116c24780cb08760d542a08391044e03842c7809519061a9204ac545012a30da070c0cb0722089c01d800506f616a473040cb804200ec1aa85410a8a1494855403f90ee018c395403b87260e4401d81b10ac215141aa8e768077132400082070e2e00fc2ef8227006b09d47484021872200ec0108513098211840658c61072604a401a838d01fa079c0ec8355002e0384053837f164e041438682031f59041600b8227020a21dc0318306820b0fdc71a854f1e8a1a1c3478e570ca6063c0f68823035e12b45d682548197123c01dc391071e00ec01ac02103ce079401a403b872600841c680fd03ca0764002835501c20fdc54f8105025205146218f230afa15d408880250076075411380cb1e8a2b6c183403b83ca0514016812903b20fcc08f803b02da0a02088c39300420e3407e8877022e080c7d68226820b00840f2800506aa04141bf84bd022104161c98021071a02c443b80fd03ca00142be8f15020a066408b828f044d045e183870d00c504162ba857d03ca00141b583f281971a5401188710ed20804158403584f60e4c05380ca804300d40f281e7020a011c01082c100a90416002803503ca2f8c7f1403583ca001401a811681fb03f41c9838d0a26318425e810903aa041213dc00506aa130c02882cb00623c5207ec38d0632143c00283351466079407e84bd072613d4860814520ed04160f2850f0a8a00141aa852507e613d42e440fd820a143c00283351466079c28984c104f6118477582db04320a1427a80fc85b7144c260810503ce143c13d8461000a0cd45198eeb03aa00ea082c1050a1e001419a852507c20b6a19ac50f000a15cc50785a906330e4c08442b1956a1b5c4f88ae701ea17da140c6d90a9e3d1439c86870962395c0f6881e84ab27dc6a58a8c835f2b4c40940cd81620424113806304ae35c46ad8c711aea33440b08319125901ce0f3801b0a8a01cc84840638f561de2019d0ad019a079c00a801d06c200241ce80330a4613242a08062831f0cd440e414f8f8e0f9a00bc0170049050e34c84ea81fb43040d7401781fa30d402384b920ce16742af8523002e093435b8c9509be34ec0be814f0522086414040178dc630d436d80fd031e120c39a80170e4a1c9c38981430e05005e07e818f09061cd425c86c90d9a011c00b82550e821bc4295872d14c61bec09480051e2909560ee834b1b0a1b820c7c48d0dcd03f60c78c35091e074412a848d09060f5c15880fd0e521c3c3a9874d0e761cbc28f86331b221d141c986c087af094c00b848302b2123402686b71906137c64f81e30ea61d343ac873b0e5e1bdc17f83451b49095637c80051aaa001c24780470972005c78a8019002a167429f855f0a461164241845f09be37e42ca859304aa080c1c085168563208c38f8759056210c207ec1d10e32078c0948f3d0a5603f21e9c5671c8e17f40ee81f3122204bc4bd43d18836363c68c813105d5039e07383d28787188c77a402f85a20b5c017853087831d8c418809d101d042e73c8055000a042a140c28108410eee2908d8d084a1c32185c30b1a6d0ee604e8c5881ef03dc45c43ad9d76212a1d3c59f080220d420343a38d6201b42ca81b909c9058e2dd860f02ca058c67d43879d8e32aa19fc329127d072e26f86eb0372072a037c06f05cd0cf62b386150bfa13da19aca3d10950c7e4b6801112e10c6e7618822862f10b419e4025a0ce11fc012419383263dd2188ca41042d078609a81f3162a07842fd4113895e044a186c4ab0d110c0e11b81b108550bae3f2809d0fb10b6609480990de6078a166c41b14790ae672985f0856304a40f140d98a0e0362144c3d105110aae1ef83d683a3132c00740eb838e074204ac0eb0129036627f80d8851312b418f4287808221c2139c1d5139606d2134c4c71ad1099659d8a6a848f117c2098e3c8453033c7d64221895a129a0e2c8230ab23b02062c59d0abe03120ddc50918fd06762918e6282f71c741dc8ff282eb1b3c60f4117805e3f8a080c5531a21038e15d84b1026a35fc13540a987ea1bd41fa83db072a1822039c2270635015e1348812809f0fc40a04041809e01042d38386809f038c02b80a9009e078c0948823117e352c428404f80ae2a7c05480e3158601cc027802680e7038c02b81e30152208c0398129192a190441d40a981c6015c1c684830ab202a42b287ce818f29044ea40a98ab2038c02b838d0906123c0548101009e045c0ba888310720ae42968b97018d05d6247848300ae038c0f180a9071a117c0808559009e045c0138c5b0c5a10cc0ba87d91036205c40782ff057205346d9417580ae038c0f181290a56152453188490d0e18e4342834b0e12113415c882e822f21b44398815092a20b2027c48d01c6015c0f1845f009e120c2478073022e1b144398ee71029045e64a82dd048d)))) (q (q (ReplayFast.packedGroup 6 0x419c1a68143067e1b542888b25020e0e8a0a1c4c1000a0d34833859d09d6050c26f81ac83ff09140ff8483011a01042608523000a005c016900b134e091c36a85110a16144c2c1829307ce03ac14a8e0f2022004c11783c88303230429781910301098649684ad129d091e0ff802d201600145518fe2848b120c0ff84e305e6306c016900b048a1b5428980e0848b1304271857705e907fe246808d043e130424181ff1836383432682f309c907fe247804103c61234241825704ca1fbc12b88b9029a295452e8345070d065635f825683032304711886482230a7440e83eb13ba139c4e440cb8a9e1a1c72b8827147a2152046c0410982148c64182370b52060404680cb032a0444312802d07cd06562d4808d1906123c18180cb008204440ca40cb8982075414c84c5011a123c0ff848d0b5208dc0208523068201540d88583048e032c10c82448197332c1b9823b10ee19ec43c405593aa41240058055019508a61148cca83cb033c111408d9e3a1234241808d030207fc2d4823703820984111827108be0a045dc84091d460792140c24704e312341308223050207fc0468483038209c41a084d884e3075424c82710aa109860ff808d0382332c38680e504c10a06262808d0906306c246848f03fe1f8441682811996095c11d814d117219ec5784281891a07fc046848304520d4431442298452088a046c237011a13040ea848f053201040ff84830b5210241818195038e09820cacccb1c2e3eb20c0c48f0b52148c11b856103020a3c2d48523046e158414080eb03022f2c0ca428180822f2c6658fad091e385a0ffcc8308f90656520819503fd077e0ea85a9046e130429181b5016238f40d88583065218ac824829882e7156c55e41479126225c7668890823b147c0ef4107881a0e2a066c81d167a268c038884a807f167425c8053007e07dc828403f80a6010400b802702e612347b78b03166200fc38886ff0e1e047437b403f8a7a157c1aa85230082005c241827d091e00fc246817320ce11740298107091a01041c9837d20aa0332083c041002e014c10f802702e614f42af83550a46120c13e848f007e0e4c3bc8249020e075c6a18d871b5100fe24180530082005c013835520ce14f42af852302362d74736814705ce0e4c1c88109044a00fa0b9c48305920f9425c9067071e05cc7f7832c80a7010400b805308f909ee6a38a630b663d1213bc761059a1d92133c4bf2009095679282a0849334a40688778848b00b41d4422f855a2e8a103cd7b0baa17b2101cc7502b10806035829505ca24620f2c4c103620caa0dfcae30de906662a9837282eb154c1dd41179146045c4368491114105a625781dd1229045e4368169091e05d444d801107e2045c15f895d119e13c44ce417580820e54011416982d205d44f58023150a2b3c0f1804102522b741ea8431095a2b7a0bac1750332123c508419982ea06642478a9a83331b3c7e0417582ea27241228a8c82eb15740cc899902e906664fb84b1033225041b28f3c833327dc2588f471e7a122c1174169837e008c25d819913ba284420e848b142614ac72e86870d22188441184ab1e7a0f2c0b484c504ce17c20ccc1e51536122c54e852b033206920f2c1dd11361f9c24581351c0e22720dfc48f10d906be0a080b0834b15243438e57147a21220ccc135121106061ef828a82a739b45ae830a828b03d444641278082005a090c66d0d75047e1cf8760822f047c08b8676823f1634343865b1b3a060c22280a10635045e82b81170966291c0c183cb001e3c9c2928239127d045e00890570d6e1314411854f0d0e19bc38e8810822309243b840fd875a2072062c0050f8902261c8802d06aa14f42af80050112009c2d08a33018902261c9855f000a02242d08a330a7a0d54062c525024e023625e81d513a902261c6853d005a00141aa8225021203f406284bd0b3a0444828808d1cee34a404441058a4a0412088c005097a167482886dc81fb14941aa8ec5071a00b429e838f000a03f4082c3e5127d03f60318109044a39dc0448d750f0e38541e340cb974a06ca04ac02d002102261128109004e06940318d74805b0e3c010c03b012a0e4c044803b072200842a2800506aa14940658743023603f4082838d1e4600b42be811103aa39fc1f98fad09ea0602088c227205904161aa8525019600ec2a289ad011103f6065802108de1d0a065c089007615141aa850b0ada032c082869d01fa28941bf410581120d542b6803b099204145128207209a0dfa082c0cb00421584285854509020e347e287c681fb1584285854509921a741038acc8197158417182e51c5e0c24264820712bd02261c9838f011200ec1c8800506aa032c2b6837f1f9e15ac0ea81b3217613242ef80350001032e25e80cb00421d0c2378005011200ec1c880fd0f6206ac0ea8111020a08ec1494111800a138c519410586620e340588aa3037e3ccc2c78b3100c60a9433a8ac1156a1ee455b40fd819600843a1846f06aa1494220802101c3151418840cb807602561c88492811312f40448095019615141aa80210a4a1d0c01d812108de110a065c5450042085c0448743205a0014292837b04ee160a04ac02101121d0c0028525003e10fc1bd8583019640b42a28021000a0252065c005011200843a1843f003e269a044c37d071a) (q (ReplayFast.packedGroup 6 0x21dc0bc816310e105e60208107902a21dc0bc88710302003c0c88107005a20b2083c17910e2060400788770a9e1a1c72b88150dca1fec7538099020e07ca0c8c64105b231ca0c0c8770302146430c854f0d0e18c443a84af0ff506060bc805110e105e643b85190c32153c75e81790ca216da0bcc877102a058e84087e0820f04bc3f04023912611140b18023020e003c15e88230fda34540f04163802e124445e4107917a005e0838017001e058c2ac81431ea2208a0b1c107002e153c3438e57001e146431884ab1046054e3f68e8710a1005e00b8087824e03ea00bc0fb0a9e1a143438017020e003c28c888f116222bc452881f0ab210cc29590370c62363c76d8dd3103e226c1a587491099005e0438107002e03ea043c107001e012428c854f0d0e1a44310808710be22c42ac86311db6181c26682b8810f153c3438107001e14640e28087020e003c44984f10fc9021e2a786870c72196c24580231f2e1d54043889e828f146431881438ac615642a58822827b003c7a2413b879e06f482b8132820f03ec08388610a7a406c1298125897602a43338da6824306f420e86308223004440f4107815204440de80b10252041c2a7868712ca045a088c0b1025202a40908e69022104860588129020e01044c4854a822f1464318854b083904464fa8a3d03f1041e0248041020e07dc1a7410781f6094c29e901b10c201b207dc049004d014e175875c8093014c046804880a7014c02440e1904612bc4618823104211b44a940db895e3dac41140a58fae12bc3f6407b897e42cc1f280a505921f7a030cc850831012607080490b0a018417481170ab6146403d854f07e21a1c72b8075079a041a03dc0fb009201ec2c2806105d2045c0088a6f022200442a385550a921a1c72b86391d62036a088c38f00c1041e52f863080eb01d40c740fb873a0182070c39500c1036e39e8a0680f7122c030402f9e1e00ba030c0db00c2190c266853b0b42135c03d40db93ca018203dc5a1049e1652024c40501b6012464a801100f6038407bc0b102523cd2024c5a107be1a0c02480f681c3036c64a801100f6168438380e107be1a0c07bc50109fa0aac127859681c33254008807b137614b43c080a9103a27ec1ea84f31e79036e03d81af0dea0f7c29e835d07160be4614407b80f6148c2d08527073a41d4391825101c2036c1ef86df08724332070c53d186640bc80b8b25116d036e29e85230abe0e6c11540cb90a212bc3fb40c7904612bc3f9407b80f602a42a383a9080a0d7429e90ce80f70f740ce805280cb0f741ab8e6d16ba054c06d819a80bb3bcc51e8a3080b7395c2ae8a3d1665014600a808d0082014400b802680a30054020808d09061234028801700f50056246808d00a2120c0708041011a1234065805108b204ec09e81290906005403282fd00b622e44128f331c6a147c02e85f90bfa19b42b380c701ee2c4c2568b4481ef22f43808107156d031e5578ab30e022a4a02ec51f147a2abc5598a930e0212b4090405b85fa04a42918f3b0d0e395c2a6818f00b607b451e84f903b213b46b581a50d96215202dc5191c6a3c9c411881101ee18c200ac0150032016c02e81d10406097406385190222076414940c791721c843ad87590e1e041c39440658082023424680cb00a204a4241802d001e317c03281d903ce03ec16e8111118222e462f800f1c6a20940f685f90bfa19ac2b382610322031a088ce351e761a1c72b863103da208c40880f7895a220c50089d901db131c27340c78a5e11a42198823158e073c55740658906032c028845f027600140328459027a130429184350526307406340cb81da010400b80f700820234028812901da06c422f8459027604f42418523005a3f1c00782350a2a032c08881d9086a011c026832e8223153c343860b1cae07b4411811113c6131c24b8fbf139d03de2468825091a214c246808d10ca12340288129090622e4076804101ee2cf40838017167d041e297826881ef12340288129147a17cc6fe8483117203b40d88459027604f40208523002e3f1c11a88c1117a3d3445040ed891a0234028848301c318b4070407b8c5a01ea070c21f004e0652057c9c1029a23c203dc21f032901460ff81b1091e1234241808d00821304291810700a201ec070801b087a03b40e480050f62424c09283a90f5202bc0a18fc301a2096401380f11992281407b4143843e0a4c11d8143184633e44314143830222e2076c1b3035215dc2c0817909ca3b2c19940e180a200147f1407b83fe13041f2900480a3041c0ff81b1091e0234291807b01da18ac36a843b00a2141c2898511040211d2028c0ed0daa141c28985110c56023403d81070906130402885750b02269c5d183ed042d01460ff80510daa144c31581b1090613040a180050216269c07041438982148c2e040ed800a01040ff82c9001e0c9c194845700f6011c16182b3011a123408381b1090613042918bb909b6138c179816d18360a4c11d82950d8e29045c980ed01ca2d3c00d83c5015e2e8c1a4814302c606b42a786870d0a18e46fe836d028d06b662f8e35117223042978825117a131c2198c03066e1aa40f5868082871fbc2a786870c1618e4483836d01aa239a03dc48d020e02340138cc904b2087c6ec807b1945041e2ce81ff091e130429180050a7a) (ReplayFast.packedGroup 6 0x3c7a280a5015a0db427c80db017f202405ec80d100e109c3fa40bb80a2208c34980e0815b1a3433586871cae005c0778831015a1ba450640ad8d1a19ac3438e57002e05341b38f6308d62022032c079015a01941f28ea70cd2099a032c079008202b401f81e300ca0fdc5b68129090629d413d40ad80a201e6008802780f2009c41b4079822201e40568011009202f43438e571b1e3ac2056c38d002220dc0838011022202b405d807b009202f434380c1017e22d2060ce571de6182c59b899f1096412c33f8b3503160ebc2de40bf868e1e9205ec58d031102ee0088049116a02ec342858c8177213441b8231116901e61c98079017a02b405d8a5f00920044154884d116a096c2628305027902f60088837009200440888393026614e40568a5f1ec102ee19180ad822202b400880f6815b02b400888a50092004445a858d0d1e194c3428dfd098608dc41b80bb0e6201ea05dc0610ac20f7c5c240ad8022012445a8111002220dc45881db0b1a1a1c3428dfd053601843058529046e14642618997109a01ec12d90bd0486412c24e83b6813f0dcc083407b80f6027c450407d857a041a03dc0ad0176005c451807b0822114403e884881770e3403d409f872e01ee44c80ad01761dbc07a809f0fce01ec0848491020e011468e40bb873e027a056c07b10b5027e03d885b1132212440d809f02523f04450409f83ba027c6a488a0813f228405883bd0136005c04f409ba0ba1bca03dc07b1132010405d809b015a228402488a3017a14541c6813a8177206c04d80ad114201244518041133a3674594409b815a228402488a3013602ec05688a10a9e1a1c04681d5142202fc06b8822817f02b4450804906ca27dc2588514817701ec44c409b8a52069409481df077901ee40d8411015a228402488a3013602ec28a800f005a0afc03d8d9d0c8d02f62b28557061a266a03dc0ad114201244518529034a04a403d80b08177159405688a10092228c2ab889f061a12bc44d808d100102b61cf83910156206c04d821b0922041c3b780ad18a201143f340ad813a222a04dc09b114202b4008889a815b026c450881b011a20cc3208801025e1f9a04dc397073e0e44007876f1036124408388331116076c1ba82bd08f102060ea85de80ff2d0c5848ec3162101e60088836804f07d4013406180c215c42bc84e5010201e403f848b086d01e6030809b17f201e45b5409b8a06026c27e80ad1646135405d821701020184839840a8177026c030850305262ffc84a40ad89fa026c28182170af601842b88521015a0a440f2828c815b148c29080be813701fc04083e900c215ec2b8857909ca122c18084c5183606ac04d8c0516b5026e29185210a4a057c00b829d056901fe04d807f16ed026e04083850136018403c8bfc8137041c17780611459020603085710af2139429184fd0a42140486785e708e2124a03fc06117fe02045b1406180fe018408a80ac80ff0184056850300fe058c04d8bc50176149406180c101562e1a04dc0bb0a4a2d445ab80ab017901fe03080ad0a46026c068807f16cd0346030814b015a0724290816704322d9a04dc503015a01840b1814b0392148404d8167043203445388bce82cf1de43ae81670a9d026e28180ad00c2058c03b809a82c70a1413c8b9c813701840568523177601fe10c81d5083501860568523211e0504030828520d62ed403f8bd480c30184245810709be02b447a847d0a46423c0a08521179e3054606815f056a16343438e570136302c1778b66813702b4291908f028214845e7815f013611f415a83851822161c6038279177635ec20a8074817f332400887b2815b02b484780be82b3058412b40bf8f5e148410f85230a4a05045e7815f06d219e400b825f056a090460340ad8a0602b40dc81b7052502b684781d680c3018405680bf0a42423c29181411bea089c0af84fd0a062fac1078026817f423c03080ad017e018408ac4fd0a062d2427e8503042502fe2908523028214941118b67179e095c0af8679083605840088933138e23b2056c5230a420e742494061a11e305c0db85230a4a0564005801b022a0e74056806116b62d9c20d8c1316a202f45ab4061872a0e7484780bf0a9e1a1c72b82f90bce0fa4292800f0a4601d413b80610182030c5c340bfa11e148c290815f0ef237d45e78b8b018602fc1428b94822b148c2908492820f041c244887302c6041c30c8191033a060c0c0852f032a098c11b88750866131c0d381a90c3e27ac0cd88710e0a12ac49d8c7b0d2e16243c183b50fc213ec0ea81ef022906a6083848d10ea06540c084c7033a0644438893b02da0a3a0d3c87503221f840cd84f110e106560c0852f0322041c24688710e0a069c0d48823095606520d4c1070fc2123443884f110e9069e0c084c710e9065635a87828303041c0c0819513e6147c57a81910c3212ac31b865f1daa1f820cec7e1033621c40ce89590322186414f419d820e12340c8861910e20c5c3fd419b891a041a0cac40f020d064640a8843020e123443881dd0fc2159476a81351ca10606246887082c720542bf857d0ad6041c0b181810afa15ac083857f1f3a21a20c0c1810fc212a430c90a683030c4c0838391034d05e61c88397001d058e7b68870820f21dc0838163050e146430c854f0d0e19443184163902a))) (q (q (ReplayFast.packedGroup 6 0xc5494087800628fa042c00312e10206001886480ff000c429407580062442032c0031181016e001892c8093000c46c403b80062092013c00311e1007600188fc8037000c49b40178006225200ac0031179004600181270121000e001848300360074001803b003a00440018015004e078a00ac01d196a158400d800316ba39b412a401180f6153c3428dfd00ca005c008801500ea153c3438e571d7a146402484af02e6063c097881c802b00540468002803b016c00dc0850005002600d8009003a03ca02dc0150006153c3438e5700ca003c008805b01023f4c0978143011a153c343800f00fd020602d8003002a02342a786851bfa1a34335868700ca003c00b88090ab201fc0ee8483101a201c29484331e16131c6c2846907d20d2416e8ba280ff1464065863080b70054001808d0a9e1a1c032800f002e14645ed80c70c61005600b800300b601fc00a80c680ff005c001805b002200542a786871cae032c7e9880909061fe440680ed100d01d6404880d10063d34403405b8a9e1a1c03280030a3201d40f1812900b6255c2a781470d0d01d600b854f0d0e146403a8e350c6101d600180650a9e1a1c72b8ebd0a32003c753809901fa05cc013807a80cb010400140499012208c7e98850804f000c0138357071e019425f83dd0ac2151c1c985450b562e7c859851301b2089c0b18111042e052c14c4027871e00ec03240038006009c00b88b50006213440f80a11a95009e00b8027000622d2013c027000622c2013c005004e01d41ca84bd0236004402480b1036a03bc2fa85c3010101d625e8027000621342d38003020a217a024c1290b4e1634346879f002e00442a383b1009203bc021849302d607242f684c5099e1e6c33d40498b1a1a1c32d8003143a012408b4027800622942c6868d0cd600440018075004e20dc2138ed280eb000c03a884d1db616343428dfd0d0e182c001807f10be139c11f8e5b092e32f411983e901a601ea03fc58d0d0e182c72b8003103e352c75d8129036a05b406a823b199608640168d8e80eb000c4268f8d000641fc3238ba11796217a024c00309e601fc6a585b51555005e04380fb0a7e005c2af804910c201d405880c5028101d680d859d097612941d14049810e01242a786871cae005c04480748093005c04480fb0a9e3af429f80170a32022c03d8173007e005c024898907ca062a045c01700920f742d5818b0161004600187eb0fb200442a786871cae1f7451e8129011500460088411002e003c04a8f8d0fda12bc00a87d6812b005c3f840118022000c3f5408b8136078a042c48f00c9004602087e880070044090808b0a9e1a1c32d808502523b0c0018afb0246153c34380030a3212c4838819c811702142a786870cb604a40cd8ec300062212042c0b100070044045802d0006054c2a786870cb6035c0838755108d000e0a9854f0d0e06342b2808b016e307c32d8ce90566035c0838755025a04e415b80950ac20eac3058e5706263aec04c858f002e003c060885900063aec0429009112d000e007841107b2000a0c6c23d02a702dc2a786871cae054a04ac0950a9e1a1c72b80b7031a28f409a863901ae041c03d8f97002e24e42a78687016e063472b819f147a04d454f830d0fd9067e05b854f0d0e395c0c68a3d026a02540cf418d81160044016854f0d0e18e406b810700f63e5c54f8017152e2a64255907d0d110486016808a812b025404540d7873a0e3c05b854f0d0e196c346808b0a8e04840d08227031a33a415980d7034b1324077418d9cae06320d0c38f015603041d0850482430e3c05b854f0d0e395c346808b02420e840c6ca1b0dda3aec09a890e82430e3c2a38017001e02dc1138417021202ac22284ab15b6286c67a41058a9e1a4431085e11aa6139a05bc54f0d1a022c2618823031a0d8c0c680b7020a005a05bc0b7103a153c343865b0636208c2558445024102de0c68011104612ac04584c3023602da0c6c0050115035e30281a101ad048640982af031902de2a786870a3200b4090408b8116153c343865b016e3b0a0cecaa90c61066e258851c81cb03943558644832b041c1c28372832341b4412418d9432209a0c5c23902290626241853d0b3a049c2b0902f20ea01842478df2816702cc2c740b58ac23e2c05a4183897616a405d40c189860f8c060418199ce37440c68da282ef050405581bb07a21d1a0b3c2bb0511018603090b082c7018475c414b80c20822009c061002504f603084da82770184339413380c20bda08dc0610ea10456030893e8223018413640f780c21a7a07ac061216903be0308a1681d3018410540e180c20a8a06dc06104f903460308fc68187018472440c180c2353a05fc06102ed02f6030811a817701842c140a58a36176a03cc00b001a110a032c0790082019400b800f00a2153c346866b014a10e405e882317b63d1425780ba817b153c346866b0d0e395c00780171c6a3d1405e80e9107502f625780bd0fad02b61ef807a814b01e4241807900a2019400b8041097229d42a4868d0cd602942308129015a208c41087d9104e109c40740ad802e29d42a486871cae02b477987da815b005c53a85490d1a19ac05f801714ea15243438e57001e3d8c5218f45095e20ea052c07900ca0acc02880171c6a29d42a4868d0cd61a1c31c8e570082) (ReplayFast.packedGroup 6 0x156c3ae803f03ba006c66188cc807f212c08e890080730444044801b02090096002834f004900be1ee8357007234da00cc03f003214d4003859d0abe1244833806d00c201c41c086a1084600bc083848d0aa601541b9402f803214d401f806d0abe001c248906700c201c41af810700ba1234002821d00b600bc1b9406180c20b9a038c01900e212440cc810680e30064248805d0a6a1234003855f01c2173c16b800b03d201e4061406d873e006202ec3910031016e01f81cb003101560a08107030a34a420d81ba808f02ac0298d0c807f190c23e401b826e28f42fc85f30cda3a5c0ee817a8033001c2ce80191eae42e42d840198032000410f8007035a095a00cc03b000e067400a8433003200fc0d781570122353402340198a3e001c0ce8433011a1674007853d003201d40b48048803314f406c8007033a10cc00c84bb025e006c043872d050601c406384c503920a6200dc007033a16742998f630bf217cc33585ff1c8608ec6ac898a8033001c0ce859d0032041402d8089022e006c2f5821f000204447b185f30bfe07f411d80150a7a3564141401b800e070a00cc01900a2023400d8055018a026c0e680cc80ab0064028803f091e005c08380150c6601ec0c4801880370064028848f020e023401f801500360174097809b00aa02c202ec01900a200fc2478107002a023440e80550195013602680af04ad006e00c8051091e041c01f8015011a031400d80558c66062403d404d825e17ac0424019800e06740d78331096200640af8001009a03cc09a80d301aa035c2ae8600803306bc2588007033a3d3c0d784b1000e0674216808d0032207406a83d5093500660d7805504d6006202ac1af0962001c0ce842d089e197c04680c500ea0f5435c4047808e28f403a404799d6006651e8086800f02342ce84cd0dea181c023800709060064126848b020e01542448097035e05040af9075002a01ec0a18f8b085e3b0c32c86610cc6185c31a85fd00ba0aec17f822102ce364c190818f030e065c071831e80bb017408240558032122400040198b3a13340038483003212f4272404d811a04b200cc48b003212240af8047012e050400386070dea133408381af0a76157c0268d8708de11dc1c080e88033122411380cf028212240af82270912122c02383930031013602d8027096e01d200cc10705a205ac64080771ab9001e24584cd0b3a41d483380070906122419881af008e02340a1860700f6156c08381c9047606fc34c81d3012e057c70f82bb00a9001e0838047011a001c00c804d186a01ec24484830242005409181af05aa0d145f940478c0e02cc0dc8047097606fc37a808d0b3a157c24480c1000a0d640078483035e0d3c036833b065e05c400a40c18c0e02cc02384cd0b3a03041378ff520ea05f2060c489011a157c2ce84bb06b2003c24180bb835e057c75b8014816712ec26682a6808f12ec266859d09ca011c30386f50372102a046c0b3072e03bc1cb80a900f6005417f8397002a01040d783950bb202342628446811b00540948107088a02a42ec838d00f6131404680b302d6112c0828137022102ce2ec84d50a7a419c1f183a70249023608385d9098a0e3400a8445097a001407a816b191605b47db408b86260bf417f807b0f7602ca034c345020d015670580fa806b111462f855b001e16dc31d81af1f2e005a00fc35b027500062d481d51906007c00080c1006a081c13a84c8806b007c00080c100423eb407f81510156172a000c1d50b5212f427284c5011a0004010818d035e08dc4ea816d1916005200fc0350042000411b81d5011a16a425e802f003e0fcc24384e4806b000401a8107011a320c0ea85a9097a139424984d108e2133c036849901f2154201ac02100020ea2010c001004208dc02a87c506a6075426480350bbd01565e5807b000208dc0ea808d0b5212f411484e5038e189c24984cd08e2133c02a80bb1d5e046416f867c80ab0e4c027c10704460de41b94001802a02340d785a903aa015425e848b033a13941d086ad0c7a17e41c7804f00d2134c0d18343000208ec064807b01ce35ec1ce815101fa1cf40fd808a81cf0154027806903aa068c0008275046e0e740d28e2680033eb4665800101823a7a027c1d50b5212f4272848b190628dc7d6804f038218a4073853d0d79013e046848b00aa07542d484bd09ca320c51b8ccb1f5a06d41d883090182067c1118103009e102202ac0551e39067e10c819e80ab075425e823700a9064602081ae8007000c0c841af800622ca0d6c0030d7d02be00180ae819b000c06641ab800609220d4c0030ef1069e00183d28343000c13240638006018a0cfc0030bb9055e0018156833b000c45c415f8006057a0cdc0030459065e0018da8831f000c514418d8006186a0c5c003115905ce00183b28123000c048416b80061bf20b1c003032d025e001809682a3000c0a84153800626d20a5c0031efd051e0018f6e8287000c581413980063d22096c0031e65048e001873a8243000c3a9411780062972088c0031319041600189fe81f7000c55b40f380061fba077c003110d03b600188aa81b3000c40540d78006279a06ac00313a5034e00189c08197000c50540c78006292a062c003128d02de00186f68163000c4ca409b8006268a04ac0031625022e0018b1e8113)) (q (ReplayFast.packedGroup 6 0x10403880170076002c02081af00f207cc2fc865f1daa0674245801900fa1152006c081001a00ec06c800700220192006c0070019002e00581af09560052005c0510015004603f815501e50036028814b003206bc00a84ab0076429c079400b802a12bc06c40038722000c000839107260e341c7800b044a04240318c710022017403b8d70800700340a083930722002c11183910006000400681a9002606bc1c7800b02be31fc022805d004e00741e1804880070e440058225071a04240318d5b0722003400181ae80270e4c1c8800b04460e4400d8d9f0042004a00dc39100160e3400840138722057c006c39300160e44006838d0972120c00d845f0446132403b81ab06f213d405f815d0025006e1c78391001a002c1aa839306fe013c0058391001a0e34753805109060e4c1aa837f0ada088c0038385071211cc06d8257034200fc11181a91a26350c02c83eb062a0252006c393001a00c40289040801b0e4c1be800c8027361c079400d86f60d5400680510c3a0e44005822309721184289802f0352010400d801308e6389c18e819b0b45006e1c8838f0016088c25c84610a0e06543e3400d8722120c0ce8007003202641c7800b0592028c2df81a90446014400a814b02b60034022804d18fd0046112810900c635da005c011091a0e4c0198011005a06a400582c705920b141c6801f003600e42e9866500b6195405a8ffa803f001c02584830242048c05b805f033a01a4022806c803700442a283768017004425c8355005a1514008800b00560e3401984610872067400d801106aa00b42a2800b0056118421c802f003200542ac81a900660e3c1bf8099014e16a45dc800901ee003413f80450216007a017c56b05a500ae5ae813f014e02f42b6837e80170044247838d002200cc0168007029600bc005802b1d4e0162017c01109060674016838d00660d54791801b807e006c1f2803f000e051c593801501de03b40458f1e803f30ec06c400d809212bc00f400b859e002c0bf80550906067425c8007003200340d4802f028e00dc03384df00da0264022801e80db00546608c97098e054a00fc01f004d019e0bf8015053237cc06c807f187606040b7806d1b7d0156017806680670044019838d072606a4039802b0212018c02a8075005e089c0cb804518e101d60318109044e35da039c073002100ce008803300e73a9c1c6839300aa00b400c8063000e019c06c80ef01da019425a8af91c95019e077806901d900ce0088545005a0d54720808f0066019c21c8b5d0b71019e720839300e5015624780118722004200dc56d0a8a006c1df805501ba2e8c04980d1042e019c23d81328037092c06e401180360f940168097035e00ec06c80ef026e00fc2ad83cb002201d200dc391005a0d5406c80190076001c0a5801a80230e3c008407987320e341cb815080ef0424112837d035501d628d833c80e306bc09a803a80db0bb4083406185de041a02ec2f1020d00f601e8106808b0114083405b87560c3a02ac3ab01bd00fe1ee807a8073158403d403582ea0002017c3e504cd009605586a2804715d4075401f8a3e069a00dc453035d006600d838d0031006e07980190322005400d813101b2058c0b980190986001408d401b8036058c0b98019085e12ec08d807f000a03640898081060a1314251803a803700640b980a900c9006600d8139025a003c00a83571d4a026400c8565090601fc3dd819d05fa2ec43388e3b1d7600ea00dc1af00fe03cc01d8205002900660328007800e0062008c2bb020d001e00381270022006c10884928037006c2af801f027a009411c401f8022041c00d8025024e14fc003808d0b3a157c35b8593047204544c48035007200fc458802309de007c1d2802f153e100a01fc55f011a001c29f8025024e00442ce85931be2006c35b8239022a041c01a803913120fa411d803f014215640a0839f02121dcc5d982a5157e15643b98598807f157c04680070a7e009409380110b3a164c00d86b70472045408380350072028475b4039801e0fdc00f83a5005d00d60ce8015035e062c09680388023009409380070b3a12440ce81af002237c435b823b01b202040c980f28023124400a8025024e06bc0af84c50e2a001c0ce801117ae198c2fe8035031d006e01281270796006c24880ba806b28f403f401b800e11fc00d906704a6331a00dc03f020e160409380070b3a157c02a807b00b60174301801b0b22124c12980070abe154c106401b804a14fc2ce8149024e001c04686b7006a0e7c2a98141003604243d1841b093d00d60128127011a00d202ec59d00aa02341f38025000e049c29f807b0ab6041c1e58391033a00540d780398da600e202dc05500f6041c2c0853f011a053c0128127011a16742af860300b600d60d780110069016e0128127073e154c0bb403f800e2e0c01f8055880a3b9201fc0071706049c29f85cd064a041c0cc8492804b006402880248037208c00d8b19155636ac3e5401b801e156c00d84ef007e235c3ae8945123612cc08e403f801e156c01f805512f22a0405287a680ab077451e85f90cbe01544c98cc30f1d015625986b300aa1f4201fc84b16720dbc4d0401b801e00fc09a805b109622340ee801b03e21e2a02dc4ab0ab60154361876480ab156c08e885907723dea01fc4ab001e) (ReplayFast.packedGroup 5 0x440038027005a001400d80130046000c004800d18fe002c26480008017002c0fa806f05ce0a5c6528c6518a200a404180b90b8a16b4086810f04ae306c649400d8762132400082e68013000c009809e8007002c00480050036184c00d8c510006008c009894318fe426c00e87a2800b006c009800300860034022803d002a018402e8023001e027c16889431f1e12ec6cd81610836001412b400f80361d8400980010d4e01bc1738d3f1a1a0a5c1d880831b3204ac4ba400d8036000c0104001801601ac01780008017000c011801b002600b40138021000e002c3ce83c1002e053412b90b90c9a18b4006400b804202ac0078019003e0094005802b0ec10086055801d00a6008467a401786e20f0412080308017005c0054031802e015a017c017052900061068000804b005c3b94021802e4222002c005134d0056000849100020e7c00b8001002a0e5c084401580020e5c0008d770006008468880150eda00940198dde804b0004001848d002e00543ae876112861dcc09a8d9e8043000c055401d802e042200cc001002e0e5c39940178002154c0008017003a006c00180ab0922314400c80450fc900660008491002e006c00180ab00321d7200bc0010006006c029801d0922001c03c800f005a1e7401280170046008418b87ff0e1a00bc713894307620b9c04f4023891a000200ec001092200040bc80010046006c0018007004a00b400b8031013a1e74246802100fa0c5c3af8237005e250c00e403380fa0ce2018c0010036000c055801982020004001801b015600b46288b8f0a6e017400c8d0d07062d3c17d806b19fe04cc0ac402380021244000848d0046006c0018053015605043e640238002123400d80030156014c5c782370e1a12f40ea8ccb1aaa2f4401a8c510046389c0728d1112860174023402f84e600b62448000805701f40f04027872e0002010c00100060e7c6c7401f808a314200ec001091212342d281410b1632940ea86ee80370e7c000401780020e5c40e8491002e01a440b801b003a007c01c80ad0305007e00387d9104e000c40c800109220e5c40e807d0e1218f431c865f0c9e08545d687f301e2387200ec001003612340038017023e0e5c001800f073e124400280110912009400e804500ba230c47784b30e9d00760a08003015631441e88c7e80370b84000401998a2018468740178002047c2a9801580020e7c00180ab1a85004e24880008023154c000400d9946365c0b28dc2801721640a2876c8003000c01d80f3001a0004005812f01b1002e008800f001610c403f401181e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27077 : (runProg 6 (evenMask 217) (s27077,get4 s27077 0) p27077).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [57] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  intro h8 h14 h15 h23 h28 h30 h64 h68 h75 h78 h84 h90 h93 h104 h107 h108 h116 h117 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s27077 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4929 u14 14) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1365 u28 28),(R Z5372 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2437,(R Z6516 u104 104),Z2437,Z2437⟩,Z3574⟩,⟨⟨(R u8 (R u7 Z344 7) 8),(R (R Z5006 u14 14) u78 78),(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨Z1644,(R (R Z5517 u93 93) u117 117),Z1644,Z1644⟩,⟨Z2665,(R Z6798 u68 68),Z2665,Z2665⟩,Z3835⟩,⟨⟨(R (R Z805 u72 72) u78 78),(R (R Z5102 u84 84) u93 93),(R (R Z805 u72 72) u78 78),(R (R Z805 u72 72) u78 78)⟩,⟨(R (R Z1894 u5 5) u39 39),Z5730,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u121 Z2952 121),(R Z7090 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4256 u90 90)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z5256,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6084 u104 104),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u126 Z3209 126),(R Z7469 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4756 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4947 u14 14) u78 78) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1443 u90 90),(R Z5406 u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2484,Z6600,Z2484,Z2484⟩,Z3619⟩,⟨⟨(R Z462 u14 14),(R (R Z5034 u14 14) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u65 Z1692 65),(R Z5564 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2740,(R (R Z6834 u68 68) u104 104),Z2740,Z2740⟩,Z3878⟩,⟨⟨(R u65 Z851 65),(R Z5136 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1949,Z5817,Z1949,Z1949⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7164 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4416 u93 93)⟩,⟨⟨Z1116,(R Z5294 u117 117),Z1116,Z1116⟩,⟨(R u108 Z2279 108),Z6244,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u126 Z3294 126),(R Z7530 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩,Z4812⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R (R Z4966 u14 14) u78 78) u93 93),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1560,(R Z5430 u93 93),Z1560,Z1560⟩,⟨(R u121 Z2548 121),(R (R Z6721 u28 28) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3715⟩,⟨⟨Z551,(R (R Z5056 u14 14) u78 78),Z551,Z551⟩,⟨Z1743,Z5636,Z1743,Z1743⟩,⟨(R u126 Z2816 126),(R (R Z6877 u68 68) u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4044⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5171 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2022 71),(R Z5858 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7250 u28 28) u75 75),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,Z4572⟩,⟨⟨(R u71 Z1171 71),(R Z5325 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2342,Z6316,Z2342,Z2342⟩,⟨Z3412,(R Z7673 u104 104),Z3412,Z3412⟩,Z4867⟩⟩,⟨⟨⟨(R u71 Z327 71),(R (R Z4986 u14 14) u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1605 u93 93),Z5468,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2611,(R (R Z6751 u68 68) u75 75),Z2611,Z2611⟩,Z3782⟩,⟨⟨(R Z651 u93 93),(R (R Z5075 u84 84) u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R (R Z1791 u3 3) u39 39) u43 43),Z5685,(R (R (R Z1791 u3 3) u39 39) u43 43),(R (R (R Z1791 u3 3) u39 39) u43 43)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6994 u28 28),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R (R Z4104 u14 14) u78 78)⟩,⟨⟨Z973,(R Z5202 u90 90),Z973,Z973⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5984 u68 68),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7413 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R (R Z4735 u14 14) u78 78) u90 90)⟩,⟨⟨(R u57 Z1248 57),(R Z5346 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2386 126),Z6416,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3512,(R Z7748 u28 28),Z3512,Z3512⟩,(R (R (R Z4909 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4933 u14 14) u78 78) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1376,(R Z5377 u90 90),Z1376,Z1376⟩,⟨Z2441,(R Z6536 u28 28),Z2441,Z2441⟩,Z3589⟩,⟨⟨(R u1 Z398 1),(R (R Z5011 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1652,(R Z5530 u93 93),Z1652,Z1652⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z6808 u28 28) u68 68),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3860⟩,⟨⟨(R (R Z810 u72 72) u78 78),(R (R Z5107 u84 84) u93 93),(R (R Z810 u72 72) u78 78),(R (R Z810 u72 72) u78 78)⟩,⟨Z1919,Z5742,Z1919,Z1919⟩,⟨(R u121 Z2957 121),(R Z7123 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4294 u90 90)⟩,⟨⟨Z1082,Z5262,Z1082,Z1082⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6108,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R Z3232 u64 64),Z7495,(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z4768 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4952 u14 14) u78 78) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1458,(R (R Z5413 u90 90) u117 117),Z1458,Z1458⟩,⟨(R Z2504 u104 104),(R Z6654 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3649⟩,⟨⟨(R Z488 u78 78),(R (R (R Z5038 u14 14) u78 78) u117 117),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u65 Z1700 65),(R Z5571 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2772,(R (R Z6842 u28 28) u68 68),Z2772,Z2772⟩,Z3882⟩,⟨⟨Z864,(R Z5142 u84 84),Z864,Z864⟩,⟨Z1968,(R Z5824 u117 117),Z1968,Z1968⟩,⟨(R u57 Z3019 57),(R (R Z7192 u28 28) u75 75),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4464⟩,⟨⟨Z1123,Z5301,Z1123,Z1123⟩,⟨(R u108 Z2294 108),Z6260,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7578 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩,(R Z4825 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4971 u14 14) u78 78) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1584,(R Z5439 u117 117),Z1584,Z1584⟩,⟨Z2570,(R Z6734 u68 68),Z2570,Z2570⟩,Z3754⟩,⟨⟨Z584,(R Z5060 u84 84),Z584,Z584⟩,⟨Z1755,(R Z5649 u117 117),Z1755,Z1755⟩,⟨(R (R (R Z2848 u23 23) u39 39) u56 56),(R Z6903 u75 75),(R (R (R Z2848 u23 23) u39 39) u56 56),(R (R (R Z2848 u23 23) u39 39) u56 56)⟩,(R (R (R Z4060 u14 14) u78 78) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5177 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2083,Z5918,Z2083,Z2083⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z7267 u75 75) u104 104),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,Z4624⟩,⟨⟨Z1182,(R (R Z5332 u90 90) u93 93),Z1182,Z1182⟩,⟨Z2347,Z6340,Z2347,Z2347⟩,⟨Z3427,(R (R Z7692 u28 28) u104 104),Z3427,Z3427⟩,Z4888⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z4991 u14 14) u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5490 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2634 u52 52),(R (R Z6758 u68 68) u75 75),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3787⟩,⟨⟨(R u71 Z745 71),(R (R Z5080 u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1818,Z5693,Z1818,Z1818⟩,⟨(R u57 Z2939 57),(R Z7022 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4120 u14 14) u78 78)⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R Z5207 u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2141,(R (R Z5992 u28 28) u68 68),Z2141,Z2141⟩,⟨(R u126 Z3195 126),Z7437,(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z4739 u14 14) u78 78)⟩,⟨⟨(R (R Z1282 u90 90) u93 93),(R Z5351 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2401,Z6448,Z2401,Z2401⟩,⟨Z3524,(R (R Z7762 u28 28) u104 104),Z3524,Z3524⟩,(R (R (R Z4914 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z4938 u14 14) u78 78) u90 90) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1390 u75 75),(R Z5391 u90 90),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2454,(R Z6558 u28 28),Z2454,Z2454⟩,Z3608⟩,⟨⟨(R u65 Z422 65),(R (R Z5016 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1656,(R (R Z5538 u93 93) u117 117),Z1656,Z1656⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6818 u68 68),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3864⟩,⟨⟨(R u1 Z821 1),(R (R Z5113 u84 84) u93 93),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1923 u117 117),(R Z5749 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2961 121),(R (R Z7132 u28 28) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4364⟩,⟨⟨(R Z1098 u30 30),Z5272,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6136,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3257,(R Z7512 u28 28),Z3257,Z3257⟩,(R Z4789 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4956 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1470 u30 30),(R Z5420 u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2515 57),(R Z6680 u104 104),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3672⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R (R Z5043 u14 14) u78 78) u117 117),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1706,(R (R Z5583 u93 93) u117 117),Z1706,Z1706⟩,⟨(R u62 Z2789 62),(R Z6848 u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3886⟩,⟨⟨Z877,(R Z5150 u84 84),Z877,Z877⟩,⟨(R Z1973 u104 104),(R Z5833 u117 117),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z3031 57),(R (R Z7205 u28 28) u75 75),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4510⟩,⟨⟨Z1127,(R Z5308 u117 117),Z1127,Z1127⟩,⟨Z2300,Z6292,Z2300,Z2300⟩,⟨Z3322,(R (R Z7592 u28 28) u104 104),Z3322,Z3322⟩,(R Z4834 u117 117)⟩⟩,⟨⟨⟨Z292,(R (R (R (R Z4975 u14 14) u78 78) u93 93) u117 117),Z292,Z292⟩,⟨Z1589,Z5449,Z1589,Z1589⟩,⟨(R Z2584 u52 52),(R (R Z6738 u28 28) u68 68),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3760⟩,⟨⟨(R (R Z593 u68 68) u75 75),(R Z5066 u84 84),(R (R Z593 u68 68) u75 75),(R (R Z593 u68 68) u75 75)⟩,⟨Z1759,Z5658,Z1759,Z1759⟩,⟨(R u120 Z2858 120),(R Z6936 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R (R Z4074 u14 14) u78 78)⟩,⟨⟨(R (R Z940 u3 3) u23 23),(R (R Z5189 u84 84) u117 117),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨(R u57 Z2102 57),(R (R Z5962 u68 68) u75 75),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u108 Z3116 108),Z7326,(R u108 Z3116 108),(R u108 Z3116 108)⟩,Z4666⟩,⟨⟨(R u120 Z1212 120),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u62 Z2356 62),(R Z6364 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3439,(R Z7713 u104 104),Z3439,Z3439⟩,(R Z4894 u117 117)⟩⟩,⟨⟨⟨(R u8 (R u7 Z336 7) 8),(R (R Z4996 u14 14) u78 78),(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨Z1635,(R Z5495 u117 117),Z1635,Z1635⟩,⟨(R u116 Z2645 116),(R (R Z6783 u28 28) u68 68),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3805⟩,⟨⟨Z758,(R (R Z5086 u84 84) u90 90),Z758,Z758⟩,⟨Z1831,Z5701,Z1831,Z1831⟩,⟨(R u57 Z2943 57),Z7056,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4152 u84 84)⟩,⟨⟨(R (R Z1044 u5 5) u23 23),Z5220,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R Z2160 u44 44),(R Z6004 u68 68),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u126 Z3200 126),(R Z7445 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R (R Z4744 u14 14) u78 78)⟩,⟨⟨(R Z1312 u28 28),(R Z5361 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2428 107),(R Z6476 u104 104),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3534,(R Z7782 u104 104),Z3534,Z3534⟩,(R (R (R Z4920 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4942 u14 14) u78 78) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1426,(R Z5397 u90 90),Z1426,Z1426⟩,⟨(R (R Z2477 u44 44) u64 64),Z6576,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3614⟩,⟨⟨Z440,(R (R Z5029 u14 14) u78 78),Z440,Z440⟩,⟨(R u1 Z1663 1),(R Z5550 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2726,(R (R Z6829 u28 28) u68 68),Z2726,Z2726⟩,Z3874⟩,⟨⟨(R u65 Z843 65),(R Z5121 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1931,(R Z5775 u117 117),Z1931,Z1931⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7147 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4392 u93 93)⟩,⟨⟨Z1105,Z5285,Z1105,Z1105⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z6200 u75 75),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3261,(R Z7523 u28 28),Z3261,Z3261⟩,(R Z4798 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4961 u14 14) u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),(R Z5425 u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨(R u121 Z2535 121),(R Z6716 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3708⟩,⟨⟨(R (R (R Z519 u3 3) u15 15) u43 43),(R (R Z5049 u14 14) u78 78),(R (R (R Z519 u3 3) u15 15) u43 43),(R (R (R Z519 u3 3) u15 15) u43 43)⟩,⟨Z1723,Z5612,Z1723,Z1723⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z6858 u68 68) u104 104),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z4010⟩,⟨⟨Z884,(R Z5156 u84 84),Z884,Z884⟩,⟨(R u71 Z2016 71),(R Z5843 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3048 121),(R Z7232 u75 75),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4540 u117 117)⟩,⟨⟨(R u71 Z1163 71),(R Z5320 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2310,Z6304,Z2310,Z2310⟩,⟨Z3333,(R Z7633 u28 28),Z3333,Z3333⟩,Z4854⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z4981 u14 14) u78 78),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R Z1601 u93 93),Z5458,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u116 Z2590 116),(R (R Z6743 u68 68) u104 104),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3775⟩,⟨⟨Z638,(R Z5071 u84 84),Z638,Z638⟩,⟨Z1763,Z5666,Z1763,Z1763⟩,⟨(R Z2877 u117 117),(R Z6972 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R (R Z4084 u14 14) u78 78)⟩,⟨⟨(R Z966 u84 84),(R Z5196 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2117 121),(R Z5972 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7383 u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4716 u117 117)⟩,⟨⟨Z1235,(R Z5341 u90 90),Z1235,Z1235⟩,⟨(R Z2370 u14 14),Z6400,(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3500,(R (R Z7736 u28 28) u104 104),Z3500,Z3500⟩,(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u8 (R u7 Z340 7) 8),(R (R Z5001 u14 14) u78 78),(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨Z1640,(R Z5505 u117 117),Z1640,Z1640⟩,⟨Z2651,(R (R Z6788 u68 68) u104 104),Z2651,Z2651⟩,Z3822⟩,⟨⟨Z790,(R Z5096 u84 84),Z790,Z790⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5711,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u57 Z2947 57),(R Z7077 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4212⟩,⟨⟨Z1050,(R (R Z5231 u93 93) u117 117),Z1050,Z1050⟩,⟨(R u108 Z2173 108),(R (R Z6012 u68 68) u104 104),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3204 126),(R Z7450 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R Z4749 u14 14) u78 78)⟩,⟨⟨Z1358,(R Z5366 u90 90),Z1358,Z1358⟩,⟨(R u107 Z2432 107),Z6498,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3568,(R (R Z4924 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4930 u14 14) u78 78),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1368,(R Z5374 u90 90),Z1368,Z1368⟩,⟨(R u107 Z2438 107),Z6524,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3575⟩,⟨⟨(R u1 Z389 1),(R (R Z5007 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1646,(R Z5519 u93 93),Z1646,Z1646⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6800 u68 68),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3854⟩,⟨⟨(R (R Z806 u72 72) u78 78),(R (R Z5103 u84 84) u93 93),(R (R Z806 u72 72) u78 78),(R (R Z806 u72 72) u78 78)⟩,⟨Z1898,Z5736,Z1898,Z1898⟩,⟨(R u121 Z2953 121),Z7096,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4264 u90 90)⟩,⟨⟨Z1076,Z5257,Z1076,Z1076⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6092,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u126 Z3210 126),(R Z7474 u104 104),(R u126 Z3210 126),(R u126 Z3210 126)⟩,(R Z4758 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5407 u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u108 Z2487 108),(R Z6610 u104 104),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3620⟩,⟨⟨Z470,(R (R Z5035 u14 14) u78 78),Z470,Z470⟩,⟨(R u65 Z1694 65),(R Z5565 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2741,(R (R Z6839 u28 28) u68 68),Z2741,Z2741⟩,Z3879⟩,⟨⟨(R u65 Z853 65),(R Z5137 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1950,Z5818,Z1950,Z1950⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7176 u75 75),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4422⟩,⟨⟨Z1118,Z5296,Z1118,Z1118⟩,⟨(R u108 Z2281 108),Z6248,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7547 u104 104),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩,(R Z4813 u93 93)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R (R Z4967 u14 14) u78 78) u93 93),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1566,Z5435,Z1566,Z1566⟩,⟨(R Z2556 u117 117),(R Z6725 u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3733⟩,⟨⟨Z557,(R (R Z5057 u84 84) u90 90),Z557,Z557⟩,⟨Z1744,Z5637,Z1744,Z1744⟩,⟨(R u126 Z2818 126),Z6893,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R (R Z4052 u14 14) u78 78) u84 84)⟩,⟨⟨(R Z913 u84 84),(R Z5172 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2023 71),(R Z5859 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3059 121),(R (R (R Z7252 u28 28) u75 75) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4582⟩,⟨⟨(R u71 Z1172 71),(R Z5326 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2344,Z6322,Z2344,Z2344⟩,⟨Z3422,(R Z7688 u28 28),Z3422,Z3422⟩,Z4881⟩⟩,⟨⟨⟨(R u71 Z328 71),(R (R (R Z4987 u14 14) u78 78) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1606,Z5481,Z1606,Z1606⟩,⟨Z2613,(R (R Z6753 u68 68) u75 75),Z2613,Z2613⟩,Z3783⟩,⟨⟨(R u71 Z733 71),(R (R Z5076 u84 84) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u107 Z1805 107),Z5686,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z6995 u28 28),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,(R (R (R Z4108 u14 14) u78 78) u117 117)⟩,⟨⟨Z976,(R Z5203 u90 90),Z976,Z976⟩,⟨(R u121 Z2126 121),(R Z5986 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3181 62),(R Z7424 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R (R Z4736 u14 14) u78 78)⟩,⟨⟨(R u57 Z1254 57),(R Z5347 u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u126 Z2388 126),Z6428,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3519,(R (R Z7749 u28 28) u104 104),Z3519,Z3519⟩,(R (R (R Z4910 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4935 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1378,(R Z5380 u90 90),Z1378,Z1378⟩,⟨(R u107 Z2444 107),(R Z6542 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3591⟩,⟨⟨(R u1 Z405 1),(R (R Z5013 u14 14) u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1653,(R Z5532 u93 93),Z1653,Z1653⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6810 u68 68),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3861⟩,⟨⟨Z811,(R (R Z5108 u84 84) u93 93),Z811,Z811⟩,⟨(R Z1920 u117 117),(R Z5743 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2958 121),(R Z7128 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4296 u90 90)⟩,⟨⟨Z1083,(R Z5264 u117 117),Z1083,Z1083⟩,⟨(R u107 (R Z2241 u75 75) 107),Z6114,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨(R Z3233 u64 64),Z7501,(R Z3233 u64 64),(R Z3233 u64 64)⟩,Z4777⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4953 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1461,(R (R Z5414 u90 90) u117 117),Z1461,Z1461⟩,⟨Z2507,(R Z6656 u104 104),Z2507,Z2507⟩,Z3656⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z5040 u14 14) u78 78),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u65 Z1701 65),(R (R Z5573 u93 93) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2777 62),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3883⟩,⟨⟨Z866,(R (R Z5144 u84 84) u117 117),Z866,Z866⟩,⟨Z1969,Z5827,Z1969,Z1969⟩,⟨(R u57 Z3020 57),(R (R Z7197 u75 75) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4472⟩,⟨⟨Z1124,Z5302,Z1124,Z1124⟩,⟨Z2295,Z6272,Z2295,Z2295⟩,⟨(R u126 Z3306 126),Z7582,(R u126 Z3306 126),(R u126 Z3306 126)⟩,Z4826⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4972 u14 14) u78 78) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1585,Z5441,Z1585,Z1585⟩,⟨Z2579,(R Z6735 u68 68),Z2579,Z2579⟩,Z3756⟩,⟨⟨(R u108 Z585 108),(R Z5062 u84 84),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1756,Z5652,Z1756,Z1756⟩,⟨(R (R (R Z2850 u23 23) u39 39) u56 56),(R Z6905 u75 75),(R (R (R Z2850 u23 23) u39 39) u56 56),(R (R (R Z2850 u23 23) u39 39) u56 56)⟩,(R (R Z4064 u14 14) u78 78)⟩,⟨⟨Z917,(R Z5181 u84 84),Z917,Z917⟩,⟨(R u57 Z2089 57),(R Z5956 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z7278 u75 75) u104 104),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,Z4632⟩,⟨⟨Z1193,(R (R Z5333 u90 90) u93 93),Z1193,Z1193⟩,⟨Z2348,Z6348,Z2348,Z2348⟩,⟨Z3428,Z7699,Z3428,Z3428⟩,(R Z4890 u117 117)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z4992 u14 14) u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5492,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2635 u52 52),(R (R (R Z6759 u68 68) u75 75) u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3789⟩,⟨⟨(R u71 Z746 71),(R (R Z5081 u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1819,Z5696,Z1819,Z1819⟩,⟨(R u57 Z2940 57),(R Z7042 u75 75),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z5211,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2143,(R Z5994 u68 68),Z2143,Z2143⟩,⟨(R u126 Z3197 126),Z7438,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4740 u14 14) u78 78)⟩,⟨⟨Z1296,(R Z5355 u90 90),Z1296,Z1296⟩,⟨Z2404,Z6452,Z2404,Z2404⟩,⟨Z3528,Z7769,Z3528,Z3528⟩,(R (R (R Z4915 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4939 u14 14) u78 78) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1391 u75 75),(R Z5392 u90 90),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2458,(R Z6560 u28 28),Z2458,Z2458⟩,Z3609⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5017 u14 14) u78 78) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1657,(R Z5540 u93 93),Z1657,Z1657⟩,⟨(R u116 (R Z2716 u84 84) 116),(R (R Z6819 u28 28) u68 68),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3866⟩,⟨⟨(R u1 Z823 1),(R (R Z5114 u84 84) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1924,Z5752,Z1924,Z1924⟩,⟨(R u121 Z2962 121),(R Z7134 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4372 u93 93)⟩,⟨⟨(R Z1102 u30 30),(R Z5273 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z6172 u75 75),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3258,Z7516,Z3258,Z3258⟩,(R Z4793 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4958 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1471 u30 30),(R Z5421 u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 Z2518 57),(R Z6688 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3675⟩,⟨⟨Z496,(R (R Z5045 u14 14) u78 78),Z496,Z496⟩,⟨Z1712,(R Z5586 u93 93),Z1712,Z1712⟩,⟨(R u62 Z2790 62),(R Z6849 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z3974 u14 14) u78 78)⟩,⟨⟨Z878,(R Z5151 u84 84),Z878,Z878⟩,⟨(R Z1974 u104 104),(R Z5834 u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z3033 57),(R (R Z7217 u28 28) u75 75),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4524⟩,⟨⟨Z1128,(R Z5309 u117 117),Z1128,Z1128⟩,⟨Z2302,Z6293,Z2302,Z2302⟩,⟨Z3323,Z7606,Z3323,Z3323⟩,Z4837⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),(R (R (R Z4977 u14 14) u78 78) u93 93),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1597,(R Z5450 u117 117),Z1597,Z1597⟩,⟨Z2585,(R Z6740 u68 68),Z2585,Z2585⟩,Z3762⟩,⟨⟨Z599,(R Z5067 u84 84),Z599,Z599⟩,⟨Z1760,(R Z5659 u117 117),Z1760,Z1760⟩,⟨(R u120 Z2859 120),Z6939,(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R (R Z4076 u14 14) u78 78)⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R Z5193 u90 90),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R Z2105 u43 43),(R (R Z5964 u68 68) u75 75),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z7337,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩,Z4668⟩,⟨⟨(R u120 Z1217 120),(R (R Z5338 u90 90) u93 93),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u62 Z2360 62),Z6368,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3443,(R Z7718 u104 104),Z3443,Z3443⟩,(R Z4899 u117 117)⟩⟩,⟨⟨⟨(R u8 (R u7 Z337 7) 8),(R (R Z4997 u14 14) u78 78),(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨Z1637,Z5498,Z1637,Z1637⟩,⟨(R u116 Z2646 116),(R Z6785 u68 68),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3806⟩,⟨⟨(R u8 Z775 8),(R (R Z5087 u84 84) u90 90),(R u8 Z775 8),(R u8 Z775 8)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5703 u117 117),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u57 Z2944 57),Z7071,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4162 u84 84)⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R Z5224 u93 93),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z2161,(R Z6006 u68 68),Z2161,Z2161⟩,⟨(R u126 Z3201 126),(R Z7446 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R (R Z4745 u14 14) u78 78)⟩,⟨⟨(R (R Z1314 u28 28) u30 30),(R Z5362 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2429,Z6484,Z2429,Z2429⟩,⟨Z3563,(R Z7803 u104 104),Z3563,Z3563⟩,(R (R (R Z4921 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4944 u14 14) u78 78) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1427,(R (R Z5399 u90 90) u117 117),Z1427,Z1427⟩,⟨(R (R Z2479 u44 44) u64 64),Z6580,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3615⟩,⟨⟨Z450,(R (R Z5030 u14 14) u78 78),Z450,Z450⟩,⟨(R u1 Z1668 1),(R Z5560 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2729,(R Z6831 u68 68),Z2729,Z2729⟩,Z3875⟩,⟨⟨(R u65 Z845 65),(R (R Z5123 u84 84) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1936,Z5777,Z1936,Z1936⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7152,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4404 u93 93)⟩,⟨⟨Z1110,Z5286,Z1110,Z1110⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z6212 u75 75),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R u126 Z3291 126),(R Z7524 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩,(R Z4799 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4962 u14 14) u78 78) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1553,(R Z5426 u93 93),Z1553,Z1553⟩,⟨(R u121 Z2541 121),(R Z6717 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3710⟩,⟨⟨Z546,(R (R Z5050 u14 14) u78 78),Z546,Z546⟩,⟨Z1724,(R Z5628 u117 117),Z1724,Z1724⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6862 u68 68),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z4022⟩,⟨⟨Z897,(R Z5165 u84 84),Z897,Z897⟩,⟨(R u71 Z2018 71),Z5845,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3055 121),(R Z7242 u75 75),(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4548⟩,⟨⟨(R u71 Z1165 71),(R Z5321 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2313,(R Z6310 u28 28),Z2313,Z2313⟩,⟨Z3337,Z7637,Z3337,Z3337⟩,(R Z4855 u117 117)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R Z4983 u14 14) u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1602 u93 93),(R Z5460 u117 117),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2596,(R Z6745 u68 68),Z2596,Z2596⟩,Z3776⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5072 u84 84),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1764,Z5670,Z1764,Z1764⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z6982 u28 28),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,(R (R Z4092 u14 14) u78 78)⟩,⟨⟨(R Z967 u84 84),(R Z5197 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2119 121),(R Z5974 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7401 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4732⟩,⟨⟨(R u57 Z1239 57),(R Z5342 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2377 126),Z6404,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3501,(R Z7741 u28 28),Z3501,Z3501⟩,(R (R (R Z4906 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u8 (R u7 Z341 7) 8),(R (R Z5002 u14 14) u78 78),(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨Z1641,Z5508,Z1641,Z1641⟩,⟨Z2655,(R Z6794 u68 68),Z2655,Z2655⟩,Z3823⟩,⟨⟨Z791,(R Z5097 u84 84),Z791,Z791⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5713 u117 117),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u57 Z2948 57),Z7082,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4216⟩,⟨⟨(R Z1072 u117 117),(R Z5233 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u108 Z2175 108),(R Z6020 u68 68),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3206 126),(R Z7452 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R Z4750 u14 14) u78 78)⟩,⟨⟨Z1360,(R Z5367 u90 90),Z1360,Z1360⟩,⟨(R u107 Z2433 107),Z6500,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3569,(R (R Z4925 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4931 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1369,(R Z5375 u90 90),Z1369,Z1369⟩,⟨(R u107 Z2439 107),Z6532,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3578⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5008 u14 14) u78 78) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1649,(R Z5524 u93 93),Z1649,Z1649⟩,⟨(R u116 Z2694 116),(R (R Z6801 u68 68) u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3858⟩,⟨⟨(R (R Z808 u72 72) u78 78),(R (R Z5104 u84 84) u93 93),(R (R Z808 u72 72) u78 78),(R (R Z808 u72 72) u78 78)⟩,⟨Z1899,(R Z5739 u117 117),Z1899,Z1899⟩,⟨(R u121 Z2954 121),(R Z7102 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4286 u90 90)⟩,⟨⟨Z1077,Z5258,Z1077,Z1077⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6100,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3211,Z7489,Z3211,Z3211⟩,(R Z4762 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4950 u14 14) u78 78) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1445 u84 84),(R (R Z5408 u90 90) u117 117),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u108 Z2493 108),Z6632,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3644⟩,⟨⟨Z481,(R (R Z5036 u14 14) u78 78),Z481,Z481⟩,⟨(R u65 Z1695 65),(R Z5566 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2743,(R (R Z6840 u28 28) u68 68),Z2743,Z2743⟩,Z3880⟩,⟨⟨(R u65 Z854 65),(R Z5138 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1955,Z5821,Z1955,Z1955⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7182 u75 75),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4432⟩,⟨⟨Z1119,Z5298,Z1119,Z1119⟩,⟨(R u108 Z2284 108),Z6252,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u126 Z3303 126),(R Z7552 u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R Z4820 u93 93)⟩⟩,⟨⟨⟨Z161,(R (R (R Z4968 u14 14) u78 78) u93 93),Z161,Z161⟩,⟨(R (R Z1574 u15 15) u23 23),Z5436,(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨Z2560,(R (R Z6726 u68 68) u104 104),Z2560,Z2560⟩,Z3735⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5058 u84 84),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1746,Z5642,Z1746,Z1746⟩,⟨Z2825,Z6895,Z2825,Z2825⟩,(R (R Z4056 u14 14) u78 78)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5174 u84 84) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2041,(R Z5871 u117 117),Z2041,Z2041⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z7254 u28 28) u75 75),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,Z4584⟩,⟨⟨(R u71 Z1174 71),(R (R Z5328 u90 90) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2345,(R Z6330 u104 104),Z2345,Z2345⟩,⟨Z3424,(R Z7689 u28 28),Z3424,Z3424⟩,Z4884⟩⟩,⟨⟨⟨(R u71 Z329 71),(R (R Z4989 u14 14) u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1614,(R Z5484 u117 117),Z1614,Z1614⟩,⟨Z2632,(R (R (R Z6754 u28 28) u68 68) u75 75),Z2632,Z2632⟩,Z3784⟩,⟨⟨(R u71 Z739 71),(R (R Z5077 u84 84) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u107 Z1808 107),Z5688,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u120 (R Z2928 u104 104) 120),(R (R Z6996 u28 28) u104 104),(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩,(R (R Z4114 u14 14) u78 78)⟩,⟨⟨Z982,(R (R Z5204 u90 90) u117 117),Z982,Z982⟩,⟨(R u121 Z2128 121),(R Z5988 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z3191 62),Z7428,(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R (R (R Z4737 u14 14) u78 78) u93 93)⟩,⟨⟨(R u121 Z1276 121),(R (R Z5348 u90 90) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2391 126),(R Z6432 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3521,(R Z7753 u28 28),Z3521,Z3521⟩,(R (R (R Z4911 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4936 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1388 u75 75),(R Z5381 u90 90),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u107 Z2446 107),(R (R Z6550 u28 28) u104 104),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3593⟩,⟨⟨(R u65 Z418 65),(R (R Z5014 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1654,(R Z5534 u93 93),Z1654,Z1654⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6812 u68 68),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3862⟩,⟨⟨(R u1 Z814 1),(R (R Z5109 u84 84) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1921 u117 117),Z5746,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2959 121),(R Z7129 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4306 u90 90)⟩,⟨⟨Z1088,Z5266,Z1088,Z1088⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6131 u28 28),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R Z3234 u64 64),(R Z7502 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩,Z4778⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4954 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1464,(R Z5418 u93 93),Z1464,Z1464⟩,⟨(R u57 Z2509 57),Z6664,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3658⟩,⟨⟨(R Z490 u90 90),(R (R Z5041 u14 14) u78 78),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u65 Z1703 65),(R Z5576 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2780 62),(R (R Z6845 u28 28) u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3884⟩,⟨⟨Z873,(R Z5146 u84 84),Z873,Z873⟩,⟨(R Z1971 u104 104),(R Z5828 u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z3022 57),(R Z7203 u75 75),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4506⟩,⟨⟨Z1125,Z5305,Z1125,Z1125⟩,⟨Z2297,(R Z6276 u104 104),Z2297,Z2297⟩,⟨Z3319,(R Z7588 u28 28),Z3319,Z3319⟩,Z4828⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4973 u14 14) u78 78) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1586,Z5446,Z1586,Z1586⟩,⟨(R Z2581 u52 52),(R Z6736 u68 68),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3757⟩,⟨⟨(R u108 Z588 108),(R Z5063 u84 84),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1757,Z5653,Z1757,Z1757⟩,⟨(R u120 Z2856 120),(R Z6906 u75 75),(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R (R (R Z4068 u14 14) u78 78) u93 93)⟩,⟨⟨Z926,(R Z5182 u84 84),Z926,Z926⟩,⟨(R u57 Z2091 57),(R Z5958 u68 68),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7295,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,Z4644⟩,⟨⟨(R u8 Z1194 8),(R (R Z5334 u90 90) u93 93),(R u8 Z1194 8),(R u8 Z1194 8)⟩,⟨(R u62 Z2351 62),Z6360,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3430,Z7705,Z3430,Z3430⟩,Z4892⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u72 72),(R (R Z4994 u14 14) u78 78),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨Z1633,Z5493,Z1633,Z1633⟩,⟨(R u116 Z2642 116),(R Z6773 u68 68),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3801⟩,⟨⟨(R u71 Z751 71),(R (R Z5082 u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1822,(R Z5698 u117 117),Z1822,Z1822⟩,⟨(R u57 Z2941 57),(R (R Z7043 u28 28) u75 75),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4146 u84 84)⟩,⟨⟨Z1023,Z5216,Z1023,Z1023⟩,⟨(R Z2157 u44 44),(R Z5996 u68 68),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u126 Z3198 126),(R Z7439 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R Z4741 u14 14) u78 78)⟩,⟨⟨(R (R Z1310 u28 28) u30 30),(R Z5357 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R Z2423 u15 15) u39 39) u43 43),(R Z6456 u28 28),(R (R (R Z2423 u15 15) u39 39) u43 43),(R (R (R Z2423 u15 15) u39 39) u43 43)⟩,⟨Z3530,(R Z7771 u104 104),Z3530,Z3530⟩,(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4940 u14 14) u78 78) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1392 u75 75),(R (R Z5393 u90 90) u117 117),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2463,(R Z6566 u28 28),Z2463,Z2463⟩,Z3610⟩,⟨⟨(R u65 Z431 65),(R (R Z5019 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1658,(R Z5541 u93 93),Z1658,Z1658⟩,⟨Z2722,(R Z6823 u68 68),Z2722,Z2722⟩,Z3868⟩,⟨⟨(R u1 Z828 1),(R Z5117 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1925,Z5767,Z1925,Z1925⟩,⟨(R u121 Z2963 121),Z7145,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4378 u93 93)⟩,⟨⟨Z1103,Z5275,Z1103,Z1103⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z6174 u75 75),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3259,(R Z7517 u104 104),Z3259,Z3259⟩,(R Z4794 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4959 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1472 u30 30),(R Z5423 u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2521 57),Z6708,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3677⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R (R Z5046 u14 14) u78 78),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1714,Z5596,Z1714,Z1714⟩,⟨(R u62 Z2792 62),(R Z6850 u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z3976 u14 14) u78 78)⟩,⟨⟨Z879,(R Z5152 u84 84),Z879,Z879⟩,⟨Z1975,(R Z5839 u117 117),Z1975,Z1975⟩,⟨(R u121 Z3045 121),(R Z7221 u75 75),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4528⟩,⟨⟨(R u71 Z1158 71),Z5312,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2306,Z6294,Z2306,Z2306⟩,⟨Z3325,(R Z7613 u104 104),Z3325,Z3325⟩,Z4847⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u78 78),(R (R (R Z4978 u14 14) u78 78) u93 93),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1598,Z5452,Z1598,Z1598⟩,⟨(R Z2586 u52 52),(R Z6741 u68 68),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3763⟩,⟨⟨(R (R (R Z620 u5 5) u14 14) u15 15),(R Z5068 u84 84),(R (R (R Z620 u5 5) u14 14) u15 15),(R (R (R Z620 u5 5) u14 14) u15 15)⟩,⟨Z1761,Z5661,Z1761,Z1761⟩,⟨(R u120 Z2860 120),(R Z6941 u104 104),(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R (R Z4080 u14 14) u78 78)⟩,⟨⟨Z961,(R (R Z5194 u90 90) u93 93),Z961,Z961⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5968 u68 68),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3124,Z7347,Z3124,Z3124⟩,Z4670⟩,⟨⟨(R u120 Z1223 120),(R (R Z5339 u90 90) u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u62 Z2362 62),(R Z6382 u104 104),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3445,(R Z7733 u28 28),Z3445,Z3445⟩,(R Z4900 u117 117)⟩⟩,⟨⟨⟨(R u8 (R u7 Z338 7) 8),(R (R (R Z4998 u14 14) u78 78) u117 117),(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,⟨Z1638,Z5502,Z1638,Z1638⟩,⟨(R u116 Z2647 116),(R Z6786 u68 68),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3813⟩,⟨⟨Z777,(R (R Z5088 u84 84) u93 93),Z777,Z777⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5704 u117 117),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u57 Z2945 57),(R Z7072 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4182 u84 84)⟩,⟨⟨(R (R Z1047 u5 5) u23 23),(R Z5227 u93 93),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨(R Z2162 u44 44),(R Z6008 u68 68),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u126 Z3202 126),(R Z7447 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R (R Z4746 u14 14) u78 78)⟩,⟨⟨Z1341,(R Z5363 u90 90),Z1341,Z1341⟩,⟨Z2430,Z6492,Z2430,Z2430⟩,⟨Z3564,(R Z7809 u104 104),Z3564,Z3564⟩,(R (R Z4922 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4945 u14 14) u78 78) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5402 u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z6584 u104 104),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3616⟩,⟨⟨Z456,(R (R Z5031 u14 14) u78 78),Z456,Z456⟩,⟨(R u1 Z1672 1),(R Z5561 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2732,(R Z6832 u68 68),Z2732,Z2732⟩,Z3876⟩,⟨⟨(R u65 Z847 65),(R Z5133 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1937,Z5782,Z1937,Z1937⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7153 u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4406 u93 93) u117 117)⟩,⟨⟨Z1113,(R Z5288 u117 117),Z1113,Z1113⟩,⟨(R u108 (R u107 Z2277 107) 108),(R (R Z6216 u75 75) u104 104),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7525 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩,Z4800⟩⟩,⟨⟨⟨Z157,(R (R Z4964 u14 14) u78 78),Z157,Z157⟩,⟨Z1554,(R (R Z5427 u93 93) u117 117),Z1554,Z1554⟩,⟨(R u121 Z2542 121),(R Z6719 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3712⟩,⟨⟨Z547,(R (R (R Z5052 u14 14) u78 78) u117 117),Z547,Z547⟩,⟨Z1726,Z5631,Z1726,Z1726⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z6864 u68 68) u104 104),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z4030⟩,⟨⟨Z909,(R (R Z5168 u84 84) u117 117),Z909,Z909⟩,⟨(R u71 Z2019 71),(R Z5848 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R (R Z7248 u28 28) u75 75),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,Z4562⟩,⟨⟨(R u71 Z1167 71),(R Z5322 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2316,(R Z6311 u28 28),Z2316,Z2316⟩,⟨Z3339,(R Z7646 u28 28),Z3339,Z3339⟩,Z4857⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z4984 u14 14) u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1603 u93 93),Z5462,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u116 Z2598 116),(R Z6747 u68 68),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3778⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z5073 u84 84) u90 90),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1765,Z5680,Z1765,Z1765⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z6992 u28 28),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,(R (R Z4094 u14 14) u78 78)⟩,⟨⟨(R Z968 u84 84),(R Z5200 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5976 u68 68),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7403,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R (R Z4733 u14 14) u78 78) u84 84)⟩,⟨⟨(R u57 Z1242 57),(R Z5344 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2380 126),Z6408,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3503,(R Z7742 u28 28),Z3503,Z3503⟩,(R (R (R (R Z4907 u14 14) u78 78) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u8 (R u7 Z342 7) 8),(R (R Z5004 u14 14) u78 78),(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨Z1642,(R Z5513 u93 93),Z1642,Z1642⟩,⟨Z2658,(R Z6795 u68 68),Z2658,Z2658⟩,Z3830⟩,⟨⟨Z794,(R Z5100 u84 84),Z794,Z794⟩,⟨Z1871,Z5715,Z1871,Z1871⟩,⟨(R u121 Z2949 121),Z7084,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4240 u117 117)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z5241,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u108 Z2177 108),(R Z6028 u68 68),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3207 126),Z7461,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4751 u84 84)⟩,⟨⟨(R Z1363 u28 28),(R (R Z5369 u90 90) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2434 107),Z6506,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3570,(R (R Z4926 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4932 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1372,(R Z5376 u90 90),Z1372,Z1372⟩,⟨(R u107 Z2440 107),(R Z6534 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3579⟩,⟨⟨(R u1 Z396 1),(R (R Z5010 u14 14) u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1650,(R Z5527 u93 93),Z1650,Z1650⟩,⟨(R u116 Z2695 116),(R Z6805 u68 68),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3859⟩,⟨⟨(R Z809 u72 72),(R (R Z5105 u84 84) u93 93),(R Z809 u72 72),(R Z809 u72 72)⟩,⟨Z1902,Z5741,Z1902,Z1902⟩,⟨(R u121 Z2955 121),(R Z7118 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4292 u90 90)⟩,⟨⟨Z1079,Z5260,Z1079,Z1079⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6102 u75 75),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3231,(R Z7491 u28 28),Z3231,Z3231⟩,(R (R Z4764 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4951 u14 14) u78 78) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5411 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u108 Z2499 108),(R Z6636 u104 104),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3647⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5037 u14 14) u78 78),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u65 Z1698 65),(R (R Z5568 u93 93) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2744,(R (R Z6841 u28 28) u68 68),Z2744,Z2744⟩,Z3881⟩,⟨⟨(R u65 Z856 65),(R Z5140 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1957,Z5822,Z1957,Z1957⟩,⟨Z3018,(R Z7191 u75 75),Z3018,Z3018⟩,Z4452⟩,⟨⟨Z1121,(R Z5299 u117 117),Z1121,Z1121⟩,⟨(R u108 Z2286 108),(R Z6256 u28 28),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7572,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩,(R (R Z4822 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4969 u14 14) u78 78) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1578 u15 15) u23 23),Z5437,(R (R Z1578 u15 15) u23 23),(R (R Z1578 u15 15) u23 23)⟩,⟨Z2567,(R Z6733 u68 68),Z2567,Z2567⟩,Z3749⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z5059 u84 84) u93 93),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1752,(R Z5648 u117 117),Z1752,Z1752⟩,⟨Z2836,(R Z6896 u104 104),Z2836,Z2836⟩,(R (R (R Z4058 u14 14) u78 78) u90 90)⟩,⟨⟨(R Z915 u90 90),(R Z5176 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u8 Z2048 8),Z5890,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z3071,(R (R Z7256 u28 28) u75 75),Z3071,Z3071⟩,Z4622⟩,⟨⟨(R u71 Z1175 71),(R (R Z5329 u90 90) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2346,(R Z6332 u104 104),Z2346,Z2346⟩,⟨Z3425,(R Z7691 u28 28),Z3425,Z3425⟩,(R Z4885 u117 117)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z4990 u14 14) u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5487,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2633,(R (R Z6756 u68 68) u75 75),Z2633,Z2633⟩,Z3786⟩,⟨⟨(R u71 Z740 71),(R (R Z5078 u84 84) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1814,Z5691,Z1814,Z1814⟩,⟨(R u57 Z2938 57),(R Z7017 u104 104),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4116 u14 14) u78 78)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5206 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2136,(R (R Z5990 u28 28) u68 68),Z2136,Z2136⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7434 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,(R (R Z4738 u14 14) u78 78)⟩,⟨⟨(R u121 Z1277 121),(R Z5350 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2396 u78 78),Z6440,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3522,(R (R Z7754 u28 28) u104 104),Z3522,Z3522⟩,(R (R (R Z4913 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4937 u14 14) u78 78) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1389,(R Z5390 u90 90),Z1389,Z1389⟩,⟨Z2451,(R (R Z6552 u28 28) u104 104),Z2451,Z2451⟩,Z3596⟩,⟨⟨(R u65 Z421 65),(R (R Z5015 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1655,(R Z5536 u93 93),Z1655,Z1655⟩,⟨(R u120 (R u116 Z2704 116) 120),(R (R Z6813 u68 68) u104 104),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3863⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1922 u117 117),(R Z5748 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2960 121),(R Z7130 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4308 u90 90)⟩,⟨⟨Z1095,Z5267,Z1095,Z1095⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z6132 u28 28),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R Z3235 u64 64),Z7503,(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R Z4780 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4955 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1469 u30 30),(R Z5419 u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 Z2512 57),Z6672,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3668⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z5042 u14 14) u78 78),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u65 Z1704 65),(R (R Z5582 u93 93) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2781 62),(R (R Z6847 u28 28) u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3885⟩,⟨⟨Z875,(R Z5147 u84 84),Z875,Z875⟩,⟨(R Z1972 u104 104),Z5831,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z3029 57),(R Z7204 u75 75),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4508⟩,⟨⟨Z1126,Z5306,Z1126,Z1126⟩,⟨Z2299,Z6284,Z2299,Z2299⟩,⟨Z3321,(R Z7589 u28 28),Z3321,Z3321⟩,Z4832⟩⟩,⟨⟨⟨Z247,(R (R (R Z4974 u14 14) u78 78) u93 93),Z247,Z247⟩,⟨Z1588,Z5448,Z1588,Z1588⟩,⟨(R Z2582 u52 52),(R Z6737 u68 68),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3759⟩,⟨⟨(R u108 Z591 108),(R Z5065 u84 84),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1758,Z5655,Z1758,Z1758⟩,⟨(R u120 Z2857 120),Z6926,(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R (R Z4072 u14 14) u78 78)⟩,⟨⟨(R (R Z938 u3 3) u23 23),(R (R Z5188 u84 84) u117 117),(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨(R u57 Z2100 57),(R Z5960 u68 68),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z7301,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,Z4654⟩,⟨⟨(R u8 Z1199 8),(R (R Z5335 u90 90) u93 93),(R u8 Z1199 8),(R u8 Z1199 8)⟩,⟨(R u62 Z2354 62),(R Z6362 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3437,(R Z7707 u104 104),Z3437,Z3437⟩,Z4893⟩⟩,⟨⟨⟨(R u8 (R u7 Z335 7) 8),(R (R Z4995 u14 14) u78 78),(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨Z1634,Z5494,Z1634,Z1634⟩,⟨(R u116 Z2643 116),(R Z6782 u68 68),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3803⟩,⟨⟨(R Z754 u75 75),(R (R Z5083 u84 84) u90 90),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1825,Z5700,Z1825,Z1825⟩,⟨(R u57 Z2942 57),(R Z7046 u75 75),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4150 u84 84)⟩,⟨⟨Z1032,(R Z5218 u117 117),Z1032,Z1032⟩,⟨(R Z2159 u44 44),(R Z6000 u68 68),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u126 Z3199 126),(R Z7444 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R Z4743 u14 14) u78 78)⟩,⟨⟨(R (R Z1311 u28 28) u30 30),(R Z5358 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R (R Z2427 u15 15) u39 39) u43 43),Z6460,(R (R (R Z2427 u15 15) u39 39) u43 43),(R (R (R Z2427 u15 15) u39 39) u43 43)⟩,⟨Z3531,(R Z7777 u104 104),Z3531,Z3531⟩,(R (R (R Z4919 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4941 u14 14) u78 78) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1393 u75 75),(R Z5396 u90 90),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6568 u28 28),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3613⟩,⟨⟨(R Z436 u75 75),(R (R Z5020 u14 14) u78 78),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1659,(R (R Z5547 u93 93) u117 117),Z1659,Z1659⟩,⟨Z2723,(R (R Z6824 u68 68) u104 104),Z2723,Z2723⟩,Z3873⟩,⟨⟨(R u65 Z840 65),(R Z5119 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1928,Z5768,Z1928,Z1928⟩,⟨(R u121 Z2964 121),Z7146,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4390 u93 93)⟩,⟨⟨Z1104,Z5276,Z1104,Z1104⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6192 u75 75),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3260,(R Z7522 u28 28),Z3260,Z3260⟩,(R (R Z4795 u90 90) u117 117)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4960 u14 14) u78 78),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u126 Z1541 126),(R Z5424 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2522 57),(R Z6713 u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3703⟩,⟨⟨(R (R (R Z515 u3 3) u15 15) u43 43),(R (R (R Z5047 u14 14) u78 78) u117 117),(R (R (R Z515 u3 3) u15 15) u43 43),(R (R (R Z515 u3 3) u15 15) u43 43)⟩,⟨Z1715,Z5606,Z1715,Z1715⟩,⟨(R Z2795 u56 56),(R (R Z6851 u68 68) u104 104),(R Z2795 u56 56),(R Z2795 u56 56)⟩,(R Z3978 u84 84)⟩,⟨⟨Z882,(R Z5155 u84 84),Z882,Z882⟩,⟨(R Z1976 u104 104),Z5842,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7227 u75 75),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,Z4536⟩,⟨⟨(R u71 Z1161 71),(R (R Z5313 u90 90) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2308,Z6300,Z2308,Z2308⟩,⟨Z3327,(R Z7618 u104 104),Z3327,Z3327⟩,Z4853⟩⟩,⟨⟨⟨(R Z296 u72 72),(R (R Z4980 u14 14) u78 78),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1600 u93 93),Z5453,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u116 Z2589 116),(R Z6742 u68 68),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3764⟩,⟨⟨(R (R (R Z621 u5 5) u14 14) u15 15),(R (R Z5069 u84 84) u117 117),(R (R (R Z621 u5 5) u14 14) u15 15),(R (R (R Z621 u5 5) u14 14) u15 15)⟩,⟨Z1762,Z5662,Z1762,Z1762⟩,⟨Z2868,Z6965,Z2868,Z2868⟩,(R (R Z4082 u14 14) u78 78)⟩,⟨⟨(R Z964 u84 84),(R Z5195 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2115 121),(R Z5970 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7356 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,Z4704⟩,⟨⟨(R (R Z1229 u72 72) u84 84),(R Z5340 u90 90),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u62 Z2365 62),Z6392,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3446,(R Z7734 u28 28),Z3446,Z3446⟩,(R (R (R Z4904 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u8 (R u7 Z339 7) 8),(R (R Z5000 u14 14) u78 78),(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨Z1639,(R Z5504 u117 117),Z1639,Z1639⟩,⟨(R u116 Z2649 116),(R Z6787 u68 68),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3820⟩,⟨⟨(R u8 Z778 8),(R Z5090 u84 84),(R u8 Z778 8),(R u8 Z778 8)⟩,⟨(R u116 Z1847 116),Z5707,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2946 57),Z7075,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4184 u84 84)⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R Z5229 u93 93),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R u108 Z2164 108),(R (R Z6010 u68 68) u104 104),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3203 126),(R (R Z7448 u28 28) u104 104),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R (R Z4747 u14 14) u78 78) u117 117)⟩,⟨⟨Z1353,(R Z5365 u90 90),Z1353,Z1353⟩,⟨Z2431,(R Z6496 u28 28),Z2431,Z2431⟩,Z3566,(R (R (R Z4923 u14 14) u78 78) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z4946 u14 14) u78 78) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5403 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u108 Z2481 108),Z6592,(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3618⟩,⟨⟨Z460,(R (R (R Z5032 u14 14) u78 78) u117 117),Z460,Z460⟩,⟨(R u65 Z1689 65),(R (R Z5562 u93 93) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2735,(R Z6833 u68 68),Z2735,Z2735⟩,Z3877⟩,⟨⟨(R u65 Z849 65),(R (R Z5134 u84 84) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1945,Z5788,Z1945,Z1945⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7158 u104 104),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨Z1114,Z5292,Z1114,Z1114⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6236,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨(R u126 Z3293 126),(R (R Z7526 u28 28) u104 104),(R u126 Z3293 126),(R u126 Z3293 126)⟩,(R Z4809 u117 117)⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z4965 u14 14) u78 78),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1557,(R Z5429 u93 93),Z1557,Z1557⟩,⟨(R u121 Z2547 121),(R Z6720 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3713⟩,⟨⟨Z548,(R (R (R Z5053 u14 14) u78 78) u117 117),Z548,Z548⟩,⟨Z1729,Z5632,Z1729,Z1729⟩,⟨(R u126 Z2815 126),(R (R Z6869 u68 68) u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4042⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5170 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),Z5852,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3057 121),(R (R Z7249 u28 28) u75 75),(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4570⟩,⟨⟨(R u71 Z1169 71),(R (R Z5323 u90 90) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2325,(R Z6312 u28 28),Z2325,Z2325⟩,⟨Z3341,(R Z7662 u104 104),Z3341,Z3341⟩,Z4858⟩⟩,⟨⟨⟨(R u71 Z326 71),(R (R Z4985 u14 14) u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1604,Z5463,Z1604,Z1604⟩,⟨(R u116 Z2602 116),(R (R Z6750 u68 68) u75 75),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3780⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R (R Z5074 u84 84) u90 90) u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R (R (R Z1787 u3 3) u39 39) u43 43),(R Z5683 u117 117),(R (R (R Z1787 u3 3) u39 39) u43 43),(R (R (R Z1787 u3 3) u39 39) u43 43)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6993 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R (R Z4096 u14 14) u78 78)⟩,⟨⟨Z971,(R Z5201 u90 90),Z971,Z971⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5980 u68 68),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7410,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R (R Z4734 u14 14) u78 78)⟩,⟨⟨(R u57 Z1244 57),(R Z5345 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2382 126),(R Z6412 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3505,(R (R Z7743 u28 28) u104 104),Z3505,Z3505⟩,(R (R (R Z4908 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u8 (R u7 Z343 7) 8),(R (R Z5005 u14 14) u78 78),(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨Z1643,(R Z5515 u93 93),Z1643,Z1643⟩,⟨Z2659,(R (R Z6796 u28 28) u68 68),Z2659,Z2659⟩,Z3833⟩,⟨⟨Z803,(R Z5101 u84 84),Z803,Z803⟩,⟨Z1879,(R Z5728 u117 117),Z1879,Z1879⟩,⟨(R u121 Z2951 121),(R Z7085 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4248⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z5247,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2187,Z6068,Z2187,Z2187⟩,⟨(R u126 Z3208 126),(R Z7463 u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R (R Z4752 u84 84) u90 90)⟩,⟨⟨(R Z1364 u28 28),(R Z5371 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2435,(R Z6514 u104 104),Z2435,Z2435⟩,Z3572,(R (R Z4927 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27077 ok27077)
