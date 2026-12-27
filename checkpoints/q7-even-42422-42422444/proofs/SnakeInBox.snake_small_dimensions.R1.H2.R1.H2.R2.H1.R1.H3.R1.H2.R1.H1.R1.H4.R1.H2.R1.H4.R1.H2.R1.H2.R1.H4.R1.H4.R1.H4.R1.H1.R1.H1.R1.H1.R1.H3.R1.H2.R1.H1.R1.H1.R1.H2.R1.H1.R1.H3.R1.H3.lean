import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s32554 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080980466318344203) (lf 57349) (lf 57349)) (node (lf 125355869642884) (lf 8855473077860397006892) (lf 125355869642884) (lf 125355869642884)) (node (lf 112713566560397) (lf 1130494775062216712) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056413) (lf 7969786148149640167432) (lf 2056413) (lf 2056413))) (node (node (lf 221195) (lf 100059450884120) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 1035953265466703924) (lf 4228259887) (lf 4228259887)) (node (lf 1777753) (lf 1130488178931875862) (lf 1777753) (lf 1777753)) (node (lf 3195179) (lf 7969669061156398088212) (lf 3195179) (lf 3195179))) (node (node (lf 12013707411) (lf 819740897712701468) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 7114276922) (lf 135801968320663) (lf 135801968320663)) (node (lf 1099004218327990436) (lf 1103500666968145956) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3408231) (lf 828753601236353050) (lf 3408231) (lf 3408231))) (node (node (lf 18143888236557) (lf 8855446047466539712540) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235342531) (lf 1008922871206723668) (lf 15235342531) (lf 15235342531)) (node (lf 62129856913489) (lf 134703328591940) (lf 62129856913489) (lf 62129856913489)) (node (lf 1080958476085461003) (lf 909820590197129258) (lf 1080958476085461003) (lf 1080958476085461003)))) (node (node (node (lf 1335429) (lf 1026943867054456843) (lf 1335429) (lf 1335429)) (node (lf 3288653833) (lf 116553870164020) (lf 3288653833) (lf 3288653833)) (node (lf 5302214727) (lf 1130534357481406472) (lf 5302214727) (lf 5302214727)) (node (lf 3350935) (lf 6493920523659648335884) (lf 3350935) (lf 3350935))) (node (node (lf 112710479093893) (lf 954868679756480536) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452263) (lf 864791189785149494) (lf 16040452263) (lf 16040452263)) (node (lf 136354476007636) (lf 137998776467478) (lf 136354476007636) (lf 136354476007636)) (node (lf 3547567) (lf 7453223277486374420500) (lf 3547567) (lf 3547567))) (node (node (lf 117108525670533) (lf 819740899860201500) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576050203) (lf 8855355995265201438784) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108016365720846534) (lf 134701315325990) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3375481) (lf 12348882976) (lf 3375481) (lf 3375481))) (node (node (lf 4228128799) (lf 1035922479140732972) (lf 4228128799) (lf 4228128799)) (node (lf 15369609413) (lf 7114276950) (lf 15369609413) (lf 15369609413)) (node (lf 974899) (lf 138004682096744) (lf 974899) (lf 974899)) (node (lf 123154362794036) (lf 909834889216999492) (lf 123154362794036) (lf 123154362794036)))) (node (node (node (lf 2483101701) (lf 864776894657298456) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532267570048622602) (lf 105560230330420) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12396716473473078755344) (lf 1103489670241091596) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 3244303) (lf 828747003226963980) (lf 3244303) (lf 3244303))) (node (node (lf 1695889) (lf 1080980466318344216) (lf 1695889) (lf 1695889)) (node (lf 132503030833297) (lf 1080963973643943990) (lf 132503030833297) (lf 132503030833297)) (node (lf 712783) (lf 1130534358689366042) (lf 712783) (lf 712783)) (node (lf 3457357) (lf 909808493958610964) (lf 3457357) (lf 3457357))) (node (node (lf 100065692762246) (lf 7822284264148849655836) (lf 100065692762246) (lf 100065692762246)) (node (lf 4362592311) (lf 1080969471202115648) (lf 4362592311) (lf 4362592311)) (node (lf 1630363545429098570) (lf 1130512369932877872) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 100064618266648) (lf 792723701350400036) (lf 100064618266648) (lf 100064618266648))) (node (node (lf 53330676293657) (lf 94565114003500) (lf 53330676293657) (lf 53330676293657)) (node (lf 15503777987) (lf 1035951066443415642) (lf 15503777987) (lf 15503777987)) (node (lf 2056371) (lf 666607517010395144) (lf 2056371) (lf 2056371)) (node (lf 1008906381149601846) (lf 909835983359918150) (lf 1008906381149601846) (lf 1008906381149601846)))) (node (node (node (lf 13221798021) (lf 1008900880973791256) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 123151745466420) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544182333624451366932) (lf 1130494775867523092) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3244315) (lf 792710507210866700) (lf 3244315) (lf 3244315))) (node (node (lf 2214731785) (lf 1080989262411497496) (lf 2214731785) (lf 2214731785)) (node (lf 11437512784544503578662) (lf 112156226453562) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15504023779) (lf 138003205521440) (lf 15504023779) (lf 15504023779)) (node (lf 3342681) (lf 7305658333195195957270) (lf 3342681) (lf 3342681))) (node (node (lf 32437539397651) (lf 954848890023739420) (lf 32437539397651) (lf 32437539397651)) (node (lf 4362477601) (lf 1117004865827684428) (lf 4362477601) (lf 4362477601)) (node (lf 7584211023) (lf 134704671424600) (lf 7584211023) (lf 7584211023)) (node (lf 954848892238331932) (lf 101166210482214) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 8338730055520019054755) (lf 94564040491052) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 1080990361923174502) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986667575) (lf 972852292208558088) (lf 7986667575) (lf 7986667575)) (lf 131948912001035)))) (node (node (node (node (lf 155655) (lf 126450683002891) (lf 155655) (lf 155655)) (node (lf 88859811120685952352403462) (lf 864791188308672564) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886822541) (lf 134702523547656) (lf 130305886822541) (lf 130305886822541)) (node (lf 137455329968348) (lf 972878683709308936) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1269899) (lf 1008906378532012056) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 1117024657037197364) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769431) (lf 1130493676490096662) (lf 66526963769431) (lf 66526963769431)) (node (lf 3309873) (lf 828747003763834900) (lf 3309873) (lf 3309873))) (node (node (lf 14161207443) (lf 954848888547082268) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 123152416636986) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 61029942616135) (lf 1130534359360454692) (lf 61029942616135) (lf 61029942616135)) (node (lf 3441003) (lf 972867685371379744) (lf 3441003) (lf 3441003))) (node (node (lf 1946329101) (lf 8855473069064303984668) (lf 1946329101) (lf 1946329101)) (node (lf 1613893) (lf 8486511196778003169364) (lf 1613893) (lf 1613893)) (node (lf 1657386792662138960) (lf 138001997692998) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 9060171828) (lf 101166881767472) (lf 9060171828) (lf 9060171828)))) (node (node (node (lf 1335431) (lf 1080987064931844192) (lf 1335431) (lf 1335431)) (node (lf 7046832165) (lf 125351036928052) (lf 7046832165) (lf 7046832165)) (node (lf 7449731143) (lf 1130488178260787212) (lf 7449731143) (lf 7449731143)) (node (lf 3211529) (lf 7305577262904345001996) (lf 3211529) (lf 3211529))) (node (node (lf 7526974222789667537028) (lf 1035933474257109016) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7583703087) (lf 9150449851752004452406) (lf 7583703087) (lf 7583703087)) (node (lf 15101305037) (lf 1130494776270176282) (lf 15101305037) (lf 15101305037)) (node (lf 3342661) (lf 6494001592850987663380) (lf 3342661) (lf 3342661))) (node (node (lf 116558232961156) (lf 819740901202378780) (lf 116558232961156) (lf 116558232961156)) (node (lf 483357) (lf 8486457142587358347328) (lf 483357) (lf 483357)) (node (lf 1108016365720617126) (lf 134702523826218) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3473785) (lf 130849266532384) (lf 3473785) (lf 3473785))) (node (node (lf 253979) (lf 819749694074175532) (lf 253979) (lf 253979)) (node (lf 15369543813) (lf 1035951066443415638) (lf 15369543813) (lf 15369543813)) (node (lf 1666396739890462770) (lf 6051162634893771505672) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 126450682724363) (lf 108864000032838) (lf 126450682724363) (lf 126450682724363)))) (node (node (node (lf 4630618117) (lf 1008892084880637976) (lf 4630618117) (lf 4630618117)) (node (lf 94569476931722) (lf 112155958018100) (lf 94569476931722) (lf 94569476931722)) (node (lf 5704933443) (lf 134699570298892) (lf 5704933443) (lf 5704933443)) (node (lf 3195157) (lf 101164465258508) (lf 3195157) (lf 3195157))) (node (node (lf 1302663) (lf 125351037157400) (lf 1302663) (lf 1302663)) (node (lf 1080961229026328720) (lf 8855473083357955145782) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6510223393) (lf 138000118136864) (lf 6510223393) (lf 6510223393)) (node (lf 3244369) (lf 828747003898052630) (lf 3244369) (lf 3244369))) (node (node (lf 13745439023113) (lf 8486367050803601473564) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228309039) (lf 8486529200181396406336) (lf 4228309039) (lf 4228309039)) (node (lf 16175177957) (lf 134701986414640) (lf 16175177957) (lf 16175177957)) (node (lf 5771558919) (lf 972878685588357156) (lf 5771558919) (lf 5771558919))) (node (node (lf 1335331) (lf 864785692495446060) (lf 1335331) (lf 1335331)) (node (lf 13356277897) (lf 126450951569498) (lf 13356277897) (lf 13356277897)) (node (lf 9224480056518695862450) (lf 6051207670890045292552) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1116992772206690358) (lf 118754235842640) (lf 1116992772206690358) (lf 1116992772206690358)))) (node (node (node (lf 319495) (lf 3892740120) (lf 319495) (lf 319495)) (node (lf 130303739125901) (lf 131948912230452) (lf 130303739125901) (lf 130303739125901)) (node (lf 117112149942421) (lf 138001058529300) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211553) (lf 101164465651724) (lf 3211553) (lf 3211553))) (node (node (lf 5436088337) (lf 774704901304713244) (lf 5436088337) (lf 5436088337)) (node (lf 101717107957927) (lf 1117004865827602490) (lf 101717107957927) (lf 101717107957927)) (node (lf 15504007331) (lf 1130494776941264932) (lf 15504007331) (lf 15504007331)) (node (lf 3473755) (lf 7969786155846221561878) (lf 3473755) (lf 3473755))) (node (node (lf 50031738707987) (lf 1008892084881113116) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953567408) (lf 1117004865827717196) (lf 12953567408) (lf 12953567408)) (node (lf 7449960527) (lf 138004682702958) (lf 7449960527) (lf 7449960527)) (node (lf 94567328546860) (lf 7969849215037097885734) (lf 94567328546860) (lf 94567328546860))) (node (node (lf 55528894275619) (lf 1080958476085805100) (lf 55528894275619) (lf 55528894275619)) (node (lf 927853687049044106) (lf 1103458883646619656) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2039929) (lf 6493992579054663139336) (lf 2039929) (lf 2039929)) (lf 1035933476472012864)))) (node (node (node (node (lf 548875) (lf 126452897726554) (lf 548875) (lf 548875)) (node (lf 819750800901554310) (lf 100061598367796) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1062970472097464460) (lf 1130511267736879112) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 3187075) (lf 972852293282758664) (lf 3187075) (lf 3187075))) (node (node (lf 42334217805837) (lf 116553870163992) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702699) (lf 100061329965110) (lf 11879702699) (lf 11879702699)) (node (lf 53332287332377) (lf 134702523662358) (lf 53332287332377) (lf 53332287332377)) (node (lf 3522869) (lf 101165002129428) (lf 3522869) (lf 3522869))) (node (node (lf 1220629) (lf 1035913683047710748) (lf 1220629) (lf 1220629)) (node (lf 12886417590) (lf 1080989262411497530) (lf 12886417590) (lf 12886417590)) (node (lf 108203214782563847118798886) (lf 134702523793446) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3285391) (lf 972868784883023904) (lf 3285391) (lf 3285391))) (node (node (lf 86321998758028) (lf 94561892728876) (lf 86321998758028) (lf 86321998758028)) (node (lf 11953940561512599404548) (lf 9150611997831264501844) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 132507192107185) (lf 1130534361910591562) (lf 132507192107185) (lf 132507192107185)) (node (lf 105557411659787) (lf 96764003221552) (lf 105557411659787) (lf 105557411659787)))) (node (node (node (lf 1597579) (lf 1117015860944044043) (lf 1597579) (lf 1597579)) (node (lf 1333122666856742920) (lf 136347495383092) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 16040714439) (lf 1130493675819008012) (lf 16040714439) (lf 16040714439)) (node (lf 3178765) (lf 666609717644263436) (lf 3178765) (lf 3178765))) (node (node (lf 647185) (lf 112155958018072) (lf 647185) (lf 647185)) (node (lf 7583834161) (lf 8855355989767643299894) (lf 7583834161) (lf 7583834161)) (node (lf 14832738461) (lf 138001058578458) (lf 14832738461) (lf 14832738461)) (node (lf 3260743) (lf 765693307493105684) (lf 3260743) (lf 3260743))) (node (node (lf 47832447000599) (lf 954848888547131420) (lf 47832447000599) (lf 47832447000599)) (node (lf 434221) (lf 1026926274868330560) (lf 434221) (lf 434221)) (node (lf 66528037642343) (lf 1130512369530224682) (lf 66528037642343) (lf 66528037642343)) (node (lf 3416479) (lf 747687703466000420) (lf 3416479) (lf 3416479))) (node (node (lf 10671579287) (lf 864785690750566444) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172895966150788) (lf 125351439925334) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2007251) (lf 5534689829625983565832) (lf 2007251) (lf 2007251)) (node (lf 100059450884103) (lf 111063023288394) (lf 100059450884103) (lf 100059450884103)))) (node (node (node (lf 10000343173) (lf 1080949679992307736) (lf 10000343173) (lf 10000343173)) (node (lf 3288703019) (lf 116554004594740) (lf 3288703019) (lf 3288703019)) (node (lf 14295916691) (lf 1103464382010146836) (lf 14295916691) (lf 14295916691)) (node (lf 3211543) (lf 7453223273088327909388) (lf 3211543) (lf 3211543))) (node (node (lf 1695903) (lf 136347495612440) (lf 1695903) (lf 1695903)) (node (lf 3557187619) (lf 105559156588602) (lf 3557187619) (lf 3557187619)) (node (lf 15101296856) (lf 138001460477984) (lf 15101296856) (lf 15101296856)) (node (lf 3391829) (lf 82470351667222) (lf 3391829) (lf 3391829))) (node (node (lf 48929945346057) (lf 8265060165114212745244) (lf 48929945346057) (lf 48929945346057)) (node (lf 105565935550638) (lf 954875276960628812) (lf 105565935550638) (lf 105565935550638)) (node (lf 15906676909) (lf 138001461477438) (lf 15906676909) (lf 15906676909)) (node (lf 131950455947288) (lf 1071946878650482724) (lf 131950455947288) (lf 131950455947288))) (node (node (lf 11476967587) (lf 8486421102795223040044) (lf 11476967587) (lf 11476967587)) (node (lf 118760544960648) (lf 9150612004428334268512) (lf 118760544960648) (lf 118760544960648)) (node (lf 991351) (lf 675614716265152520) (lf 991351) (lf 991351)) (lf 6040272907))) (node (node (node (lf 1368199) (lf 5771788312) (lf 1368199) (lf 1368199)) (node (lf 792728653582860428) (lf 126450683035700) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002018649834406036) (lf 1130512368053829652) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227943) (lf 909804097522712588) (lf 3227943) (lf 3227943))) (node (node (lf 11879456905) (lf 7527046286976412385308) (lf 11879456905) (lf 11879456905)) (node (lf 135802505339063) (lf 6040502330) (lf 135802505339063) (lf 135802505339063)) (node (lf 1603338648727339076) (lf 138001058660388) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3514795) (lf 101165136936982) (lf 3514795) (lf 3514795))) (node (node (lf 85232590957989897410068490) (lf 1116978477548617756) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033730115) (lf 9150666036628746534988) (lf 5033730115) (lf 5033730115)) (node (lf 132507192058031) (lf 138001460625470) (lf 132507192058031) (lf 132507192058031)) (node (lf 94564040146951) (lf 8781559997477323096102) (lf 94564040146951) (lf 94564040146951))) (node (node (lf 55528894341157) (lf 1080958476085837868) (lf 55528894341157) (lf 55528894341157)) (node (lf 113263322349706) (lf 1103464381204840456) (lf 113263322349706) (lf 113263322349706)) (node (lf 206716307046488) (lf 738665112659066888) (lf 206716307046488) (lf 206716307046488)) (lf 1026932871938015243)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9329000538) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 100062672109620) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465227) (lf 137997836746760) (lf 5436465227) (lf 5436465227)) (node (lf 3252619) (lf 666609712812425228) (lf 3252619) (lf 3252619))) (node (node (lf 81000834017453136398098442) (lf 125351036928024) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11745452199) (lf 1035927976698921014) (lf 11745452199) (lf 11745452199)) (node (lf 12691900407449987481624) (lf 1130514567211335702) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3178813) (lf 6493992585651732906004) (lf 3178813) (lf 3178813))) (node (node (lf 46732801187861) (lf 819740897981153308) (lf 46732801187861) (lf 46732801187861)) (node (lf 136352328261814) (lf 1117024657037197370) (lf 136352328261814) (lf 136352328261814)) (node (lf 127008828350631) (lf 1130512369261789222) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506545) (lf 1071953475719790624) (lf 3506545) (lf 3506545))) (node (node (lf 120956816359564) (lf 94563771777068) (lf 120956816359564) (lf 120956816359564)) (node (lf 117111747289283) (lf 9150666041026793046100) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175186096) (lf 138004682096720) (lf 16175186096) (lf 16175186096)) (node (lf 116553870114827) (lf 909831590682116158) (lf 116553870114827) (lf 116553870114827)))) (node (node (node (lf 7158066364012550996100) (lf 774704900767711256) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58827831877675) (lf 105559156588596) (lf 58827831877675) (lf 58827831877675)) (node (lf 12396644407632502292496) (lf 1130500272888872972) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3293453) (lf 6493929530858903093260) (lf 3293453) (lf 3293453))) (node (node (lf 1187979) (lf 1008922871206674456) (lf 1187979) (lf 1187979)) (node (lf 132503030849709) (lf 1008906378532274230) (lf 132503030849709) (lf 132503030849709)) (node (lf 794711) (lf 1130514567479771162) (lf 794711) (lf 794711)) (node (lf 3244363) (lf 101165002522644) (lf 3244363) (lf 3244363))) (node (node (lf 84023517546408279781031942) (lf 1026906483658801180) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564735) (lf 1116998268757917760) (lf 1564735) (lf 1564735)) (node (lf 7584161893) (lf 1130534359763107882) (lf 7584161893) (lf 7584161893)) (node (lf 85770966892568) (lf 7969759141945038684196) (lf 85770966892568) (lf 85770966892568))) (node (node (lf 35736342732825) (lf 94564040261676) (lf 35736342732825) (lf 35736342732825)) (node (lf 12027736546106338197510) (lf 1080990361923141718) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2023635) (lf 6124985639985762959368) (lf 2023635) (lf 2023635)) (node (lf 918834388602028086) (lf 118759604682840) (lf 918834388602028086) (lf 918834388602028086)))) (node (node (node (lf 11074117765) (lf 918828887084204056) (lf 11074117765) (lf 11074117765)) (node (lf 3020251149) (lf 116555346772020) (lf 3020251149) (lf 3020251149)) (node (lf 46734814781461) (lf 134700106776596) (lf 46734814781461) (lf 46734814781461)) (node (lf 3490073) (lf 7453250294686092181516) (lf 3490073) (lf 3490073))) (node (node (lf 1140957193) (lf 123152416636952) (lf 1140957193) (lf 1140957193)) (node (lf 3557072917) (lf 105560230330426) (lf 3557072917) (lf 3557072917)) (node (lf 1859683) (lf 138002265882656) (lf 1859683) (lf 1859683)) (node (lf 3539285) (lf 828752501456273430) (lf 3539285) (lf 3539285))) (node (node (lf 48930482233353) (lf 954848888681562140) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015575691422) (lf 112156226535500) (lf 105015575691422) (lf 105015575691422)) (node (lf 7584211051) (lf 134703731900490) (lf 7584211051) (lf 7584211051)) (node (lf 819740903148535836) (lf 855785095410728998) (lf 819740903148535836) (lf 819740903148535836))) (node (node (lf 12013854883) (lf 8265096202707324796972) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 9150666047623862812768) (lf 1663051) (lf 1663051)) (node (lf 974951) (lf 738665108095631368) (lf 974951) (lf 974951)) (lf 123154631229498))) (node (node (node (lf 9739988966106397196292) (lf 126450682724376) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1062946280693858444) (lf 1026943867054456884) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5973401671) (lf 1103500665894404116) (lf 5973401671) (lf 5973401671)) (node (lf 3375401) (lf 6051207677487115059220) (lf 3375401) (lf 3375401))) (node (node (lf 1812111379) (lf 8264916049926136627228) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841255) (lf 136347495612474) (lf 105015642841255) (lf 105015642841255)) (node (lf 125909316706469) (lf 1130512369127571492) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457381) (lf 738675003700281370) (lf 3457381) (lf 3457381))) (node (node (lf 85772310036618) (lf 1080949679992815644) (lf 85772310036618) (lf 85772310036618)) (node (lf 14161584323) (lf 1035944469373567060) (lf 14161584323) (lf 14161584323)) (node (lf 131957436039342) (lf 1130534361105285182) (lf 131957436039342) (lf 131957436039342)) (node (lf 1026915282100977708) (lf 7969786166841337839658) (lf 1026915282100977708) (lf 1026915282100977708))) (node (node (lf 125355869642914) (lf 8486529189186280128556) (lf 125355869642914) (lf 125355869642914)) (node (lf 42336231399437) (lf 137997836353544) (lf 42336231399437) (lf 42336231399437)) (node (lf 1121531563521802424) (lf 7969741112153366380552) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 116554004594699))))) (node (node (node (node (node (lf 90117) (lf 9060434006) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 1080958476085968940) (lf 1368103) (lf 1368103)) (node (lf 121509793849485) (lf 1130496974085505032) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007277) (lf 792708308187611144) (lf 2007277) (lf 2007277))) (node (node (lf 352267) (lf 864791188308672536) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 1080989262411497524) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348821) (lf 134700240994326) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260715) (lf 675621314945531924) (lf 3260715) (lf 3260715))) (node (node (lf 14161191059) (lf 85765799706652) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 131948912263226) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003074083391570215076) (lf 1130522264732368932) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424615) (lf 101165405175834) (lf 3424615) (lf 3424615))) (node (node (lf 2214830107) (lf 8486529180390187106332) (lf 2214830107) (lf 2214830107)) (node (lf 14161633475) (lf 1035944469373599828) (lf 14161633475) (lf 14161633475)) (node (lf 62129856913457) (lf 1130534361507938372) (lf 62129856913457) (lf 62129856913457)) (node (lf 1080958477897957420) (lf 855785096081817648) (lf 1080958477897957420) (lf 1080958477897957420)))) (node (node (node (lf 1597573) (lf 1035951068658057312) (lf 1597573) (lf 1597573)) (node (lf 7046832167) (lf 5771837492) (lf 7046832167) (lf 7046832167)) (node (lf 647243) (lf 1103463281961631756) (lf 647243) (lf 647243)) (node (lf 3482023) (lf 828743704692031500) (lf 3482023) (lf 3482023))) (node (node (lf 112711552835717) (lf 105558888153112) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040583343) (lf 864791190053584950) (lf 16040583343) (lf 16040583343)) (node (lf 6107521051) (lf 1130534358420930582) (lf 6107521051) (lf 6107521051)) (node (lf 3178821) (lf 738671708118220820) (lf 3178821) (lf 3178821))) (node (node (lf 85771907383428) (lf 819740900128636956) (lf 85771907383428) (lf 85771907383428)) (node (lf 532539) (lf 954868679890862144) (lf 532539) (lf 532539)) (node (lf 1108016365720846502) (lf 137999850209318) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3408249) (lf 6979977248) (lf 3408249) (lf 3408249))) (node (node (lf 270367) (lf 94565113954348) (lf 270367) (lf 270367)) (node (lf 13758931077) (lf 131948912263254) (lf 13758931077) (lf 13758931077)) (node (lf 811091) (lf 5460866824533992112136) (lf 811091) (lf 811091)) (node (lf 123151745187851) (lf 107764488208452) (lf 123151745187851) (lf 123151745187851)))) (node (node (node (lf 4630585349) (lf 918820090991050776) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 1080969471201902644) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 1130511268005314572) (lf 1728595) (lf 1728595)) (node (lf 3260687) (lf 7969687071156861091852) (lf 3260687) (lf 3260687))) (node (node (lf 1302667) (lf 1117009263874179096) (lf 1302667) (lf 1302667)) (node (lf 132504104607889) (lf 8412724203990356328502) (lf 132504104607889) (lf 132504104607889)) (node (lf 1843297) (lf 134701180551200) (lf 1843297) (lf 1843297)) (node (lf 3490125) (lf 81370840432660) (lf 3490125) (lf 3490125))) (node (node (lf 100066162565254) (lf 864776896133988380) (lf 100066162565254) (lf 100066162565254)) (node (lf 4228341815) (lf 8412724209487914467392) (lf 4228341815) (lf 4228341815)) (node (lf 1630363545429098538) (lf 1130514568956166192) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3892510731) (lf 855785095276511268) (lf 3892510731) (lf 3892510731))) (node (node (lf 87045020344130017658339344) (lf 1080958476085575724) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15503843527) (lf 123152416637018) (lf 15503843527) (lf 15503843527)) (node (lf 1859795) (lf 7969660047360073564168) (lf 1859795) (lf 1859795)) (node (lf 1026920779659116598) (lf 8781560015069509140550) (lf 1026920779659116598) (lf 1026920779659116598)))) (node (node (node (lf 7231862348606289805445) (lf 1026915279751708696) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390292621) (lf 125351037157428) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531270608053633044) (lf 1130496974890811412) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3277083) (lf 855785093665898508) (lf 3277083) (lf 3277083))) (node (node (lf 3288473609) (lf 126450951569432) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578646) (lf 1026932871938015290) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15369789635) (lf 16442523680) (lf 15369789635) (lf 15369789635)) (node (lf 3359067) (lf 7969741119849947774998) (lf 3359067) (lf 3359067))) (node (node (lf 50029725442067) (lf 8855392004271011168284) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691389105) (lf 1008918473160212556) (lf 106115691389105) (lf 106115691389105)) (node (lf 7449960551) (lf 138003206307928) (lf 7449960551) (lf 7449960551)) (node (lf 1026906483658555403) (lf 972878685722574886) (lf 1026906483658555403) (lf 1026906483658555403))) (node (node (lf 1351717) (lf 1008900880974135340) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 1117019159479009382) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712130791) (lf 74773770272776) (lf 16712130791) (lf 16712130791)) (lf 136347495383051)))) (node (node (node (node (lf 548871) (lf 7114244107) (lf 548871) (lf 548871)) (node (lf 100617059360931) (lf 918834384642424884) (lf 100617059360931) (lf 100617059360931)) (node (lf 1062970472097464516) (lf 138001058430984) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 909375) (lf 101164197412872) (lf 909375) (lf 909375))) (node (node (lf 1400971) (lf 1080963973643681816) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 864791188308705334) (lf 4228243495) (lf 4228243495)) (node (lf 53332287348761) (lf 1130494776001740822) (lf 53332287348761) (lf 53332287348761)) (node (lf 3391797) (lf 7969687075554907602964) (lf 3391797) (lf 3391797))) (node (node (lf 12013756563) (lf 85767678754844) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 1080987063388209210) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 61029942616103) (lf 1130496976098770982) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457387) (lf 90166933094432) (lf 3457387) (lf 3457387))) (node (node (lf 86322065875085) (lf 1080949679992946716) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042086981) (lf 1008922871877861460) (lf 55531042086981) (lf 55531042086981)) (node (lf 1657386792662138928) (lf 1130534361642156102) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 3892740107) (lf 1071957878195994672) (lf 3892740107) (lf 3892740107)))) (node (node (node (lf 1597575) (lf 1080987063388209163) (lf 1597575) (lf 1597575)) (node (lf 7046733833) (lf 126450682773556) (lf 7046733833) (lf 7046733833)) (node (lf 909391) (lf 134699569905676) (lf 909391) (lf 909391)) (node (lf 3227913) (lf 7453151215494289850380) (lf 3227913) (lf 3227913))) (node (node (lf 7527046280383705464964) (lf 105560230330392) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362477613) (lf 918834385313693750) (lf 4362477613) (lf 4362477613)) (node (lf 15101304989) (lf 1130496975293464602) (lf 15101304989) (lf 15101304989)) (node (lf 3162439) (lf 828753600833699860) (lf 3162439) (lf 3162439))) (node (node (lf 954848892909928580) (lf 8855256896282189807644) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 532533) (lf 8855392024062220468288) (lf 532533) (lf 532533)) (node (lf 9076870067985174806694) (lf 138001058709546) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506553) (lf 6494001601647080685604) (lf 3506553) (lf 3506553))) (node (node (lf 4228112407) (lf 819749695953223724) (lf 4228112407) (lf 4228112407)) (node (lf 125908377247941) (lf 1080987063388209238) (lf 125908377247941) (lf 125908377247941)) (node (lf 2023669) (lf 6124949611188743929864) (lf 2023669) (lf 2023669)) (node (lf 7113965579) (lf 1071965575314260038) (lf 7113965579) (lf 7113965579)))) (node (node (node (lf 4630683653) (lf 1026906483658555416) (lf 4630683653) (lf 4630683653)) (node (lf 95668988559498) (lf 1008918473160097844) (lf 95668988559498) (lf 95668988559498)) (node (lf 5704933395) (lf 137998105182220) (lf 5704933395) (lf 5704933395)) (node (lf 3227925) (lf 972854491231813644) (lf 3227925) (lf 3227925))) (node (node (lf 1433735) (lf 126450683002904) (lf 1433735) (lf 1433735)) (node (lf 1080969475564880016) (lf 918839882200645690) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 53332287299617) (lf 138000520839200) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260753) (lf 747680004065984534) (lf 3260753) (lf 3260753))) (node (node (lf 48929945346069) (lf 864776897476165660) (lf 48929945346069) (lf 48929945346069)) (node (lf 96111964126363120197550110) (lf 8855464081656258527296) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16175177933) (lf 138000521297968) (lf 16175177933) (lf 16175177933)) (node (lf 9060401176) (lf 101166076461092) (lf 9060401176) (lf 9060401176))) (node (node (lf 2885984291) (lf 8412580083304722071596) (lf 2885984291) (lf 2885984291)) (node (lf 14564253833) (lf 1080990361923141722) (lf 14564253833) (lf 14564253833)) (node (lf 2040053) (lf 6124994647185017716744) (lf 2040053) (lf 2040053)) (node (lf 105557411708939) (lf 1071975465952673872) (lf 105557411708939) (lf 105557411708939)))) (node (node (node (lf 581639) (lf 105557411659800) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 136347495612468) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510599237781) (lf 1130507970007253012) (lf 121510599237781) (lf 121510599237781)) (node (lf 3244321) (lf 972878683977744396) (lf 3244321) (lf 3244321))) (node (node (lf 5436219409) (lf 6715389547731715719196) (lf 5436219409) (lf 5436219409)) (node (lf 101717107957911) (lf 116554004594746) (lf 101717107957911) (lf 101717107957911)) (node (lf 1035953273856082082) (lf 1130496975964553252) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490139) (lf 909828289865531414) (lf 3490139) (lf 3490139))) (node (node (lf 85231410240267290920763402) (lf 1026906483659030556) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953518256) (lf 8486511192379956658252) (lf 12953518256) (lf 12953518256)) (node (lf 7449960495) (lf 1130511271360757822) (lf 7449960495) (lf 7449960495)) (node (lf 819749699241558060) (lf 855775195645329446) (lf 819749699241558060) (lf 819749699241558060))) (node (node (lf 3557138469) (lf 1116987273641639980) (lf 3557138469) (lf 3557138469)) (node (lf 927853687049044106) (lf 1130480481410842632) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1693419988264484952) (lf 828752500516749320) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 1116998269764829248)))) (node (node (node (node (lf 286739) (lf 126453166162010) (lf 286739) (lf 286739)) (node (lf 1035923583015338118) (lf 1008906378532012084) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854107422429315212) (lf 1130512367248523272) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3195139) (lf 1071931485487693832) (lf 3195139) (lf 3195139))) (node (node (lf 80999653353768227677749252) (lf 5771837464) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 100061598400566) (lf 11879702695) (lf 11879702695)) (node (lf 66526426865689) (lf 138001058545686) (lf 66526426865689) (lf 66526426865689)) (node (lf 3359031) (lf 972858889278324756) (lf 3359031) (lf 3359031))) (node (node (lf 29139004497941) (lf 85769020932124) (lf 29139004497941) (lf 29139004497941)) (node (lf 136352328261814) (lf 1117018059967332410) (lf 136352328261814) (lf 136352328261814)) (node (lf 108203214755541699262988326) (lf 138001058676774) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3408241) (lf 91266444738592) (lf 3408241) (lf 3408241))) (node (node (lf 120956816408724) (lf 864785690750517292) (lf 120956816408724) (lf 120956816408724)) (node (lf 11953940565910645915652) (lf 1035944469642133588) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175186156) (lf 134704670638160) (lf 16175186156) (lf 16175186156)) (node (lf 112155286732807) (lf 972874283515314224) (lf 112155286732807) (lf 112155286732807)))) (node (node (node (lf 1335443) (lf 1080989262411497483) (lf 1335443) (lf 1335443)) (node (lf 1333122667527847944) (lf 918839882200645684) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 130855776895174) (lf 1103473177566429196) (lf 130855776895174) (lf 130855776895174)) (node (lf 3195149) (lf 8781316788803793485836) (lf 3195149) (lf 3195149))) (node (node (lf 385035) (lf 1035940071326973976) (lf 385035) (lf 385035)) (node (lf 7583703057) (lf 954863182332723254) (lf 7583703057) (lf 7583703057)) (node (lf 1008927826794610844) (lf 1130507970409906202) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3342663) (lf 7969786154746709934100) (lf 3342663) (lf 3342663))) (node (node (lf 84022336846697872777953286) (lf 85767678803996) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 434205) (lf 1035933474257289280) (lf 434205) (lf 434205)) (node (lf 7584161895) (lf 1130514568553513002) (lf 7584161895) (lf 7584161895)) (node (lf 3359103) (lf 7969741127546529169444) (lf 3359103) (lf 3359103))) (node (node (lf 12819095707) (lf 918828887084318764) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 1080989262411497558) (lf 1630279) (lf 1630279)) (node (lf 2007219) (lf 5682263782215928414216) (lf 2007219) (lf 2007219)) (node (lf 100059450884107) (lf 118759604551760) (lf 100059450884107) (lf 100059450884107)))) (node (node (node (lf 11074084997) (lf 1116978477548142616) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131661) (lf 1008922871206674484) (lf 26941055131661) (lf 26941055131661)) (node (lf 116562394103954) (lf 1130485979774369812) (lf 116562394103954) (lf 116562394103954)) (node (lf 3227927) (lf 7969732107153134878732) (lf 3227927) (lf 3227927))) (node (node (lf 1695919) (lf 123151745499160) (lf 1695919) (lf 1695919)) (node (lf 3959873587) (lf 1008911876090232890) (lf 3959873587) (lf 3959873587)) (node (lf 1843420) (lf 134703328296992) (lf 1843420) (lf 1843420)) (node (lf 3424597) (lf 6125057705276382412822) (lf 3424597) (lf 3424597))) (node (node (lf 18143619751945) (lf 8412634117704157593628) (lf 18143619751945) (lf 18143619751945)) (node (lf 105565935550622) (lf 8486457149184428113996) (lf 105565935550622) (lf 105565935550622)) (node (lf 15906480301) (lf 134703329247300) (lf 15906480301) (lf 15906480301)) (node (lf 136348502523928) (lf 828755801064947750) (lf 136348502523928) (lf 136348502523928))) (node (node (lf 12013838499) (lf 8855355984270085161004) (lf 12013838499) (lf 12013838499)) (node (lf 13289160840) (lf 1035951066711900256) (lf 13289160840) (lf 13289160840)) (node (lf 8121147495) (lf 7969669054559328321544) (lf 8121147495) (lf 8121147495)) (lf 9328869434))) (node (node (node (lf 1630343) (lf 6040223768) (lf 1630343) (lf 1630343)) (node (lf 1062946280693907620) (lf 7114276916) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9002984002601856041108) (lf 1130514567077117972) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260711) (lf 972854492306014220) (lf 3260711) (lf 3260711))) (node (node (lf 96766755176584) (lf 7822194192156302082076) (lf 96766755176584) (lf 96766755176584)) (node (lf 101717107859607) (lf 123151745466426) (lf 101717107859607) (lf 101717107859607)) (node (lf 1603338648727339044) (lf 1130507971080994852) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3375461) (lf 1071957876451164182) (lf 3375461) (lf 3375461))) (node (node (lf 87421711769747) (lf 1008892084881145884) (lf 87421711769747) (lf 87421711769747)) (node (lf 5033746499) (lf 116554273046612) (lf 5033746499) (lf 5033746499)) (node (lf 131957436235982) (lf 134702925938750) (lf 131957436235982) (lf 131957436235982)) (node (lf 94564040146955) (lf 91266445082662) (lf 94564040146955) (lf 94564040146955))) (node (node (lf 125905692565667) (lf 1116987273641672748) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 1130485978969063432) (lf 1679437) (lf 1679437)) (node (lf 136905775325369) (lf 6494001586253917896712) (lf 136905775325369) (lf 136905775325369)) (lf 112157300195339)))) (node (node (node (node (lf 1106053) (lf 131948912263179) (lf 1106053) (lf 1106053)) (node (lf 3288653861) (lf 1080963973643681844) (lf 3288653861) (lf 3288653861)) (node (lf 5436465223) (lf 1130522262853320712) (lf 5436465223) (lf 5436465223)) (node (lf 3260675) (lf 6051198665889813790732) (lf 3260675) (lf 3260675))) (node (node (lf 112710479126669) (lf 7114014744) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226795) (lf 100062672142390) (lf 12819226795) (lf 12819226795)) (node (lf 15101272277) (lf 137998776270870) (lf 15101272277) (lf 15101272277)) (node (lf 3244351) (lf 828752501322055700) (lf 3244351) (lf 3244351))) (node (node (lf 83417800140907063963435012) (lf 7084369465202851627036) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16644571321) (lf 918839882871832640) (lf 16644571321) (lf 16644571321)) (node (lf 135805726941383) (lf 1130514568285077542) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359091) (lf 104465953177632) (lf 3359091) (lf 3359091))) (node (node (lf 1302559) (lf 94564040212524) (lf 1302559) (lf 1302559)) (node (lf 125907840311491) (lf 123151745499222) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175169712) (lf 134704670769240) (lf 16175169712) (lf 16175169712)) (node (lf 116557561364532) (lf 104465953325118) (lf 116557561364532) (lf 116557561364532)))) (node (node (node (lf 1089541) (lf 85765396856856) (lf 1089541) (lf 1089541)) (node (lf 58827831894059) (lf 1008911876090232884) (lf 58827831894059) (lf 58827831894059)) (node (lf 12396716465226540220432) (lf 134702523580428) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3326221) (lf 828744804203675660) (lf 3326221) (lf 3326221))) (node (node (lf 1187975) (lf 1026937269984591896) (lf 1187975) (lf 1187975)) (node (lf 132504104607919) (lf 1026920777310191670) (lf 132504104607919) (lf 132504104607919)) (node (lf 794703) (lf 137999044706330) (lf 794703) (lf 794703)) (node (lf 3260747) (lf 972878684514615316) (lf 3260747) (lf 3260747))) (node (node (lf 100615985488019) (lf 85769020981276) (lf 100615985488019) (lf 100615985488019)) (node (lf 35738356244535) (lf 1008911876090445888) (lf 35738356244535) (lf 35738356244535)) (node (lf 8121032805) (lf 134702523875376) (lf 8121032805) (lf 8121032805)) (node (lf 85771235328024) (lf 765702103586127908) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 53328528777241) (lf 1008900880973905964) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027736550504854511622) (lf 131948912394326) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 2023603) (lf 6493920521460625080328) (lf 2023603) (lf 2023603)) (node (lf 918834388870463542) (lf 1071975470918910040) (lf 918834388870463542) (lf 918834388870463542)))) (node (node (node (lf 13221601413) (lf 954857684640038936) (lf 13221601413) (lf 13221601413)) (node (lf 3288703013) (lf 1080980466318344244) (lf 3288703013) (lf 3288703013)) (node (lf 48933972254741) (lf 137998641659924) (lf 48933972254741) (lf 48933972254741)) (node (lf 3522841) (lf 7969759128750899150860) (lf 3522841) (lf 3522841))) (node (node (lf 2214731789) (lf 1080987063388209176) (lf 2214731789) (lf 2214731789)) (node (lf 1387137825643986964) (lf 1080969471201902650) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6913040483) (lf 16442327072) (lf 6913040483) (lf 6913040483)) (node (lf 3178841) (lf 7969732112650693017622) (lf 3178841) (lf 3178841))) (node (node (lf 10330573011789929414664) (lf 954848888949997596) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1581121) (lf 1026932871938097228) (lf 1581121) (lf 1581121)) (node (lf 7584211047) (lf 138002266783818) (lf 7584211047) (lf 7584211047)) (node (lf 85770967138332) (lf 882806693175001126) (lf 85770967138332) (lf 85770967138332))) (node (node (lf 15235080355) (lf 8486457131592242069548) (lf 15235080355) (lf 15235080355)) (node (lf 58829040083011) (lf 8855473108646722584676) (lf 58829040083011) (lf 58829040083011)) (node (lf 974903) (lf 747672307484590088) (lf 974903) (lf 974903)) (lf 125351036928011))) (node (node (node (lf 79174032212100) (lf 7113965592) (lf 79174032212100) (lf 79174032212100)) (node (lf 1433647) (lf 1035951066443415604) (lf 1433647) (lf 1433647)) (node (lf 5973401623) (lf 134700107366420) (lf 5973401623) (lf 5973401623)) (node (lf 3408169) (lf 6124994653782087483412) (lf 3408169) (lf 3408169))) (node (node (lf 1812127763) (lf 8412490002516081475612) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841239) (lf 123151745499194) (lf 105015642841239) (lf 105015642841239)) (node (lf 130307497435301) (lf 1130514568150859812) (lf 130307497435301) (lf 130307497435301)) (node (lf 3506533) (lf 747682203089240090) (lf 3506533) (lf 3506533))) (node (node (lf 86871821664394) (lf 1116978477548650524) (lf 86871821664394) (lf 86871821664394)) (node (lf 15235326147) (lf 116555346788436) (lf 15235326147) (lf 15235326147)) (node (lf 1080995317645164718) (lf 1130512371275055172) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 1026915279751708683) (lf 792726999885283370) (lf 1026915279751708683) (lf 1026915279751708683))) (node (node (lf 1026915284114751620) (lf 8855464070661142249516) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 1103472077786349576) (lf 44535388872717) (lf 44535388872717)) (node (lf 1121531563521802424) (lf 747672311913824264) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1008922873824018516))))) (node (node (node (node (node (lf 155653) (lf 123154362794070) (lf 155653) (lf 155653)) (node (lf 3691307043) (lf 1116987273641803820) (lf 3691307043) (lf 3691307043)) (node (lf 130305886871693) (lf 1103478674856214536) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007261) (lf 855785093397463048) (lf 2007261) (lf 2007261))) (node (node (lf 614411) (lf 954863182198259736) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 1117018059967332404) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882133) (lf 137998775877654) (lf 66526426882133) (lf 66526426882133)) (node (lf 3309867) (lf 6051225691885624573972) (lf 3309867) (lf 3309867))) (node (node (lf 10403111059) (lf 864776894657495068) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 136347495645242) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1099008066820014244) (lf 134701181108260) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3457383) (lf 747687700647411744) (lf 3457383) (lf 3457383))) (node (node (lf 15944730714125) (lf 9150611967044938924060) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 1080980466318393428) (lf 15235375299) (lf 15235375299)) (node (lf 62129856716849) (lf 1130514570432561222) (lf 62129856716849) (lf 62129856716849)) (node (lf 1116987274916986924) (lf 101166881570864) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 1138823) (lf 123154362876000) (lf 1138823) (lf 1138823)) (node (lf 7046750217) (lf 6040272948) (lf 7046750217) (lf 7046750217)) (node (lf 7449731147) (lf 1130484879725854732) (lf 7449731147) (lf 7449731147)) (node (lf 3514795) (lf 7010429357724455305228) (lf 3514795) (lf 3514795))) (node (node (lf 112711552966797) (lf 1008911876090232856) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 8412580088802280210486) (lf 1450033) (lf 1450033)) (node (lf 1558295504352788506) (lf 137999044313114) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195205) (lf 7969732111551181389844) (lf 3195205) (lf 3195205))) (node (node (lf 954848892909928580) (lf 8412535038512355262492) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 483381) (lf 8265096213702441074752) (lf 483381) (lf 483381)) (node (lf 1071983720075411622) (lf 1130534359494672422) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3424633) (lf 130849266335776) (lf 3424633) (lf 3424633))) (node (node (lf 2080595991) (lf 1080958476085526572) (lf 2080595991) (lf 2080595991)) (node (lf 15369674949) (lf 136347495645270) (lf 15369674949) (lf 15369674949)) (node (lf 811059) (lf 5682227753418909384712) (lf 811059) (lf 811059)) (node (lf 125353386082356) (lf 107764488405060) (lf 125353386082356) (lf 125353386082356)))) (node (node (node (lf 1409392645) (lf 954848888546885656) (lf 1409392645) (lf 1409392645)) (node (lf 783720904639398026) (lf 1116998268757737524) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5839167571) (lf 1130512367516958732) (lf 5839167571) (lf 5839167571)) (node (lf 3293455) (lf 738667307118886924) (lf 3293455) (lf 3293455))) (node (node (lf 1433739) (lf 6040502296) (lf 1433739) (lf 1433739)) (node (lf 864788446912544912) (lf 8486511180285328752694) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510288977) (lf 137999715434528) (lf 6510288977) (lf 6510288977)) (node (lf 3178833) (lf 972858890352525332) (lf 3178833) (lf 3178833))) (node (node (lf 819742003734659206) (lf 864776896402423836) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228341807) (lf 8486511185782886891584) (lf 4228341807) (lf 4228341807)) (node (lf 1630363545428901930) (lf 138000521101360) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 116557292929048) (lf 882806693040783396) (lf 116557292929048) (lf 116557292929048))) (node (node (lf 87046200935750735069642768) (lf 7822284272944942678060) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1035941177349128326) (lf 1080987063388209242) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1859763) (lf 666607518621007880) (lf 1859763) (lf 1859763)) (node (lf 100064887128118) (lf 1071965570348154950) (lf 100064887128118) (lf 100064887128118)))) (node (node (node (lf 73735) (lf 1080958476085461016) (lf 73735) (lf 73735)) (node (lf 95119232770189) (lf 126450683002932) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531272257522401300) (lf 1130500273425743892) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3326235) (lf 882806691430170636) (lf 3326235) (lf 3326235))) (node (node (lf 5435957257) (lf 1080990361923141656) (lf 5435957257) (lf 5435957257)) (node (lf 11437512780695877238806) (lf 112157300195386) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15369789603) (lf 16845176864) (lf 15369789603) (lf 15369789603)) (node (lf 3391835) (lf 747680008495218710) (lf 3391835) (lf 3391835))) (node (node (lf 50031738724379) (lf 9150539909450900865052) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115624272048) (lf 1035940071327088716) (lf 106115624272048) (lf 106115624272048)) (node (lf 61030076833871) (lf 16443179112) (lf 61030076833871) (lf 61030076833871)) (node (lf 94567060111404) (lf 101166210678822) (lf 94567060111404) (lf 94567060111404))) (node (node (lf 3557072931) (lf 1026915279752052780) (lf 3557072931) (lf 3557072931)) (node (lf 99740291233317385855918090) (lf 9150666050922397696102) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16712130743) (lf 6125057697579801018376) (lf 16712130743) (lf 16712130743)) (lf 954868683179196480)))) (node (node (node (node (lf 155659) (lf 123151745499147) (lf 155659) (lf 155659)) (node (lf 127005875298467) (lf 954863182198259764) (lf 127005875298467) (lf 127005875298467)) (node (lf 990904631520952460) (lf 1130507969201946632) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 210014640652350) (lf 1071957875511640072) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1663115) (lf 105557411708952) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 918834384642457654) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882073) (lf 1130496975025029142) (lf 66526426882073) (lf 66526426882073)) (node (lf 3473717) (lf 738671705165398036) (lf 3473717) (lf 3473717))) (node (node (lf 14161240211) (lf 1008892084880834588) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 1035953265466703930) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 57731273252903) (lf 1103478676869480486) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506539) (lf 792724797103849504) (lf 3506539) (lf 3506539))) (node (node (lf 121506572230797) (lf 9150666010240467468316) (lf 121506572230797) (lf 121506572230797)) (node (lf 46734412128261) (lf 8855446078252865290324) (lf 46734412128261) (lf 46734412128261)) (node (lf 1657386792661942320) (lf 138002265931850) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 9328607284) (lf 7969876242132420296752) (lf 9328607284) (lf 9328607284)))) (node (node (node (lf 1204363) (lf 1117015860944044039) (lf 1204363) (lf 1204363)) (node (lf 7046832137) (lf 7114014772) (lf 7046832137) (lf 7046832137)) (node (lf 13893198023) (lf 137998104789004) (lf 13893198023) (lf 13893198023)) (node (lf 3260681) (lf 666609716033650700) (lf 3260681) (lf 3260681))) (node (node (lf 7527046286980976582794) (lf 1080969471201902616) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7583703085) (lf 8265060179407863906358) (lf 7583703085) (lf 7583703085)) (node (lf 14832804045) (lf 1130500273828397082) (lf 14832804045) (lf 14832804045)) (node (lf 3211591) (lf 7969741118750436147220) (lf 3211591) (lf 3211591))) (node (node (lf 116558702747780) (lf 864776894657544220) (lf 116558702747780) (lf 116558702747780)) (node (lf 532525) (lf 9150539929242110165056) (lf 532525) (lf 532525)) (node (lf 62129454243941) (lf 1130507971483648042) (lf 62129454243941) (lf 62129454243941)) (node (lf 3187075) (lf 828753601907441700) (lf 3187075) (lf 3187075))) (node (node (lf 253975) (lf 8412535047308448284716) (lf 253975) (lf 253975)) (node (lf 117111747289221) (lf 1117015860944044118) (lf 117111747289221) (lf 117111747289221)) (node (lf 2056437) (lf 6272523563778688778248) (lf 2056437) (lf 2056437)) (node (lf 131948911951883) (lf 111063023091786) (lf 131948911951883) (lf 131948911951883)))) (node (node (node (lf 4630814725) (lf 1035913683047514136) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 1035940071326974004) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 134699570495500) (lf 6107619411) (lf 6107619411)) (node (lf 3326229) (lf 6272631652368769122316) (lf 3326229) (lf 3326229))) (node (node (lf 1695879) (lf 7114244120) (lf 1695879) (lf 1695879)) (node (lf 1080969475564863632) (lf 954868679756480570) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1585320401054597152) (lf 16443179040) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3342673) (lf 101165136347158) (lf 3342673) (lf 3342673))) (node (node (lf 18143619768329) (lf 8855301932278463594524) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691372719) (lf 8855473088855513284672) (lf 106115691372719) (lf 106115691372719)) (node (lf 16175177901) (lf 1130534360165761072) (lf 16175177901) (lf 16175177901)) (node (lf 123154362794008) (lf 909817291662245924) (lf 123154362794008) (lf 123154362794008))) (node (node (lf 2886000675) (lf 8855301941074556616748) (lf 2886000675) (lf 2886000675)) (node (lf 14564237449) (lf 131948912394330) (lf 14564237449) (lf 14564237449)) (node (lf 2007269) (lf 6493929528659879837704) (lf 2007269) (lf 2007269)) (node (lf 112159514787898) (lf 1071975465952804952) (lf 112159514787898) (lf 112159514787898)))) (node (node (node (lf 1122439) (lf 112155286732824) (lf 1122439) (lf 1122439)) (node (lf 130304007577741) (lf 123151745499188) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311307415701) (lf 1103489670777962516) (lf 119311307415701) (lf 119311307415701)) (node (lf 3277089) (lf 101164465848332) (lf 3277089) (lf 3277089))) (node (node (lf 9731940489) (lf 774704901707366428) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091751) (lf 116555346772026) (lf 105015777091751) (lf 105015777091751)) (node (lf 1876069) (lf 1130500274499485732) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 101165136740374) (lf 3318163) (lf 3318163))) (node (node (lf 85232590831888008332066826) (lf 1035913683047989276) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 8855446073854818779212) (lf 1597507) (lf 1597507)) (node (lf 7449927727) (lf 1130512370872401982) (lf 7449927727) (lf 7449927727)) (node (lf 94567328596012) (lf 7453376409769309945894) (lf 94567328596012) (lf 94567328596012))) (node (node (lf 6778363941) (lf 1035922479141044268) (lf 6778363941) (lf 6778363941)) (node (lf 113263389532298) (lf 1103463281693196296) (lf 113263389532298) (lf 113263389532298)) (node (lf 206716307161192) (lf 738665111048454152) (lf 206716307161192) (lf 206716307161192)) (lf 112159514902604)))) (node (node (node (node (lf 548883) (lf 7114276871) (lf 548883) (lf 548883)) (node (lf 1035927981061849222) (lf 1026920777309929524) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1062970472097415308) (lf 1130514566271811592) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 3219847) (lf 5534689831825006821388) (lf 3219847) (lf 3219847))) (node (node (lf 81000833945388945089052676) (lf 6040272920) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819243183) (lf 1008906378532044854) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769369) (lf 1130507970141470742) (lf 66526963769369) (lf 66526963769369)) (node (lf 3408183) (lf 81370840039444) (lf 3408183) (lf 3408183))) (node (node (lf 46731190542357) (lf 1080949679992504348) (lf 46731190542357) (lf 46731190542357)) (node (lf 136352328261814) (lf 126450951569466) (lf 136352328261814) (lf 136352328261814)) (node (lf 131407143526599) (lf 1130507971215212582) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457393) (lf 96762392346656) (lf 3457393) (lf 3457393))) (node (node (lf 120956816408716) (lf 918828887084269612) (lf 120956816408716) (lf 120956816408716)) (node (lf 13758931139) (lf 8855473099850629562452) (lf 13758931139) (lf 13758931139)) (node (lf 132507124990128) (lf 16442523728) (lf 132507124990128) (lf 132507124990128)) (node (lf 112155286732811) (lf 8781623053369664536624) (lf 112155286732811) (lf 112155286732811)))) (node (node (node (lf 1597587) (lf 131948912394251) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 954868679756480564) (lf 1400875) (lf 1400875)) (node (lf 62128917192781) (lf 1130494775330652172) (lf 62128917192781) (lf 62128917192781)) (node (lf 3244301) (lf 6051207673089068548108) (lf 3244301) (lf 3244301))) (node (node (lf 647199) (lf 1080976068271767576) (lf 647199) (lf 647199)) (node (lf 91882494649641645491191824) (lf 954863183674900534) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6510305367) (lf 1130511268944838682) (lf 6510305367) (lf 6510305367)) (node (lf 3162443) (lf 792714905257377812) (lf 3162443) (lf 3162443))) (node (node (lf 84023517438318590189256710) (lf 85767947239452) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 368669) (lf 105560230510656) (lf 368669) (lf 368669)) (node (lf 8121032807) (lf 138000118448170) (lf 8121032807) (lf 8121032807)) (node (lf 3383707) (lf 747687705076613156) (lf 3383707) (lf 3383707))) (node (node (lf 12819095703) (lf 954857684640153644) (lf 12819095703) (lf 12819095703)) (node (lf 56630687883331) (lf 1117018059967332438) (lf 56630687883331) (lf 56630687883331)) (node (lf 2056439) (lf 666607513789169672) (lf 2056439) (lf 2056439)) (node (lf 100064886734902) (lf 12348883024) (lf 100064886734902) (lf 100064886734902)))) (node (node (node (lf 13221568645) (lf 94561490010136) (lf 13221568645) (lf 13221568645)) (node (lf 3020251173) (lf 1026937269984591924) (lf 3020251173) (lf 3020251173)) (node (lf 1744981) (lf 1103466581033435156) (lf 1744981) (lf 1744981)) (node (lf 3277079) (lf 738667311682322444) (lf 3277079) (lf 3277079))) (node (node (lf 7600842271574581133446) (lf 1026943867054456856) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282388643) (lf 1026926274868150330) (lf 12282388643) (lf 12282388643)) (node (lf 1843416) (lf 138001863180320) (lf 1843416) (lf 1843416)) (node (lf 3473749) (lf 6272631657866327261206) (lf 3473749) (lf 3473749))) (node (node (lf 48930482233365) (lf 918820093004709916) (lf 48930482233365) (lf 48930482233365)) (node (lf 105565935485086) (lf 954875278302806092) (lf 105565935485086) (lf 105565935485086)) (node (lf 1957999) (lf 134703463465030) (lf 1957999) (lf 1957999)) (node (lf 85770967089180) (lf 828759099599880230) (lf 85770967089180) (lf 85770967089180))) (node (node (lf 15235063971) (lf 9150503889449974857772) (lf 15235063971) (lf 15235063971)) (node (lf 14497136776) (lf 8855473106447699329120) (lf 14497136776) (lf 14497136776)) (node (lf 8121147479) (lf 675614717875765256) (lf 8121147479) (lf 8121147479)) (lf 123151745236999))) (node (node (node (lf 1122313) (lf 123151745187864) (lf 1122313) (lf 1122313)) (node (lf 1062946280693907596) (lf 131948912263220) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9003002017000365523092) (lf 134700107169812) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3309863) (lf 1071933684510949388) (lf 3309863) (lf 3309863))) (node (node (lf 1204243) (lf 774704903586414620) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 126450683002938) (lf 135802102669479) (lf 135802102669479)) (node (lf 1603336999258325028) (lf 1103489671851704356) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391845) (lf 972859989864153110) (lf 3391845) (lf 3391845))) (node (node (lf 711654513434574986) (lf 1035913683048022044) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13356277955) (lf 1008922871206690900) (lf 13356277955) (lf 13356277955)) (node (lf 131957436235950) (lf 138001460822078) (lf 131957436235950) (lf 131957436235950)) (node (lf 94567328858156) (lf 972868785957175334) (lf 94567328858156) (lf 94567328858156))) (node (node (lf 125905692565637) (lf 8412724198492798189612) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921925) (lf 1130488177992351752) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905708437720) (lf 828753600028393480) (lf 136905708437720) (lf 136905708437720)) (lf 1080976068271767563)))) (node (node (node (node (lf 1138821) (lf 131950724382810) (lf 1138821) (lf 1138821)) (node (lf 2617548809) (lf 105557411708980) (lf 2617548809) (lf 2617548809)) (node (lf 663631) (lf 134699302060040) (lf 663631) (lf 663631)) (node (lf 3285391) (lf 6124985642184786214924) (lf 3285391) (lf 3285391))) (node (node (lf 112711552868493) (lf 131948912001048) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452267) (lf 1080963973643714614) (lf 16040452267) (lf 16040452267)) (node (lf 16711885013) (lf 1130522263792844822) (lf 16711885013) (lf 16711885013)) (node (lf 3277119) (lf 7231862348601457147924) (lf 3277119) (lf 3277119))) (node (node (lf 83418980732527781374738436) (lf 7527091322972686172188) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228341803) (lf 8265060184905422045248) (lf 4228341803) (lf 4228341803)) (node (lf 135805726941351) (lf 137999850012710) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391859) (lf 12348686368) (lf 3391859) (lf 3391859))) (node (node (lf 2214846491) (lf 1008900880973856812) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182403) (lf 125351037190230) (lf 125908377182403) (lf 125908377182403)) (node (lf 974947) (lf 1130534362850115672) (lf 974947) (lf 974947)) (node (lf 5771788299) (lf 972881985465417790) (lf 5771788299) (lf 5771788299)))) (node (node (node (lf 872488965) (lf 819740897712504856) (lf 872488965) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 1026926274868150324) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 101553901350691461298487312) (lf 138001058463756) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3162383) (lf 6051225687487578062860) (lf 3162383) (lf 3162383))) (node (node (lf 1302673) (lf 1035944469373550616) (lf 1302673) (lf 1302673)) (node (lf 106114751766673) (lf 1035927976699150390) (lf 106114751766673) (lf 106114751766673)) (node (lf 794655) (lf 134700510019610) (lf 794655) (lf 794655)) (node (lf 3342667) (lf 101165002719252) (lf 3342667) (lf 3342667))) (node (node (lf 819742003734659206) (lf 1080949679992553500) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362592315) (lf 1026926274868363328) (lf 4362592315) (lf 4362592315)) (node (lf 8121098345) (lf 138001058758704) (lf 8121098345) (lf 8121098345)) (node (lf 9060122648) (lf 828759099465662500) (lf 9060122648) (lf 9060122648))) (node (node (lf 53330676293661) (lf 1026915279751823404) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217821735768159698950) (lf 1117024657037197398) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056419) (lf 828743704423596040) (lf 2056419) (lf 2056419)) (node (lf 954863185621057590) (lf 130854232637544) (lf 954863185621057590) (lf 954863185621057590)))) (node (node (node (lf 11074183301) (lf 94563771711512) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 1117009263874179124) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531272257522516036) (lf 1103472078591655956) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3162395) (lf 765688909446594572) (lf 3162395) (lf 3162395))) (node (node (lf 3288473613) (lf 1117015860944044056) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 1116998268757737530) (lf 1499191) (lf 1499191)) (node (lf 7181475939) (lf 16844980256) (lf 7181475939) (lf 7181475939)) (node (lf 3211609) (lf 738672809240461334) (lf 3211609) (lf 3211609))) (node (node (lf 10330573015638421438472) (lf 8412670146501176623132) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 4362592305) (lf 1035940071327055948) (lf 4362592305) (lf 4362592305)) (node (lf 62129856897103) (lf 16443179088) (lf 62129856897103) (lf 62129856897103)) (node (lf 85771235573788) (lf 891813892429758502) (lf 85771235573788) (lf 85771235573788))) (node (node (lf 12013887651) (lf 954857686116761644) (lf 12013887651) (lf 12013887651)) (node (lf 58829979623499) (lf 9150621013826612281444) (lf 58829979623499) (lf 58829979623499)) (node (lf 7986798679) (lf 792708304429383688) (lf 7986798679) (lf 7986798679)) (lf 126450682773515))) (node (node (node (lf 1138699) (lf 131948911951896) (lf 1138699) (lf 1138699)) (node (lf 3288719403) (lf 1080987063388209204) (lf 3288719403) (lf 3288719403)) (node (lf 48934106488855) (lf 137998642249748) (lf 48934106488855) (lf 48934106488855)) (node (lf 3457321) (lf 828744804740546580) (lf 3457321) (lf 3457321))) (node (node (lf 10134659219) (lf 8855211860285916020764) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 125351037190202) (lf 100617327796375) (lf 100617327796375)) (node (lf 1099008066820260036) (lf 134701180911652) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3539301) (lf 101165404782618) (lf 3539301) (lf 3539301))) (node (node (lf 1286173) (lf 8412724189696705167388) (lf 1286173) (lf 1286173)) (node (lf 13624729795) (lf 1080980466318360660) (lf 13624729795) (lf 13624729795)) (node (lf 131407076245678) (lf 134703328395332) (lf 131407076245678) (lf 131407076245678)) (node (lf 1035922481624170540) (lf 972878685991010346) (lf 1035922481624170540) (lf 1035922481624170540))) (node (node (lf 125355399856260) (lf 9150611975841031946284) (lf 125355399856260) (lf 125355399856260)) (node (lf 1495239061920104460) (lf 1130493675550572552) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 136905573990584) (lf 6494019600652427411464) (lf 136905573990584) (lf 136905573990584)) (lf 1008922871206674443))))) (node (node (node (node (node (lf 548869) (lf 123151745466379) (lf 548869) (lf 548869)) (node (lf 6912663591) (lf 100059450884148) (lf 6912663591) (lf 6912663591)) (node (lf 121509793800333) (lf 1130500272620437512) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941725) (lf 101164197216264) (lf 1941725) (lf 1941725))) (node (node (lf 1155211) (lf 100061329932312) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 1080990361923141684) (lf 4228243499) (lf 4228243499)) (node (lf 48934106603545) (lf 1103472078725873686) (lf 48934106603545) (lf 48934106603545)) (node (lf 3522861) (lf 6125012668180596998164) (lf 3522861) (lf 3522861))) (node (node (lf 12013723795) (lf 918820090991247388) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 1026943867054456890) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892455) (lf 137999715991588) (lf 1892455) (lf 1892455)) (node (lf 3391851) (lf 101166075904032) (lf 3391851) (lf 3391851))) (node (node (lf 18143888187405) (lf 1035913683316555804) (lf 18143888187405) (lf 18143888187405)) (node (lf 8338874188302428700867) (lf 8412724220483030745172) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454063665) (lf 138001997496390) (lf 62129454063665) (lf 62129454063665)) (node (lf 100064618266676) (lf 972878686393663536) (lf 100064618266676) (lf 100064618266676)))) (node (node (node (lf 1204359) (lf 123152416636939) (lf 1204359) (lf 1204359)) (node (lf 3288637449) (lf 123151745237044) (lf 3288637449) (lf 3288637449)) (node (lf 647239) (lf 1130485979237498892) (lf 647239) (lf 647239)) (node (lf 3178761) (lf 7231790286609372577804) (lf 3178761) (lf 3178761))) (node (node (lf 6346382602072256233604) (lf 1026926274868150296) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362477615) (lf 8486367065097252634678) (lf 4362477615) (lf 4362477615)) (node (lf 15101305045) (lf 1130493676758532122) (lf 15101305045) (lf 15101305045)) (node (lf 3227973) (lf 738671709728833556) (lf 3227973) (lf 3227973))) (node (node (lf 116558702747794) (lf 8486322014807327686684) (lf 116558702747794) (lf 116558702747794)) (node (lf 483373) (lf 8412670166292385923136) (lf 483373) (lf 483373)) (node (lf 1108012517094375590) (lf 1130500274902138922) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3449251) (lf 118754235842592) (lf 3449251) (lf 3449251))) (node (node (lf 4228112411) (lf 1116987273641361452) (lf 4228112411) (lf 4228112411)) (node (lf 14295801989) (lf 1026943867054456918) (lf 14295801989) (lf 14295801989)) (node (lf 679987) (lf 630578716770140168) (lf 679987) (lf 679987)) (node (lf 125351036878859) (lf 972886383511928902) (lf 125351036878859) (lf 125351036878859)))) (node (node (node (lf 2483134469) (lf 85767678558232) (lf 2483134469) (lf 2483134469)) (node (lf 95669055742090) (lf 954875276826345524) (lf 95669055742090) (lf 95669055742090)) (node (lf 6107603027) (lf 1130514566540247052) (lf 6107603027) (lf 6107603027)) (node (lf 3326223) (lf 747674506507845644) (lf 3326223) (lf 3326223))) (node (node (lf 1695883) (lf 123151745466392) (lf 1695883) (lf 1695883)) (node (lf 1080969475564880044) (lf 1008906379203444790) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6510288929) (lf 137999849668640) (lf 6510288929) (lf 6510288929)) (node (lf 3211601) (lf 1071938082557460500) (lf 3211601) (lf 3211601))) (node (node (lf 18143619768341) (lf 8412580074508629049372) (lf 18143619768341) (lf 18143619768341)) (node (lf 4228341791) (lf 8855446067257749012544) (lf 4228341791) (lf 4228341791)) (node (lf 1630361895557480490) (lf 1103500667773452336) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 116557561364504) (lf 891813892295540772) (lf 116557561364504) (lf 116557561364504))) (node (node (lf 87046201075363972919787536) (lf 864785692227010604) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14564253893) (lf 1117015860944044122) (lf 14564253893) (lf 14564253893)) (node (lf 1728691) (lf 675614713043927048) (lf 1728691) (lf 1728691)) (node (lf 1080963975187660854) (lf 1071967769371410506) (lf 1080963975187660854) (lf 1080963975187660854)))) (node (node (node (lf 188423) (lf 100059182432280) (lf 188423) (lf 188423)) (node (lf 130303739125925) (lf 7114244148) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311307530389) (lf 134702523645972) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178785) (lf 909828289194442764) (lf 3178785) (lf 3178785))) (node (node (lf 3288604689) (lf 1117024657037197336) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091763) (lf 1080976068271767610) (lf 105015777091763) (lf 105015777091763)) (node (lf 15504007363) (lf 138004682096672) (lf 15504007363) (lf 15504007363)) (node (lf 3440987) (lf 6494019608349008805910) (lf 3440987) (lf 3440987))) (node (node (lf 50031738740763) (lf 85767947468828) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953567416) (lf 112157300310092) (lf 12953567416) (lf 12953567416)) (node (lf 61030076833839) (lf 16845832296) (lf 61030076833839) (lf 61030076833839)) (node (lf 94561490010123) (lf 1071957877524906022) (lf 94561490010123) (lf 94561490010123))) (node (node (lf 6778298403) (lf 1035922479141011500) (lf 6778298403) (lf 6778298403)) (node (lf 99740291233317385788735498) (lf 1117024657037197418) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781943) (lf 6272631650169745866760) (lf 16577781943) (lf 16577781943)) (lf 105562176667712)))) (node (node (node (node (lf 286731) (lf 123154631229530) (lf 286731) (lf 286731)) (node (lf 127005875364007) (lf 100061329932340) (lf 127005875364007) (lf 127005875364007)) (node (lf 1062962225558880396) (lf 1103489669972656136) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3162371) (lf 74773770665992) (lf 3162371) (lf 3162371))) (node (node (lf 1155085) (lf 112155286781976) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 954863182198292534) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769429) (lf 1130500273559961622) (lf 66526963769429) (lf 66526963769429)) (node (lf 3506485) (lf 747678904554356756) (lf 3506485) (lf 3506485))) (node (node (lf 7748434236364146507923) (lf 1026906483658752028) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 125351439925306) (lf 136902151184567) (lf 136902151184567)) (node (lf 61029808136231) (lf 1130500274633703462) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539307) (lf 101166210138144) (lf 3539307) (lf 3539307))) (node (node (lf 121506572181645) (lf 819749693805723692) (lf 121506572181645) (lf 121506572181645)) (node (lf 11953868503918561476612) (lf 9150593983432754987092) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1657386792259289136) (lf 138002266128458) (lf 1657386792259289136) (lf 1657386792259289136)) (node (lf 105557411659783) (lf 972874282441506864) (lf 105557411659783) (lf 105557411659783)))) (node (node (node (lf 1335435) (lf 1117015861950873696) (lf 1335435) (lf 1335435)) (node (lf 1333122667527847972) (lf 131948912001076) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 16040714443) (lf 1103472078054785036) (lf 16040714443) (lf 16040714443)) (node (lf 3326217) (lf 7969660049559096819724) (lf 3326217) (lf 3326217))) (node (node (lf 7527046286980775231620) (lf 1116998268757737496) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4362477585) (lf 8486421108292781178934) (lf 4362477585) (lf 4362477585)) (node (lf 14832803997) (lf 134702523695130) (lf 14832803997) (lf 14832803997)) (node (lf 3227975) (lf 747678908983590932) (lf 3227975) (lf 3227975))) (node (node (lf 1237015) (lf 918820090991296540) (lf 1237015) (lf 1237015)) (node (lf 532509) (lf 1008911876090413120) (lf 532509) (lf 532509)) (node (lf 7047274597) (lf 1130511270018580522) (lf 7047274597) (lf 7047274597)) (node (lf 3219847) (lf 7010510435711887654948) (lf 3219847) (lf 3219847))) (node (node (lf 516127) (lf 8855256905078282829868) (lf 516127) (lf 516127)) (node (lf 125908377182341) (lf 1035953265466703958) (lf 125908377182341) (lf 125908377182341)) (node (lf 2007267) (lf 6493884492663606050824) (lf 2007267) (lf 2007267)) (node (lf 136347495333899) (lf 972888582535184458) (lf 136347495333899) (lf 136347495333899)))) (node (node (node (lf 9463472261) (lf 85769020735512) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 1080976068271767604) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 1130534357749841932) (lf 14295916739) (lf 14295916739)) (node (lf 3162391) (lf 828752500785184780) (lf 3162391) (lf 3162391))) (node (node (lf 1433759) (lf 131948912230424) (lf 1433759) (lf 1433759)) (node (lf 3691421747) (lf 105558888153146) (lf 3691421747) (lf 3691421747)) (node (lf 15101296856) (lf 16845832224) (lf 15101296856) (lf 15101296856)) (node (lf 3375445) (lf 972859988789952534) (lf 3375445) (lf 3375445))) (node (node (lf 48930482233367) (lf 918820091662532636) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115691372703) (lf 1080969471202246720) (lf 106115691372703) (lf 106115691372703)) (node (lf 15906676941) (lf 134702926594110) (lf 15906676941) (lf 15906676941)) (node (lf 7113736203) (lf 90166933454884) (lf 7113736203) (lf 7113736203))) (node (node (lf 11208532131) (lf 9150449846254446313516) (lf 11208532131) (lf 11208532131)) (node (lf 14497136836) (lf 8855464099248444571744) (lf 14497136836) (lf 14497136836)) (node (lf 2007253) (lf 828744803935240200) (lf 2007253) (lf 2007253)) (lf 9060433978))) (node (node (node (lf 1237127) (lf 116553870114840) (lf 1237127) (lf 1237127)) (node (lf 130303739076749) (lf 125351037190196) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406084) (lf 1130511268542185492) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326241) (lf 7969876222341210996748) (lf 3326241) (lf 3326241))) (node (node (lf 11879456909) (lf 7084324429206577840156) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091735) (lf 1080980466318344250) (lf 105015777091735) (lf 105015777091735)) (node (lf 57731139018789) (lf 134702523777060) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490145) (lf 972878684648833046) (lf 3490145) (lf 3490145))) (node (node (lf 85232590957989897477251082) (lf 1080949679992782876) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4765294659) (lf 9150611993433217990732) (lf 4765294659) (lf 4765294659)) (node (lf 132507192058063) (lf 1130514569895690302) (lf 132507192058063) (lf 132507192058063)) (node (lf 918828887084204043) (lf 909818391173873702) (lf 918828887084204043) (lf 918828887084204043))) (node (node (lf 6778429477) (lf 94565114265644) (lf 6778429477) (lf 6778429477)) (node (lf 112163810721930) (lf 1130484879457419272) (lf 112163810721930) (lf 112163810721930)) (node (lf 206716307161176) (lf 7969732104954111623176) (lf 206716307161176) (lf 206716307161176)) (lf 1008918476045942860)))) (node (node (node (node (lf 548899) (lf 7114276875) (lf 548899) (lf 548899)) (node (lf 1035927981531652230) (lf 1035927976698888244) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1695823) (lf 134699301863432) (lf 1695823) (lf 1695823)) (node (lf 3227907) (lf 5682263784414951669772) (lf 3227907) (lf 3227907))) (node (node (lf 81000834017446539126980612) (lf 123151745237016) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 1026920777309962294) (lf 16040468655) (lf 16040468655)) (node (lf 12691792317210438565912) (lf 1130512368188047382) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3424567) (lf 6125057704176870785044) (lf 3424567) (lf 3424567))) (node (node (lf 46732801155093) (lf 1116978477548339228) (lf 46732801155093) (lf 46732801155093)) (node (lf 16644513974) (lf 1080990361923141690) (lf 16644513974) (lf 16644513974)) (node (lf 131407143526567) (lf 1130511269750145062) (lf 131407143526567) (lf 131407143526567)) (node (lf 3482023) (lf 96764002959392) (lf 3482023) (lf 3482023))) (node (node (lf 990878240020267148) (lf 954857684640104492) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15369543875) (lf 1080980466318524500) (lf 15369543875) (lf 15369543875)) (node (lf 132507124990128) (lf 16845176912) (lf 132507124990128) (lf 132507124990128)) (node (lf 116557292929076) (lf 891817192172601406) (lf 116557292929076) (lf 116557292929076)))) (node (node (node (lf 1597603) (lf 136347495776267) (lf 1597603) (lf 1597603)) (node (lf 58827026571307) (lf 105558888153140) (lf 58827026571307) (lf 58827026571307)) (node (lf 62128917192721) (lf 1130496974353940492) (lf 62128917192721) (lf 62128917192721)) (node (lf 3260685) (lf 6272568601973985820684) (lf 3260685) (lf 3260685))) (node (node (lf 81605370723245044590002182) (lf 116554004594712) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751783085) (lf 100061598629942) (lf 106114751783085) (lf 106114751783085)) (node (lf 794715) (lf 1130512368456482842) (lf 794715) (lf 794715)) (node (lf 3195211) (lf 909828289731313684) (lf 3195211) (lf 3195211))) (node (node (lf 84023517546408279848181766) (lf 1008892084880883740) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11658630516849915559964) (lf 1080969471202082880) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 66528037642341) (lf 138000118644778) (lf 66528037642341) (lf 66528037642341)) (node (lf 3441023) (lf 7453250307880231714852) (lf 3441023) (lf 3441023))) (node (node (lf 104464276209814) (lf 94563771826220) (lf 104464276209814) (lf 104464276209814)) (node (lf 12027664488512300269574) (lf 126450951569494) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2023651) (lf 6051198663690790535176) (lf 2023651) (lf 2023651)) (node (lf 864791193073483830) (lf 130854232637520) (lf 864791193073483830) (lf 864791193073483830)))) (node (node (node (lf 10000375941) (lf 94561892663320) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 1035944469373550644) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972369429) (lf 1130488178797658132) (lf 48933972369429) (lf 48933972369429)) (node (lf 3326231) (lf 828753600296828940) (lf 3326231) (lf 3326231))) (node (node (lf 1187857) (lf 1035951066443415576) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 1035933474257109050) (lf 12282388627) (lf 12282388627)) (node (lf 15101296856) (lf 138001997414432) (lf 15101296856) (lf 15101296856)) (node (lf 3490133) (lf 6493992586751244533782) (lf 3490133) (lf 3490133))) (node (node (lf 48929945329673) (lf 9150503880653881835548) (lf 48929945329673) (lf 48929945329673)) (node (lf 864796144030826654) (lf 8855392030659290234956) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 62129856929895) (lf 138001998348358) (lf 62129856929895) (lf 62129856929895)) (node (lf 85771235524636) (lf 792724800862027814) (lf 85771235524636) (lf 85771235524636))) (node (node (lf 11476983971) (lf 954857684774584364) (lf 11476983971) (lf 11476983971)) (node (lf 14497120392) (lf 1080987063388291168) (lf 14497120392) (lf 14497120392)) (node (lf 8121147447) (lf 693629111553441800) (lf 8121147447) (lf 8121147447)) (lf 123154362794042))) (node (node (node (lf 1677860873) (lf 125351036878872) (lf 1677860873) (lf 1677860873)) (node (lf 1062944631225090188) (lf 136347495645236) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834291348) (lf 137998642053140) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3326247) (lf 675621310113693716) (lf 3326247) (lf 3326247))) (node (node (lf 1543675923) (lf 774704903854850076) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669463) (lf 7114244154) (lf 135802102669463) (lf 135802102669463)) (node (lf 1603338648727093284) (lf 1130511269615927332) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3424613) (lf 1071939182069088278) (lf 3424613) (lf 3424613))) (node (node (lf 86871888846986) (lf 85769021243420) (lf 86871888846986) (lf 86871888846986)) (node (lf 13624713411) (lf 1026937269984608340) (lf 13624713411) (lf 13624713411)) (node (lf 1080995317645164718) (lf 1103512763341062206) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 1008900880973791243) (lf 1071947978162110502) (lf 1008900880973791243) (lf 1008900880973791243))) (node (node (lf 94569074278532) (lf 8486511174787770613804) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921869) (lf 134699301470216) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905708437688) (lf 747672310303211528) (lf 136905708437688) (lf 136905708437688)) (lf 116557292945492)))) (node (node (node (node (lf 1204357) (lf 1026943869403299936) (lf 1204357) (lf 1204357)) (node (lf 7046750245) (lf 112155286782004) (lf 7046750245) (lf 7046750245)) (node (lf 7449747535) (lf 137997836943368) (lf 7449747535) (lf 7449747535)) (node (lf 3318163) (lf 6272559594774731063308) (lf 3318163) (lf 3318163))) (node (node (lf 95118293049477) (lf 136347495383064) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226791) (lf 1116992771199549494) (lf 12819226791) (lf 12819226791)) (node (lf 16711950553) (lf 134700241584150) (lf 16711950553) (lf 16711950553)) (node (lf 3350935) (lf 7305649324896429572116) (lf 3350935) (lf 3350935))) (node (node (lf 117108525670547) (lf 7822239228152575868956) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959775259) (lf 918839884214009920) (lf 3959775259) (lf 3959775259)) (node (lf 131407143297191) (lf 1130522264866586662) (lf 131407143297191) (lf 131407143297191)) (node (lf 3252619) (lf 118759604551712) (lf 3252619) (lf 3252619))) (node (node (lf 2214846487) (lf 1026915279751774252) (lf 2214846487) (lf 2214846487)) (node (lf 14295867589) (lf 126450683035734) (lf 14295867589) (lf 14295867589)) (node (lf 974931) (lf 134706147213416) (lf 974931) (lf 974931)) (node (lf 6040223755) (lf 104465953521726) (lf 6040223755) (lf 6040223755)))) (node (node (node (lf 1409359877) (lf 85765799510040) (lf 1409359877) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 1035933474257109044) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396716473473078771728) (lf 1130507969470382092) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3211535) (lf 6125012663782550487052) (lf 3211535) (lf 3211535))) (node (node (lf 1433745) (lf 116555346771992) (lf 1433745) (lf 1433745)) (node (lf 132504104607917) (lf 100062672371766) (lf 132504104607917) (lf 132504104607917)) (node (lf 745559) (lf 137999044902938) (lf 745559) (lf 745559)) (node (lf 3391821) (lf 855765300040679444) (lf 3391821) (lf 3391821))) (node (node (lf 86871553228934) (lf 1116978477548388380) (lf 86871553228934) (lf 86871553228934)) (node (lf 35738356211759) (lf 105560230543424) (lf 35738356211759) (lf 35738356211759)) (node (lf 61030076604459) (lf 1130507971886301232) (lf 61030076604459) (lf 61030076604459)) (node (lf 9328558104) (lf 7969786163542802956324) (lf 9328558104) (lf 9328558104))) (node (node (lf 53328528744465) (lf 1035922479140782124) (lf 53328528744465) (lf 53328528744465)) (node (lf 13893165251) (lf 1026943867054456922) (lf 13893165251) (lf 13893165251)) (node (lf 2056403) (lf 7305577260705321746440) (lf 2056403) (lf 2056403)) (node (lf 100064886997046) (lf 1071964470836527172) (lf 100064886997046) (lf 100064886997046)))) (node (node (node (lf 13221666949) (lf 94564040146968) (lf 13221666949) (lf 13221666949)) (node (lf 11068262641749675245580) (lf 6040502324) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1531272257522515988) (lf 1130493676355878932) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3195163) (lf 7969786150348663422988) (lf 3195163) (lf 3195163))) (node (node (lf 5435957261) (lf 1035953265466703896) (lf 5435957261) (lf 5435957261)) (node (lf 34638307581975) (lf 954875276826345530) (lf 34638307581975) (lf 34638307581975)) (node (lf 7181492323) (lf 134704670638112) (lf 7181492323) (lf 7181492323)) (node (lf 3227993) (lf 828753600967917590) (lf 3227993) (lf 3227993))) (node (node (lf 1269787) (lf 8486457122796149047324) (lf 1269787) (lf 1269787)) (node (lf 35738356162593) (lf 1080976068271849548) (lf 35738356162593) (lf 35738356162593)) (node (lf 62129856897071) (lf 16845832272) (lf 62129856897071) (lf 62129856897071)) (node (lf 954848891969896476) (lf 909828290939273254) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 15235113123) (lf 8855392013067104190508) (lf 15235113123) (lf 15235113123)) (node (lf 58829979607107) (lf 9150666049822886068324) (lf 58829979607107) (lf 58829979607107)) (node (lf 7986798647) (lf 101164196823048) (lf 7986798647) (lf 7986798647)) (lf 9329000506))) (node (node (node (lf 106507) (lf 136347495333912) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 1117015860944044084) (lf 3288719399) (lf 3288719399)) (node (lf 5839052823) (lf 1130534358286712852) (lf 5839052823) (lf 5839052823)) (node (lf 3522857) (lf 675621313334919188) (lf 3522857) (lf 3522857))) (node (node (lf 10403094675) (lf 9150359765465805717532) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 126450683035706) (lf 105015642742935) (lf 105015642742935)) (node (lf 1099008066820260004) (lf 137999715794980) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3359079) (lf 972862187813208090) (lf 3359079) (lf 3359079))) (node (node (lf 18143888236565) (lf 8486511165991677591580) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161600707) (lf 1117009263874195540) (lf 14161600707) (lf 14161600707)) (node (lf 1974385) (lf 138001863278660) (lf 1974385) (lf 1974385)) (node (lf 94565113888779) (lf 101166479114282) (lf 94565113888779) (lf 94565113888779))) (node (node (lf 1026915284114751620) (lf 1035922479409578028) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1495237412451287052) (lf 1103473177297993736) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056429) (lf 828759097586614280) (lf 2056429) (lf 2056429)) (lf 116555346771979))))))
set_option maxRecDepth 524288 in
private def p32554 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbb43c2807b19e241be69e8227181541b62ff829f20d609cc834835905da0bfc64950698066410401b80d1036a0fc46478c8919023264127853f094627ba815d02b19191e1605e8784a05733246938cab1a66039c141808101f6194621584a3001508062ff82010ca2021c8159049053e41a4139906b83ae092a834d04920c635a2833c35b0385418e1b182ed06a141268158d090ca24124692821d1842013c7f9503386b60b741a8502b8ca208041358d4d00b241248158d25044240ca815c071053e073c8158210a0b30f0c290503d84423532819cff31841194632880c320791946627820120c2339c06d829500fe17fc8318d3904ee416481e80c9036a06cc6518cc1030219440a6814720cd194607d8067140a40cc82680b7050a349410882dd0266193c32886110c2a199c32f81c5096e05b281ec20120c20a5481e506798fe308402e9000a0b30804830829520b240f681e8354a0b3313c1008ce700664104660818120c634e42ff8277039e34941428069006e036c819807f01a206d41f88ca31b22281407d84a320b1418e627820120c2339c06d9033052a01fc1268261049634240198037008e41046608181012618c4308865d20c60d5406881b507e2328c6c880fb20cb128c0b65063840240f4830c5ff04ea09e4045829b20bd412610085ff017202f405f8355057a412413a827920bf07441255049840202f405f8355057a35344e880ed06d64124610505d87e63ff42008d8b1b0636641b7905a8d571cb4355505b883601ac0d480b70c7a190430886190d8a1abc21c84b5076d41660b680b70d77197c30ec72f0c7d002e0b6865f0cc6185430e863f0d7602dc00583e0840308046b450578cc61c4435d50558cce0712826c0fb00ce4132828c0e720a1414e1aa80d506b6105c828c1c3016e40c4333504b811205da814d0290302021c627503b8b8216d403780710612274a100d0351a720804012802700da02ec06480cb205a30841aa8cc106c6339c814904b1a99080681d82011a9a0d8c1aa9045817a0b12100d0351a7208041278d0904a6313c02c80872076339c8228c21209605f4053904913a1412e03280e7206609f4041904b036a06cc6518cc1140a0534827c0fb016e413631e863f0c82184430a86190cce197c32981c502da12d409a504b86b24126176904784423492822c059208703b403d5041836640b281dc0bf206a34e410082951a9a093c6848253189e0a7c6928059044201ec610502f8caa1c4433947718c9e1cb431346498cd214c63978648840340bc6b483631a9a080429881f91a12086c692877105da0d62817c2010ee20d52100d03b04011dc6298829f052a34946a6821b03f23422100c7750ee2080481a8d39017a06d40d98ca3198203ec8178d911ffa362c23f89e0a07f1cd438d503d86c635a281ac08b206940ee30084bf096e134c4f15039809e01ea383c7310e0d40de177813c8ceb19d405b861f0c8940d614d8246840340cc67341f983f200841005033833606740cf8cc119461e0e04490328a6314c44e98782a06704140bd50318e5a18f2817ccc119ce40a45028081094627bc4dc823b02da197c30a863f016e03a46cc502982fa05fc0c08c7f189e367602b80a6940b109c21189f19b163ff46c849d38192032c1ac47838a6227444e9829f052a34946a682210f0630824e9c53113a20d443c18c211ad20d8c6a68221044e34942fa8d088f071e0c03d49d1817a02fc1ac471580e20a7c2fac1cf042114c62ff85bd0b5a17d42988c21079a13f2298c5310b6a16b46d085f705da089469246238c461c523c2c36b06a91e0e2ff85bd0b5a014c02a85028efb17443068fd70bd514c62fa85ff0b7a16b427e87850a62164c3c145319b4216b42ff85bd09fa16d4298877d078e14823c1c783140627c41d083972052274a3bec77d13fe27b41d08397205227423c2c5bd0b5a17fc3c284fc8beb36742fa49d5804600dc0fb45f58bfe16f42da85ad09fa17d43c2c3a1072e28144f9878513aa40a61f783dd1b2136768148d9ca05b02240bd4d9da05636742de85b519463684291847b0a6a279a7edc5d11fb540ae1768d68a0530bbc6b443538b7a16d4291435186a6033c1a85027854615f40688354a04b173c1cf84ad08dd076e0ec81db0b91408e2e5849d0be9408622f901f8dae17bc312c6250e55407604d8414a0371c8c345c7310d1540662f285cb061e17e280bc9bd064a267a80ac5d10bdd404e0e980388d271cd43495011888e117a807c13105c5403647d8333133d1b4e39386d28cb3189432c46e38d9e1cd4371500b8b9617d2804c369200f0b0c15d80d489d700cc01a84eaa00b173427e860708dd3e36222845c9cdf39bc12e8f8ca007022c0e8829b048940060368fff81e201ea1f4c37d07d13ff6046842d06fa0fc27fdc123006607f27fcc6b11fef1c4432a41d5818e033401c41d383a607542e44ff58206114a2fdc5e30bf53fce036807a9fe312a420a45fd893e17f27f7c5cb0bf93fb621c8feb8d563fa639686c487d3023421683e89fcf128c60a4fe5896218227f1c3dd0a893f862f684f31fbf1c8c37ac7310de93f761ee84a49fb717b47ecc60d1faf1c84399c7350e653f562ea848d0bdd2e367ea8b8d090a2eaa7eac489091e2df27e9c5d70bdd3f46227845100713f3e0eb82990431) (ReplayFast.packedGroup 6 0x30c6ce485f90be315c612817f1851315e0c3818118ad217e62d8ca5030a30b230fd0d10c3e0a8c1528d03003e014402990b52082280442f821b18be051c644485f8436217a681c06d0bfe01ec0608be18b3615e242fc85710be014c84b8ca702ca20e2500c06f036a40da4ffc5750afa15fc20b82b48c3f0a9430890d113fe066c3c189a30402080c81a85bd0b6a17fc30f853f0ab2158c5f08ffd0a56165c5004be199b2067c64c49ff80da066c4ff801f206e19424ffc06d0ca20bbc4e8807a9347270419289a28ca342bc640819d1909187e0cd8cc9033a067c655878319191846152820100fa01a4141861f01ce434c86789ff010a02dc31e86110c62194401d804f00a60154830903517c2086c6188cf707f2025a5f0d0bf215a30da328c6150b6a16f430f90d3040201f486789ff00d2039c1418085016e18f430886c50ca214ac03685ff00f603b48308597206a088c85c90bb17c234da328c06d00fa080430a85ff0b7a16d42d68d0300f603b41e490610b2e148c27e90bb206a19440fc90bf043630c2681c07d0c2a0804300801f009e014482081991a0617fc2de85b50b2a148c85d8cbb1b2e142c84c4d03809e418402a805301ce185410085ff0b7a16d42c28597079610fc21d852309960fd43288e6f1a0527fe869807d13fe3ff485b49ff80da01f430a82010c0217fc2de85b50a56165c4ff90b7011a0fc41f6802306ee410c20a50b78446363a4ffc06d0c0217fc06080c700f6008c027805300aa418420a83ef217242dc4ff50d380fa43461108223183d347e6998ffd1a61187e03e82010c3e347a867c41f219b109421490b11b19432e0e6850f0411432638f8670a18f32346318c03218b052409950b7a16e33ea861c21b04422ff285fc25d04a633aa30fc06d00d20a0c85a807b017a02fc076835520c230b466e835b206a01fc30f8253199142d6029821b198941c681c8c2c8c571c7c3154d1f84422fe230ccc151ffa304a03ec2010c2a01f403781b505de0d6406280d30536342c09e87831952331c300803501fa0fc463081931a3605fc29f84a312ed01f630a807d214a322c30c819f198d01f603e8081010632a468581b320e1186630a8c8b00ce080485f8283016e18f432086110c32199c32986af198e019c85f90b5029a053c6008d1f07960f3468c8d171a460dbc23f8509077942d685a8067026604d416e835106b612e40e350c19a363ff468c50bf883e347285ec067016e41fc09c50b581ea03ec85a50bb8b0a160c6cb50b98a16143c6c44be197c227fa85bc24d049e40d469950b5a08232a2859c0d106b142c67fe8d86a15f067c0d28ca4a15b093c61850ab9a36143c6c250a98e5e18ca853cca91972143c7fe8cb6a14b03ac68e50a38e661bca84ac4f3207f16a481f86f2a10f01640534be1a10e2f824ffd09513fd42860ce8181016e025484fc63d0e5a18c284ec087009e029a84dc559162942665e58b1702ca262284bc601009e01440cb50958ab22802849c42508523612310c6b3016e188432350918c32423e32080b6a11b02dc1dc864121171c7c357508980d201ac68c508784722c5a842c5c10b6a0c241b58350a1070dcc23f83bca0f7143c1dc5071a05a0a6c835c033049541a621284291407350c7fe8d4093df14fc1b984a307cd19465008563140518563289061206a080430a89ef1a55415e3298132987303d407d9041195527be10086510c2a0a7c038808313de0dac1a8835505ba0bfc05e819b0366324c667907120f6051c03d805118d1187e075841f0c3d0ad615a80b693df080432886151a791a26028807a8c2b418481a829f00e2180417689d106b2084406180d1033606cc01080370392073c0ca83f10d1218546658cad187233b46938d430302128c12b88f68c2b019c82b89ef0c2a093c1298c3093df019c4f78cfaa0af18040ca8c3719d632ac6648d3304ba060425188f68d1306d4061903520d23232328c29f00e219440e790570ca20a7c10087850d12066c0da81b306d60d4416e906aa0fb41fc05b5059a0b202da83ac71f0ca541ae043906b1a7a41d483e508188fe324a83ac05920e941c61418c93199e32c403380fb01ce04cc838907f8ca61c7c320507da0f2324c83dcc0b00ce0a0c0718ccf196241c40a680fb20b3190c7fb81328d130a7c3c28651039e021c03880d5042616f42da90588c3f02dc2c282b58c8a0ad430f8688a0f302040418caaa0df03ac0718c188ca30a7c328835506b20bb41b5502b8e5a193a328c6510bfe0a7c043906b04e601c410080bd033606d40d9902b01060a2483c821105da40e4837507980e233b46448ca7198a039c2159079209e051c0a68c5f17fa015c03d5079810e05f40bf80a700ae317a83bc04f20e9413e033904ea0eb01c403d5031a062189a839c47f027141c66498067085602da836c29f00e2415e1768210a0570a7c038821105da34aa328c5ff053e021c8358273040200840198037208241c405e80d1033602ac05383f107e605f432881b5205519460199041039200842ff829f20d609cc0388083051241b4033865113de32b46a180fb0856128c29f83e520ae05b2331c7110cc527be113824f0c2a01ec60a46158512020c212853f13de08fc34086150c7e02dc07384a3194919466768ca7198a33ec07d80e70ca141c614f807106b2)) (q (ReplayFast.packedGroup 6 0xa1c07080b68beb0b748a280cf019245548ae85f519f30344061806519f63ff41f88cf906da11fc1db515fa24a4564675515da2aa0b7406880cf0192030c108803707e208ac6c75155a24a0b7453391550a7e4564675915b845634da8acc0cf019217d28aac2dd228a033c06480650422085c0e7850721064554684822b1b41455628f8cf9045636228a3c507042545163c19145036632541028c8b224a32341438c8501c2066c0328083016e18f439686c501a2033c3058ca30af215fc64d8c53899210fa102c1b30f06066c06880cf00ca08146298c85192a0384145914522aa451c05b86410e3e19c410e8c89224232340e682090a0e15f487251558f06314c1108c8e98a701d4629915522af03848378ccaa2ab314c1028783036617042da8203061a299c0cd80d1019e0194110821d1a7e332c67685650e221954336914f22a629ca8a1c42b1409314e0d982251aea314c067821d044a450c1028783036617042da8203061a299c0cd80d100ca45342b2871122a6453c6725153867a2a4a8a8ccd91ffa335a8a7c66d0caa066c0618065029a04cc09b80f5096a05e40be81c498a70874112914318a6453668391211a6d452e66491211989450e0708ce498a70814533819b01a2033c03285650e2219543368ce514e7066c0618065029a04cc0e180f5228508160d9820505be0f6e1128d74840b06cc3c182050442419a102c783228a06cc64a828b190a03840cd80d1019e030c0329147016e18f4396863114e6309c01e82051156314c07f817902fa02541f983ed19320fdc64d42058f0629cc613803d228a06cc64a828b190a03840cd8065019e451c05b863f0e5e184c31e872d0cce18c453380bd018608141ed817902fa070c049914986b6093416243db8f06321406880c3006a03d407f83f10032314c64c83db030e0252539c783228a06cc64a828b190a03840cd8065019e451c05b863d0e5a199c7f38c5302a608746448a73210d451e041807f191a44cc61351458846109c64c8ffd192d450e0be8178a283108c05b50679a7e0b7c6474a7382fa1e0c0cd8c89190a419c539505f833602f406785ff04ee331483382c48acb0a140e680830c8619cc05b82090a0e15942be8a048ddb0a54852461d803202dc30e86128d0b1bb43424ced99da349c045905ea27f0bbc86a513d852e15f289dd13b198144860e89120a2770c8469c513987e2350a353c71f0d4d44de0e88274a26b03f450046b38d3e1aca899c08704c6091a898d09f016d44be397863f016d1aee19080b70d7605aa7f4c0b7087e3fa431e512d852e164a895c0e1198d44a607c80f719521e0c64551279a4e0c8469f512581162962891c17d0302421c61e51218116098412448ab829222aa88fc2ed06d141b644e832510f933860e7906c993b338464e511d864a2c4288cc06501b2446288dc5e9063544660498079222f18ac31a511581f604ca889c3210479444603890d6a21f06cc886c29506a9442e223845ca213020c11e510786560c8c51641778112180414982c5017a03bc0bb9105a05a03fc0cc51038112180400f805d00b24372880c325138143fe148824aa1fb0194070819f038604cc87dd0750cd543e681680ff0f06340c62988ab82a6321244dc89b064622aa87bc06d00a23ffa87ac6af077143ce366869f0c7518e634286ed0c7143c665390ef81de09ac16250ed922624ee192893aa10f021c077826b210d43ae65490e9844a32fa873c325113529660eb8299049521ee873887b14b2045448950e7a1ce044c08b8960a1cf22fc08c884ea1cb182c65150e38526084233ec7170cf9438605b9031a06201e286fc01f009e43760cc817899c33384642815917e533860a8814f17f1327664e8ce1029a306a86dc0bd01921a2286cc373076d408622384932041189631286d6a1af0a4c2fa4a6794ce2c0425f8af694e7180406780bd14e60b1286ac36306a128661928a18a1a717442f650d1854a0da2539c26b033101f603e8d0e8dcb1cc43724a67864a29cc25f8a668e4b1c9c39246458c8a02da867ccb30f063252860c78319611b4639886d0a17f0fc46b750b986c632c285ad0b11add42160449084a14b06cc1ac50858492091c01980cf20591e0e0d887829fcf02247f35073811200f401f8c3f18d63f9e07f818b02f1340e0a6814918b5187e655853f19710abe15282af0c2a187c68982231acd27ce7f38bf493d710d41ee8d8c855f0a8c15783550c3e0a941b549c793e612fc4f542af8546187c81a82a501a2066c0d981b50afa41e41b590850a3e0d4416e89c71aae109c15382af192632c423f80fb2179271e4e484bf138d30e613e827f1a15274e0338d31187206b4839461f854a187c03e82a3216a42e44e982ed1a063004737c22d1a45340e0288d0293a7187c152807d216a0a8c85b8651206a41e44e9835106b20d6c06885790afe39bc6458d0b214a019c13e82b52177109c21190c09cdf0a941088021039e340c7378c1f044e341a85cc2a3216e18040c990b900e20bb44e883590422030c01080a710be23dc25f88f4a17318040c98c8b198e32a4630814702fe20e285bc1b505de0d6285ac2a500fa0a8c0d9904106b200cc00f82ed1a0630040fb90af844e33a2856c0ed213940de07f90409cdf08a41168c0117fa36760e781f691db0c944764c57817a) (ReplayFast.packedGroup 6 0x74410e8d088d07081466080810336019450280b70c7e1cbc340865f01a202f40618321039a08f4126902902d605bc00a84a31b223ff41f68d8b07e6416c6cc42a7826e06d434190a7054e033c1108ced843a33b2853c683040a42c4826cca9044232b2341c42b22ba08140cd80d1018601943418a67195243c483c8cab0c3e02dc29f8ffd07e21904853904d196d43c61029121043a329a341c137036a1a0c3058cd08d0710ac8ae819b00ca020405b90b10c7a1cb43188137036a182c04080cf018634b41239133049a1a0c61f50e98c1634b2858d15d0186034409b81b50856066c0328081016e42c41f8836d1ffa190438f86af21d2331c83d8cd6a1d304dc06180d1036a10ac0cd8065010202dc85883ed07e618f439686c50c1635c42648438a163182c8588d6ea0cb334466c83210a7e128c5804137826e4192858c4a320fb14fc18f8b00a0cb322c1128ca0a0bf328c2de85b504862c54340852b0e5e3ff431f8c99084a02da826c36d0e3e43d2737c0cf018607240e6824b191933c63058d38954710942149150826f2a8c09b8cf08e3b1cc438e85a89a470734190824d047933c61128ce4987b1b1421c4aa3826e331a327c34122a51596551834315a10a9e3058d14826f04dc1538565187a193c16e90d51a25193e09b82a70aca0814654814d01c2066c03291150c9e1cb433381c70992347261ec2a7026e1594339ce6f1a1d15962b28633844208946a545658aca0b7486a8633043a33c2319c205196202040a680e10336019489091231a56413414280b7083a108c21390b11ab5159610282210c6632b465883630ac918ce0cd8221029a0384032808101f6445487e865502fa060438885650c8619cc10e863306c630f48438cf09a2f0c841a5413786b6345c09b42a7840a0a9a68bc20505ba0d44153c12f036d04de1ad814d01c208140cd8065026e15946548081222a193c32a872d0e2218c432190bb016e0a9c674cce90456348a153c205195202041ad80e1017a033c1538d0f210e0b1461a824d0d0700f43414565840a43a40cd8221029a03840328081222a195438886430ce6159410e86328acb159468b4d7f8a0e15f268bc21d044a4532341c1810125198669c91211a111596032814d0336445432a87110d06020407080d1017a033c0e68285058a09342b2823e8c67066c06880cf19da073414280b7041241a4283833f8afa353209bc35b040a18040ca833f0c6602043008205032a01940a6819b0c664454329871f0cc203ec0be9065026d18ce10280cf0442087462d4137829a08140cd80650c661c4432a9115026e32e47fe847f196d18ce0a680e10c5a18cc5394c5ba1e232b2319c6430c0208140ca80e10336034406780c300ca010c3198ffd07da10040528d7b1afe091c20d8d2f050a02da319c041019e33ec110863294e7019403c4633a1de350a19fc601040a06540be814d01c2066c06880c300ca32a404080fb222a193c329872d0e3e189c330816d0946346c1f6840122c2345a102c19b01a2033c06185c10b6a1e0c0d98205228a0cfc319830d22563454663916522ce342c842824b049a00cc01b817907e205f468d808514e60d7c8a98d0f229e44cc3888c350c6e024a539c14d22ca44ac0e190fd0cda44a43888c610c6e3f9c0498c348c67451406880cf224a22ac8ad86329157180404180851992347c23f84d31a6a13244034633a24a0cfc8a281b3033601943198d2d199203840a68a73016e1904455871f000a415a539d125199203440678601051e34e42be851f09a634d469884c908fe0d1457948aba28a4494664814d01c206cc696833f033602f406780c300ca18f4320872d0e3e18c43338653026629cc07a835b06be05e4693817d058a45b412680928c6745140d987830336030c032915d20be22ac0a68cd122d2316c143803d01fe02dc0bc863d02fa1cb43188093049a095c3198cc4a0bf457419f91450366066c032905f000a41cc099828720f9417e8ae833f228a06cc0cd80d1019e0324061806520be05e4019803501ea0fc409986550e22190c35880b7050e0a241098d6f1af2141c28f90831ad9417e03a905f22ae06cc82f917102fa0cfc8a2819b00ca02dc31e864122da1cb438f91190cce194c129813722d6332a8b8c28704fa34fa82fc17d228a299c0d9819b01a2033c032860120be45748b680b7050e0a2411d8cd11af215f428f84d31ae235b48b7c4c908fe2bca8b6c33f228a066c032863d0c821cb438f86670ca604cc09b80f722d245ae25c81c4a2d330b47f38c5aa0bf05f48928a670336019404780d92232093411b8257016e18f4396866720be18ce0e7910303ed17d628f857c867f451410281b30336034406780c300ca17d48958d15198e053485d916522ce342c842824b049a00cc01b81d102f20fc4674817d1a36021419f872f0c66024c61a9133044e343a19fc63f0cd202dc19f81c2a2cf08148b290bb228a331c0a681b31a2a44ac0cd806501060a1c8705165807a00fc61a8fe718c1458e0329161808601e22fac0d1019e17d48adc42b083a109c50291558afa147c6c345f5836645542fa822b1ae917d68aa91250bea456a8afc28f1a7117d62fa86af0e3e19040cd806501060a1c05b915d81c2039466e51558bea1abc38f864105ba06cc0cd806522b2457c6798cc50106))) (q (q (ReplayFast.packedGroup 6 0x81409b912520f2415c0cd806506960cfc6bc8d2d051202dc06880cf0192030c621416182ca058419f823f040206d409b912521ca44ee1448c8d08fe15ac5d050e5847e06d4155813720c6415c102912520f2066c03280b70c821c7c3298ccf192611fc66a423f82fa0d2c82b833f0556081409b912520f2066c0328d2d1af23344144817f030202dc6358c3f0c7e421c62b872f19e609343098681047d0d2e82b833f040a04dc89290790336019485f80b7069642d267cd07919f205c407d90e499f3182c89d4241840a04dc8929079047a09040e58d090a7e33e285ad057067e04dc06880cf0192030c8918c43a16a0fc21a5c137224a0cfc6788c43040a04dc892907920ae066c032833f217e02dc31f872f0d02197c190834b02d531be1f983ec9887081409b912520f2415c0cd8065067e42fc05b863f0e5e1a0432f82ab017a033c06480c302fa310c8a6885f229e0c8489c8171002603e411e8c6f049a016c053514f999205fc631514d9886081409b912520f2415c0cd8065067e42fc05b863f0e5e1a0432f914d064205c41a5c015002608f4126834aa29b05f41028137224a41e482b819b00ca0cfc85f80b70c7a1cb43628627055602f40618d351992060461b908700ae02a467583f3008210e40dd8078a293052403c514587e610e2832c14902693356032814d0269310e19f820502ca05f419c81b719aa05fc0c08c430c1631fa621c0fd024604dc892833f217e415c155820520f2066c05e80cf0192017c02b8c372272310a66ac137224a0cfc85f833920ae0aac10290790336034405e80cf0192030c6738cc92272419466a837707e10d2e1028137224a41e482b819b00ca0cfc85f80b70c861c4434e86410e3e1abc15580bd019e03241dc8507042e0b1416e835b069544e603280b70c861c4434e86410e3e1abc31f872f0d020dbc1dc85070426085c0e482dd047a45241a5512b8042084a894c47f1931448e09b9125040a43f6533861f1981435e29f83e6a17f0a1c8af50b58c821c7c357836d006e01948a383b8a14f0b741085057867e10a420d8d98867f0ecc06880c300ea0cfc210841b1b1a34de1f8837707a50cfe06880cf0af215fc2be8507026e081489290790336030c032833f20ae34dc6cb8287016e3fa4320843b0e3e0fcc35783ed07720dcc6c75057867e0344067857d0a0e081409b91250186019482b90a707720db41b983f119b1429e83c819b0d5e1c7c32080b720d30a1c664505780ca030c068819b026e44941029079019e15f4283833f1fd20ce415585790afe03240db8c53045633fc6af82f321ad3fa636486cd0e3e1a7c3578647077202dc1b68373050e35a61f88d329a9741e46558cbb050e2b662648fe8867f0aac09b8205067e32cc8318cb0867f0cfc66882ab026e418c667433f81a2033c2bc857f0afa141c0cd80651a9606d456c80fb067d352e06880c31ae2132421f86c90e3e1abc1dc836d06e642fa56cc2ab026e08140db8aa3a0c6324a502c62b0d910cfe032814d14090aae09b8205033603440678065055632b419f8d3f036a18546658c8f0afa17d40a680fb0a0e35042138a0588fe04d47fc83ba867f0aac06880cf0bfe0cfc8348be11a990cfe09b91250556349c1438205195a0c8483c819b01a2033c03280b70c7e1cbc32f8681067e35047fe8d430bea3534121c53f04860904009833502d51a6e1438321002a005c0b883df04850cfe1028137224a41e41558d27050e066c03280b70c821c7c35780d10186352c19f83b906da0dcc89c433f81a2033c2838509067d0aae06880cf0bfe2f84155435d8c420eea155c2ab026e1854668835d026e449430a82a70556081483c819b00ca339c55180b70c82329466483690e3e0c8456c86af0a7e1a6a1aec137055618541ae8cd08d372a8c06880c300ca158c66c8ffd07e2335c1b683b88ac311fc85e423f826e4494696820520f2034406180650082072c00c823f06da14fc85f42ab826e03440678d070af21854155856106be35e42c18d748ac3341c09b80d1019e15e430a836905560ab489282a7040a17fc2b08a05198234e48538273039e04dc8928205227633040cd80cf019201941088d6905ba0bcc1a58ca30d36053407d8b4f8e3e415a502c55914cd15861028137224a41e40cd8065196635e42b08a04855704dc06880cf1a0e15e430a8369224a42d41558adb169e08e4874d0e91a7143c60a690fca16b04dc89280d1019e341c2bc8615054e0da4102819b00ca42d483c82b515b62d3c2b4913b1af142d61af8d7921e2107c2128429216943c61af8205196604dc892907903360194502c0b7044e19046798a050e3e456464a865305ba42ee0a69114a127424c6c584211b2142c631e80b6a14f0d7c19089b09a0f17fc2cd4a0599e635441799158854f45c41408d2c826f04dc66380e1040a32a40408a050336019485d80b70c7a1cb436280d1019e0a9c2bc857f18a6347209bc137054e0814110821d044a339465f8d4b01a2033c2be86010b7a16d42938d0709a6365c7fe91210992363c69b84a319d30c8457d4137826e06d41ed4a05826e06d4502828b07b5281609b81b51a2a0a1c1408d0b1a1e448467442a7826e06d415386838d060a341478d148d0734941458d78854f457409b81b5019e030c1538d2519ce35e43418d390496) (ReplayFast.packedGroup 6 0x5c6c891430352020409b8065055634cc14480b70c821c7c329915f22a635bc1ac82dd05fe439485d8cd8a2bf04dc68d860b1ade45641aa42ab8116296415551598442356c1b18d42a2af128c8a9c60b1b21454620c806506e60ee287ac065077135a603284272122019487a40c584a208f200bc01705420a5c13d80d3018a128c1028ffd07da0fc41f9836d1ad1451e05b863d0e5a448e362843a9ad335a482bcd1d1b1f08846a24d69a0b60f9668c82211a8108166a180258442346a00bc1370c0217fc1f28579002e02341f6820507e1005e1f28579004a005c25181370c0235bc6c683551a0e1e142698cd90fb313243ec4785a00e0d8c81d43e5804a005c2518601086210bc6c2912321ca11fc25b84d315e5005e09b86010bfe005c046842f07da0fc42bc820580560ddc6b480d4802f08141438785094606a4012808100ca43946c680fb01ca107405b863d0c7e1904396872f0e3e1b1432f86810d5e19c40b580170af215f42bf8507188e36142fa8d1b05be073410440179b1a107407280c7019a03042188d85002e0f9411e420589460d2c102808d085e00ac1f8478580de009409b86010bfe08141438785011a10bc1f683f101aa15e41bb8d69a2a210523c2c4a3035202040328d8d01ca107405b863d0c821cb438f86c50d5e1e142bc857d0afe141c6238d850bea346c1128d8e988f10740728065087e12d41dd47858102128c6c680e50352019420e80b70c821c7c357863f0e5e1a0432f863d0e5a1b140378137018e03042188d85002e08f41f2816b01ea04fa00bc0650392005c0e683b9228e346a1f2c17d0c0217fc12683e5014e02b402d840a87cb363420e8c47012212dc21c420589460d2c89d83e51a3d00960128081040a023421783ed07e20fcc1b6878504f60a8c6b89057067d1e162ff8205011a10bc1f6860107e20ddc20a802b22a5081601284a30f0a05a40b2813721ca35bc151835906aa0b741ad90f119b100962518321040a00a4012802b019603341258d688f0b01bc1029157067e0a8c09b8355216e128c891808d085e03542bc82c30f09455e251806f040a448c046842f07da0fc41f9836d22ae09ec151905b1ae1455e2ff84a32246023421783ed0c020fc41bb841500de454e09b857901aa4546077859aa24735bc15190b71ab508162518321224608fc0458a59053a092c0e882052277022c14e824b006e10bc1f84205840a346a891c32107c942d6293857c87cb128c09b86010bfe0d2c046842f07da0fc41f9803706da0ddc20a83e520b634d414e824aa0b7020482bc0e520b50f9613d828101aa092c0778d26869734cc0458a59053a0aae1258d1b03a2081610e8cfa82c7449469a416188020f4a09bd15d026e081406880cf02c2058c65b8ffd0bea448a0b1c137224a058c1a580cf01a2058462b820105120aac8318d2a82c70d2c09b82ab02c2415c0b18205224a41e40cd8065016e0f9483181b5040244ec85a8ccf1ffa081409b912520f2066c03280b70c7e1cbc35b863d0e5a189c0b18c93029a453486b8d5aa29b01940038078a27705846ab50b5826e40a68928d2a87cb18fc39786b70d02197c83c819b07ca05bc0b6801521d20c846b68d791ffa435c6b743e5833602f4061817d21d240a43058d6d19a23ff40bf81811ade31ac61f853f00ae0f941f980a8a053339c6bc9029064209340b8801304790d2e09b816120ae08148929079033603440678065069642d436681b50d3e315c323c647016d43962518c98a09f128c4f84c5798ae0a1c1448d6d0bea35e262bd1251a5a34c42fa90be954710646cc4241a17e45320b1c163026e44940b0823f040a2a8c0db90b504020a2482b90790336128c62b8ffd19b2090464c4c5782c2081409b912520f2066c66b8c9704830534827416382ca05f41028137224a41e4155816120ae066c032823f154606dc85a8201051202dc320871f0ca61abc31f872f0d02128c0b18ffd19b232640bf818118e6311c8438c57049a09020b1c1630336335c64b84bf19a942d61558137040a06dc831816101a2033c2fa8d56954704dc0b09057224a2a8a82bc0d1019e450c819c5f5083a361a551c23f036a0cfc143820520f2066c03280b70c7a1cb4362834b067e128c4f7c60b13e10d2e0b0813701a2033c2bc85f50afe335c6298d86867f35b47fe84a31add08fe2518d1e82c3081409b912520f2066c032833f20ae05846608cab216a0a2405b416182c20d2c580823f067e0ecc10285bd0b6a06dc10085630a422bfa1a5c23f20ae0cfc1028137224a41e40cd8065036e08041a580b7051240cc07d8c8c869727bc11f9057067e058c81990e482c3058411f9057067e081409b912520f2066c0329151069602dc0db913b04010d2e11f834b0556081409b912520f2066c31f872f0cbe05b407d8aa3192945460b0823f20ae0cfc1028137224a41e40cd806502d227bc81980b6a29b34b41448d78a06704dc8928205033603440618065036e08041448cc9191a11fc2518cd51a6619541f8871106da1ac41db49ef8c821c7c329863d0e5a199c11f82ab026e08140cd8065036e418c66789ef029a070c819911493df08fc82b813701a2033c06480c30946310c64c423f8696415c19f8205026e449483c819b00ca06d46968d79051202dc31f872f0d6e08fc4f78d6e847f)) (q (ReplayFast.packedGroup 6 0x105c00b808100ca001c00a807902e205b410e83210cc21804269914b03762f0c2ac843e876b069c20b80d3018e020421784311b0a346414580b70c7a18fc396872f0c62197c34086b7076a0f84003869b1a6208141238c45049a025a1dac28b0182031c04083f307ea0fdc6bd8c45040a016c6988d2301550d2e00b808100ca16f42da83b308360d2c6c786830a560ed468a8d790352143c05b8bc90c7a19042ac872d0e3e1b14357843f097246121dac3b30696363c341841b010201940d383b5016d4636692918b8a1a36821dac06508360ecc6c786410e3e1abc8c2863f0e5e1adc32f863d0e5a1b1431381a70b6a16f42958ce9076a02341f683f107e60db421d855b21e90ed630084d308360ecc00b8081076a43d4855850f07ce331c2ab8c5299d31804269801719ce19842648ce8876b005c0408065000e00541b983b500f205b466c81bb178146161d983b707760db41b99179215636421a5c41b0766005c04080650b7a16d41a58d15035246146bc86830a56143c05b8bc90c7a19042ac872d0e3e1b14357843f09720eea8c2c41b002e0204032842f1ade0dcc67c91510a1a35d267cc6ad0d5e1cbc38f86b70c820f8405b83f7050a322661f82051a590d2e20d83b3010201940d3834b0d0610cc05b863f0e5e197c8c58c89019a005c09b9184991302040d38065016e18fc397865f002e057c67c912108fe322410e8c8aa317190438f86af0c7e1cbc32f863d0e5a1b1431381a7018e106c00b808100ca0edc1dd836d000e00541f7807902e205b41f98321087219840dd850f198d4626032863f0c821cbc38f865f0d5e460c1db434b885e069c20d80170102019430085ff09a6462405b828705160d2c6858cc7040a13242088c3516c70fdc5b15189885e033420d8017026e019431f86410e5e1c7c32f86af23060edc87a918519433284286847f1915328623f8ca0a30f03348c2c13f229f069c06980c7010200cc07a80fd049605c40b68321229d460e0d38017010200541b9817106420d2a8c0c0b720fe04d28bfc5ff17c30a8c5f050b58bfe42d28bec15f033a1944668917b85fe0d628bcc08d07e145de1108d18a2eb088468e509ba1362c5a8b9c283051a343a8b6c2211a1545ae038829301a945a662582051a69363e2de85b51b1d090e32f8681048545862ff841f216a27c22fac2a10be9455614991550af215fc21f5145844a365a899c3350479090e1908287034e020412150b585422f826c7c2972169296603280b70c821c7c357850f22a2363a330cd3901162964692821d0cc142ee68582211a4d15ae2b58d8515ef10646c3456b8842106c6c643e585020a2c68742ab85be42f2102c2912265005e8ae82ab002e08141f28af71af20a248a181a90102019405b863d0c821cb438f86c50d5e42ec30a833f0ad635c285dc017228602040d482ab040a0f9457b8d790512019405b86410e3e1abc31e872d0d8a0a4c8b090baa1330234032907b0aae426283dc08d00ca41ea85dcd711abf418c6af5099887e10ec25a83f3076e0db41f7507ba1ea0eec1b684b5228a0fba6b4c0c105950f961028017213242ec1f280e301ca35c414a8d4487cb005c1029099217635e404680d307e20db413d8ffd228606a40408065016e190438f86af20f60a541f28d690a1e01f283dc0171af2019419f907b1a2942ee04680d307e20db413d8ffd228606a40408065217602dc072915f8c16366285dc60b0c821c7c357914300ca362c25f83b6a13345741558017213235e414482051ffa450c0d4808100ca02dc31e86410e5a1c7c362915f21760f9203ec07d1a2542ee33886af0ad642ea8afc017228602040d482ab213235e41448065016e190438f86710d5e18f439686c5040a3ff48af91619ffa04dc2b58d6d06aa0d8c6ab515f9b0e42ee144813700ca34746b881cd0a1e0d6416e8208a133005c10282ab15ef06a4040860b15ed416e1bb80ef08292bde57b8d0981ca366257bc2872286019405b863d0c821cb438f86c50d5e3ff46c591431b3215ae032808d097e12dc1db843906da0fcc1f742ab802e450c0d48081026e0aac6bc8d09224a08fc696829f06b20d5485d82dd05fe0d6c6468cc901f611fc87890bd02ca15ac57b4d098556416c684829b0522424668a82211a7d342682d8017055635e41028137217634243418283051a0d5468783631a253426046824b006e0fbc1f981d1048e09342da8ffd0b7a14ac8a181a9010201942ff80b70c7a1cb431886c520ba342489980a50b2e12dc8489099087a34742878d86a12315642ad909b02ca261a6bcc2011af1416e15582051ffa005c8a181a90102019469c8d0b1a5a0a3482d90bb2122457a82dc0171a72342c146823f040a023406983ed07e20fcc1b6905aa2bf194c09b835905ba274c64690b71a550aae102808d0556034c13d83ed07e20fcc1b6915f224a08fc82dd05b1a69457e155915f052245828b3c0e301ca35128b0c0170c1640f681e8d24a2bf005c67842ab802e42ec1559157a24a33c285dc0e301b2039469a8d452266312a155c01706721a0c10291430352020403280b70c7a1cb4318860b0555417601e80969a1330d410e8c30855702340408d39048e092c126803703a20fbc68483f320ba010404b8c4e840b005c25182ab22ae35bc14f829504090aae2518d8d01ca) (ReplayFast.packedGroup 6 0x34c1a58017026e01943ba835506b20d6c16e82ff13a60f9c13e8d5f174208ec57843e78696020403280b70c821c7c35786532102357c1f391289abf11fc64749d3876634cc646837313a611fc32b86b3076d1dd621780d30696020403285ff1abe45c43ba4d5f885e27fc89280d30696020403285ff1a5a349c140877493ff06a44ff4ce9979a158c5e549ff869627fc67680d3010204dc03280b719d2190438f86711abe0d6482482dd219601f26afc9ff069634f41108d7b1a2934f669f8d378c163532676c68322e64122674c34b01a6031c4ff90bb049600dc1d9808100ca02dc31e872d0d8a33a421983ef07e610ec2c2903c93ff06a41a58ced046a27fc667cc39050a343a4ffcced026e034c667835506b610bc1a5808100ca02dc320871f0d5e34dc1f391591a350f9e0408065016e190438f86af0c7e1cbc35b863d0e5a1b1400b837322a20f9c283857513fe15fc11c9157087d34de06980651a860dcc1db8d3d08fe42dc6474ced81a6333c063834b010242ec12581d119da34dc13f90ae9a6f034c1a58ce899db034c063813706aa0d6c85d8247049a10bc03280b70c821c7c3578ced13fe141c11091511a3533b60698ce999da343a667c42f01a60d2c8488c578696020403285ff07ca1dd605b91830a0e19862cd857486970d2c1498661082e456a330c34b052604dc3ba86609887310c3058d709887366440cc4311b0d1986330834b1abe19841a59125002e01940408d71226634d2330c34b052604dc3308775834e45f2330cc4320520d2c09b829306b20bfc16e835520c60ce43309125002e180466784d31af246242bc8785057e206411c877498870204032866106960a4c6218c57016e18f439686c5224a005c69b8ce920f934de330834b0bea45542648cd6988719841a58293224a01c400b808100ca34dc12080b70c7e1cbc35b8ce91a5a35e486b8d6f011a310a69bc66106960a4c8928017010201942bc857f1a6e360c66847ed87ee1fb26c1d19515b134de1a582930cc215f428385790afe44941d980170102019403a860109a6360c8348cc9016e0c848c187d31a6d360e2648c53101e3fa2330c34b0526449409b866106720d64831917d05ba0bfc6c18d570402333e04080651a560a2405b86410e3e194c6499115029a333a6abc4311aad360e330834b026e0a4c1ac82ff067245f483191252256360c10050d786e6435a840c3b7002a0dcc09c8c98a0530d2c83190289b07005c04080651b060a2405b86410e3e1abc8409138a25719841a5813705260d6417f860109a60ce48be9125002e02040328d83225602dc8c4823b178612e45d0518995f6455e25c8af0a25710bc330834b026e0a4c1ac82ff067245f403286410e3e194c8958cd91932053407d847f026944ae320871f0d5e18fc39786b70cc20d2c09b829306b20bfc1aa80c1018e01c400b808100ca0dcc8a883b707c2141c23f83f307ee15d48958c27057e02aa6c1c60109a6332464684c908fe2e6a330c1a91b060d2c8929189002e198483ecd2d1ada35e47fe907d1add19861a59125231209040408065016e360c30586609b070d2c09b8d83034e06948c98c949b070d2c8929189048246241a58017010204dc03280b70c821c7c3578d831af2455c8c9d1931aa1455e64a847f22732e842b183ba9b07020403280b70c7e1cbc32f83b308660304063834b052601c400b9157064244e40b781710c16360c0be80f501f20ddc63f83ef00be0e7c0925157a2ae0d2a8c9c07105e6438c0198144a3130d2c89280170102019421881a9231235b4698913386420a1c05b863f0e5e197c340816f02e2004c8995189810201948c480b72326465c1438d50a32f0d2c89291931a55465630084c909a646528c4d193085e0d2c149863d23061cb428386c50aea15fc21f842f1aa212e48c45193885e0d2c892808100ca464c8cb80b720d341a46685197a3260d2c14980712306141c10b82f319a2321423f9188a3270d2c89280170102019430084d3232602dc264919595f62f0c11d83451a59464e1a582930c7a1cb436291831027141c4098574a307190438f86af0c7e1cbc32f915121ea460c6b751458a7e34aa672c137052a0d541b18cce86970d2c14a813706aa0d8c689813706960a541aa8363044a359a4f6c5070a1a15d467288138afe314a408cd791a2a16f42da83b30a1e14ac408881317922bfc06a855905222f2c69682b9047227b21a5c34b2289464629183c4a28b451468e518fa26605ba8c2c50d1b2d452e39786b69a47022c14880d487b702341f6434b883a0d2c1ed8d1486970d2c6918ce98c1633a2691c1a7002e020409b80651b1e0a5c2bc80730afe27c46918d0b050e0c8405b863d0e5a2bc436284b9087d348e0d380810516311603280b70c7a1cb4362822518a633924f8c08b048e0ed616080d486970d2c00b808100ca105c1da8d6d03523ff42188d6f0d0635e405b863f0e5e197c35b89f1002a05c4194816c93e3435c1f08d2d07ee081461f43b5882e0d2c00b808100ca069c1da8683016e31146bd46618c7e1cbc340865f034e02044f886610d36348a6bdc60b1a493116622860b1a4718fc39786b70cbe069c20b80c1018e005c04089f10cc20f8419083f307ea0fdc0b78d83189e05f402d80a8988b18fc397865f0c7a1cb43628627034e)))) (q (q (q (ReplayFast.packedGroup 6 0x3fc3208c710e3e052432981330c260b7c68c40c5802e06bc2178417018e058c8ae8297026e03143278cb901060a1c3c1817b193203d423f8af1103b0d0c85e40c5903a44940d78417019a031c8ae8297026e0194062878302f600cc07a80ff0426141c8a8807d0d620a1c3888c8d18c619545d0c47f20c9031640e9125002e06bc20b80c1018e457414b82a519560a1c062807d07e60fd41fb8507196a30a42ba805b01560afc65f822b18b5207600b81af085e105c063915d052e04dc5d08d1b0c9e32e4145808310392e860d78417018e0a5c09b8ba10f0605ec019824b188e0a1c62bc28b1a15311e1b9808522ba019403e80b70c821c7c3578ca1076d2e8600b81af082e4574654828b00fa0f7e2868cbe82c7457414b8017026e18040b18cb30112412c0bd802701fe1dd400b90cf1966022409b817b01fe31ac0a4907314ce019420b842f086235bc5d08d6c82c7457414b8017026e18040b183df188b32ec5f0c089209605ec01380ff0eeb2f8406a43dfa2ba058c00b81370c020f7c3ba85f5196e0224825817b22d603fc5f04775a2ba058c6c78ffd052e15e42bf8775050e020c03281af083a02dc31e872d0d8a311c6228d1a988f15fc8ae8a6707ba10ea1efc29722ba058c2bc857f0afa141c3ba82870106019420d81af016e18f4320872d0e3e1b143578c4682c7005c0d78431085e105c06680c70eea0a1c0418297026e019405b86410e3e194c1ef861302c632ec3c1817b193603d407f881988fe419463b4613802e04dc0328cb70f0605ec64b803301ea03fc638814902660b748714163802e04dc032816319721e0c0bd8c9901ea03fc23f906518e50f7e3ba8083050e06bc20b8065016e18fc3978613086210bc063829707be2f2468e88191b190f7e041801714ce04dc0328cb71a3236140bd81cd07be03d407f8019007e31c25e4c017035e10bc20b80c7026e058c65c8d1b103b1e0c0bd8c9901ea158616f85608eeb0a5c00b81370c0220743ba91251a6a32ac20e8089209605ec07f8bc922d62f8607781989793005c6558783191a022409b817b01fe318c0a4803f14ce019421784310c9e1f3c5d0c3df13ff11fc03c83b713a71aac313434b802e04dc6598d2d01120d2a3bac81d052e04dc3ba8d8f0af201cc1d9857f13e2347c69a8d0b010a106414581af18891dd640e8297018e10bc21887750f9e193c0d7828b1031207606c80e522d120660428417052e005c03280b70c821c7c3578163197646143c1908319351f3e00b8137196e0d2c6984775802e04dc654834b1a15193e00b8137197234cc1a5d06b02f5058e53383dd018b0214032807d016e141c31e85750e5a15fc891407d80ca02143109150802f01f407180e51a8a005c03e80e119c901de68a8d790b7a16d42958d6d0a1e2f2200bc07d01ca03640718d451ae245a4190807d002e01dc44a407d82c60d2c062807d082e351485a91748acb193c2b2416380fa03148668d9880fb0d2c3e781630eea185403e477582c61f3c062834b026e0a8c1ac881d04fa27fc16e80811a3a0bfc85a8c9b103203ec0d2856082c703146b8881d02c603141a5801706422c042ff85970eea366240ec81d224a031469a4163818a274c04080650f9e0d2c40e9125054e02dc31f872f0d02197c0b18d71018a0d2c00b808106421f4c0b8816f002603e40be823d049a094c1278c77189633fc85a805d0182029a4ffc2210f9d274e0d38d70903b1f3c06291748f9f03141a58d44818b107406243e786420b7c54940c5869603141f386150f9e01f6110807c8f9f0d2c06283e70c2a1f3a1f3c81d069617fc062859707ce005c4e99125048227fc0d38ba093ff35e46b68d2d0b0a3ff44ff4ba18102019405b863f0e5e1a0432f9125069617fc06285971afd274e40e8fe9018a08846bd481d869634f4062c3e7069604dc06282a306b2207485a82ed1aad20761a5881d13a645fa40ecd41086245fa062c3e70696005c0408065103a2e8489290b5054e10c40d48d6d1a6202dc190863f0e5e197c3408171002603125d0c1a907ce20747f4834b0bfe166c040806507ce207414080b70c7e1cbc340865f17420f9c40e89d30af20a748b649d3886245da40ec34b1a8210c42fa87cf8c66343a1f3c34b002e16f42da85ff07661f3c2cb83e70c2a41242958be119d2343c287855917910f9e0d487cf18ae44941208017069617fc2cb89d307ce020403280b70c7a18fc396872f0d8a1adc8148d791a5a161486b881d087631bc6b750298f9e315c89282410102019405b863f0e5e1a0432f8017069617fc2cb89d31aff33c45d0c3211741315e1a587cf002e0ecc2da85bd0a5617fc2cb8d3d208e2f862c28ce88f9f0f9c1a585ff17c20d2c1f390b503520d2c040806518ae45c405b863f0e5e197c34087cf1afe0c847f4c2211a2935fe1a585ff0b362e823e7c08100ca0d2c8b880b70c7e1cbc32f8235002e04dc89387cf02e203d407d813f191d315e1a58c571afe0f9413f8d149aff315c1f3808100ca02dc8b6913b053a35fc8c14c57869634fc693913b053a315a1f3c1a907cd27fe6b7853f17990f9e00b834b13fe44941f386150bfe165c4e982410102019405b863f0e5e197c34090e9063e2e8600b808102e22c0c00982ad0479274e8938d4d16021dd62ac8b0287cf06a421789ff224a) (ReplayFast.packedGroup 6 0x4ca03ec07900fa038c89282a702c606bc1ec89ef011a04dc03282ab02ee05ec8b3803501ea03fc1f883ef082e0fcc69b83ed0c9e02dc04188ab1919193e032863d0c821cb438f86c50ca6193c40c8c9a8c9f161421d43ed80ca34e465187cf18fd0aae3c1817682c710bc85a40e380f201f47fe83d901c645dc50140e380f201f4071808d026e03140bd803507e2058c8af40e3802e04dc2179179006a40b4826407d94ce01f41559125169e1e0c3ba807d055644945a78089026e05ec07f807922ce1e0c85f80e300ca0fb464c8c731a6600fc0a480830c9e02dc20b91611b19193e032903087db01f41559125169e022409b817b01fe01e48b38783217e019404283ed0caa02da1f6ca67224a0d14032863d0e5a189c327853f07da318a327c63d0e5a189c03283ed18fd0aae03c80c50f062e8403c80e30556009450142ab80fa1a0c03c80c50c9e0aac32ac42515450aae842824d010a022409b817b01fe03d4825817d22ce1e0c03280b70c7a1904396871f0c62194c155822122ca024c61a8265215d0aae0328c8f18ca0aac687464f8caa311a071c07d00f2299c0719125169e1e0c8b383470eea2d3c044813702f603fc3c190bf0766424c032864f103a34ca327d0bf00ca021405b863d0e5a199c3138a670f060d14044813702f603fc825817d0c9e14fc6818ce706be070a1a2c34519450d1e6a18d270a7e3532071c07d00f21a0c0718783174201f4341807901c602243c19167026e05ec07a80ff0766424c0328673016e190438f865313fe01f403c868301c61e0c044813702f603d48b383b3212608841a346738b6a0ecc2de852b010a364464c90ab08fe20221a3cd4320ce323c6af80852179038e1d985b50b7a14ac84980170bfe330465c8ca90a1e038c2cb83472135038e0428017195a038c52c407d80f201f485a80790ce618ce03c8632974306ac0d08c8493ff322c5d08c60818b005c826407d80f204dc03280c7019a034c20b843122ba06bc03e878302f600cc07a80ff04960a9c0628d411b0a325c6388085029202dc320871f0ca6088409990a71a31031603c80d3018e04dc03e817b0066092c15380ff0f0606bc06680c50426141c4ff42a7a2e20a9c69349ff93fe365c1168d448c9f45740328c63191a0fb601f9148818b01e482b807907ca06bc8ae80d3018e04dc03e817b0066092c3c180f501fe193c04185c10b6a0c345e483690ac901f600b81af22ba10c420b80d300ca32b465c8cbb196e0a04042807d016e141c31e85750e5a15fc3628c53194901e600b8a67026e019406280791966433c6bc808902f641cc01a80ff18d605241f68083051214fc6b783f1082e45740d690e087db01e41a582911a5901e606281370c0217fc03c8c45224a0a4c5f08b4f011a0fb41f8905b22d53116062868300f204dc0bb8c4517c1311e69282251b413116148860b18891956044813702f603fc07a878314ce019404284250a7e342c6318c8d02920b7c09986550e22190c05b80e1199131160d78089026e05ec07f80f50f06019469c8c450106450c32a87110c86342405b4be18c022f825a7c01721f9187e64690f1199101e6062915f082e034c06680c7018a04dc03280e500f206bc6239125217e187c3c1817b006603d407f821318b60f647fe8d1f192e31c40418149016e438c32082dd169d316e1e18432988f01e40d780c50d06039420b80d3018e04dc032861f0f0605ec01980f501fe092c62383d91ffa347c68c8c9718e2020c16f814920b1311e20b8a6700ca193c04180b70c821c7c3298c450a7e346c64c82ab18e531160328ca318fe0aac692464f882e034c063806500ea193c6858c8d010a0b7c05b907f218d187e072841701a6031c00b8a6700ca32dc6608ffd0c3e32e48908205048e02146538c29049a02dc02083f7213e025a4ffc0e5082e034c063806500fa193c40ecc9918e61f3e041803f0292438203cc0c502ee058c06680c7026e05ec01980d30426141c12590bf01ca105c03281af21d2020c05b863d0c821cb438f86270d5e0ee400390f900f11dd60d58ca319320d1629f8c8c85570b7c86241638f0616d41d985bd0a56034c063813702f600cc12590bf01ea00d4072841714ce01940d7843307de0fcc0b190e9010602dc31e872d0d8a10ec21c84c90556155c67342ab89722e7a0b1d0bf01ca299c0328163068a020c05b863d0c821cb438f86c50d5e10e484c84b519460aac69243459a72143c6854163a17e03940328cf10106058a0bbc0170c1633020b1c0b70c7a1904396871f0d8a1abc83d40c5802e04dc300829722ba03146598089209605ec01380ff0eea005c8678cb3011204dc0bd80ff18d605248398065082e10bc2188d6f1ada0dcc4ff40c5852e005c09b8601018a31140628163002e184c1a287cf052e15e400b813700e217d48b59007196e0b040bb47cf852e03142bc8163002e04dc2e085b51b1e01cc8038565061a1e0c8754345852e15e41d9841b068a363a309c6010bfe0224043808d185210443f68cb8868b005c0d7912500e215fc8ae813700ca45ac80382c102ee352c65240c582c6457400b8137018e105c21781af0c26031465d8d8d0f0605ec0428c9b01ea11fc57883451039184e00b81af0862105c06680c722ba0a5c09b80650f9e32dc04182870f0605ec05b8c9701ea)) (q (ReplayFast.packedGroup 6 0x1704012830d064201e468d8c991b2242ac16f8a9880f3031403e90fd0b8216d4012830d00f241e411d424392320d04496423b8642424c844823b0696349468e8243198d0d2e84481cd05be325c6428c9b19460d1428780e920bd08ee2da85bd0a562a6c54c853f1a4a462c6c540c5a1d201f62e085b5004a0c3400b86010bfe0a5c03e8a67196632e45fa8ca91956320465d806d01e20b7c11d843101aa021c0628612847732a464082df196e11fc18e8a9080fb009403e834b00e60ecc21882970b8216d418686010bfe08ec07880d5010e10441f38d6f067e35c43f68c3e87cf0c843da87d30fbe1f3487283dd05be346a1a5c5c10b6a0c3403c90792112363c20b834b1ade34546b68c951ae20dcc23f84a3156e081c1de816319f10d2e6c78321082e1804269918921ca128c07d8d1b1b0a05dc2b0423b8b8216d4186801718022fcc60689f307cd01f614b85c10b6a0c3400b86010bfe300c6968d331a16323403680f105be01f421880d5010e1f143df80c588220f743dd407d991a34c423f84a3156d0096062802521fa08ec03e83b3069635bc19f8d790a7e0f7e668860109a635c42648bc2869743f430583b3209e08da13fc181189d08de300823680fb16d42de852b00fa03c4037827f1ade34546b68d791022143c29f8347962a05944c3909700f509fe8a981bf8c1616d42de852b1b16128c0df423789a608dc6cc423b818a009421983b30476454c6b7423b8c02134c11d424381d244bc121423b8946310c11b8cd11af2132429f8bc2846f0c843058afb0992339a0dfc3210c16463457f407d802e303460a8c21064214fc4f98b00804b0a5c0378079002e18042ff807d14ce32e45fa8cbb194a03c4074802501aa021c30984d308220f7426487ee80fb031403e8d8f0c02134c1d9829700de005c0df89f3067e128c07883211b1a33643ec80d4837f1804269829700de005c8c48321181a35c466880f10992203c06a407d818a01e483c8417086200940b1807d02ef36340748cd880fb0c84844860109a6128c03e8afb0e5e12e43568895037e436466b41639ae203a4668407d8d02197c251832100fa463a09ec01717f203a460c40c5a1d2005c60180f100de0a5c062813781aa00b409f40c59a6634d420c8d0b00d2005c601807920f210c406280b701be30dc071c04f208503166998d3106e632ac2518419002e300c83c863f0e5e1adc1f083f507ee34bc61b8055208501e603c8287050a345203ccc571a5900962189089082e030414b9079016e18f431f86410c861cb4397871f0e221b1432f86710d3a009403c80e305ba03145338cb3197232ec652856509920f7421e857f0595031620b8431211202dc31f872f0d02197c31e872d0d8a030414b82cb058a15fc12680c5064235c46298cd081c7105c2189089016e190438f867101c632a465b81cd07be0822071c4170862422405b86410e3e19c431f872f0d02197c218908901820a5c162824d018a0c8468a8d6d1aea07342868208818b08f403ec013039a05c42518d1a80f30304037801700f20b7403e80c517e901f6060806f002e01f460680c580f6007c09e407d818201bc00b813d003e453c03d89f280f30d6c2189089082e01f468b8ca9197601e465b407d8862422420b8d151ae235b403cc297039a27b410440258c7e1cbc32f8d2d1a6632ac2519186802f005c03c8347018a005e3c18017035a068c642401780f2005c8ae802500fa058c30a407d80f2005c8ae8025026e0a7c1ac82ff05ba0d541ad9125011a01f4825817b01c62f840be80f5085e187c144820080fb04dc03c915d04fe009600b808d026e01f4062817b006a0fc40698417085e33b40bb4017a2ba01e40128137053e0d6417f82ed06aa44941a5836b002e022409b817b01ea412c0be8079206e0d6416e835506b6299c30090f90c3e066411d8237112a215c05282bf09a6223c44e89eb112d005e03c813706aa005c5338b4f195609f411d8237195a0fb42bc8785057e1db21f6ccbb194a3204300843109a645bc65b434b80f2009409b829f06b20bb41aa834b06d6038e044813702f603d4019904b02fa01e414f835905fe0b741aa835b224a01c40328be121f2187c06084170106414c05b80e319090d2e03c8025068f04dc13fc29f06b20bb400b8cb0804b01e42e085b5004a09fc3c191670557443c3768363061109fe07080171949009603c81370b8216d4012827b06aa0d641ad82dd04fe02243c1904b02f60c240be803301ea0d8c1258ccf0c3d09fe03c813704f60d5400b8ca904fe42e46564025804a01e453382ab0ad20802155c025082e01e403e917e804b299c03e8079018a05dc14d82a3068e080485d853f004905de044813702f603d4019904b02fa1e0c03c806506aa0d64125835b05ba43e430f8083016e18f4320872d0e3e199c32981c302663212062c0c500fb01e400b81370b8216d414a835506b20d8c860830880f3005c09b806500f201f46598d3f219e02243c1817b22ce00cc01a80f501fe05dc6b78ffd07e20fbc6b680d3082e10bc1f9834b049609046bc8083035a193c05b4177802e01f48678cb3011204dc0bd80ff18d6052407a8027006601e48b38a67010a18cc68a91251a5a0a9c29f8d79054205dc0d6806501c602da0bbc417084217d46b640e380ca190438f8653214e) (ReplayFast.packedGroup 6 0x58e0b5802502c6005c606836100e23ffa0b1c16b00e200940b180f10479058e0b58025002e30541a5801717f206840428293224a01c404481bf02c6141c2be821301a200cc0bd423f802e302a0b5c02502d6005c11f8c0c86c30144044860121bd0cfe20580aa863f0664825416b804a08fc0b5424183de3f8211fc0f100da08f6044860100f640e400f805121b907260338069191505ae3c18089002e300460a8bf917e60a2c0d082df069601de0428069002e0a5c60c813d083202dc320871f0ce201dc10481c9039a092c6014077852e005c283857d0862307c2868c12804b01dc65c8025224a43f40df8cb706e610841508cb319560a1c83c8cbb194a01ac0d080e9016e18f4320872d0e3e1b143578813077101de03b8d6f004a33448928d2d0c0235c426984a309920c7c57d407780ee0da4012912502d6350c66c8d3306be0c842124237839e07f20b5c02500ee0da4892816b046e0fc20b5c025037e0a8403b8369034e449415390790bfe0fc411e852b086618fc320872f0e3e197c34086af0d36198489281bf047a069c283816b0772361c66b8d89094603ac2c38d8282d7108457b4163802e300c09e8c1918260a1c20c806b06e6423203bc025224a41e40388017035201dc6068d6f1a5a334407884230946058c6bc82410a7e205419f8d6d21ae1adc397863f016e036c81c8c3e82c7108c00b8c0d01e233448928071037e35c40b18d6d232a01ac1b980b70c7e1cbc35b83e107ea35ac02a807a80ef009489280771a660c8400b8c1501e23364038860109a63634264807b00a2013c84b885f126d01de012816b07ce4494300823f032a01da11fc0f120ed05ae0129125047e44942fa8569037e08f41b0816a8beb0a1c8348d35094646522b4c293082e1084819436181e201c41b08cdd01b640e4625436181e201c407480df20e108f630084d300d634c46c38cd7064213243ea41bf886217d20b5c27f0352449483c85ad0b7a17fc05b863f0e5e1a040b5857f09fe06fc69a8cff094608f20dfc5bd0b5a17fc27f80b70c7e1cbc340863d0e5a1b1430084d3224a06fc2518361047b0c840e5823d03da2bf21b0cc53199106fe6758cc50642128c0df416b84fe03c4149912500e217fc164903904ed00960b58ca9004a32b41118cbe82d705ac0128d6f19a234fc25183690c0235c426984c906c22cea0b5c16b22a600940b58d37004a05ac2b483b307cd15a61b48601032a15a43058ce68ad71a2442f456986be182c62784a3030225120b5c16b053a022c12581d1004a15a468d8d43043633ea2b4c02502d617fc045829d048e092c0e88279005200841b4852b2086158600b90c3180114ae3008ccb0946134c6a284c916760cf457d416b82d603440678579004a341a0b5c02502d634cc1908d4306d233641af842595a212fc56743e58c8602da0b5c16b1a160c840128d0f06d2331c1af84a315a10ece027806d208505ae012823f07ca0da41d980ed00d2069c04083f106420734219863f0e5e197c340823d049a4274212817d02de05ac07d90e4886710cc6a28cdd01ce4502219c419016e03ac0748cca884b03b40368601213a064c07e813e87e318042698d27199234d41af84a309922cea1d9c02506d218042ff8411032a17fc13a860109a60ecc19084a3126a2b8457d8ad1137202440de8c2c876718042698d27186e332469a83f706be132458e423f802e300c190823e804b009465f8ca9002e2fd410f827f194d00960128d751a2a005c606821f19e609fe029900082ef013c8004079a1b6217a03bccf10642128c305893504fe339a012c02500f201dc0bb83e6846f128c305823682ef034405e80c90b7a16d403d8023232101e6040802501a2033c2bc857f00f2346c034828b1b1a066c66c8177018b107456c4079804a033c05e80c90186031489082050496008403d8081002e30045f58c1917f204f45fe80690516108c1fb8078847f1804269801713e630645fc81bf89922bea062c0250c02134c03b83b3017a03242ff81bf207210440628321094646220dfc01713e6300c1909188818b18042698d35199230dc11f84c916c501de01280c51ade34540688d8f1af235b428785b50b7a14ac3008cd1094601dc29f8d2d191208140c0819512e9031601280c501a2363c8a940c5804a03446c780cf01860f9c0df83f121d101e602390a0804b009400b842517e900960128017084a3032012c08100f200940458291048e09341029121034e109400b80c518291096012808b05220fc61f6824a818b005c6108425180201a406243ed81e20d1a1f3c0170697182c6104079804a022c148824b002e0d2c0608079068e2fd203cc025069610c4060808b0522092c00b8079068e30321efc47f16b10d2e0458291049600a44f8857880f3020403c802501160a44123824d040a4484844856b0696363c060808b05220d1c125434b802e031460a4347805208ee010807a818b005c6008c1917fa2fac145804707ee037c03ed131012d00960128079835206bc6594025804a01f487e80c500f208ec6b78d790a7e0cfe1d9833f07bd08ee8a983210b8216d4186823b09462c041a2853f05be349211dc32109462a4a03cc0c500fa43f42da80170b7a14ac03c8c0d1ade34546b68d7900da03c4287853f068e01da03cc5b500fa16f429580c521fa))) (q (q (ReplayFast.packedGroup 6 0x27c62e6860893df029420a47dd8756140a3d4c7a9064a1f722a2c5590a8927b61d2900493d7048423a49e189ca138c01c43b585720ed24e9c49b099d261e15f836892eb0afc2cb4945853a24660e88244913b021403f889c903b0214041881c91571c94384489d886a0ff240ec4dd0a8d206622384a4902b0a6c8524669803e07da005c19d01f6128c00541c3838619a4049481380b602a2408c05d03f9203e85486ac8d3f019c23f869f1ff204e2404c04500ce036c3f6816b0fdf40ac31847ed830e024a3efc5cd03f91f6625581988fab010c1dc87d393a629ca3e7c04f01511f360d8810502e91f162a984128f7f030405f85788f77037c02483fb012d146e01a8101020601e428ac5150a3617223dac4ad0f0b173c3044775895e182239ac3b303211cc625880aa86ff0e041bf85c88d77020c14386ba8e5f0cc408d472d883a19c2393c06f036a035238fc03d07f629cc38dd11701291c5e1fd843a8e23007c7f9470b852e0b12382c54b0c111c0e26584388dff0dbc1db46f9838a0254334d0a90cd11bc632590a90de11bde1fd80948de3046c19880928ddf132c0e246ed8b961822375c4c708f6071487d81348dc311fc09c46df8ce2415236bc45b02391b361ba80788d87141c03c426f84de18220ffc1d303fd1b060298ff28d7f143435ec36f07711ade21880d486f70dec1bc85c888130164137840901551ad60d486708d5f01447f9430b825212bc0ca4303860616ec185400b810a002a03ec07f00f91aa604191128d4b039421c46a1883a314a34fc42321051a7603f91188d3701747fd416b833e05aa34cc19f19a91a5e20d90f48d2301fc82e4017802e27ca344c05d03ed17f62e585fc812f01fc04b416d810205b20b8c08102e10ee603583b8812701fc04943e3810a0f8a1dbc06b076d0ef603583bc877701ac1dd416f810205ba104c069041104e60338138826b019c09a413380ce04ca1f0c08507c1025603f8094813301fc04c468780de1a22341c7270e051a0639386968cff1c9c37b46758e621afa309c71f0c2519ce38f86de8c971c7c32546718e5a42c2307c72d0c1d19b639686b48cc31a84348465f8d421a1a32ec6a10cfd196e350865a8cab1bc437746538de21baa328c6f10dad193e37886c28c871c5c38546418e2e1c1231fc7170d8118f638b86f88b531cd42d446338e6a1bfa30fc69f0dc1186e34f86cc8c331a7c35446178e2219b230ac72f0d4916a638d85a8866f1a6419b40198c360062309c6170031183e30780188bf701c487145f98bc6408a2fbc5cb0bf502be04380ae8157021c05544ff8b9a13fa108c07104210fae04683ea87df02341f7421980e2086210ac0710429084e0388212842f01c410b424b8116092a122c08b0489091e04582468493022c12444718b9e11c20a1c06f0285051603781448153021c05440a7810e029a056c087015905060378140827f01bc09f44fd8b9a13f2282c5cd0a0914062e685008a07173428144778b9e11da239c5cf08e511be2e7846e88eb173c23a45f58b9617da2b5c5cb0bf105d6044817482f302240bc407787b201da2b4c08b21fd159600b86188a57178c805443380e23f3a212c01718410fc600b8c1a87cf005c60c43c5802e30521a9c01718250d2e00b8c10868b005c603433f802e300a18fc01718010aae00b8bfc854f005c5fc423d802e2fca11dc01717dd081600b8bea8343005c5fa4163802e3032071c55304e502de2a9840a80f301cc1e24077804a17042da80770f060aaa03bca67004a01dc14a835901a20d4403c9035057e15e41a9820102c6009403b90d501c501e6533802500ee435411f8079016e013c012829506b20344061835113a218042ff8d8f0af20f2415f833e816f45141004079804a01dc86a8cb100ee180401281950946435414a8359047e03441a88d2b0a7e41242bc82bf00f224d411c88f680f712e44f04077804a01dc81d807b01e202dc045823b21fd038e2518cb0816f01ec01280772076038c05b8601032a03c4344885f21d9038e012903b01c502de3008025032a01ec0788077207617fc05b8ca51852104465d84d309920fdc2b5895082f71a7c35e40b7894602da0b1c55919d102de0128077207601ec0788601032a17fc695868910be24d411c816311ed01ee11f807785ba299c05b8025052a0d8c1aa80bd0192030c89f8651010a01dc8908205206a43fc126802100f6005c5fa8bf913e62ff45f580fb008e060406d809302da18c4396865c80ef009414a836306aa02f489f8651018601dc16280c9207217fc0b1c27f04ed01de00b8c0118060a1429f8077184102de012829506c60d54068913f0ca207246458c81190a39bc872842302c602dc59f83231601058e012913f06c632048728c850c0208140ca8c27030225141918934816f02146468345050a15f464d850701d219d41044025804a02dc0bd823e816f009400b831f004a005c11e8163034244941538369004a05ec0428783002e301c8378bf317f2019c0d5835f06962fbc07b8147084602dc31e86410e5a1c7c3338653038e04cc09a82dd096a15921a5c0171806301c2ff8fe717d609d4129831d13610c7e0bd8c0c847b05ec60a41a1804a1e0c2e085b5061a058c1b4831082f705ec1b0806d0c0201ec82180bd063d05ee07f90db205905ae07b81470265) (ReplayFast.packedGroup 6 0x1ba4321863f0ece1eb412f807f01060ff42c28fe30f551e563ca854f0f4e20743d547678c0e021403f854b0a921eac3ca87a7103a1c34327865307fe365c387c7a30cbf1e7c25a879c84bf01fc0418d8b0f5a15342a487670f561e9c40e870f0cbe07b412f4d97810202141c4838b0f32126c6cb846e9b2316e48054d8b8f5615646c58d910ecd365e22184a50f3d36466c887af0a7a021404185450e121c948694d918c0e01fc0418d8d0e1e1c3432f864f04be07b43d3854f0f2a22743d18d8f893e135a6c6c085010615126c5c5510a9a1e9c3d687ab103a14e438387130b15362629781ed1675361e14982169b0b14bc0f6867b84622cec37a867a9b0700cc00f81fc9aff0ba410a4d7b839e0852455c8ab0bdd35e62e285269aeb163c6b8cc070be11dc63b88a729adf014c6ce4d6d853a15da655c1cd195535ae192832310d504ae02e812a98230e2c6084d3f86660cd44d34c3f9a7e30fc77f4471894e11c26afc5e709c214826abc4cb087d1f3e07687ce9a9b23c447d838b11e501f606f841f00f9352e27480389a4f0dc41fa83e09403041450047378e6e23a40f788fa8e6f07ac0f6890e8aeb12ac69345738ae6034c2ba46818ab6183439b86810d060b842d28510962b136c59d855b16292e3e14982128917121c245848d171d351684583b69a87123c24288049a3b34742f647318176006c39880a69a8312b423a46f9808a1be2342c1f70a05191688486850c89070e0c380db038534fe0c3817f1c8534f62dc85c7061934e60c380db01291c1625487048df3061c37c4d3789fa34d62e184749a670334064806f00da00ac013823d22f240b423f8017100534c660385889a5f097404b4d2d980e434a695c47f1009349e2a686089a4b009c00d85cf0251347e03b83c49a3b16a43904d1b8d62422c7fb908f001a04d2668c4e109fd14a66688dfa8a4b14a42db8524880f101c30449ef8aa627ba68ccd191b6a368c0c08db29a3334646d381851bad34660c3817f1b49345e1f983b09a2b152427e4d0f89b613c266cc06f00da3362685c80f012934260a38de29a0f179418785f49a0707f42a8860899ff01cc03683d499f3045c2324ced859e33b23eac36f0fa91e5e195879699e73b6c6f7814d1e1133c6771814d1e2133b626d8b3b0bbe40fa674c1511da5339e3e0820710453396704814f1b9d336666b8cd91b7a01bc0368cdd828e373a66cc06f19ae01b46ef4cd799ae05340a98e7c99af3a440a48ecc82730824817813899ab37440a38dc099a3086c70147a5829a054c73f47799bb6088c6ee475f844a08b478647398ebe1ce23b2c7a50eca07ac0f78778999f01c40368e951d1e08946da4ccb9d6a36ec1128ea88e7b0cac39e4cc99e6208946f64cc78442087479e4cc58aa21412660c21d1c1d32fe2708526997718b4358914d076d32e6257846e8d7310641fa83e1071e1a9c35c4cb79e2e08847894cb5853e45ea659c0c1017e15f2658c37707d505c62518170995b0e142e44cab850a0822654c32b145d29560ca87d901fe40b24aeca551952212c08b895c9953044c08c88ba94ab21dc487811514a91ce639c874502321cf23afcca90eaa045c3af4ca9822a044c3cb47a583da07ac3d2413780de04da652c49d2049328e2d282da994313742784c9b8956134a2d0c5370b4218f4279859d0b4a17b480d82da8b431a3439482db0b4217b264cc1ef05b61a34347863d0ca213cc2d1845e992f17442f54c958c0e06540c980570155323e27084fc991b155c26f85409917154c052827499130e5c1d48038815f016c057478d854a162a3b6c2071ec91da63b4878d0ed932160f684f699030a143384c7f8bc617d23b4c3270ed131de328845c8113021c016801d011204a40cb4c738a921822638ce911d1206047114769864a1da2637c49b08dd312e043808b057e312a635c60704e91e36198878c98cb3a340c08e1a988b0d0c7ed4c4383da1e6e26e84f28ec314f42f6475d86161d723abc53909e51d1e24890108e771cec3ab873f02321d1a3abc11502261e6a39dc73b0eae045c3b0475d988631143ae4c438652310a631c5e1201d3186222848708bd315e33086d88617021c016801d01120c2c0c84c538c0e0652627c7df04ed312e2a68274988f007401781fc988b0c943ab4691807a29cc88b869098870ccc3c64c3f830a392a310c621076d30de14c81d7042530d61498c28985b016c05541dd83ba077c2e44645810609f43224c29839e084a613c50f0775308604284230ce1307e1168f64983717643064c199cda011475e4c1589ba3f82609cfdf0bd9304626e84f4981b0fdc1fa8e269817162c603c6230e511f4e3e983b69807128c1f04c0180ba04a236bc04b0dad2ff614f821081f703dc07d8e1697f3019c8c04bf580c200e25f9c4e717df179c2e44beb857a154c04e827497c310a428483b8979306c4082814497430a4c1644b6384da0b3607780aa858f0b3405f82c696b312c4052819895132a2429e853915092a26544853b15052d3e14a8358967f0ce41b34b3b89b613ca58ec4450906117a58ac51115ff18cc3794afd89b6425257bc4a708dd04b62f285f4824f04b400f812695c315643064ad98b6a1822551c5c309f92a4e33f8708952315242cd4a598b7a1822501c6d10dea13c42d1845c93ff11144f9c6d108b9)) (q (ReplayFast.packedGroup 6 0x41a443a848d14c141ae4d2832d148541a624a848910e1419e29e8535150d2afe0558198956f2afc55583dd156d419606980c1059131ce2e68c729a6334c464b506389b2150282fcc0b21a534ce2a78d32a0bb153c1d584fca0b7074c0fb50578a9e3f9282ac37707dd414e2a586ec973b12dc5ce504f866223d280dc2930b29291680d8a44a09b179c27485c8a09312fc25b8baca08f181c2c95043897e2e9a69fcd3f122d23fe19988fea07f3f7c2f547098a92323a341c7090d06144281ec06100ba11d21c2c549070940ee2a485929e63152c2c949758a9a25d263bc54d0b25304e6098ca091df328437dcc770df51a1647786851e6123be195833311dd23ee19988faa03b12c480e5039831a09da4fcc33113f140ce08b845e939f0cac4e7503189ba07bc27950298716280a810c1ed1fc1273e19889cea0370cb44d34e039ff6380a807c997066a2422478c33311e1401619a8900921f0cd44874fff8c661c822d4c2cf0bbe16a27fdd12d0b353fa689e859a9fab179c1844fcf89b2078c27f4f818656243a79bc331139523be19888ee9e6323a419689049e1b127c8054f099cfe242247fc33111fd32b61c18cac9dff334429285991abe4442769c485091e2e9a1c2c03700460e12744c4df0ac61502342c32f0d0939fe19888f291f70cc447d4685866a264a1c2c38506ee1a12738c059015139be15282729cb315542c94e51991213f2726c5550b292ed65e884831769392e1c58f8c9c870f3c02a83d49c0710bc2be4ded888e34722cbc2a30b2d37760de81b911a9375e08f8038905720ac4a34b9d89722e724f5c4ad075a27aa56dc32515b5374601980350496034c8bc4d39819e034469c4dc186462892569c32515a536ce1958ad1864a2b420cbcc01205a065a392c7090e4a1d826d3c2cf05b536961d084a49b43045c8104d9d863633ba6ccc5db068218326cbc035004604a26c5c38522f1347626f85d31a3935fe32886fa83bf077c0e884fe9a73092c01b91789157174c4558c8c9a670e846474d2f8b4e117a693c33312c5337e217857899771c8c2f64cb78e4617c2410c4e1104132d63838c6f8e261622627cc4f172d20862f185208f5b1eb44104c4f8ab62e4a613c5590ac62f525d0c5590ac62e525b9c4b709722dca371c44710321b8c22e4b15897e2ea2549c119022e210252ac333128d29067f983d2945b03ac8a342418a7609024f7c2bf0b35252e21785969277407c23245a183de16823f6c7ed064a0cac56647ed94420c8c51a47818fda1e023bec5590ef924de48a832f148524b61d083d29227156c60d4837857e1aa241ac11702322122419ca9309e520c639185ea8eff1f2c3bf482b8376229a413c82706660cac4a0482792120cbc51a482192260cbc520481b838220ea40bc31706cd202e51783291229200624488b68fff0c9441f47fd83a207f23fac7f506660c9449b47f5944e0ca448647f3864a0ccc4984799898a1e623f8c563150d1fb6199893a8f970cac199832512591eb6195833312951eae14e85788f4728a4194890e8eff1dfc3cec32f0646240a3ccc4c919bd1e561898d608f0328b419489128eff24141948a1c8ef7123c248887e8eef12ac52a46eb83461baa35dc1a70d751dce2968b148df3036c37c476f8c06313a3b6c0e519751ae61b886b88ebf1d7c65b47638a6a1db234fc1ad0d3d146e218851a8e9f011c6974171835205c238fc429184d1bde06f86f68e1b01143f646a98a96166a350c0df0e3d1a7614386a88cff03a4350465f807a1a72329c4a718dd07660ec8d7e8c9f10646934625808a34e2252c4b113dd0ffe0da8cb487fb03c45d043538a5a2cea0b5c06702d509a60bc8035209603448bc81b30049099e03680731a660d4a12fc4a504be189413483fd0ca61dbc03f8083010a396432f855104ce20cc728881d0e1a193c1ff84ef1ce1194e13483fd00fe02142a6854904be194c0fc8e508ca715242a6867e87fb097c25283fd0ede152412f84a507fa09a432f83f300fe020c32983db01a6091401b83ee8ca707e433f8e4c84df137c2a3426984be1294329860709a6189413483310eee12dc3b942698cbe181c30185ff010a01fc04185510a9a09bc13488331e6e2074386864f07fe13bc7c0465384be129432f83f30ca603041ed46538cbe0fcc1fe8653015519fe0f781eb0ef50ff6312865f010a01fc2a8854d10662074386864f07fe0e2c40083fd105612dc40d462586621892329c02307dd189641a854d0efd134619583250f95129612f84a509a2209c25284b7102d134612f860709a2129424d87ff093e20dc3a7880b0a8b18fc3128fd4894b197c3038081010a01fc19883330a8a15446c687090e1a1c943278653113a0ffc1c4876307161e543fe867f08de110c252880c8cff120433f878110611e5630384d28f0314dc64b476789ba133a2a2c607010a020c2a2870d0c9e227426987768ec71d8c64d88208eaf073c108467f893e20841c5849d0ff9197e32f85510a9e1d5a32fc65f0fe2154c198877a8cbf197c33f87670a961dbe19887808ecf19fc3abc3310edd19fe2a685530fe9197e198867f0aa6197c3f9467f8efe197e40e84dd0e1219fc267463f822e3182267c1ef0ead097e32f87a30f3e097c3cc83fd8936181c267425f8102021440c86e90c861e5404080851032) (q (ReplayFast.packedGroup 6 0x350e37a86d109ee0b64231401986e2013400c41d983b201e4855803705ea0852684c1ad08f644ba673c4270dfd333e20d847d0dfd31162108373076d1b860d686e0905f0dbc414c45b071d1fbe31287ef02d520960a68eda900b0e942a88c8e8ee303840b5803f0ee1200e3168a728bf317e425c87e68ff704a466c475b864a0ccc3ad47d78bf212e425b88028f830b7418b47a1874a34523c6c6230f191d360a48d088bf301c4037802700361f5c41788050bf217943d090230e9a1fec0948117199e20943e08e7a904b01cc036847f029a36fa3e0c06f00da20a474145f98f821f5c417880500e601c4037874d026231142fc902319ce209423c8ee0988b20143e0874d026201c4037806d004e006c3fd87a10252045c7418e7b105308946d848258fae20bc038806f0bc6339c76f85f31dc5208e23f8698903f43040f1823504e51f5e3eb90f510460334065807300de2014412857d0ac63bdc23f8fc48faf20a43eb853b20b2207c3fd84e11a2a350c402838913ff40544ff87228faf01cc03885250aaa3f6c19c90d90f8231143eb50d980e601c403785e72266171418648299052033406585789a570a941b2482990524364411853321b2208c2ad807300de3bdc6958fc4a2ab154469a8502a0f314f483c515381d6191286cc07100e6149282cc53d0a7620a440f8d8f8a92346e1d28c8e8ee70a740ee824a8bb317643b947c5814a1f123eec4a91b1d1f4e25690d88f3b153c3ee474f86561e7206ec0dd0e9d1c3606d870c83e715440f9476d80ce4162005c4230015103e0338d1a881b103c303840c8d3305343b68ff70d32005400287d2a2a3014c809514f857a0adc06a4a1994322a6a8a6d08b07713fa67f48592a2933aec70481491ddd451e13c8277056e092a8a2c0cf01a215e2209c087011a104a8a1c5b90b76043a8a0c0ed015544f6271839d09f944e628e85c891030cf444051338bce149a824c451205907ce27281f309fd077e0ef824a9ef315c41254bc78332065407f8c00974b41245d28bc69e7f03441ed802499bb139472f407d809201f266bc32313210abe66b8ddf19ba36f2102c345055e081279cc3ab0829397e2a484fe9cb732cc2cc4e539ca63de472f82571e7d394e729824f04ba396a729ce5304a63ce2567c325159d091e1488246a20b44140ca4385870a0faa69cc0d31a71411619c8fda9d03018427e4dff819e41126e8ccb30e1534e606082c4855f40d41578253067d1bde02486f6832f34e46e881968cd300cc3344dd387de138c1bb8502960b0cc46ff4a7794ee0c945824dc39ba63a4c6e1814d1d0144be07b81349d9f0afc13c4dd39bc2374c0a98ece9bc3051c0a48de085370a6c1255041806e00cc816904101a244b68bc8024a2570c2418281b5027d44a62df8608a24f0a7c1094fbb82e6064a663cf9d0c163eea4a5c94b07b52aa62f391150b912a7e54f8aa8915f22bc6f58cc71e59448e51a83251599446618491178212172288ac2d5222937fe19289ba915f22bc6ff511585ae00e2889c57d0b31443e1928afaa04f0a841094adda04e0092392c5d10e492b4e5698a3a95532b741a18aa8974b12e45d24b7396e62e02457c227043637d2450c8a1115d44267058f8904423d9287fc48f151d43f643984bf10e12e065ba84bf1701231646288d391a612fc4634dff9eaa331c6ff50fb80be04a254fc341067a2a7a87cc4ab0dd9040608081030b912ef65de8f55044a37fa3e2c4b10f8939ce708865f1ce543d629a8822a1e31fac876c5350fd12ef6111822d1be92cb62558608915f22bc59648a1914212144508493114522fe45f84850926233259cc48d11812286591848d1141121e5cc88e7090e2ef2457cb39090e22ba45fcb7b091a22fa875c3d51c863fca874c4ab09ad151e11a83d90a8d439626e8540a1c7111c2228ba2a1a30ce486850e182623bba835d06b1399325e2ac8c0b192d31be37a8c6ea1bf42a404c50dda2961b1a6a5c48916ed139e2738d4aa1b3152c1cf840aa1af0e6423a50cf892a122442e42518ab20942865c1ed2195408626e902093af122424789d6a04314ec81050cda1e610e2128c53704a119b6336863084ab40a4391425184a21c4c37a87070f360954860464584fa1912865c53b1fbf17ac7ef879aa18f124c24288c6982335fc608415b843a056a64cc5391931431629c82cf022e124464c50538906392a419c4b120a5096e03d833120e1094626e858b04a2096c41990c09dd30524774506b865641aa4e6c9cd1485430e25b84b9174501ee25b807a918b12dc25c88c4a18313742a149cd8662273285fc2071b0942ee26f85df0aae42e61038510a16f10bc65691788d6f01cc35b50b5806e114a79bcf37147942c62cd90af84fe0f4a855c37f00f123be1c588eea14f0e2468a50a583260654850c05702513f6603081f68e4b3f642f745d38ba61c946464d758a7a0ac46ba509f8212050284ec3d90815426e21a853d055a35d284cc55920bd425e29886aca12b00840198128a12715646cc509187ba3232844c3a90a0142160f183890a09420e0af81928e8f045c3a3508189c2140283fc54919a141f62a485049fbb111c7ee507b886a2fbe2ac8588948b17342708bee939f273c5225079855a417a340c5db0d0141de2ac8fdaa0e73f242648f26a0e312e425b8a5ea0d3) (ReplayFast.packedGroup 6 0x330c8778c2a821f16c400c85cd0b9e0ae415f824d021e33f46be8cdb21de0984030888518921dbc68b8690821f16c400c85cf057e09346ce8a7f021e334c62088850cbe05f40c3812b18d9043e2e582bf021e173403081fd039e173c130876f07620fcc00c82bf049a15fc4428c3302561a44611803f1ed930ce126817d0cbe30cc1128c4c8b6316c46cec2bf04d629fe2e58d9c8b630afc2d88043003215fc53f8c49185e22147b6ca730c5e186c33f4f0587ea3f1253fc019057e09342e58d9d0086173c4428a730cbe18a40be8187215204ac3dd8c74910b173c0a98c01234916c62e5810f8636333200cc5cb057e0c6c00c810f01fa29fc2e68d8319de00cc15c82bf06aa16c20d2c14d19990066068810f01fa324407f8caf034a17346c18cef14fe019407a8035003e173c0938caf010218142e685cf02fa065413180a51a520ec41f581cb1aa6356400c84a30cc605b22d8c5ab0b660c1c108821d1a21043e013802d006618142d585b30b9616c416082b9057e0c6c8d28f051eda043c64891a101aa3eec0d983071a9e084444282df1a2146867828a7f057e172c18d85cd1b0633bc6ae80e523413db678285cb057e0c6c2e68d8319de46940828caf0b9a173c6668f6d02fe25740f7883a9e0b29fc15f85cb1e09468653f8041082e01d401a801f0b9a173c2a6857f234e29cc317861b08760fcc8d051a78862164a3cac5cb0f2946962e5831b18cd4636072843f140a29ca5e8ccef18ce227e44f845694ff007c16082bf2211227e2e585cf17a2227c241848914b9227e5e885cb14fe227a5e8c5cd0b96463444f848503de2f428c6c5cd0b96173c24184892319468e2e58313181144267f98f2a94ff121453f508da1e610ea795c5cb063630223b7c03700461dba782c31b199a054c6334ea997f2103c00a83b69bd737ac7a58f651be708747054deb9be6089410f8dea9be73cb41158df4909b21344af8117122122065de91088ef32204441475f8ebe1de46f14de99b5e379678282251bb136be115821f1bb5332e6658daf1b8a08847574daf9d52088c6dc45298a5237cc6d78de50a5237cc6d78de89be714a4114822b043e37ca6f2c2231bc9017e02f80fd02513a1e21a84cc88bf1114242845e8827153c2094c3f987e3a1a551c3a51546194a209c4ad0756104a77cc6510e564052754c225045a3aa2723c5531fc931966328e849c8b391477c81851d1936be112822d04563caa6d6c1851c8d36a66d6908d1b52093c6d7508d84a6095c6f44d798b7635e26fece1b09de389a00ec0b9003a3fca6f3c06b01be42326d6cdad1bce09746fe51a187620f4a83cc55920f1467e2a784fc9a6b1534376479d895a0eac69a879ca33b2414267894ca07f40fc650519b873e10524f8c55113e1466613b919781de02a265dc5cd197546561c58ca0a32709fc1b548858b9e20f64338885023220f23b4c02f01160074043876f0ed146468b58522a31f0ccc4ac518d83de2e428c5c32f121545fe53c81ed133927d60f781eb13e932ee13581f888af45fc22b815519c5227e2e685cf170e07bc529445788ae172c3bdc87f064a227a22bc4810b96173c22b886f0ef6460c43a44578b9e22dc8bf845b08ae32ec24085cd0b9e22ec247918311a932ee2e88d43197546262408799098e336a351c6ab0d45342e06f8c4507ee342a8c3c0e522c52e265c4849511794616247849311ad25964b28117122d460e30284d6a2ff460c2e585cf22fe2dfa8c1c5cd0b96460c535811711a1460e29d8493119146062b88594a2ff17342e7853b16ed20be025882ea2fb179c18650b98bbe42e28bdd05f1b0e16528bbc2a5103d1dd62e78774a2eb040401c4a03940620c27abc55109fd14a67ab85291be13d5e7ab8221043a3d027abcf35044e3d5a8a0c49b076120460e788109f8712ac0ba4fc1809e450279ec9bd03de2642720c5d70ec12f7679e8bdd1c813dc62a785049edf12bc23a4f6d8c0a064a79ec1871c8138fe0c3817f1c7d2a9e56b8343154d0a7614e824a9dfb3bf47a58f8904363d9277ecefd0452087c7aa4efd9e7a088c7964e93895a11da745ce8b1ede3f042878fc69d173a2c7b685091ee13a2e286850b1f8539267248e1c9d0f38bc74581811d25392674381811d1d3906724817f1c812f760c28efc97b72f6c5ee4a8583d607b454249ada2ea28540f589aca2eb07bc0f6898e97b714d429d853d17b5416e029905a97bb45d45ef853317b945d6297853917c937be0208a729b930a8c2bc4ce599ca05640a68eee904b37240ac88249b9337bc0a78dc8a2e7085c10982f503b545c60198122a2df04040914785894e1e128b6c269034145a601e8a72a2cf0c944e15165828e388a30cc6190c75458602981fd03ee457e2a884fc8ddf25fc42681c112910a6607486ee828b360c0a241d783ae0a64108515d8eae014c05f8ff2a2b701440945159885a0df403c5157845636e2897c4b9225e07040de8846a25f228c0dd8942a1eb019c03482e4a1b3153413950a381fa050282fc2a1042d41660da8142a08b1b4431f4fc5883210ea42cc11710b13b8625389d298df1564637879a9a573f6c82f83391a55130626083e4922715544ba43539226428c1a9481f89ba18f4321881f09e53b6e2ac904506d20a9482f4cb5996a15024ffc48513fd36fe287850b1f51)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30ac13d80f500663554218842f1c5238ac1ff821905ba0c0470a847f0dc23fe46224301806630ac13d83ff04323094611810906020bfc71287730d2d0ffe6aa8507085e38ac2188e29185609ec07a80330026092c70f82871c4a0d641ff82dd0d3e38526aacc2b04f6009c0168033002603541258e1f050e389471c8d549ef3145c89c4c2b9c3a0a1470f827b0066092a3d5cda30b6308b4718453f802604fa087c41f1c56043c1af853f06e216c2062c1a301891a5e1438e1e800b06ac0338cdb029a001473b86270c561aac8158133001a00543d58e33037e38a420d869719fa141c6154e7799b629ca002c1ab00ce336c0018007000a01040998e1b0cae41d461a86b30a0e1a5c714851f1c661eae20f828f211d110671484410a1238c2220ce2906de106c1dc908b0d9219fc2c08e3081f71acc71380fb1c52106c23c86fe881f31c471840fb8996336c718858701f50d7e66d8e2b021e106421c435d8862004c14b875d1a2d071e151801303370d8c1ab418382b229ca097c40f076d004e716841d002503ee6178440802738b466d8e191ef2368c0098e25036a06cc70a8e1701f604bc0cd8e2f03061baa0cdcf791b460d741e58e28825f0d74714814f1ced004e7168cdb0f563de46d180131c320d74714812f1c3a01a40cd828b07ca185c26480c50afe0d7c0e383cb1f890d7e05e80cf06b60d7c1658e208167053c71740139c5a336c1ae8e29025e387404080b31c2e06c40d98e151c4a004c23d8e769ef304bc35fc6bf1c39336e0748e188f57141c0978e1d01a2033c718850b0afa38ca1aec12f1c3a0d7438fcda30d7f0894718435d9c5a106c1ae8e150362385c040819b025e38740348e1901d206d4712828b211e422c06880cf018a15fc35f8e2f08f20eec38f85070af638ca1aec47f06b91afe1e68e310d7e389a1aece2d1c3203a420d812f1c3a01a40cd8f791c4a06cc70b808119b60d7466d8e2d1c32132420d80e9025e3874068828d050a38cc70f83bb21161b2421f857f0f55336e0978cdb1c393de67168e19083603a40978e1d0516336c0094be18c0e166a34ccc411c49182e7bc8da2868f109c34c412f825e385405e80cf068e368c7f98021189208421a3c12f1c2a033c7118d9d05e61d5a097c347025e182a1a3c0bd019e084401081cf1fe636746d1412f868e02f4106812f1c622f8471082290d82386a1a3c0bd019e0d1c109460b9c62368c067822b1c36388c3ab82f305da38543058e189b3b367470d4fc59c5e02f40678fc51b4638647f9814f0042385471191091c3a0bcc10851099f8a368c05e8ff300a6386c10f8e309f8b38bc0ac8e189ef3053470c469988fe0eea1dec0111c3e0ef42838c368c17368c3058e330456386c7bc86991c513eee1168e208c17182c7124f79819e147c614469981c211fc21386991c593db616e82109daf035414f82951c3a088c7104dfd886201e25f0c0f10526084c7f98e151c62008c01d805300aa37f48408e271c6238b40788ed7079638a420d836f17c21ab430a839107e60fbc0874ed79c5a386471784cb029e135446a4ec180e20bf42e4837b02123f442294e77879638ba104c2a10273182c71940138356019c16f800f211e42f486480130411003e006800f027128b62c28a2c9c7338c406080bd017e02e46ce8da31a2e38d61148e209b3b08ac7184d7d8b0e38b26b5c107222d355e0788e211c62088c1148e1d1aab388c6708e1a9a2f01b407880d499fb020c143908e97eb0dec5fa4cf59c460bcc70a4be187722f84283850d1c6638741a3902681d703ac3648f050b0e38c266dc50d1c61334e20f8e32992b03c471082291c6131c60758587087d31261798e2298830bb47114c3b844638c2619c41f1c5930be1f983e8985730dc70f4bdd883638b25e8ce31043e09fc70d4aa78a963252422c8451092123c429495392a60ca45714aa5892612545c34a1d8e1a0c9c1968a1c952f2f7463849b193622a941a18ad493630d0419e8a9692a32a9c1a0833d1531216e78f8ddf02a23b32404c15102ae056473b479599fa33d41fd8c2e8edf1dbc12b824f1c711dbe71a82531dad1c5e38b876f11e6045c474476f822604544cb471790b620e408c88548e1b0cac1988325136105166b5888d065621a2087c10f1d820fe4716410f87f60fd471540198b960afc18d8ccd021e00642e782bf10120b748d1915b057e172c40482dd0626319c126895118761c3431b8617030e043c8d186050b9a15342bf8d5d0e2e32443b7879509ae05545e882990336051238bc70d0c76186c31b8617030e036c2e58313033e051c14c879507960f346aa8d5308361c5a4a8c2bf10120b740878c2a9013043c15f8f2b1012254415f810f05820ae42a691090042013c10982771ef2164a4a8c053113f173411b4809821e0afc795880905820afc2a686870ede18142e5831b04fe46946b084d7113e33ba3b7c60518660ecc1e691a50ede134c61d8d5d033210540c383fb09922542619c5cb063529fe20d8d56901329fc2e582bf0636043c00c85ab0b66173c15f824d0612468c61d8c911012456c6334a7f821e16ac2d982bf14fe0c24615c3b3234529fe2e582bf0635221601080a8821f043c2e582bf063608ac6b2476f8b960c6c6a9469187ea3c1429f85b18d8e452c1f1410f85720afc08780e101b2) (ReplayFast.packedGroup 6 0xd041a1888c800f107406f83f7094605b4332866302f618dc1f080070129043e25183de81e703cc7bd82571e8103ce12e82531e7503ae074872c81670a4c0e78c35059207e47ec870880833ff4206400f81c2208a002c005001e030405f80b902e238b45ee8e2901d6368c20f8e330a3e04e2002c005021e387462080eb1b461c546ce400581d6368c35f80b31c42001471280eb1b46444470d8041001e071c70a8e19029a38b40d580d700ca075c70f8cfd0c5639da002c10f1c3a38b400780eb000a03ca0cdc1cf17e9001607580051b45043e075871e81f712242478b22801f003c059c0eb0f55003e710800f1c61004e0eb911104ed00160028e18801f03ac6d1800f0a0e02cc007875d0026142c2868e331c520a5c35b400f81d6368c0078071044a3872007c75d01d6368c0078013184a308c112822b021e387470d8e2322d644440e782f5082e0ba434b8bf51c4e0f0c71487d501f63862059c0b31c3904ce0ed8212821f03ac6d182250456387461a8e1a81d70a4428380eb021e0d74710410f9c5a03ac1488507026638a40878e330eba01b4009841b06ea0a8406a842f033638ac3648373229903ae1488507026638a40878e331c621d74036800f184a308c05f80f11c4238b420d824b1c3a14741148e1b1c46014c3ab81cf05d200e47bc8bf506da0e0c71383b91c56422c075424b9c62030405f875d04950a46718875d052238741af80bf0182092a1afc1331c5238c41488e1d0a1a043c719875d1c32004c1af83751c4208247168e2b08360dcc1dc8feb0cfd0dd661d8e1c86bf04cc7148e3105223874286835d1afa38821aec1331c52043c719875d1c32004c1048e2d1c56336c20d83730772132484586c908723034180c0551fe50a460878e330542409c61480211c3632547f941339c62043c719835d1c4204cc1148e1a82670c04718810f1c660d747108291017e30a409943019c62043c719835d1c42147c0994291821e38cc1ae8e21086238c43ae806d002603541508132821f38c43ae806d001e0a44283850b0a1238747148c371c3e38b466d841f0b02043c70d8053039e00e41b6837506fa389c3488e2a821f325471882910a0e14247148e2d0a16387461b8e1f0eba386400983c90796389c71784cb021e10b48b58e3485230a4471642ed8506423a148c2911c5238c42c08cdb085238641768e27079a38bc53f86c9211611e41dd42ed8522110470c429185220f0c7188e2d0b02386426482ed17aa0f2c26a42ed8aaa38b470c84c905be3964303854d033227dc19a897e85bf411c26942919c621d74036800f0522388411182291c3a386c02981cf00720dd41c0916085231d7400980f122d62f4470e4209885e0a5c68b41c7801e14fa0d3c41b0d79066e70c841b0992103a09cce3101663eea07dc14d19e902ce6c38e191c5a001671182dd05e60bb470a80051c4900b60d18c20801f00d40168e29001e105c1f2400f8066003c70e80b3053e3db40078e1d027238540d6802d1c5211fc18080f50d2e42f404191251c3d02ce712802d1c5203d409c8e1501661b8432b86b320ea003c70e81ad08fe019c1808697217a33f41de40b3801e387416e80330165003e09c8e15001e0b7c0cd8e24801f00b471480fb1c66143c09c8e15035a11fc18080f50d2e003c85e419b987638840168e2901f638cc28781a700260b740cd8e22834f00b471481391c2a03d414882951c3e389416f86990dc103ee07d8e191876388434b81391c2a06b40168e2908fe0c0407a8bf9217a459416e82df038e389207dc03301060a7470f402d8272385407d81a71c3a388c16f8e25005a368c16e801304120d7c0cd8e2086bf00b41108da284130a541108e20834f00b46d180fb05ba00cc2fd835e805b03ec16e81391c2a00cc0168e2505be3874059c209042100b60598027005a004c1e18d571dae38c2099c2231c3902ce01a807901f60b7409c8e15060203d401980d3082e10b410c8e2b1c5a38740d6808519b604cc5fc8e1501661c7a099ce2d19b604e470a8067082e06b4180842d1c560214338862701f604c423d8e2f078e0f2c71391631b4503ee09c8e1500ce0c0407a80fb082e10b42188e2b1c5a38cc0d6808519b6191c85e861b08f638bc1e38e271c62160478240fb81f6368c0998e1d034e0d7e2d88e20834f00cc0d3829307fd04ce38f80fb8266195c30d83c9079638647168e271c5e132c1af80fb1c42069c1ae8cd2826704e470a8133033e3862099c1391c2a03d4099860b01670f2c0598e18834f04e470a8067060200d42108293052a0a4470e8e251c3e06ac04181a70d2e423a34cd02f1955108609c8e15060203d4013802d0026035468b80d71b4638640a6819f02661db47fb800310050ffe6198e330a3e084a0d3d0c90d8632aa09cc139034e38841498e1d17a21c7a0d3c7ab027202fc38841718842387209cc1391c4a0ffc70e8c3b1c4244fc7114139820a385c07a80330272069c3318699085e05c234cc3ff1c3a00b4210c24b1c610f9621091791c55092e0098223044a388468b8da282e338ac0b883210495069e09c8697020a385c0d383ff1c3a01a40408109020e0c046128c2307ca38b420d84191c5238ac28a91588d2f336c716424b8496387a1ffcc4900660842180cc2b04f600cc1088c2b060238cc14786988603)) (q (ReplayFast.packedGroup 6 0xbb4157873c8f2f068c0e242af80de01b4013801b0f2e115409482ae8f2f0bb4037806d0f2e0ef424d87d68bfb124c24687f68bf311b487d42ed85da243c06580bb00e201b4165888085db17f43f487b70bf2006c01481fd1b1e1c243f282ed0fcd1ede487807100da37aa2fec5070bf217a4878890f0bfa01cc0388c208bfb17e4037890f00e21fac19c83030bfa1eda3f5c5550fd63f6c2fc47eb8a0e43b42fc45fd921e01c43b145f98fd6243c2fe85f8921f1f5c18d833d80da127c19e48fb91f6243c4cf48fd91fa0ccc4d24d37897e12dc0b289689a13153c1d584ad1a6d33d61d0919e99cf04340c949ed895e11da2a0c5410b11140e2db85b9093a27b222fc11508bd0e7627189d5073a140a4ecc4e5039e13fa4ebc9d713c612144ec4ce5891e265a007cfa9084e3ea47908fb51de2003c7054c6593ea45fa61dcc3b18c925ce4b984bf12d1336e2c085871f2930ee722818702fe38f2536d07112f730ec5364971894e114a479ce6d030e3c8221ec325136904be19988f2812f025c21e40119d520044097402d899200b230cc97b097e25c2214c53d0c310eee21483ba96e314d46314b6f96e214e45b74cd388320fdc21c8097a1e6025a664c49b094e11da660cfd108e90f9622083e498c72c5c1928a868d7b175435e423780a63fcc05f8c29046e073c631851722c1318e660915d00a63fcc05f8c63185133060298ff3017e30a411b81cf0a324582651c5531fe105b686f86c6800f3b347648eeb1c7605b40ce8006908b11044224c9596560cac52d4c63839e357c0fe44fb86ee0e841f54237a24a09fc6b78053046e13ec7f980ed04e9312607e90db027d08de0298236988301640fe491786520c9448b4c3d82a23c4259cc4851671203e21783ea8f772f4440787ba8d6b020435a402d883203a40168c3c987712fc530454187ea1502619cfd31fae3662615cf45043e3d6a611cc231e4613148394c2580da01448ba4c23898e41ca476c333066223b2610cfbd1b7e3d92428c48b10a2046443e4a2d866623d220fc41f1459307e7e585831f1d306e0da83671bfd30363c181909237154448d81f31911302e2178cb094bb11440914965886a163a2cbc14f1b610d561aa82950b2d246e27e89e103ea141243fc1f31ca10cf603983d48487090c19e8343123520fe43f883f10d121fe08981151441214e4298965022a044c52e48539186214c08c887e98071ccc60d4bf99d2a1d347684bf597ea3c542c18f2497eb161c2c08f18826717140994bd997b212445cc483f97ea24c408b883e97eb04640898890961b2c341918b4885170a2c1438f5297cf0c6c0994b4b91b622b40de8850927b2d2c1958a829017202c1928333127907761998329144505e62e285bb0b82171c0ee9125053a148a085c10b02f12f965f28a230652242a5f2c333064a24ca53fc0e914fd2f8e24d90e897bb088460f4bd188361bfa104c08d041128761268a1c975b12b486b4205a0c208125c4c0d922d12dfe15f90d896eb052c6844b2388f2339a56cc54d1d9d2a9e2da85bd0ae6149c2188ffd1b920092501c06d22a127de16b911893df052c6f049eb85aa41324bfc1f903fa0744635496380ba404a4a0c26b02f5237621183f50992193c86e86a491a312a426b46eb829e1baa45ec5490ade0f0c77f48b98242047c273488f8a9e0e84205488d853e085a43cc38b091e280a42dc4430b86429c22e433b8a9a1dd2169c33b05a5213665285b92045208e2a783ab227a34542e184e51ede27ac6eb4821842630d427284fe90070b0c548480183a20a723eac54d057e1adc76742a18bc6208465f8cd105421d5a3d5c3d70d9a0f523bcc20d03c10b4e1698c628ee7302c2f6476f8222420a3b6c4db21711cb624690e08e3f1c7c5f2856317cd1c7e2ac855b17c51c561d08d148e2312b423746838d061dbc71b412b8cd204aa370c13105c91b6e29990ba82670c1c184829f02651b0e1a88f9c8d7f3c3c76f814d1be918661588f88871f01241c7861901291af62448fde8d6f07e40fe854d226d1ace0cf81c48b231644304469f82aa1b5a34cc5c505ae0b546448d148d2f044c08b89408d230e847b84683811e1dbc76a825d1dcd19ce4268673022a046443c4673917a044c52b4665a2f2103205ac559218102c624b86db0ce61aac33583b7016a02c40e2464982aa0a6432486d68caf108c60146478a9a2a9a305c4350b1113ce37a868b194613ca2d8c5b10c1637942648cc88c1736bc115821f099237da2d8c5b11e1613247a745b18b62182c10e84c91e25182e2648de28b6333047b9453f8a9a27ba28ec38b09e1143e27090888a1315342cd448b8916045408b89148917258c0898a5a8883122c2208493092a2dd2127d185171103ce0798e611caa093c72e444189162eb4245849116fd10865cf84b91781103e8618bc487cb0f9446e88c3090623421ffd14907fe39f40ab8dce87ff05440a58dbc87cb0f9486388b887cb123c40043e1864a223a1efce8909be1a0a0cdc07103350ef6672885a87730e7c74943838aa2140a1bac5b70b7227b21afc64b02390d762428e4a85eb16ac56c42ed871227fa174c327144d0a4613f859a849717142db830483b710740d78670838f049c157417b81de01640558fe5210d05c6200905481cf039c176416d9d92060471d41398ef2) (ReplayFast.packedGroup 6 0x235a3f7c0fd024601743fd45958eba165468a80610b3e1fbc18645958a9217142ca482386720d8c72687248823171420847fb8eba141427f83af0c390d967048ebb02a63c7a15dc30504260aec1b247ef8a922764813897503ed1656272830d204e30d42ca44118b6e0c1a184c31b024e3aec29a8672860f0c2418389d9224d0d562a4860122f20d54548841104d637fa057c0af1f820f5a3e1c323065628a21dec8d5091e22ea1dac75d0a9a0ed42cd410b877a042c3a9c53b0a6a2c3233bc535169107ee01b802303f50ef608587770a7e0ef22e0d043177d0ef629d853513f22a02127c535049d0ec63ae83bd23020352085c77702160ec429f8c9b0a310ffe1ff88c48a3314ec47d41378bce0c14183820f027604da0eec1dd108d0ec63bb810b0a7e0ec228bc25b0fe9145619283330fed0ec612d83b1097e14ec5d342059a3e08121d8c53b177d0dee1e082fc8217042c770817914da0cac41142fd8b9e0e6431c42f98e9e1fea0bcca6d097e12e4887416b82d614ec6a58b8682d714ec769410b821617a41f284a106363ecc20e8d610a0e1d7428a816b02f20bf417c8f7d1dde3e7404182870356331c0df83d51c863e9c1d9859f1cd60db46f3416b8eee145c1068d631ac2179c16e875d02d606fc1ea83cf1c860ecc1bd83b11d8239ac61283f31dde3c7c3f78eba82d7179c6b18d610eee145c1068fb30afe0b743ae85210782331c17f8eef1e3e19fc364907502d63aec0808c2521f60f5a28bc5190a2e0f5472190010b31145608585e909420c6c1f28fb31ac635843bb85e70a0e15fc16e8f630a2a1dac0bc8f7d195619dc30d867f1e3d14567b185e70b8a092c18481b5027e360c10f8f4886f33fd46e188c485bf180c2cd41b78c020f0428a810912e1042e3bb82df0ea615bc3ae8c9b06f20bf417c85c10c0e166c08581b70f8517062d985c10eee326c2c885090d090de616f87530a2e06fc2f4831b0aaa179c26986010c0a17241bc8831060d0de60368109017a114c011837914811d4e26a877705be15bc2b8887909a612a41ed86070b36326c6bc83c707961d4a3fdc7cb0ff51d4e09385e9063614ec6f5895312ba43bc3a98eb890f317a418d82df0aaa179c1828831867213542408724904714ec59842df85be1dda3fdc53b14791fde49984bf12691fa6776814d1c0d1f5e29d89388f9309cc62082748f8f00646ff47c3876a1a123e0c70108e91ef677087bb8f7621bc2468a508f77121424988708f7315bc1e185248f1b36845e547778a761dda3c4c7891756123446d4789892a12244674787823e1c023bbc53d223a2a0a00dc11f00351dae4fb912a8ecb0d3c06a475b96920cbc4c1446f8c0e11ba3acc0a509620652066c559019901c67d48e6d1f6a3bc40388fa48eab20946ec474b8e961d4e3a983f707ea39923a9cfa107f6399a3a5ce691f5a0fe47d1474584e609dc07782ca8e732f240c947318366064a388c0ef0159006e00d8cc08e03006c4b146fb8036246a35cc01b10fd1a7600d88b88d33006c411468980361a62273c01b09cd1a0600d90088c73006c554461d803627822fec01b229d167e00d911489e3006c64444a78036348a1dac01b07690ef600d900681ab006c06a4039803600e21ccc01b1fa10cf6383870085df070474342af8d721622136c2ef20b1099e2d1851c84af154c3764255871621e42ce859f0df613c20b4c7290f1a0da20b3d029106102ee24980ba824b07bc2978cec821f154c0528276819b188c8bb858a8197059c0b4861c819300cc85a40bba05232da039c3990e21011e02382570396024c31c869c80e311fc3dd406f81fa04fa036cd6b027d006e3eb833d003500ae62b8da68037006c3eb40299bbe13247034027840e14cc340401b855e02ec29f80bb003600a40368607004e07dc066907f1fd1009e013806d0952129c255873101923f0c00d802b076200a40fd8027024a03341f5807300de1ce43b28e791d3e3a747518ea11d0a00141fd810e80db02ec038806d003600a4065831703ee37aa065c26700e601b40158027003600a40fb80cb024633fc1e9849b0e7231cc3b2914118ba1c12065c2af00e201bc013801b1dc204a43a285b30b560ef418683630fd102ee3a9826d04aa01c40368029003607dc06580bb059214a2136c4ab0e95095612a82af0bfa099c038806f00da1a2413686090b6616ac18683630a511d060a6814717d909b63a980c90e8209b43bb874b8eb61d523a0c68900e201b4294468984ce006c01487df1a050ef6038806f0b6616ac18442558e961f243a987590d121f0c3e3853d04ce01bc036876b062e1d0466c83bd1a4a120424d8e470be21ef412a87b88ed71dac19887868d1312ac3e3853d04ce032c05d801b0052173430485510a9e0b243b580ab048a1f6434480f28ea70ca419987888e971f042fec5fd09361d2c013801b0ff51d460988ef08e971d443a9853d00e601bc036800e8bfb243c3fb807300de1d2c61085fd1dde11fc7d34c21894e135a487c7530fef01bc03683bc8e8b099c05d801b0fb215d43fb45fd8bfa1d2c24287448fef1c1405547eb822a06ec1038e8e8fd301b403983d319fe00ac00d86a9152245023f3cee91d651a0e6d48e5302a21a0a3f2cde91e16378c10e8f12855f243c15747b788360eda39ec5510ee90bb62a890f8855f))) (q (q (ReplayFast.packedGroup 6 0x225a28cc33506522642097c5191b1e1c241c48727025e265c4ff8998825f04bc19989ff11e91c9e1988335121627fc48446b9808214ec1998a148bdf0cc4802457982160aea12cc5530f6902b605682588a03286c237c325153911864d783271539110e1a08ae087e3049c002434f91fa0d3c19a891487630cd41988902875f0c9419889bc825730dc095435586aa419a1bcc53517290cb63868a1d065a264a02ec05900ba0662196c32d064614f44e14355865614f429a8b4c869f0cc447e4303822e124c16b42bb93420c9c515410b86620c944df4109949e299c1ee8a74815b0cc48b34041815a3b84020853d0a6a04245ca85d10a6a14f4543878d11c9042629e804102160aec2ff8551021209664d28327145d042629e804102120cc44ef4109808204240f182590ba20b5c08b833110c90426020810b04b213842e6875d2102143c1c48397021218e408b84431df2118215dc0410216138429e84fd07120aec1818a5a8577042c27080410a7a0aec183c32515dd0aee2e884fd071209640848117057504264ff8108860727fc53442d78bde1c8c368868b1a5e0b6a15dc5ef0e461b4427e838908c9096624284930211040e08190fa841b140428285c308dd04162a886b8815b01040568104826f033c05e82c882570aec10941058a7a2dc2056c0410216179c27080ad074a1404095810b008202b468d85ff09c20e9428085e70b9a0f4c1e183c1026e148c12c85c705ae041209bc10b015a0e941e983c109c2140468d86070bfe01043ae820d05fa016402e8199036d042629e88ce815b01040858137075204247f983c90159042608585cd008213843ae813707520e5c2cf820f0bd212841f883d5078604242f3852304b3179c8a28dc900da45f2084c10b0b9a04dc1d4875d09c20e5c020820f0bd212841f88639041a00e40848378841f14f45c641b78a7a202a09bc10b008213842f385e90a0212841eb812b80a63fcc11b87bf0a4504162e6875d09fa17fc30387c08167083c2bc40ad8f7e357a020c0410216152455180ad0b9a1d7437d801f0b360b047f985e90a7e0c6c11f8575024e0d540548593006a02cc6fe83d307121fbc2408ffb10421554392901506721c8c18186d1020a2a5c3fb8727064a2422059c10b0a9201042cd80ad058214fc3ae86fb0b26155434485e9117a0c6c4188136815b042c2a480410b263fec2cd875d0d1202b41628d3901e232cc2a48d33191e179c83f83a9072e19a40fb838513b2235465f8a45078e25c426b40ad821615240208593100602cc3e58431036e3fcc05683d3072e0c1a056c10b0a9201042c9880310fe02cc3e5843109aa06dc2408c9b015a15543ae8aa303c619a4095861d1a2a0e2412c85a30b4a405439185350d161b4433982db08ba295a183c10b008221fc2a48593100602cc64d80ad0aaa2a8c28284ff10b60e2426c83070fde03f42408259a02a1e0439185350da21c1c3398543000a119412c89da836f15242cd801f075242bc42d40b3900615242c9859b0eba1a242e68c8f0bce41fc45e83b1072e0d3c89680b3197e45f40db86088737007c1d787fb227a17343ae84fd0b8616f42db87c086ab15242e68f310d520d5470182bf15ba1c121aac6a9057e3cc42e6870920fe15bc1cd870506aa44b2183c54909ca243c2db85c5060e0c3454883631a723fa23c3c11f1edd05ee06087aa8083042c2a485cd0eba05ec02087cd074a1e8489e85c30b7a16dc3c38f6e904727543f7c87921d5010602085e902161d7434485490b9a141427f83a50b8616f42db885b049e1fbc5f3831b094203f475d88c514da045c5b947ef8a9214141d28803094216567f48593086243aa0bdc041021615242f487cd074a1e8489e907d0b8616f42db84e50b2a1fbc2398481121e05ec18d824b06723964392417b8f9a042c1d287a10b8615242f48041227a41f42de85b70b2a1fbc239848102f6208c4c38669027e03447f445958eba1a242e6859517cd1f3602085e9021615243e680c1094243ac1df88788613093c2f48308921f084c813901a9173280c27883d290b715243ae850519ba13c23e6c10b00821f2a2cac75d0d1215242ca830706c62a423e5c5491fd11dae2f787230da21c9e7c687cb07ff28dc1918a2285770a4c139419b8bde1c8c3688465104d01de03b8d5a82f714fc401875d0d1215242e684fd20fa170c2de85b709ca104482d82bb069a1c9c2c9843107a501060858549191e179c83f88b909c2363c3ae86890b9a17a4020817b063608fc522876b0942066c080810907fd05ee2a48c8f072e0ea445e907f1b1e1d7434485cd10060ec41a7912d06d2261c0bd81f70cd230044ec8c0d22f901060858549191e179c83f88b91b1e17a40938041063612841f28365118901060858549117a363c2f480410eba1a2440183b1069e14fc1f288bd0a92323c1cb912d148a200c4098d8f024e0ea483f85e703ee276465f917d078e1f3461f8d8f202a1c8c3fa86d10972216c4ac48d59a3e2a4245dcacf146d22e61e48237197d03ee07d8b2f090a2c9234cd0150e4627cc5b940418e2a16dc2de85c3074234cc3ae86890b9a21fc5f3869909420f5c1e783b300811a662a4875d1a121a643f7487f8e2a16dc2de85c30d2234cc2a485cd0a7e164c7f4905b086224b243ccdfd0b2506f637781b9037a) (ReplayFast.packedGroup 6 0xd743e2cf370f361d460f781ed13250d7600985d70bd61c84349824106ba2cc451e88a702620b3c4d882e286bb153400985eb0e461c1c36886f50f3632843c383890d7a07bc51b8a3306ba28d235ec7850b7e194a120c0130482228c43588a70d7a2292120c0130bd20c6401c85e90632004c257839b0ea22cc45978241097228da120c4dd0bae090235ec1ef0d791f0e428848b11811ef64a6833314850d5e1ab8d988f7322b46d08b408f6b004c2eb85eb0e461b444538a3d022e404459e478d8aae182a3c4ca5514791e1e7ef84dd207e078c1c4810e86cb1cb485183648eef28fc19989488ed70cac53d84b514e11d6e24d8653089e0fbc1958faf10da0f7443947538936194c22783ef06563ebc52483dd14bd1ce651b833312851c96531833312d515c64a681c113010d561aa8ddd10562d0a12ac48f04a911a6074857087630c9c1d8410388d2040a381c1b320951b0e2278bac8d7317fc2b4c2790ad209da33bc601009e01440cc43df8ac60f7a20fc283083d17be256919a8bab0a4c41040eb834603aa2b8c41b0e05151e09882ef14d10e6e851873885df29241778a6086f30c8c434410f821e151c3e24355928e212c0e0897c86130cbc40d890c841f2854541843b147906de60a8a6682d7153c27f412f825e12142498892825f22442468aea8253434c066872880c70284031407782923bd2034c48109ae0f9201cc4a11f71004e009857106aa07cc2a88069036e419c01c853d00ee175c1bc8309022e124c16b9085025100e63ae83a5095e44f41cd801b007104a629e807706f20c242eb8493127501a6009804106aa15c440285e900d215440db8129041e323c1c4853d025e05ac183c30714b50d56009853d01590cb61938331145d04a65f18317025101a62b880130baa0cb42a883551546323c1c4853d192a27fc03445d5808215c4009832d0aa20d544028c8f0a7a32540978789071205ae80f816a865b004c19645c199b6307a2ccc6070bfe17240808ce68b2310f44cb8327144110f6198843c8ae3004c3bb456f915a0cac43e453589360d4439645198a122b6c5214509864632a2238c8a7065621da22ec7c315aa0c9451e443b8ab230ca1daca67212628fa1abc7f114cd04a62558d3306d60d5c668850f16c61f640ca80ff02510d5e5e3805d059b09ac16643518282428c2288470862741641b341b7802606da184c53511c90be659c8b7d0926233a15cc51911d20c9c481428d866639fa127c3330bde23aa03bc04100ed090e199896e84230ccc495419b837613320b5d0e308b901a60348b36825f17542eb8ac080ef14d45644069865629a2009c01300d21e1c03b828c80d3010403b812f0a7e004c2a6857f02d60e940f98099042a166c15c827f21de0f5c240835100d105ae097853f05f102661d2907c80ef04bc29f80130a9a346c2e780410bd20c4c03b84af048615c43da83511aa216442a68f830422088c7ac4077825e14fc009854d1a360be2009c077002604bc2528da5014a0fcc020853f06a21ed40be824d0afe17a41898d511a9e3e6c731857501be026431d861b0876106c7cb83c702d61b0a0b6cb9d0b8101de009817d025e09342bf80410bd21d7429f831300ee0c242e686fb03e600d410a83ef0336034c068841706ae00942ba8509049e43bc3b58f9b1f32398c1fb80df02da10ea127c04101a603441ab907d049e1dac7ce8f591e860f3410e8e04861301dc146c12f0a7e1d4a0cdc7d700ef17a4020812f0a7e0c4c009875d0336173437d88bd03e6007c01a83eb0a120b042fd80770aea3fcc1f284a11c1208947b1419b8026066c24090e902d5066e09782430aaa14fc0cd421183ae08440e78272848731dc097419b8f6a1c9207dc32506562b5a009c12f002602f406083b48027004c097853f033603ec24088d1061103ee02080fb01a6066c10b812f0a9a004c068853f06ae15fc12186910b3643bc0344243825e14fc3ad819b802604bc29f8d3305f1004e02080fb025e004c1218041025e03ec29f875d03361bec00f80a901a6004c10b80d106ae15fc034c5e900820c4c3b587251e36398c7ac8f9b01d201fc034828d01891426284812e8337010409780fb0026066c121c48109aa093a0cdc12f01f60104009853f0cee04bc2a685930aaa30cc35c401381a615342b787b90b320844442801281f704bc3c680410bd214fc2e8854d0fae1c241c480fb0b2615540cd88a106561ef20cdc7250336090c09c883f066604541a18a0c8f1b04bc3fd854d0f6a164c2aa85e90e4a1e3445047fb8a7e04ba3ebc12f0a9a3fa23b5c0410a6a254207dc70907121dac3a780fa8ed717443b588268f1b0c8c19787d68d731ae43c6475b8a6a14ec3ad46c380821ed436147159c9238fc6d68efa8ccb1a441d087150d52421c27186648f0f15243ae84af0f420e941cd85c30f0e1872210c421096e2c523fbc4f11a291f36198832714511a067fe83d28cef14ec33b43bd954a0ef2097c12f0a6a15e212dc25b064e0c944c7425b93520cc4503412f825e363c340412f825e326c34087090712096c3e0c9d7064e0cc45138699896e289212dc69916e6111c222825b1735149688885248d0314ec1d7c3af14520c9c4cf4359817e02f406083590d011c363868a1d19ae264a3dac0410a7626c23c6c0410a762492393caf3091a)) (q (ReplayFast.packedGroup 6 0x53477845099f223dcc10d8f4e88f706740cf81a10f0608f203bcec500ee384221dc43b1a3111c6679821d19e1117e5fc8153029a3a0a221c74d1ba910ee61d821d0e2910a65b084bf16d1103e14a82c887ff3ed47d283fb1cd90ed67938e11029a3bd21c3c5fb17fa0da21c2c38504421f9a1c2cead02923b8a1bcc03f007a00121b2c5c11f9a3e4c2c28fc886af11fc7d54337a1860cda1a4c5c5070d0cde5d584bf081d0cbe06990b286333eac7b3850d1f790c265f984e70c710c0e2d1846284cf099c6a142ef886a182c743858f08560a0c0d19050858b137c2b190b884830c94565420f95a228e20dcd15907a1039e30980e681f70d0c3be401b8036226c07d848d0036441c59a401b841e006c0dc420f81f6006c2468aa1091a071e1958a0e80371c34107801b038d083e07d848d0036083c195918a841f03ec2468739003703ec2f48315041e0b1400d87bb0656083a00dc5d7002617b4390873304820cac39f82ef10ee006c221887c85df004c2f687230e0e120426e8c131fc20e240f189ed15ee043c8518871089e21cc1f7886d07ba11ec77542c5841e03ec24982c506460cac51042c581f6083c5f18241865641a2107c14501f6124c8918be301f6125456940fb81f6299a0dcc8830656219a07dc1b901f60cac1918a06837303ec5048325151503ee0dc80fb038f0c2416241b981f61a140dc824101f6083c00985510bae17ac39486230c8217a418c82b10db60cbc2c58555038e323c6688fb908520f1c29241c7865624420dcc0fb0d0a090407d820f0026175c2f587290c8206e42eb85eb0e461b4409385e906323af439c869708bd06e636d88050eed04e60dc857081f703ec0e3801302721df20e3c0fb038e15ba07dc0fb087603ec0e3850883b729a425f8a7481f703ec0e380130bd20c640ed82c7139a0bbc4c982ad1f110bbe2eb8331138a36844e441db80260bbc181824d02fa175c2f587290c461e443c7877d0ab2325c1a183490b120acc0ed833686070bbc0e38a4285df071c10780fb00260bbc2eb85eb0e52190436d83570aa233440f1832506062b321abcb290a8a2cca177c5d70f722caa07dc1c70bd20c6407d82ef06ae0ac41b282c709363e1a1b2c0130bae17ac10780fb06ae0cac39486410db61c84399880507690d5e07d820f038e004c2eb85eb0e421ccc195906b100a0d5a177c0fb041e004c2eb85eb0e561954394864104821c3436d8365065620143b582ee86cb0eac25240fb8482083c00985d70bd61ca432086db0e1a154407d8d1b147d03ee38685510026175c2f587290c821b6c68d80fa8483071c28c420f841e0d941208385065e3e021b2c20f038e0d94195843b126d0d9612080130bae17ac39186f50f36083c36881ef08be28da120c013041e071c12083090bae17ac39186f50cc90906120820f06ca0cac2f48319065e14d448543658bd20c6429a8738841f071c1b283790656083a1bcc0130bae17ac39186f50f360d940e381ed06560de421d85eb0e461c1c4d2854714b50de61b280130bae17ac39186f519420e2412085e906320ffc1bc875a87ff004c2eb85eb0e461c1c3c3870c86f3004c2eb85eb0bd20c6412083650e461bd465083890a6a1d4a1b2c24106ca0e1445385e9063214d45984365838e004c2eb85eb0e461bd433280130482175c2f587230dea32841c4879b03c6137438385e906321f1408781ef146640a451a8535146d0c2619583fe8483004c0e3824106120cac1bc43098bae17ac39186f50f7a1e2426e919d0ece0ca41b287388483071c12083090026175c2f587230e0e004c195870d0ade11c443a87871aea10d44364309848217a40e3801306320cac38683090876004c2eb85eb0e461c1c64a893d0a8f059c3c38a4e86130cac2eb85eb0e561954257839b0612151c7784665914e22b43b3886a870b1ed45934309873e1292169ca93104d0b16420833310d5071e3a782d30a9217a418c801306122a8c2cd8fb51ff6049c75e873b0e0a37fc69c82c50286345c332838501de23cc0e38fb11cda0fdc42147059f6a15242cd84c31ace1734126873504d61bec3828c191cda00d406f8cd307de3ec2184c74f00260b4c2f483191e423ee439a87f10ec60cac18447f19b1e12823b1c5e9063235ec3b187768e9f0b4c2f4831900261d3c38685cd1ace15d23ebc121023e18723a7c70d0bd20b4c185801300360c6401c401b895e026437d83a503e607d400d4735a0fe337410a8fb920fa3d2c7b283cd1be50d76199873685a70b4c1ae8735064628a239ac32b06b90b4e1ae82d30e9d0de6191837887ff0cbc41d4379a3160d9651284b5144d0b4e1ae80130bae17ac390869306f20cac1ff836505a617ac39485e9063215346b3857500321af6726881e86cb175c00985eb0e460ffc38385e909420d9443781670e1a1e1c43643658bd20c6439683651792428c39a43798026175c2f587230dea32841c487d70d7a1c32169c37905a6432c4c846bd8a9a1af23ebc35d065612bc2f483190e1a0e6c3f887d7097221d23f8d07114c11f5e0988c9306750d761ae87890026175c2f5872306ba1ce436886f50f361f5c0f7845f920a21ac22f8a348faf004c2eb85eb0e461bd465083890f8a153435e85d706ba1ce400985eb0e461bd43cd81ef147612d451c435d8026175c2f587230dea) (q (ReplayFast.packedGroup 6 0x1cf216cc4af07061f5c8aa42358bae17ac3948623066202b419289c1136641ec4dd421b82122f8c07341e5864a2c2a073c0e709be04242c785510b9a07942a38b2d002633442eb87610e52188c39187070ade1dcc2c482a50e7609cc39a823516a63f8c5c140e78b1e154466881090b1e15442e68547165a039c247849309be1d320f2c4df01ce12042c78551021203ec16785d7002643a429a8cd103ca2e5c5c28b9507ba0f7a0f2c48f17ae2f146f68bd481cf163c10d838309c213643ad80130bae17ac39486410e461c1c2a884df01ce150c2b782351cde1dca073c0130bae17ac39180fb059e163c10d838309b21c7427085cd0aa204242a3875b165a111c17780e716ce1cd45b240e7889611242eb82cf002617ac390869321ea1cac32a87290c461c8c36886750d1617a416c838d08b20b6c0f28e8712ca182c44e81a30856039a177cbc30e6a2f0216cc46505b20c5c7a2421b87121d6c084801b0b1e15442e680fb1ba6004c2eb8547165a0d6c26f817d19a207cc2b9821505de15bc3b98f5104363dda177c5d70bd61ca432087230da233e4232910b05de2d9436d8b6685df175c16785eb0e421a4c87a872b0caa1ca431182d91e9a3cd4042820705de2f023adc58f01f6137c00985d70bd61c8c2a882cf0ede0e241c184d909c21c7400985d70bd61ca4320877d088e1d6a3becbcd058a2f2a3b7c5510026175c2f587230da21ca4320875b22162f341628cd117951d6e00985d70bd61ca43208b97058a33445ca458f81f60cc407d80130b1e006c19287b91381163e26f916701f5137e04c84df0a7e006a26fd07f01f6004c26f82cf06620c9408589b91bda26d226fc0fb066244021a7c2e9021103ee533834f01f6137c2c78a4f0e6a2014526458f8026175c1a7810901f6137c2f687290c461b94533875b100a41ec2c7475b8026175c2f687290c8220143ad44df81f6137c834834f01f6299c3b78a4f0e6a29341d290808edf0d3c07d84df14ce02b439a83a52102163c84d89a089bf2f8c08440fb8212175c1a784df0dca299c00985ed0e521904311876f1496293c5238a1f091e03ea3b7c55114ce004c668858f20f61d6a39fc4b714e91b962a885cd165a151e2de8f5689bf0d3c2eb80130a8e299c26f85ed0e5202b4311907920f626722a3c34f0212004c2a34327932a0c9c50f459593360c9c51245478a8e120487445478036299c2eb84df0ba617b439186e50da212ac2ca85468ba73b6c52d45959fba1dbc80845479db629d226fc99520f2293a1a7c01b0a7e41fc0098a6721a61ca415d864105890ba62a485cd165a16f472f421185d22672106c5d10bd6301c83d4109821241fc66e8215003617a410682bf15b21f3c3be420d8422093c106821180360424401907d10262b6415c420d8212084400d820d0212004c2eb85eb0e461b4483e853f0712137a108c01b090241fc2a488030b2904262a38211041a151c0848d2714b504262a385d314ce175c009834f0aa233440848a8707bf081c1ef434f8a8e0d3a2e9c5470666262c48a82cf00260d3c2a88979088e347466889888a8f151c39f83331416299c19987a514220f743da85d3142d1cfe4948901123a093c49183dd0f6a174c49345478a8e0ccc10687bd0026175c39f47bd8a8e175c19987bd12ee368442747bd8026006c3dcc5e90ab20c5c695473f8bda1ca432089611e121ed439f454794ce151c39a87b9210224423dcc329210228aa3dac55119a1151e3da8a670bae1cd42a3891119a2154483c88e88a8f0e2453380130bda1c8c38389ff066a0ea42a38cd10aa226622a3ca4d134215442a382350ab23f8c53847b5841a299c14687350aa2334452b42118422286a3d2c335131d1e3e67c82ee8f130c9456f44df851a0ccc19884de8eef21a4194883a89bf442c47b429f9426286c5058a1714ce137c508420d874a0a7c240820c853f0e94662829e8eb70b14543458f94fa1cd453d429f80261ddc1d280990eb6420400d85e90b1e0c5c14f8efc8eb7093c802898e8b1f0a942eb85eb0e52188c3ad8789066223f42c7843511e11e26533834f0e6a0aea3c3c33313011df618b88ae8eef0e9424d820c8ed71d8c249828d851a403a3b1c76306660cc441c476390aa0cd441d475b8eb623e4198890c8eb70cd4199899c8e8b0cd41998994812f037c04b420b986e082c3a245438ade150c55a90b9172507860f085c88ea714e44c641e183c20e6213ac3b304fe09d23a7c4a121d51d3646c88d711b61cd444442cd972214e45cc405980b20b3239dcb8b086a2d5226fc4df0e751cfe4af86db123d1cee2ab83dd086a32d239cc3dd06791c9e54d8a95151a1e3454c4495963214e4589444d892a2564226895a89131224393433d991a0cf436d47359c823ffc36d4445888a120c4774705a0b2261a34bcbb517211256223844512cd122624a848911251a168678861091a278a14fcd87042e0a7c1b446659e163b740a68df08c2718743fb45fb8f4a33522e0c41500ae029c20580c11b15121e84e88aa837306e4205445fa1fe2a52221c54b0bdd0be617c848686ff117c2218dc483ab0dfc0ea90aa8157066405580bd205915be5d08c4e8693171c1a44563817e03042bd4547a33209ca2a2c1bd115114d65b6848f16ad14961f483ce8a332f644734395872a0f4a286ce0b1e42) (ReplayFast.packedGroup 6 0xb6603d877e85af0e2c23142a3855e1dda14fc685066241a2124c999066a242a11cc29f0f4507c60f880911ca90846582821083cb14bc3b641bd89d20c9a039c44f00e5059e281902282673fcc33b83b300a6008435c80510c0216fc02a847518be1c5c1248ceb19ee008c2ff841507de33ec61883f906c2329c0c28955047224ba065c0810195031607480c482070d6c0de40fb82fa20fa073ccbb128102ee0ca9037033101ee00980fb005e434c39186f500f602ec0738103066e0a8c86987290c4641ec19284b71601040e86987230dea079419287671611039e88e80e721a61ca4311832502cd039e1928ae2817702ec5f190d30e461bd407d80e7020604cc1514103864a07bc3cd8aec81cf01ec07d802f064a2c4476d8b0e80f701ec56c83b316fe0afc8928528817702ec07d8333064a1fd425b8934817703ec01780bb0206039c14f42a3864a07bc106c79b15c9039e86980e70e4504ce37a813282070a7c0818325066624ba081d0d30e461bd440587f3099e0e2c08140bb81f601ec15180bb041a17441f087890926045c0f782d681770a8c03d80fb041a1fcc05d82af86661ffa151c0fb005e0a7e1928333127105d600f817484cf2054629420d8a9a0afc5bf8ad90f0a44943e781e78ac20d1207dc01304ce01ec12690d30e461ca437a87070c460a8c07d8a6719421e6c02681e708aa08345258a4f0ab212dc15790e4841b434c39186f519421c1c26e87290c460b6410641e7a1a61c8c37a879b0e421ccc39486230e0e174417787931496293c0f384bb016a15645709099035e162418e915281f70a8c03d8267053e12ac07d89d3069d03ee15180fb149d0d3e86987230dea299c8ca834e854701ec151826685df4654177907b14a50cb615f86bc85df29f412a8a5a853f434c39486230e461bd41518a6709ba328414f870710160b662ac854085470afc2a690d30e521af4533429f920e0ca450f4267805e099c53c84b714dd099e64d802f0f45059e583907b161d04ae83d8a6680f704ac03d816700820cc486987230dea0c940f7879b1381039e37a81ef09e613dc08880e682cf059c03d812b04960a7c133899c853f2f8c15c4167825601ec02081670662434c39186f503de1e6c27984f713ba0e2c42c416782ce092e02090d30e461bd46218a6682cf01042e88995132e059c2498854825700bc80b802f0f9901ee009807a815714ec29e89fa80f700bc03d85d102560eba03dc0ab00f6092a133c4b91331092e582899c84170ab44b241338716099a081c5a31a8502ae0998be301561744017812b11f502ae5f190d30e4600bc055849b0ec617a418b802f06a2040c76c8f49091a052c2798998820726b40f78102826700bc64d90d30e461bd42e8820b201a04cc3a2828d0ed6059a105d0d30e461bd447d8331190a0cd4146838b120d04ce39b8d4d09ed04ae8108a6682071cb44cc40e787123322055cbe311f5026663281ed03de3392044c21d1839017e151836880731c5c19a8736805f00bc3da8132805f040c09982ef00be17a41f2805f005e004c2f4831b0071017e08184ab13a60b6401780e70b9a17a4099855100be0e0c2e285b709ca04ac18d80ab049644ac09d809880bf040c099802f0bd20b6425580e7075202247ab861d1eae16dc2a885cd063602ac095829f049604ec02f412b841604aa174c0df19a50b661748102826700bc386410b864628ca081c02f0efd02ae18d813281330a6c02fd10d04e500be0738411005e1384840850f19a23d5c30385ff072e0e942f384e10b9a022431c859f020616640558192805f104402f83a50132154416c802f010e451a04cc05f082202640098be3021608d611a90688213170c3eb8f6e80bf104402f853f02121b9415280130659042602f80e702120d342a881df04e504261b4805f0aa2004c2088109057e0a94196c33705f34264533420d8e7e29f2084c5cd041a2cb202fc41101ce004c02f82f9054a0d8c1858109085617a42558069065904262a4880320fa33740848c2d09e203f460642f980262a4417c842b8f82042a17ccc9b0821017e1b4841101ce004c02f82a50bd20cb417c9099117d0cb62e885eb0e52188c39186d1085603ec196844910ca18fc4d24449865a27a202fc5491cbe200c83e8cdd121e17142db8c2d061a017c606442b8ade162c18341338b8616f409944118572104415f80130f023b6c405441181ce0ae42a8827306d20d340ef43df895e04840cc438d864a0cc442b410b9ae2042a1a7c5d314cd0ae647682b8864f0b543bc42bb9d4e3ad41138dc4853f44947ab81f30536092a10dc5cd14b213fa106cdd30049042e08580ac8213104427f40e78212004c073821b01322f8c50c8501041a0c945468a951a5a41ea106d0690419086e07383270576154410d8013069e117c6688325053d0d3e073801304360c9c50c85010212006c1ad817d0be208341a78729064a0e2431190810e4d0d3e2f887230e521cac36886230caa08341928a8f0f622a3454a87b30f1d0836505820d14250c9e00d853f0577039c12d421b82121734255821b069e006c073801301f61182085c2bb064a0cc4582810b13821e344d942bb94ce0844193878d0575086e2a885470c1103ee76d8a6681cf03ec10d80e7046b0c9424440e78436042407384df01f6004c11a82ef8a8e))))) (q (q (q (ReplayFast.packedGroup 6 0xa3c898404781fa3444689813f0f06030c78081810a6a3d7c1be91590e02148c796829d008e3d4a1f1c07502a63aac85186be81db03b47808f59007a01fc03285350dfe3d7c8458cfd211e3d4c147913b1ecd0c8603a81531d561afc070806507c60c8485144c19eba3d4c35d8cfd002a3512190c1b11e0202040da8f59019e015c04381a301fa0b542cf812306da05f413e8f5305160c840b78af109463d7c1be8f5d084e18820b7c4bf064202040b78663098109f6122826304f90f8e2e285bb0d7e3444689806c84fb0994457425387f6433437b418387963d7206ec4191ebd00b66888d130c11000e1e48f5c80033d8400084c91e1d00060008f5d0006395c787807f00d63d8420e80d7034600b4062908f07c637d407881831ea900b60168f61083a157c6fa80f11eaa09f47a982530d921b1c845914b215203747af837307ee311432b847f0acf3c04232c7831dbd03767b0846501ba2004796446587e60fec232455f805a3d8420e80d707c61b2421c83f307ee0fec7af846598163d6a1f1c075017a18ac5c483478ace1afa076c5f91eb500b60358f61083a035c7b380ed1eaa03c47878df508ca3d7c1b983f7087200b436486c7068e452c1f144659ece03b47aa80f11bea3c3c0358f610ade119433f86c90ada0d1a232c0ed1eaa3c3c0788df51ec2107406b80c10abe11947ad83470d9215c621c83f319610d1e05e908b0c560d1c5c48edf0acf054c2b3456f9e1e3d9c03f8f61018a16047b240ed80fe01ac7b082830b0a0314787400380023d740018f5f010a3c3c0778f5500d63d840768f5304fa03140c1c5871ec903b607780ed017e22bc1328918813b203c7b3400381de3d547b0841d03063c3c0768df500d63d8420e80d70d8a000c0778f5501820a0c13e8f671ea602741f58037053902760778f5504fa3d4c1418f6701da02744a288ae800300042b78ffd1ebd15be7b0841d017a15bc36486c70c56452c85485711eaa03bc0788e571e1e37d41fb862517123aac03786be8ae33d84140827d1eb215c472b85891eb62f742c5c3c91be9162632786f7094605f43818f008ae33d4c0768df51eca08ac7968265200515be7b080d708720fdc72b80ef03063d52000cf61083a000472b80ed01de3d541298df500ca3c3c7b0841d01ae1b14001c0030d6a1afc12ec7831e01000e03286c90d8a18ac075800314e5094e0c18f6080033d8420e80d700fe000476f8067035a15ba000c0011e1d060e6388f64800301fc7b0841d017e060c0758065000237d40788f550ae23d7c174824d04ba094c79689191ea515c60328df522b20f2c26a845f1eca17dc020882c83073d8406b86270d8a10e41fd8f5b078e3d8c1e48df5007a060a2b7c6710d8a10e41f983f70ad70fa47af456780de3aaa2b0cc7d18f618222a3c5cd20ad15162b98fbc843b3a9c6e2821d1d5d04e609c8b4a8207040c2a245438b7a15441d084fc840b00941028ce1047d11ee23d82a6860713d4328830286af0d5c779454192ba006c429453d9cda3ed470583ff007a107404b43cf88620f3a29dcfb518323ec41748e6c8a6b0dc41fc86570cda0252289c02122e10c562f4804100160c521f1c56707c5143e30e919e8a0707e42808d0480bb01740fb45018a022a140f789a68a032a144fe44f791fe34fa278cc8f05430f1c15044eb83c601ea274c5a5099d0de61bc8a7289bf212425c884689b306640ca80ff22b512c63a88a3d03d6272a081c6ef020606ec5a241398ae206ec09c8b46895344a423a44939942299a247cba5001605b2246c87907a5122624d83b888e714bc26d851288cb0fec7f681a688c7049c748446188320fd435241d381063202064c0c903a5117e0a08143003e02f47f942cb819e0b2a1c2cdc310120e144f781551b8d0e1640485971b690b2e05e82ca82af034c6b44077999601dc1c2814b02ae37341118dca870b0e146fc82231c0101de03b814b02ae3752225c1d71b0e09c2224cd9108e504862f2856a80c70484031442b8b0a0cda213c4271eb910463e1855b0ce50f865fa8f231e52161478b43ad893a40621a7c4b7069d06de2f381b687470a9c1f383c105550e1e0378c0c870707b40f7885486c301b4275813e865f32b41f7429f922e28c4199893e80c70eb403141b79faa03f489540a381460e8c6514193819e03442be40aba04a29741dc401b8016006a04cca89066202aa005c013036e002c1cf80cd036e12940668c9b070603340db800b01321744258829f0bd61c8c37a819314ce328481b8389032a1f4c142c3b30d0102662588731073e02620c9c28514cd02662588099032505a61cf840c813341246a0400b819a06dc0058b59014a12c40ca80ff0aa643ec20a400b8016299c0568099067241da04cc361001602b4533816901321c8c869409989da1bd404c879a82d317c42ac8168850b3b6c056400b819a06dc2f483f30962152c0be831706ce0dac81a832f169e1cc40d981b51b2e436c8bc90a5047e00cc3048387199a34a46578c9118123564688828501c2002a1e0c4c918c90e0e2f4881686c3326c06641b7836e01ea1a8d1351402064a066c01b002603321a4c3c106910bbe25489d2819b0ae4869872905de154c3c080cd10160bbc2a9832c869f12e44b343279676300c37941b783c617440db42ef8ba20b640f18013036d) (ReplayFast.packedGroup 6 0x561ec80151ec100362028403005900267b0808f1cae3d8c1ec80c31d56010c262809d1e1e068c04a80e9038a19ac333866f20ea186c5ba8edf036200247ad84010cfe011c1f5400981d2131402181a3038a19bc30d866b0c96199c04683d901863aac000869f0cfe0024006804704f603aa04ecf61011e395c0be83d9002a1f3c20190ad0aa600b200acdf501ca005204ac4c701863aac021836d06ee0df47ad8f5d08b611e4058408f81863aac001c189000501160618eab007f061c00140159ec63d7c0618eab1bea00fc0218f61098a1074539918d0c4e18bc355861b08720fcc02380450029011e3558f5f085a10bc7ae8f6708f2156c1dd40459ec63d842628df5083a010c0618eab007e29cc317861b0ae100567ad8b2307d23d72001c0031bea03647b04003802a030c755800301ee3b7c07c8f010362011c7b0804500023d941e68f0f1ec6132c04785810b0e3d9c7aa8209052e3d7c0b782c8811f3d8400a83c91eba0f347b180db1e1d000e047809507aa030c75580450086000c04a82a91be9025600a83c91ec2023c7b180c31d5601140218f5d012a0474326861f08f2131424b40959ec2011c0478003002a0ddc04a83f301da3d9406f85810139037e7b08f5d0836037c0618eab008a010c21f86c90de21b1a076c4551ec6130c21a815e812b3d847ae808f1ec6037c0618eab008a025431d861b08d23c3a001c08f1ec2037c0618eab008a010c7af83f7012a18d4325811d002a010c0618eab008a3d847b18f5f07ee0a2c6fa80df012a18ec30d84190872120c6858002811f03b46fa8f6101be030c7558045011e010c1bc81b70cbd03b61e680159ec23d6c37b86350c96010c3508df501863aac02282531ec6005422c80ed0236060c37b86350d4e422c31883fb00fe01ac12e836f17a2069c1c8860f0bba07a429682d115f903b60618eab01ee03e42b340158dee18d432580df008a03b400a811c84a71bdc31a864b01be116c36b801501d9011e7b080df01863aac022804304a63d8c0238f5b08b61bdc0768635002a0d7a023c57f1ec2030c7558045053a3d7c1fb8419008d0a7614e858b01863aac0228043055330bc145429d84a6030c75580451ec23d7420d8f630afe010c00084c5231a0c046fa40db81be010c2658a7f01b61b2a12ec41b0539094e12981830afe3d840618eab008a106c12e8f5b053b0fec023425d879a094e2bf8f61008637d45c4862f0c3619fc78740d99e1e030c7558187099203620dbc6290a621cba0cecb23212e1b5a0c5c47f08c904d609a83c709a904d67b08f5b026a0f2c20e80431ec237d48c3862f0c36130c0c08f5f185e1a920c0d187140a118209acf5b1ec6030c755845b00863d947f780131185030e06184d5036d048e72b80011a260f247b2825d1779030e0db8181036e130c021817d0186395c02b818b1e1e3c040ce81351eb63d8407481c50cd618ac8c381231be904d60618e571e1e062c780819d010205f40db84c300863d8407481c50cd619bc315861b04a63d74035841b0dbe04d46fa8def01ba10fc1548f2d00b23d5209acf6104a63d7420d8f0f036e130c021817d01d200041e681351ec5094e2c580c31cae3c3c0c58f01033a06dc261804302fa3d8407481c50cd618ac0008d111a2637bc7968409165903761f9840101ba10e206cc0d900862e2431680db8c2e1e5a061c0db01863d6c0be81b71bea130c7b08f65007a0364021828b17120fcc1fb862f1ebe186c6588c0b082e3d9c2c0843e81b73c3c7b081b701863d6c06d8001079a3d8c0be84c300860f247ae841b026b04d43438ede826b067c359847d026a199a061c0c301b7036c78740c382fa06dc26180c31ec60a741e58f611eba106c129429d82fa010c6fa86a11ec1030e14e8edf02fa030c024804300020a2c3438df4853b01240be82d50d6218dc14e80951eba0fcc1fc856a85ab05f40db84c30086185c3598f0e853b333c7b0428b9712036438d427b84f6035209ac6ab20560edc00a813484fb37d402180011a2618ac5c48e57110209766f5840901cd06de02188c48303126c093404380863c3a07ec0fd0bf105be12682e882bf2e347f78518808f037c8468094808700040218df5008e3b7c0a386af1d55048e0008ff281db0fec1c740478f06010c6fa80471d560554070cf6301270f347ad8f011d5605fc1e58f61084e03a426482530766395a023c0431bea0004343404380ea054c35f8eab01fa011c0218141027e1e0c0db80d11e021b348ac8f5b1ebe128c46e8f608087011c03a81591ec6054c75586bf01fa03847ae80931e0203b4021812708aa11b47ad836f0246015c72b8181071e030e1fd8f60808706d40be80d11e0203f407085f91eb6010c0a083050bca030c6cb90a10942395c6298ff10a6a0fac7af40c39e02109c235819502fa06d47ac80cf03460384032807502be030c13e807503a222bc1318c1a82bf11547ae836f00863d640d180e100ca01d437f84c109361ab413e8a6d0c2a07441c981ef1e5903b603a8346812701d43c186be808f01d40ac8f6302a63aac35f80fd01c2344468985c70b7617141908e57007a0f8c17d82d51eb217e47ad80471eba109c076825d034603840c0809281db033c036409382be3d6401e806501da024c061cf53051605ba049c07f048a0a741268f670126)) (q (ReplayFast.packedGroup 6 0x7bc26786f30dfa1a4c319865d0cc20b84172851108e608bc1188da703560a3c2ae82b30292004204bc03f0236141c80c80970c0e15441cd8573017214cc2ad8ef71c263f340a888870346232205ccac117662eec29781ef01f22cea04bd00b0b6a00fc283901921f2025c6c383370a66308c4638ab9040e3c4c6fd81591ee9025e80585b521f21bb4126803f0a0e05f480c8097017203741b4875f067203dc5d184b7175503de299802701ee2ae205cc18f070a231201fc5072032402c2db80b90c0e45ec0d9803f057e312c38289750aaa06dc29481e3026a06340c7914300ee0da408288c9067214bc1934135857e4064283860722f606dc294813518d503de26380f6836f0ecc3608278807f141c0d980b90c0e047401f41b3817e03041619112823b141c7f980230fdd00fe05c8607201616d4419859b058600fc61683d6807f141c05c8607095e166c161900b203245ec25585b7023606cc72f87e5023a06dc01f411d8662217201fc825023a07bc01f41b7a14630320d9c507104502e62839019017243ac80585b51a6a0bd44199019017206cc01183bf1fe61eaa0d9c07901a2191c816801f01fe2afa08ec14b0eaa37e410389ac8237141c80c8a0f036629a40db917b023a15244cc8a630236299a0dbcfef036629a480c8a0f040e43f40db826d038a3dd4772814f1e2507162978a63005e29b20dbc1b314d2402c80c8a0f040e43f451183431ed63da42978a63005e0dd44bd849114a106ce80c8a0f004e0d0c51141ad9b0630020d4c3331241069e199896c834707bc10385d8833b045487e40e981d221720c5c249066228b20c4c1eb13c904be11a8ee10f760c940974187864a05ba046c08d1d95060e30390388303299c009879a82eb309c5e9416f912612fc44a415f8b6e33d2083c1490ee103766bd844a80ff041c03f405d84d21804820805d04d644140d9910303fa037479f414b80ea11c205cc0b906b10126024825c828b01048694123824625ea09ac2610b35048e19280ec823b35ec2198b7e823714bc6c480f995fe0b1207bc3b51ce503b657984bf15f50386295854905421c22015c117005633e206fc2d31209025604a849d0ef5025606f809520d9037e00980df0f4216f42a487750545037e07080df21f9038615180ed073e129407040ed828a12042f887230dea43f4275879b21cd03ae423833510b903a619890fc812b126c46980e9012a12e41d2848111622334256854f1a66121c46540958902004c07584b90e9223342e885eb0e421ccc25d87230e0e1bd43cd8095016a325c5708251086e072c18e84bd0c8903ae25c88c881d3120421a8013012a12e446640e589d61e6a070c38d21f9037e1928898818b079457f8d0e812f41641b4407f85d6050201ece8109fd00be2bf8093152215242c9829700fe326c2618ee109aa127c01e8711005e030c2bf8093152215242c9829700fe326c2618ee109aa127c01e871101c200be0178013224209fc7da8e0b1efe3c8473680e90cfe0194041841d03461b2436286710c56074c1438b8900063e7c28682ff0ead00f62bf824d0582049c01e802f0026016413f853b20aa14f201ec127049a15fc4298eb9083a1d7437d801f006a02a47f983ef018636f475b803d07ee025a03fc4d5093e01fc29f831a80ff135424f8c9b15223b8404987110afe049c18d836301be001403f80c509ed038630c89c7012210a2062c02f0026448413f8e951b8a3b0c7588ebf00ca0a1c06240df87621c5a049c3a11a66024c34840dd8a8627c206dc50119dd011e1c1804681b341741d584130211030e42983f0816304540898a0c813b299c0098c12812b15646984093952209fc2a48d1521620e04246408f827e34f2046cc3d1bb50116022808d03f20c6c7a5408da0d612c415889cf008a0be4835404b83da2662023c86303d621da022c099139d010e3a98984807f2ddc4648491174d00b61b5840f06cd00560018dbf063100367638fc71dee3efc7948e751f9a052c0d684c70029002605f82972321000e78780019ec2132407480031ebe108c0618eab008600047ae80091eb6012c1b883f5030210e46fa86c907961a9c4148f62801300047ae8045024500060228e571ec2132407481a300063d7c021800106e600347ad802d1ec611e43db86b12116185c3648009053100360018f5f06e63d8426480e90846010c1fa8181087237d4364800d21161eda016c0451cae3d8426480e90346010c00083cd04fa19ac3648009038900561fc86f8801b030c23c818b01c100260be80dd1025000e0618eab1e1e000c01f8e568007003478780c31d56010c0008f6101d20f6c0688003034613240e2817d02fe02a40ba8f008007000c7ad8009008619ac31591871bea060c02180031eb619ac31591871bea422c787800901862f440c580928007030c75581710006395a004c015005a00241e48f5a8013011c0be80091e0206a40618eab01f23d8c7b086491e1d011e016808f1cae005402780091e023d8c0618eab0086000405484011d263d847ad84c508b6023424c85e9026a011c422408d81863aac07c80430dba14c436b804782fe3c3a016c08f1cae00540278f6301863aac0008f5d08f200b405483f308023d847ad8bd10d4620ba016cf631eba030c75580091e0203e40478e57008605f40ce81711eb5) (ReplayFast.packedGroup 6 0x1f42062c72314ce1c1c6c640ab903a299a040c081015502e608b8b80815713443c883230f15020e3ed83250f4d02060408083010b127c006408181560204041c7af064a1f8a040c0b90102003424e84b50ff1020612f800d09020204042808310321b8c37483890c860314533881d0f4e09bc64787a8818b021404088190dce1b4c3a383250e8502e63cf83250fa102ae40684bf100d02a6125801a80fb0d343b240679f7a3bc47368f891e423e941ff8fb500ce067c141807c814f2ba41948956812f447c1b5409198ce31a4304408d839e3102045c08b0a5e14cc470408b91be14e4472400d801a12e426a812280ff319402381bb0e6d01de10f915680b7427c03f85c88097049c01fc3b309b1009e1238368801b14ac006401186621c5a006c00d2032022c008869b1b06050407c8027007e0e1487e403f81f24064006808b0022009c6c181410d360e1401f808b002207e4006869b00b6406442380a702321f5445b83a7089100fe07c9019001a022c00881e3026a081c0138d83028207e46bd869b1b4e36e47568e7b0d1a054432088c9014e244c0f2402783c601d409a8207007e1c92008c00d01ee003480c80270352009c80c800d0022144c045805b00961abc87b80bf0182444c06b827105360da2025c2071fde406400680110a26085402d80770116025c048808d015237e40a78dca804f3fbc80c800d0022144c10a805b00ee022c04b8091141e292453182070a5e012c56c8a690152009c6d58a670aae0cf41fc80c4804f3fbc02d9019011600340488077012e00442898215141e081c0258ad914d243dc1b48339004d02a60a5815102b23b2a025ca63009602e46748f32802340647f7800d00b601dc0458097012200444b68a65175e044c0f7818e80233fbc00680111216016c80c8a0f040e022c03b809701220e1403a80b901ba1c5456c8a6914c614bc0548233054a1c0c1b440a9a032283c33c86330db6299a01fc52f0cf5004680c8fef001a016c03b808b012e02441c28075007e0634089820712d6361429788f500222b644b7403f831e00fc0f780dd1576081c7478ead029e39ea04bd0fd108e232c45888c9014e14bc56c81f110b902461368bc92146050422f8033042a10ec499890b124225b44b5820703de0d0c797408ba01616dc0458f570151022e0068167024e01dc02d9019011619a40a080ab01d20924048896d066a279a048d04f0226024404b853316bd02460898005012e024429989e8815740640458669028200340b381270a920a441c280ea8117402c2da800d02ce01dc4f8808b005e12ca045c00d03ba402c2db855109fa0e5c0b38077203235ec006812701160e140a180cf01a201e42bd84fb015606342458673082214cc1038f768157069c05580af83122992055ce8b040e2ada045c5510b6e117c13a827f01160da40828815228501de03b815f201501de006901900ee1a6c0fc8d830aa6050441b80a7070a014c3fe827480ef00340578077024e0144055407780ee40640578075017200fc22f800d0772049406b854b0d5203c408e4125919619cc0c740b9941e29944cc90bf14c501de80c80af00b601dc0068ad90aa6029c13c90f70fba0ee405c8333141e299452887eb12f502e64858969124225644b790c512d502be80c805b00ee0034057909f1792428c652843b121624844b6896b089a0492057c05b0152406456c80a700ee06dc64e8258815300340c54077a0be10cc10a8d7b042e361c06e8f31004200cc05f80a702823fcc34189e70172266202dc00d20320ecc03b805b086608546bd82171b0e008405f80a880ef402c2db8cf5015e3d5c0bd8e7080b70ecc006901900b61a6c6c19087028201dc73880bf0182444c1c280a680ef40640a086a900ee029e46588c90a5e06ca02dc3b3001a016c05381b70772015c05541b7801a4064093838521fa221c42388cb119222dc10381ef02323a5a053cfef076640642e5826d0282050c00f8035017a03440538079225a154c20383d080b70ecc00681b700b6465c29441b787660f5a0d9d0fd110e232c4648011119d069e6dc8ead02b23a3a058c83d0162247c08b890081c7061c87e40a9814e038c05441a3857e0ae20c7ce8d1d4a053c73c418d941e044c49041358352283a07cca65001a069a07bc1a714c9003607c800d106616d4805400d81f214ac0068a6520322af416788cb16ba402c2db81b301ee2de408b811b175e152468a83970fdd046e0f7838b05b61a34347863d060503de07c900b0b6a14ac0068a65067603da07cc00d01f214ac53240f981f200342e5900b0b6a178c7238bb916ba046c5d7853903de04d45db4189864a2bd209acc6f21d210d45d4411b85da2ea425b8b9e81f3003480585e301ef0cc44f3403f83de0622006c00d007e046c80c833113d226ac0138343136d035e19880b993d226ac4f285330021025e7628e83029e3a52006c03f0236141c7f790190b96025c1d9845f201616d42db8e4701ae03dc1b480f104fe06640c883011eae060c29280f9017214cc2ad800c81f30f3c6b640f786c606640c8881518d5035e80585b52032117c28383b3007e05f435790f701ae0da42b1833921d203dc07c877522b603d419b853307c20d942ad86eb1ded03e60f1803f0aa20cdc1a9816c81ef09e413382708023081c16785df09b6))) (q (q (ReplayFast.packedGroup 6 0xa600485cd0b96010c5ed8c37183a352404480090b9a180c0e780288087022c04180690b9a147c60e8d951b3e01941138d651a0a01840468ce1008636046268d730102327a045c06901163072040c3fb03560202045c08300d20f4c0308089844e3412041c06900123522034c0690b96002418b911f063501a600480691a750186030889e80d308b460b80090c0a1734301822917f6073c44f808d03f2018420a8be90f92303c0eb83fb00820562023c009044a088c60240438012173430181cf05e6075c014c7c903f100263b4800880330ef434b4009801200640098d648033006400485cb062e010467180470b960c5c2e682f3027e348400f8d832002022468240198b9e00242e586050c06046400c831706c601040a28ce30e5219f402181270ac201a40d88cbd02fe134c01440698b960c5c16e82a50b5616cc64f830d020e080c11940438b960c5c0208ce30c0a173c02190a50362011e64f812501c5010e2e583170082338c08c85cd0126360c0b9813b0eb2341464f8125008d00666b280410122326c0a840098012172c07186050b9a173c021801903f2036c280806917f605dc02584d910a63172034ccc30b960c5c30285cf02a604d462e81b10276029a021c00901160464071806902be010c0418367036a042a021c5cd0b96173c0718a8917b6046430285b3062e0d8c021917d0132012c0a4832502cd02662e685cb0b9e0b340718a89022e181462c8c51029e1d0463c81771fe60c0426c84a10186028c6368c7507f60562021c5cb062e17342e782cd01c62a2408b8605036204ec8528495024e010c62a816514ed022e2e580e30c0a173c3018ce31aca049418b8c9f036204ec852812710a61582004c5cb00d2173404585010032002406a809917b6043204cc0690c0a172c2e783c309a61d3a045c5cb01c618142e7808b0902135c2204009803216bc2d585cb01a60a4c15b800906360452045c5cb01c601a430285cd0b5a173c301809901ce360c3608c01178e04fc04588530239026630285cb0b9e134c2508d0080d3172c30285cd0b9e02f406080f101de01a40bd82c3057a052c04c80e30a02330c5fd813502a601bc62e40998b9618142e6860300f610540c48047013218143018c1d19c6366c0a9814d0ac203f464f41898b9634146778041062d05ee07880bd01c6172c18d8ccd1e56054c085806f2349059e2e685cb162607bc51840438b9a172c021415f8b9a16bc2d585cb026e4194164811300122f6a0acc5cd0b962dba0a8c5cd0b96123a0a5c5cd188e17f40fc41498b9a05245f88bf717f620443a041498b9a04d46418cc30292204462c41358b9a173c0a9814d18a206b4643410b82163242092c6050c0605340a38c1d21ee158206dc5cd0b9607e406d411d97da053462c40918c0a17342e585cf0c06049c04841198f8e0b2a045c5cd0b96173c64f808b18a104562d585b30b960a5414b8305153e1c7c6bb41138b9a172c281410d8b9615cc38f8d9e8217069460441058a023172048c541012104061f68b8e81f3081c75740e18246117402087ed04aa032607c832b0481031e56f8325148d024e6c1807a80bf0a5c02f4059864a0cc44d9403da1fa241c08a8a46801f1524548800f012601640b3803d01922f1c10d403d818e00f468380e10f95031e0078549007a341c070917b005e00340638505079a16c410840c9801e0ae2063c03d1a0e03840b3800f0cd2152406389d5207610c4300917b001a03242f98105000500f6548800f0a9200f42ea89d9191e41fc1d481f6807b152401e8c8f09c2044a01eca91001e374481d4029869e25ca007c00f0b6e402c2a880290a0a0f340f984e1121e16c408c402995220b0400784e109c607d427c811d1481003e0078551007a457c27f82910126042c81d8a910dda302c8cb8204801f154427f853f0616457c148811903e604041888c7f1fde243c1e3800320762a441358193070e003c1128028820336942a884ff22be0a442e685e5072e1bec3448a9107de09ac10285c9020204340c8411d9bfa40ea08cc02f0245044e2f1852b078e149a085c02f02ce024c25941058af2081c12d405980b203bc616850480db148c8a2806c81f3042c50f40f7897204ac52440eb8a9e3ce2040c081083d03a604082b48167179c89980b30a4103761c581ef023616942d384f51afe0b5a06bcc1120a502ae05585948193114c2e680c9117103166d98a2481570c9419889b8814f4294093408b90a601042a04083a3260ecc000836b057a0c047f9802300a2020c3038553033201ec1d983ef0e96029a041c3b304ee0dac15e8ff300420a6c1b340018a7e17d463f8d070b6e00041b58d87057a000c041845f04fe3fcc7ab8051043e022c7838ed9028e3a6a041c53f18fe341c000836b0626020c6c38003044a373c2b98e0d0156160470340ab97722b2409888e48107361c001850b044a15cc706403b80763e2c2c38fb6807716042c18f848003341c1898ef1049a0d6c1b58f21057a067c00083b31fe639b401d80511d7a051c0e1400198fe341c1b58d871e420004189853f01061434103888b0ab61512041cc7f1a0e14fc189850d11ca238c2ac85448103020404180ab0ba20202055c5ed00260202041c0c501ae1c8c38380ab0105035e06b832503b600bc192870e81af1f8401780ed096e) (ReplayFast.packedGroup 6 0x2d6202ec1ef00b5007600e805d0036010402b855300be1f0c094887a80bf016c00d81450e4601040f784f280bb015c29f805b0036051439186f5008240c43d6405b80360514394804100ae154c533805b065a006c53380570082154c09481da80b7006c0a287230dea06040f1870714ce015c26e804119420e24087877e80af015c054804b0e1a002c02081450e461bd43cd84ed1e7a0ca439b8c9b096e048a02bc0a91345015619281da809b01542ff804d04f20ecc02a85ff009a09cc89281e6809b015402b82bf056e015464d80a50766098c19f83b305560a9c0268fe70f0608ec11e81471189013615381cb0096068400b84a307b605c466f83ef0aca105c1f3813d069610941b6806b0992013414480cb01d9015e30085ff0ad241040ca405580aa09fc3008369076602ea02ac23f06b601540b1802500ae1804135805d0329015e1ec856500d609341a2828120de015c1ed83e7082e10bc0d780e90b0a109202bc601003a02940cb8c8a80ab18042ff8c9b049a0d6c05d836319c20d4423d80a504ca0d1418f81c918720cfc308906f00aa15fc4a580e908460f1202ac1cd0392372420b80630c89013e2a58080808b332c116822919c236da01bc1ef146d0026004805a80630024197402d801215d2013c0091c8d008e07d8931022e240a00ec84d0039007e2f086e0803b012c00e82ef003d00765f1801d174a006c06c816c803f048c25a8be4803b00742a985ef073e12b414280b6803b12b4177801d003e152c3e98ffd125a07e4033401f8012008c00e805705de0e7c2568027082634cc2a780eb111e06e402a917901a6034400f802d185212a4334917920ca119c17a8009061a1c041f3820108560d12016c54f08260e7c256816b0f3a04242e04027803a0e7c3408023003a017c02b839f095a102c0b485ff005a00c462d8087008a07e415c809b014201f41cc8027037900c600485e7073e021c2568d4113d6019402782b8805b0e7c256840b0046007402f8bdb07ae0f4c04a807901a60344832801f005a119c1bf402d80122f6c2ff850d22e607e42944023803a008c01683bf0729008e0118035006200dc00e82ef095a152c30981fb00cf00241d18608805b00b42a7839c805b00741cf84ad005a1a04205402d83f61b0c0338073012a113c0118035006e007402f82ef073e17fc202806d17b60f4c1c0802d00de3d2c79083c11f6901be17b8665009612dc632402d80122f6c2ff81d5008a45bc04d802d03b20bac33285b118c901b60048023006a00c41a4830880cf00741cf86810819007602f805705de0e7c25683b301d610340369179006e008c0fd8ff3017e09141cf83b3081a45e401186c3189212b48008d8b1ffa03ac22180b317b603cc033801d174901b61d980c11fe60f7c15c405f875a1c3202bc84d00ae0e7c256805f07a63ff444787d30089017e25683b3088603ac022405780da015c02883b31fe6110c3df4057801201b41cf83d707a6119c7fe8431037e1f4c0b48aa7010e015c28d805f0aee139c4f5837a80db00241cf84ad08ea1b0c2dc85bf0b86171c85b87d302d20ecc1e98dfd0786147c6e4806d1a79018e1928a6c80ab171c2cf80571a81013e031869d05f9007e037813f08a211d200ed11b025e051439586590082015403d804f00120e7c1d984ad082a17fc00e8ee10886020c00f8075012e0da417382f1206a078409180e30b863504088815d09921422027c0090766015403d84ad073e020c010802300a2013c23b848908ea1e741e585b90b86171c0b490b722f2148406980d106c2084c18680bb0a2d007e800836321ee0ff409b801f011e11d2041c3b30aa617ba02ac6c1003a3b8402981450e52188c020808312f601541e6808b0a7e076c04481fd03a22fac07b40898d8202fc044408b83f219a4401850f01ee076a041c6c1017a3b8402983b3064a03b402a83cd010607e40fb84e509fa181c88282b881071b0405f827f00a60ecc04180898aa2077c13a408392fe0da405d851480ab0104611404f8c0217fc33b8055009e105416c408180121822034cb5d116604c45574065801240f40ff4061896e012e0258061001a127c0bc8a5f00960184006849f02f20c945784061841e0cac6e0404b809603140258323041d012e0558061009629da030c53f14ea0c94581404b94ce004e0098eda808f008c80040298aa20066278800c801300a42e686030012014c0fc87df03a209d2004c0190052002430285cd0b96180c02383cd0b360ecc13c8415022614043ca8158808f011c02581110032172c2e7885307ca00a41d987d88097006401480090b9a172c3018d010a020ecc13c4047805218142e7804b0c0600240238279003217342e58104808f0ecc014401980c2172c2e784a10031010e5c0883512f50066023806100ca46242e78b81090a010c4bd80090b9a172c301859b1756168400c4065801217343018d471b261e642cd8d9b0b0e0c545e740618c0a134a023c0290012011c03083cb05be35940048d3b005217342d785ab0b962f6c2938229046e33ba030cd610b96173c1f240479aca002469d8d5d008e00a42e685cb0b0e460c1e68d530446000c11b8cef09de004c5ef40298052011e00482de8087121422b4029805200240218d0d008e3522021c029008608b41108d20808700a45ff80471839)) (q (ReplayFast.packedGroup 6 0x2d5c08b801f16bd006629f80590079004e02f801700ae013c2a38013006201a45c0803d008e2b7c5768331136a15440258019096a1ce4057405f8016004c018806917020004187804b096a2aca02bc031002601a45c08063009612d44ac404f809e004c01880691702015c01f807280af004c01880390b21013e0098031009e01a45c084b916a1013e0278057002600c40348b81086a017a039c0130062463c01e405f8a7200f40f78c6f002600c45bd4057809e004c0188b76809f004c0188069005312e45c04013807a004c08b806a8027002c01e800d09020ccc027806b0026154402b80390096111c64d90110daa1b3c36c86430cc200a400c84b70aa215fc02f800b00020c3c01e8ac517a6369c1ee81e31eae05d4831405f80160004187806d21222b1a014c00b001a120480886d90cc21b3c223855100020c3c02f8aad005201b45b5405f888e00f43a386cf0db21984005855100020c3c00c805f00da12e4555405f896a02ba00cc00b00020c3c00c405780161544000830f001a015c278800b00020c3c01e8927015e0b3c00f863e80af002c0008031024e07cc2bf830f0a0e14cc10a80f91252155c2b98ec68027002c035804f007a00342408013206601cc005803919361b3c39986d50c4618f4006803d0902017c03d8077003e2d6c5d384351762176c2ac8056803f002c36c8661007a0b6c32d86cf0d260034240801e80ef002c000830f00ed01ee0058c9b00020c3c01e82cf00ef01845614073801600f4006848100d6004c81986d50c7a0ccc000830f00e60b3c02f892480e7002c01e800d090201ac00990330db2198432d86cf0d260b6c01e833300e6002c000830f007a00342408c99124a007e098815b003d01ce005803d066600342408c9912d501b601e8da71f9e16a2035c187007901a6042800a809f002c042803d064a03b425c804f0079019e25c8ac080cb14bc75e4063866600f2026cd27007900060058d07001600f4000804d009f0c9419889b6809b002c00080310b22002c000803d064a00f40b7806304b5011e192803c800f15ec1f580150e9601a4003403f896a012a01ec00b010a29b201cc04d004d00de1f58036805b02e44bd402580ea0aec022822b1d31008e10e80770059002600580230062005c02180090f86003c2a6804f12ba00e438b887b066200f414680d7031500260058031004a010c6838127001a17cc00b84810a6614e4339895d09c234cc4f8800910f61c5c156833121fa00f421a85590b1a1c6432a85fb1d0d009600580310086008c00b8025008e095c2a7803e808f00c400b8023008600943e1804713e221ec4ae80650ece0ccc37a8713097241ec4a74065806243f401e843517de002c018800d09021c4c38c90290caa066c4844047801600c402187c3001a120438b833121fa00f410584350e32195426681531c1d00fe00580310f861c5c1568d07024e07e401c8f41066204dc87e814306fd00960058031001e1534027895d0e2e21ec198803d051a11140c5402380161bb400bc00b00620034025849f002e049c012916d047634dc01140258016005c13485b50bea18042ff8031024e00342de8d07079a0ecc27e841510be009486a89d120c21cdc0994025804a0da402383ee802f1804018803f00161804683839b0096003424f8031047a006c15381470476365c0328025206e005a032c60122f20fbc068842d02c24412018c0310015018e2f08131059e411434a8b3f05c5017e2748c9880bb04e4231405b98fe002a00dc4bf003500767028f43044e3e0a00dc4b7118d002e00d800b19360c9407684b90039015e30690d10b1901567348f03030a3ae201bc0371f59008e011816e80833bb40a38f1c806f128c7814031893a0032014cd070051006e037801a805f07e43f2821d00fe00b66db82251d2d002e005829e803b002c57c401b801629aa009c4470095002e00d800b193600bc40587810026326c3bf400b803a002c11c401d9936006e03081228017006c0a287230dea060401685c703c616fc2dc801d0062006c020804b001617a40328a6707ba0c6c7d8402d8036051439186f5008200b400e805d05b200dc02a8cb8806f00b400e805d05b2015c08f85f900b6018c0f7865302461a6419184b9006d015e016801d00ba0b640a287230dea01047b780558712124a005c05f0016051439186f500aa14dc00e807b03c61e6c533405580ce00b400e805700d601540368b1b00df12fc025406d809a0cea02ac01d00aa2b9a035c0cd0082007416c81e3028a1c8c37a879b15ca012c00e8325097e2922033c35b00bd00b6016801a80bf0074064402d803a017c01680c9028a1c8c37a804100cd00b602f81450e461bd4020802d00cf0e2c28e859d013900b600e807b003a01040a287230dea00b40f1820c80cb007403d402d80be00b40a287210e661c8c383801d00c61744032806706462c84570831d0169019e1918b1e80cb0e2c04e406394ce051439186f500820074072405f80be0074063405f80be00b40a287290c4601041838c9b02562e0202fc01d028a1c8c37a82d903c60602016c02d00bb078c02dc1450e461bd40c0402d80ae007416c805b0a9a17a402e802d063608fc1d98677200209e202ec01d00b613b4070405b8a7e015a00ec057003a016c00d81450e46010402e84f30222) (q (ReplayFast.packedGroup 5 0xe412680711856087c7a380491c9d00ae3038198801f00240058021042a3bf2005ce5b1fe5002600583b300a609fc35b4001804e008c002802b0016049c004805b00023af47488533001d00764468d871af60072015c05b000a049c0008e91001e019401640018ce602c4021820700062234000802b1e3500160148026800302c41a0802f0002067400240018002037a007c0010205002e007800a8073000438540378002055a018c001059500be00082d2805b00041aa402b800244ba014c49f0015009e7f7800a804b17940054023893a002a00fc0011175006e00082c68033009c0cc8081013e2d8a009cf0d001500460058fef093e012c00d800b0022381c096801280233c740088fb3029e05547768c491d71004600583b3079a127400880411d7201448ad8d97024e3fcc07f8c530182407401b804a8023002c000849d00220ecc78e8c490f063ae40c88055005a070406f4017825a002a009cf1d00ea054c3f490a31d710046005849f00163ecc09080111d72428c776814f1e3900460aa8f1c801b0004188400980021f0c02e40058fda000601e8333001600c400b800112b20214014400180160024008803d000200140428017001a120401584de8023002c007853f003100060058001061e005c009803d0666093c29f892a8013004401c400580c2002c006800907960ecc0428031002e049c009803d008600e4002800f0a7e27d40fc8ea31d3e0ccc0244011802e004c01e84b9048500260188017007a002400887f3002e00f400f8117055d007e1b480010062005c0938ce1004a0aec0228dba8023005c009880b002e068a004c031002e0024008801f057e0a32008c0170062049c00980110f86008c01c81e3005d00e60058085002e004c3c3803c805f002c0098001061e019c018801700261f0c01e8da70d1e194458e82428023002c0188085002e049c01e800f057e00440174009801600c40428001002e049c0098ccb0f862f84004401f8062005c009804c8033005c1ae803c802f002c042800b003200e400b8833002602b200cc00b007e00f403581170032037400f853f001e0eba01fc031003e14fc21e803c803f01ac005801300020c3c01e846f008e1b6433086cf0032004c01e8031059e007c5c0802d0236013c5e7401f808e1b6433086cf002600c400f803f009f004c01e81171b4e0c940f180ad0aa21ed4025844700da2c5a00fc03d008e0b3c00c8013009e045c08d801f1765013e0098031007f00fc5be4047809600c400984b717022eac0168c60803300c4009803d00322d5c45a8117008e31845af4047801600f40098001061e2ac416788b50062) (ReplayFast.packedGroup 3 0x4001801314d9000e195806f003d0006012800d002e009c014805b084200040a0803300b6050c067821901a200d403c857d0029000602d80050246000425c801f015e071c1038341003a000a000c00107660024003800b04fe400407880370062006c33b8191094e060c00c400b8016008410a80531df9002e004802700223fcc1e580bf0182085c2bd8015015e318c1ab803b0b0a3e22003c009004e00441d983cd0002014401183cb1fe6456c84a8d97017e030407a80ff042a314c80e80068013002402890010015002600080090afe009c00883b3079a05f4007810101e2000c1e5802b0b26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32554 : (runProg 6 (evenMask 217) (s32554,get4 s32554 0) p32554).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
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
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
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
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h47 h63 h64 h76 h80 h84 h90 h93 h100 h104 h107 h109 h116 h117 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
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
  have u111 := (R u47 Z2401 47)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s32554 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4579,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5304,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1957,Z5980,Z1957,Z1957⟩,⟨(R u126 Z3198 126),Z6835,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4799 u76 76) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5403 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2242,Z6172,Z2242,Z2242⟩,⟨Z3519,Z7049,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z421 65),(R Z4937 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1387,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1387,Z1387⟩,⟨(R Z2610 u116 116),Z6386,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3786,(R Z7322 u28 28),Z3786,Z3786⟩⟩,⟨⟨Z654,Z5039,Z654,Z654⟩,⟨(R u65 Z1701 65),(R Z5761 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2884,(R Z6622 u116 116),Z2884,Z2884⟩,⟨Z4243,(R Z7676 u116 116),Z4243,Z4243⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4651,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z976 20),(R (R Z5330 u90 90) u93 93),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1990 7),Z6028,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3328,Z6890,Z3328,Z3328⟩⟩,⟨⟨Z291,(R Z4828 u76 76),Z291,Z291⟩,⟨(R u71 Z1174 71),(R Z5434 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6228 u116 116),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3620,Z7089,Z3620,Z3620⟩⟩,⟨⟨Z484,(R Z4957 u107 107),Z484,Z484⟩,⟨Z1461,Z5605,Z1461,Z1461⟩,⟨(R Z2660 u116 116),(R Z6442 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3858,(R (R (R Z7451 u28 28) u80 80) u116 116),Z3858,Z3858⟩⟩,⟨⟨(R u7 Z713 7),(R Z5203 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1750 100),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z2941 57),(R Z6712 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4286 u90 90),(R Z7742 u28 28),(R Z4286 u90 90),(R Z4286 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4738 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1047,(R (R Z5348 u90 90) u117 117),Z1047,Z1047⟩,⟨(R Z2056 u36 36),Z6070,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z3385,(R Z6922 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z322 71),(R Z4865 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1224,(R Z5478 u107 107),Z1224,Z1224⟩,⟨(R u63 (R u47 Z2418 47) 63),Z6292,(R u63 (R u47 Z2418 47) 63),(R u63 (R u47 Z2418 47) 63)⟩,⟨Z3675,(R Z7158 u104 104),Z3675,Z3675⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4981,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u63 Z1560 63),(R Z5629 u109 109),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6508,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z3990 u76 76),(R Z7520 u116 116),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩,⟨⟨Z777,(R (R Z5231 u93 93) u117 117),Z777,Z777⟩,⟨(R u100 Z1794 100),(R Z5818 u109 109),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u121 Z2960 121),(R Z6743 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4342,(R Z7821 u116 116),Z4342,Z4342⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4777 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1103,(R (R Z5383 u90 90) u107 107),Z1103,Z1103⟩,⟨(R Z2160 u58 58),Z6120,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3445,(R Z6990 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z339 7),(R Z4891 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1363 u28 28),(R (R Z5534 u93 93) u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2535 121),(R Z6336 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3732,Z7220,Z3732,Z3732⟩⟩,⟨⟨Z605,(R Z5017 u117 117),Z605,Z605⟩,⟨(R u30 Z1620 30),(R Z5723 u107 107),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u63 Z2833 63),(R Z6554 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z4084,(R (R Z7592 u28 28) u104 104),Z4084,Z4084⟩⟩,⟨⟨Z859,(R (R Z5277 u107 107) u109 109),Z859,Z859⟩,⟨Z1893,(R Z5863 u117 117),Z1893,Z1893⟩,⟨(R u57 Z3034 57),(R Z6789 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4411 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4603 u107 107),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z943,(R Z5314 u90 90),Z943,Z943⟩,⟨Z1969,(R Z5990 u28 28),Z1969,Z1969⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6844 u28 28),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4806 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5415 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2248,Z6180,Z2248,Z2248⟩,⟨Z3550,(R Z7058 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z428 65),(R Z4942 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1391,(R (R Z5568 u93 93) u117 117),Z1391,Z1391⟩,⟨Z2619,Z6400,Z2619,Z2619⟩,⟨Z3805,(R Z7407 u80 80),Z3805,Z3805⟩⟩,⟨⟨(R u30 Z669 30),Z5048,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1712,Z5769,Z1712,Z1712⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6648 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨(R (R Z4258 u90 90) u93 93),(R (R Z7695 u28 28) u116 116),(R (R Z4258 u90 90) u93 93),(R (R Z4258 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4662,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z983 20),(R (R Z5334 u90 90) u93 93),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u7 Z1996 7),Z6040,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3352,Z6894,Z3352,Z3352⟩⟩,⟨⟨Z295,(R Z4833 u76 76),Z295,Z295⟩,⟨(R u20 Z1189 20),Z5441,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u126 Z2388 126),Z6244,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3641,Z7096,Z3641,Z3641⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4962 u117 117),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5612,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R Z2664 u116 116),(R Z6454 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3862,(R (R Z7488 u80 80) u116 116),Z3862,Z3862⟩⟩,⟨⟨(R u47 (R u7 Z720 7) 47),(R Z5208 u93 93),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨(R u100 Z1754 100),(R Z5797 u107 107),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6717,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4295 u90 90),(R (R Z7752 u28 28) u116 116),(R Z4295 u90 90),(R Z4295 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4744 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5364 u90 90) u107 107),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2091 57),(R Z6082 u104 104),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3413,(R (R Z6936 u28 28) u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4870 u76 76) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1231 u84 84),Z5500,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u47 Z2463 47),(R Z6304 u80 80),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3691,(R Z7178 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z548,Z4986,Z548,Z548⟩,⟨(R u63 Z1571 63),Z5638,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u126 Z2809 126),(R Z6526 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R (R Z4013 u76 76) u107 107),(R Z7527 u28 28),(R (R Z4013 u76 76) u107 107),(R (R Z4013 u76 76) u107 107)⟩⟩,⟨⟨Z811,(R Z5239 u109 109),Z811,Z811⟩,⟨(R u100 Z1848 100),(R (R Z5828 u109 109) u117 117),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2964 121),Z6750,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4362,(R (R Z7844 u104 104) u116 116),Z4362,Z4362⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4785 u76 76) u90 90) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1112,(R (R Z5387 u90 90) u107 107),Z1112,Z1112⟩,⟨Z2171,(R Z6132 u28 28),Z2171,Z2171⟩,⟨Z3470,(R (R Z6996 u28 28) u104 104),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z343 7),(R Z4921 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1369,(R Z5540 u93 93),Z1369,Z1369⟩,⟨(R u121 Z2548 121),Z6352,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3738,Z7244,Z3738,Z3738⟩⟩,⟨⟨Z618,(R Z5022 u107 107),Z618,Z618⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5730 u109 109),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u63 Z2839 63),(R Z6568 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨(R Z4192 u90 90),Z7601,(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩,⟨⟨Z873,(R Z5282 u107 107),Z873,Z873⟩,⟨(R Z1919 u109 109),Z5954,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z3071,Z6795,Z3071,Z3071⟩,Z4450⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4630 u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z964 u84 84),(R (R Z5319 u90 90) u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1974 u104 104),Z6000,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3318,(R Z6879 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z267,(R (R Z4816 u76 76) u93 93),Z267,Z267⟩,⟨(R u71 Z1158 71),(R (R Z5422 u93 93) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2255,(R Z6194 u28 28),Z2255,Z2255⟩,⟨Z3570,(R (R Z7072 u28 28) u80 80),Z3570,Z3570⟩⟩,⟨⟨Z440,(R Z4947 u90 90),Z440,Z440⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5574 u93 93),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2635,(R Z6410 u28 28),Z2635,Z2635⟩,⟨Z3823,(R Z7419 u80 80),Z3823,Z3823⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5194 u90 90) u93 93),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R Z1735 u36 36),Z5777,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2908,Z6672,Z2908,Z2908⟩,⟨(R Z4263 u90 90),(R (R Z7725 u104 104) u116 116),(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4667,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R Z5338 u90 90) u93 93),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u71 Z2022 71),Z6048,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3372,(R Z6899 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4850 u76 76) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u20 Z1200 20),Z5461,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u126 Z2394 126),(R Z6256 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3647,(R Z7116 u116 116),Z3647,Z3647⟩⟩,⟨⟨Z503,(R Z4969 u93 93),Z503,Z503⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5619 u107 107),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2671,Z6468,Z2671,Z2671⟩,⟨Z3875,(R Z7496 u104 104),Z3875,Z3875⟩⟩,⟨⟨(R u71 Z742 71),(R Z5222 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1763,(R (R Z5803 u107 107) u117 117),Z1763,Z1763⟩,⟨(R u121 Z2952 121),Z6731,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4313 u93 93),(R (R Z7757 u28 28) u116 116),(R Z4313 u93 93),(R Z4313 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4748 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u30 Z1078 30),(R (R Z5373 u90 90) u107 107),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 Z2119 121),Z6102,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3424,Z6953,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4874 u76 76) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1244 57),(R (R Z5513 u93 93) u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),(R Z6316 u80 80),(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩,⟨Z3708,(R (R Z7200 u80 80) u116 116),Z3708,Z3708⟩⟩,⟨⟨Z555,Z5005,Z555,Z555⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5708 u107 107),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u126 Z2816 126),(R Z6536 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4038 u76 76),(R Z7566 u116 116),(R Z4038 u76 76),(R Z4038 u76 76)⟩⟩,⟨⟨(R u65 Z843 65),Z5263,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5841,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6759 u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R (R Z4391 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1123 u94 94),(R (R Z5392 u90 90) u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2185,Z6144,Z2185,Z2185⟩,⟨Z3501,(R Z7025 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z366 71),Z4926,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1374,(R (R (R Z5551 u93 93) u107 107) u109 109),Z1374,Z1374⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6364 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3763,(R (R Z7255 u28 28) u116 116),Z3763,Z3763⟩⟩,⟨⟨Z625,(R Z5027 u107 107),Z625,Z625⟩,⟨(R u1 Z1666 1),Z5750,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2858,(R Z6584 u104 104),Z2858,Z2858⟩,⟨(R Z4221 u109 109),Z7622,(R Z4221 u109 109),(R Z4221 u109 109)⟩⟩,⟨⟨Z882,(R Z5289 u109 109),Z882,Z882⟩,⟨(R (R Z1923 u109 109) u117 117),Z5962,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6804 u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,Z4531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4636 u109 109) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,(R (R Z5323 u90 90) u117 117),Z969,Z969⟩,⟨(R u7 Z1981 7),(R Z6012 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3322,(R Z6886 u80 80),Z3322,Z3322⟩⟩,⟨⟨Z271,(R (R Z4820 u76 76) u93 93),Z271,Z271⟩,⟨(R u71 Z1167 71),(R Z5426 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2268 u36 36),Z6212,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3598,Z7084,Z3598,Z3598⟩⟩,⟨⟨Z459,(R Z4952 u93 93),Z459,Z459⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5584 u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2655,Z6424,Z2655,Z2655⟩,⟨Z3831,(R Z7443 u80 80),Z3831,Z3831⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5199 u90 90) u107 107),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1743,Z5786,Z1743,Z1743⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z6688 u104 104),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,⟨(R Z4275 u90 90),(R Z7735 u28 28),(R Z4275 u90 90),(R Z4275 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4734 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1032,(R (R Z5344 u90 90) u109 109),Z1032,Z1032⟩,⟨(R Z2052 u36 36),Z6060,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3378,Z6906,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z318 71),(R Z4861 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1212,(R Z5474 u107 107),Z1212,Z1212⟩,⟨(R u63 (R u47 Z2407 47) 63),Z6272,(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,⟨Z3665,(R (R Z7132 u28 28) u104 104),Z3665,Z3665⟩⟩,⟨⟨Z519,(R Z4973 u93 93),Z519,Z519⟩,⟨Z1553,(R Z5623 u107 107),Z1553,Z1553⟩,⟨(R u20 Z2679 20),Z6492,(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨(R Z3974 u76 76),Z7508,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩,⟨⟨Z770,(R (R Z5227 u93 93) u109 109),Z770,Z770⟩,⟨(R Z1788 u36 36),(R Z5808 u107 107),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2956 121),Z6735,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4326,(R (R Z7764 u28 28) u116 116),Z4326,Z4326⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4773 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u30 Z1084 30),(R (R Z5378 u90 90) u117 117),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2145,(R Z6110 u80 80),Z2145,Z2145⟩,⟨Z3437,Z6976,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4885 u76 76) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u30 Z1305 30),(R (R Z5517 u93 93) u117 117),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2507,(R Z6328 u80 80),Z2507,Z2507⟩,⟨Z3715,(R Z7205 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z564,(R Z5012 u107 107),Z564,Z564⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5717 u107 107) u109 109),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u63 Z2827 63),(R Z6546 u28 28),(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z4062,(R Z7588 u28 28),Z4062,Z4062⟩⟩,⟨⟨(R u65 Z851 65),Z5270,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,Z5850,Z1871,Z1871⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6779 u80 80),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4794 u76 76) u90 90),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1128 u94 94),(R Z5397 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u47 Z2194 47),Z6154,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3508,Z7039,Z3508,Z3508⟩⟩,⟨⟨(R u1 Z392 1),Z4930,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1378,(R (R Z5557 u93 93) u107 107),Z1378,Z1378⟩,⟨Z2596,Z6376,Z2596,Z2596⟩,⟨Z3780,(R Z7293 u80 80),Z3780,Z3780⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5033 u109 109),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u65 Z1694 65),(R Z5756 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6600,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨Z4230,Z7639,Z4230,Z4230⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5298,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1931,(R Z5972 u80 80),Z1931,Z1931⟩,⟨(R Z3120 u128 128),Z6814,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4555 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4590 u107 107) u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,(R Z5307 u117 117),Z917,Z917⟩,⟨Z1959,Z5984,Z1959,Z1959⟩,⟨(R u126 Z3204 126),(R Z6837 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4800 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5405 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2243,(R Z6174 u80 80),Z2243,Z2243⟩,⟨Z3522,(R Z7051 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4938 u90 90) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1388,(R (R Z5563 u93 93) u109 109),Z1388,Z1388⟩,⟨Z2611,Z6388,Z2611,Z2611⟩,⟨Z3787,(R (R Z7357 u28 28) u104 104),Z3787,Z3787⟩⟩,⟨⟨(R u30 Z655 30),Z5042,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u65 Z1703 65),(R Z5763 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2885,Z6628,Z2885,Z2885⟩,⟨Z4244,(R Z7688 u28 28),Z4244,Z4244⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4654,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z977 20),(R (R (R Z5331 u90 90) u93 93) u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u47 (R u7 Z1992 7) 47),Z6030,(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨Z3335,(R Z6891 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z292,(R (R Z4829 u76 76) u107 107),Z292,Z292⟩,⟨(R u71 Z1175 71),(R Z5435 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u47 Z2310 47),Z6232,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3632,(R Z7090 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4958 u109 109),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5608 u107 107),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R Z2661 u116 116),(R Z6444 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3859,(R (R (R Z7481 u80 80) u104 104) u116 116),Z3859,Z3859⟩⟩,⟨⟨(R u47 (R u7 Z714 7) 47),(R (R Z5204 u90 90) u117 117),(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨(R u100 Z1751 100),(R (R Z5793 u107 107) u109 109),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u57 Z2945 57),Z6713,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4287 u90 90),(R (R Z7743 u28 28) u104 104),(R Z4287 u90 90),(R Z4287 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4740 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1049,(R Z5349 u90 90),Z1049,Z1049⟩,⟨Z2083,Z6072,Z2083,Z2083⟩,⟨Z3386,Z6928,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z324 71),(R Z4866 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1228,Z5488,Z1228,Z1228⟩,⟨Z2454,(R Z6294 u80 80),Z2454,Z2454⟩,⟨Z3677,(R (R Z7165 u104 104) u116 116),Z3677,Z3677⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4982 u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u63 Z1566 63),Z5632,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6512,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R (R Z3995 u76 76) u93 93),(R Z7522 u28 28),(R (R Z3995 u76 76) u93 93),(R (R Z3995 u76 76) u93 93)⟩⟩,⟨⟨Z779,(R Z5232 u93 93),Z779,Z779⟩,⟨(R u100 Z1797 100),(R (R Z5819 u109 109) u117 117),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u121 Z2961 121),Z6744,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4346,Z7822,Z4346,Z4346⟩⟩⟩,⟨⟨⟨Z87,(R Z4778 u76 76),Z87,Z87⟩,⟨Z1105,(R (R Z5384 u90 90) u107 107),Z1105,Z1105⟩,⟨(R (R Z2161 u46 46) u58 58),Z6124,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3446,(R Z6992 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4894 u76 76) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1364 u28 28),(R Z5536 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2541 121),(R (R Z6342 u80 80) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3733,Z7223,Z3733,Z3733⟩⟩,⟨⟨Z606,Z5018,Z606,Z606⟩,⟨Z1637,(R Z5725 u109 109),Z1637,Z1637⟩,⟨(R u63 Z2836 63),(R Z6556 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z4099,(R Z7593 u28 28),Z4099,Z4099⟩⟩,⟨⟨Z864,(R Z5278 u107 107),Z864,Z864⟩,⟨Z1894,(R Z5864 u117 117),Z1894,Z1894⟩,⟨(R u121 Z3046 121),(R (R Z6791 u80 80) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4415 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4607 u107 107) u117 117),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z954,(R Z5316 u90 90),Z954,Z954⟩,⟨(R Z1971 u104 104),(R Z5992 u28 28),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 (R u47 Z3231 47) 63),(R (R Z6846 u28 28) u116 116),(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4810 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5418 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2249,Z6184,Z2249,Z2249⟩,⟨Z3564,Z7064,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4943 u90 90) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1392,(R Z5569 u93 93),Z1392,Z1392⟩,⟨Z2620,Z6404,Z2620,Z2620⟩,⟨Z3806,(R (R Z7409 u80 80) u116 116),Z3806,Z3806⟩⟩,⟨⟨Z683,(R Z5051 u117 117),Z683,Z683⟩,⟨Z1729,(R Z5770 u117 117),Z1729,Z1729⟩,⟨(R (R Z2900 u54 54) u64 64),Z6652,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨(R (R Z4259 u90 90) u93 93),(R Z7696 u28 28),(R (R Z4259 u90 90) u93 93),(R (R Z4259 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4663,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z986 20),(R (R Z5335 u90 90) u93 93),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u47 (R u7 Z1997 7) 47),(R Z6042 u80 80),(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨Z3353,Z6895,Z3353,Z3353⟩⟩,⟨⟨Z296,(R (R Z4834 u76 76) u117 117),Z296,Z296⟩,⟨(R u20 Z1193 20),(R Z5455 u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u126 Z2390 126),Z6248,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3642,(R Z7097 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R Z491 u90 90),Z4963,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5614,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2665,(R Z6456 u28 28),Z2665,Z2665⟩,⟨Z3863,Z7490,Z3863,Z3863⟩⟩,⟨⟨(R u7 Z722 7),(R Z5213 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1755,(R Z5799 u107 107),Z1755,Z1755⟩,⟨(R u121 Z2949 121),Z6718,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4299 u90 90) u117 117),(R Z7753 u28 28),(R (R Z4299 u90 90) u117 117),(R (R Z4299 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4745 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5366 u90 90),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u57 Z2093 57),(R Z6084 u104 104),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3415,(R Z6942 u80 80),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4871 u76 76) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1233 u84 84),(R Z5510 u93 93),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2472,(R Z6308 u80 80),Z2472,Z2472⟩,⟨Z3692,(R Z7189 u80 80),Z3692,Z3692⟩⟩,⟨⟨Z550,(R Z4987 u117 117),Z550,Z550⟩,⟨Z1574,Z5640,Z1574,Z1574⟩,⟨(R u126 Z2812 126),(R Z6528 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R (R Z4014 u76 76) u107 107),(R (R Z7529 u28 28) u116 116),(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨(R u1 Z817 1),Z5241,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1853 100),(R Z5829 u109 109),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6751,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4371 u93 93),(R Z7845 u104 104),(R Z4371 u93 93),(R Z4371 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4786 u76 76) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,(R (R Z5388 u90 90) u107 107),Z1114,Z1114⟩,⟨Z2175,Z6136,Z2175,Z2175⟩,⟨Z3471,(R Z6997 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z344 7),Z4922,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1370,(R (R Z5542 u93 93) u107 107),Z1370,Z1370⟩,⟨(R Z2556 u117 117),Z6356,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3739,(R Z7251 u28 28),Z3739,Z3739⟩⟩,⟨⟨Z620,(R Z5023 u107 107),Z620,Z620⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5733,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u63 Z2840 63),Z6572,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z4194,(R Z7603 u116 116),Z4194,Z4194⟩⟩,⟨⟨(R u20 Z875 20),(R Z5283 u107 107),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1920 u117 117),Z5956,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6796 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4632 u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z966 u84 84),(R Z5320 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1975,Z6004,Z1975,Z1975⟩,⟨Z3319,(R Z6883 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z268,(R (R (R Z4817 u76 76) u93 93) u107 107),Z268,Z268⟩,⟨(R u71 Z1161 71),(R (R Z5423 u93 93) u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2258,(R Z6196 u28 28),Z2258,Z2258⟩,⟨Z3572,(R Z7078 u80 80),Z3572,Z3572⟩⟩,⟨⟨Z452,(R (R Z4948 u90 90) u117 117),Z452,Z452⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5575 u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2637,(R Z6412 u28 28),Z2637,Z2637⟩,⟨Z3827,(R (R Z7421 u80 80) u116 116),Z3827,Z3827⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5195 u90 90),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R Z1736 u36 36),(R Z5779 u117 117),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z6674 u104 104),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,⟨(R Z4269 u90 90),(R Z7728 u116 116),(R Z4269 u90 90),(R Z4269 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4683,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u20 Z995 20) u28 28),(R Z5341 u90 90),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R (R Z2024 u104 104) u111 111),Z6050,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z3373,Z6900,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z309 7),(R Z4854 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u20 Z1201 20),(R Z5464 u107 107),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R Z2396 u109 109),Z6260,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3651,Z7124,Z3651,Z3651⟩⟩,⟨⟨Z514,(R (R Z4970 u93 93) u107 107),Z514,Z514⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5620 u107 107),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u20 Z2673 20),Z6472,(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3880,Z7497,Z3880,Z3880⟩⟩,⟨⟨(R u71 Z745 71),(R Z5224 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,(R Z5804 u107 107),Z1765,Z1765⟩,⟨(R u121 Z2953 121),Z6732,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4315 u93 93),(R (R Z7759 u28 28) u104 104),(R Z4315 u93 93),(R Z4315 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4749 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1079,(R Z5375 u90 90),Z1079,Z1079⟩,⟨(R (R Z2131 u107 107) u109 109),Z6104,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3425,Z6955,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4876 u76 76) u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),(R Z5514 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u111 111) u128 128),(R Z6318 u80 80),(R (R (R (R Z2504 u80 80) u104 104) u111 111) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u111 111) u128 128)⟩,⟨Z3710,Z7202,Z3710,Z3710⟩⟩,⟨⟨Z557,Z5006,Z557,Z557⟩,⟨(R (R Z1602 u93 93) u127 127),Z5712,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u126 Z2818 126),(R Z6538 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4042 u76 76),(R Z7568 u28 28),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩,⟨⟨(R u65 Z845 65),Z5265,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z5843 u117 117),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u57 Z3020 57),Z6760,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4392 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4791 u76 76) u90 90) u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1124 u94 94),(R (R (R Z5393 u90 90) u109 109) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2186,Z6148,Z2186,Z2186⟩,⟨Z3503,(R Z7032 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4927,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1375,(R (R Z5552 u93 93) u107 107),Z1375,Z1375⟩,⟨(R (R Z2582 u54 54) u58 58),Z6368,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3775,(R Z7256 u28 28),Z3775,Z3775⟩⟩,⟨⟨Z626,(R Z5029 u109 109),Z626,Z626⟩,⟨(R u1 Z1672 1),(R (R Z5753 u107 107) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6594 u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R Z4223 u109 109),(R (R Z7625 u104 104) u116 116),(R Z4223 u109 109),(R Z4223 u109 109)⟩⟩,⟨⟨Z897,(R Z5290 u109 109),Z897,Z897⟩,⟨Z1924,Z5964,Z1924,Z1924⟩,⟨Z3107,Z6807,Z3107,Z3107⟩,(R Z4539 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4639 u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z971 20),(R Z5324 u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1984 7),Z6016,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3323,Z6887,Z3323,Z3323⟩⟩,⟨⟨Z288,(R (R (R Z4822 u76 76) u93 93) u117 117),Z288,Z288⟩,⟨(R u71 Z1169 71),(R (R Z5427 u93 93) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2279 100),(R Z6216 u104 104),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3609,(R Z7085 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z461,Z4953,Z461,Z461⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5599 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2656,Z6428,Z2656,Z2656⟩,⟨Z3833,(R (R Z7444 u28 28) u80 80),Z3833,Z3833⟩⟩,⟨⟨Z705,(R (R Z5200 u90 90) u109 109),Z705,Z705⟩,⟨Z1744,(R (R Z5789 u107 107) u109 109),Z1744,Z1744⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z6694 u116 116),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,⟨(R Z4276 u90 90),(R (R Z7736 u28 28) u104 104),(R Z4276 u90 90),(R Z4276 u90 90)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4735 u76 76) u90 90),Z35,Z35⟩,⟨Z1038,(R Z5345 u90 90),Z1038,Z1038⟩,⟨(R Z2053 u36 36),(R Z6062 u28 28),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3380,(R Z6907 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z319 71),(R Z4862 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1217,(R Z5475 u107 107),Z1217,Z1217⟩,⟨(R u63 (R u47 Z2409 47) 63),(R Z6276 u104 104),(R u63 (R u47 Z2409 47) 63),(R u63 (R u47 Z2409 47) 63)⟩,⟨Z3666,(R Z7133 u28 28),Z3666,Z3666⟩⟩,⟨⟨Z531,(R (R Z4975 u93 93) u117 117),Z531,Z531⟩,⟨Z1554,(R Z5625 u109 109),Z1554,Z1554⟩,⟨(R u20 Z2681 20),(R Z6494 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨(R Z3976 u76 76),(R Z7510 u116 116),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨Z771,(R Z5228 u93 93),Z771,Z771⟩,⟨(R Z1790 u36 36),(R (R Z5811 u107 107) u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2957 121),Z6737,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4328,(R Z7765 u28 28),Z4328,Z4328⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4774 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u30 Z1087 30),(R Z5379 u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2151,(R Z6112 u80 80),Z2151,Z2151⟩,⟨Z3439,Z6978,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z336 7),(R Z4886 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5518 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2509 57),(R (R Z6330 u80 80) u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3725,Z7211,Z3725,Z3725⟩⟩,⟨⟨(R Z570 u28 28),(R Z5013 u109 109),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1606,(R Z5719 u107 107),Z1606,Z1606⟩,⟨(R u63 Z2830 63),(R Z6548 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨(R Z4066 u93 93),(R Z7589 u28 28),(R Z4066 u93 93),(R Z4066 u93 93)⟩⟩,⟨⟨(R u65 Z853 65),Z5272,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1877,Z5854,Z1877,Z1877⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6780 u80 80),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4795 u76 76) u90 90) u117 117),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1129,(R Z5398 u90 90),Z1129,Z1129⟩,⟨(R u47 Z2196 47),(R Z6162 u116 116),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3509,Z7040,Z3509,Z3509⟩⟩,⟨⟨(R u1 Z398 1),Z4931,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1379,(R (R Z5559 u93 93) u109 109),Z1379,Z1379⟩,⟨Z2605,Z6380,Z2605,Z2605⟩,⟨Z3782,(R Z7294 u80 80),Z3782,Z3782⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5034 u109 109),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u65 Z1695 65),(R (R Z5757 u107 107) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2876 u127 127),Z6604,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨Z4231,(R Z7641 u116 116),Z4231,Z4231⟩⟩,⟨⟨(R Z913 u84 84),Z5300,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1937,Z5974,Z1937,Z1937⟩,⟨(R Z3121 u116 116),(R Z6816 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩,Z4562⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4594 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z919 20),(R Z5308 u117 117),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1960,Z5986,Z1960,Z1960⟩,⟨(R u126 Z3205 126),(R Z6839 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4803 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5406 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2245,(R Z6176 u80 80),Z2245,Z2245⟩,⟨Z3524,Z7054,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z424 65),(R Z4939 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1389,(R (R Z5564 u93 93) u109 109),Z1389,Z1389⟩,⟨(R Z2612 u116 116),(R Z6394 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3789,(R Z7398 u80 80),Z3789,Z3789⟩⟩,⟨⟨Z657,Z5045,Z657,Z657⟩,⟨(R u65 Z1704 65),(R Z5765 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2888,Z6632,Z2888,Z2888⟩,⟨Z4248,(R (R Z7692 u28 28) u104 104),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4658 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z980 20),(R (R (R Z5332 u90 90) u93 93) u109 109),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u7 Z1993 7),Z6032,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3337,Z6892,Z3337,Z3337⟩⟩,⟨⟨Z293,(R Z4831 u76 76),Z293,Z293⟩,⟨Z1182,Z5437,Z1182,Z1182⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6236 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3633,Z7091,Z3633,Z3633⟩⟩,⟨⟨(R Z488 u76 76),Z4960,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5610,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R Z2662 u116 116),Z6448,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3860,(R (R Z7482 u80 80) u104 104),Z3860,Z3860⟩⟩,⟨⟨(R u7 Z716 7),(R Z5205 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1752 100),(R (R Z5794 u107 107) u109 109),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2946 57),Z6715,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4290 u90 90),(R (R Z7746 u28 28) u116 116),(R Z4290 u90 90),(R Z4290 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4741 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1072 u117 117),(R Z5350 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2086 57),Z6076,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3388,(R Z6932 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4868 u76 76) u107 107) u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1229 u84 84),Z5489,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u47 Z2459 47),(R Z6296 u80 80),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3689,(R Z7168 u116 116),Z3689,Z3689⟩⟩,⟨⟨(R Z545 u107 107),(R Z4983 u109 109),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u63 Z1568 63),Z5633,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6516 u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z4010 u76 76),(R Z7523 u28 28),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩,⟨⟨Z780,Z5237,Z780,Z780⟩,⟨(R Z1817 u107 107),(R Z5820 u109 109),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2962 121),(R Z6746 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4356 u117 117),(R Z7832 u116 116),(R Z4356 u117 117),(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4781 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,(R (R Z5385 u90 90) u107 107),Z1108,Z1108⟩,⟨(R (R Z2162 u46 46) u58 58),Z6128,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3449,(R Z6993 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z341 7),(R Z4895 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1365 u28 28),(R (R Z5538 u93 93) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2542 121),(R (R Z6344 u80 80) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3735,(R Z7225 u116 116),Z3735,Z3735⟩⟩,⟨⟨Z609,Z5019,Z609,Z609⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5727 u109 109),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2837,(R (R Z6562 u28 28) u116 116),Z2837,Z2837⟩,⟨(R Z4190 u90 90),(R (R Z7595 u28 28) u116 116),(R Z4190 u90 90),(R Z4190 u90 90)⟩⟩,⟨⟨(R u20 Z866 20),(R Z5279 u107 107),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1895,Z5866,Z1895,Z1895⟩,⟨(R u121 Z3048 121),Z6793,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4623 u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z958,(R Z5317 u90 90),Z958,Z958⟩,⟨(R Z1972 u104 104),Z5996,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6847 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4813 u76 76) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5420 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2252,Z6188,Z2252,Z2252⟩,⟨Z3568,(R Z7068 u80 80),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z431 65),(R Z4945 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,(R Z5572 u93 93),Z1393,Z1393⟩,⟨Z2623,Z6406,Z2623,Z2623⟩,⟨Z3808,(R Z7412 u80 80),Z3808,Z3808⟩⟩,⟨⟨Z687,Z5054,Z687,Z687⟩,⟨Z1730,Z5771,Z1730,Z1730⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6656 u104 104),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨(R (R Z4260 u90 90) u93 93),Z7708,(R (R Z4260 u90 90) u93 93),(R (R Z4260 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4665,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z989 20),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u71 Z2016 71),(R Z6044 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3355,(R Z6896 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z297,(R Z4835 u76 76),Z297,Z297⟩,⟨(R u20 Z1195 20),Z5457,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u126 Z2391 126),Z6252,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3644,Z7103,Z3644,Z3644⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4966 u93 93),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5615,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2667,Z6460,Z2667,Z2667⟩,⟨Z3866,(R Z7491 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R u47 (R u7 Z723 7) 47),Z5216,(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨Z1756,(R Z5800 u107 107),Z1756,Z1756⟩,⟨(R u121 Z2950 121),Z6719,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4303 u90 90),(R (R Z7754 u28 28) u104 104),(R Z4303 u90 90),(R Z4303 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4746 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,(R Z5368 u90 90),Z1076,Z1076⟩,⟨(R u57 Z2095 57),(R Z6094 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3420,Z6947,Z3420,Z3420⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1234 u84 84),(R Z5511 u93 93),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6310 u28 28) u80 80),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3696,(R (R Z7192 u28 28) u80 80),Z3696,Z3696⟩⟩,⟨⟨Z551,Z4988,Z551,Z551⟩,⟨Z1584,Z5644,Z1584,Z1584⟩,⟨(R u126 Z2813 126),Z6532,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4022 u76 76),(R Z7555 u116 116),(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩,⟨⟨(R u1 Z823 1),Z5244,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1859 100),(R (R Z5832 u109 109) u117 117),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6753,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4380 u93 93),(R Z7851 u116 116),(R Z4380 u93 93),(R Z4380 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4788 u76 76) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1118,(R (R Z5390 u90 90) u109 109),Z1118,Z1118⟩,⟨Z2177,Z6138,Z2177,Z2177⟩,⟨Z3472,(R (R Z6999 u28 28) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z361 71),(R Z4923 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1372,(R (R Z5547 u93 93) u117 117),Z1372,Z1372⟩,⟨Z2560,Z6360,Z2560,Z2560⟩,⟨Z3756,(R (R Z7252 u28 28) u104 104),Z3756,Z3756⟩⟩,⟨⟨Z621,(R Z5024 u107 107),Z621,Z621⟩,⟨Z1659,Z5735,Z1659,Z1659⟩,⟨(R u63 Z2843 63),Z6576,(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨(R Z4200 u93 93),Z7612,(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩,⟨⟨(R u20 Z877 20),(R Z5287 u109 109),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5958,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6801 u104 104),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4524 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4633 u109 109) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z967 u84 84),(R Z5321 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1976 u104 104),Z6008,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3320,Z6884,Z3320,Z3320⟩⟩,⟨⟨Z269,(R (R (R Z4818 u76 76) u93 93) u109 109),Z269,Z269⟩,⟨(R u71 Z1163 71),(R Z5424 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2261,Z6200,Z2261,Z2261⟩,⟨Z3574,(R (R Z7080 u80 80) u116 116),Z3574,Z3574⟩⟩,⟨⟨Z453,(R Z4949 u90 90),Z453,Z453⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5577 u93 93) u117 117),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2651,Z6416,Z2651,Z2651⟩,⟨Z3829,(R (R Z7439 u80 80) u104 104),Z3829,Z3829⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5197 u90 90),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u100 Z1739 100),Z5780,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R Z6682 u104 104) u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨(R Z4271 u90 90),Z7729,(R Z4271 u90 90),(R Z4271 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4711 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R Z5342 u90 90),Z1023,Z1023⟩,⟨Z2044,Z6052,Z2044,Z2044⟩,⟨Z3375,Z6903,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z315 7),(R Z4856 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1206,(R Z5469 u117 117),Z1206,Z1206⟩,⟨(R u47 Z2402 47),Z6264,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3661,(R Z7126 u116 116),Z3661,Z3661⟩⟩,⟨⟨Z515,(R (R Z4971 u93 93) u109 109),Z515,Z515⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5621 u107 107) u117 117),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u20 Z2675 20),(R Z6476 u104 104),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3881,(R Z7499 u116 116),Z3881,Z3881⟩⟩,⟨⟨(R u71 Z748 71),(R Z5225 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1779,(R Z5805 u107 107),Z1779,Z1779⟩,⟨(R u121 Z2954 121),(R Z6733 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4316 u93 93),(R (R (R Z7761 u28 28) u104 104) u116 116),(R Z4316 u93 93),(R Z4316 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4768 u76 76) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u30 Z1081 30),(R Z5376 u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2136,Z6106,Z2136,Z2136⟩,⟨Z3427,(R Z6957 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z333 71),(R Z4883 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1276 121),(R Z5515 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R (R Z2505 u80 80) u104 104) u111 111) u128 128),(R Z6320 u80 80),(R (R (R (R Z2505 u80 80) u104 104) u111 111) u128 128),(R (R (R (R Z2505 u80 80) u104 104) u111 111) u128 128)⟩,⟨Z3712,Z7203,Z3712,Z3712⟩⟩,⟨⟨Z559,(R Z5008 u117 117),Z559,Z559⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5713 u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2825,(R Z6542 u28 28),Z2825,Z2825⟩,⟨(R Z4058 u90 90),(R Z7578 u28 28),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩,⟨⟨(R u65 Z847 65),Z5266,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z5844,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u57 Z3021 57),(R Z6762 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4393 u93 93)⟩⟩,⟨⟨⟨Z141,(R (R Z4792 u76 76) u90 90),Z141,Z141⟩,⟨(R Z1126 u94 94),(R (R Z5394 u90 90) u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2187,(R Z6150 u104 104),Z2187,Z2187⟩,⟨Z3505,(R Z7036 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z387,(R Z4928 u107 107),Z387,Z387⟩,⟨Z1376,(R (R Z5554 u93 93) u107 107),Z1376,Z1376⟩,⟨(R (R Z2585 u54 54) u58 58),Z6370,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3776,(R Z7288 u116 116),Z3776,Z3776⟩⟩,⟨⟨(R Z646 u93 93),(R Z5031 u109 109),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1689 65),(R Z5754 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6596 u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨(R Z4224 u109 109),(R Z7628 u116 116),(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩,⟨⟨Z909,Z5292,Z909,Z909⟩,⟨Z1925,Z5968,Z1925,Z1925⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6808 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,Z4543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4640 u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z973 20),(R (R Z5327 u90 90) u93 93),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u47 (R u7 Z1986 7) 47),(R Z6022 u116 116),(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,⟨Z3324,Z6888,Z3324,Z3324⟩⟩,⟨⟨Z289,(R (R Z4823 u76 76) u93 93),Z289,Z289⟩,⟨(R u71 Z1171 71),(R Z5428 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u100 Z2282 100),Z6220,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3610,Z7087,Z3610,Z3610⟩⟩,⟨⟨Z462,Z4955,Z462,Z462⟩,⟨(R u30 Z1449 30),Z5601,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2657,(R Z6432 u104 104),Z2657,Z2657⟩,⟨Z3835,(R (R (R Z7448 u28 28) u80 80) u104 104),Z3835,Z3835⟩⟩,⟨⟨(R u7 Z707 7),(R Z5201 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1746,(R (R Z5790 u107 107) u109 109),Z1746,Z1746⟩,⟨(R u57 Z2939 57),Z6700,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4279 u90 90) u107 107),(R Z7737 u28 28),(R (R Z4279 u90 90) u107 107),(R (R Z4279 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4736 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1044,(R Z5346 u90 90),Z1044,Z1044⟩,⟨Z2054,(R Z6064 u28 28),Z2054,Z2054⟩,⟨Z3382,Z6918,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z320 71),(R Z4863 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1222,(R Z5476 u107 107),Z1222,Z1222⟩,⟨(R u63 (R u47 Z2411 47) 63),(R Z6286 u116 116),(R u63 (R u47 Z2411 47) 63),(R u63 (R u47 Z2411 47) 63)⟩,⟨Z3670,(R (R Z7135 u28 28) u116 116),Z3670,Z3670⟩⟩,⟨⟨(R Z540 u76 76),(R Z4976 u93 93),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u63 Z1557 63),(R Z5626 u109 109),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u20 Z2684 20),(R Z6496 u28 28),(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨(R (R Z3986 u76 76) u90 90),(R Z7512 u28 28),(R (R Z3986 u76 76) u90 90),(R (R Z3986 u76 76) u90 90)⟩⟩,⟨⟨Z774,(R Z5229 u93 93),Z774,Z774⟩,⟨Z1791,(R Z5814 u107 107),Z1791,Z1791⟩,⟨(R u121 Z2958 121),(R Z6738 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4330,(R (R Z7768 u28 28) u116 116),Z4330,Z4330⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4775 u76 76) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,(R Z5380 u90 90),Z1088,Z1088⟩,⟨(R (R Z2157 u46 46) u58 58),Z6114,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3441,(R Z6980 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z337 7),(R Z4887 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1341,(R Z5519 u93 93),Z1341,Z1341⟩,⟨(R u57 Z2512 57),(R (R Z6332 u80 80) u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3726,(R Z7213 u116 116),Z3726,Z3726⟩⟩,⟨⟨(R Z572 u28 28),Z5015,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u30 Z1608 30),(R Z5720 u107 107),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2831,(R (R Z6550 u28 28) u104 104),Z2831,Z2831⟩,⟨(R Z4068 u93 93),(R Z7590 u28 28),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩,⟨⟨(R u65 Z854 65),(R Z5273 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1879,Z5855,Z1879,Z1879⟩,⟨(R u57 Z3032 57),(R Z6782 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4403 u93 93)⟩⟩,⟨⟨⟨Z194,(R (R Z4796 u76 76) u90 90),Z194,Z194⟩,⟨(R u7 Z1132 7),(R Z5400 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2198,(R Z6164 u116 116),Z2198,Z2198⟩,⟨Z3512,(R Z7043 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z415 65),Z4934,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1381,(R (R Z5560 u93 93) u109 109),Z1381,Z1381⟩,⟨(R Z2607 u116 116),(R Z6382 u104 104),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3783,(R (R Z7297 u28 28) u80 80),Z3783,Z3783⟩⟩,⟨⟨Z652,Z5036,Z652,Z652⟩,⟨(R u65 Z1698 65),(R Z5758 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6610 u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z4236,(R Z7648 u28 28),Z4236,Z4236⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5301,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5976,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6818,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,Z4563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4595 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z926 20),(R (R Z5313 u90 90) u93 93),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1968,Z5988,Z1968,Z1968⟩,⟨(R u126 Z3207 126),(R (R Z6843 u28 28) u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4804 u76 76) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5409 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2246,Z6178,Z2246,Z2246⟩,⟨Z3534,Z7055,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z427 65),(R Z4941 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1390,(R Z5566 u93 93),Z1390,Z1390⟩,⟨Z2613,(R Z6396 u116 116),Z2613,Z2613⟩,⟨Z3803,(R (R Z7401 u28 28) u80 80),Z3803,Z3803⟩⟩,⟨⟨Z663,(R Z5047 u117 117),Z663,Z663⟩,⟨Z1706,Z5768,Z1706,Z1706⟩,⟨Z2897,(R Z6636 u104 104),Z2897,Z2897⟩,⟨(R Z4254 u90 90),(R Z7693 u28 28),(R Z4254 u90 90),(R Z4254 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4659 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z982 20),(R (R Z5333 u90 90) u93 93),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u47 (R u7 Z1995 7) 47),Z6036,(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨Z3351,Z6893,Z3351,Z3351⟩⟩,⟨⟨Z294,(R Z4832 u76 76),Z294,Z294⟩,⟨(R u20 Z1187 20),Z5438,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u126 Z2386 126),Z6240,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3635,(R Z7093 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4961,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5611,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R Z2663 u116 116),Z6452,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3861,(R (R Z7484 u80 80) u116 116),Z3861,Z3861⟩⟩,⟨⟨(R u7 Z719 7),(R Z5206 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1753 100),(R Z5796 u107 107),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2947 57),(R Z6716 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4291 u90 90),(R Z7750 u28 28),(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4742 u76 76) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5363 u90 90),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u57 Z2089 57),Z6080,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3390,(R Z6933 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4869 u76 76) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1230 u84 84),(R Z5490 u117 117),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u47 Z2461 47),(R Z6300 u80 80),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3690,(R Z7172 u116 116),Z3690,Z3690⟩⟩,⟨⟨Z547,Z4985,Z547,Z547⟩,⟨(R u63 Z1569 63),Z5635,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6518,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4012 u76 76),(R Z7524 u28 28),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩,⟨⟨Z783,(R Z5238 u107 107),Z783,Z783⟩,⟨(R u100 Z1846 100),(R Z5821 u109 109),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2963 121),(R Z6749 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4358,(R Z7842 u116 116),Z4358,Z4358⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4784 u76 76) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1109,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1109,Z1109⟩,⟨Z2166,(R Z6130 u28 28),Z2166,Z2166⟩,⟨Z3469,(R Z6995 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z342 7),(R Z4901 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1368,(R Z5539 u93 93),Z1368,Z1368⟩,⟨(R u121 Z2547 121),(R Z6348 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3737,Z7227,Z3737,Z3737⟩⟩,⟨⟨Z615,(R (R Z5021 u107 107) u109 109),Z615,Z615⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R Z5728 u109 109) u117 117),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2838,(R (R Z6564 u28 28) u116 116),Z2838,Z2838⟩,⟨(R Z4191 u90 90),(R Z7596 u28 28),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩,⟨⟨(R u20 Z868 20),(R Z5280 u107 107),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1897,(R Z5869 u117 117),Z1897,Z1897⟩,⟨(R u121 Z3059 121),Z6794,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4434 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4624 u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z961,(R (R Z5318 u90 90) u107 107),Z961,Z961⟩,⟨(R Z1973 u104 104),Z5998,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3317,(R (R Z6876 u104 104) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z247,(R (R Z4815 u76 76) u93 93),Z247,Z247⟩,⟨(R u7 Z1149 7),(R Z5421 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2254,Z6192,Z2254,Z2254⟩,⟨Z3569,(R Z7069 u80 80),Z3569,Z3569⟩⟩,⟨⟨Z436,(R Z4946 u90 90),Z436,Z436⟩,⟨Z1427,(R (R Z5573 u93 93) u117 117),Z1427,Z1427⟩,⟨Z2632,Z6408,Z2632,Z2632⟩,⟨Z3809,(R (R Z7413 u28 28) u80 80),Z3809,Z3809⟩⟩,⟨⟨Z696,(R Z5193 u90 90),Z696,Z696⟩,⟨(R Z1734 u36 36),Z5772,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6668 u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,⟨(R Z4261 u90 90),(R Z7723 u104 104),(R Z4261 u90 90),(R Z4261 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4666,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z5337 u90 90) u93 93),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u71 Z2019 71),Z6046,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3359,Z6897,Z3359,Z3359⟩⟩,⟨⟨Z298,(R Z4836 u76 76),Z298,Z298⟩,⟨(R u20 Z1199 20),Z5459,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u126 Z2393 126),(R Z6254 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3645,(R Z7105 u116 116),Z3645,Z3645⟩⟩,⟨⟨Z493,(R Z4968 u93 93),Z493,Z493⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5618 u107 107),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u20 Z2670 20),Z6464,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3868,Z7492,Z3868,Z3868⟩⟩,⟨⟨(R u47 (R u7 Z725 7) 47),Z5219,(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨Z1758,(R Z5802 u107 107),Z1758,Z1758⟩,⟨(R u121 Z2951 121),Z6720,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4307 u90 90),(R Z7755 u28 28),(R Z4307 u90 90),(R Z4307 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4747 u76 76) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1077,(R Z5370 u90 90),Z1077,Z1077⟩,⟨(R u121 Z2117 121),Z6100,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3422,(R Z6949 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4873 u76 76) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1239 57),(R (R Z5512 u93 93) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R Z6312 u28 28) u80 80),(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨Z3707,(R Z7198 u80 80),Z3707,Z3707⟩⟩,⟨⟨Z553,(R Z5003 u107 107),Z553,Z553⟩,⟨Z1585,(R Z5647 u117 117),Z1585,Z1585⟩,⟨(R u126 Z2815 126),(R Z6534 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R Z4035 u76 76) u117 117),(R (R Z7559 u104 104) u116 116),(R (R Z4035 u76 76) u117 117),(R (R Z4035 u76 76) u117 117)⟩⟩,⟨⟨(R u65 Z840 65),Z5245,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z5840,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6754 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4390 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4789 u76 76) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1121,(R (R Z5391 u90 90) u109 109),Z1121,Z1121⟩,⟨Z2183,Z6140,Z2183,Z2183⟩,⟨Z3475,Z7012,Z3475,Z3475⟩⟩,⟨⟨(R u71 Z363 71),Z4924,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1373,(R Z5548 u93 93),Z1373,Z1373⟩,⟨Z2576,(R Z6362 u28 28),Z2576,Z2576⟩,⟨Z3762,(R Z7253 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z623,(R Z5026 u107 107),Z623,Z623⟩,⟨(R u1 Z1663 1),Z5741,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2857,Z6580,Z2857,Z2857⟩,⟨Z4211,(R Z7621 u116 116),Z4211,Z4211⟩⟩,⟨⟨(R u20 Z879 20),(R (R Z5288 u109 109) u117 117),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5960,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6802,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4635 u109 109) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z968 u84 84),(R Z5322 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1977,(R Z6010 u104 104),Z1977,Z1977⟩,⟨Z3321,Z6885,Z3321,Z3321⟩⟩,⟨⟨Z270,(R (R Z4819 u76 76) u93 93),Z270,Z270⟩,⟨(R u71 Z1165 71),(R Z5425 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2264 u36 36),Z6208,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3575,Z7082,Z3575,Z3575⟩⟩,⟨⟨Z456,(R Z4950 u90 90),Z456,Z456⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5578 u93 93),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2652,Z6420,Z2652,Z2652⟩,⟨Z3830,(R (R Z7442 u80 80) u116 116),Z3830,Z3830⟩⟩,⟨⟨(R Z703 u94 94),(R Z5198 u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1741 100),(R Z5783 u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2928 u104 104) u128 128),(R (R Z6684 u104 104) u116 116),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,⟨(R Z4274 u90 90),(R Z7734 u28 28),(R Z4274 u90 90),(R Z4274 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4715 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1027,(R (R Z5343 u90 90) u107 107),Z1027,Z1027⟩,⟨Z2050,Z6056,Z2050,Z2050⟩,⟨Z3376,Z6905,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4859 u76 76) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1210,(R (R Z5473 u107 107) u109 109),Z1210,Z1210⟩,⟨(R u63 (R u47 Z2404 47) 63),Z6268,(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,⟨Z3663,(R Z7131 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z518,(R Z4972 u93 93),Z518,Z518⟩,⟨(R u30 Z1521 30),(R Z5622 u107 107),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2677,(R Z6488 u116 116),Z2677,Z2677⟩,⟨Z3883,Z7506,Z3883,Z3883⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R (R Z5226 u93 93) u107 107),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R Z1787 u36 36),(R (R Z5807 u107 107) u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2955 121),Z6734,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4318,(R (R Z7762 u28 28) u104 104),Z4318,Z4318⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4770 u76 76) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1082,(R Z5377 u90 90),Z1082,Z1082⟩,⟨Z2140,Z6108,Z2140,Z2140⟩,⟨Z3430,(R Z6961 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z334,(R Z4884 u76 76),Z334,Z334⟩,⟨(R u121 Z1277 121),(R Z5516 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z6324 u80 80),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3713,Z7204,Z3713,Z3713⟩⟩,⟨⟨Z561,Z5010,Z561,Z561⟩,⟨(R Z1604 u127 127),Z5714,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2826,(R Z6544 u28 28),Z2826,Z2826⟩,⟨(R Z4060 u90 90),(R Z7586 u116 116),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5268 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z5847 u117 117),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R u57 Z3022 57),(R Z6764 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4394 u93 93)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4793 u76 76) u90 90),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z1127 u94 94),(R (R Z5395 u90 90) u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2188,(R Z6152 u104 104),Z2188,Z2188⟩,⟨Z3506,(R Z7038 u80 80),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z389 1),(R Z4929 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1377,(R (R (R Z5555 u93 93) u107 107) u117 117),Z1377,Z1377⟩,⟨(R (R Z2586 u54 54) u58 58),Z6372,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3778,(R Z7292 u116 116),Z3778,Z3778⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z5032 u109 109) u117 117),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u65 Z1692 65),(R Z5755 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2874 u117 117),Z6598,(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z4227,(R Z7632 u116 116),Z4227,Z4227⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5293,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1928,(R Z5970 u80 80),Z1928,Z1928⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6813 u104 104),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R Z4554 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4650,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z974 20),(R (R Z5329 u90 90) u93 93),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u7 Z1987 7),(R Z6024 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3326,Z6889,Z3326,Z3326⟩⟩,⟨⟨Z290,(R (R Z4824 u76 76) u93 93),Z290,Z290⟩,⟨(R u71 Z1172 71),(R Z5429 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2285 100),(R Z6226 u116 116),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3613,Z7088,Z3613,Z3613⟩⟩,⟨⟨Z473,Z4956,Z473,Z473⟩,⟨(R u30 Z1455 30),(R Z5604 u117 117),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2658,Z6436,Z2658,Z2658⟩,⟨Z3854,(R (R Z7449 u28 28) u80 80),Z3854,Z3854⟩⟩,⟨⟨(R u7 Z710 7),(R Z5202 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1749 100),(R (R Z5791 u107 107) u109 109),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2940 57),(R Z6710 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4283 u90 90) u109 109),(R (R Z7739 u28 28) u116 116),(R (R Z4283 u90 90) u109 109),(R (R Z4283 u90 90) u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4737 u76 76) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1046,(R Z5347 u90 90),Z1046,Z1046⟩,⟨(R Z2055 u36 36),Z6068,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3384,Z6919,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4864 u76 76) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1223,(R (R Z5477 u107 107) u117 117),Z1223,Z1223⟩,⟨(R u63 (R u47 Z2413 47) 63),(R Z6288 u116 116),(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,⟨Z3672,(R Z7143 u116 116),Z3672,Z3672⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4977 u93 93),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1558,(R (R Z5628 u109 109) u117 117),Z1558,Z1558⟩,⟨Z2735,Z6500,Z2735,Z2735⟩,⟨(R (R Z3988 u76 76) u90 90),Z7518,(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩,⟨⟨Z776,(R Z5230 u93 93),Z776,Z776⟩,⟨(R u100 Z1792 100),(R Z5817 u109 109),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u121 Z2959 121),Z6741,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4340 u109 109),(R Z7817 u116 116),(R Z4340 u109 109),(R Z4340 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4776 u76 76) u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1099 u54 54),(R (R (R Z5382 u90 90) u107 107) u109 109),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6116,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3443,Z6988,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z338 7),(R Z4889 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1358,(R Z5532 u93 93),Z1358,Z1358⟩,⟨(R u57 Z2518 57),(R Z6334 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3727,(R Z7217 u28 28),Z3727,Z3727⟩⟩,⟨⟨Z599,Z5016,Z599,Z599⟩,⟨Z1614,(R Z5722 u107 107),Z1614,Z1614⟩,⟨Z2832,(R (R Z6552 u28 28) u104 104),Z2832,Z2832⟩,⟨Z4082,(R Z7591 u28 28),Z4082,Z4082⟩⟩,⟨⟨(R u65 Z856 65),Z5274,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1888,Z5860,Z1888,Z1888⟩,⟨(R u57 Z3033 57),(R (R Z6783 u28 28) u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4797 u76 76) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5401 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u47 Z2207 47),Z6168,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3515,(R Z7048 u104 104),Z3515,Z3515⟩⟩,⟨⟨(R u65 Z418 65),Z4935,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,(R (R Z5561 u93 93) u109 109),Z1384,Z1384⟩,⟨(R Z2608 u116 116),(R Z6384 u104 104),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3784,(R Z7303 u80 80),Z3784,Z3784⟩⟩,⟨⟨Z653,Z5037,Z653,Z653⟩,⟨(R u65 Z1700 65),(R Z5759 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2878,(R Z6612 u104 104),Z2878,Z2878⟩,⟨(R Z4239 u117 117),(R (R Z7650 u28 28) u116 116),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩,⟨⟨(R Z915 u90 90),(R Z5303 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5978,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z3197 126),(R Z6829 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4575 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32554 ok32554)
