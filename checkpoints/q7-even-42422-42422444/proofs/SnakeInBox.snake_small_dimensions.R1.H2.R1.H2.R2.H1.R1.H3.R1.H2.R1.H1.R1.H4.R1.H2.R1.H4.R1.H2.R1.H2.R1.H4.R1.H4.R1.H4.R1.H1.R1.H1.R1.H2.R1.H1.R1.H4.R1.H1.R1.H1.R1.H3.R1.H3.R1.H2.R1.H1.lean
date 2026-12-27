import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s35072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457393) (lf 57349) (lf 57349)) (node (lf 11611185315) (lf 8043600165833586163756) (lf 11611185315) (lf 11611185315)) (node (lf 131955422773392) (lf 1130488178260787212) (lf 131955422773392) (lf 131955422773392)) (node (lf 1974385) (lf 1044953870738587668) (lf 1974385) (lf 1974385))) (node (node (lf 352267) (lf 1008906381149601846) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 8265096208204882935862) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769429) (lf 96764875554864) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130775) (lf 909828290939273254) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161207443) (lf 8043555121041219354652) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 1080990361923141690) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025195735) (lf 7969669054559328321544) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195149) (lf 127556503666756) (lf 3195149) (lf 3195149))) (node (node (lf 8043492070650799079562) (lf 9150666010240467468316) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 44535120453701) (lf 9150639019429028773972) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808136231) (lf 7231790286609372577804) (lf 61029808136231) (lf 61029808136231)) (lf 3522881))) (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (node (lf 819750800901554310) (lf 1008900880974020652) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698569923) (lf 138001461198870) (lf 14698569923) (lf 14698569923)) (node (lf 132507057660081) (lf 972881983183716374) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 253969) (lf 119855827861576) (lf 253969) (lf 253969)) (node (lf 1450033) (lf 8855419040162426601526) (lf 1450033) (lf 1450033)) (node (lf 1117015867454570708) (lf 16845881414) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 1153058410315186392) (lf 1044953871946547238) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1220741) (lf 963856087936090140) (lf 1220741) (lf 1220741)) (node (lf 499757) (lf 1035945568885194824) (lf 499757) (lf 499757)) (node (lf 1585320401457315920) (lf 828759097586614280) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293463) (lf 127558248497246) (lf 3293463) (lf 3293463))) (node (node (lf 14832345237) (lf 4832313384) (lf 14832345237) (lf 14832345237)) (node (lf 99740291233317385788735498) (lf 8634112172065223917654) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905372803301) (lf 855780695619272716) (lf 136905372803301) (lf 136905372803301)) (lf 3391821))) (node (node (node (lf 1409392645) (lf 3506559) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 9150548925446248644652) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121510599237781) (lf 1130494776941264932) (lf 121510599237781) (lf 121510599237781)) (node (lf 974931) (lf 999903581216423962) (lf 974931) (lf 974931))) (node (node (lf 1433759) (lf 1008923973335646294) (lf 1433759) (lf 1433759)) (node (lf 1466419) (lf 123151745351738) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675210) (lf 1130534361910591562) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1941725) (lf 972878686393663536) (lf 1941725) (lf 1941725))) (node (node (lf 14429905047) (lf 1116978477548503068) (lf 14429905047) (lf 14429905047)) (node (lf 5570601027) (lf 1053967664244621384) (lf 5570601027) (lf 5570601027)) (node (lf 9445746397716005191888) (lf 936853185225162760) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3309863) (lf 999917877283504216) (lf 3309863) (lf 3309863))) (node (node (lf 14966579351) (lf 136347495497768) (lf 14966579351) (lf 14966579351)) (node (lf 1495245659191197764) (lf 9150621008329054142554) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 9224444023324234498250) (lf 828744804740546580) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3359067))) (node (node (node (lf 188423) (lf 123154362794024) (lf 188423) (lf 188423)) (node (lf 11068316686594672508940) (lf 9150666019036560490540) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 135804653084887) (lf 1130525563401519142) (lf 135804653084887) (lf 135804653084887)) (node (lf 1126035161941164210) (lf 972881984123240484) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 11879456905) (lf 1117021359777448042) (lf 11879456905) (lf 11879456905)) (node (lf 12349374612) (lf 1117010363385823290) (lf 12349374612) (lf 12349374612)) (node (lf 15101305051) (lf 6493920521460625080328) (lf 15101305051) (lf 15101305051)) (node (lf 3260675) (lf 1044949474571059248) (lf 3260675) (lf 3260675))) (node (node (lf 14564139157) (lf 8412697168098940895260) (lf 14564139157) (lf 14564139157)) (node (lf 6778691653) (lf 8265123246295321624660) (lf 6778691653) (lf 6778691653)) (node (lf 1603345245797105732) (lf 7969930263337716285448) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3309873) (lf 999913472794427462) (lf 3309873) (lf 3309873))) (node (node (lf 11476967587) (lf 1035947767908483112) (lf 11476967587) (lf 11476967587)) (node (lf 14966989007) (lf 137997837049864) (lf 14966989007) (lf 14966989007)) (node (lf 7449960551) (lf 127555698065428) (lf 7449960551) (lf 7449960551)) (lf 3539301)))) (node (node (node (node (lf 548869) (lf 3359091) (lf 548869) (lf 548869)) (node (lf 15369347237) (lf 94562832302124) (lf 15369347237) (lf 15369347237)) (node (lf 1728595) (lf 1130500272888872972) (lf 1728595) (lf 1728595)) (node (lf 1657386792661942320) (lf 828753600967917590) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1400971) (lf 1116992772206690358) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 8855392018564662329398) (lf 7449468967) (lf 7449468967)) (node (lf 12691900403601495457864) (lf 972874284387729456) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16577650871) (lf 127555698212902) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 8855211860285916020764) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 1117024657037197370) (lf 16711622839) (lf 16711622839)) (node (lf 8265145767599913156766) (lf 693629114103578632) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3244303) (lf 122058139484230) (lf 3244303) (lf 3244303))) (node (node (lf 1286173) (lf 954857684640038952) (lf 1286173) (lf 1286173)) (node (lf 44535120453641) (lf 8486484176279750525014) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805726957799) (lf 7969660049559096819724) (lf 135805726957799) (lf 135805726957799)) (lf 3211591))) (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (node (lf 8486322024707295297670) (lf 1080958476085690412) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132995625029) (lf 1130496975293464602) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303419117745) (lf 972859988790263830) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 81605370723245044590002182) (lf 126452897726536) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7583703085) (lf 8634085132875273601078) (lf 7583703085) (lf 7583703085)) (node (lf 51133398212635) (lf 138003206357080) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153058409375531192) (lf 104465954062378) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 117108525670533) (lf 1035913683047759900) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819284142) (lf 1008926169741606984) (lf 12819284142) (lf 12819284142)) (node (lf 123710025179345) (lf 7969786148149640167432) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244315) (lf 936856487383924804) (lf 3244315) (lf 3244315))) (node (node (lf 1302559) (lf 126450682773544) (lf 1302559) (lf 1302559)) (node (lf 981897982089117834) (lf 9150666042126304673878) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136355549880550) (lf 104465953816588) (lf 136355549880550) (lf 136355549880550)) (lf 3244369))) (node (node (node (lf 9463472261) (lf 819740903416971292) (lf 9463472261) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 8634058105779951190060) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 990910679573217428) (lf 138001461313572) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 679987) (lf 1044926384021225508) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 1117010364392734806) (lf 1187857) (lf 1187857)) (node (lf 1466531) (lf 131948912115770) (lf 1466531) (lf 1466531)) (node (lf 9224371956382669815962) (lf 1130534362850115672) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 25636552814) (lf 972881984928546864) (lf 25636552814) (lf 25636552814))) (node (node (lf 10134659209) (lf 8412670146501176623132) (lf 10134659209) (lf 10134659209)) (node (lf 5570650179) (lf 1080990361923141704) (lf 5570650179) (lf 5570650179)) (node (lf 6778806307) (lf 7453367386077380771848) (lf 6778806307) (lf 6778806307)) (node (lf 3522857) (lf 972885277557702724) (lf 3522857) (lf 3522857))) (node (node (lf 1843359) (lf 1026937269984591912) (lf 1843359) (lf 1843359)) (node (lf 1695823) (lf 8634103170363527299168) (lf 1695823) (lf 1695823)) (node (lf 9224444022773874507946) (lf 7674584206371291693076) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3211615))) (node (node (node (lf 1237127) (lf 128652189450280) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 1008906378532044854) (lf 95119232770189) (lf 95119232770189)) (node (lf 9076798002144061571222) (lf 138001461362730) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 7969930278730879074340) (lf 2023543) (lf 2023543))) (node (node (lf 14027202705) (lf 85766739132444) (lf 14027202705) (lf 14027202705)) (node (lf 1396180759362289702) (lf 1053962166686400570) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 15101304989) (lf 7674512142180183867400) (lf 15101304989) (lf 15101304989)) (node (lf 3326211) (lf 107764891713604) (lf 3326211) (lf 3326211))) (node (node (lf 14564139145) (lf 9150566931048665137180) (lf 14564139145) (lf 14564139145)) (node (lf 125908377182341) (lf 8855419056655101018196) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108474425541) (lf 8191327221019652587528) (lf 128108474425541) (lf 128108474425541)) (node (lf 3522871) (lf 127558247759942) (lf 3522871) (lf 3522871))) (node (node (lf 12013854883) (lf 1035951066443415592) (lf 12013854883) (lf 12013854883)) (node (lf 16040845519) (lf 1130493675550572552) (lf 16040845519) (lf 16040845519)) (node (lf 132507192090831) (lf 7674728321559367811092) (lf 132507192090831) (lf 132507192090831)) (lf 3359083)))) (node (node (node (node (lf 286739) (lf 3506547) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 1026915279751823404) (lf 1368103) (lf 1368103)) (node (lf 102157552558725185994768402) (lf 1130517865075179532) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 141303419363561) (lf 104465953898518) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 80999653353768227677749252) (lf 119856096297018) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 8412679167994082541622) (lf 16040468655) (lf 16040468655)) (node (lf 14564384981) (lf 12752191605) (lf 14564384981) (lf 14564384981)) (node (lf 206716307161204) (lf 7969876236634862157862) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1243039678521843716) (lf 8043600157037493141532) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 1414163272303001642) (lf 1026937269984591944) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 1004422578034032798) (lf 738665110377365512) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3178773) (lf 972888582535184458) (lf 3178773) (lf 3178773))) (node (node (lf 51129237020685) (lf 1053936877918584872) (lf 51129237020685) (lf 51129237020685)) (node (lf 48933166948361) (lf 8412724221582542372950) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870068535266394278) (lf 675616914617319436) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342663))) (node (node (node (lf 1597587) (lf 3473789) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 8265096202707324796972) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132995510293) (lf 1130511268944838682) (lf 51132995510293) (lf 51132995510293)) (node (lf 9445818464107209818288) (lf 828753601236353050) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1433745) (lf 136348502523976) (lf 1433745) (lf 1433745)) (node (lf 132503030849709) (lf 9150611981338590085174) (lf 132503030849709) (lf 132503030849709)) (node (lf 12765561280206010400794) (lf 138002265882694) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 958525) (lf 999900283755282474) (lf 958525) (lf 958525))) (node (node (lf 47832446984211) (lf 954848888547246108) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015575691422) (lf 1080983764853276744) (lf 105015575691422) (lf 105015575691422)) (node (lf 17248821471) (lf 101164197134344) (lf 17248821471) (lf 17248821471)) (node (lf 3490077) (lf 118760007204934) (lf 3490077) (lf 3490077))) (node (node (lf 1302683) (lf 116553870278696) (lf 1302683) (lf 1302683)) (node (lf 8634058124478159274122) (lf 8855446081551400173658) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 61030076604459) (lf 972878683977744396) (lf 61030076604459) (lf 61030076604459)) (lf 3391829))) (node (node (node (lf 10000375941) (lf 963856091224653852) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 8486511174787770613804) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 101166210785318) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 792723699068698660) (lf 2023635) (lf 2023635))) (node (node (lf 3288473609) (lf 1053962168901124186) (lf 3288473609) (lf 3288473609)) (node (lf 12416606373) (lf 1026937269984591930) (lf 12416606373) (lf 12416606373)) (node (lf 761947) (lf 828739306377019400) (lf 761947) (lf 761947)) (node (lf 17249018081) (lf 7674728336952530599984) (lf 17249018081) (lf 17249018081))) (node (node (lf 1515671) (lf 9150539909450900865052) (lf 1515671) (lf 1515671)) (node (lf 15235326147) (lf 1117024657037197384) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 1044942874816839688) (lf 15369789635) (lf 15369789635)) (node (lf 3260715) (lf 7969930296323065118788) (lf 3260715) (lf 3260715))) (node (node (lf 1843345) (lf 1117009263874179112) (lf 1843345) (lf 1843345)) (node (lf 7449747535) (lf 9150666047623862812768) (lf 7449747535) (lf 7449747535)) (node (lf 16175177957) (lf 7674593213570546450452) (lf 16175177957) (lf 16175177957)) (lf 3440993))) (node (node (node (lf 9740061023700435124228) (lf 136348770959400) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130303739076749) (lf 963870381587365942) (lf 130303739076749) (lf 130303739076749)) (node (lf 1777753) (lf 1130525563669954602) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 828759099599880230) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812127763) (lf 1026906483658653724) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091751) (lf 1035951066443415610) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690034775) (lf 8781316786604770230280) (lf 53332690034775) (lf 53332690034775)) (node (lf 3547567) (lf 118760007991384) (lf 3547567) (lf 3547567))) (node (node (lf 50031738740763) (lf 8855446047466539712540) (lf 50031738740763) (lf 50031738740763)) (node (lf 1026937276495052932) (lf 8634085149367948017748) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108474179749) (lf 5534689831825006821388) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506491) (lf 8191327260602071187536) (lf 3506491) (lf 3506491))) (node (node (lf 8338730055520019054755) (lf 1117018059967332392) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7583965257) (lf 138001058430984) (lf 7583965257) (lf 7583965257)) (node (lf 131407411994831) (lf 936830091722801172) (lf 131407411994831) (lf 131407411994831)) (lf 3162479)))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 1116987273641410604) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295916691) (lf 138001461182484) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363505) (lf 972878684648833046) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 702640716170477700) (lf 136348770959418) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12819226791) (lf 8265123229802647207990) (lf 12819226791) (lf 12819226791)) (node (lf 136904298930389) (lf 138003608961118) (lf 136904298930389) (lf 136904298930389)) (node (lf 141303956299961) (lf 127554489466918) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 117108525670547) (lf 8855256896282189807644) (lf 117108525670547) (lf 117108525670547)) (node (lf 1414162721943142426) (lf 1117009263874179144) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690018385) (lf 747672309632122888) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162391) (lf 127557308973136) (lf 3162391) (lf 3162391))) (node (node (lf 10537361549) (lf 981884780365135912) (lf 10537361549) (lf 10537361549)) (node (lf 12101460473106039078920) (lf 9150593984532266614870) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1108016365720846502) (lf 828753600296828940) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3162443))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 58827831877675) (lf 8043744281021662281772) (lf 58827831877675) (lf 58827831877675)) (node (lf 102762974726248130400518164) (lf 1130517866014703642) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958563) (lf 882809990904578074) (lf 958563) (lf 958563))) (node (node (lf 1695883) (lf 1008922873824018516) (lf 1695883) (lf 1695883)) (node (lf 1080961229026328720) (lf 9150666024534118629430) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 121510733373595) (lf 1130517869235929162) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056429) (lf 104465954111536) (lf 2056429) (lf 2056429))) (node (node (lf 10256777044239291965446) (lf 1026906483658915868) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 2621488) (lf 1053965465221333064) (lf 2621488) (lf 2621488)) (node (lf 141302345441489) (lf 127555697967112) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162407) (lf 127556906369098) (lf 3162407) (lf 3162407))) (node (node (lf 10671579287) (lf 125351037042728) (lf 10671579287) (lf 10671579287)) (node (lf 6241787973) (lf 8855464095949909688410) (lf 6241787973) (lf 6241787973)) (node (lf 131407411962059) (lf 7969876222341210996748) (lf 131407411962059) (lf 131407411962059)) (lf 3359063))) (node (node (node (lf 13221666949) (lf 9060286504) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 9150611975841031946284) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232641372183) (lf 137999849930790) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056371) (lf 101166076182564) (lf 2056371) (lf 2056371))) (node (node (lf 1187981) (lf 1117015861950873696) (lf 1187981) (lf 1187981)) (node (lf 12349489316) (lf 1008923970718318650) (lf 12349489316) (lf 12349489316)) (node (lf 6510321693) (lf 7674476113383164837896) (lf 6510321693) (lf 6510321693)) (node (lf 3187075) (lf 999895880608301104) (lf 3187075) (lf 3187075))) (node (node (lf 1220745) (lf 8486466129995403804700) (lf 1220745) (lf 1220745)) (node (lf 6778560579) (lf 8486466160781729382484) (lf 6778560579) (lf 6778560579)) (node (lf 15504007331) (lf 999873890375745544) (lf 15504007331) (lf 15504007331)) (node (lf 3457325) (lf 936859778536783942) (lf 3457325) (lf 3457325))) (node (node (lf 2885984291) (lf 1080981565829988392) (lf 2885984291) (lf 2885984291)) (node (lf 6375989319) (lf 8855491124144743727206) (lf 6375989319) (lf 6375989319)) (node (lf 62129856929895) (lf 104465953882132) (lf 62129856929895) (lf 62129856929895)) (lf 3391845))) (node (node (node (lf 79174032212100) (lf 100064618414134) (lf 79174032212100) (lf 79174032212100)) (node (lf 1062944631225090188) (lf 1053942375476953142) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332287348809) (lf 138001058758704) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986798679) (lf 1044931881713664038) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013707411) (lf 774704901707366428) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322663) (lf 1053967664244621370) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510338079) (lf 7231799291609604079624) (lf 6510338079) (lf 6510338079)) (node (lf 3227913) (lf 107764488126532) (lf 3227913) (lf 3227913))) (node (node (lf 120407194837147) (lf 8855464061865049227292) (lf 120407194837147) (lf 120407194837147)) (node (lf 98531217785703672605851654) (lf 8855464092651374805076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1062975421309026468) (lf 6272559594774731063308) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3408193) (lf 8781650096957661364312) (lf 3408193) (lf 3408193))) (node (node (lf 55528088969221) (lf 1117021358502264872) (lf 55528088969221) (lf 55528088969221)) (node (lf 132506252353743) (lf 1130522262853320712) (lf 132506252353743) (lf 132506252353743)) (node (lf 8855513644349823500462) (lf 7969930269934786052116) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342703))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 90117) (lf 90117)) (node (lf 125905692565667) (lf 8264961094718503436332) (lf 125905692565667) (lf 125905692565667)) (node (lf 1080987069898670224) (lf 1130494775330652172) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129856716849) (lf 1044957169273520148) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 614411) (lf 1008906381418037302) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 8412670160794827784246) (lf 7449485359) (lf 7449485359)) (node (lf 66526426865737) (lf 138000521019440) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712130743) (lf 936849888703545382) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 8412490002516081475612) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 1117019159478976570) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245099727) (lf 8191029983444245594120) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244301) (lf 1071964475802632260) (lf 3244301) (lf 3244301))) (node (node (lf 981871590655615114) (lf 819749693805658152) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 48933166964805) (lf 9150666041026793046100) (lf 48933166964805) (lf 48933166964805)) (node (lf 13208400242012121219110) (lf 666609715362562060) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3547567))) (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 1026915279751938092) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698569875) (lf 1130525562327777302) (lf 14698569875) (lf 14698569875)) (node (lf 141303419314385) (lf 999903580947988502) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 647185) (lf 123154362794056) (lf 647185) (lf 647185)) (node (lf 3288719401) (lf 9150566945342316298294) (lf 3288719401) (lf 3288719401)) (node (lf 1794139) (lf 138002266832970) (lf 1794139) (lf 1794139)) (node (lf 1153058410315186360) (lf 828759099868315690) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14295408773) (lf 981870486714007580) (lf 14295408773) (lf 14295408773)) (node (lf 499741) (lf 1053959967663112264) (lf 499741) (lf 499741)) (node (lf 1585320401323098192) (lf 7231916385199915925512) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3326231) (lf 1071978769453793374) (lf 3326231) (lf 3326231))) (node (node (lf 14832345229) (lf 119852807700520) (lf 14832345229) (lf 14832345229)) (node (lf 129207314800843) (lf 8855473100950141190230) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117024664621465828) (lf 792710504929165324) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3457357))) (node (node (node (lf 2483200005) (lf 3539327) (lf 2483200005) (lf 2483200005)) (node (lf 129204361732267) (lf 8265123224305089069100) (lf 129204361732267) (lf 129204361732267)) (node (lf 119311307415701) (lf 792723702222815268) (lf 119311307415701) (lf 119311307415701)) (node (lf 974899) (lf 828753601907441700) (lf 974899) (lf 974899))) (node (node (lf 1695903) (lf 1035945571099918422) (lf 1695903) (lf 1695903)) (node (lf 3959873587) (lf 125351037042746) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956933029675162) (lf 1130525566220091472) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140754267504860) (lf 999900284157935664) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 118209782145171) (lf 7896161312436369653788) (lf 118209782145171) (lf 118209782145171)) (node (lf 5033746499) (lf 1080989262411497544) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 972881982244192264) (lf 1859683) (lf 1859683)) (node (lf 3326247) (lf 127557845893208) (lf 3326247) (lf 3326247))) (node (node (lf 14966841503) (lf 963886874261880872) (lf 14966841503) (lf 14966841503)) (node (lf 1495245659191197708) (lf 8855491117547673960538) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 9224444023324234498218) (lf 7231799298206673846292) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3391835))) (node (node (node (lf 319495) (lf 126452897726504) (lf 319495) (lf 319495)) (node (lf 11068316686594672459788) (lf 100060390441014) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 135804653068439) (lf 1130534359494672422) (lf 135804653068439) (lf 135804653068439)) (node (lf 991349) (lf 7969876235535350530084) (lf 991349) (lf 991349))) (node (node (lf 14026940553) (lf 774704900767809564) (lf 14026940553) (lf 14026940553)) (node (lf 1499191) (lf 1008926169741606970) (lf 1499191) (lf 1499191)) (node (lf 14832853205) (lf 828743704423596040) (lf 14832853205) (lf 14832853205)) (node (lf 3285391) (lf 8191327243009885143088) (lf 3285391) (lf 3285391))) (node (node (lf 1515657) (lf 8486484144393913319452) (lf 1515657) (lf 1515657)) (node (lf 55531042021381) (lf 8412697198885266473044) (lf 55531042021381) (lf 55531042021381)) (node (lf 1603345245797105700) (lf 8191291192222633558024) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3359031) (lf 127557308121158) (lf 3359031) (lf 3359031))) (node (node (lf 12013838499) (lf 1053962166686400552) (lf 12013838499) (lf 12013838499)) (node (lf 16040730831) (lf 16845881461) (lf 16040730831) (lf 16040730831)) (node (lf 7449960527) (lf 882809990501924884) (lf 7449960527) (lf 7449960527)) (lf 3359079)))) (node (node (node (node (lf 155659) (lf 3391859) (lf 155659) (lf 155659)) (node (lf 125905692565637) (lf 954857684640153644) (lf 125905692565637) (lf 125905692565637)) (node (lf 5839167571) (lf 104463000838156) (lf 5839167571) (lf 5839167571)) (node (lf 202317723467824) (lf 747680006213517334) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1663115) (lf 1116992772475125814) (lf 1663115) (lf 1663115)) (node (lf 11879702699) (lf 9150539923744552026166) (lf 11879702699) (lf 11879702699)) (node (lf 12691900407449987498056) (lf 1130525564072607792) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1117028512710705334) (lf 1071957877524906022) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1243008891726479364) (lf 9150359765465805717532) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 2039993) (lf 963886874261880904) (lf 2039993) (lf 2039993)) (node (lf 1008928926708973726) (lf 7674539163777948139528) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3260687) (lf 15570763846) (lf 3260687) (lf 3260687))) (node (node (lf 15944730714125) (lf 981879282806915112) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933166964745) (lf 8634058128869695373398) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407277777063) (lf 8191020978444014092300) (lf 131407277777063) (lf 131407277777063)) (lf 3227975))) (node (node (node (lf 1335435) (lf 3391869) (lf 1335435) (lf 1335435)) (node (lf 26940786663461) (lf 1116987273641525292) (lf 26940786663461) (lf 26940786663461)) (node (lf 51133264076869) (lf 1130500273828397082) (lf 51133264076869) (lf 51133264076869)) (node (lf 9445818464107210014928) (lf 127553415725078) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1187979) (lf 128651921014856) (lf 1187979) (lf 1187979)) (node (lf 3288670225) (lf 8855446061760190873654) (lf 3288670225) (lf 3288670225)) (node (lf 52232909840411) (lf 138003609010270) (lf 52232909840411) (lf 52232909840411)) (node (lf 2056427) (lf 882806693443436586) (lf 2056427) (lf 2056427))) (node (node (lf 14295474325) (lf 1053928081825677340) (lf 14295474325) (lf 14295474325)) (node (lf 12819284126) (lf 1026940568519524424) (lf 12819284126) (lf 12819284126)) (node (lf 15101321433) (lf 1044931879700398088) (lf 15101321433) (lf 15101321433)) (node (lf 3277083) (lf 972885284402954308) (lf 3277083) (lf 3277083))) (node (node (lf 2080595991) (lf 128649974464552) (lf 2080595991) (lf 2080595991)) (node (lf 1053955576127045770) (lf 8412724223781565628506) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136355549880548) (lf 882806691430170636) (lf 136355549880548) (lf 136355549880548)) (lf 3342673))) (node (node (node (lf 10000343173) (lf 85771235573788) (lf 10000343173) (lf 10000343173)) (node (lf 1053937981860438154) (lf 8855419034664868462636) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 972894631594852500) (lf 1130534359360454692) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 13651122103079349665842) (lf 7969759141945038684196) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1140957193) (lf 1008926172627337306) (lf 1140957193) (lf 1140957193)) (node (lf 1466515) (lf 136347495497786) (lf 1466515) (lf 1466515)) (node (lf 1810525) (lf 138004280361054) (lf 1810525) (lf 1810525)) (node (lf 25636552798) (lf 127556100948016) (lf 25636552798) (lf 25636552798))) (node (node (lf 12416376981) (lf 8486457122796149047324) (lf 12416376981) (lf 12416376981)) (node (lf 6644392003) (lf 1117019159478976584) (lf 6644392003) (lf 6644392003)) (node (lf 7181492323) (lf 7674728314962298044424) (lf 7181492323) (lf 7181492323)) (node (lf 3162411) (lf 999906875724578884) (lf 3162411) (lf 3162411))) (node (node (lf 1286289) (lf 1035944469373550632) (lf 1286289) (lf 1286289)) (node (lf 5436465227) (lf 9150612004428334268512) (lf 5436465227) (lf 5436465227)) (node (lf 16175177963) (lf 828753600833699860) (lf 16175177963) (lf 16175177963)) (lf 3318163))) (node (node (node (lf 1368199) (lf 131950455947304) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 1026920777309962294) (lf 97318390243469) (lf 97318390243469)) (node (lf 1108004270019068054) (lf 138000118366250) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 991351) (lf 8191327236412815376420) (lf 991351) (lf 991351))) (node (node (lf 1204243) (lf 954848888546983964) (lf 1204243) (lf 1204243)) (node (lf 1396180759362289686) (lf 1080983764853276730) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 14832803997) (lf 7969660047360073564168) (lf 14832803997) (lf 14832803997)) (node (lf 3449251) (lf 12752191558) (lf 3449251) (lf 3449251))) (node (node (lf 972878684649324680) (lf 8412724189696705167388) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 125358554259650) (lf 9150566961834990714964) (lf 125358554259650) (lf 125358554259650)) (node (lf 128108474425509) (lf 1044953869933281288) (lf 128108474425509) (lf 128108474425509)) (node (lf 3359035) (lf 8191327257303536304202) (lf 3359035) (lf 3359035))) (node (node (lf 15235080355) (lf 1080987063388209192) (lf 15235080355) (lf 15235080355)) (node (lf 1071978771065200842) (lf 1130494775062216712) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 132507192090799) (lf 7969876226739257507860) (lf 132507192090799) (lf 132507192090799)) (lf 3391851)))) (node (node (node (node (lf 548883) (lf 3539315) (lf 548883) (lf 548883)) (node (lf 56628540153895) (lf 1035922479140782124) (lf 56628540153895) (lf 56628540153895)) (node (lf 14430150867) (lf 1130525561656688652) (lf 14430150867) (lf 14430150867)) (node (lf 132507192074449) (lf 882806692101259286) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 95118293082253) (lf 123154631229498) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452199) (lf 8486466144289054965814) (lf 11745452199) (lf 11745452199)) (node (lf 136904298930391) (lf 16845881528) (lf 136904298930391) (lf 136904298930391)) (node (lf 1693419988264583256) (lf 936839987327451174) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1220755) (lf 8264961085922410414108) (lf 1220755) (lf 1220755)) (node (lf 1414163272303001626) (lf 1035944469373550664) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 1843297) (lf 7674584199774221926408) (lf 1843297) (lf 1843297)) (node (lf 3195157) (lf 999910180299456586) (lf 3195157) (lf 3195157))) (node (node (lf 10478164998020038606868) (lf 1080958476085461032) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 48933703852041) (lf 8486511197877514797142) (lf 48933703852041) (lf 48933703852041)) (node (lf 1071984270166999206) (lf 855774098549407756) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3375433))) (node (node (node (lf 1597603) (lf 3506557) (lf 1597603) (lf 1597603)) (node (lf 1333091880732508196) (lf 8634031084182186917932) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 102762974726248130400632900) (lf 137999044624410) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445818464106941382832) (lf 104465953931290) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1695889) (lf 136348770959432) (lf 1695889) (lf 1695889)) (node (lf 132503030833297) (lf 9150620988537844842550) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610379350219) (lf 138002668585030) (lf 122610379350219) (lf 122610379350219)) (node (lf 761917) (lf 972881984525893674) (lf 761917) (lf 761917))) (node (node (lf 47832447049751) (lf 963856087936204828) (lf 47832447049751) (lf 47832447049751)) (node (lf 21475328048) (lf 1117012562409111624) (lf 21475328048) (lf 21475328048)) (node (lf 123709890961617) (lf 936849886690279432) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178789) (lf 122058542137414) (lf 3178789) (lf 3178789))) (node (node (lf 1302679) (lf 117653516124200) (lf 1302679) (lf 1302679)) (node (lf 5436432453) (lf 9150593986731289870426) (lf 5436432453) (lf 5436432453)) (node (lf 1630363545429098570) (lf 127555697999884) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3424597))) (node (node (node (lf 11074117765) (lf 1008892087498440732) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 8855446056262632734764) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232775721031) (lf 138001058676774) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023603) (lf 7969786163542802956324) (lf 2023603) (lf 2023603))) (node (node (lf 5435957257) (lf 1117012563684425818) (lf 5435957257) (lf 5435957257)) (node (lf 12416606357) (lf 1053958868151468090) (lf 12416606357) (lf 12416606357)) (node (lf 6241869853) (lf 7231754255613330292744) (lf 6241869853) (lf 6241869853)) (node (lf 17248952545) (lf 7969876242132420296752) (lf 17248952545) (lf 17248952545))) (node (node (lf 1777815) (lf 8043744272225569259548) (lf 1777815) (lf 1777815)) (node (lf 14161633475) (lf 8043744303011894837332) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 909801896486158344) (lf 15369789603) (lf 15369789603)) (node (lf 3309867) (lf 8191327254005001420868) (lf 3309867) (lf 3309867))) (node (node (lf 123155906789520) (lf 981902372551442472) (lf 123155906789520) (lf 123155906789520)) (node (lf 5302214727) (lf 9150621013826612281444) (lf 5302214727) (lf 5302214727)) (node (lf 16175177901) (lf 828759098391920660) (lf 16175177901) (lf 16175177901)) (lf 3490145))) (node (node (node (lf 9740205138888510980100) (lf 94567060275244) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 792728653582860428) (lf 1008906378532159542) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53332287348821) (lf 138004279935018) (lf 53332287348821) (lf 53332287348821)) (node (lf 974951) (lf 792724798580326438) (lf 974951) (lf 974951))) (node (node (lf 5570256915) (lf 1080949679992406044) (lf 5570256915) (lf 5570256915)) (node (lf 105015777091735) (lf 1053965465221333050) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510338139) (lf 5682272789415183171592) (lf 6510338139) (lf 6510338139)) (node (lf 3383707) (lf 122058542874718) (lf 3383707) (lf 3383707))) (node (node (lf 85231410240267290920763402) (lf 9150593952646429409308) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125358554259588) (lf 8855446078252865290324) (lf 125358554259588) (lf 125358554259588)) (node (lf 1062977070778040516) (lf 5682263784414951669772) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3522875) (lf 1044953874765119568) (lf 3522875) (lf 3522875))) (node (node (lf 1351717) (lf 1080990361923141672) (lf 1351717) (lf 1351717)) (node (lf 7584096337) (lf 138001461084168) (lf 7584096337) (lf 7584096337)) (node (lf 131407411994799) (lf 972858889278636052) (lf 131407411994799) (lf 131407411994799)) (lf 3244399)))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 1138821) (lf 1138821)) (node (lf 100617059360931) (lf 954857684640268332) (lf 100617059360931) (lf 100617059360931)) (node (lf 14698602707) (lf 1130494776001740822) (lf 14698602707) (lf 14698602707)) (node (lf 132507191877809) (lf 999900282413105174) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 774698310208405636) (lf 116557292929096) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040452263) (lf 8412697182392592056374) (lf 16040452263) (lf 16040452263)) (node (lf 15101272277) (lf 16846225592) (lf 15101272277) (lf 15101272277)) (node (lf 141303956185305) (lf 7969903258232626429990) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14295408787) (lf 9150404801462079504412) (lf 14295408787) (lf 14295408787)) (node (lf 499771) (lf 981902372551442504) (lf 499771) (lf 499771)) (node (lf 12986944728738600517712) (lf 7674593206973476683784) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211543) (lf 999917876880851032) (lf 3211543) (lf 3211543))) (node (node (lf 14832345243) (lf 1008906378532012072) (lf 14832345243) (lf 14832345243)) (node (lf 1663051) (lf 8486529212276024311894) (lf 1663051) (lf 1663051)) (node (lf 132506789404901) (lf 7453232280287582666764) (lf 132506789404901) (lf 132506789404901)) (lf 3195211))) (node (node (node (lf 1409359877) (lf 3408255) (lf 1409359877) (lf 1409359877)) (node (lf 58827831861283) (lf 8265105209906579554348) (lf 58827831861283) (lf 58827831861283)) (node (lf 119311307530437) (lf 1130525562596212762) (lf 119311307530437) (lf 119311307530437)) (node (lf 958547) (lf 104463939977242) (lf 958547) (lf 958547))) (node (node (lf 1302663) (lf 1117009264881107028) (lf 1302663) (lf 1302663)) (node (lf 1080961229026328720) (lf 116553870278714) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610245066955) (lf 1130522267282505802) (lf 122610245066955) (lf 122610245066955)) (node (lf 2056413) (lf 882806693846089776) (lf 2056413) (lf 2056413))) (node (node (lf 84023517546408279781031942) (lf 1035913683047874588) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 21475328048) (lf 1080987063388209224) (lf 21475328048) (lf 21475328048)) (node (lf 15101272273) (lf 1071957875511640072) (lf 15101272273) (lf 15101272273)) (node (lf 3211559) (lf 972891881472720976) (lf 3211559) (lf 3211559))) (node (node (lf 12819095707) (lf 126450682888232) (lf 12819095707) (lf 12819095707)) (node (lf 5436383245) (lf 9150612001129799385178) (lf 5436383245) (lf 5436383245)) (node (lf 131407411962027) (lf 936825693676290060) (lf 131407411962027) (lf 131407411962027)) (lf 3490135))) (node (node (node (lf 13221798021) (lf 9328721960) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 9150620983040286703660) (lf 26941055082509) (lf 26941055082509)) (node (lf 65426780905495) (lf 1130514568285077542) (lf 65426780905495) (lf 65426780905495)) (node (lf 1859795) (lf 936849888569327652) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 1117018061242564708) (lf 11879456909) (lf 11879456909)) (node (lf 12349489300) (lf 1026938369496236090) (lf 12349489300) (lf 12349489300)) (node (lf 761941) (lf 7969624018563054534664) (lf 761941) (lf 761941)) (node (lf 3195139) (lf 127555160555568) (lf 3195139) (lf 3195139))) (node (node (lf 1515669) (lf 8855401011470265925660) (lf 1515669) (lf 1515669)) (node (lf 5704851525) (lf 8634040113371674230868) (lf 5704851525) (lf 5704851525)) (node (lf 15772442819) (lf 127552476200968) (lf 15772442819) (lf 15772442819)) (node (lf 3522861) (lf 972888576092618822) (lf 3522861) (lf 3522861))) (node (node (lf 6644080675) (lf 1117010363385823272) (lf 6644080675) (lf 6644080675)) (node (lf 7449731143) (lf 9150639029324633423974) (lf 7449731143) (lf 7449731143)) (node (lf 7584211051) (lf 101165002440724) (lf 7584211051) (lf 7584211051)) (lf 3424613))) (node (node (node (lf 1138699) (lf 954863185889493046) (lf 1138699) (lf 1138699)) (node (lf 1062946280693858444) (lf 1080963973643829302) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 66526963769431) (lf 104465416757296) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798647) (lf 104465954029606) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161191059) (lf 774704902646890524) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 1080989262411497530) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6376087639) (lf 675614715594063880) (lf 6376087639) (lf 6376087639)) (node (lf 3260681) (lf 909834889216999492) (lf 3260681) (lf 3260681))) (node (node (lf 120407060603027) (lf 9150611967044938924060) (lf 120407060603027) (lf 120407060603027)) (node (lf 98531217821732469624815622) (lf 9150611997831264501844) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1062977070777794724) (lf 6493920523659648335884) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3440961)) (node (node (lf 10773096719422698307588) (lf 1117024657037197352) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 132506252353681) (lf 1130525561388253192) (lf 132506252353681) (lf 132506252353681)) (node (lf 1080995317913600174) (lf 8191291198819703324692) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3375473))))) (node (node (node (node (node (lf 155653) (lf 3506545) (lf 155653) (lf 155653)) (node (lf 15369281699) (lf 8855256905078282829868) (lf 15369281699) (lf 15369281699)) (node (lf 1080987069898670224) (lf 1130496974353940492) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 202317723713616) (lf 855768601662275606) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1155211) (lf 1053942377691824182) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 8486457137089800208438) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769417) (lf 1130514568956166192) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577781975) (lf 972878685722574886) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161240211) (lf 8486276978811053899804) (lf 14161240211) (lf 14161240211)) (node (lf 1515703) (lf 1080992560946430010) (lf 1515703) (lf 1515703)) (node (lf 122610245099679) (lf 1044917586049024008) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162383) (lf 114361557975110) (lf 3162383) (lf 3162383))) (node (node (lf 981870491076804746) (lf 94561892663336) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 40136939708425) (lf 8265123247394833252438) (lf 40136939708425) (lf 40136939708425)) (node (lf 13208400238163494748198) (lf 7453151215494289850380) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3195205))) (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 1035927981061849222) (lf 1035922479140896812) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8043744303020015894674) (lf 138004279771158) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419314353) (lf 7969876227838769135638) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 385055) (lf 125353386082376) (lf 385055) (lf 385055)) (node (lf 3288703017) (lf 8412724203990356328502) (lf 3288703017) (lf 3288703017)) (node (lf 52233044189211) (lf 138002669486160) (lf 52233044189211) (lf 52233044189211)) (node (lf 1153058410315055288) (lf 855780697632538666) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1745045) (lf 1008892084880883740) (lf 1745045) (lf 1745045)) (node (lf 4094009373) (lf 1080981565829988424) (lf 4094009373) (lf 4094009373)) (node (lf 123710025212113) (lf 792708305905909768) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162395) (lf 130857454469230) (lf 3162395) (lf 3162395))) (node (node (lf 121506572181645) (lf 123151745237032) (lf 121506572181645) (lf 121506572181645)) (node (lf 129207314768067) (lf 9150621006130030886998) (lf 129207314768067) (lf 129207314768067)) (node (lf 131957033582820) (lf 7969786150348663422988) (lf 131957033582820) (lf 131957033582820)) (lf 3490125))) (node (node (node (lf 4630683653) (lf 9060024331) (lf 4630683653) (lf 4630683653)) (node (lf 129204227498147) (lf 8412697176895033917484) (lf 129204227498147) (lf 129204227498147)) (node (lf 121510330671253) (lf 1130500274499485732) (lf 121510330671253) (lf 121510330671253)) (node (lf 811091) (lf 747687702794911780) (lf 811091) (lf 811091))) (node (node (lf 1695919) (lf 1035945571368353878) (lf 1695919) (lf 1695919)) (node (lf 3691405331) (lf 126450682888250) (lf 3691405331) (lf 3691405331)) (node (lf 9224371956933029609626) (lf 138004280246352) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 7986864223) (lf 127555698294832) (lf 7986864223) (lf 7986864223))) (node (node (lf 7896026205551422750854) (lf 8043735265026314502172) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 5570617411) (lf 1117018059967332424) (lf 5570617411) (lf 5570617411)) (node (lf 6913040483) (lf 127556100620296) (lf 6913040483) (lf 6913040483)) (node (lf 3424553) (lf 130857454518382) (lf 3424553) (lf 3424553))) (node (node (lf 1302685) (lf 981901273039798312) (lf 1302685) (lf 1302685)) (node (lf 1495245658788495372) (lf 9150639022727563657306) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 9224444023324234301610) (lf 855774099086278676) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473755))) (node (node (node (lf 581639) (lf 126450682626059) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 954863182198292534) (lf 97318390292645) (lf 97318390292645)) (node (lf 1108007568621101266) (lf 1130500274902138922) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 958565) (lf 936838887815823396) (lf 958565) (lf 958565))) (node (node (lf 1450129) (lf 819740897712603164) (lf 1450129) (lf 1450129)) (node (lf 30239992635415) (lf 1026940568519524410) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832853149) (lf 7231790284410349322248) (lf 14832853149) (lf 14832853149)) (node (lf 3293443) (lf 1044953872617635888) (lf 3293443) (lf 3293443))) (node (node (lf 1777801) (lf 8634058096983858167836) (lf 1777801) (lf 1777801)) (node (lf 97926681115941660810297348) (lf 8486484175180238897236) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13134604253569890156580) (lf 1044949471886704648) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3408183) (lf 999917870841004102) (lf 3408183) (lf 3408183))) (node (node (lf 15235063971) (lf 1080983764853276712) (lf 15235063971) (lf 15235063971)) (node (lf 14966972619) (lf 1130480481410842632) (lf 14966972619) (lf 14966972619)) (node (lf 110620845065368920025317422) (lf 972881983049498644) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3424615)))) (node (node (node (node (lf 286731) (lf 3424627) (lf 286731) (lf 286731)) (node (lf 15369281669) (lf 963864884029112364) (lf 15369281669) (lf 15369281669)) (node (lf 6107603027) (lf 138001461116940) (lf 6107603027) (lf 6107603027)) (node (lf 132507192107241) (lf 828759098526138390) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1155085) (lf 9060286522) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 8043744286519220420662) (lf 11879702695) (lf 11879702695)) (node (lf 123709622509781) (lf 138004279984176) (lf 123709622509781) (lf 123709622509781)) (node (lf 2039929) (lf 972881984257458214) (lf 2039929) (lf 2039929))) (node (node (lf 10182981046450943836164) (lf 819740897981153308) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 33539064422427) (lf 981901273039798344) (lf 33539064422427) (lf 33539064422427)) (node (lf 1008928926708908190) (lf 7969687068957837836296) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293455) (lf 130854232637510) (lf 3293455) (lf 3293455))) (node (node (lf 33537051025421) (lf 1008900880973791272) (lf 33537051025421) (lf 33537051025421)) (node (lf 48933703852101) (lf 8855419057754612645974) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805324288167) (lf 1044916486805815308) (lf 135805324288167) (lf 135805324288167)) (lf 3260743))) (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 7896161321232462676012) (lf 22542605918217) (lf 22542605918217)) (node (lf 51133264076821) (lf 138001058578458) (lf 51133264076821) (lf 51133264076821)) (node (lf 9445818464107210014896) (lf 7969930271034297679894) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1187975) (lf 128652189450312) (lf 1187975) (lf 1187975)) (node (lf 7583703081) (lf 9150593966940080570422) (lf 7583703081) (lf 7583703081)) (node (lf 12765570287955625001034) (lf 16846225598) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 2056411) (lf 936849888971980842) (lf 2056411) (lf 2056411))) (node (node (lf 14295408773) (lf 1080949679992553500) (lf 14295408773) (lf 14295408773)) (node (lf 12819218590) (lf 1035947767908483144) (lf 12819218590) (lf 12819218590)) (node (lf 141302345490641) (lf 104465953783816) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293467) (lf 127556503715908) (lf 3293467) (lf 3293467))) (node (node (lf 6375596059) (lf 131948912001064) (lf 6375596059) (lf 6375596059)) (node (lf 1053962173398212746) (lf 8486511200076538052698) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1925227) (lf 909828289194442764) (lf 1925227) (lf 1925227)) (lf 3342675))) (node (node (node (lf 11074084997) (lf 85770967253020) (lf 11074084997) (lf 11074084997)) (node (lf 1053936882281627786) (lf 9150566939844758159404) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 990909030104334484) (lf 1130496976098770982) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056439) (lf 828759099465662500) (lf 2056439) (lf 2056439))) (node (node (lf 3288473613) (lf 1035947770123173978) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 963886874261880890) (lf 12282388643) (lf 12282388643)) (node (lf 6510321755) (lf 1130534363252768862) (lf 6510321755) (lf 6510321755)) (node (lf 25636487262) (lf 1071961176730878000) (lf 25636487262) (lf 25636487262))) (node (node (lf 14563860629) (lf 8634031075386093895708) (lf 14563860629) (lf 14563860629)) (node (lf 13624713411) (lf 1080992560946430024) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 7969876220142187741192) (lf 15504023779) (lf 15504023779)) (node (lf 3195179) (lf 127556502732868) (lf 3195179) (lf 3195179))) (node (node (lf 1843357) (lf 1053958868151468072) (lf 1843357) (lf 1843357)) (node (lf 5436465223) (lf 9150621011627589025888) (lf 5436465223) (lf 5436465223)) (node (lf 15906726117) (lf 7231871355800711905300) (lf 15906726117) (lf 15906726117)) (lf 3342687))) (node (node (node (lf 1122313) (lf 131950724382760) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 1116992771199549494) (lf 130304007577765) (lf 130304007577765)) (node (lf 1108007568621101206) (lf 1130514568553513002) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 8121147495) (lf 1044953871812329508) (lf 8121147495) (lf 8121147495))) (node (node (lf 1543675923) (lf 981870486713860124) (lf 1543675923) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 1117012562409111610) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008927827197329564) (lf 8191020976244990836744) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3482023) (lf 111063426596938) (lf 3482023) (lf 3482023))) (node (node (lf 1269787) (lf 8486511165991677591580) (lf 1269787) (lf 1269787)) (node (lf 116561454579844) (lf 8412724220483030745172) (lf 116561454579844) (lf 116561454579844)) (node (lf 125909316706469) (lf 8781623031379431981064) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391803) (lf 1044953874362466378) (lf 3391803) (lf 3391803))) (node (node (lf 12013887651) (lf 1117015860944044072) (lf 12013887651) (lf 12013887651)) (node (lf 1712209) (lf 1130496974085505032) (lf 1712209) (lf 1712209)) (node (lf 132507192058063) (lf 8191237155624174780436) (lf 132507192058063) (lf 132507192058063)) (lf 3441003)))) (node (node (node (node (lf 548899) (lf 3252619) (lf 548899) (lf 548899)) (node (lf 88858040197222780681601030) (lf 1053936877918699564) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698586323) (lf 1130534357749841932) (lf 14698586323) (lf 14698586323)) (node (lf 132507192074417) (lf 101165136658454) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 95118293049477) (lf 125353654517818) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226795) (lf 8634040096878999814198) (lf 12819226795) (lf 12819226795)) (node (lf 15101272279) (lf 138002266783818) (lf 15101272279) (lf 15101272279)) (node (lf 206716307144792) (lf 972868784883286054) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 14295408787) (lf 8412535038512355262492) (lf 14295408787) (lf 14295408787)) (node (lf 1414163272302936090) (lf 1053958868151468104) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 53332690051161) (lf 1044925282630533128) (lf 53332690051161) (lf 53332690051161)) (node (lf 3227925) (lf 972891881070067792) (lf 3227925) (lf 3227925))) (node (node (lf 10478164998020038557708) (lf 1116987273641295912) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12101460473106039095364) (lf 8634085150467459645526) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1108013067185963174) (lf 7969732107153134878732) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3424585))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333091880732491784) (lf 8855392013067104190508) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 102762974726248130400632852) (lf 1130514567479771162) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445818463007429755056) (lf 936849887898239002) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1302667) (lf 963886877550231636) (lf 1302667) (lf 1302667)) (node (lf 97318457409680) (lf 8855491097756464660534) (lf 97318457409680) (lf 97318457409680)) (node (lf 122610379350171) (lf 138003608223814) (lf 122610379350171) (lf 122610379350171)) (node (lf 208914994659388) (lf 127556100898858) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 10256632915856606773254) (lf 981870486714122268) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 21475328048) (lf 1026943867054456904) (lf 21475328048) (lf 21475328048)) (node (lf 15101305049) (lf 972878683709308936) (lf 15101305049) (lf 15101305049)) (node (lf 3195173) (lf 15570812998) (lf 3195173) (lf 3195173))) (node (node (lf 1564831) (lf 119852807815208) (lf 1564831) (lf 1564831)) (node (lf 5436432397) (lf 8486529214475047567450) (lf 5436432397) (lf 5436432397)) (node (lf 1630363545429098538) (lf 882809989965053964) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3473749))) (node (node (node (lf 13221601413) (lf 1053928084040663068) (lf 13221601413) (lf 13221601413)) (node (lf 33538393350187) (lf 9150593961442522431532) (lf 33538393350187) (lf 33538393350187)) (node (lf 52232775720983) (lf 138001461329958) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056419) (lf 1044931881579446308) (lf 2056419) (lf 2056419))) (node (node (lf 5436219409) (lf 1026943869403299936) (lf 5436219409) (lf 5436219409)) (node (lf 12013838485) (lf 1080980466318344250) (lf 12013838485) (lf 12013838485)) (node (lf 6510321749) (lf 630578719320277000) (lf 6510321749) (lf 6510321749)) (node (lf 141303889133792) (lf 936845484885590064) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 12416376969) (lf 8265105201110486532124) (lf 12416376969) (lf 12416376969)) (node (lf 15235375299) (lf 8265105231896812109908) (lf 15235375299) (lf 15235375299)) (node (lf 15772475619) (lf 936823494653034504) (lf 15772475619) (lf 15772475619)) (node (lf 3326251) (lf 1044953873959813188) (lf 3326251) (lf 3326251))) (node (node (lf 1335331) (lf 1008923970718318632) (lf 1335331) (lf 1335331)) (node (lf 6375989323) (lf 9150639028225121796196) (lf 6375989323) (lf 6375989323)) (node (lf 15906676909) (lf 7231916391796985692180) (lf 15906676909) (lf 15906676909)) (lf 3514795))) (node (node (node (lf 79791760605864921497911300) (lf 94567328710700) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062946280693907620) (lf 1026920777310076982) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48934106603593) (lf 1130534359763107882) (lf 48934106603593) (lf 48934106603593)) (node (lf 974935) (lf 7453277330577507614758) (lf 974935) (lf 974935))) (node (node (lf 10134659219) (lf 1116978477548240924) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 1080987063388209210) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510338135) (lf 6124994647185017716744) (lf 6510338135) (lf 6510338135)) (node (lf 3178761) (lf 15570813112) (lf 3178761) (lf 3178761))) (node (node (lf 85232590831888008332066826) (lf 8486529180390187106332) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 56630687899719) (lf 9150593983432754987092) (lf 56630687899719) (lf 56630687899719)) (node (lf 1062977070778040484) (lf 6051198665889813790732) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3350935) (lf 8781623070961850581072) (lf 3350935) (lf 3350935))) (node (node (lf 24741763391493) (lf 1117019159478976552) (lf 24741763391493) (lf 24741763391493)) (node (lf 62128917192777) (lf 137997836664840) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080995317913796814) (lf 999880487445512212) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 127005875298467) (lf 963864884029227052) (lf 127005875298467) (lf 127005875298467)) (node (lf 14430134467) (lf 1130496975025029142) (lf 14430134467) (lf 14430134467)) (node (lf 132507057856721) (lf 127555698081814) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 774704907479523466) (lf 117656804573256) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16040583343) (lf 8486484158687564480566) (lf 16040583343) (lf 16040583343)) (node (lf 16711885013) (lf 138004682702958) (lf 16711885013) (lf 16711885013)) (node (lf 141303956185273) (lf 7969930279830390702118) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1286293) (lf 85766739279900) (lf 1286293) (lf 1286293)) (node (lf 4094124077) (lf 1008923970718318664) (lf 4094124077) (lf 4094124077)) (node (lf 1585320401457348696) (lf 7969741112153366380552) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227927) (lf 127557845844056) (lf 3227927) (lf 3227927))) (node (node (lf 86322065875085) (lf 1053942375476805672) (lf 86322065875085) (lf 86322065875085)) (node (lf 6107553867) (lf 8634103164865969160278) (lf 6107553867) (lf 6107553867)) (node (lf 136904835916005) (lf 7969759128750899150860) (lf 136904835916005) (lf 136904835916005)) (lf 3244363))) (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 8486466138791496826924) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 117112149942421) (lf 138004279803930) (lf 117112149942421) (lf 117112149942421)) (node (lf 958515) (lf 936853186433122330) (lf 958515) (lf 958515))) (node (node (lf 1433735) (lf 1117009265149542484) (lf 1433735) (lf 1433735)) (node (lf 131953275027600) (lf 117653516124218) (lf 131953275027600) (lf 131953275027600)) (node (lf 122610245001371) (lf 1130525565817438282) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105581) (lf 101166881488944) (lf 2105581) (lf 2105581))) (node (node (lf 14429642899) (lf 1053928081825792028) (lf 14429642899) (lf 14429642899)) (node (lf 1597507) (lf 1117015860944044104) (lf 1597507) (lf 1597507)) (node (lf 17248821465) (lf 882809989696618504) (lf 17248821465) (lf 17248821465)) (node (lf 3227943) (lf 127557309022288) (lf 3227943) (lf 3227943))) (node (node (lf 14966579355) (lf 128649974579240) (lf 14966579355) (lf 14966579355)) (node (lf 6241787917) (lf 8634112174264247173210) (lf 6241787917) (lf 6241787917)) (node (lf 131407411765419) (lf 972854491232124940) (lf 131407411765419) (lf 131407411765419)) (lf 3178841))) (node (node (node (lf 1105927) (lf 117656804573224) (lf 1105927) (lf 1105927)) (node (lf 33538393350157) (lf 8855491092258906521644) (lf 33538393350157) (lf 33538393350157)) (node (lf 103367511432038939215151174) (lf 1130517866820010022) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859763) (lf 127555698196516) (lf 1859763) (lf 1859763))) (node (node (lf 14026940557) (lf 1080990363466727526) (lf 14026940557) (lf 14026940557)) (node (lf 101167016476820) (lf 1035945568885194810) (lf 101167016476820) (lf 101167016476820)) (node (lf 6241820701) (lf 5534689829625983565832) (lf 6241820701) (lf 6241820701)) (node (lf 3227907) (lf 7969903263730184568880) (lf 3227907) (lf 3227907))) (node (node (lf 1777813) (lf 9150548916650155622428) (lf 1777813) (lf 1777813)) (node (lf 6778593349) (lf 8855401042256591503444) (lf 6778593349) (lf 6778593349)) (node (lf 15772442787) (lf 7674755336560062316552) (lf 15772442787) (lf 15772442787)) (node (lf 3178801) (lf 127556905418822) (lf 3178801) (lf 3178801))) (node (node (lf 2886000675) (lf 1008926169741606952) (lf 2886000675) (lf 2886000675)) (node (lf 7449862223) (lf 9150666050922397696102) (lf 7449862223) (lf 7449862223)) (node (lf 7584211047) (lf 936849887495585812) (lf 7584211047) (lf 7584211047)) (lf 3457381))) (node (node (node (lf 106507) (lf 963870384875814966) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 1116992771199664182) (lf 1433647) (lf 1433647)) (node (lf 66526426882121) (lf 138001461411888) (lf 66526426882121) (lf 66526426882121)) (node (lf 7986667575) (lf 882806693175001126) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403111059) (lf 7822194192156302082076) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 1117018059967332410) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6376087583) (lf 7453160220494521352200) (lf 6376087583) (lf 6376087583)) (node (lf 3293449) (lf 936856486981271620) (lf 3293449) (lf 3293449))) (node (node (lf 120407194820755) (lf 9150620974244193681436) (lf 120407194820755) (lf 120407194820755)) (node (lf 98531217821735768226848774) (lf 9150621005030519259220) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892455) (lf 828743704692031500) (lf 1892455) (lf 1892455)) (lf 3473729)) (node (node (lf 88255274378863047984037892) (lf 819749694074175532) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 131956429430990) (lf 666609718516678668) (lf 131956429430990) (lf 131956429430990)) (node (lf 1080995317645164718) (lf 1044949472692011028) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 3408241))))) (node (node (node (node (node (lf 286725) (lf 3539313) (lf 286725) (lf 286725)) (node (lf 11611185285) (lf 9150404810258172526636) (lf 11611185285) (lf 11611185285)) (node (lf 131956429430928) (lf 792710508083281932) (lf 131956429430928) (lf 131956429430928)) (node (lf 202317723713584) (lf 738672806958759958) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1269899) (lf 1080963975187660854) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 8634031089679745056822) (lf 7449468971) (lf 7449468971)) (node (lf 12691792317210438565960) (lf 1130517867491098672) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16577781943) (lf 999900283486847014) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 8633850931400998748188) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 1117021358502264890) (lf 16711622839) (lf 16711622839)) (node (lf 1008928926708973774) (lf 855768600722751496) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3211535) (lf 118759604551750) (lf 3211535) (lf 3211535))) (node (node (lf 981871590588432522) (lf 94562832187432) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 48933703852103) (lf 8412697199984778100822) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108608643239) (lf 7674512144379207122956) (lf 128108608643239) (lf 128108608643239)) (lf 3162439))) (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 1035927981531652230) (lf 1053936877918814252) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1744981) (lf 1130494776270176282) (lf 1744981) (lf 1744981)) (node (lf 132506789224625) (lf 936831191234428950) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 647199) (lf 125353654517832) (lf 647199) (lf 647199)) (node (lf 62125695672361) (lf 8486511180285328752694) (lf 62125695672361) (lf 62125695672361)) (node (lf 51133398278171) (lf 118760007442520) (lf 51133398278171) (lf 51133398278171)) (node (lf 1121531562716496056) (lf 7969786166841337839658) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10537312389) (lf 1026906483658801180) (lf 10537312389) (lf 10537312389)) (node (lf 105015575691422) (lf 1117010363385823304) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101321437) (lf 7674638242969750470664) (lf 15101321437) (lf 15101321437)) (node (lf 3195163) (lf 107764890779716) (lf 3195163) (lf 3195163))) (node (node (lf 990878240020267148) (lf 125351036928040) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1053962173398212802) (lf 9150639020528540401750) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136355080093924) (lf 8781442889593360089100) (lf 136355080093924) (lf 136355080093924)) (lf 3178833))) (node (node (node (lf 4630814725) (lf 774704907143184412) (lf 4630814725) (lf 4630814725)) (node (lf 783720904639398026) (lf 8486484153190006341676) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 990910679573217476) (lf 138001058660388) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 811059) (lf 7969741127546529169444) (lf 811059) (lf 811059))) (node (node (lf 7600842271574581133446) (lf 1080981567373705302) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1499315) (lf 128649974579258) (lf 1499315) (lf 1499315)) (node (lf 9224362949183415074970) (lf 1130534362313244752) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 210014640652382) (lf 1071957878195994672) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1237141) (lf 8265096193911231774748) (lf 1237141) (lf 1237141)) (node (lf 6644359235) (lf 1053968763756265544) (lf 6644359235) (lf 6644359235)) (node (lf 7181475939) (lf 882780298453483528) (lf 7181475939) (lf 7181475939)) (node (lf 3457321) (lf 936856480001867844) (lf 3457321) (lf 3457321))) (node (node (lf 15100797085) (lf 1008922871206674472) (lf 15100797085) (lf 15100797085)) (node (lf 1495245659191148556) (lf 9150666044325327929434) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 9224435015574619766954) (lf 738671707447132180) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3490139))) (node (node (node (lf 1122439) (lf 128651921014824) (lf 1122439) (lf 1122439)) (node (lf 97318390292621) (lf 981884780365168694) (lf 97318390292621) (lf 97318390292621)) (node (lf 999917878962176150) (lf 138001058709546) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 958549) (lf 972867685371658276) (lf 958549) (lf 958549))) (node (node (lf 1712273) (lf 85765799608348) (lf 1712273) (lf 1712273)) (node (lf 65424633159703) (lf 1035947767908483130) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101305045) (lf 666607516339306504) (lf 15101305045) (lf 15101305045)) (node (lf 3318163) (lf 1071984266475061296) (lf 3318163) (lf 3318163))) (node (node (lf 1777849) (lf 8855419025868775440412) (lf 1777849) (lf 1777849)) (node (lf 125908377182403) (lf 8634058127770183745620) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603345245796859940) (lf 8781587002582412951560) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3424567) (lf 127557845057606) (lf 3424567) (lf 3424567))) (node (node (lf 11476983971) (lf 1117012562409111592) (lf 11476983971) (lf 11476983971)) (node (lf 16040714443) (lf 1130485978969063432) (lf 16040714443) (lf 16040714443)) (node (lf 132507192090855) (lf 882786895523250196) (lf 132507192090855) (lf 132507192090855)) (lf 3457383)))) (node (node (node (node (lf 548875) (lf 3473779) (lf 548875) (lf 548875)) (node (lf 1026915284114751620) (lf 1008900880973905964) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6107619411) (lf 1130514566540247052) (lf 6107619411) (lf 6107619411)) (node (lf 132507192107185) (lf 792716002487304214) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3020136461) (lf 116557561364538) (lf 3020136461) (lf 3020136461)) (node (lf 12819243183) (lf 8265105215404137693238) (lf 12819243183) (lf 12819243183)) (node (lf 136903762043093) (lf 1130534360165761072) (lf 136903762043093) (lf 136903762043093)) (node (lf 1693419988264583256) (lf 127556100866086) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1243039678052057092) (lf 7822239228152575868956) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 32439015923739) (lf 1008922871206674504) (lf 32439015923739) (lf 32439015923739)) (node (lf 1008928926440472734) (lf 828752500516749320) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3326223) (lf 936859785516154954) (lf 3326223) (lf 3326223))) (node (node (lf 33537050976269) (lf 1035922479140667432) (lf 33537050976269) (lf 33537050976269)) (node (lf 44535120437257) (lf 9150566962934502342742) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108016365787996386) (lf 8781316788803793485836) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3293511))) (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 8043735273822407524396) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933972254741) (lf 138001461231642) (lf 48933972254741) (lf 48933972254741)) (node (lf 8892402629997261095088) (lf 1044953870872805398) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1302673) (lf 131950455947336) (lf 1302673) (lf 1302673)) (node (lf 91882494582086001678942224) (lf 8634103147273783115830) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12765570287955625000986) (lf 138004682752110) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 958557) (lf 972878685991010346) (lf 958557) (lf 958557))) (node (node (lf 1237015) (lf 1116978477548388380) (lf 1237015) (lf 1237015)) (node (lf 105015575691422) (lf 1053962166686400584) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101321425) (lf 882806691161735176) (lf 15101321425) (lf 15101321425)) (node (lf 3391773) (lf 114361960628294) (lf 3391773) (lf 3391773))) (node (node (lf 6375596055) (lf 136347495383080) (lf 6375596055) (lf 6375596055)) (node (lf 1053962173196812426) (lf 8634085152666482901082) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 61030076801067) (lf 936849886958714892) (lf 61030076801067) (lf 61030076801067)) (lf 3375445))) (node (node (node (lf 13221568645) (lf 954848888546885639) (lf 13221568645) (lf 13221568645)) (node (lf 1053937981793255562) (lf 8412724198492798189612) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 990910679573102740) (lf 1130500274633703462) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2023651) (lf 855780697229885476) (lf 2023651) (lf 2023651))) (node (node (lf 5435957261) (lf 1035947770391609434) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 1008922871206674490) (lf 12282388627) (lf 12282388627)) (node (lf 6241869909) (lf 5460866824533992112136) (lf 6241869909) (lf 6241869909)) (node (lf 17249018097) (lf 882802288686039088) (lf 17249018097) (lf 17249018097))) (node (node (lf 1237129) (lf 8855392004271011168284) (lf 1237129) (lf 1237129)) (node (lf 14161584323) (lf 1117021358502264904) (lf 14161584323) (lf 14161584323)) (node (lf 15772459235) (lf 8191237149027105013768) (lf 15772459235) (lf 15772459235)) (node (lf 3244331) (lf 7969903274725300846660) (lf 3244331) (lf 3244331))) (node (node (lf 15100780689) (lf 1080980466318344232) (lf 15100780689) (lf 15100780689)) (node (lf 6376005711) (lf 9150639026026098540640) (lf 6376005711) (lf 6376005711)) (node (lf 15906726061) (lf 747678906701889556) (lf 15906726061) (lf 15906726061)) (lf 3408225))) (node (node (node (lf 40134926016521) (lf 136348502523944) (lf 40134926016521) (lf 40134926016521)) (node (lf 130304007577741) (lf 954863182198407222) (lf 130304007577741) (lf 130304007577741)) (node (lf 1108007568553951382) (lf 1130517867088445482) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147479) (lf 828755801064947750) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812111379) (lf 1008892084880736284) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957927) (lf 1026943867054456890) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 1044916486537379848) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 114361961480272) (lf 3514795) (lf 3514795))) (node (node (lf 50031738724379) (lf 8634085118581622439964) (lf 50031738724379) (lf 50031738724379)) (node (lf 125357547602052) (lf 8486511196778003169364) (lf 125357547602052) (lf 125357547602052)) (node (lf 130307766132901) (lf 1044957168468213768) (lf 130307766132901) (lf 130307766132901)) (node (lf 3440955) (lf 8781623067663315697738) (lf 3440955) (lf 3440955))) (node (node (lf 15235113123) (lf 1080989262411497512) (lf 15235113123) (lf 15235113123)) (node (lf 6510223433) (lf 1130500272620437512) (lf 6510223433) (lf 6510223433)) (node (lf 132507192058031) (lf 1044942875622146068) (lf 132507192058031) (lf 132507192058031)) (lf 3457387)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 1080958476085575724) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14295916739) (lf 1130496974890811412) (lf 14295916739) (lf 14295916739)) (node (lf 141303419363537) (lf 936849887629803542) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 6346382602072256233604) (lf 128652189450298) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452267) (lf 9150548930943806783542) (lf 16040452267) (lf 16040452267)) (node (lf 16711885015) (lf 138002669437008) (lf 16711885015) (lf 16711885015)) (node (lf 141303956300009) (lf 999890383050162214) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10537312403) (lf 8633895967397272535068) (lf 10537312403) (lf 10537312403)) (node (lf 11584825526706189451290) (lf 1080980466318344264) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 53332690051153) (lf 828753600028393480) (lf 53332690051153) (lf 53332690051153)) (node (lf 3277077) (lf 999913478834339920) (lf 3277077) (lf 3277077))) (node (node (lf 10537361557) (lf 100060390408232) (lf 10537361557) (lf 10537361557)) (node (lf 12101460469257547055112) (lf 8855446079352376918102) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1108016365787996326) (lf 6494001588452941152268) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3457353))) (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 9150539918246993887276) (lf 1400875) (lf 1400875)) (node (lf 102762974726246480931749908) (lf 936833392740794394) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974965) (lf 127555698114586) (lf 974965) (lf 974965))) (node (node (lf 1433739) (lf 981901276059746388) (lf 1433739) (lf 1433739)) (node (lf 131953275027628) (lf 9150639002936354357302) (lf 131953275027628) (lf 131953275027628)) (node (lf 121510733439179) (lf 138004682096710) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105595) (lf 7969876238833885413418) (lf 2105595) (lf 2105595))) (node (node (lf 10256777031044682629126) (lf 1008892084880998428) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 2621500) (lf 1035951066443415624) (lf 2621500) (lf 2621500)) (node (lf 15101305041) (lf 999900281473581064) (lf 15101305041) (lf 15101305041)) (node (lf 3309861) (lf 972888582937837642) (lf 3309861) (lf 3309861))) (node (node (lf 1826975) (lf 123151745351720) (lf 1826975) (lf 1826975)) (node (lf 5033730061) (lf 8634103167064992415834) (lf 5033730061) (lf 5033730061)) (node (lf 1630361895557480490) (lf 972881982512627724) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3490133))) (node (node (node (lf 11074183301) (lf 1116978478823964700) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 8634103141776224976940) (lf 26941055131661) (lf 26941055131661)) (node (lf 48934106488855) (lf 1130511269750145062) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056403) (lf 104465954013220) (lf 2056403) (lf 2056403))) (node (node (lf 9731940489) (lf 1035951068658057312) (lf 9731940489) (lf 9731940489)) (node (lf 12416491669) (lf 1117009263874179130) (lf 12416491669) (lf 12416491669)) (node (lf 794717) (lf 7453115184498247565320) (lf 794717) (lf 794717)) (node (lf 3162371) (lf 972874282441424944) (lf 3162371) (lf 3162371))) (node (node (lf 14564139159) (lf 8412679153700431380508) (lf 14564139159) (lf 14564139159)) (node (lf 1613893) (lf 8412679184486756958292) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 972852292208869384) (lf 15504007363) (lf 15504007363)) (node (lf 3391789) (lf 1044957172494745668) (lf 3391789) (lf 3391789))) (node (node (lf 2617548835) (lf 1035945568885194792) (lf 2617548835) (lf 2617548835)) (node (lf 7449731147) (lf 9150666049822886068324) (lf 7449731147) (lf 7449731147)) (node (lf 1957999) (lf 792714902975676436) (lf 1957999) (lf 1957999)) (lf 3375461))) (node (node (node (lf 9740205152083120300038) (lf 1116987274916986924) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1062946280693907596) (lf 1035927976699035702) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 66526426882133) (lf 101166881873968) (lf 66526426882133) (lf 66526426882133)) (node (lf 974903) (lf 7969786164642314584102) (lf 974903) (lf 974903))) (node (node (lf 10403094675) (lf 6715389547731715719196) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 1117015860944044090) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690001951) (lf 828744803935240200) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211529) (lf 130854635896942) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957989897410068490) (lf 8634103132980131954716) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 98530627489893313900199942) (lf 8634103163766457532500) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1044961022799544484) (lf 6124985642184786214924) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3375425) (lf 1044957173836922968) (lf 3375425) (lf 3375425))) (node (node (lf 55528357437477) (lf 1080992560946429992) (lf 55528357437477) (lf 55528357437477)) (node (lf 101553901350691461298454544) (lf 1130517864806744072) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1080995317913796782) (lf 127553281507348) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3309935)))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 981879282807144492) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430134419) (lf 792716005641420822) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856689) (lf 104463671541782) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 774704907278172292) (lf 117657073008712) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8781505959783715651750) (lf 8634058111277509328950) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16711950553) (lf 138001864179780) (lf 16711950553) (lf 16711950553)) (node (lf 136904835801273) (lf 8191327237512327004198) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14295474325) (lf 954848888547131420) (lf 14295474325) (lf 14295474325)) (node (lf 4094124061) (lf 1026938369496236104) (lf 4094124061) (lf 4094124061)) (node (lf 1585320401457348688) (lf 1044926382142177288) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3277079) (lf 1071975470918910040) (lf 3277079) (lf 3277079))) (node (node (lf 10537312397) (lf 1116992771199516712) (lf 10537312397) (lf 10537312397)) (node (lf 7181393995) (lf 9150611998930776129622) (lf 7181393995) (lf 7181393995)) (node (lf 136905372803303) (lf 828759097855049740) (lf 136905372803303) (lf 136905372803303)) (lf 3375437))) (node (node (node (lf 4630585349) (lf 3473791) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 8855401020266358947884) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510599237829) (lf 1130534358689366042) (lf 121510599237829) (lf 121510599237829)) (node (lf 974947) (lf 972881983452151834) (lf 974947) (lf 974947))) (node (node (lf 1695879) (lf 981902375571374166) (lf 1695879) (lf 1695879)) (node (lf 131953275011216) (lf 119852807815226) (lf 131953275011216) (lf 131953275011216)) (node (lf 120410684874907) (lf 138004280197194) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105565) (lf 936849889374634032) (lf 2105565) (lf 2105565))) (node (node (lf 14429708439) (lf 1080949679992668188) (lf 14429708439) (lf 14429708439)) (node (lf 4765294659) (lf 1035953265466703944) (lf 4765294659) (lf 4765294659)) (node (lf 17248821457) (lf 104462732017672) (lf 17248821457) (lf 17248821457)) (node (lf 3260711) (lf 1071971073275052112) (lf 3260711) (lf 3260711))) (node (node (lf 12819095703) (lf 131948912115752) (lf 12819095703) (lf 12819095703)) (node (lf 6241689613) (lf 8855473103149164445786) (lf 6241689613) (lf 6241689613)) (node (lf 129207851638955) (lf 1044953870201716748) (lf 129207851638955) (lf 129207851638955)) (lf 3277145))) (node (node (node (lf 73735) (lf 119855827861544) (lf 73735) (lf 73735)) (node (lf 11068316686594672508964) (lf 9150638997438796218412) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 103367511405016791359471638) (lf 1130522264866586662) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1728691) (lf 882809991575666724) (lf 1728691) (lf 1728691))) (node (node (lf 1187977) (lf 1117019160754192486) (lf 1187977) (lf 1187977)) (node (lf 11946721428) (lf 1053959967663112250) (lf 11946721428) (lf 11946721428)) (node (lf 761885) (lf 6124985639985762959368) (lf 761885) (lf 761885)) (node (lf 3252619) (lf 7969930285327948841008) (lf 3252619) (lf 3252619))) (node (node (lf 12416360585) (lf 8265123215508996046876) (lf 12416360585) (lf 12416360585)) (node (lf 55531042054213) (lf 9150548947436481200212) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 7969903241739952013320) (lf 1876069) (lf 1876069)) (node (lf 3244337) (lf 972891874627551302) (lf 3244337) (lf 3244337))) (node (node (lf 11208532131) (lf 1026940568519524392) (lf 11208532131) (lf 11208532131)) (node (lf 14027448523) (lf 9150666053121420951658) (lf 14027448523) (lf 14027448523)) (node (lf 7584210991) (lf 972878684514615316) (lf 7584210991) (lf 7584210991)) (lf 3506533))) (node (node (node (lf 221195) (lf 981884783653765174) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 8043735279319965663286) (lf 3288719403) (lf 3288719403)) (node (lf 53332287332425) (lf 1130511270421233712) (lf 53332287332425) (lf 53332287332425)) (node (lf 16712130791) (lf 101166210400294) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013723795) (lf 7895981168451274506268) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 1053968763756265530) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 105784551419033653416149022) (lf 7674521149379438624776) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326217) (lf 972885284000301124) (lf 3326217) (lf 3326217))) (node (node (lf 711654513434574986) (lf 9150638988642703196188) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 98531217821735768159698950) (lf 8855491114249139077204) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 65428391780423) (lf 855765302456254476) (lf 65428391780423) (lf 65428391780423)) (lf 3506497)) (node (node (lf 10773348923200854310916) (lf 819749695013699628) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 123159329751184) (lf 1130484879725854732) (lf 123159329751184) (lf 123159329751184)) (node (lf 1076488969238724782) (lf 8191327227616722354196) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3441009))))))
set_option maxRecDepth 524288 in
private def p35072 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a4838874c8e9720943a5504b860a0ca236fc063050602a438486df0e7a42848254c1b81120a54355824f03aa4202601c1dd0b0208625f5c8150e791be640a86f894bb018c11790d080f7414484b807b17d6327435c86b70d5a1aac60d90db035206ac0d78c2718c2418c043902d20fa3ee40628295006241dc601863118ba31341d882570c06316c2d88a5c80f71aac03d807f0102309c62681bb2151436e84b8c1b21b6018464e90e1050602a438486df0e3a0ca41718134a1c30f6c62c50df80c202a4849813a97d703440b18beaa1b703ac07890daa1bb20e43b550dba0c2309a86cc0c30661435e35686ab21ab022c1d650d388aa2e2a868c03b00e1433e62d858119611c064138700a08f411c15750cd85c6412a865cc270b0230ca7d6c64b0d6a3eb440450c98d96431e35a8fad106d43167c987d6a187014c04b473b8102018c0ee90af047e1cec860c8270e9942fe03190aea17b015404d50bb819a096c15750b98d56176c57f50ad8d76012402581a6a11f0f7c85646e787ae0f6c65846d98e721d0436c86e70dea1e3c84750b78dbe42d638480a897ef2fdc14186ad211a30a46358c6f17da0f6c3018bbf160205c4859c0a90e0a1c2436c86df0dea1e2c847d08f00e942c640a878a97b309a4125475d81020a0c35686ab21620f443018bd9177e2c0411c82af0eba1b643828739015242bc0b88c26a1631ab462e8cb3215e0f6c3a086e70f1e0de41be834308a232e41f285109933414464c50af83ba085a856c0850d5a1aac1d650ab868611641bf50a9a05a0a54853c02f049d429603186ab042a412c0ea8c6521470a5412750a185c60ca284fc5b1068612ac1d05049810e412284ec0eb01e24184614509b809a3f2284cc08b07be031a84bc1b521211b8e37180a8a12b205438e50938e3a205438446e38dc61c2a848c29906591d863738760984706ac0d68c22a11f00241bc508d80fe02046144bf781aa03445fb508b904a1c62844c0a9208b411437a508788b204ea842c29900d60bc411049a9847217844d449918d5626442f0898ea10715f41bf471f85e20ca2371c6e30e3e04d2840c28100c602a438486df06521cf41718214a0bf417c39c507f835604d283ec19920d541ee4128738a0f3209c39350778d721aac13b827b01120a5483ac1e1049d41ce4128786a0e3209c383506f836a41b6147832ca0d71ab4834c0870305419e32c864d00d201ac1809040a0cb02bc15a5063836a0cb2830c1bb20591cfe38f87f50e7d417e41286f4a0bb209c3894c9d86520c1464e505b8d56414e0449052a0b31b9c3a0505790761fae41687eaa0ab1d0405486e70e1941263569048a0a70a54125505185e60ca2827c7030e2b1b7c38a810aa09b021c824504b83ba0852824c0fd030d411e054875d208b2094382504387b232da820c0bb017a0cc281fc49508d140f605780b1066140ee03582992073077c1105037860e1a8a81ac06b0532077c1115033907e200630386ed8dda2002818c66b1f2b1b247ca868ea05f013c7dd502d8d5a3e5e0438186865719ac7cb43298656030419447698d560a742ff80c306591bc6378876883d7123c35241e983d207ac33046ef8dde2082815c777066d40a60a08300832705bc0c950278cd61b2a802d0050ed51bae40d86eb0ef60cd2812c0e703a5403e16382da8a3f1ad428f900f1055408e34183070d4940863e986ef0eff1dfc19b50038d9e400a379c6f30eed407e209848f2011407633b86caa0370cdc17590198eee1d8e41c8762a02f0314287501586160b6a809c51b20231ec4807c82d0f9d40362098491201713ac804c11f08912036062832e8f8f203432547b3903a1eca3b8c7c70faa1dc2803c7af0f8320e43e050059072205a801c59f0d41400607282b49fff1bac3b382ea8f7320e43dc4ffd852a091a7fdc83710721fea7fcc51b080f206c40e87d087fb0ff405984069fef19dc1744ff58cce11d420584329fe70074018836c9fe31b443544fef8da21b4c2d54fed815e02cc2864feb870e356a000c009000a00041e6838708ae0ddc09b8fe98f1a3f9e3fa871e9fcb06dc2864fe3817202fc01a4fe18cca159c7efc6b50fb6207441741e583c607943304fdd8c5618d41488fdb87d2031a7ecc0fb08493f5e1f08fd5836e14227e9c67f0d4d3f4605680bb03a53f3e1f084049f9b03040e94fcb80ce038403c4fc980ce01e27e3c0e505793f163c388250f4d3f0e089820100693f0614885fc9f6f19342348fb688db11b432884669f7f14fc29b86c29f7b14b429286c29f6f1aac56f450b81160d347db45078a16030c2834fbb80ce038c03c4fb9836e14bc1f0850c9f6f0f7c1d44fb58d6a0cd4415882d0ef13ece106820500693ec6268839f1f5f12b435a87c11f5b20e44144fab852e092a7d4c1e7048d3e9e33186910ac63e9640c87d9905a1f627d1c25f1f431ad43ac880310613e7e268839f09613e7632f812705b53e6e26684ae9f33198c33585990bae3e5e34886c91f2b205c7c9c839106d3e4636883091f1f127c3524b5d96ba2dcc23b8b9696bb11ec2408b5c9f1b198c33886929f170c6c191892c9f13105c20c80349f0f0aa43054f8585863e0e18d83109ef711e41f78f7a9f033e045388485151d3e0623d847d14e53dfe154825e9efb084c119468f8cc61a3a7bdc3750729) (ReplayFast.packedGroup 6 0x320c30d8cb2a16702bc661c53b07fd0d2e0db81b503660ccc06980cb05ce44441a58c6f18d2195c326846f0d5a1aac6558c21195e32946068459211e42cc5c54c6f836e06d419980d3019630fa609cc13211e330a61fccab194a303425590f4980b31c46028c6f0956423c6364c2d801201ca1a4c70f01510cce19981b519410cce0d882e7222242340d4805f069230b41998c3f1852449c14380a8a16716c4651433386660d2417391110d5a19343558657036a06dc8598c69195e4484610846f08b2328c2d884ab1715427e6348287195d0cce616834903620b9c888908d0352017c09781bf066631a4657828701521c1c413879b2242427c651512183620b9c888908d185a06a402f8349195e31a414380a90186030405d80b50d5a1aac1d89121069a327a893cc2d06920b9c0d880c3018202ec05a86ad0d5644941d89121069a30c2892c2e7222206c4623c183188e30fa891c5b10741448638488150f160cf4019805f070a44941bc505185c60882616c34907b6309664e8cae86930d2406180c1016a1ab435585fb0c3630941e983cd075a32e2612c2e703623094617871f185930961a480c30d5603042fd861b0bfe15f41739123035232b466281bf03860e246129051199542ce0db81b5195541460789050a1071be43d4505180be116409b8fe906f932c686b8cb08d8b017c859434986920d2e1739123036a32b21a4c1b105ce444484681a900be425c86881b7185e2f8c6578c69195606cc8418c21015203c43839051104e16c425587270f3605dc0ba83a1061e0c3426f86c506960d247d6508387ba0f6c0db8cb4a0a306a482880a90e1220543c5908305c6328422c90de8dcf1b9c65b83d319810cce1998caaa21b444463451098e0a02a287ad08f194543468958c68a0ab423461481dd0e1941461ec8ca08e5b32bc1448c548e43160489342e783660b9a386d055042d0b9e17380c120c63082199c1c118410b9e0d880c1036e0b9c8318c2e85cf01fc89980c1226e0b9c117822d20c606a405780c100be434463e8c49195a0ad415e910d21ea1854890825118d23034657828501960f7482842e7818244dc89980c3016a1ab4355910922761c8417382e521a203c402f870d042e1d043e5878f0e5a328c1ea84ab06651cb606180b50d5a1aac1d88ca1067a11641ec837e8e1b030c06086ab0afa17fc657858119411b96095844c86672f8c03f81a900be1c34372872d015205d40688189064644bc19980170ef20d241a5880b905a202c3254721a1a206a402f913d0e42085289ec0c3018202d435686ab22770a04142828918fa31a4657824f222e17ec0198c0d0c360ec46529139876a328a884c0c120c51c863a087cb0e42442289bd063195544d631382bca26703048318c54a263017c116803d00e11d7e37c875ea113422403b512f815e02d401b803901323032868c0c1016a1aac0ea81dd21a144b62be85fea25709fc63e5129860a0bfa841c0c3018202ec05a86ad0d56328c1d88ca100660cf422c90830451449e1c28378a24b15f4111512381860304355858b0bfd410e1ee9042a243443463480c3015e030405a86ad0d560af430a8caf0b62447e1d68ca2a23b094415a5075a12a1ca23a9c7cb0ea531163558c4518ca022483a511b852217fa886c1e12219446630a8fc68f231dd43c85117810a1aac133824aa22b0a4431551138e26042a888c08921d5443e06d82b4a21b1aac0448265049942160ef9084a217017c065809100e61c0e37c8702a21303c409a476b80d61daa883c1bb20d94416040823ca20740fc880c2330e8e207a81fc663207d43fe2f686550c9a163a879c3210d270a9419d4183a1e6021c34986ad0cb206c40c18197060a0b6a87ec31b066943ee35c86ab04f609e487cc28b049d43ae35590eaa1ef06bc813831310761db6416876c8ea31fd43a850f581b609ac15a50f38d260c1461650c3810a036c13590c2a1e341bc61550efa1ca1dea876c1f305bd43ae0f38293049d436e1468220a08b1a4481cc6b5103220b4415474790061d1a7dbc0a9208a01ca41bc61b0bf51bbe37787b68ed70a3481c46938ed61ab4355869315d2195c825904917c604bc1858b07207e205c41c8837204e13bc27d84f315be3edc24a8af2a07f19ac348407b80f6313a40dc83b0f8720b43e1476b8cb2436c649469386360ca48248be3025e324c34982c306261dac3b988390f06205c421881b061640fa874c2ad066940fe80e86ab0d5a2f14326865709de13ec2798ba7207e2f3a40dc6710d211a4e35586ad153e0ca4824812f17c60c6c326865721ce2adc33583370ef61e0440e87831036210c349902708e213bc27d84691529439e194830b192540ae850876b107240aa872c81d1035438e38680a8a09330bc8248c208f6320b43d850e1823a0b6a86dc2db20c230b2868c24f18d11bce19a86f30ed542a633a84f50d9541260dc9048833b021c35680390076303460c80f7033a0612850c2c30625419e355829d07c6184c2fd4991907220dc81347138e26209c37b40798caa19348438c9d212e01e42cc8990988f30a42d88c3480f3425c825906718a608ac1178c4717e2037c0268078a13b0a7419644fd82e213f461d5087853a418a840c3e3018d31ae0308c7118d642740d79086a0e306fc1798330a0c303dc8305051847e)) (q (ReplayFast.packedGroup 6 0x193432a859900fe2bfc625c3db217230161be8b059f8a0fda1d3c3db0d5a1aac38488150f160ddc1be833d074e433a4fbc3890952307461283db0c9a19542cc86ad06960b9c28685130a22114403f805f06860ddc3c3878b104a20543d3870907ee27dc57fc171015209f4144912693ef18042ee8b008e3f27cc2f089f689530b9c062913f05ce03141a583e1095215fe1968ca489530d2c1f48c2507ca0f841e484ef00fe017c35b86b90d563014143871f0c622bfc84b8ca317c631f425485b10c062c140b8830d01521c2440a878b217a15fc864475d85ce017c6428c5b219e08bc3ae4c138e1220543c58705104a1e9c1c4805f0d5a0d0c85e83770b02114462785070c06312a38fc34b07ca2bfc6098ca30e3e3252609cc1306960fa46128c0507121aac2d88ac698270d2c1f2913d079201fc1a583e9184a3014143805f02e202a438488150f161c1441287a707121ab41a18c1295ff0d2c60283e5018a0b9c65d913706960fa432686550b32309406282e70d5616c457f8581216d32ee1a583e9184a301414383e50792031403f82e700be05c40548709102a1e2c39e912703ba160485e82192166328a602cc0506960fa41f086b70d7232ec3188389184a0f941e480c5017205b432a864d0d5616645fb824b04a207ec0b88b01198b16046388c4e960342e458041fb997a01fc02f81fb190a316c1178603208d32f61418289189d2fde02f806d18ca3134117858117ed32ee1a583e5018a0b9c89b83b5197631848378c68997741bc6064cb580d60a340634c998d5a3ee46434c1d8caa19343558c1c98830a6c62085fa8c371aac2fd861b0c2a331262fc38b071232ec2948cb8985b017c6164c4b8a260fda620c5ff0b1618d260ec2910bf617fc30a8594982742f41bb84510a0e144c2ee83f683f701fc02f80a90e1220543c582e70d5a0d0c6098c4f03f60314288850d08a20ddc1c58389182b317c2948c5c83f7022438288250e661aac125824f04a207540f08c41007a08c40fd4c138686022402f80a90e1220543c582e70d5a1aac2c090bd06fe114428880c507c2093c64381d522412f6607280c68dbf017c2c0822d0e191b161f0851089fb0b9c356834309fa0e2c1c48cc9198e0f84294850c89fb0224173805f0d5a1aac1bb807508a200e401e8511182a312c0628bd886970d2c36284fd196a30746098cab0dbe326461146df999a1b7c14383db00fe017c0ee8c3f0b0232f43864c138196034c6094c718d6e1ae435583ed0c0618c42f08b04983b1b146388c1d195532f61178c8a89fb1b1427e80d1191641bc6554c618516445a27ec34b0d8a333465e83d71956307463885b109fa1b7e84b8c6089fb0d2c3628ccd183a31c403f816d0d5630fc645822f0dbe13f44d54c3f85ce41b260ec2e70e430a5419646c58e421b1406580d3212e30fa362c6c5069643ac3908c25050e022c82181ad00fe017c35686ab01521c2440a878b212e328460e83ad1949315e05982bc8e4343ac838872101a2032c0698c3f051e44ca390c34b21d61b148388c2501161ab435580c507620d3419e827d208606b403f805f01521c2440a878b0e420a3c8a08c570b0201ea390c34b184a017c6508c550e42327a838d0eb20e2034406580d3187e41bc89950718d8a0d2c612828721d6410c0d6807f00be02a43848815227641c48a0407b80f6314a838c73d0f16022c35686ab183a41c41d6c3df075945066128ca118b244bc641513b8696410c03f81ad0d8a3094143805f01521c2440a873d0f1643ac1738c6b22760b9c60e913f865a328289dd0711965449e17390b7865a3152859c2e3066131ae04586ad0d5631aa838c28705ce017c62e8ca503ba160419882e3043131ae1ef80e918cf42cc1d84c1d80be0e2404586ad0d5613ec1bb833d075d1b163628c05a222425c63446c586963094875808b208606b403f86ad0d56301460e80c504fa0a5414583b11942315463e834d0b02034411786c5193d307660290eb0d5a1aac0459126980b43ac1a59043035a01fc02f8c75189a31a41448c67180a42dc60e4c67a1d6022c35686ab2275307638e82e706620b8c6358c1d20e2319a89dc0c5075944ce604908f190d301604582e70d56032406880cb01a630141278025018e0f7c64391171821449e1278033075d43ae255834b208606b403f8cc12276449c6368ca305320a3c8759132a24f44ec2559126a1d70344875513da0de328a89dc4ab05ce44de1968ca2a267316c642912f845e1b7a893c295194542f61e5805f068642f2892c05f217b0e241bc4c7f84a242f262bc05f07b242dc62b4c0981a2032c6044c5780be1e2c39e8379070a315c63f81dd045e085a199c33301511b161c286c4a24308bc38650eba0de32121a5c34b226e0a7465550b3804e031a1a5c6ad0d560d2c85950d384a601e2859c4ab210e328a657d0d5194531be04486ab052e093c01986ad07ce0ec2600c3e30caa1934355808921d60a5c2fd85ff0c2616521a5c08b07ce0eb2199c7090df201d2173c6ab0182030c0d8833301a2032c06982e71856300461c908f106e4492173c1b5036e32ac17380c101860ccc06880d3069643d463790d7036e06d40d986ad0c9a1aac32b8c21195e328c2d890b308d2434c65450b3836a030c19980d321663292173c2e7036a443287ac6ab0bf6) (ReplayFast.packedGroup 6 0x186e35686ab178617845df44fd818a017c6278c450c36160411686d883f712a4199824b018a01fc173805f015207ec38488150e7a13f41988c9d05c6300c03d44fd89520ccc125838918fa315403f822f192a1604612424b8e5a32f464e41fb89521aac06280b902da0fb41c483330dce092c1278251006601fc02f80a90e0a1c2441288150dea1e2c36f8bf707d607ec6318cc1045e13f25fbc6ad0d560eba373c64d0caa166435b86b90c622fdc63a46df989e311464781d70dbd0cce06282e707d20ccc1968c4a86670314173832d0665186e17380c506620b8c05c8c4f188a08b48524333818a02e41c484a900fe017c355861b18d2093c0f08c5518fa3124140822f007a0cca30dc3e70166031405c84a900fe017c355912b0152233c2be85f70c0231546518c7d076a0ecc1179047181a31fc64f44a986960b9c35686ab054212a4035828d0c360f2457f86e721ea30941eb8c2101d2031c2f188d08dcf2bfc1e4828d07a6308463588370dcd308686b8cb895ff0f241e683cb1961186e57f861b20de317c625461ba0de32848378aff09520a34888834b00fe0b9c02f8c210c363162610caff09520a34888834b00fe0b9c02f8c2118b3427c0548707104e1e6c6348ca5184a31ac5c58ca298430f8c6524affa0de2bfc254828d00d60b9c07280c7010a022c89c8c0c95ff41bc57f4b8b8686448a57fcca115fe12a41a5807f05ce017c1c48b8b0356312c6128c2107ca328c1a18c5d0f3a20543c58c58971712a48888aff213e0d2c03f805f01522e2c38388270f3632ac61283e519460d0c62e4b8b87122bfc254834b00fe0b9c02f80a90e1220543c58c251716316662c8c92971713bc356864d0d56195c2378c2108b22e2c2f0837c98b30a3403582f521b6089c017857d028a11441be4c4b835a32aa57fc0b309520a3462582bc919f1c2440a878b217a328a466c663065512a683784a9194a03a41a582e715fe20dc6508c2518aa1ab432a864d0d5616042cc88cd119e2ef457380c70bb60a2c5df8c69056208e452348378d560a4441b4aff8952329462a834b0d5a195432686ab07c632842cc8c250b022ef42ed8bbf0c4e32b23c3c6ad07921aac86a86e689531e1c1e483cd07a212a465b478798aa2bfc1a582e70d5a32ec288850d095211442898c2519421ab432a864d0d560e2462c85810b321e1c5de88250bb61e9c1fb4cbb869601fc1f483e5194230946518581068642f462e8cb38f12209c3cd4c9981120a2c0634c5980be0e2462c4c9580be02a438288250dea01d4003870c98e30acc0634aff95fe3282630c3b5181931768918c69076a31846064c1d8ae2016c1b74aff869601fc02f86ad0caa193435583cd07122bfc60e872d0b3232ac62a8c25035a16040548bbd0e0a1c242ed8825102a1e9c3c583f709ea31661bb837d067a0d0c60a90cf19812bfe1c483cd069601fc02f86ad0caa19343558cab18aa06b457f8c250e5a16642c080a9177a1c1438485db104a20543d3878b07ee13d41be4aff818a0f3403f805f0d560f9c6518aff217a15f42fb8c4b8c2a32b257fc78b102a1c2405483b5050a15fe6068c6118d10e9e02f857e86970d2c1d380d101a61c3c8378c98874f2bfc1d386ad06963ee46594c138d5a3ee257fcaff212e304a57fc3a715fe3094609906f0e3f0fb435b86b90c62195432686ab18b2320c2cc822f0c061c7a609c3a719412c060549093026d2bfe1d38ca10bbf0b9c84e44a98d560a442fd861520de32b21d3c34b074e12a484b870e8aff01cc004837689530e9c2ef84a9069601fc02f86ad0afe30941ed8aff197a1e2c40a8709015205c47dc864d0caa166435b86b918ba18c42c08b008e1f1ab4609457f8952177c1d38c4b0e1e0f4c35686ab0afe02dc14e911e8aff0b9c32a864d0d5617ec2ff85950c2615fa625c6550c9a1aac13e85fb0bfe16543098c5d0502321a387c3a706961ab417384a90a1a1c3c1c5909d194a14a4654470f874e177c1a586ad05ce12a4288845100fe017c38780a90e0a1c2441288150dea1e2c1bb833d00120d0c60a8075190a08bc62d470f86961ab40b88c990e1e0a74609cfb919491c3e32a864d0d5617ec2ff85950c2626841178c5c874f177c356834b05ce12a428685130a22114403f805f079a0e241d391111826309484b8c6918fa0a1c30183f70f521eac40a87750f161c3c1be80a902e231c2609c29b19290e9e1c483cd0bbe1ab41a582e709521434289851108a201fc02f8741184a32f462581710152304c1d34c4b8c9a19542cc8cc518951d061c483cd00be325413e829d052e31a462a8c7d03ba08bc3a08377067a0d0c60a8ca28e831aac3c3878f104a1f2c3d3874107ee085c300857d0be9177e1a585df18bd27de17b83308bbf12a486b913d00be12a41a586ad05ce1444228850d0a2627dc1468389192a30941e6807f0d560d0c1bb87870f16209440a87a70e120fdc1cf85df015205c45634c95879a1aac2fd85ff0c0230162be8c0493ef0d2c4fb8c5f8d5a3ee48378ca495ff0f6c35682e70a221144286805f15fe0cf41a18c15219e317c1be4c158d5a1aac04583b095ff0f6c35682e70a221144286805f06ee0dfc1c58581182927de2548c1d184a27dc2c0906f18a927de02f84a906961ab4173851108a214342898c1d184a0e244fb83a707b6))) (q (q (ReplayFast.packedGroup 6 0x1bc0c1805f0caa19341a28c9d0b32432c4d4898f215e41dc36c908f071230e20cec06f05ce1ab435581fb010e061c01790a303f60b9c125806f0022060c1a28c9d061a41f483b8079033a16c412b8c0e833b1ab404382e7030e03ac835818900de4184125823d0142305c0ce803b22250c3e3fa871683f701bc173872100de0b9c84e81fa847b01bc11e9097061d08f611e806e861f0cac04582e70d5a1aac187818700620ec40628332861f0cac125806f0022017c32a864d184e30cc615822f05020c3c64e859907b6160482a886518350cae037832b05ce4242195c06f065608f61a5910704790d2e068806f002243c2195c32b00de0b9c13e832c86570cac037801103060d142f18c9c868b421c037432b80de0ccc14a832b0102020c636432b8022060c125806f06560ccc14a829d061a327402f80a90e0a209437a819d0b6244bc62d4333a0c601ba195c24b002230ac61a8c2706560f541e58c3b182630e2195c22f002230d4041806f05ce017c0548c1b0e1207ec6148815053a1cf48668330849730fc037c01105ce1ab43558c2f010e061c018806f075e328a037c011209230bc356808705ce061c0758023005e01bc11e818301060cac62a911118d243442d88c2505360d1419981af19560fa47dc824a8667017c19980a8868b0f4c650433380be1c2440a871d20a204d2195c011209230bc173832b035e32ac387907d18c10cae0378c7d0022412461786ad010e0b9c0c380f7183208f452e86f5104a1c643828281010603ac02f80a9026e0f241ea84510a2232aa187c6ab00220b9c02f83e718de3054018834d205a30c46158c33184e4234614803f070a034411780750dea20943828739015242bc1e6857d187217d43098c3c861b321463285b1191d08f6173907d18110676356808705ce061c07b8c65182e2974626407b873e26d2037c01103060b9c02f86ad0d5601ec6179049184a021c0c3819d006201bc04082870b62328c1d88ca107920f7c1f2823d194a32ac1c481af1f6d01be037828b18d107ee0088c4680f7004417386ad052201ec11e8c2f194a021c0c3802317b200448248c2f033a017c1e483e707d2328c6558ca1068607ea11ec01105ce032c0698c1120fa30e20fdc38908b201cc1bb8177a0e61bd203dc3e3106d01be00882e70d5a1aac6178c69010e429c0c340118696004406880d300de01ec643908702ee320a03dd06f00df07ec1a580110196034c03d8ca50d5a1aac6068c25211e328c2d889e303f601ec612834b0022032c0698ca5181a423c65185b10d5a1aac0378b2e83f700440688c7d0022032c2bf407b8022034403d83e3106e31f203dc01101a63292008c07b0bbe328400883c90d5a1aac1e98cae80f71e1c008c4a9069607ec008823d193a425c03d86ad0caa193435589e30bc216644f0423d8bbe0046650832b061e0044186807f00be12a411e911121a202a438388270f360d2c35686ab194a30945c58ca301160eb2195d10d04790c3e008823d0d560a6c65283e30bfe162c656423d99420044186807f00be08f439680a90e12205439e81fb061e3154612822f0b0242ba187c64d047a19542cc872d00220c340fd834b00fe017c35686ab18aa31a4612822f011216045de870d03aa176c1268251208d08f6008823d061b1c3c625423d861a08f4254912b03f601fc02f80a918aa1c2440a873d07c6017c355822f215e15f42fa861319590c3611e8c0118d108f60088ca483f712a40fd904b18f105de84b8c4f191e1ab432a864d0d721aac2c08599177a2b9c4f0822d02ee08dc2d88239190a291c847827682ef319414a8c4480232bfc008407b845e01ea008c011095208f40bb90970e3e327211ec5df02ef3284008c3ed09520d2c35686550c9a1adc35c86ab047a18c40089097193a1664186861b189e16042ed8bbc80230fb425486b70d7208f4318817707120d2c173805f0d5a31f40088c4b184a14442868603061a11442898c04802308f41879111213e0d2c25483ed0d6e1ae4318801118f90c3e1f684a90d6e1ae411e8631069619543268599184a31f4186c6030c3508f60bb838907da12a41a586ad0d6e1ae435585d7047a0a742fd85ff0c6a166c2cf8b2b16661994195423d89520fb40bb824b05ce1ab411e8c4b0a22143422885130e81092e35b86b90d56310211ec389095201fc02f823d225602a438288250dea07ec62a822f00ed08f60fd823d0502315211ec17700fe017c35580a918d231bc14b912d119d07ee2548c7c82ef0fb4254834b0d5a1adc35c86ab03f6444412590970c6231f40bb8c4b184a31a41f28603194616c45e14177869612a40fd91110496425c1f686b70d7218c463e909f00230e2403f805f0d5a1aac05487050e0e1c244128827102a1bd43d387270e9a1e2c6348011061e0c346128be30c062f0c1fb85af0bc2135c892837d0cea0d147d64011869601fc02f86ad02ee2bac002801100ea0a9c11e424b83f6031417383e90496312c4fb8c2284970314173832d07ce0fa40628389095201fc02f86ab049644ac0548705119e20942be87a70bee18041fb8cab0e1220543c5838900be328c1a184f506ed092e88681fb87120fb4254834b02da1ab432a864d0d6e1ae435583330c62166412581fb035a309430d860318fa313c64584fd0b020f945de85b10eb9) (ReplayFast.packedGroup 6 0x1702647c7b109ea1f3e3e7851a8fa3323c3e84cb98f6610d265bc66b0d1e205c658cf930d9532be40c868e9957154c2a88034994b10542604c71856231c2642c4cf1909328e8778336839f073c0e380c6994304ac16f4c9f8a9e15d264ed0390d1d32560418081190d323e872868e99170f841fd80c6990f151c2db4c85881a12c2641c0630f1e42c482c90b5001a085a63fc08307ae1f5263ec08501b2031a63ac5830fce1d62637c055013131b663781ab18d931be70281af1c8131b60d68e2298d70de40bb8074830706dc07381828277018422c88031fd204ea634c5550b81319601f838506f205dc0394c6398c23b5c1c88ece98c30e141c58ed298bf0a3c6184c5d8a06106c2604c5b837203f40bf40e181c231660278fc8989f106c27085010981313607b81b1032e05fa625c20f05920b6a5fcc5cd17f131260bf9069020a1302383c55d0e0d311e04281a6988b13ac3614c41834602624d4c051135130fe413836c8c53068c3618fbf0c520af4062840284df09bc04d4c3b851e400261cc40d095929761478a5c9823036c6084c3583ae44c482f821498670b1c16c4c3181d244d2615c069037e031a614c6250d85309e312869b0b55309680c83349847153c2b942e780d20b9a610c0490131306e31384008c4318a431086c298330ad460bc0c507fd305607283ff080218847df4c139f7e0ffa608c05318211ca602880988e2b05cc38a8728982309ac04d4bfb83862fea607c5550b8d303619f8376981317a40634c05904e0dc2601c4db0d6930061f48b8a97f70a747ed4bf98a9e171a5fbd05d02192fd62e585c697e70ccc0ba4bf181de042a39fc1370e7e08625f7c1371fce1b825f6cbe901b210025f4c6230c3a1b0a5f3c0b1015e0cb20d2c0dd034a02625f2d0dd0f352f8e019836e97c307941074bd9826e422c3884bc388b204ea5dec42f02192e2e14e85fc95ff04dc83a817494bb06d419349f783ba41ec85982149353067c06c8098931f173c13a48cf8f021ad2432cfdf0ac920e6024883781b2026a41ac57106e120ce388810a90631f04256482fa09e0242416c6f900ed20ae06e809a90531ad43c08336904f0d441a7866084e3014c138809a904b06b43ea481d853a0cba181c0e707fd0bee17d865306051c36031870c902b06ac87b46d980ca1b62409c1211f8520460418b8a901f0194601480387aa42aa3fcc07d22151fde1e691248e770a1439d47f187263faa03ac05f00e901c602f807080e7017c039407780be01da2b2c6650ac905ce03f8172842b018c10a423f810208fa0bac07f02e90dee032837a86f301941bc409180fa02421bbc06506ed0dfe032837e86fb01941be421980c6086210bc063042d04ee030813a826f018409b413980c204e209ac061026910e63338438886f199c21b44358cce10d2120c08104810e8604183a08d23198c34846958cc61a52219c66708651fbe1908f7e8acf19942b345618cca15822b1c6650ac51f1e40e87c68fcb20743f24795903a1e523b3c81d0ecd1d1640e87448fb720743ed47ad905a1eb23d0c82d0f411d5e41687568e5f20b439746dd902a1b723eac82522111b5e41286d68f3320943f84783904a1e623c0c7830f011dce3c187728eb71e0c3ad47498f061d223e9c7d50fa51eee3ea87ba8f6f1f543db47a58faa1e92398c7d50e611fa640187ee8fcf200c3f347a390061e8a3cbc8030f2d1f7640187dc8dd320e437447e390721fa23bac8390fc510463ba84108feb1dd43fc47cd8eea1f323d5c7750f551f2e3e587f68e6f1f2c39b47bf8fea1efa36dc8270db51e1641387848e6b209c39a46b5906a1ad2404c8330d691eb641586b48f3720a435a478b90621ad23c3c82f0d69192e409864a8ebb20443254759901e192a374c8090c9510463d68410802f1ba400b46e18dc2005a36ec6dd002d1b6e36d80168daf1b5c00b475181e2018483f474d89d6407a0f5c68103d51d060448ffc8e7b016c7e443a981160ea204fc085013d026e042809a844301ac11043ab81160eaa1d7c08b075d170e35585c2845301ac114422580d60892111c06b0445089e0358226849f022412742478112091a124c08904911ce60448fa8849b022412644c38d5a130a2e3c6ab0b8d131635684c4898f1ab426344c18d5a13020a2c069028902660428098812f021404b409d810a02722e2c6ab0b89172635585c88b831aac2e04181810e06020bfc08702fd0616043818489931ab4264432b81120caa396c67f200501360268fca8e57038c84d472780222fea392c01117f11c7e0088bf48e3b00445f7471980222fb238bc01117d11c3e0088be68e1700445f2470980222f82383c55b00691c16068911314b91b9e40187588dbf034452e461b8d021a822f1c04901ae3f222efc52f1fad16be2b8836e8aff14ec20244fd8a6a14f436144a98b9e09da1d8c7510e550eb627a8a388697052416d4345a0de07ea199c8250e4907ee649801103f5061e04381bd030d0cae35590f8861b00445f842e78366031a125c1df041d08f60448faa83f7058c5f9419d852e17fa054c70b0151061e074818387c2031a037cbf30023004484b806e802301bc17386ad0d5606740458011030e00c41d880a5818a418a008c06f00220b9c05287211851029612580111856309c117819d186608f405380a1014a)) (q (ReplayFast.packedGroup 6 0xcd48fec781108534ae1158d2aa3f713ac1b651f984ca0ad28fbc4e50d8547d603580671a2e39c41188e42a3e708bc1168e4ca3e321e410988a8a3df175410491eda05a0b628f5c06b00d20b1c18051e980d6479e2a68594a3cb019c698822d1cb1478e0338d31045e3af28cec0bf015a46728f0c47d10b10e9e37d878d07120e9a8efc2810e191b6636c8216a3bb0cfc1c18376a3b7255c23d896aa3b30a2410b51d7816602c42ff51d5869a0ea28e9c283019a42d28e8c1e9044118ce1aa86608c5f18bc35e8632a39f128c0c4816f20d2342a8e6c2e3066235022dcc3e70b720d541d547c58fd21f128e5c16d0625472603582230056031a8e3c8190fb215828e2c6890cc1470e20b836ea383151c2b051bf860a403a8dec35d0ac1436e0da90daa11f135484750478aea15cc02d9046a377153c12185c2a3731e2c3d183c6a36f0b2c08d82dea36b0c840fb82a504c546ce24d8fea9e1b015404f4c0f811602246074f038542181a69dcf031a760e1478651b19a2e39f41c28e7ea35f17842c147ff8fb61ffa8d6c3f30c1546ae1ab844a9f5b19ec2a58faca3531354333916ea34f15d432e82d8a34b07dc2b351a387e218128d0c5450cca3eb28cfc67f0d4546763098404a337197c16d5199a1e214728cbc4931e21465640c8690a3273e4c36451918c8a0b840848436a31f0d842b0475d8eba46363db8432a3171744361518982de42828b7c2c322dd461e2eb86c8a30b179c31651838cc646063d6917f90321a528b3d1670d69456e04280890baa456a8bec085010e13ac09581a6a2f719c4348517989ce12346664da184b2094c6d04883817202d404580871106143c2624d939b26095c72750458cc641128b6c5470ac538ce1cf84ac9117103421a487b8116021c271887a90ff0e7c2db487b882a131a42bc767025e0baa425c87f10f6212c01480b5028a02dc193888b02a2215a469c5a10d41215e8bc8857063e0b0c05a80ab011638cc3b9831302de45b44694e33810e210c8bd88d302de38ca8bdc08b010e106c26484ef203945e605a80ab092e45e2445c029016a0514055888b092e05448bccf110da2074a400c8010f1545de3c587dd0ac145d613b9173816e02ac15e515b841209e243fc87b109604bc8ad887f109145c686386c8a2df0c748a7516d989e074a8b2c67122c945ae6f2818b1b6d45a63b687649fff3ffc41e51678ee642828b2c2eb0d1e458e3788822a037077436b489782de2f94189488589e612ba441c08b010e106c263487b909600a405a8145025e0214043815302a2225c44288bd10f61afc44148bd816a02dc1934885810a021c3608883828e069a43dc08b03f64034044811d05b61b0c0e6865d09ca171c43d887f863622f243dc08b10f6220c43f888509020e7c79b48bd8ce20b0c80d4897805202d40a98145201a212c0428087028e05440d386bf09963c4445e8667111f0c6c414484ba2b6212c08e8029016a456c4258153028a40344478151039a224c0428087034e1b0435f84e51122225c16d4f118d021a9244bc08b0112194c32e86a50b8e226444b8481073e3c428adc15122b5458617582c105b5457e376878a997332e43c3501fa03e10ca8aec6631939456e05a80b7064e021404381471c6636a40c58dd8a2b30a4c0f38222a2af0b1c16d814705fd45561469148a2a7015404d49c993920d744d851518bc21eb441d9138a29f08e43cd90dd062145360f681ef0cc1452e040827f21c545260ef822299670f4c1a1837f19660e828a3c52b0a1d45160748402a2870f5c1a1858106fd45062c0837ca27f03c458043d581060f543ea513d82420b8289dc5ad049144e633986c8a26f039489ac1b5018d44ce072912f836e031a896c28b04ca44ae0f082469323264440b51278a8e3e9a892c56722473e94348512186420cda88fc06908d94026274848d0826402288bc5470ac944461da83b31b0140e63318f8d064240e2886c32105523ed2885c60722131bb440f5107903612ba87cc0e701b2361a3aac7f50ea943de14782b4a1eb0a3c19747038e060242878c7d3101143ae29783fe8797034c1e58b00977b01145de50db81120a5406350d785320882389c391085e01cc389810c96030184580507581da062c0b9c1ab02e641d409b50d180b600d2867c557219b1a1c33050cb84fe0764129823ea17306e407e8144857f036c04d42b7857e02c415b50b79f261b1a857c49f1fe142ae1098e7aa14f0c8c48f50a58a8a158a851cf932151427e3ba87d6a11f102c84750938fa62102847c473215210d43d9c7b31079423618590e0a10f139c361507f89ce111a83ec6830b421b3c35150718836130a836c0f702fd41ae2ed86c8a0c3194c80a4fd78da23f5a82fc415088d0c5618d8314a0ab172c36150518cce136c3c5504f8d9e1b0a1b9c5d10c690dae1b5802106e5412e3c586ed0c15412602a9047869a0db264fc5a1193d410e16e902d8cba15e280fc7b71011406636886c2a0070c2c3524ffd899a14727f5c4e3082a11227edc819207d3f5e35586c29f8b1ec43ec85610c8a10ca7e1c41508993ede10482de9f5708242ba4fa982821a242374f7f8d120bfa720c4130895381632d85750ae6016c1a7836c999b104c2244cc9858e0b72663c68902820bfa662c4ef098533068728690997b1b4c3614cbb8a9e) (q (ReplayFast.packedGroup 6 0x2b446bc61d0801214e1c2838f06ae391c2948852888310e444484410a52058424d9221110e3bf2220c44110a70584784444187121104299849b002202fc05692211eae165e5f484008883058478b44399112165c70d88d91bae37d4238844111ae0dd433688c10d1e20643d88e67070a11c424888b90872137408e88529ccf37d444481610b2e386c46c844111ae37d4238866d0d1e205c7c98dd700d6019c68b85810d8d11066fa84711bae165c70d88d9111201ac01380191cce110422184a106e21a142b48dfb8b3223562eb90308883165c4448dd71bea399c6fd921d017e02b40338e931a5e0e0469984050b3623541af844111713a4e44481611be9399e6fd806702c234e26fdce1b017e02b40138019071237ec0b0923d1e32110c20284a124620dc26fdc389017e02b40358027003237ec0b0844306e220d42cd840510c23a0c732c22d1cb537ee1c28389017e02b46fd84051c8f058491d4dfb80d621840b0923b1cfa189c91b4df59bea37ea701c68f216e205a6fdcdd70b2e386c46c80bf015a01ac03388b9090637ec68e92211a9a0e041af8d611ad62354202919d0b36483c46b4dfb8b2e386c46c88b90906375c013801906da37ea6fed24b1cd137ee1c28389017e02b40358f551ea23a4420286271ba231826ebc5971c36236444480bf015a01ac0338dd71bea22e42418dfb1aae3a547a4838f1ebe3d9c20286271ba23b5a6fdc06702c234c444392349bdb019c0b08d309baf165c4448dd71bea0fb470d88d900ce22e42418dfb1bda373a6fdc06b02c239fc785883523ca21826ebc5971c3623644448df51172120c6eb81612469375e05f80ad1bae10140338d571e0e3d9c03582d71c8e21826fac1251111375e03580671e0a3a4c6aa81611bad37b66ab8f071baf0b5c9258dc89b9f01ac74a92111d25372673383931cc9371e7b183931ecd22262cb806b00ce009c00c88891b9e339c6e48df1241a37dc6eb836f0ae2492c6e34dd79112019c6738dc91be20e4c6f99247241937264448df50a5e165c4448df700ce339c0358dcf017e02b420286271ba2375a444c0bf015a22241c4838b1b9238046fe8e030a520ffa6e4c8890712165c6f692091b9237ea6e8c22f10c137261c2838b071237a46fc80bf017637446e49229106937460358dd1249708b44304ded91120e141c583891bda14bc2958df89bff3fac2884ded9bfe37b4923c027003233b624d836c9113019c677859700ce33b4444924719c6492c674838702ce33aa923c067248d492e033806b19be01a48ce8cf10b02059c46b86850b32196c2355249804e00648bc836ca48f14ac297920b99d60e1c674488980ce33b40348cdd19c6165c0b38ceb070e115c674852f1181165e05f80ad00ce144c1f7859711120ffc67448898a2622228e6c54d0ae934ae32d864f08d5347e6958d1e888311045f448898b2e48241f78e1b017a02ec03392471ac2121423f8479117623249058689239a2222923c06707de49160b08d32a48316ac2d4854d0af139de05e80ad0c3e16ac2ea82b88b2f49042cb81611ced490e05f80ad17d2101273bc3ef248a0e2c7fc8e769eeb15142b04217842e0b8c7ba4e77a48a0e2c2cb924107de386c05f80ad00d639dc2028e9d05ae39a4116886e9cef49141c592430b2e49041f78e1b00d60b5c4378e479c8e08b41188e9d0c4e39da723ce471cd208bc3138e52a48b165c70d9245090a11fc09288baa48b490c1f7921d1c3602fc056806b1ebe3a5420286271dae08bc43792451ebd490e1f79243017e02b41ff8f62a4870e2c920859702c202fc05683ef07fe3dca2cbc3ef017e02b492183ff1bf9164e2cb864f0b25490e1f780bf015a490c1ff8df0a48b1a5441087d30a36132c5f4524387de009c00c8385071648246f4836f00d6374470d85711b9208b44378ff98d2a135c7fc524187de02fc056924107fe3772920c15d07de02fc056924107fe3c52920c3ef017e02b41c583ff1e0948fe78e838b1e1548f678083851e1548ee7829239870a3bf291bc22f1d7520d60138019106947d68f991f4a46b48247825233908a1f52918c59b0d0a47a2917c66b0d8d48b6228850ea45712f428652298922143a913c027003217441b7522589220db2911c32f1a851b9627586e4a27f06ac89f5221804e00641b6521f89c61b0a90ec0bf0176019c356850d0e4d486e2e583aaa433221c698521780ce34e290ac4d50a394046808843898d700540038c6aa42717442b9520da41a0e241c78de6a41b019c673838119c9481626690c8918f231c2cf920c910f0e241c78ef890d7221c4358860a3e3175436151eb80ce35a41c48f6490d7168442c83f510d539ce205843291bb1a0c18391ea910f16742d091f1240a0fd4443821311b9319619f8c649c8b0ab44634d1980d6019c68c8e45046239ca908c06b00ce0e1c1c98d18a3e316748f8520f80ce35b42c08d568ebf1d7c1574f7581763d7c2c08f3b103a3dd2905c069082611aa902c8810426235a431c5810456218a7bbcf7718623b8a70dc30b240a019c9058d37240a482c034846d1e363c2470d838b08ae2272906c8c310fa084c42e520b817e02ec034850f0a1a1a0420d846aa41302fc903c0ad07fd48161859203017602fc24b850f017a0cbc7795203817a02ec0358069065a0bea900d01d23ff) (ReplayFast.packedGroup 6 0xe346ac8cdf1a8d338e020818b0219337e08480bf017637fc9104cd1804e0064273836c916f019c0b38d30887310e4033806919f614bc29d8d5908aa355a21cc0671a6201a467d84390b2f059c6ab443988aa069623c847d1c362362002c59702ce02fc67580ad19be101400288b7087201ac034806700ba00641868ce31a62345c67b8d2f07b234e40d78459067e46743138d3b1a4216041bf879119e233440d28be899bf001445b806719be34c469783811a65337e45b800519be33a2675c59702ce33aa6adc61f1f8d33c603e8281019a0d22675c005116e165c0338d311a5e0e0429d8d3299d3019c9068ce8800b165c678800519d614e42998e6699d702fc903800599d60e3c00285971e0a05846f84cf199d60e3c0028cf119be37c46eb8df699e333ac1c788b7017e02b491d88d7247933be29d920899d7001445b85971df205846f346238a9a15ca002c4390b2e22dc1c2838919d600140b08622800b01a46e184590009188e3118ceb07120e1445b8439017e02b403580692476384c73e840119c2189c75d462399d60e241c288b70b2e10e405f80ad08a200140b0849507fe48ea002c3d9002202fc056806b00d201746f48dc31b9a48242008623035e14cc3138e471baa360403e800499d70e1445b8597247a05846f74ce79cee33966148dec916f22dc0b3859699bf05842cb4c6384723e12461c5dd227122de013801906da22dc0338597087202fc056806b00d2110c6718ddb1b82372c6f0853b080a189c2488ce11ba522de2cb80672442110c6718ddb0712377243ec027003210fc1b646ef8cbe194c2374597817e02b401380190b2e230c377887d116e0db427383fe916f019c445c88b1a620e4477c488b87160e0c697487d8dde165c0338ddf1a6a3c1c44583851dfd1bbe2cb84cb087213bc88f8cdf09c2139c672830b060a1bbc43e84fb116d21f621c84ef223e165c2658cdf09c2139c013801906da3394631830b060a1bbc16b806b00ce102c21a87b7104221f4437835b1a9a3a441168e6290fb19bc34746ef916a22fc464887d081a3e341ad86ef086533961858e97116a120c4644cdfa412230a631c06719d637cc1c28dea8b2f165c461cd4f02b637e22cbc0bf015a01a4461801118c60e2c66f85971c5d337e21c8d5b11860044631838b19be13bc88f8ce519c23b92672cf171185337e05f80ad00d6165c7504c639186004405f80ad00d6318c2cb8e9898c7230c00880bf015a01a463185971c55318e6ad88c3002202fc0568cdf18c63d5c3618edb0c46100266fc8c3045e10e466f84ef223e33740ad8df2800b034411782810faa2c0437a800500e1337e4618d5b087213bc88f806b00d2337c7838e191d0a3b04670c459045e217266fc43909de447c03580690716385473f91e319bb115442e48c380ce230c1868d311a6a0e0c69c8d2f1eae3efc92148c382b6356c21c84ef223e01a40338ce119ce33746758459070633bc67288c31c8a2172461c06700d6337c67380270032184c1b78cf10b36230a7b9c0bf015a10144608601090a232418488c69ab702f40338d5b1bf23dcc6188cee9ee7356c6fc80bd1ee60e2c6188e009ee737e405e8c311bed37e67b98df91be60e4c6f84df987160e246fc4f7380ce482c67348c38b02230a6adc345017e02b4033815b1a9e3dcc6988d35070618846978d5b08093dce6a78345017e02b491f8627080a3dcc78383911ab63be27b9cd4f070a0e2c77f8d5b9eae3efa6a7cd4f1ab60e2c7b3c3891e29356e783888987263c12292c067088214941c38d648e4f3d341c88f668a5b0e141c58f5488830e2c220452580ce35aa220c3891ee510e6444843908821c9c6ad8389070a0e2c292852ca16f02fc0568c1b1ea914964458f530a4a3d42296c7271ab6222421c84410a593d2e0ee870c8a5b14b47a5838b070a004405f80ad0d863d5c2cb8f549e970e2c1c4815b1e29356e44484410e4e356c7a5839302b63c127a5c15b1e0d356e2208d5b1e963d9a7bbc285217d356e3938391087222242208d5b0a4a14b40088f4b1e9a3d863618f57817e02b491384009e971c9c21c88890882356c2928f179e2e00445f44f17817e02b42004e9788fa11d445d4e95854208bc68c4e93846e3e12733c0110d85356e00880bf015a3d941c883931e963da47b0888b0b2d14b605e86d31ab6399c749852d1db230c47b44e939bda3b541c98ed69ccf1b4c05e83890716399c2968ded1dbd399e7bb8f709ab71b4c05f80ad1ab60e241c5853108023dc26adc06b1ab63a5c2968dce9ab708bc3688d5a8e4f1104444872702b6353a6adc86f1323264481f4d4f80ce34c469a83871a651c9e21c888908821c9c73380ad017e10046ad8d4f015a02fc20092271f79356e74980671aa3356c1c18d509d2714946a78be89ccf02b405f84011a9e14940338be91ad5391e00c882b1adf174c3614d638456477a6a7c0bf017601a432b864d0d5a11ac288472780ce35a46ac83831a9e1c9c445c027003211141b6472780ce35646b48d6f070e358c39380bf015a165a220c4391112019c220888b0a52058469b4ded817a02b415e488b911210e4220888b00ce37b41c08161093648846974df5a1a61c626f6c44100ce49144444d5d9aba0edc66c488b888237b44444853899e222a220c4391112214c2204dd7817e))))) (q (q (q (ReplayFast.packedGroup 6 0x42405e871f10a2218c18488c710ba18041568fc71a4d218e03580671a3602fc05e8027003245e441a83711a2616842ce8fc70bfa349c4318d6690a3042492488c88e3f09c400183870b5e001422b810900d2120c45b871f08da1f3627789908e3f02ec05680670046006445f81cd10a206048e78d0b20ea026466c45af800609c422b810d241214bc0e6911f10a20c8c18588c9087f0cdc136c77b026b439481f405d86162322001c271000a019c21f85251ac20e041e68d4d0b5e1c7c66887cd10d609b4076806700ba04d4371871b00fa000c82e88b919b521ae0338725017a03546948d5b19c909b60338271087e35841c08d4d0e3e33440028109017e02ec0d7826d23d51f3603380bd01760b8c911471f8176019c6a180bd2166043421f80671ac20fbc18288808b5f01ac0338d1d017a0a041448d29223235b221fc0bf015a001413883ff01da02ec056806700460064289852f223e35a40d783d908b214f439181cd0f9a214427f84a3030234340c5809919b509b69108feb199a1442086c06704da00140348cf701da1c7c6a78d3304e20e04697843f0e36417490b802700320db41b784270ae2343c021810d0312126c7e8443f84da019c138871f1a66353c002806919ee03b429e8d370a560fbc70d899111b109b613880bf015a0e24435826d01a2032c138838900ce0c3421f8ebf11ae367a21fc0bf015a306c138838900ce0c346a7923b10fa10e66f6861f185109b61388389000a019c186806b0032009421c85af1a9e48ec7418f1922621b7c72d8ebf106a15c421f820f04da309c36145af800a10e41388385017a01ac2d7923d1cfa1b7c6188eba8b5f001401d843900e2009c00c886f17b216bc8fa4bd9817e02b460d486f817e02b40138019247e33b41ff443984e20e2405f80ad087221ae91f8cc31e3110e637b84390e3e0014138838900d2385c076905d007602ec013802300320db445c84271b5e0434671818902fe38d238fc0bf015a330c38f47359e463c4c2d88eb08e3f019c00281090db701a40b545398a7214cc361453d835e116409b443984e20e241c2838b1dfe3bf429d8271070a01ac73e83891dfa1bf43b086f50f3241ec05f80bd015a019c0128405233a18043138d3b1d760f6c2c08283045e0abc85f85e504a244ec7554271817e02b413884390e6a14f444386da8a7b10e429e8f0a8db7330c782453d8e6a001403484391c2a03b4138806b1cfe00ec6778f0501a614f437a87112262310472c453d887209c40348e150e6a33bc78280d30db614ac78481af079e14f429a80670e3e21ac75e8cd50d8521ae0358e7f00ba08bc14092328db709c421c800500d2385439a8cef1e0a034c0358e7f00ba21bc78481af079e21ac75e86db05021b7c91986f490d710e400280691c2a03b439a8cef1e0a21bc78481af00d639fc033871f017a02ec0568cd503a606245ec8137026a1144171886b087e2fb63618625057921ae013801906e221ac2504bd984e210e4002803b00d2385439a8cef1e0a034c076806b1cfe1c6c7f3905d0df604348988427106a3962437c4390e6a33bc782847109de386c1f788d910de22ee19c90ef0d2921be13884390e6a33bc78283ef00d6374473f4735800a01a421c8067021205aa21cc271000a042405f80ad00d2009c00c8bd91176059c39a8ed71c1e0e4c76a8edb07fe0db41b7852f22f215c476c843919b91cd60b388bb000a09c401d80670e3e2fb4076873510de235c6e786df0dee417445cc0ad004e006404c836d031222e2437c0670e3e02fc0568dc7182a304a39acbed01a2042405f80ad00d6017439a8dc710ce3a647ae82810dbe1bd48758cdf1ed1219e013801910bf142c7f5836c8e6b2fb40768bd90076217c6e7822f0dbe1bdc82e8735188237244338dbb072636f2433c1d7004e006412d81fd0abe0dba42fc109017e02b401380191eae0ffc200836d06de45e430985a11fd615c42b4850b0872170442e886f10be219c8f0839f1eb5337e0d783d4988320d4213810e97db034401d80670e3e01ac0348e0b1c5208bc1c98e2700e238ac37e876111ae3644034806b1c160a0405f80ad004e0064200836f0c0215c4157825b1c0d235e05f80ad003231045f648bb84e222ec0b38726917709c446b81671175235e05f80ad11ae02fc05683ff00ce1c7c7df4bd997b202f46ad8c1519de33547a6838f1ec5335605e80ad004e006491382bb0baa0dba60acdc71eae1c9a5ecc0670e3e042405f8bd902ce30546e34bd9817a44646188167017e009c00c8dcf11760db41b78feb0ae215a41d48dc90b8208b4433885f073e3d641c98f5a917722ec1c983911e8d22ee7a4838f1ebd22e6213810c8db701ac8f18e7e88733a5468c822d1ca109c603380051a6210e413845978102077436d427180ce165c0338027003209c4213842f06da351a138c067021202ec01188b7117233541388d0903320602138c067021222dc45c8cd5015a006404c806700d233ec07681ab026e1c6c82e90791172335405f8189021a05d402280431a8e34448ea8d5309563564056827100ce1c7c05f80bb03461b0c298850c9173019c0348cfb01da22e468481ab17b2338a45cc0bb00463e5a45bc47100d23fac45a846d09de140470d88b9090a22ea21cc00500ce01a467d84510872355445b8d5708aa) (ReplayFast.packedGroup 6 0x174470d46eb8dd61a42755d12323813a768e087dfa31a1f7a74bc40b171d3a561b08e2a9d231f6c3bd4e77881a38aa734c3611f89399e0fb8fa69cc70f9c3154e598fb64292728c2b50c5d391e2a2866d1f4d391688a86349c7f47fc6b647bba23618d222ec7d30f761edc33a840b09ea1172716c6870601186e24b861a91a71a0436788d29a1b13d46864e2b8cce407a714c59f0d45389e33686909c4b014c04f463386a618ca70dc6cf0b4218aa70cc59b1bde164c31787f10ed538560b684c29c2711dc2408b909c1f152c2f085b291931f6c4644e0b811e20243d283c49c0f0db42bc4e03800621e26ffc4db09be135c4a34dfd80a602626fcc4df12a137de15082749be708ac19a4df19f8a45fa6f7c54d0b3615d26f5c3df07ce18c26f4c3df0755379e342858e9bbf13d48cc4ddb9e763cc41c08f2a92ab11dc4aa4dd78006228a6eac5471ba33f7c2b14dcf853a18c26e6c14708d9372633f85989b8f022c7c4844708920d3408c80349b8713ec25647d18cea13ec864451d8fa214726e0c4f5170d36f6242847d17291dc600188b0862f1dc418b4ce38cde338a6ddc28b049d06ee0dd832c80bb01743bc4da1883a00d26c9c6eb0d1d36463f187fa9adb19dc3644d67838a031a6b2c16d034d358e34284649ab7152c336880b232935663db87de9aa70d541a6857283df07bc0f08574826b04d441e4d4f8cb6193c2324d3b8bba40c268ec59d0a9a3472311c59d0c4534de85286070456160a694c0e90579347633f858e9a37176c2f08b4896a713cc27a8b52961711ec2428b0a88bb10cc22e83810a35346620f8660990b103464290070865344e27d8b929a232f3c2798bc4804b009405e824e880f148c20386948fdb1f1c3f685b69a1b42a48499214969b0d7c7fa48bf917e2d32685c0bd006934262ed90309a0b11fc2398b229a07328c7c64d01841615e267fc7ad1fb533f62a38cf699f719ac8224cf9855a412a67bc66b1f4d33d614582bc909b000c4264cf38006226a678c47916b533be0f38293049d33b623f848108e62c9a675c6730426085a674c1b103a5339e2f08af099cb176c4664ce388f63272430c3e710c10e9e06983a699c336846c94cdf80fa474a09dc1af02751c9e07281d288bf19bc22f4193863e064a2cbc0630b2d14b6296872699bb0f6c8a04cdb851e44da66cc1b7228d05ce078817290230f4c408480f850e203a401c06510051fe601c87f89103016c440485d837a2172284c1bd0a1133562e791ba903b070c40e4c9f8ba2327a137c0dd04dd33463569069037607ea661c0bd20c607ea65dc5cd197506962c381a498d71b448cb4c61823a46fa39cc2930e71092600f8021049203141d54c418b021b6261ac1df0441309e0fb90a498430a341134c1b83be089260ac54f0b9a15d2609c60b22121a525fbc65f06010dee19f837a97b3037404e48d987ce0a5c2de85f88db331ac36c48d78636429a464c361222d117e23b840b08bd231e8b58e3e9183139c22448bf8bba176c5a347f18d0e15342c74441888235943f88d6a888311046e348b986c22df2381c0390e051ffe3ff860681af035c61048b792060d8447e488184ca15c443ec1e1041d21be20a84c28327134c0c9486b8cc2209c433c5590069218e3358e0290c316f41d5470381961c0c038485d87ca48aa428c6cf106b0c2c351471f856a174c15e470f89d217de3698d6e8beb06fc19742718bea03142fb42178bba1b2441e87670fca0ba43238582834b193c32a865b03d20a34111410d8cda15148e38690800b16048ec4003817e02b4034800504e204340018217034a0e2c1c48e2d07fe085c0018271000a04340d2838b00d20e2471683851c4a3d5c033870f1f7d069603480670e1e04240358d0119ea0e1c1c18cff19f234144338f5719fa0694668871f223e340c22988352032232241ac06900ce340405d8023090622dc45f84ab039a0604679471f80d2019c3878fbc834b218c7b9845303491c160cc8098821f04dc38d905d021d16be267840d086514fe0eb8d628a4b1bac34a4521a1e2148a284c4bd0301116e23784a0887344143a9914a8007000c10bc167021901763d88432802310943304003800a03b4138806b00060e2c01d83850712017422d85251d3a3d4466880111dbe034436f822f05021bd437b907b20ba31047348c3503ae085a008c0110871116e22d805d0a5e447c0018271070a0e2c0358e911ea642dc6708c6088b7017429b853f000600447b0405d84e2043422d850909de116488f805c8a1309c4001838b070a00141c4803b002203b405d80ad00d6386c90485251d3a3d440e985090312339c3828ede8a1302ec0568027003247ec0e9445b817e02b41ff8005000609c41c483850716042403485251ea2116c23684ef0a423fe4284452180d211b405f80bb10b914260358e9d106a37f222dc27100060e241c583851ea201ac74e8525000a042405f80bb0b5e116422d8f710d1e14244108feb0fa620d4734822d0a4221822d7c005000609c41c4803b071603b4460869510421f4c29085230a7a135426c8bf70e35000e13880050212019c00183870706115c2d78d4b0e3e218c460848510a1218e05f80bb00d2009c00c846d06da21767f5850c90a30174086471f84e2000c1c1838700ce16bc6a5806b1a3614940028457021a)) (q (ReplayFast.packedGroup 6 0xf2e8ac82671f5601540ce80930bc617441b68ff300660d3c12780c104fa0a540fd8cbd07fe18c435f83cb0332131a6b4d01d253e1b2a673cce715e531b658385e116050f2e7cb850d023a0b840b3815108da31b45858d691e6e3cc479d8e211bca0f2c6a14d699ef239ac7718f6b1eca3a7c6b48f7107ae160411580d124c93eae02a819d0ba21aac2a78cbb0b86335465e9049069a09147d591b71fc54af6118822b1a2d4ae618d8d029f574124049808523aa4ae47d552bb82560b8295cd049201a000c3b8889d11464ade27a89909f57105427580c702f206dc261419d8ba23eac0ce82750c2a18642ba86550aa247ee8fd86c2833b174414b819d049e030c01981ef0e4207ec1b6861118894ad669c8ec524ef08bc744411989d63e2401a811908913eae2e7854f24ee3eaa65ec4e9197907160d381c51f2d4ace2778134a557050423652778b9e49dc30a92ab2563082413d52ada55a2b5a957c6cd22722f042798bcca55b0d6c56550298d1240a2955c6ab0b9e49dc308929ca55304741704fa99f521282859d0b315154a9e6b686c9253f19cc5595277a4ee090c2a785cf041215d494f859d0bfa02cc15e827b033e0c2c1704b6196aa13ec5b052a59ce247cc69052a18d16198294fd27704124a7c95052a395ae2bb457b901315954a8612185cf1f8e09ea94fc5cf0d56073436a929d83461b0a94dcaa3151629f48098aaca5331d9c41e529789d2406207cc0f901f6198292dc66b24b54a56275929382ce1122948c1cb1f914a3e0db850ea51b139426052778a9e173c93b8faaa5170b0c944c2131fed4a1e1098e8ea50b0ab490052778b9e082413a861524ed4a0e279928196d649c4599527f87e2412a938c3ef24e149f64f68213179949ee1568858a4f3108c261527784f209d4049927585220af2939c4db1f6949c61ad847f1ea148be1048578826b04d491742b985160ae2937c321219149b67c98d6ca4d7134459752698a8e46f2933c00310e51c0e12d87029edf0e7c7b7526587121b62931c673174949862a385b298cf0f9c633525f89a22da292ec11d221546768ce879aa4b719d433b8a96a4b347f436451078cea13ec20791070d8d495e0598510a4ab431c461525389a2136c5b55251881a103c5af524f89b62db2926c4eb08913e7e1908eb08f8b1f147cf524b88f62d5a671c66319c549262798677203a20ec86487c30c763e6a923c6850cc2219e2ab8866a48b156401a524389f628ea920c6711ccd48fe019820ea47b1a144354e678a8e399a91dc47b090228b289dc357089d20ce190913a8daf1b5c41952378eae1de23bfc41d0aae1dfa442c41d219d206e26a84f3110a206c80e5199a3321f5a21cc27f0871232633288c89f4b1a3c7d2916ca4531f643d8916d245210d23f0c7e10e923df2418c8310fad464e8c987faa4570c1c9154e3f8bb638fa3ffc2ad0ffe45b291ac675081e13ec88386ca9b870e7c6e14c678116319a919c2a5138d48c62478ccc9c531b3c34183071c5148ae09582daa453042487648cf8642233c890522780ae092a911c2ad0c0d2e3627984f51719488626a90c8875b13cc1d6521d823e12742244fdf9fbe47028fad1f50c15485e1548f87242b47d419a52118a9619ec2ec85838426160a907c033084923264648786a41b209c1b7405d881601726eac6651ba9482e1b08e9c9e9f0d6c7a88f4f076a36e2904c3f10781481e14d91d0a3ff047416f51f58dda1df28f5c0c307fd47961528f7ca3c710747d94c13855a304a402c8050a3547860618402a3bf0a9c30351d986ae49028e9c41d0cc1473e2ed8f60a38f41743c451bb860e403a8cec7c1095d46663e090f0a32f049c8c6c20d05bd323e23f8c8f1fe93ef61f98fbca0270d6c1f7847f202616ba402c7d3100945fe156898aa2d701540d3514b8bb635b28a3c3090d4d45061548606a2770a94900513787ca0eaa898c35b1fe9448e40f87e70b05446e40b8690a20b076436e874f220915de2a68576a23317446f750eb89b643aa3dac40d073e11fc1ad83ef08660f043d187b49cef0d6c73b511586b616ba885c837034d32161cf8c84a1e310347cf50ef803e00cc1b650eb89ae13445b050cd8a9a4332869c4d7161d22162068884a17f19c43368a84842f19dc10b50b3955a11fc53e50a789aa133c5d950759502120c5394ced87ca143a5ccc40b1c552c2e5cc8ced161641d2642c4cf19092e6685990a7173142de2668b6aa1672d545ba847d161d429e23b848316392e6659e8475173141d65af84791631415e1f28ff8a03f072c8a981a68b6b152c2ec85b4988f021c62343cb88b203b404183caa00f19bc3388a8e9ff30d341d54fbd87de28a27b9c59d0d4d3da62e8904e9ec747fc3644f61a21640fa7aec4d11531370e2078dc29eb7176c2d9863f0d910f0e1f9808f07853d661aa85729eaf11ec2428b229ea70a948814dc189e637027a6c4d109ae2eca2acc6870ab21982791c4fb09e62e624b9cf231766134c4b94f23899a13644b4421d8cb6194410e4f1787de146a10ec21d0b313c4e27d8b909e133e943474ef98ba215342cd85728eff1a1433047318e621dfa772c4df09ae25ca76fcd030a2a3b6e19b91fd20393b6626b8ed891df137c4774ed989be25aa76bc4e3082a016c02b844c9d630a947da4e0f8bc2383c82b91389c37) (q (ReplayFast.packedGroup 6 0x416c03c82570e31339e0f0824c945f28bc67392a31e55339e80991a9194e453a517ce510d2a207c41087e70fa6339c2eb861310c628bc7b789a515e6357c5714a2f8cd6198c2798a2f19fe0c745338ae713462ba42a585829bd717442f48deb19754b8611c8fa2a4e302c406283ff0c613b7689685d10a9e47442e18615208d357e1cf8d5e9d372e3c1cf8ba69abf3a6c6af822f1db928be5179271143d4b7e1a68034a5bb1a5441087d319ce4b6e2eb88cc99cf18c41f685231ede339a88ac34d1bd60ea279fcf3f1582120c5674f3f89023cfa7b7c6630d2a460440c87b1063a28c451091151485339e5718ce71ede2bca8d4caed178a2dac8d48aa2a5b30ebc2a892d7869a15e296accbb0ba2153c95e92d3803e00cc70352d1938e084c5b752cf81da04da951cb7506b62cf28a7d01309e64a8c18e90c90c8619cc8a78bdaa0a70a541275013949a28dc8fd90128f6b27443da89f89beb1aac8298df4a59b16c411f52cb86a60ea2964c6cb21523c8c5c74e7794aa0c8473b5075a0ea121441551e3a3c63b5273bd0eb167a2dd473b8bb2a3c74b048f15013a02628aa74fd26721e63a7a963c3ef06b60f1a961cd351d8208bc7425257815e495a95fc5d70b85498e33a92629eff109407d82da828305048148f7f0532088a676cced098d443e14e85fe906f116489f40938126014c8878836a4cb11c42368b0a8127024c2e88579247b19748ff522fa3e6448493251f386360cda8e8c54f0ba232ec2e381e12579471618d90a09dab0b1c8e24ed1874a32ea693cd271da20e1476a510fa21e197410491fe9ee313947b8510f8ba2024c9174f71884605ec7b88f95a26e131a7b8c4e5251a130c1d5817b1fc53a5e9288e9716d505e60bc84c29ed71afc2728e519bd643523dac9e70f6a270264ec0031a1e2162415ca6f14e6120453e42bf8c6a3dac31641ed93820fbc4f640938ba2024c6f7859b057e1b4c104882b03d910ee32982c723a2165215fc2bf04a203648a942bf812617446f78055010a0afc728843b06ce454c0568205023102fe7d9925d017d10ee15f8e51012620ac2cd85e30882288450d8a2b1412199c24084d50cd60c6c64e42bf812615342cd85d11bde01540428471057e13ac1b38443087639444159153015a02bc05980db0c5e18d42eb85e70d6e3fe4885816d1ee200d492e817b0cc243343348f95143229545268f4d140e0c6c9244f71805e078c7cb923d1ee24b1a728ce5101253dee34382cf0cc139462e882091bdd0afe049854d0b3617446f784a10d0a0afc13580db056a17bc1468590857f024c25086850a9a166c2e88def04120814630882b0c5e17bc110859483db18d4722910e817f045c16d40938126094402a82bf012609440428055105607b405f856d040a3dec8248e509ef720ac02a808509d60d9c0959153221602b405980db006a18bc0bd91d707524b0a728cf7917f24afc31740bf8ba215d4952854f015a02f405f85ff1ca13ace57b84f515c111be333915083db024c1288055057e024c128882b0ba207b427486d3185218c20f6c09304a215c40f68055010a3dea0f6c1ed0ae2024c2378eb308e22c2c08e8c6105be197c160865308d6119409784ef21663ffe33b8fff20393ace04981ed0ae24aa4630832902ce3aca237c57108de11c4585811d05be264432f865309de1192237c571023a4aa463082df0652264432f865309de3acc0abc4a102ae11ba0f6d04903d93de62e8824d257a32ea687cf791a1e47cc72152c7882a4a32962c2a504653cfe2428aba9d673b2473082531d65024e02a8093057e3cfa960c6891a313cfe049882b00aa02142e88f3f0c5e18d435f92c120920d341f391530b724754056857502563ecc0bd910aa58717442a785c703de4af2960cf3f0ba2024c415862f00aa021493392a5040a15b495e92bfa3ae026a95ec5c70bd6091a952c5750cba15442a982df253f045c01a529d94423eae2408a1a9e7f024c02a80850ae23cfc8248f7ba2a602b47714a139032207c3b68797062a28245098a0f1ef6283279fcfab0ae2024c02a80850ba2499c7718f3ea4bb0b2416580349e7f20ac02a9153016202bc8eb832d0c621afc3698f3f06da3fcc1a7928d1f2e497279fc4ef1322297c5158a5b0bc23cfc1f78a54859f0b341674c298c2230a4361482b80aa20aa94dca2b14aa11fc51b52659426178450a41ed9f56024c12681ed0ae247fa6adc6631ab53eae2b480930ba21aac65d85c70c2217ac7d551fb94aa13cc5264fab848e00cc02a91fa9ef34af49524f718a0e10545b04f6b87c60ffa167c2cf00693d961f083fe812708240494e8f9d9635141178e8e9d3f000c42c4d678536088a614c76903f52d8628384e5098e05e428783e907c218ba049c055010a3eac0499049069a3fe405f8e9e96a730a42ba43eb89ae0fbc29143cb89ea2e3a0cecb5316c1024e02a819d012602142e883cb04ea0ac47b284eb06ce047c80683450d86188431285750cb6154c2248cbd1ed613bc1f5928d1ace000c45084f31bad3dae7b589910ee13dae01a8f6b0a0e05ec2634f6b82ce3c827b2c5d1079609d402a836d0aa215d4312834525393cde4c8929b25460c6c90043cb9f56015404280250796031412780331d3e0db21e5cfab004a015404283cb1dc70d9c74fc11f1cd746dc16f82c90069) (ReplayFast.packedGroup 6 0x33342248657197a04643b88003114611ec44e471d84921c740e6929b023a3184859867722421dec3bb87671f2635a42779265025e05448b0471d839a092481f88230f0247cc79f431584720c5238cc5eb1bd618c238bc23904bd0cee280907084930cec2cd8ef90ba209243698cbd25c607ec3928c3b0a7618d219dc5d1049206840498cbd067607ec5f38c3b21361c2e38e87190e150cee2e88cbd0caa15e42ba86d318520cec65e87170c61233e08f91b290c7094c19a42498492218c08cc5d1034204ac62388cf10d60462467c44d0cb6233a08cc3691dc6081405f81670231233e435844d0af210647d9486b86ce105c2264863a4ce1dc400183211a06318443c47cf8bce170a19dc62518760b560fd86c284930b540d080930ba2092477c8def0b360cea257c6851a310cee106854d0ee236fc7f98e05208e0db4016833b1c0e1ab494684ef1d5e12bc16382d10f6b0ca477844afa19a21ac1948669194e49ba19dcdbf143228dc52a8a2b2026199c18d83ef251a1eb427787ce8493092451782d50ee2068404985d1095e15cc2bd8e050cba193c2a88553041a284c19d8e51098e021c01a433b9b4a36dc6df8e07064239dc08b87b5034e0a9407e833b08d61ddc9318f93259112be04982d5145e36dc6df8249034217445b0820d19ce306425786ad0d86189443182d70642069c0b68d95255a47cc46787790c7a1db41894d959b3a3ada257cdbf1c0e0c8473b81170f6a069c152816d25220cec392877917d21f0c3d69283250218ec2574c199b4a31847534b618ba215e432a865d0aa61b0c6d2824d0c4a3652124c09305aa28bc6db8771034217446df8ff3049237d47028e9f0ada381c356928d098e13bc0de8eaf064230645b08ed50652329c8638d68983313bc1508d5f18320134900850f08823b5453e4eaf8942369476a8ea785a20ca464888ce9d3f3cdc2a885749beb174404981a105aa28bc6db8ff30ae215a46dc824d1bea1ab436186251b2a059c9544df59b7e39dc3da82a523ae416c7cb91fa84933fcc045834d07560db47d98d5f00b2092417081671b2936de50c8a3714aa297c52d866709aa0c6c8a84a2f85aa1dc40d080930ba21aac2a786c31b6e28bc2b985790c2208148e885c3011637d41234db78a9e17442cd85e70b861ce42c94a2f8342024c2e88e9f145e0db41a691d125a928be517820d00b2465c17082c702ce0ca46db4e9f8a9e26546308a5b1432281c94587650de21db44218f85254e08dc95f4dbf89b6135c5ba4db98ba24b4a6ceced304ae36e2431ceaf1d82095c6d8443b8ba215e402c8d9c85ab024c0d08f6b08763a9c7688205041a1a5441187811d3e47ac6df865f05960b546238863034d36fe08e85d11d4e381404981a11b4a3dac21d8ed1041a081434a88230f023a7c8f58c47034e218c7f98dbf1eda0edc7aa486383623e5c76484ef16c2218c28185d7060618ba8f5c5d1208e15445094ed18ba248f42ba4ec99f2e3ecc210928c8e2f40bc38b4ea7887647aa509c3af075639447f1443b8ba2153c509859b0bce10ea729c08b25bd284e2a785d11426392e2ba904723a1284e2a785d103421aac36186110b86022465d86951ed6024c5098205048e02f46fac0c51bea0ea40188e07823a07126face511da23eca509c2370ba215e46ce8357003e01648cb874105c2069c32f865302da21740b38465142636de7308ec904b636da6d2c16721c136762e892d71c0d36566ca8ea71b4a09647294d959b2a094c12d8d9c9b2b365412b8e4a8e2f1c740fd8df50e2d48be1f0850e9ed71a5441187811ed547ee08e81a6a30b02ac05b82b49ed70a8419c4f378aea15ec32e919706d93b7605680bd0569394608b817b034d39160bd92789abf03146af4deb85160a442e14c6d8a9e17446f785e7225a170a517c54f0d56174436186250c3210ee8238cba857f0a2c12341a189d613a40d08b0b09ca132c35d86bf057e37ac21d91fb25360c8419b88cf145e1de4333863d18da1db45c08239062137ae2e88deb20ca0c0c31885d7119a28bc94d42bf961611c42e882a11832416c80080c51c8a14342cd92ab1ca23cdc8fd929b1a22233c51785e10cce2df20d0c1a109d213ac27284cb0d7e0afc76e8e770f6a404c15292a31912059c63b4edd8ba237ac8328e7720260c0c31885d7145f4abc377d1fd22410afe0d084e909d6139426582a11ca2318476e8f36834313a435f85d125ca06842cd82bf01ce18d20d0c6bf0996139427584e9245e4b942e881a1230a3dac1068571252231848c283291322306c51784ef0942059c0a986ef05b53dae2e886bf09d24b9491784cb09ca13ac7b581a105c2059c96e52e589d248bc35f85d11832400472291eb8d2a208c3c0859b23d548be27484eb09ca1afc2e8854f1ca237ac972820525b648ba972c54f0ba24b5488a8578a5c7013c948443b8ba2166c2a686851c0a0afc33080b108754a8e2658f9ea45f18c42e183ff0162091a8fdd03f10461e048f5d22f1199475e19083351f6a1de4333863d1886301c3b68ad704b20c428d4c0af23d5461615f91d70c59453e8eb82be9b533ae46d4825b1cad41962e8859b2309416e06090649dbb39dc8fd84f32351394676e8e50983303a460c4f6f86423d8a728c54f0ba215e42ba86151976170c1a6828b0752357e05982b48e33)))) (q (q (ReplayFast.packedGroup 6 0x472a9a0c01306ed397672e8e89045a34e299fcc2105261f3a99ec1bd096a41a299dc5551b9149663399258a673172c6f585eb0c59441e0b79106a66f0c8c18d891ca66b43f44d053339436137447d50378d0640da998c321064623ea3d9c7b30b5d4cbe823836aa65b12cc956532b8f0243f2994c30519912fd6045808917e910d62058477086940167c690051f094c9e36990869197134426b88ca8953021404484a8a64b1ab4991c4e10d854c86329865d0b1d4c7e11c889891a302dc05a832c9123224411c88d0a63b1364290531b805a006c1b745fb817202dc2fd872d0bfd4c662ed8eaea62f194c16c53158a9a4bca827c5d3209d4c4e26f87ac901b4c4c36a850f0d062032989c6810da93c2678491c0a623135c26f8924975f135c2688baea61f02240458bf89a0317541b48d00a61b09e406d8098a4b349648f9530b864a13643d6530986c247025c5c3e717153f5625e8fd4a60f41cc3de530582ee417a208c3df0801005e20880168807144c20153038a8a45da728c0d31ca1328e3388ca2a603367431552ff8cee0c7c8b850c5a0d643148b652fd8b9e4bee2aa85c28b0719ec2c152f99ffa3084316507d860e41f26fbc31b1f0a0cd411b8df6a5ef0c6c7da52f5873631a2979c2930b314bc60fb916c9f8b12cc3614717863a1c5a657cfc5195d2f8e00f8be2a5df0b2416c52ed856e4bae2ea82092399458e2ea85749cf30fc43054d0b9a1600d26cec3e91b39347e3388d1f22c640fa72ac35b09b637c2724c3e907ca31a268fc2131d6d34567248d1f1a293926724822f045a3952724ce49046239e2974c989055a28d290fc6ad243d20c6267840d0a8e0d842b0839f10614b9e8bc84e7091a4b9602c8446a5c70b0c18847cf8aaa1f3a96fc4eb08994b762f38c689b73022414b8db898830f6c62052d7819601d296ac297049d431e96a87e90b663d6c31c90c6a5ab20fc3c586370d911bce3798f848ddf1bbc6b652d381ce1502964c66709ba1eb2771cee30c154b062d888aca54700f495140918072024295fc0f1026d4abe0788174a29b453412352ad87ca47521a8c35106dd4aae8a68740a54f161c33052a3846201c2948c457090d4a3601c8072a50702bc06184009ff30f7c7fc5281803a00c41b752798b9e4a5a937c93709e624d2932c54d0b3a15d2149c1e705260882386c00f002a1c32931c3bd04c548f62ee88c31f830ab48194c578522315c7e04f6d8b9a3db2176c06100c60bb2915c6bd04e948762e982749ffb0a6c113475f81a21d7c03a44f189e23ff2249c6d1092547ee92e803502260b6a0d0c305058e06840a043558cb6130c2638355226d47ae35684e5209d47a61f283a8a3af0c8c19b47c982563faa27fc4ff02ea41e43e451d3858e48aa8e5c5550b2146063f3883e88d70e94260441f883e11aa8b0c8c3218a429289fc4d322630c7c3d64cff8cc60c7c26f8cfea213198c26f8323230143fe02d8e5282830c140a04d3788ee34dc34a41b1836205fa87dc1e904491aa67f886a90d9e1012869c1af08aa4b3a859c3d923b9424e1e6845723b941d60448293018d417e1e9834306ed404e07e85088e2700ec3894bc3835e2f0a071c0e30a523d927c8c0dd07be026401083a89edb153c2e1486f89c621ba10cd05904313dae8fe91f29ec30b0c8e54f559dee16047754f378736170228ec4d509021472771d1090d213b4e73f84591d0d3b4603580690cba193c1804ec985821ba275bc2c305d134de40c87b11ce51f962ee88c30a8a20ec41e883f0fb21f943768d369d5f0a9c7b04ea79f26230a750d14d049d0e9e1e683a689271a0424947cf8b961f3a74fc4eb24390cee270833a9c8b13947224b538baa2d4a73bc4e320bd39b63418f908dc70184371462981ba18a24fbc28513ed39461c7803f00e5392e03f913e9c0f19943d6451b8a36424c3654e0589a21e1a249c4930d412676609899c9beb136c8984def824a36926f3c05906d936e607390809b6f07cc2b34da589362302651cca30d21367614891328f771eec3154d9589e640726b5c5c30e72166268cc52d1ad5323e26a8c8e9a170b3c9604ce78bda379a671c6510ca6041a653c55106ce15ca614c57b0aea15441b648bb816e342a451c66b24c51c962e8854f1c950ac60e1832c8233136c8694093a0ea42ca012c0930ba20464104827b04f2456c15888bb11461c940128a1386d23b8a45dc4eb09d2174408c8209012609ec74f8615056215a46dc81c1197613948ea83e508760b84061815124ca284c0b382790e420a8445d83cb1e8130663c0833896c3135c6714b538aa6080c2ba4a2f83623e5a1e5cf2307962eca509c16702a211b2451c5d10d56153c5a947258ba209e415887250aea07bc2a781c08e4b174413c808904f615a43128db921f61b0a2f7c5531b710ac62e8827904f615e415885530a9e093a124c68923a5073e7368d6b045a3a820e0c27904f60ac412740bf841a02fa0d0c1df205104660d085d1049211c408c8ef91bde166c02d81c1040a04ac2248c470ca247a47c441c18232092423881cf03822c2a0e7cef90ba237bc02d859b197a0db466190ff03f600b40e78329053a1fc20e0c6850ba237bc1028ef900b615342cd836d1c0a11946f3859508d617b42f781c10a1a0884356871d858e433a08cc24908e206842e8871d0256) (ReplayFast.packedGroup 6 0x357c15e8cdd045a3614300878f1aea1f2c13282cd0bc904ee07f800b1b16008c0308d73020235ec0c38d871b060bcc6bb800f0ab217d49b741019b060bcc6bb800b1b1603fc01180290bea060c66784391b0d03fe00282f31aee360c08080ff1b1e16046bf828f052a35ec6bc87f526aa3ddc6c387430f22450c6b08d850a163602080c10100c235cc0058d8b097a3614251800505e635dc6c18581196635fc2d882951af100166c180051ae21cfc6be410587ca3f52075c3e500eb12f41d4400f804600a49ae80c90ea6031c1f08d86801700bc0058d771afe0a64868800b1aee35fc14c80051ae206bc6c1845900c235cc08281030ab203ac0178bff17861c8c3c8807521be0204041800f1af236141bf857d19de08a42df82f90cc101d6017813b0afa088a005c00b042a35fa005c0751af6360c17a8d8f0b022c140028d71035e11642ac80eb0276002c86f421580ea35ec582821485eb01d46bd80051ae206bc6c184590ab203ac148936b160200bc040808326c635e203ac0051ae206bc6c184590ab203ac9af80751b1e2c0401782f480eb4d7c0028d71035e360c22c85590b021fd403a42f58102020c6bc8d85052e4d8203acc830e1a0dfa030c2f500ea363c0028d71035601fc6c1855901d6008c014935d05224dac03080c701d2361c1e688370dc6362c171881d1afd018603a8d8f000a35c40d5807f1b0601842ac83c907ce0fa41f183491b0a362c6c387910686116427b837685eb14fc6bf82e305ea0c9a29fc2f51b06008c014935d0a7e0f241e690f9018d14fe6bd935f00ea363c0028d71035601fc6c1855901d6437c228845908ae362c6c483e919b10bd6080807585e635dc0028d71035601fc6c185590b020f6c17a87f31af614fc66780751afd1fce58282f59afe0c9c6c183db05e635dc2c080051ae206ac03f855901d60b8c371813b9b0600146b880eb004600a49ae80c90ea6031c6c383e107be362c09d8d8485e700bc6bf82991e96088210ac2e3064d01d614782951af635e49af822f17f9001e03a80070429001617980050203363c07fc29d1afd00161798005160a35ea002c0051aee00bc07f810117fe36346be82f5044a16349534005800a1fd46c1453fa6be160429f87f31ae9001600283db1b050016031935f26e20bcc07e8d7300fe156487190591afe0a546bc81dd000a360a9b8c2f3018a02c407e8d730ab2008c01480a1035a362c6bf8bfb0bea336c14c8d8f199e35ec6bb822f1b06310421c85291eca361a9b7c4f71882333a179cd7f26ba0cc41798d7ca6db0f946c24c5f98be36329b5c02300524d740648753018e0f8c6c3508198d2173c12345599afe09f483142cd8b6235e210ec2cd043a1562616c3db0b020de2193d35d064d2c161478d7e81530a44840400d87120f6c00681af1afe35c414780a90afa2c12054c28f07120f6c0548b0581ca1d4c15e81530c0236242298519160a0df2054c5811aee0bdc610400d87121d4c1ed8065050e020405487d506923f9c37a879126d630b42c08d7722aa30846ba82e3007a01d40068d7108b24d045e14c2d81020a1c1ed80650ea60d243c887d50dea0e24616536b80ca1d4c1a487910faa1bd41c4857d185b30b43fb52cd850e4b323a9c0d30ea54da61c08c0c8de70c6c37953678aaa16f42c853658dea01da9b1cd8526c316f4127535f81a21d4a951c0d125454d760da8d7ea6b71c8c3c8837c85e335f41788d7ea6b30dec6c05357a54635d2868c2e304411cfe22b81671b1100361469155044e43446ba400b8016003439f535585321f8c6bb5353a136333a9a5c45108b24d2a9a8c1af1ae2053c1eac3d5199d4d3617182f70ea235c2294c3890716361c2948d88a1a308b46be82f51aed41ee41390d08b6f35f417a8d70868f0a0406a83e907ce362c6c28083079a019427b85b7216242d40d7834687ab13dc0328d7b01aa08c401e80750dea41cc83d934d1aee0a040eb8439042a363c17183e907ce362c6c283d520be06bc0d684511ae242e46b9534d89ee35ec06a8231007a01d437f87ab0dfa1d8437a9073269a15f41298d8f07d20f9c6c58d8520be11642298d71269f054c6c442539af608c406a82830c06456415782531af14d361e480d5217a36141f38d8f0c06005600a83f6a69705146b845b7a0be0d1c22b85b6a693034c03a44f787120e1c2db8cce84ab0a646bf401587120f6c3fb90bd06fa00546c284f704aa362a3aac287047e1d542f24f5185160ad432f826505bd3d2e1788d7c97fb02047a547f5845608bc6ba8ccf0fe71f8c3958d868fc710e43a9cccf0beb058c6be45b79b1205a46be443981aa0a2411783c5871231021a3c14f1ae109561e683470fe642c41bc833f04aa36021a3c2830c0603541e685e50b5a0d1c1bc90b10f520fdc289885d1ae606ac6bf8d7105320bdc2fa4347867a44da12ad2ad097a35cc0d58d7102a235f200ac33f1b02003c19e8d8d0506180c06a83cd00ca0d2487187ab0fea1d4c1fb80150bca15f42c08d77183a35d486591591af1005626b8343067e0d1c00a80d5079a01945fe83c50f3e1e8c3f1878b0b6e095418d84389ac3160419f83db06fd35366b08d4d07123d426b0c381070a35820bcc4e502f14d1e45c8bd2a107034c1c983f7210601ca9a2d15922aa09e298ec32326394d0e33f91cb8bce)) (q (ReplayFast.packedGroup 6 0x3c42778ffe81e320540788afe82ef198c267831b0f5905c6342803f02762b643d88074827704ec0ce899082771db456782c309ca194418d831302da33144c840778d0a01dc5aa84db0642381a03bd03f10461e043d8807521e6271a01fc6850d0e2a3c81f88190fb21ec401f8aa500ee03fe329865102564b7c16f80a986ae36da03bca8100eb11dc01e40618b9e4bf413a85d71e0500fe33f864d004a00fc2ea80610daa3112030c68714e61a1481f88190f622a3c6fa8a80807f1a1c33f8025207e207c3768a03155629cc1f8860b054e266a01ec40b06c2136c2194037803a045c8854015840e04b416f400fa14e42dc5ba400d8cba193c17e400b853a44d2004c28d056900166bf800501624d7419640078a560412002cd83001a17d4667800b001235dc1178281000a361c003935f0db20e2c03a8d88800f1604003400d87b2362c0028d8707c217d4667800d0a520ffa006c0051b0e002c0048d77050217d4667822f26be3104003c0771b1d001600580091aee0a042fa8ccf045e4d7c9ae8439000e0e241e68d8f0db215f46c6800f1af2022414b80c700d235c40028845001900160028d7e801f00246bb85f5199e002c1178281079a4d7c1c486d91b1a15f421c8d8f000e07746bf829d001e00146b88c2b010e022c6b98d850686443c09d85ad0e9e1e74120817107410016002935d17fe06ac0d78d731b163004308860d0d86066c25a8180801f00246bb8081079a17d4667838900160a04117935f001b017c844400984aa01ac00585f5199e4d740048d87213236146c180150012361c035935d073600346c583e120ea031c6bc80771b1e16c400783e10bea333c202852910b5003e03b8d8d0c3a1714434400d8012361c00585f5199e00341c580771b12363c0fe828306860f4c041935f0bea333c02f800526ba42d4858800f100602a41bf400f85064d7c2fa8ccf00be31fc37a857d22924d5a006c0091b0e002c9af80771b1e0a0c2fa8ccf1afe01849b240099b1a002c2fa8ccf1b0600342be858b1b1e0a0c301800f001200561188d751afa42146bf4009a6be17d46678215006e002401f803d0fee36046ba878f0ae2077c3b0820f04a20aba007c603079a17d4667838926be1bd437f90730f560052006cd8300160a842fa8ccf26ba45246ba803d0462085437e876104a6088c0c391c8801735ec007800b1b0636342fa8ccf26ba361c0068d8501fe35e40448cb51aee099430a8d8f22220a241788881045a35d207fc237001a36146c185f5199e361c1c4800b1b1a4d740bb8d77034a03fc65a85c92582363a0bbc1770bea333c85e8789218236340ee81e91b1e35fc966828f223900360068b05057909969ae8ded19310036005935d011632d46bb8d831b1a18546c78d870c3e18945ff86c30bea333c14482f1045a35d41148d79001a362c1e6875302ee4cb46328d8084530a2c8fc400b9b0605dc6c685f5199e2ffc06283c9059a1b046af81e918620af46c78d870c0208a46bb81a5268a0bbc2c6859b04ca36141f28d8b001a35e47a8800b0cc109962fa8ccf07121d4c9ae90bd21621ea41fb83b30a2636041b584eb03a508a612883c90bea333c14482f1045a35d41328d79001a077411442f18bea333c3a983c485df0a4c3b58278859b031438f80c51b1a2ffc5f642298eaa362c2d8936c842b0e249a4417782ee35dc6c681e91b1e16046c141fd835e054c6b841e98c2a49d20f3c22d03ae00f49a481fd0e6e1bf20bbc57d02ed060e0f48222815316dc9a540079b0635dc0038d7503ce1f8c6c74007850201943a983c9016600149ae87e31b1e0f9c1f48d851b16020c1a184f70152438c3ea90b520b21bd4858837726960b8c0039352815306bc6b885f50152333c0c1905e83cf0a841a383d4830f0a846c783e71b0a0fa46c584f70686020c0328753079200149ae81df03ce35d46bc827f26a242d48588377269611642db417785e2308209dc22f26be20b2080c54f0af101de0078d7b1b1a35f41f1935d0bea039c6678077045e35dc07fc29b0b16472203bc1771b12039c9af861307c6040403b8d790dea1d2c09d8d77053603fa0bbc0e70c260f8c2bf40778bea333c03b838b1b0504ee9ae8d7f053a27da080c5f5199e039c30983e326ba022414b8db905ce000c6b88d8302ce362422b807702ee417c6c288d90b7a15f47fc935881ff4d74035858b20ea45242fc8d791aea16b486540a988a64d3a03ac1671af9018603a8d7900c2360a03ac2990bae0e6c0f39159210233ba030c299068601943c190730e960f5c04188110b621344030935f21961f546ba9149207615f417b837f1ae206ac91a406187ae1e0c1a185b11022128c3cc90731af601842be837906fe179427d867507e2182c7fd86ca80c3422c002935d18423e5c9a68d72804703a4054400f98be35fa005c2ef1af900160188d8300c235cc00283c907b20f4c03a8d8a800b008c014935d0016362c07f81011b1e0fa406390f9027603fc0058d8b001e360c2fa84f7199e00140c1c7910dfe01da002cd8309ee04046c7800b1b1600141f480611ae600c482f807580ea361209dc1011b1e0bcc6bb800b1b16008c01485f51b3a333c1178d7a820304ec07f800b1b16008c0308d73020235ec0c38d87000a0bcc6bb85591b06160401485f52266039427b8ccf07ca) (q (ReplayFast.packedGroup 6 0xf0a632c01d1ee1317e08f9294988313ac6e34c3786360c4a38cc5cb0e31307e2e88e1896372c6c27a8b2898130364637470581b21c12600c1ab257d024612b809097ff0d341b74bf78ca22fda0d2c1a51a9a0e2c1c383831a9506960d28bff07220e346aa4bff9e8e0e4c6a341a5834a3d225fed2191e092fb627384990da215025f0c299044d2f0e8768566975b135c1b08481195d061e092818696ab135c3d6451b89ea146a350c681091e1a82582c5d318892bfe27a881c955719f41ba8545144b084c2c24a1f89ea43224fbc67f1a3a479c8e6829b1869117626a845c8c371b3c30d49c98cce32e24cdc67521fa47f436549238932112246cc49b2015225e269816f2339220626d8e68902b20546b648699cee3fe465245838a8a160a005c3e3001521161618896906f0c8c3c3482d84263a6240ed01d102b47f48eb4811890639520d2c1a51ebd200e35684151dae2f823fad2d3080215023e2c7c517ba17845ef47c58bb617745ed47b5860a47ec090900e8eb3152c8d741798a0a05e239fc325011e137c7d082628d8f19943338b108c0b464c30246b1a60218d2357c53b06051a7e2d082dc806f0bd401b418385fe0c0414c8182806f0c2c01b42dd8ba215d201bc2dd006e287436786d8806f27fc50482c305ba1b3c0928a1b006e102c33e82d90ca61a8c2d0859f144628942a287590fba463a16ec12514520b74340830b092e31ac3538a210e7e30cc3da42f5860e30ca16eca29143a049450d8109006e0c2c954933326620b748478a210da21a9433f925514490b7650e840b021200dc2388cb882030b6432986a4806f0bd43638665144600dc2e686671436198c515887510e61abc64f8101182a06045148a1306ce0da462d923124ba261c15b8a1d05ba0ab434f8c891902115c60f46af8cce286c3328a23041a21d443982051f121b1c0b6866314561abc35891bb13fe1f147f588c1143e492451047c58cce286c331849d14551b1e17a887310ea19945118667143600dc3318a2b0d8e40543328a23006e173443988750cc628ac3338a1b059628247d98ca710d6168427184e709d6287c51083fd11f605bc7de8c368d8f17343558c1505c2060434e86c285eb199c0928a1a806f18ec31c8a270f8a1b1c50f85b3006e23ec0b78a08806f1b1c50f86390c76199451186671436289c3e285b302da13ac095803705ea442a363ca270f8a199c50d84e3082a00dc0b687f50736329450484ef0f8a18f431b86b106261dcc42186c68feb199c50d84e30d5a1994511866314561fd47b48a288feb289c3e286af0d62431a2d9c39f0b651f162eb86651446198c51585e10bb62894514859b2232153433f85910ba21b3c83e876b0c5900de3e28037143d1f163328a230cce1fd450d4037944e18ec31c839f006e16ce3e285b2806f21cc43a86651446199c50d8a0902de23ec01b812b10d611347d98a128feb105443784c7226e049443547e3a1461eba3cec545231d1d4e16391e28e7f1cfc3ce87e30ea6261c3fa8a230b3a48f451247f586161fd42af8601056e1fdc61991bb244e0ad23fbc3291d711fd62398a1c8fc71cfc7d587e28fe71734080479d8e7e1e723f1c51325351f2e161880a8f3b0ab44c3478383e630ca3a9ca1b0e7f180423f92e908fe0fd430588070f021cfa3a5d00f0e87489c619473fa1fa282a304d1930c111cde2398d0c8e1b150c31f91870b8504ee09d86948dc70c2436cc4971e21003600685908cd311cc01e464b86c20d7458b460f858e1982306c4d71e2d17e630c860f0d8517d62a286790c9517ae2c58ffc8b7f0c8418d88f88b6f0c9418f8a188b1b05fc0c281bd098115fe6a583b51a9115264e4854906b626e208bc127022e219a2acc059180915261b089c88a7f036404e40a38f121bdc1bb80a300e5044621781108a5303bc38944f780ae014c0d340fb81f6368225ac2c70e3a49120f5c6cf03d51116655820902e110ce1048e6a87af03dc0c243d5858243b21e4c20903031b040c083c5a05a0b7a1d8c6d306910e8692e81fb0cc10dfe2e3837987ce47521b1c02f003a083a1a8c9e30a8e277a1a4c6ab20a90d1e34882ad22010c9e2f58c0885f3497416f42f58cbe4632179c2c7060a048416e42f1840e049c16f42ef858e0c1466342cd860a30ca15ac2c7060a40a2145d2150c0d0a06191831b1245099626e893484ab022c1f2912e84a72e2427a8bac84832e345d842158ca2197c17f41fd9ace170a0d2cd4d071e355a0cdc5cb19760d442e04187892233320c0c36706d211147354177864a382a0b8c5d50af101de2eb8f6c807f00fc329865109d604ac94982da807f40fc40b87631f2601dc01f866902e20b0c07891651322116434286870cfe12841948f3082e340fc40c87b100ee2b3c6fa8ac08277208c3c091f280ef01dc3428b910276166c81f89d5172e208c156878121fa2b6209dc68500ee2e444ea813b25d628ea09dc66902670c84349813199821dea03bc66900ee4652078c2eb08aa407203bc03f0312198c34286690eda1ec403b813b02e20b0c078847708161a548b28cb72062202c40b8133026213ec2a385490ec60ba414481770d6610d469b836302161c443a58333047e05d418c4177a5c6428411f83b102e903c601f817105861a1409d876d031219440bb8b8509ca0c6c850816d0986) (ReplayFast.packedGroup 6 0x33cc05d80ad00d2375c0e9851d09de047487086db0cbe194c22d401980320d5c46e87710006017443c81250db611c424d84911f1a375c44e8027104210543e984f11141017600c835700d601a45fb8027093641fa013c0bb015a22d200cc0bb015a01ac034801917ee0ce446e801900d21dc40338cf300ba009c0b5405d99e6000c2388c61109a3f4419184dd092a0cdc02e889c867304946d28c6103a5009e768806900d62fdc0018cc3023a3b54426889d09ba34da00cc00300322294013806900ce05ac08e800310f201a4033816b024a23743b88671109a0c8c19c8d930873226c88f84ef1a910ce6150800310b23274152820910e5009e00188dd0ee221e433884710d1e205c7c98027093612446eb90a91139009e46e8771000621e433884710d1e20643d88cf3004e128444e81cd1ce61374426402791ba1dc400188790ce211c434788230f0220843e980bd017601ac03384951bae0cbc26a90310a463bac6968e7b08720ce200cc00310f223743b8801908e2000c95c888c8033157c00c8cf3004e4104001889d00d23bac70884571de1009e46e877109221f3488f4019817a02ec0138019084e0dc41978ee8916b1b940e9489b9136120c23e88b49137227423b889a91bb237405e80bb1c160cbc7018e170b3e000c03588a92156216270bce03000622bc70b8d6d107e1bb493d86069c2f01ac2eb85dd0bb622a499d88aa993b01ac0338c9c9c1702f405d832f1de9381e7138545224537e627385409bdb35dc7104ddd824a46ca6e7c05922d5371e18e831f1215165632e86530cb2197c2ca920726411b6e03386da9897016c62542978b82171c14b914c9b730fbc1f98ac89b6f20843e983ea9b4313ac2274d9d9e8a3ce42d88eb49b1f154c0ef8574947748ec51d8477146136360258fc89b17355461942f385e63f226c4cbbb09e62f2a6c3d299203936160278d8381be3f2225dc4bb07ca4b2a6c0c16f246935fe2ed90c686fb0f6c1be4d7d8eea16126bdc2a5055a29826bcc6650cce2dea685cf89089909261248d0a9aef35dc22c84551e6135de79984571e81325e3438c5b858e44a252ec149237d0d96217804506c923be1918dd48e3b022c1a987b488471ab433084218846108401a435386a61c72425c47709022752417c323105104e61ed935b027120964fd82a913291dae1f485108e830f4430183f68577039415d46e19a5203148a246df887a3f6236bc4d711dd165e1fd8630850b0774142823e867b173c2ae82450b850c3e03f882484d3115460041e3815e4782088c48309022882064c4df09b624c204bc41b08d1018e26d8df88013377400480c918b638d4034900f05c20b6c42581e30596025c75f90c3225a1dac6d78ead1d0601040c581dd00c6044419e803500b63bf419f8f04822303bc03f86d6812f0b6c17080c9201e212c0048c5b1c6a01a46ee8eef012e081c81d925d1d060cf4134811101a2053c6994269801237740208daf14ba37f2088c06304a203bc03f87411b5e09a475681dd0b2e1b8437b830f0dbe042c0888d328e8303bc0c5882e812f0b6c0648eef0ca6197c1708ddd0012316c71a80ef192e025c9558daf1d5a01040c580cd04ae20ba0d8c0d91bf9032600480c901b237f417040c985c237746d780411c2e03b400480c904a20b6c16581b11c6a062c3a08ebf019a20ba064c0c91d7e1d068378eee819303240f087411ddd03266d78ddd00123ab4064818b1c6a06c408182da8193095c0668ddd0082385c076882e812f00240298a5d012d0026064800894bb02c4057900f06623bba088c18901ad032606f909b05c1002669980c91bba00ec16d82cb05c2078c807818900d2002485c819902a611446d78f151af2326437a86f720e641740888efd21fe35ec78740c99bba34cc01d82e1201e062470b80ed02160c3c37d8d771d061b7c7778a5d1d7d0026807884b00d2377471a80ef00fe00ec02f82db05960b840f1818902161c446be80c9019603446d78ebf00a609ac004912d006a3a0c756833d203535f66ee803b031238d4077810b061e1bec0398d7902a63c526bdd05f1e0935e61c58f049aef40ec7774081810209fc85a4d7588a6115470f45b3881e05bc2d94d738c2a3db26b8c545237907c612281f09ad319948984c25984a4a2a6b0d0a11aaf45a49454cc78cca3f7a324c76d0f860c4c3248f9a9653331c40c473189a62ca20c9c7310325355606f909a9a9b0fd498e4d4b87ce0ea26a4c0031db621e26a3c32d051e373a686c23725f9337632e865b0286041a66cc2370f9d17ce2f98c68999f085414c8bf69997104c83f4cc78f62214a662c4d9105125c626b84df12e133067c99138997f15e43f9835488cf106c8388c5b08cd16362c684c6830b040c0c24cb989ae13d478b4cb586ba3c22091c115024600d2434c4e310d11d66339875888bb11d422e4c65805e3192491c4e7124532be1e69368994b167c9a1470ba0ee1c2a64fc6ab24f13266065928c991b00e496b4c7388a642ca633c4e3194930f60cb83d69847173461148918b964b720dcc41325cd01e60dc904c80171aac0da80e70d5a0a7463390671986002c65f8087187a3ee466584ab20de323404286b91b7209dc03c889118e5322606e8c6e8ebb199c3ae4c83a04e35a2640c5cb257907062e981c098ff0c8490b43c389b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fe07f933686330a4c2c940ff863603fa0bbc471145d03fe007803d1d2604ac338831908e21a540bb8819157e1f6420a80ff25be0d5c7ba8561158a150c3238695102e1d8c338903105d2175c1088598863304ac27584a71b4207cc74e41778d2a205c7c98cb71b2a13ec5609009157900f618d8a62801f1b1c0078b0d06322c645a28b5114fa2b2c601877325c608dc01e894109ba4bfc2eb85dd0bb62d2c5a785550b924bf41b0839b02ee28aa01ecb190cee300c3b990a102da139401e8edd067641c459e84ef244100f633b90a102da136c864880909de1edc838803d164d0c6618c8b0d001e1b1c21584710cd610e44228a6f07861dcc06486b4878724c406492e3046e2c5c86492ff0f1613bc2eb85dd0bb61e8c5898b150aaa172497e83a30b860e6c50d86bd0d820f0c3fa8b0e908b003c18c8b0d085610e43638477108a34ec3b98c029a771204850816d1a76137467d4d3b9caa0cec49b484588e2024c538842d89c210b221cc47115763cfc23b84e1157a10b6280846688571b1c2158695103210b421c8931019244c2216cb11259224e2215cabb123a13748c14319961a0c646518a6e86330c644228b0d06520dac36d811d085a10ac6f14d0d89b633ea422c1cd01250c66422800f161a0c646868d0314f5343633586951a1240c469d88191046175c3b6878108b629bc7818b1516263434971431996861a5418c88231acb0aa49954b0da66e2c3467ac31b15952c3618d884486331a5440c876d09ca229c5a18a7514460b0c69d8d09206232dc59f8b410bae13bc97e833d1c8a08dc2358319012a049c6b2484595862aec42281cd1e7d2116531867108b510e621c903e801f003c99b8845266e2c32132c2651da224c2422c6c7163229f45658b3312820994422400f86523bec36381cd161a2d444e0800f19e92c36586903e9df716ac7498efb06d60d847964f03962e286c77ec2a906692c3687288190d8e1eb426d8e0516193bee18d8aba9dbb07345854ed796661f445934e559caa24c276ac43f14f93b4626e84d316190c5e11c83169d7f19948bb47ed81620ffa258c2390fd90c5e1cf840f02de0c5c2584eb580b634da756c3051b5d3a761ab91249d3304947204daf824a403a6d6c4df09ae24da6d5c44d00d6106420b8207040200d26aec0b11f99335e6d78cd7076a0ecc6d54cd79df60eec6d6457f8afe35741d983bb19ad36be6d78f0f076e3bf2517c4eb1fd611242278419082e28bc74c4d9189d604ac2538da11182016c8e145b5847217642da8d9122813a666e7836e9d270c6c5614e8f84721bca73bc31b06422822735cb45194629d2734c65b0b3139564a084771265342e337904481b7036c04e47e183ee309c15287e08007000c68544238006108a210c0030841092600182488e3b000c38e41238006048a3dac0030f691ac600186b08867000c21943c980060f2217cc00305f11116001844484ab000c12a40fb800603ea433c00310cd394e0019246822f000c08b4181800606021d0c003074112d600184b4864f000c1934e3580064262711c00320f5388600190fe8047000c0114e1f80063dea655c0031955386600191fa9c2f000c9524e0b8006394a05fc003017d1d4e00187529c07000c92e4a138006284a6ebc0031cd50b3e00182ce9883000c6204d938006436a6bbc0032265336e0018cda98e3000c6384c7d800631f2645c00319152fee0018bfa9ad7000c7ee48138006204a6a4c0031f65031e00180c6806b000c01a4d3780063e2203dc07b137933d61568fb4989331242624cf39c5619048ae4cd398c224e23efc4db06c22eb431f86410fbe1582661cf3f159532762aa8d6a84cb133c13249c9855a26e246ec2c31f5922d60f982f49163102c74e48af86c2136c18d8fde915700bc907409f813e3c3402987f29153049422648a59f8a32ea450c5a9208d227658c8361168911ae001842108d600d2383c0030e0d226e2488fea911b0aa44c34879855a0a2a439c23700ed218e0928fea8a47408429148598006049c94f484d81ca33d22bfc57f19a51f3620589c880d701ac16f471f8256328432f92de894f04ac650865f08910cbe2e785c284530b7c32f88c0839f13841d840bd89c63f0a05dc6d3231502b625183a880d7197c2264017894e005a034c32110c63e12033c12b1b4100662e786c28007006418280190006019c18588b080cf000c43c80bd015a1a3433887cd01763b7438f832f003202ec76e80bd015a1c7c00187cd10f219c43488819103e1f643a38067114a01a4150800310b202b40f982291efa45b445487cf115501a600188790ce202ec76e869110461e0440c876d017a02b438f884c80cf000c42c806b00d2019c10485750cba3edc0b08125039e34ac44d40bb800621e405d800310b2499c15283210dd719c437540bb800621643e688790ce21a342e980bb065f1a4440c88230fb21db43c0832f109b37dc446432f800607cc10488a50b4e45b445587cf1d26223205dc0bd017601ac033832f1d1d1f3600188af000621e442c917b055a208c3c090fd11191dc66bb8e228db719c4822451d8646137c67d44f1a016197c650445b8d1e10e644088188673175494b405d814201ca013c12b23364b7a00cd203003223743b8800310f2009c0e6884d0646340c2388438804f23743b886710032) (ReplayFast.packedGroup 6 0x11c2a390290db6005c7de81f7141525b619a82a11e250bb626b8b708477284482240f39f7225b200bcf8d102e1d8c40c876d0ce2198c16191c5200a08ec3e582ed01e6005a82cc3851a7133ce1ad8cf285cb102c33882e49c2f456c2ea85750cba385a506d03923060c6c5064d5b89ae1b6a2c2d109129d117e191832111f90b962a58d5b06ea1614172845e9c2f465c70b4f6189be381448848f786460c6c486444586460c8447b4433a36e11140b8865d00290a368ad85d5194e2d4c2bd836908650036146800c9ac30c6c6b047df89021f7a2cbc6d30b2d1d0606a87408123032c0484a1394261b7e8be8f60894f45f4253434f869e1b7a15dc28f057535e63318d788d771aec856432b8d7209ec19582788d77007466886bb0d5a012402581c481e319d4078437f86fe170a82ac6650f0d101e359840689ff06b427f480d8b3a27da2fac6650be9070e0e1880c82830b1c0a0411182224a6a826c4db2415232626d88c88793456c1e44445a2b6111205fc0bf024d410626b8a8e82234a740888485146125564aa848108f6250a816c32514653a7618d8e9ca0530c8418d8a0a9d93151c7644a13a2fa284a764c40b1d9248a250ac32106362852458c55f0d660c8419188ff116e22c447e502586420c8c483502188b6235a569c31b15a52b5618d8ad49cd31944734501b86460c6c4954ffd8ba64c9a7fdc6850cba166276bc0f70756030c8368ed69fbf43ac8c14593a5aa164a7eac01524192dfe7ea8fa0887b1984413843d1bcd02a605480268853198c2a38eab08521ba25bccb79115e25e2544ca8916fe28d47a38ad49dfb342477e4fdd922a134c54d4fd989ae2a927eacce51f593bf626f8efd120d259626f84d112c93f4626f896e9f9b198c3c390450fb618fc33786710ac22a427e2c323129d3f0e18d8323124d25ae191896a9f7b136c26b89c69ec304ac38f92df041a3d827dcc5e12061225e20784fb112d3d5e26f8f569da3137c7684fb389be13444764f9b89b63e6a7d6c4df09b62532768c4db1da13e8626d8fa082ef0c7c0bb4fa189be253a76ec12505bd37066e08edc9c27044c16f4d1389b63e82681ce131a05094e12984f31a2538ce2068e329f57135c9274fa189be25227cdc4df1295238e191832111c52416191832112092a165538481150931966328d489f13135c26d8a80824f0b6417081271c05216642c82de9efb216470182da93fb0c8418d89fc9227137c4894edf8d663b7a642c16f1909244e26b891292df135c4b74f7b89b6137c4874f1589b63c52258c2c309613dde09e8d2a9e073c0c13a4f7189ce061a7b0c2051a6d3d7e1b483670069129e275812b10d6129c22484191a911e8e34687a2983f137c26889669233137c48c47ed81ba37f2110c593183e1fb411045ed818a17b411085929eaf13444b04a4f89ae293a7a8c4d715dd3d2e18d8321142d3d2616183168b1b13842c64b5788fa120c5ab4a1186360c845084f47847240124e1d15913853d0669b8446884310842604f3989ae136c5b74f1789b6135c5b94f0f9a6e3c3a78ac4df11d53c4e2ea92b09387088c14682749097212c4e147f187c61fc2219c12308653c3e0918da4985315ec2ba8c290cba01647db41fda2b207f22f4c5e923a92b36566847b159d25564aa894692db135c26f896c9e0b46a48124f039bfa09da647cc8f13ad1ed610287b492070c8419189029d2b102c74a4efb806600841074edd9e262eaa76bc86f07ca03da0bcc41b02f13b567ab8b3881ef1054271858d01ee131a768c4d112893a7619189209d271ab420a86608e170d143854e6b9a6e387a69dc3232625340e9258b6c9387270c23d89c69997007c10382df00a20702661c321141d1d0e3a182da8a1f143c0de84c696232c7c23b8b108b7f0c8c2df4cb7a62638144a24b1ba5ca112258cc6c10d7e18b2586c1b9091a0dbc6654a738386031a537c2a521f90a4626e84cf12c10036343828f05220032517c421096924d615492f691f70b1c8df830510260b62457c3232591107620e8e52908b137c26889349057135c59c473186ae07cc38f443989be23ea19dc7a315962d143988b3d0676250418d866519890cee3d18731167a2b2c5a2866514fa10e458c8acb06360cea21cc66509aa0c6c33b8543143e1e6c8648b33164e437427784388e631e8c5a28acb0636199453e81cd128205dc4158b330e622c62415c4dd0feb199441747a3801e4cdc21f400f801e10fa07fcb1b09e613ec58e400f8636003c0e68ac1256e403455e400f801e073418d80fe8873139409dcf6120e103fe3318fdb02321eb2007c00f065203fc3388ac3157604ec661845a827713a4369867106922b1c09d8a091cce268209dc5d305a903fe0078a7514c603fc0e68a73256e403453840ff81fe20ac09d40ff8da613a41a48a7914de198c457400f801e03fc5a28a7d1596199421c8941063e05dc59987318b921e6c26c8ddd167917267c990dd203a13bc1e190a08a8713cc902443981fe003c565831b168a199419dca7d067610ae76d902b09de0f0e0b6886e86772ccc8068ed7099a073459e417782de134c8b340ff867605dc07f800f078639ac09284711fd610ac4c88cfb0a2a1cc4937442b89ce2304227865f06ae19c4876912487870cec07f8d0282ef0cec00780ff025605dc681433b9daa)) (q (ReplayFast.packedGroup 6 0x11c338869110321db41628a3b0642318c36d84db15990b16079804708e204947f584a7210a429a079c1f9008e11c433886911032198c07986e9039a0b1422f85851a264c4c46542c58fb222bc16240f381e6340c51d9241109503ce23886710d222064331812501e60b942a383d51f4d03ce238867101e6103c27841f9808e07e43388691101608ec40c868d0cc6073442784831a763952427c6710d2220643318d3b2159202e11d83598d1a2c2a11dc125079107e602384710ce21a4440c87d903f208ec1ac86e921560c8c40582c588ee0b12405c6710d22205c7c9914b1f891ba6092822910f6103e0f9912686b3073411dc04708e219c434888190476132c1ac890305c90d66023823b0d6607e423886710d22208c3c0811d01e63aac1ab8da1109643a45ae41f984a2011c23885d3101617dc0e688c11da222dc338869110321f6433181f908ee34ec162d30912ad07e6338869110321fac40b8663208a0c8c4278943129223ac4a285471d563e9c0fc840f073e0d6416286e89017011c23886710476132c4058ed9120737fc75581252275202e023823b09b611c4338869110461e0440c876d023a03cc2a38eab1f4e0d5c0f98da11bee2b3211dc04708e219c4348881904760b942a38fa7208a07cc19189550cc6049483a907a85cb198c69d91da8477011c23886710d2220643ec811d01e6151c755904506ae0c6c6d0918f159903ce3388691102e3e4c844404792520b94405804701e61374338869110461e0411d8d0921e623ca11dcd09121103ce172804701e6342454440479016011c494823b01e620de36984cb1da21ab48c5480b85ca24a407986710b0a19c434888190f62411481c88af266237d447f458588be4112023c92901e6202c17286711a263c240238fa485cb24a4079897105ca2dfc338869110321db42ea88230f0208246fb87b121ca16143318435106e24822c2c671208a161419188eb18260fc449842e592e20824494823b01e6240c88c86710d2220643b685d510461e041048df70f62198c512843505ca3a7498949718476202c481892901e62dfa481c4cb0da635bc1948c93195205a4037480b925203cc4058970858b0b144814929839a08ea3dccfb915f510d6104843485cb19c434888170f72207c3f38921123a0b9449448cb91d6490447e48b19f4a07cc6fb480b8ce21a4440b88190cc61b6c46b8ec91d391cc619186da88531acc874423b81e619c411d84291bfe41fc6ff86710d2220643d890450412235c74e8435886a39ca214c23b01e619c434888230f0210a436d8fbd17221a34012442988521acc5068321063619c434888171f2642a45074429823a08ec07986710d22208c3c088190eda1a3410485d51f6e37dc32e857906ae009421486db1f7a046478b83f1182510a634888190f621acc2148db9080d10a65678e7315b108ee07986710852005c6ff87311162411200bc671002e293c11d4017823a19c434888190cc6151c7d281f305be0b0400b880b081640a436d8fbd24822d84518442981e619c42148dff119625c67e186da91974084822442981e6232c21492b912e1321e26586da92e33d4436d4429823a19c434888230f0220643b688171e123e9482281f31f7a0b7c160842912e22e468748f1692e3174c6fb835d1575240e64a9261190e0a1c88248cb863619c434888171f262e443468cb5067522f622d8ace81e703cc338812509ce126c22783571d56369420c841710f6139c22782291a9215c445e8f4290f704946d2865f0cae1944273849b089e37742f68f571faa1cc648190448bdb126c6c840f38ce21cc48409085208a19c434887312102421409283c910461e040798efd12e101ae435806b06d2375a110c87b119503ce07991190b3640c410285d70bda0882842c125210942060138167094d2e468588ada8e631cc40928b910ce2420476c9044a10319c47848fa50db60d5c0f984cb00d53b7e33183d51f492e4619186710d22205c7c9908112ae42a44b547318ce21cc485b8b91149e1b6a5c8d0b70ce21cc48598b911dbe460a859d2b9216542de33884eb22fa049434888190fb21a3418d833b216e36ac85983571d562b6a85bd269142142ce275917d024a19c434888171f2636ac1ab8eab216342a457750ad8d1a250c23e8e54a1572dfc36d50a78ce21a4487288190cc64c4c70286db09ae257a512c6710d22207c3f39109129623ac512894312960dd449850998bc6038413d4b5787e6101a588cb57162142268448b91090a2c7a844c47d21522cd2527cf511e8e293a21ac43506ae04248448170918304944608657264d28962a58a24a11f080471142f984020be2844c65d1f6d42162df83c98792456c10484331f6e21ac1b48e02a1031a3c40c87d924d24cda83fc5bf20890f561ea907b8a8e1f6440591c1081246aa7cac4151f2a21ba398cfa50e623aaa83bce0512a541d61608edc8bef1ab427085f6a0e343cc51949ab80d226aa1a0c027068102a605492baa0df380c16c506d854a28fa05fc20523fd009e013917d06ce02fa6ddc2791b7609ea833c3f3159d3ee622d8ad48eb3084c3ac4c4b86ce380a568cad1116f0c6c36d422f845e3ae21a0d2bb0256312c01340479e2a07dc88488b6802f19c47848f8d1032198c2a3880b0682116c7c688190fd632543388f091f4a) (ReplayFast.packedGroup 6 0x2f618d8a6a812719ac7558361012502a600b800f0936139c092844f06ae3dc47e685ed11ed024e18d8a64802f003c054801709963e2448982c50442047c176401799f602f4007868d01261a5400788f710321ec405e80a9001e1a344fe85d504120c6c532801701e6299a05eccfb0152003c05e83c58476111205ec00f023e0f244fe40a9801e02a47c48913201a047c820866f058a3fac05e847106ae3c247ec42c589ae3d72054ccfb0152003c47b40a999f6003c4fe800f063602a45328a690fbe29aa054c11d22fa13ac6d58357201a003c33586911d5620847c08a91154a29d4023c7d31971003e1628047001e07347d68ddd12c9011e00780a91fa202a40078047085102a600780a9023a0b142658c4705ca2ebc176ca1310d63192162c047001e285436d40a9808e003c05483c5204a0b144bb86db09ba134c5bb8ddd176d0b16023800f078a02a4338869110461e0440c876d0fb210d4265840f086e0bb426e82c4886f049424d844f06ae159c8d289aa886b003c02383c50853409436d440f920e13742698a331bba29221e2c1cd0153011c00780a9204a328a054c6710d22208c3c08047001e02a48908a568153011c00780a885db19c434888230f0241c44e640a9942a19c4054904505cb136c17640a9942a19c434888190fb202a436d8baf082a317a162c671001e1a44411878123e624aa03ac089010a45d2023c00f008e19c4348881900ea0b143b685d510461e041048df712563eb439842c5801e011c338869121ca01d416283231f5a33ea162cfad12ee406c82a407580ea19c4114c69110461e048eb40758476215403a896f20361b6a0fcc7d90f621584322843680eb126c27381251b5636941148417040e0dba023c1cd00ea1754338869110461e0440c876d001e011c1048df715e5011e03a85d5008e403400786710d22206441187810f621db434684d705ca120410480f31bee005c5744075808e403400786710d22439403a8b7109b607e203ac4d7008e4034007867100ea1204172407589ae011c007867100ea2eb48c1831b15f101d6806867115a64572023c04709b601d4338869110321ec400782c5172a11dc21a42c589b6003c24085d50ce21a44411878110321ec43b68209086a37dc56f40758ce21a4440c87b1008e003c1628b9500ea2f22162c6710d22205c7c98bad21522e72023c00f008e2dc41628b5a85cb2b4c82242c595a62d820fccbc920aa0c6c5794047a2fa13ac08f86710d22205c0078dab03f2011c238900b09e2194432b865f0832423a0fcc6b3175e135c2e48af2808f460c18d8af30ce21a4440b8f9321522b7a00bc8530b5e04241ab83c4801f003c0238f71002e12543388663039a10b4348881921ca16fc0fc4017808e003c00b81cd058a103c36d86710d2220643b685d510461e041048df7102e3e4c191914b12590b16338869110321db402380170baa208c3c082091bee003c24a81cd085a3dc4872866322320b140fcc1f9196d0b163388691102e3e4c40f87e710321f0c3d886b306460b146b685e11276258c24182e4858b252c3ac88ea802f19c434888171f2620643ec8047001e3dc41628017081e1b6c46b930922962de2207cf7116fd0b1600781cd081e07e4338869110321f64162440f808e003c0e686d30ba63dc446b86db09961b0c203c32903f50b169848fc2802f0734007c047002e003c2df82c487ab132c0c3400f802e003c0238671201a0f5434888190eda356c0fc8a3118c62b3a1ead0290902070618d8cc2802f011c00b81c1058b0b146ff86da858b321c0c341c1802e003c0238671064607041628947090624da162c48111ad070623881251c820d5c11d8eab1f85005e023800f0ce24034348881910461db43c08017038217541048df71e7d0706338869110461e0440b876310321f646ad86db1f7a07e45b68acf22da37cc75b40178636011c8068f3f001f011c338800f002e16fc1ea8dff03f2161200bc00f008e403400b81c103f21b6c26b8a311e8e2b3a0e0c68d06360c845078b57004a3d2a007cf8d10461e0440c87a10eda19c400782c50baa082411d8df71bfe457411d8dff064624941918b571f16082411d85ef0382247a162c00f008e19c416283d51bfe45721eac1251136429a162c00f008e3e3440c867106460b148108fc2858b1acc3d08491024a226c7208edf06ae25ac4b0839f07820fbc49c400f808e3e34411878110321ec43b6868d201a047400785d5041203cc7db8df70cba05c41ab80251fbe0b142d78abf15d62b8c1f88406858b2b548338407159d003e023900d1f1a208c3c0800f058a1b6c78b84291f790b160078047201a174c7c688230f0220643b6867103f21b6c26b8b6d116222f2007c047201a19c400782c507a910361098bb487ab0c6c3dc8b5715dd0b1618d86b3058a40340c48f8d10321f0c3d882e506d62b9435684e506522bbc561835b07de3cb45f48f2885cb103442985af21e20e7c256804501de06b438a42c58d66403456841f989b61b6a0e0c1c1266e023496340f38412047416f86590baa139436180250da9003e3468cb5001d011e02381f9058a073407982e507aa42ac41b86da87ab0c8c190845f08ee23fa172c471024a3fac172832306424cc423e88fe85cb19c434890e51032198c36d884508fa4c4c83b42c583f2))) (q (q (ReplayFast.packedGroup 6 0x2d869878a3b0fe52d7e50c81f715f92ba62e68225112e363a258c00f156e12c44bf4abf95d225424cac1f7132a2afa148c29109a613744e24995984e4d1a4aec5b712ba26525aec5bf1216331452a484b909627b44ed847313a12d5e4f889db1d2a2742074c0e907fd2c3e89585ef048d25764f388f509a6279c4fc88f513b6267c7a489ae89632c3c583431792d22574497897d123625fc928839f0cf212c206dc90f054a2ba406d8b5705862c3c6318d57062d2d5e53e8a9715462adc1ad847519092c3e5e28ae317b5036e5818a6d15da2c1c109839f011e39d406d8d9a921f2c3c4ca45af921e39cc2d789528e671e643994b0f940e296c50c890b15c6293257ccd371b492ba65b58a8b16fa274456b8ae382de3582258c54b096128561b08b748f73071450a901e8ebb19f420585470eb9060669381810f710046008857895bf26045848ab923122f1a0ddc29d037525de26f897c913b25dc44e48658cca219218bc31716052b565d28b7d0cd22f32566cb0312fa2f048c48ab2943f2f5457e8ab122de29622adca1f17a911365668df5174e2a5c5208c6315c10c5e4be8ba517820c5c52d436f8cb6156c1b7844c81ef3b5c31980f695a70fc40044ad1946e023c4a845f595162dac5af8b7d16f62b5c566925105861dcc2fa4acd95162e0451b8c6315ad2afe2b291170a8a2f6a55ac245133916ce2ec85b2955f0c8c18d892e8b8b170c2e2855b0751247e07c8034921f243c802891e94670d9c0914011904e00420ddc1bb0562130a08dc11b025a00d44138a3295531dd43cd4a0b8c7e252a47cc8f909ba282a552c6630f0e41143ed863f231e42fa542c66d0ce22a1250ac05514292a5626d8ace95230b0c33b86650d6a43248d0877309de102470a90a0950f35e40078bd516f62f4c5588a590bc2136c33d832122e129865a785e1169525c6332930280d325c45eb866500d125c6034866512e22bf452c8d651085295e18d87ad0d6a1de43b98df680d3283452b8a870f5a1e1c35a877910761f6c3b988c314c22ae4584806921492a264668f9b0bba3e82543cbdd221a296a52bca5714b129ae18d8b068b2733bc2c94a6587e231fa52bd10d17ad28361908a0c949f38d42e245bd806616f2519c12d1e8124c65278a331261293e7938d3d07163caa51dc369189528ce1c883831a7d28961948ee8943f2bf411c8a58871b376c1c68f29070e3c9a1c6c383071a3cba50ac1c5013602bc7cb4a0d863628624fec65321c127a635691f6939b18fc8b845bd8ab6251a126c5bd0499272e2ed8b829357235c23b8e9c933b4c3413a497786ba0d6c5bd46458c8a2dac269895092e32f5c4618bd292df4c7c43b48bd87e222f24b5c7f30b9a382c14b4965893a112435f86a492bf130c26486c11bd2398c1d542738e0e179c950402399124a0c011827292ab3cec6a183891e61252e3328dd0928f172c64085c09263350c1c28f308b1b0e942c6492b99da130a494c3a318b924862e8857884e709cc13d85cf1d41245e2f182e104f6012c7e54907824e08041038f7c92070d84587470b8e1607ea465cc0f119516de6e385b7125d24062b885a690d7352465386c110d523fe7db82090cba458a47ecde705bd23ae192852d811e098a1c7c52d1a310e064758381070a0e3c79748eb9e5234f41c48f2691971aac2aa841c895f07743aa441d895e107401a410f81da043a0c0c38f07123b3a035c18100d523061f783f113d522de45b836b26362f8c09584f11d6a112245fc4f5136d22f65a883f3167922de275836a8633179c18c87ce9163179c64e489b930e270447484df064a33ea1c0cd3f07023502398c73101160d3432b48558dd2215244bc2930bd63db2445d1071665214e4298d169113346c45f46579c06195a427c507109d10de4458436910f0eec6d9487b8f9e3db42d348559e0e3d9c69a48539cfe0e24741484f81fe3c6a41bc5c30b8a022c383480b93d2323c4e543718ae20dc212cce431b32096473748059d7a3aec1c28d2086e348fc1b847e7863e225a3efcf011b660eec78c4005807600e400247b99a460e04692473180b2016c170452d8a5a354238acb9f09f62eea302c5db0c0917b65fe85ed247234ca374c6e91a660e1c69846e98716222236dcd391e320e247854241971a090232bc12305b510de21b8efe8c8b1374267896884832e5c27d82408bdb221c1c08d2e8b63031486c4585900a182a263c67d143d117e22f8b23162a11cc59c445f88be341423a8b9488bf33c45b8444582ba0b6a21bcd35070a3c1a21ac6670f161f741af85610c8a38aa214c4db24bd103e7548eed1dea16c42c58ef6878b135c26884df12bd0bb626f88fc858b137c2688900852323b426788ea81e70a445b184d31291024e20a8f95069a131a00bd0cf10ce387a007c00f002e011c28e8916808f07340078017008e2ad455483f301262a548068a8709022672049c3f308f62672023c00f002e2aa4023900d150e1a343ef8025155d011e00b800f152a29e4554866f08f61a3c0238820802f03cc0078017012607347bd40f3801e03cc33588f72089024e0498017001e07341e28ddd19f602a626f84d11221024e0078017012602a47bd80f3839a005a054c4cb0d66198c24d8ddd024a113c1ab85ed1fba47043ed8f60812702a400b800f19f6024c19181cd1229) (ReplayFast.packedGroup 6 0x44642d6868d0652197c32990fb0c0209442af82e1030a13b409a81571bca3a347308f31119a075c144804307b616040ff87330bc904d627784b30269079e2ea86110c4a32ec824827a830b02fc170802302c20b1c335868f10321ec42ea915b0cba05c40078a3b0cbe194c2fb83b1030a0dfc265823702ce079c23284ef265a04d609a85d71975079e19483570b5e3024463416185b20a3c05f802305be0b648ad868d0d56153c3f981e7087a10ec02c8ff30ca232ec166814b02c2175c13992b308d90a3e182800e83e3267439480b1049d079e3f980590baa456c55a8a32804702fc8ad802302e219742a885530eba0b7a011c0bf059a003c60a854f051e225c35585d522b609442af8329052e0f0c0f880590226197c32982c905a6382c48b85990be6008c6968e7b1dde395c37481e687870a5c05f9163051e003c44b81f10ca637ea0f8c6ab022601648b1915b03e21d7470588270b1232ea14bd329017e458c00788971f6e194c7cc828f817e458c34685a8825b0a3c15e40bf8d1a04b4630811d01ee0b7c00780bf05da197c32c86530fe630542e68025052e16a41d184e501b617c48ea43a38d86073436a42ed8cba15442a98858825b0b3409642bf8da64c9210dc2b505de086c831415fa36e32aa09dc6130a1632ea096c0f70d1a004207bd30f001d004600880f7025a132c2df903f1032208c4c8876d0f0213bc1ea8f7b21e60b1409d88f881ef04b426581871e2901a62e588b0802301a40af82bf01ee0042138c4e1098503de19480630b6e35e435a877305820dac44e80f71dd209c45bb82d31bc62d7c189818b0a7e36d215fc15f00d20044160865f057e1dbc6ee8ee4857f496c2db81251b4a0afc3328ab115fa10ac3e342bf8d6a4324542877309de0f2c1e18312844b0afc6b9415f80d2057c00883290cba018c11285d10af23c341d1911924b616dc35a880922e21dcc3db82ed089a2982176c65d0ba215e416482c105d90e8e3338ad118150c5e0478a3685db16dc35a91710ee6175c7b680db046e073c1888a8484e3276c4e889c108ea1f2a112c3290b6e08920afc0110cba197c51d85790d8222a2034c01100d2057c32f82c1001e0ca42df82cb059240fc67d8819102e208c6ff8f151ef6344c76887d90ec61e042c68ff7066a43cc3ae822b05da159c2188dc482bf004432f81250b7e36943358691208a205c48993110b920f12034c01102be0b2c164865d0ca6196432f800f0fe630542e68897052e3e6400785cd1142003c46689910bae13bc7b680db161e0e8c05880c102fe130c35f84e100d1057e5b0800e8243172488d40119c26004416f8edd024209c4194836b113a3ba40b0815f06d624c419d42718652018c2db9119044b0adc33e8c7b1f69048676e82df002215f433581210b7e003c2d6812d09963c547bd8ed10d2223344c88819104613bc1ee876d0f0211ac19a90f303aa0ab447c875525c504b62df8cfa81ef0dac44e8e5e81b73db465d8247018a4752034c3ff0e310046345801105be03dc06d80690b7e2a1c205800f09c2018c292827080d30b7c345801101ee036c034812d044909c64fa89af1522267a112c1cf00c616fc6bc8224825b16fc33581cf1bfe4112034c5bf00d1036e345801105be03dc194812d001e036c2f78121175904b6345801105be1ab42a7843d0fe503de356812d1d261c1c07b42258cf22d741528ad480d308940318068844b35e4335869110322a243d640db856e09c433e87c51d99004600882df0d163b7406d8121044a003c54384b10be9089635587070849036e16f85a305b20ca42df81611da23d0c0348aa51621004616f868b0b7e0494008800f0b6619144ae8abf0ba217bc487866725b2089406d831680231aac00844b19d2e25742a584b0904b0a9475244258cc210944558633128d19f66bd8824802317342a780108a4b35e43c587dd132a296c33e8a36871f0a9429241a5871e184c0d2421b816e086c3ae4bad9956108a5cec6bf06a912a605580b7057a12a25ccc4df12952e5e9878d490fe526ae4d58aae972312447204b77921607dc4bd4b578646331256acd791f692a2e2aa8598943f2eec1cf8bd490970c8412f923721e51d7608981210069102e007875d1b7e35e450f8a0d081620243cd8a8b0f6e1d8c9458ad48ebb36fc425875d135d02fe16480be8ebb267c4f889db13a227e416183610eb92b7e52b81f311912b3618d902a9553199c886491b9236460a542caaf125e331457b491b950a4112146c2090b520a3246ec31b0646239a418c22b05d11f2e4ed8b9913a11f1e4bd8ab1177605bc815476f89be13444b4467990962d5a239c1f71295102e5708b0715fa2bdc56b840b08e641322a5c54b14da246c551816f23324c222a5c5470cce19e455787cb0586152c3e3876f15991f2e1b0854716062b8457682131eea413441887d708a635f22a5c6670a961f2c3b2928a8b67003c0318679155e2afc74b866711ba12c45bb854b15522a5c536891b157216cc5514aa9955e2aa41618ade96ef2abc5bb4adf955e084c2a58c750f8e17643b78ade95532aa458148dd801e27e44fa899f11ba26ba554cb09155248425c6c22518364bba545ca8b0cfa2aca5bcc23720092dde5f28acc8cfb0d849814657802a0b6410086568cf319f454b8679156519f633d867d1749)) (q (ReplayFast.packedGroup 6 0x292c15289e4824713bc13840938ba205f46a98093075e0ea46118c15018a02cc1f381ff23f218ba049c5d102fa024c31785b90aea484c02d8d5307ce0eac2f383730d9e022c23384bf0c321054437820507423524091868b08c6338a30cc5d11aa605f4049862f0b7217442ba921300b60db225fc5d102fa024c31785b90aea022c6a987b488cf05f4049862f0ba2354c2dc857508ce022c3da446783de05f404983730d7e1b3c012862f0ba2354c1f383ab0bce1ab42dc8575242612fc081868b208e2174248846682bf082c1018034800b001403940938ba2354c0af912d0d5a024c25c85f91eda0eac1048d5e88c32c9c59e8acb060713d44cd415f8ba2022c16e857b06060da40af43038ba20b746a9865d11fa15ea049c5d1060615d404983038ba2354c32d854f226e2e744af4093812618642e8921f208d024e2e89213225a3db4049904683df05f42e886d30c560f9c2dc9213057e47520bec08b0ba20f7c230854f184630540f791d5069a0c0c36983fb265e4ce44378e3502fa3522181c3df0605079640e88e8820719840f281031c4111866f48ff91eb107be6118c1500b6022c1a6854f0e561ee491784bb03de11841d047b98da64ce464541ef87be308c8ea85d10a9e4cbc7f58c230ba2153c99786ab265a1ee4611808b0a9e17442e181ef14651cae611932d0d561cac3dcc61723151cae0608c150a9e17442e18651841244aa026c5d1009a15e481780e10c610136395804d0c61183e032808307a642d2234c5db1e89111e42b84688007000c11ecc61001d01a62758feb249a368420c87b88007000c25880690aaa1a1c355860e80d31a1c2aa8bf50bce105403485550d560cf40948e6a80070c642af85551122179c3e78293047a2fd40b3812b09d60d0495d8207000508f627585990ca22c6c2238be31881036e11e80da912f2f04551821313cd21de38385c08e1b191c38648718cca135c2d988650d6a20ec32387730e1b102c38648598a7e301a425d32b100d0efe33287d90eae1eb48d283bf04c5212618d878a908f05bc61746a78d021a9a040c0cd0101210636785a4904b422c839845907b24d0429e42bd81820af23b8cd750ee10af605782bc902334fc1c38d408f970a9442547c789d636aa3d8cdeb1f8d1e5e0588c1682e33edc104865d02e10b9e156906c842b031c17381b504291d2e1f783f114a517f61f185fc8e674614044887110ee20944b788e08287403c02b820502861d4a392c59d0d4511be4e889f508de27e238cc9410dd228aa18bc951146e0c5c152873f181630ec60346e9854a1cfa344c209186519e66c08afc8c8b403c2358c3284f309e4426827a859f17543f98dba8287196c32a85510d120b3c0a180348c1b17542a982030af116ee32d8d011a6d10f6667843c849b139c24d8f0f1a6e0d9c223423d847a16ec1268f788beb44ac7b645f3a2be477a22ec45d108107f60ef81fc8be313cc59544b383be12ca2f4c32311e916ce3328b548b5f1a1c3e787392395045e08b8201084511ae34186cf1c521a940a682c708d6316a2d1c74b0569163626b8bcc8b13135c26d8a3087ab0d841ea454b917a2f441f78b508a4b1ab4517451b848a021a00cc6ab003104a604a8128898b1aac2e7835318d112ce6b391550c6112c63558353112111ae81a830086df414c67782fc8007174c1b783490c220cf42e08bff0005113606080c30bfd10f619682148867458479c408789ca39140434135826a18c2218c55f002207cc81f88190fb2159c1ae87a2884b40b44a642d3a14a33043eb40118086004421282d31db233ea212c04300223f0a169c011008633ec6898ddd1ead075e5bc87ce81e33e4c3b180f080a301446dd412196521a52054c08f236900461668011008623dc191831b0ce21acc00786ab11ba16fc2e7903f1032207c41087d90f421e5c3e980a911ae04844929327125a075c3d1412185a64cda054c811266d004667d84df09ae048405486710d222064411876d0f02132c00786ab066a43cc15680110b9e1b0c6fb89250da624b2008c68d108e0042054c68d122602a4424903f1046243400887810bee43f41568918884304945c8440b846e3e0a090ccfb1e2a137c26888e511da19c409088e687ab0d7458943cb8a8a2e620fcc10903f1024e271809285f3007c17c43c78412385a1e1c20908650c7e309872483270c7c0c94395894e3642043c08708d50dfe33a851a83e3136c1ad81f0864f282c82242d39ae2135c242860d07de0d7493484f309ea0f04659839485930d842b34087810e022c262429789b626c2147c4db090633ca0c1ce0b0841050e0a1818283e3468c90485d71e6d014602881f084e736f476a422b8c4a487a0ffc54f0b9a171c2f48f6c825313ac00e81290389079e26b904a83af0fc43468ee3054209ec13a808d0bc60a4c1e391d91a2906162ea827a82d70d3465d41619cae39ec1158eb8826b07240e88326817f37ac800404782d606cc0a2404380463184011868d017e456c176802523fe385c2d48653008e225c7cc4023817e456c0b0865f0ca6197416381711476008c007868d08e240fc46689911046175c27787811976119482489ab12d9008e0b082c7017e456c32e81711476008c00780430876235465d4043817e058432c802322b619748b1817114760b1c00781e723e2) (q (ReplayFast.packedGroup 6 0x35bc4238bc09023109c5a5881512fa20442e985f7178222145e988890c2a184c32a8f13015e035c8348b0302de38ec71e83891a0d22261048c28910b20544be84dd084e199440a897d064620442eb88b9139a3afa423ccd1108d205601285a7195a1c3a408c6d30ba6165e0da862d0b2e19562d380251e261ca46378170836b2c0c36985d3054217dc5e081b501860fe46a3862b0caa1c3c3d9897c8cab1b4c32a806f009a169a0dac6d30ba620444be84e9036a0b52408cb03054217dc3d98bc0836b237c0da8c708f6743f43bc876d063605bc61b863d26251cb6333828d16f9162e33b85428a831ecc6ca43718ae20daa0c9c5d70da615041b881930e5a408c274858b1276496448e458b86460cdc3bb8f931ada44e453b419386e24b6c369854109d2175c4a08193102a29f20c9c6d325b60dc42a084e9128213845998305201e04240c98aca86e31b4c6fc83710b16058e6aa815902c60b821b8c6d30a821b041b8881101be31640b191ec9023056c3dcc2c7065211064aa87b91021056e16c815b05bd0dc63698df91aaa0824106844106e206922c5c36b03490a6e2c5829b2291215e37c8c988ee31dc46f6481381860ffc38792828feb0f84539466d8cda381a3dcc39307163cba39bc4a30a0d1cae0108725065201ba392cfc9207a07ea377d3151ed91ade35992628d4f125c3534693824a0dcc4b2465b8da23e3a325cc151846016c2e682050b2a232a078c0f116a2192c49f8693064228a41d7865a8d2703c45a8903f0d6e208c3c089bf01e22d441d7869314511ade0788b510c9624fc32dcc610f45192e078851d16a1058627d812c81e3196c59d80f11686058409690a9107616cc18d8ac882c3058435b893f201a03c45a1864b06d60c2c512416182c21ade32d8b3b09b203c43fa8b428b470c2c24b8f110d6e46ec17a82c70b462214409465b893e1b44078830b1fe21a9431fc67f0b490e5624c839481e303c4341830b0cb61b8c24b8f73137e2d2431f86730d96210c3c090f30d1228a232dc0f11cda2cec096865b0e6e2c5a32dc0f108c70c2c6d7416198c224fa078c30b14f62b24161832908c604b40b087771f2603c48548ef1093e2cea0b0c9bf06522b2418590fd14de0a840b04463937e0ca453d830b0d02125c7b98463169118fe27786d1167613d4279812d16621a0424b841b08c916e633f872482c328a410485d524ca2e340b0458f8cee361c17444699ed642a21d7c20900850b4e1d785d705a623345a542d3875e175c16988cd16890b4e09686750a8a16e47d382d3169d0ebe2d383af060a3c921d7c12d0cea298434888190fb20ebc59f8619168d0ebe096867514c21a4440c87d9111217844de8b41184e289c95b8991167213ec2fb8b2e825b04b4590834708d20ca42c785d7074217841d78b22874326cc0968b2108d20ca491e8b25074219122c7c9b3025a2c842348329247a2c941d088cd0c8a2c9a169c5e105a511a6234812d068e0e8477a85a7098b19142d24469874226cc0968b2114e2118e1098b8d1cf50d1e1d089b3025a2c841a38689171a29c410983291cf50d1e4d9812d1642287419082a5068e29c46128abc868f26cc0968b21247a43cc592877b20fa43941a343a1860a04b44d98b2114e20c2c5938d1f15790d1e7138b26825b04b41a38a70825b2af418d8463164a04b42eb8d6d10861e0487489b2868f26cc1d0834708c62c9458f812d0bae0ab430387fd0ff61f647c986c90c7e22d42b143a1868e118c1d08b2488c704b42eb834f119a2c9a1a7c67f0b3e21421a3c12d0bae227c231868713660d1c50e82a5069e2c9c02181f31d5e440c59282110b36479a1a7c2c70d0e1534714859d060e0adc6198c790e4a081410690cd0d7a108c2b9834f2375118e1a38a1d14e204b42eb86ee868f0824975859d00862c9a096c9b3068e29c40968a1d06420a94231867f08d22c8c2c78851164a452c8fe90f288d30d1c0968a1d064226cc15284631a3a2c7c33281f721e61f2c7da87790efa08dc3ab86ed0f9e46d459283bd1f0d118e53886eb164d0d1e4d9868708c6131459383af008619ac2348a8b03e6166c108834716491316163868708c61aac2aa86611366227c1838e2908ce287417382b71a3a2c7c0fb8e4d098a083c63b80571f3a014c6e989331b3e2af40c892f6898b1aac10e4467860e15543558687201e0cf426282f500ae247a231c9b31646119c2318e290b3a2c9458f85db116a1ffa231c9b3164e118c50e866b2632399c592859b163d119e5918467164e40fc40c87d908d22c7c30cd16d0b7307cc16644698d0e26cc2a692eb0086164450e81f304223d4a233c3071c522c942ed8f24825b29c42338b23001e2c9c33f858f10a226cc59282ad0bb611a4773903d0259163e59189b30b3e2c9415685db097f40cc8a544678aaa4bf41498dc9164e118e81f88190eda118c538800f25fa08dc7c28abc88c71a3481f88190fb20b340f98209163e0ebc8b68b22875f0e8459289b3164e2c7c1d785a7207e208c3c08819157a0c6c87e82a116320ec42d98b1c875f1aac81f88190fb2207c3a383af143a174c44f8c6906a623ea1d7d2f103ee309c5918b210d0e2a2c10892c487432c9c4d986010f4616ac81f881f0dda488c2eb85dd0bb62c8459185550d0e163a1b9c65f202909c61c4800482fb) (ReplayFast.packedGroup 6 0x3a0424385191d0e03ac71881471802382212ed3070911096e7e48d1683c30e2c0dd41d58716115c0ddd305193106360a98e0881670d34219403989aa02ac0598039016235dc73880df1a2e13bc17680e71d0631441da83bd07763a0473e834d20ae03ac2d68e3103763a2c1e882830c06326437a87990bca19cc864825d031a1fe20ddc03901ce3a0c1da8e81077639f495684bb265a06ec73d40e5877639f206cc45702923822040c5711a1d00e606c8e7f015e02c405980e71d063a1c63e8d9901be345c01c80e51ce20bb40ea8e8107e60eec0408e7d1d160d348ea8283075607843af9277183a343a0f0ce83077639f4738825104b6095c0478e431cde016c0f0887d010e15c495a862f11e507560738e83015e02c40598c7d0a0503667438e7f01b236640ea844d1d010756167808181ca39c406f8d1701ce3a0c1e782ed01660eec1cf8e7d1cde0d341d585ad0102215c3a7408184ae09fc1a68065047e432c0ea8e431c4213dc04081ad035e38c407e8e0889ef1be460e84f68a0b051c704439f877621841a68e7c859f3a2c1cf80e71d060bb43a087a90df2037c1674503876a366227bd2771919135606c8d98889b039c1da8e8288670ed4740439f81ca39c2198c3311cf50bb607380df10a50b9643e8e6e859f326468b4079897a01e213cc2ed0d3d082e332879a83870adc0d3c30b1d71060e367919e822f3a4461340619f7a045c6df8061054a40fc411878121fa135208bc0611f7a0a9487586ad09961acc0c181f303ee3eac17a8f691f123c5c19a87790efa1db43768117182a16748ef85dd1e71060e0308fbd054a060c17284d50e2e1b9c3be90fc830701847de82a504a237fc26586b318c23e2419a87cb0ef208dc3ab876d04c6023426a8c25238a3ce40b687cf034e0adc19481199c9e0b5c75c411780c20b9463184d4812b19ec2ee8f6280c302540308dbf0d66328c7c4406180c2162204acc611bfd0186875839f1f7a3c5c0308fab0baa045c7c480950c4633ac79c4095822e3e240308fab06aa1ab42658dff23e2220c7de8f170232082c04a8021104e060c34b869903863bd2105cdff0d661134722411980c23eac35684cb23e204641fe820a812b02541b6420b8cba0824105411780c23eac2658dff11060b1c08b420b8baa15d434e869b2132215204ac5d5012a082c13c41178d060d542ea811702f60b3c5d6809504f10d56877860c859f080c1058bac822f1a0c08b820309ee108c2a78354822f1a0c2ea86ad022e30fc65f4117803e02546e782ce80c33c5c03084cb110637fc17a811703e610ca26ac4d71529045e34182f523760b1c02b811680c33ef478b86b31f120184226c4ef250901867c48dff1e2e3ef41dc8f390cee11340f984d5107e1bb403082e50bb6488a030c27b109a018226acf171bfe41ac36482e50bae09ec42692fc889b3e246ff8fbd07723ce433f86770996220c86282e50b9e00642aa844d107e1b242eb92fd0b820a4c1d293670d3a241a226c7dd0ace135c1ae8902877319dc3f2427b8b9e09ec4c780950a350e7e2c48dff0996413c146c659211909b61368a6e84c308248b141b589d604ac6d5407780ee2c0a0a0c39f1afd01de4fa81b503e601dc4be814114b607dc5e98a1316fa00943338bdd09b644320a0c1b503e627d418d826117a619941468779107643f487482a117ba48742e9814122b22f342c690a914ae2e9415a8ab2851b09845e9866513ea0c6c3ec876d0f5a16340a08bdd055a43a43be87770dda3e4c30586070f8a173c38683b90ac1098603b897d078e00942d44077831225dc8f9877900ee296c226828d1ad22f4a03bd1f30eee3e4c3bc8757031225dc0da89f5063607dc152808f17a644c41308637046e08e4364807717b511368f987771f2606d40f9844d09de0b3464141b593ea0c6c0da897d09aa296c53782a50ef21d5c29644d5836a25f418d88df09aa174c0a08bcd23e611a43bc8777174a1db47c985631782113427785030a0a320c3658c710c860c4411b81a104e911360a08bcd0aca05b418d91f30ef2158c5e0886f089915968f987790eda30dc31e8b568ac713cc0b7864889ab06d44be89f506362f748748779051a2f4c4bb8d68851b0c6c4fa8bdd21d21de4146844da5922df20dac9f5063606d4226814117ba0ab426a872d051a49cc5be44d5863627d40da844d02822f7487487771f261de43b687d917a645b42b18bdb0b9e1c32226c1b513ea0c6c5e6844d17ba43a43bc84d50b662f4a26ac5a9078d11360128bd3036a174c18d88df089a2f6c2a384d516fa04ac3e383570b1a219226acbd306362322226cbd30cca2f3418d844d16fa135435a87870f5a1dcc3ed883b0e1a22e42b2444d97a62f340da831b11be04ac3e3835710e106d64fa8a5b14de0a943bc87770fb21d5c3b68f930e2e2f6c0da85cb0e1a00942b18bd2836b296c4fa82a514de1de43ab871717b61aac3bb8f930636237c5ee82b70fde08dc131808d036a153c7b68bf90bae2e2c7b18d6d19c2228c3a98ab2836b27d45378779054a0c6c1df8bd282831b4c2e9859710221da43878b030ba6204414e81b516fa25f426e85f706522f9c1968bc10f6611340b782a1246a3c0c5d28245028106d640885d30da6139c6b78be70ed206d432a862c90231b4c40a897d10222df42738b030bee))))) (q (q (q (ReplayFast.packedGroup 6 0x31c74384bd1a2e3a1473f838b07ca01f46e580e50312063c0c890131fca044470440419d0a01f473f80411cfa0564741838701f9010673f8e85029e38241c183bb1cfe01f46e5842f008231440768457038e095c8ee80a7021d095e21787890f1a41743df8bbd090e135c0c7851e838f434c7f48c7281fb39fc742807d1b963a0c07281890316063c0c88e31029e3824088885d1d0e146407e41118a2603f474384bd0a1200c48f440fd88ae20943de8cfb0915031e68b80cb00e33a14740807d1b96345c01d80711d060e4c28c83cf00e6420c37a907301fa031c12b40fda0e63a041f38e7f1d16114c2ee837c818f3a140388e830a32345c1c983cf00fa372c01d80730dea422c8698e090df61efc045805f007247547f581b3018e09f41878e3101fa0dac8778e211cfe010c229848a80e300e41ef83ff1d0a01f46e58d170076071c03886f520e6044412bc2571cf904461ef807d069a142c7fc8feb04b6044490d932f0a9e0daa12dc0390821071e1ef8d1700fa00e412d850b1fd6071c208425b9d0a01f46e5803b1cfa0e4403986f520e6095e6398e7e838f0d34088921b265e0dac2b68e5c835b4c1403941119a2e044472180390c02189c3098e711a1e3a2c068828325461bf43b090bb055e36641289152822300e4629857102220fe4369861d035a1b0a088c57100b601f41b5931b17c634dc4918110835b0ffc273836a833f2fc471840e59d12067c738825b1a2e03940d6805b0ae2214c3fc825104ae0b920cfc25b038e09440cf82bb1cf5096e07281ad00721cf20d6c25b033e06b40e3cd1700fa372c0e380ed1c123a0c3fc839304b3054c74241c79d0601f46e58041038e3a14134825b1a2e444c64c41ad84a2023401c81ad0572096212dc25b01c909a61c38e7e838f059468b8e83019e01f46e58041011a39fc889827081cb0394741419f9d0603940e38e83019e01f46e58041011a39fc1da8e8101160d34134932d01d612ec9568e310892128c0cf8d17012209c2134ce831cfe0f3474283870c023a1c28c908307ee345c3d38825029e38220e3ce8301ca071c12dc03918b1071e3008e83019e345c1dd8e7d10a6326437a86ff076a1eac740808b002639fc1e683f70a26071c7438105255a38c42518090838f20940c641ad9a2e390c7388d0f0e05013e01c8c6f01160d3448391528027004c0cb8e828027004c68b8491033d004e228834d1cfe013c067807d1b96010403983cd0dea41cc1bb8013031a0e9c7f38c010a7a38c40758e86833f0d340cf404f869a0fb473f838710a63a140279224833f013c1b6409180fa372c0c580ef0dea1bdc1998701012205d20cbc3df0d5d024603e8dcb031600e40d68e871cf60f946c98cdb0121057601c8f651da505661a6804f10bd051e251850a81b301f46e580ef07b2114c27f84a30a1639f4059cc73238e2ef204bc1651a2d01f628280b31cfa065c742803900fa0e440a3407d816639f403e809701b23a1c297815d1d0503666268e31032e3a141348fe70df60e7c03e819e8167065c742807d012e39fc0598e831912366406c8e8102b2345c0f08453086503660598e831cfe065c742902f1a2e0e2c0598e83205e345c1a6807d1912366473f8c990df61efc06c84271bcd03660cb8e85012e144c948850481670364059419f9932096a06cc07d007203641a68e8118de140a06cc4271cfe071c06c8d17032e3a141c3819f04fe366206cce7f032e3a141c380d90259071e2138e7f032e3a141c380970a26114424387bd20e6417c7408dcd0a0247a20cfc03900fa1ca20cbc19f1d06065c73e8443032e39f4059c07d007231bc6f380b31b31067e29d8096832f057403ec07d033e3662048ce6f012239c203ec3bd059e39f40c48097032e071c7188505035601f4297853b1d0e3a14134871b20f24abc25184ab0a163a0203ecd170196017c03e8e8308aa0cc41e68e7e88ab345c37a885319310cc60d5908b0faa1d4413e82e306610ef616783bd1cf9113674582831ce10b3e04b82cf1d0a0eec29d8e82859f141416784571cfd0b3e04b82cf0f1a113473f42cf9fce3004167444da12631cc74184338a5e3a1a1e8c3e1245904de839908b06ee004c09b439f82b2345a12dcd9900721ca20aec03907761ca46cc409782ba025a088c5ab1d11025e742809704b639f41cf8d170722044419d8125012e3a1415a8b0a82230f44092825b012e0e7c73e8e851a2e0e445858061007231448f782b5022239ec88690f701e239c477c82a5123627021e8c25b1cfa3a141cf8d17072204748f79330812f096c73e809707a210cc74183b31d020f9494743d1812e096c73e803908a23c443678fcf1d060e7c68b8e510dea0bb68398caf1cfd0b3e0cb8e30812f1a3401c8e87059e3c4434086cf012e051e6c68d16812f3a1c74280970a320ff474140979d0a114412d8e7d0722122c0a387bd1c12025c84582ec859f3a1412d8e7d02b2051c68b8e0907221154096425b8072016473f83d102ba3a141678e8708a6096a167c15d07a23a1473f84331d060e1c167812c88670f8494743d182ba0f42040c5a90b4e189c04043d188a23a141de8d171cfe04946f3834d1d0207844d48d98877b016401c8fc884b704b41c5825a873f00e46c642ed980230f4718427f84fe0b3e22b850484ff0e9c0f08fe70f7e) (ReplayFast.packedGroup 6 0x26ea03fc54f0cbe194c165896a80fb19947f088091d7e07cc3db919080f3301c7128c4280e711748544071a61e2344399405d8d06451a01dcc2d0b0208643c740318d9e3c42017c031005e0c1c3228b73007628c40178031060e1a240388b6c80a72e34000402f80ba2dcc018834f16de01cc5b6803b1462014c0174073807628c4104805d16e600c434f864f0b42214202eca81006200ec518807116da1754104926500b901c603089c7055a199497b8ace80bf0c2c16c405d96de4b4410b405380622a0460d92d106160002018cb750062018467d403b80c200ec5b686651f3e271a01dd23300762a0456783210cee3d8c37985d7046e08e47b68b70809f01847da403b80762b3a024c8731f4500ee1908061007633ec5ba403b80762dcc154825100c20c1c15b8c77126900ee01d89c70642018483e8e2916da2dbc023c54508e500ee5ba826d138d00e62ed86751ec500be0308acf063600bc5b98ea7041500be4e3802f16ea0b345408d1f159d00c618d8ace805f0bd454085d30cca018452b8ace800f0c841528f62800b1d7416d40018002053c0008e7f1a2e00141c58258800b01f46e5803b005e062400380051d0239fc1a181bb0146366482e8199033d00be00380011cfe0014740807d1b9600bc741814f1a2e214c01d80d3035900be0038001000a3a0473f807d1b9600e40a78d1702a63a140f0838b1b32417c644878d1cfa1efc21784891bfa0042003c001036639fc22880311d0a114c7438049000e00bc02340499cfe00c474284531d0e00bc2978e83008f001474083b31cfa0ed46048d988063054c000402f8002054c024845100fa00bc00e804f008d00be22880010366013c0a2802f005200c47be404f80fa403a024c14f0001001e9178e82800301f46e58e0901da00147408e7f07a60004741804f1cfa0edc6cc80491a2e46c40038e87036e14bc1e88045181a1e343c88fe70dfe0174967404980fa372c07680051d020f4c02480d70e0a05940c48e311d0a06ac1c18457177a04dc388404f9c1200047418e7f0072014c6cc805f1a2e019474381af009e03340708e7080cb14bc7b2404f80be345c0b28e8508ae01f46e580ed000a3a041e98065010600e49678b01212a3a24070804f1ce2100466f83e31d15017e0028e8100be0754742405f819601f46e580ed000a3a041e98083007214ec1fe8f6502ba3a1c0d78b01009e3a22029ce0900023a0c0028e811cfe0f4c03e8dcb18a632240cc81a31c6206ac0298e71205e345c01d80d100be3a1429d83fd17d23a2202fc38b08ae01cc09b86f480a7322402a826f0c51000603e8dcb01da00147408e7f068601940418039076a0ecc6cc8e7d00aa30248a98705031238c40d5805301a6035468b8e7102ca099c1358e851cde390c22b800103b22fba029c1ab00fa372c0768e7f000a3a04029871b212a41e4307817504fa12ac74381b718fa0fa47458283050e39c41338e6e80a706ac1f6807d1b9603b40028e811cfe0f4c0328083259e14f422b8e871d0a06dc0b28d1710a600ec03983310de9013e31386130899010628785068027167c0c140058082065c7418e7f008206341e680410026014c0028e7d009e345c72886f521161be4069805f007214f4743852b020a0954718827d00fe06ac85a405380fa372c076818c809f05940204013800a39f402080130dea394404b401388a200141768e7c800f14f422c87230f223032002c04100fa372c0278d99002639fc0298e8301ca033c0c58e3102ca345c42980050dea054c7048825000e3a1a029c197008301046cc8071009200e404c80531d0e3a1473f807d1b9601e471880ef008236640c480b3009e39f2038c0531d0e01e471880411b323a141cd803918a6345c03880a701a23a0c73883df182239fc1c580910312068c06c862108050246229807d1b9632240088e7d085e0974639405387ca01f46e580791c6203bc0208d991d0a00e40488e7d00a6027404d88390312008468b8bbd0a520ea438880a109462fca029c07d1b96024473e804500f238c4077807f0082366401c8251018e00840248053226e345c72185ad00be095413e82431cde076411f874f0dba0cfc73f40c7812239f41f2807d1b9601e471880ef008236647428039013206245de87110666068c06390d5094605d405081ab0e2638240a78d16818f173c25d83e5011601f401c801904aa06dc29882431cf62fec2e188370b8a24ac66e8328812301040278d9880f3031c74384bd037a01e40c4906880f302447418e85018e3a1c1f284bd23aa39f403e8dcb00f238240768bbd0e2241cc8498e7e80f3031c03c8e86818f01046cc8199008236641cd80911d06035c053cd1701a601c2048c0411b3200e462983df0122062404c8bd900420eac2e78fbf19d1024605384b900fa3fac6298039008236640488e8707be3a141cd8dcb018e035c04c8bd9191237f468b8071004239f400880d1075610bc4a88e710b9e40648279144818f01040cc8d98814f01046cc81991f21024625e81bd01d600c47cb40419d0a022c03e8dcb0082345c0658e7f071632640538e31031614a404880e5028e39f2053c0411a2e3a1473f838b19321bec3df86f70f0a1bd4839839b018e3a1c03e8dcb097a029c28585df1cfa1144217833f23ba0dec244836507b619b2053c39b0082)) (q (ReplayFast.packedGroup 6 0x36c56080d50ad22bcc3d88ebd06ea125c56c40fd95e2269478e85a115ea17741568f1f18ae3b02075c03f005e2b0423a8ad9059a03aa06dc0a724ca2bc43f9857b15e6035601f802f0cce018405385a1134a2bd415685d91001031e02180a6807f035457b80c7007e31848848924807f036c57889a501aa00fa06dc0d515ee26940638a690ce21a3c40f8747014e0ebc0218a0f03e6479206ac0fd014e16842e8907d13ee036a063c0c715ee118c06a4105855a39e206ac0c715ee029c4d280d501b603f657a8ac1024a0c2c070c3fd15a5033e92a8af0818f11c4560847d15b2061c0538043019e081406340cfa01a104c08a813d019e194c20f40cf820e4cf423640c791263d7c74c40a795de19940538af7207e43940638c61124a0c8c9888786818f26940538af7207e206401f80c6814f26945778ac101fa0384067802f01d60d3c56c80a715e1033e06880ce81c32694070834f01a103f634180d315822bbc017806111263184492832301de2b6423a843481df0c1c37185a310821a9a075c9a501d62bbc0778af7092e0c2c353803101a21692077ca69005e19c479f845a81d726940758af7075e3cfc50781c1071d03ae4d280d5092e2bc4469923d15e903963b187d681c3036c06789a481b7036c5778af114d226945608d710fae0c2c3ba81eb15562b6206dc6cf15e229a42d085d10d422b0456c8375134a4be441640d79eea3a9c3eb40d181ae2bcc57a85db01aa2bbc57a82ad01ae2bcc2a387ff0c0e07cc3fe87d901a215841918357124a1c7c984802e81af29a406c8af5055a035c2eb860724da1fea06bc0d901ae173c2aa85c30526372206cc6cf0b3e172c2f38ca5267e18b206bc1c101aa034457740d58b3a03349758a0f056e0a941948eca807f29a457b8671007e2bbc1d78133141d00fe57b800f0aaa29a433884310d22233401f88230bae1e048798a0f25e60cba068ca6915ea0ab406886eb15ed034633f80d101a70c2c34940d195ea0ab4332804e819f2bd453483b915e103362e8880c819729a419480cb093a00bc56080cd15de0d7c1b58f2c819b032c24e802f092e2b645608061061616e435e862306ae3fd43d78f931ada175c68e40cb86163f4a063caef15822bc43ec8d70817f1a043678497200502ee005840081670ab497b40a789b62d346ac8d708147160c84f8f74813f4c4c40c409d8b42009204cc5e10eb246046b6404d86163c2a00fc01f0172144200fd2570d8a35aa005c00b0ba2166c04c85710da6013429b85350a4e064c318801f09d2139c27084cb013e028c0d88d5503e6082461d8d5f21aa0c142df800f00ee11bc04e83170afe3d3c1ad83931e51028e00585d1013215c4369804d0a6e14d429381930c62007c27481b109c208246af90d519ad028611c87ca809b02641048099013e00947128d550e1602ea005c5d10da6002c29d85350099002e2e886d3001614bc293804d8c6a18ac1a285f88017174405085d10da63efc026800b068a18b2050c6d3032618aa04fc5a1013e14ec1858ff0813f17442d0801f0da6386c31a8345013e17ec3588192813f14d47b4409981321a7c2d086d30137193c41a4099a232010c03b81c9003e1b4c04c85370a6a17440219119013502662e8809902ca059c18684fc81331b4c2e89119008601dc0e4801f0132026e6a3809d071a361422040998ba207240e6801f0a5e0264624801f008614bc88c807701360544182846d06521dc45d38e9b1c1d026e021801f223201dc04e81d10ba2026c7e48c590096410a04eca6124b22b2a04dc09b059a0ca204dcef11dd60e2c69640999bd23fe4048c5510af101362e886d30a6e0b5200fc04d041a007c369930f0ba204d42a785d10af215d40e7813a809b360c00f80990b42013404d85d10d5632f4369906511364cc404e86131eda024404f91590142010c0f9903f10321d5c05183470cea10e482240a3846e0a9412f40a180ee28ac4a0808f054a368c6d385811b2d027600f80990b42013404d85d10d5632f4369889b01220d1c33a9331013e18c42eb809d008628ac4a084df011e0a946039170813b02640f986d3003e174431885d70b4201343558cbd0136027c4668a2b1282023c1528c070e31026e02680990b421b4c00f906501360fec32a409b81320824369801f0ba218c42eb86ab0e1e02441a385a10086250456585f709be222a026c04d0a6a0ec2026c6d30692007c36985d109c201347b68cbb222a24c414a854f0ba219442bc404d89ce1384274801f034a0de4604804c8133007c2e886d30c6a0fec2a78573076213a427084e718de4454026c04d06d901666a2838b1e69013678985bc803f0264048854f0d561744369809b0c4e1854026809d003e00740108b9700b208948f885f71f6e4cb48ea82c7018616c40a284fd0f721dc41a3409d813618547b685d10d5602642a786d3225a15e41a6836d09ce47c405f409b813217442a785730d561b4c843932e8133153c2e885c7197618548968c148123174435580910412153c987875323a20ca40f78205044a0ec436985370269025e1178d2c81231254166854f0ba215e42ba86ab197a0244216813a8123153c36980910ba215e404b804300ee1aac65e81cf264e056c0ff85ef01b642643dc8b331596250453e8ae31381025e2d08492812331b483240839016) (q (ReplayFast.packedGroup 6 0x197c74f407381e2008c460852113d50136026807913f60c2c078802313d6273c23f832900e63bc424b89d8824f050c2a68752809b01344ec807913f6125c03c89fb05ea01344ec886d00ba06842ce85a2809b008c4f58c6111e60c8c19b90a30eed008e43681cd024e23cc01189fb0cc610c44f78043075e07cc102820d132609344e7804d0e7d008e01189ac81cf134471940078cee001a032c0e700c9051e2678c38828b00ac17c413b84420182080c31b0855008e01189e5039a23cc0b784d3061631ac91a89d8804707344798ddd139e13743338127064604044fd843113de008c1048993009a3ed2080c1cd11e637744e784dd0cce138435683230da2127c185901902021a94857856f03e619fc3c389ef1cb227ca093ce6d13f601e681f88230f0247cc4d6404982760c2c09d804903e6008403c80f101ba45844dd867f02a2034c32d89a101a30184447407980f204ec4d080d123a6101c03f40d18636008406e804903e605444d8854909b6232435a87ad10ca26f43b9883b0b961c3203fc6cf160a01ee1858340809301fc07880790276054402480d1137a01ec8f585d3130e0c848a8814680f703444de813b00fe03c403d8e0f028d034609d807f01e201e417a89970cee054435585cb252e47ac4db89b501a2150a03fc13b05ea265c0a8807f130e012409385cf14ae2682093c9970cee05444de85db22e2034618d89a080ff0544886804980f204ec26d84d7136226dc24c84f0804304ec18580790276012417a899710b6009c0a881270e5626840108987067217540308a568043012409d807905b2268417a885b024e1cac010803304f203444dd80f104a216d403f89bc809304ec03c81510412261c190814502b215bc2d080f100920adc63c929701de26da0acc079028a08244c383210276009c4d8815109b61ad43c0815900924cd20acc6cf13fa1a8a0a8c0790276199433380dd1362009e185802680f305444cb807905ea04ea0a8c8e902a226dc09d867702b226c40ad812d0d02123c20981e523ae2d5c277877b0c7a111a0adc8e902a222fc40e415991d205444db84d902a7199c41741518276127c3688079061604020a2c30b027501e60f988e9027601e43678145136e13640a89023132e079441788bf0cca04b446980dc82a323a44db84d9064604ec2388151025a22fc6ef881d0cca265c83e80dc82a3125c09d4145827605140a3c34f1375051600580dd06460f2a03cc8e9064607cc03c820901ba19940a289bd09be37520a2c32302761aac2e78cc5105226dc265901880f3261c474808f00920adc03c873e8277270409d851d11d104ee09d89bd138205140f9903f10321f648b680dd075e009402491cf01e1051609d89bd1382010c06e866b1d560d5c38f85488277270409d81f300860cec0a28987064204ec4e081f30cd60044163904519420a5a0a2c9c1027607cc0088663207e205c41190e51f261e044d0831b204e43f470284ef054209ec4da413b828a173c09d80dd138219ac81f8fa71032205c3b68f930e1a26820a2c9c10276037472389bb0aaa1aac4c383210f460b1c193868709b6134433089b1082a26d209dc9c1075e261c335889b01960094078413788f604b2068c59d0cfe034493286bd1069034606689970cee03c4068820900923dbc4c340d18cfe15342ce85d70bb616444de8c3519aa0342099c76d0815044659e8469159503be1f981e681bb2b0c18d811101de0d3c0998137065229d407785d30d9e0c6c4dc8b3f2516309410987650de21d9c150876d10861dec7c291391bee08dc2eb85e1183609dc318829f1682315406e87ed1026293a09bc0ef026b0c1c32241339372288c53787790ef61ddc3b687671f2604d40998a74826b03bc1618f852512318c11b8b3f0f9e2d02099c0ef0d9e39b43718b35215204b2077cac3063603bc088c43f168903be0888cd3022203bc0998ac281df044456188a7166a11a4077812c82232b0c18d833b026e044409a80610d8e20a209acb350e9a0e8407889c906050446561833b022203c40a2867f026a2cfa09bca75127204dc59f867f02762cd408881458da220d209dc31b103a2d5c2f8842b0d8d00e61568038826f03c409ad23d137104ce67f8e6d16890446078811114460aa487e877b21ca40fc5a282b71cda045619481a6822303c42d5831b02222d042ed89c90515044608884cb09ce1b1c05989b88223173c7eb40fda4fa2ab2075c6371ec503562cd831881a315542ce867f1eda1ce42c840cb8d22206440f87570dda1fbc4399140818f2f4498e8980809b09441908d0d0cf9012644680f0807f012457b803f00c2029c0218209038233ea024c0a700920134578907d0199013605380490b422b0430d8ad906ea0132024c0cb15e22bd40688a0f134a0a9c063803f005e199c03080a701d6070406a85f300922bca075c9a515ea283c15382b706163b12065caf5134a034450782a7014e167406582b706123b1206dc59d25d5034657a89a5055a031c560830b01a2393437083f11cb5034610480a6818f031c0f980a700862bdc067c30b2551031e0f98925064626940638af7007e00bc3338061014e036c2e882f515ea034406740db818e2bdc18580c715ee029c07585a101b503ae8d380a681b72bd44d282ad014e24940638af701d6499407e8af10646) (ReplayFast.packedGroup 6 0x7677d805b1b5a03244228803161a1a1c169400d858e0c1416c8305058e0b6c756801d0d0e016c00f80f118c2012464d80ab0412156400682ad1d89003600690c31a521f7a00ec01f016e0174182805b00920b1c0d0801d0156081c10482db05a6044c25487070b9e07f43d892b481570adc0c78ec4803f016c05581a1025a02dc02e83051d5a3c74585800b0da6072416985cb039e3c2c00f84531e4102ae7568305058e0b6c34380b700ba326c78e80ab0402082438e855911223c0407d877f043503ee08f889c815702dc1828f1d003a326c16382db0226015c756805d0d0e07cc02d8049058e02ac2d7824b017617442a6819f0ae61dfc0ec40bb969e28ac0508aca816f0c14163844481574ad461d82fc80b70c14055805b1b1610dc2f6830d186646fc05d814d0226049402b82c7016e02c40628ccf080a005c23581a1094102ee0a6812500ae02ec4688be70fea0cb40f1846b1f5212845fb81df01f502ee17d8c97229102ae8df805b1b1610dc2f68533061a02ac5f4812e815739b461980570226016c6c58437029a02ac18685ed0a72074c0f0856f0fe202ea0f0c5ab025d02ae6c5830d00b617b405580af07f6074c21e84b483a7362c02d85a9025d052e2d3800b0b5104be78090591e15016e16681e1060a074c09782c700b6297418691bf021204940a68c050d061a1c2d3814a83c3074c18282c70696074c182812f058e0c340f281e1104e1a0c16d82cd02120534480814b9e1634e41c5814a83cb0b1c343882703c107662b881d91a91078618282cd0f6a15c40ecc8d11de9075645d822283a70b1c18281d30d061a1c0ea8be7014a06cc16c8ead12021b6c1b580bb81760ffa0eac30503a61a1c34182c705b224041828ef483a7316c18282c7212e0c020d2c41d0a9a083a093c12705e905ae60d81a4800b19742ab800480a30adc8b98c5703a601440b591ee80a3034c10485d525520b841aa805083a7074c83782011c31074e103913c83a319943338a8281a7034c0929060838f2f8481d90d721de15da0c5c4f309f62a3a094c6cf0b4204a20bfc3611389053e154917e81c7005469b40df8426012e1858052803b037c7e48c5900963c046f0801d1e423c2c07181c7029e3872071c1651e3900767e4804b213600742f1817f2552038a0bfcde11b6606240c581b702fe38da071cf0b18b23c040e88f1903a6426c0ea80e31e39075623883830d5200444a041d387c23c640e8cc591e02178c44341c58b9a22920e0c667180506ce84d82f281f31a1c07c8353006906ae33286b483071b449914129a62e1a8a086c14d201d01366a384b305f9000e2af868d067607042af868d001e000c026843100b245f409486e506ae04342e79007007e1a4440c88230fb21db43c0856703e6060c6fb8aa683071a340078003009a10c427581d10031000e0d98431009a07145018a210ce20d74348810d103e2944376800314a61d2c30582ad030504a620c8415082e06ac094803483a3000c36a404d838a00bc1b080610abe01343d141c58382157c3d141c1890a36dc34a41bd86363e1475b90e90e7506ee18d803e83670c8421f41b189ae00fa0afd30f0baa057c55a803482ab12348bc8dcd09ce016475684070a6247c202cc125092206c423684131d5a06c40d9815500b106d62d58f3c80b3358c194833b0b4e01647a141b39d5a40348bc8f05029e215419d41b1836e45e47f58fed201a074a0d5c0330b9e157412281aa835f360c18641ad8c2e0ff20d5c5c31a96171a0d3c8f516ae27b20d2c293184209d20d1c6bb0e49050e30985fc82772e7c33c8bba826f16ac2d385e710f5047e09b809f813e19bc23b819f0cc6003c63086911032047c69d8948823f003c18281a3013e11dc0078c61023e25341918d0a813f003c163809f02762d6c81f8143103104ee04f813b001d068e2a3878319ed027e0078c61033e198c4ab903f0646027a0cfc1a3033e120c096419f8346067c08f894319f60c941d78a2c8347068c6728477033e06941d78424834b047c68541a38332002c0cf811f034611dc4a783af146a0c9468541a3802207cc005895b0016198c1d78023147e0b9c39f419f839a06661ac8137824a46fc007411f847a047c09b84df09a2254a09bc11f08fa211208fc11f1bba047c09b8d1300162dfa09dd03f10321f6430c413780223eb40f98cfc823f047c1e2806108e2218a08fc06108e21f241e2813b00c2132c23882732016047c204844f0332121409b41998cd60d5c755806108e2198c25386b31f622eaa09dc3c503320184238813b033e370402182030b76402a0cfcbaf00c211c42a38cf703e613c20cccfdb0a2a066401f876d033e11f407f419f970a2e5425283148333490c521416182c22cca0cbc2ad12f1064663b8fb4831f012415680f080770a2401d418d9cca34ca0c3c59d25d9060e154898c82eb0d8c0e2414b9c5e3c740a58e0082bb19fc377415ba2fa06d20acd0af0c7e196a06cce2901b1054626d927e812732ec194809282871f6426d836103f22f0a08bc2ad2359027608b90f280f30ab48e74073813a0f1a026c4831be1008e01189eb009a23cc0788073021204944e7847f09b20fac1ad901080e701e44fd830b004627ac02688f30646136407890150ca61a4c4e7866708fe01ca026c07913f60134095830b05b6)))) (q (q (ReplayFast.packedGroup 6 0x280a03cc213120a10fa006c00d001e23342eb809280eb12141f54057826a01d402b85a120b643d41858ef480eb015c2d086cf0ba218b481b80cd0c6a002c069831f229d015e367801d0136098400ec209000a007202ac3ef06fd00762d08057004a08ec2f7801d0c2218949158f1300aa31bc82480b10336093a00ec00b0b4201d4012823b0bde015c03c82b318de0cac6b784ed0c4e07a415085d5213215a40218dbb065232ec0e2843b096e0b7c329815708ca110400e407980ae16840128c091e2501d62ea800b0b3601e402b909900e901e68ac85eb044e3084915927080eb1684012800b008616842cd805700ea000407e8079000201dc109808114fa0fbc0c640798086002c2d08ee50b3603f42ea8049133e07b42f48edb09e6148c44b847f030a08ac4e8407580ae16840128c0880af24842a8860d22b61d740b8402d80ae01745cd85d5118a08241d7807700ea0f0c0168a3b0616195a03ac05d1736015c1d7807713ae08242ea835513860c2c8f7812900a24264687405f8da212645f6801910d10176002805700ba2e8c2e98665152619dc03a800f00ee01e441d805f17262d5c4ac91eb1712150c18d8adc80bf439c02f40799526407403c8085039a2562042c05d1746015c2e98a93203a01e415f8b890cca021203aca9300ae01745d185d30cca1aac03a901d00f21c3c15f8959171202160bb8adc80f3015c02e8ba30ba619945c9800304a62d5c03b91eb12b101d63558a9300ae01745d185d30cca20ec421878100be2e4c00191d700ee25648f58add17120c6c2c5405f80ae1c3c7fe8959115e2d6202ec9d7055a017487e8adc80bb275c15680570cca1dec3be877721ca1bb47c9903f2446182c03b85db17421aac2e7805d01662b7202ec4cb20322e4c030851708c640745494057947a275c8798779147a0a9402b8b9b03ee0c841df4057947a0c8402b800b17460aa402e82b70616034c0e68c7716b2256426e8fb480bb017403b4057947a015c03b866b0262275c5378adc80bb010c0f9866b13ae01e40658ba080af28f402b89590642275c1528c61152601742e8920123d6094a02eca3d13ae2e8c15b830b054a31dc5c9832101dd015e4eb8b9321e61de40698b590cce4c2a026c6d1061616e201dc431039a000a01cc01104f613940bc892918e100de3698005001e10c42748348805b0d9c048402b96ce176c5b44029890a00ba00fc1f703e627fc00f865905821974531923d063603c42e9904f099600a411b83110ee606aa014c67304ea0a847b185d70bc20cbc53c401f83e6017a00ecacb025a11844cd85f702c1005e18d8038800b0c1416382d9000a015c8074005801a016c00f812d000a012400b85a702960824088801ba07e208c3c090f30055005e02d800d002e0a6c0ef801b1aaa0c3400f82c70d0e161c33084231a6e3dfc00680170536355418682c70d0e0014319801d001a12c465d85aa803b007400b821f05621a1c1638d55061a18cc02d800d0536077c00d85870cc234dc21181f3003e0014829802905b61a2408480dd005a058439a8b4e805b04b4337809f1f4a2c540908b2e805307cc1088049049602ec2cd818f2205007634391568037022400d8029005a022c468801d03aa4bf420788ac803f005c002800d058e007c3448c330b4e08041038d550b0e0c3412488d105dd007e807801700b60b1c00e82ef1866015c0ef9035035e069200ec04911a221d48c282a51d71005e15a8c61058e0034002801f029638b434382fd037e005c02d804918762f9c390832d03660a741868d0f1cd2433409b801c803f403c630801e805747cc504401f80b6005c9988109025a001409284a11616018433a853f1b6245743e68ad0802f0014006805b00920b1c16d86891866015c06e85a70b5607cc10086871c5a0bf407a88d1035e06fc01a8525002e219c258877f01c616640a4814d18c21854309876b04ca4b0c0c98199003d00161638683005630cc16d803705fa23441008301037e1a24006846b0b4a001484e8dc8806f00ac6198d55061a003414d8201058e0b6c02b86890d06016c01b86bd0d7e3fbc367869b00ea046c2d2858708ce092421180f906de213c28380ff0e6a117a01bcc331aaa0c341638683001a00dc05a80c1015e030c8a48587042a198201bc683058e00dc84882fe806f1a0c08686a480571a0c163802b056e1b3c71482d9001a0adc30f862720b60b1c026402b80b602ac02d805d01ba012401b81f7010a1a0c00682c705c6393401583011c1a40d414c829b0afa0cb41588ec71d7a06a47618459027100ae02e805b01ba012401b81f71c9a0d8c0428be703660c34052802b0d060b1c17b81bf18560004390829d1d46077405b8ec705c63af410e803b1c460cfc75d40b7898a003201bc08517ce029402d805d005603743418049058e0b8c504803703e602dc87e87790ef61f643a2916d0466084418081bf18561c8414e8ea31d8e0a143a78beb101e3af201bc05b006e332205bc05b015719140c7408580ba1a0c163874305f900ae015801b010a234443a9185041e36a202ec05b20fa0adc0c7805d11a23ae202ec05b20fa063c15b8c79024e41f415b805b031e0b1c16c800d0d06016c163820d040a15ac2118e6d0a0e03fc761401f928223bc5a7401d80b60374332933103e6012400e83270e31) (ReplayFast.packedGroup 6 0x3e8c66c80768123022c5268aed063a01f45dd89e703ee19945e382a703563f84825875b0776098a045c01100be02445b5900d01162e3a048caed13ce01f45dd866509b602440598bc68123017c551809115da01f45dd86650ba6295a048c07d177602445b5836124a607cc5768665012a1f74424409580fa159c5dd40938fc619a2048c011201a2e3c002808b95462bb4008831b039a01f45dd866517663d34263407d802201f410489e700e6284c5e38b6b24a6199c0598aec80fb01f45e3805d149a01f45e382a915da212c7c3407d804a004202fcc61002101761f8801a80632a6c02b8aa08023006c008803100be2eec0028aa305021dbc33b89e706ba013e33281ab1f6a3afc7f086f10c8e20c2018c01b00be0a04069830b009e11c4045847508fe01740188b8718d62eaa02ec9d318d62772018c30b000a01f4009803100ba012c1098a8c80fb006c1af830b02b2018403e408b8616034c002801b00be0a044e28b630cca022c33f80130cb62da4030802f07ea33e2027c30b01a6001400d805f009e2d8c4a2808b0cca19fc009865b16d23534017408b938a29fc06f8b64809f034c00d82810116013c1488434809f022c185800505020244488809321d2259c009804f00a5024e44087788123137400d808b050210d2045c0d300be25840798152810b053c0be405f80be08ec02f915b0baa0044042808b003a2f1a045c005010a017c02b80db00462efc06f8aa0810b017c0088281010a006c002808b138a2dac53f80db055a02545b2408b8502017c33383f106b605448dc82a1011a3c4a042c4db09be251202fc05f0022022c3b78085183d022e002801b00be0044045808514ca2932045c2b71496008c0be8f9f01130ca463d4085829e001400d8281010a43a43be86ed1cf102164cc83f10cee18242eb85db0bba278c0ae89e080ff00144f380231332053c04a86771ec638fc4f085d702ba278a02fc0110502015c0058a4d12d2279c5d98973000a2a8c33b883321e62bfc27c87790ef61e043b387570e5e2934152808f2616070447581950c7a07d408782ea806f277c5728a6f1489004602f866b002207cc01b807f058a307c7d982a70d223b8c40c87570d6d00de03f83c5001600dc7ab407f850233ea02fc3af000a10c40248a9a809f084c4b1404980920b8c218800f0ce21a4440c88230f02013c3b691d711e2065c4ba87cf046e3e14493404985c60122027cfc30669012621886710d22205c41187630f02475c478928b124d00f609d897a80432c242ed8b06803f010c1b8868d0036001403c8209040a083407b82d1065207ec010803d034a16a400f81690702184c3cb85f4807b006c250801e804315bc00d801f02d214e41c0401f92623eec1c6401b8036017c00f80210da2127c18586a50c9a19fc01e8183165900f600f801b00421b44185849f0d4a19fc0698b13007a24ec26e86d9025a3604562403d8042017c00d828d252d0086002804f00fe24dc191803d0cee008402f8049010a03c415690e91c7e3d8c3bc8b390bae1db497d823725c600fa042c34f003501fe010801b00fe013c0428089009202cc01f408981160182042c01b0cca199c06e8027005d013e024802100360c2c00980f1055a013c3fb802100360c2c009831b0dc20af487a8db91ddd013e010801b01a60c2c0248061002603c415681911f6a061c363403d810a03c40108089007a0124156801b01b6034c0e8804e8113021407889ff05520c8400d82b701a60c2c0308190810b006c1a780218116018400f8a77004203743328b370cee0124042831b1589021600f805f00363ed42a18b57055a2cb449d91eb01e102063328f9e8043006c069801f0036015c07880611626199c01082ad25ee2b1200fc049010215f4002808901ba151400f81f3010a084c531831b1295007e002801b009215f406f80050652012400d801f0616395a044c01b00ae48f40784085800a012c00d40818996006c0408085009200144ff8329247a03c43678d6f069219640378ccb0e49021602482e30afa037c00d4081810203c491e80488103012400d8057013a037203fc34f01e1017e024807f00361ae4360904f01e20ab4002807f00361ae4360904f01e2175406e86650b9e02042ed8ac714f20c6c059928509b620ac93584ef00be2c52040d22305161fec18d8f931ada298a03fc0810b96021406e86651cee0224513807f143641441b087dd238101fe00d86b900fe10e441440898b961ae400d8049010a037433281f7054a02443748089127a136c03f8b148123012404280dd03ee1ae400d86651cee024437488c9123a01fc55d409183ee0282045c0d30035022604280dd0cca39dc7da40858d821ae400d8f6901030adc0c78005022a006a03cc005001d006e00d8079000a1e8a00dc07900420ebc00d407999ea001419d807901e2001453e804921d21de43b68677055a3d8c2eb8e3f169e3db411b8f85159501e645980791456174c002801d067501e603c8b33000a012453e833b1066002c2798b3c80f301e45158005009229f4152800721e6175c3bc876d15960cec3798c63046e3db45a740798ba622cc2fb8b3d0102250419191d70ef216cc06e801d803a01e2040c00500e60cea014c48300510066274801880f32d4c10488ff0aea15443ae40758d1e20843e9807900ea)) (q (ReplayFast.packedGroup 6 0x660808ead1561005e26884a30636005c5e58d890a861b2c31d883b0f86287c2564017802e128c2ad82370636174c00c8b9f0e2a00f43e8899b0e1e0a8413b85e30e110066369855b0ba64c94001815516f6133c6bc82370636001455883291f6a0a8413b85e300de1c3c0bb897a802f27c45ea831b17ae005c2ed82ad21d22e7c7b187790c6e1eb489f84cf12f640245bd40118ba627a2006c2ad23ea43a2003c005000e010c10280790a9e1aac07b83af0d1a0044006857100320354005801f0c263db43cb8246803f08341028d37003604942258b910d16198416881650bd9006600d800700f20044006801f008607cc00c866b0195006600d80070022003400f80430ae21b7c1d7801911c6328c4c14019875e0adc07b8043055a00643a48823207d007e07b8043075e0adc2b886df0cd6008c348881f10461d1c3c08019054a475c48440198ae2081410681f3046a01b4402818105ae2be41fe400d800e01e41d7800d0cd61a4440c881710461db47c987810032007c8798a051ada175c7b682371f0a285a00fc01b000e01e4008800d184603dc0218019075e0834102866b056e28cc0f980cb055a2be41fe874b1dc100661d780430cd607cc0118019004619ac34888230f02205c3b18f9310321db40f985ad0196230c0de89848033032c4c140118032007c03c8007075e1a3400d802501aa002c574866b207e00a400088230f0200448798074803f001c00c801f0019006600c8007075e006c81f88230f02207c376810521e628d47a5828e803340fc40f86ed10321e8400383af008601e433581f30b9a153c00d80110046032c0f889888023001c1d7868d0036009400586d711c600a48c140078076001a007c65f01c5001e0088ca314220c6c00d800f000e00443388691102e3e4c40f86ed134e00640828afa803335b42eb833d203a13bc44a85cf0d5632f405390a909e62b6c0018087040e00e2008d03f10461e0405e8336800f012433582291229000e0018011004e01ec00881cd0032001c5b1866713be009c52280611f3d009e00d8019000e00dc001802b004e0d3c5dc40278032017c0038a9b0cee000c0088027193e2edc1f88604804f00640038b630cce277c03080b315c9001e01b805f0006004402b80db0b3a013401380310cee006c02d8051000e292c521864b07ea1814524400780b6004400180270062017c01b804d00c2015c06d8085030e15342ce867f0642001c87985d70ef216440e38c7b0f59016e0018057006e036c346898b064201fa028c003006e01342838011004e00c402b80db010a061c0288a43075a0c2c761405180c220cc1208aa9033900c602f8003006e013400c8031133229fc03086670166299a01bc05f0032000c185805300a200dc2068a9a806f000c185801100be0ca401b80ce80a3017c001801106520c2c067801913be00de02b80510412021475c40198022318400c8a670022318400c803700060044332855f13320ca450082a503ee29bc7cf809d01421de42658a9d153e1d5c06c91b5056e0234727811902e900de00d831b0032000c02d80371532034c53f806108fe10d201bc01900b6266418d80030022327c0258a9f1542176c43c401985c6000c1948037003202140e1402b81a6000a00cc0370006004403e84d709b6022c0488061138a1b4400c802b012902462af812b02b622dc00d830b09320382045c003002210a41ca8bb080fb000c069808b00fa024400d40959f8235b2048c2ad1cf23064403408b80fa00dc33b8b6906c2013c18d8aea80fb01f4008835702b605fa03ec07d13a6000c332855f0022268c18d84c71d7e277464f835080fb00dc011801104a219dc806817f01ae268c332831b0f5a1e6c66387650ef243740de40378006199400886cf00fa174c01b808b209e3114265817f13460c6c3d6879b10764374048870d1d7d024601b800313460c6c008807d0d9e022c82784cb0cca174c62289c515be278a045c2e3080d012e203870e806f0b8c01b857d0426012c00140378022000c171807d0116132c01b408b811601f4001867705c6004401b84eb07aa013c18d8ae681170d3c001407d80061b3c03e84cb01160d244c58a4901320d3c523408b80fa000c045809101a6144c030408b8006004441987e1011607341a7825280fb022c008807d012202040e68a42812300440e689dc811702fc001407d8a261994283807d14723e7c4e9407d80060b8c27a830b008f0ca47794037a09e0ca40d1806e8007011c001807d04a200440458025006e40fa03ec07d0122000c02383af15c901f6023805f001e1aac008808b01221c3c001807d15362eac95b8b8713be403468f8b63176a12040eb40918006022c00880251489000e045804700be003c2e586ab002232f4001403790461e0401b408b808e022c02f800e8117017c2d680470116008c55086710d22206440b88230eda3e4c3b187811ada407487983dd15d6347c7c284af1d6d022e04582a9008e017c33586911032205c411876d1f261d8c3c085ad055a266446181bd1345022e023866b0d22207c3768e79003501f61d7804680d30d7400d40478022022c0238f4d24a604ac24d8068808f022c52689e7054a022c5268aed063a01f45dd89e703ee199402392e11789011e048808b149a2bb418e807d1776279c0fb8665008e) (q (ReplayFast.packedGroup 6 0x18c06686670f5a1de4027806da3e601b2027c0631d610096012802f00d6001c03c800700e219dc05f806b09b60d84027407180e200946bc4071805e02fc0358073000e01e426d807080f301fc02d81f70102028403083b1002101ce05f800b00c201c60388c6100bd01c63d6877901fa29bc035c0370cce136c4478042803b01c400e406581c21502026c2091bee0b34026402d89f600b202cc0d300b204941e4812500d6034c8bc806501960ff405e82b71dc101ae092806b0ae22e42035c0d3024a01aa032c12501a60194210857100d701c40354065824a2e4424883690ba2329c0929179199a02a403c856d00ca1a14673807308261192032c125199a1afc8bc85d101a60094045846d00ca06dc3938634811704948bc85d1194e0da466680a901a601e4012813d011602b405c815f23a102e635f87bb0f2e03a42ff8b18811702e4435407985ba154c7bb8d2b1a9e3f8c09f80d480e706dc06a402f816a13ac073802f011601cc03c86670c6e00dc03f86cb23fa29ba045c02f01ce02d4275805b0cce01e2039c02f01ce02d4275807300f2199c31b8031006e1b2c8fe90e880f3132c8648079011501ce07380b509d601cc6bc800701ae00bc03cc4cb0f363e4c8648641020100be07384e9016a13ac26584f3007e00bc33386b50f0202147cf90e900fa01e40398105000d039e27480b5037613cc36084e9037602fc27580b509960c6c02d8109000e035c04980a703120474630802900be365440d883b02e61f0c7ff80e70582004417888ca8213010c0398067055a0fcc0708584820b1994265888e8203132c3608fb11f5e1b342eb92f50021035e03b80d700ee033c26580ff80d225c206bc4cb016a13a427580d7007e016c33984f30f3a32c43eb40d781fe035c18d897081ff19cc332831b0a8503f66308050811f023c03640fb8152006207cc01f0152112200dc397003503de1cc801a81eb0e1400d40f38712006a078c38b003503be1c9801a81c70dd400d40e188fe006a06ac4a30a19000e26180028193132400140bb874a000a05ac4e5000502a627180028137138400140958836000a048c6ad000500ae253802a811b13440a04071a2b601c2045c67300ed021e26b808480c703540318ddd016901ee024881d00bd01d61f7801a80ab00e4263803a804f05ec00140118022009c11d807a804f004402c8087000e1994013809100aa026c03a808b15fe023203ac07b0bee000c3f3807480ab038426b801b08f20152013c027002201640438007055a025404d81cd01160c0c03a4095804e0ab4332832309be3ed2046cead011901ee03d809501220aa419083350efa1bb400d8105004d02560648471012a026c03d801101520014046881d10c602ea064c095013601ec26f80a90116032400d40a989be0c84005800703561d6c054802681930c841f78522812b01ec01280070cca03240018075012a1334070c1cd0115032603d8075002200940038665012a135c467808a812b0c843d6877914de009a008c09509b6025406486671051001e00380108043001c01040df800e3aca06ec00715a1036e00381a6818f001c0634071800e01c203bc00700ed03660038d7a81af001c50a40d5800e1dba067c007155d033600385b68197001c2a540c9800e29aa061c007139502fe0038a0c817b001c33e4063800e018a05dc0071a2102de0038f22816b001c77240af800e2ea2055c007152d029e0038ae0814b001c47a409f800e260204ec0071215026e003897e812b001c5c04091800e2f7a046c007156d022e0038bce810f001c5d34085800e27b203fc007146d01f60038a5480f7001c52f4079800e2f4203ac007160d01b60038a1880cf001c584405f800e29b202dc00715ad015e003889880a3001c503404d800e2ae2024c007125d010e00389ae807b001c520403b800e276a01cc007133d00de00389d08067001c4a84031800e2e0a013c00713f1007e20a80028033130400140179f261c32008c01f003225ec4f8801700062bf418d801117ae43a43c08027201200c45bd84cf0d69009e4f88afd003e00644bd801117ae0ab400b8b9f0e2a266a00fc01912f600dc01c8afc8033005c00c8d89103a009a00cc189002e006400f8afc805300cc0a2401994b2005c00184d313e22bf409d8a6f1ee21de46bc913e802f2bf400b897b23e61de4457801916f5005e57e8017006e00e200bcafd0022005c0144039973e0c6c5e58c6109ea3b6c558403798c22ac457e80370072000c272841b1db613bc261816d159900e65e5900d16f627c4161803708a213cc6ca881b24023ffc41d82a305561f0c725839d028d00de18d8afc806340246bc402b916e019a014d0fd13e20ab45378bd70bee296200bc6ad17ae0c6c46d87790eee1e043b68f93118601dc00b8bd50aaa00a41d281c116f610542e48ab10d0e387c74981b905822e7c189867502da048c3654029989e2e7c33a86cb09de319c0e08b7a802f1ddc7c987790fd641ac7ad86750736313c5cf401193e213a418d86d307622f5400b80030022296415290f301423a3c3c081f3156207041638ca116f5005e27483b1002e1de48f9401789a22f5418d87eb0f5a18dc31c801710fd009e0028ab0803f000c4bd84d30276055400f816f000a22741b583291c720f5c6f1401f82de04248df8acd1561) (ReplayFast.packedGroup 6 0x7061600140008329000e004c00583fd02c60042000c3291dd6001c001822700020ca40b18d2d0012002c07880f501e63bc47778ef51862025c24b800701a6020a004c329000615f411380011eaa058c696857d1dd63bd407981431ddd000e194800b1aba001c00580031de6008436c84970d9e3bc406280b10016058c2028d2d01de3bba001c007211a1974329865f001202d4954809109de006400181031dd204746ec804509de062400690b91c2203b4085905d1dd61c6c29e400d800e4234329865f092e1192004c007018a030400580d5001a00541948ef3002e0024340800e802f014c00ac007018a02c4005801302c6101419480119a5a3bbc0798eea80130024109802c801b001c00686810182031400580d5001f125c007811d06e61192007c00b1ab9003606080c5001603540c580468017001c005849f02c60ca46968ef101e23baa005ce6d000d002627d84f313a9001e00680070476003c008800d024a001c004800b00b2005405b816701f100560068059000a496c36588430f0200d40668336801f001c004800b006a00340028059003a003a008c035000e00141948c910012002c0318f9f01b5002600a82b7017a00140444007801a01640128007016e1cdc004800506523cca003c029002e018c06780270ba600940068059000a001c06f807a800f033c03180070cca1e2c3ee80692382004200bc00d003e0094004800700b21b941ab8be3000a00ac92d832908e200f42e98039002e021c00d86cb09de008c62f8730803720ec41e88430fb21e543c08567003608c487e40178636001c663801180220c6c33286b50f363afc3b98016804f00940038665001a032c40487a500d203fc66383c100ee00441cd85cf004d009601286d3001a139c002832903f635bc014c035006100960e68024802b00d405f80bd00c63ed2007c09d103a0142004c033006a00cc006815b006e00bc002832900764a0401e803f002a056c0e58c59025645f4014800f09d62fa400480f318be34b2004c12b22fa00a40078c5f001100fe0068015160a056c0958029039631640028595063235148ff80110b2603cc7108f3d035a367201ec3fd019606d201dc033001a45f40958029001e236201cc00d025645f4014800f249a11c402c80a7007e06c403a837e805f01dc0718077001a016401e803b247a02bc2e98077001a016401d80050b4e00ba01bc03304a200d6006834102ce00aa019c063000e199400680590062033c0128033014e1e6c3e0803509ce013c1d88dc3002100d6006805901be3ab403d403380620094003866500c6033c3cd8f930f161f740d587730c020944006805900d2001492d8f7521921b2475f8cc70ace0f6432381db0eaa0c42012c0cf00c600940038665001a01643e880af014e02cc01d4025800e199403180cf0f161bb4006801f004a010c03381171bde00fa012c00d003e033c003866500c604947568def01f2009423880b30196031a018c0cd00c6001c3328828802b001432c806f002a1c92017c16b06524a1c0554027803e02a402c80231c920102012c00d00b201540424023803e03ea00ec01d00f900860609016803b13d401e400d803a003403180210062027c33383230046019c45786b50f161de43b987dd004a004498480070baa0132012c01d004200340318031013e0c8c0118067115e1de441d86670f161f7435a87730b9e1c34026918f000d008e00e800d00c60084018809f0646199c01180d91f690086010800d00c6009c01b82ad00b6009405990fd0bae18f46bc877902663db2013c00d00c6199c01380a501660122013c3230cce00842d6800d00c622bc35a87650ef220ec3b9800521d244340218039118619dc0de40218022008400e80c3004b0034019832300c6016c01b82ad01d602ca010c011001a018c33385db0042033c3d687fd2446010a010c00d0cce033c0e090510ee61fa400680630022033c3d6883b0bb602cc8358f5b011a1b343218675073613bc61b816d0192025401d400d98c20074006805b00ce199c02182ad004202fc9394021803a003402f802500ce010c1568011004212fa012c5cf0d5600bc1d1400d801a0734030400d803a0c6c4478667006200dc02e800c803b009400e8d7900d6009c03180cf00921eb43bc91d6804f0094035804300ae016c00e80070ba6012c01f806506c2318402f8093014e025408e802900da00d409e8027020d01b6012801d00d6016c025806100ca00fc017800706c2318404980a7012a017c02182c100da1f5c3c9879f00e2163c2778019073601d41e0407186c201d407080f7045a0b22036c025003a001c035804300b6012c1b08c6100be0b040368077007e024c05386771f261d8c36482e90bae08447fd406d9eea03949444035812a02441788e53006a01dc04c80a30022175c05d887680cb012c01f801d000e0d84002806500bd012e630804a80d70014012801d00d635e4031888e80d7009400e8d790096034200ec5d30039013e04886d3013635ba012c04f1af20094066806300d61eb43bc806d013a29bc024406d804a0334031804f1af21eb43bc806b000e01b435a875b0f5a1de4537808f2369013e01280cd00d6002c038807f01ba0a94027885920b61c9a038c02500d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35072 : (runProg 6 (evenMask 217) (s35072,get4 s35072 0) p35072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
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
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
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
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [10, 23] [57] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [23, 34] [57] 0 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h31 h32 h38 h52 h54 h63 h64 h76 h80 h84 h90 h93 h94 h96 h99 h100 h102 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3829,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 Z895 90),Z5214,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6040,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2878,(R Z7168 u52 52),Z2878,Z2878⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4342,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),Z5466,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2254,(R Z6505 u99 99),Z2254,Z2254⟩,⟨(R u121 Z3047 121),(R Z7591 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4929,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1391,(R Z5578 u93 93),Z1391,Z1391⟩,⟨Z2428,Z6760,Z2428,Z2428⟩,⟨Z3373,(R (R Z7746 u28 28) u52 52),Z3373,Z3373⟩⟩,⟨⟨Z647,Z5054,Z647,Z647⟩,⟨Z1819,Z5784,Z1819,Z1819⟩,⟨Z2632,Z6893,Z2632,Z2632⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z964 u84 84),(R Z5251 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2126 121),(R Z6200 u31 31),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2920,(R Z7261 u31 31),Z2920,Z2920⟩⟩,⟨⟨(R u7 Z304 7),(R Z4482 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1182,Z5485,Z1182,Z1182⟩,⟨(R Z2289 u100 100),(R (R Z6576 u31 31) u99 99),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R Z3118 u122 122),(R Z7628 u52 52),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4970 u93 93),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u62 (R u32 Z1515 32) 62),(R Z5675 u100 100),(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z6829 u28 28),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3428,(R (R Z7766 u28 28) u52 52),Z3428,Z3428⟩⟩,⟨⟨(R u80 Z691 80),(R (R (R Z5103 u84 84) u93 93) u100 100),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1897,Z5807,Z1897,Z1897⟩,⟨Z2703,(R Z6983 u31 31),Z2703,Z2703⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1049,Z5283,Z1049,Z1049⟩,⟨Z2175,Z6352,Z2175,Z2175⟩,⟨(R u57 Z2940 57),(R Z7367 u31 31),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4594,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1235,(R (R Z5525 u93 93) u100 100),Z1235,Z1235⟩,⟨Z2342,Z6672,Z2342,Z2342⟩,⟨(R u126 Z3207 126),(R Z7693 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z529 76),(R Z5000 u100 100),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u1 Z1668 1),(R Z5694 u100 100),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2501,(R Z6851 u31 31),Z2501,Z2501⟩,⟨Z3505,(R Z7791 u31 31),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5136 u84 84) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R u38 Z1945 38) u54 54),Z5830,(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,⟨Z2766,(R Z7043 u28 28),Z2766,Z2766⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4162 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1100 u54 54),Z5310,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2221,Z6440,Z2221,Z2221⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7535 u31 31),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z366 71),Z4716,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5557 u93 93),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u126 Z2377 126),Z6737,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3323,(R Z7725 u52 52),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z588 76),Z5030,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u38 Z1729 38),Z5761,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6874,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3550,(R Z7824 u99 99),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z843 65),(R Z5167 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2012 71),Z5874,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 Z2836 63),(R (R Z7135 u28 28) u52 52),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3833,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u90 Z908 90),(R (R Z5223 u93 93) u100 100),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2083,Z6060,Z2083,Z2083⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z7217 u28 28),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4362,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),Z5470,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2266 u12 12),Z6517,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u121 Z3060 121),(R (R Z7595 u28 28) u52 52),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z440,Z4934,Z440,Z440⟩,⟨(R u76 Z1430 76),(R Z5584 u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2449,(R Z6772 u99 99),Z2449,Z2449⟩,⟨Z3385,(R (R Z7751 u28 28) u99 99),Z3385,Z3385⟩⟩,⟨⟨Z652,(R Z5063 u84 84),Z652,Z652⟩,⟨Z1825,Z5791,Z1825,Z1825⟩,⟨Z2644,Z6897,Z2644,Z2644⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z969,(R Z5255 u100 100),Z969,Z969⟩,⟨Z2141,Z6248,Z2141,Z2141⟩,⟨Z2924,(R Z7274 u99 99),Z2924,Z2924⟩⟩,⟨⟨(R u7 Z317 7),(R Z4494 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u32 Z1197 32),Z5490,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2304,(R Z6588 u31 31),Z2304,Z2304⟩,⟨(R Z3123 u122 122),(R (R Z7643 u28 28) u31 31),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z484,(R Z4974 u93 93),Z484,Z484⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R Z5680 u100 100),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨Z2485,Z6835,Z2485,Z2485⟩,⟨Z3445,(R Z7771 u31 31),Z3445,Z3445⟩⟩,⟨⟨Z705,(R (R Z5110 u84 84) u93 93),Z705,Z705⟩,⟨(R Z1919 u102 102),Z5814,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2717 u84 84) u100 100),(R (R Z6992 u28 28) u31 31),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4064,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1072,Z5288,Z1072,Z1072⟩,⟨(R Z2185 u122 122),(R Z6368 u31 31),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z2947 57),(R Z7499 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z334,Z4614,Z334,Z334⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5529 u93 93) u100 100),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2347,Z6700,Z2347,Z2347⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7701 u31 31),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z574 76),Z5015,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u1 Z1677 1),(R Z5699 u100 100),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2516 57),Z6857,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3515,(R Z7799 u99 99),Z3515,Z3515⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z5151 u84 84),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1977,Z5839,Z1977,Z1977⟩,⟨Z2771,Z7090,Z2771,Z2771⟩,Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4176 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,(R Z5424 u93 93),Z1108,Z1108⟩,⟨Z2238,(R Z6460 u31 31),Z2238,Z2238⟩,⟨Z3018,Z7557,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4909 u84 84) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5562 u93 93),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u126 Z2390 126),Z6743,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3327,(R (R Z7733 u28 28) u31 31),Z3327,Z3327⟩⟩,⟨⟨(R u76 Z592 76),Z5034,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1758,Z5765,Z1758,Z1758⟩,⟨Z2589,Z6878,Z2589,Z2589⟩,⟨Z3579,(R (R Z7830 u52 52) u99 99),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z851 65),(R Z5173 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2023 71),Z5976,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2854,Z7147,Z2854,Z2854⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3840,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,(R Z5229 u93 93),Z917,Z917⟩,⟨Z2105,Z6084,Z2105,Z2105⟩,⟨Z2909,(R (R Z7248 u28 28) u31 31),Z2909,Z2909⟩⟩,⟨⟨Z268,(R Z4392 u93 93),Z268,Z268⟩,⟨(R u71 Z1165 71),Z5475,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u76 Z2272 76),(R (R Z6533 u28 28) u31 31),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7608,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4958,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5666 u100 100),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R Z2453 u127 127),(R Z6799 u99 99),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3412,(R Z7755 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z670,(R Z5069 u84 84),Z670,Z670⟩,⟨Z1833,Z5796,Z1833,Z1833⟩,⟨Z2661,(R Z6910 u99 99),Z2661,Z2661⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3877,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,Z5270,Z982,Z982⟩,⟨Z2154,Z6264,Z2154,Z2154⟩,⟨Z2928,(R Z7322 u28 28),Z2928,Z2928⟩⟩,⟨⟨(R u71 Z321 71),(R Z4506 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1212,Z5497,Z1212,Z1212⟩,⟨(R Z2320 u61 61),(R Z6632 u99 99),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u62 Z3190 62),(R Z7649 u28 28),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z509,(R Z4992 u100 100),Z509,Z509⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5684 u100 100),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u80 Z2490 80),(R (R Z6841 u28 28) u99 99),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3456,(R (R Z7778 u31 31) u99 99),Z3456,Z3456⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5128 u84 84) u100 100),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1923,Z5820,Z1923,Z1923⟩,⟨Z2735,(R Z6997 u28 28),Z2735,Z2735⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4086,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,Z5293,Z1076,Z1076⟩,⟨Z2189,(R Z6409 u28 28),Z2189,Z2189⟩,⟨(R u121 Z2956 121),(R Z7515 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4636,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 Z1316 90),(R Z5545 u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z6721 u28 28),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨(R u126 Z3302 126),Z7707,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z5019,(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R u65 Z1695 65),(R Z5705 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),(R Z6861 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3522,Z7808,Z3522,Z3522⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z5155 u84 84),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u7 Z1987 7),Z5850,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2809 126),Z7102,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3760⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4184 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1121,(R Z5445 u100 100),Z1121,Z1121⟩,⟨Z2242,Z6484,Z2242,Z2242⟩,⟨(R u57 Z3022 57),(R Z7578 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4915 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1372,(R Z5567 u93 93),Z1372,Z1372⟩,⟨Z2402,Z6747,Z2402,Z2402⟩,⟨Z3339,(R (R Z7737 u28 28) u31 31),Z3339,Z3339⟩⟩,⟨⟨Z615,Z5039,Z615,Z615⟩,⟨(R Z1762 u100 100),Z5770,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2602,Z6884,Z2602,Z2602⟩,⟨Z3595,Z7843,Z3595,Z3595⟩⟩,⟨⟨Z859,(R Z5181 u84 84),Z859,Z859⟩,⟨(R u38 Z2042 38),(R Z5992 u28 28),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2863,(R Z7153 u99 99),Z2863,Z2863⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z943,(R Z5233 u93 93),Z943,Z943⟩,⟨(R u121 Z2119 121),(R Z6136 u31 31),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2913,(R Z7253 u28 28),Z2913,Z2913⟩⟩,⟨⟨(R Z295 u102 102),(R Z4416 u93 93),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1172 71),Z5481,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2280,(R Z6560 u28 28),Z2280,Z2280⟩,⟨Z3104,(R (R Z7616 u52 52) u99 99),Z3104,Z3104⟩⟩,⟨⟨Z473,Z4963,Z473,Z473⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5670 u100 100),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2459,(R Z6811 u99 99),Z2459,Z2459⟩,⟨Z3422,(R (R Z7761 u28 28) u52 52),Z3422,Z3422⟩⟩,⟨⟨(R u80 Z680 80),(R Z5094 u84 84),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1844 u52 52),Z5800,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2665 u99 99),(R Z6961 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,Z5277,Z1032,Z1032⟩,⟨Z2162,Z6276,Z2162,Z2162⟩,⟨(R u57 Z2935 57),(R Z7362 u31 31),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4562,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1231 u84 84),Z5506,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2330,Z6656,Z2330,Z2330⟩,⟨(R u126 Z3197 126),(R (R Z7688 u28 28) u31 31),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4996 u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R Z5689 u100 100),(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64)⟩,⟨Z2497,(R (R Z6846 u28 28) u52 52),Z2497,Z2497⟩,⟨Z3498,(R (R Z7785 u31 31) u52 52),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5132 u84 84) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u38 Z1935 38),Z5825,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2757,Z7012,Z2757,Z2757⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4142 u84 84) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,Z5301,Z1082,Z1082⟩,⟨Z2207,(R Z6424 u99 99),Z2207,Z2207⟩,⟨(R u121 Z2960 121),(R (R Z7524 u28 28) u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4666,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5552 u93 93),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u62 Z2364 62),Z6726,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3318,(R Z7715 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z5024,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u38 Z1718 38),Z5756,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R u121 Z2548 121),(R Z6866 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3531,(R Z7818 u99 99),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z817 1),(R Z5162 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1995 7),Z5863,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2826,(R (R Z7128 u28 28) u31 31),Z2826,Z2826⟩,Z3776⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4322 u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1127 u94 94),(R Z5450 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2247,(R Z6496 u28 28),Z2247,Z2247⟩,⟨(R u57 Z3032 57),(R Z7586 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4923 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1385,(R Z5573 u93 93),Z1385,Z1385⟩,⟨(R u63 Z2411 63),Z6756,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3353,(R (R Z7741 u28 28) u99 99),Z3353,Z3353⟩⟩,⟨⟨Z629,Z5044,Z629,Z629⟩,⟨Z1788,Z5776,Z1788,Z1788⟩,⟨(R Z2611 u122 122),Z6889,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3615,Z7850,Z3615,Z3615⟩⟩,⟨⟨Z880,(R Z5188 u84 84),Z880,Z880⟩,⟨Z2064,Z6016,Z2064,Z2064⟩,⟨Z2874,Z7163,Z2874,Z2874⟩,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z897,Z5215,Z897,Z897⟩,⟨(R Z2080 u102 102),Z6052,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2888,(R Z7170 u52 52),Z2888,Z2888⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4344,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),Z5467,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2256,(R Z6508 u99 99),Z2256,Z2256⟩,⟨(R u121 Z3048 121),(R Z7592 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4931,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1392,(R Z5579 u93 93),Z1392,Z1392⟩,⟨Z2438,Z6761,Z2438,Z2438⟩,⟨Z3375,(R Z7747 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z649 u93 93),(R Z5058 u84 84),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1820,Z5786,Z1820,Z1820⟩,⟨(R Z2635 u52 52),(R Z6894 u99 99),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R Z5252 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2128 121),Z6224,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2921,(R Z7262 u31 31),Z2921,Z2921⟩⟩,⟨⟨(R u7 Z306 7),(R Z4486 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u32 Z1187 32),Z5486,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2295,(R Z6580 u31 31),Z2295,Z2295⟩,⟨(R Z3119 u122 122),(R Z7633 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4971 u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u62 (R u32 Z1516 32) 62),(R Z5676 u100 100),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6831,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3430,(R Z7767 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z5107 u84 84) u93 93),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1911,Z5808,Z1911,Z1911⟩,⟨(R Z2714 u84 84),(R Z6985 u99 99),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3886,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1053,Z5285,Z1053,Z1053⟩,⟨Z2177,Z6357,Z2177,Z2177⟩,⟨(R u57 Z2941 57),(R Z7491 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4602,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),(R (R Z5526 u93 93) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2344,Z6680,Z2344,Z2344⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7694 u28 28),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z535,Z5012,Z535,Z535⟩,⟨(R u1 Z1672 1),(R Z5695 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,(R Z6852 u31 31),Z2507,Z2507⟩,⟨Z3506,(R (R Z7792 u31 31) u52 52),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z751 71),(R Z5148 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R u38 Z1948 38) u54 54),Z5832,(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨Z2767,Z7045,Z2767,Z2767⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4170 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1102 u54 54),(R (R Z5419 u93 93) u100 100),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2234,Z6448,Z2234,Z2234⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7542,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4904 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1341,(R Z5559 u93 93),Z1341,Z1341⟩,⟨(R u126 Z2380 126),(R Z6738 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3324,Z7727,Z3324,Z3324⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z5031,(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1732,Z5762,Z1732,Z1732⟩,⟨(R (R Z2582 u52 52) u54 54),Z6875,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3572,(R (R Z7825 u52 52) u99 99),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z845 65),(R Z5168 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2013 71),(R Z5918 u31 31),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 Z2839 63),(R Z7137 u31 31),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3835,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z909,(R Z5225 u93 93),Z909,Z909⟩,⟨(R u57 Z2086 57),(R Z6065 u31 31),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7220 u99 99),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4364,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),Z5471,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2267 u12 12),Z6524,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R Z3069 u127 127),(R Z7596 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4935,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5663 u100 100),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R Z2450 u127 127),Z6774,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3386,(R (R (R Z7752 u28 28) u52 52) u99 99),Z3386,Z3386⟩⟩,⟨⟨Z657,(R Z5065 u84 84),Z657,Z657⟩,⟨Z1827,Z5792,Z1827,Z1827⟩,⟨Z2646,Z6898,Z2646,Z2646⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z971,(R Z5256 u100 100),Z971,Z971⟩,⟨Z2147,Z6252,Z2147,Z2147⟩,⟨Z2925,(R (R Z7276 u52 52) u99 99),Z2925,Z2925⟩⟩,⟨⟨(R u71 Z318 71),(R Z4498 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u32 Z1199 32),Z5491,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2310,(R Z6592 u31 31),Z2310,Z2310⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7644 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4975 u93 93),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R Z5681 u100 100),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R u80 Z2487 80),(R Z6837 u52 52),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3446,(R Z7772 u31 31),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5111 u84 84) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1920 u102 102),Z5817,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z6993 u28 28),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4068 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1073 u93 93),Z5289,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R Z2186 u122 122),Z6400,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7508,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z4624,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5530 u93 93) u100 100),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2348,(R Z6704 u52 52),Z2348,Z2348⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z7703 u31 31) u52 52),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z575 76),Z5016,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u1 Z1678 1),(R Z5700 u100 100),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2518 57),Z6858,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3517,(R Z7800 u99 99),Z3517,Z3517⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z5152 u84 84),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u7 Z1981 7),Z5841,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2800 126),(R Z7097 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4178 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,(R Z5425 u93 93),Z1114,Z1114⟩,⟨(R Z2239 u99 99),(R Z6468 u99 99),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7561,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z387,(R Z4911 u84 84),Z387,Z387⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5563 u93 93),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u126 Z2393 126),Z6744,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3333,(R (R (R Z7734 u28 28) u31 31) u99 99),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z596 76),Z5036,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5766,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2590,(R Z6879 u52 52),Z2590,Z2590⟩,⟨Z3589,Z7837,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z853 65),(R Z5175 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z2024 u99 99),Z5980,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2855,Z7148,Z2855,Z2855⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3841,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z926,(R Z5230 u93 93),Z926,Z926⟩,⟨(R u121 Z2112 121),Z6092,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2910,(R Z7249 u28 28),Z2910,Z2910⟩⟩,⟨⟨Z287,(R Z4396 u93 93),Z287,Z287⟩,⟨(R u71 Z1167 71),Z5476,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2274,(R (R Z6536 u28 28) u31 31),Z2274,Z2274⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7613 u99 99),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4959,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5667 u100 100),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2454,Z6801,Z2454,Z2454⟩,⟨Z3413,(R Z7756 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R Z675 u16 16),(R Z5070 u84 84),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1836,Z5797,Z1836,Z1836⟩,⟨(R Z2662 u99 99),(R Z6950 u31 31),(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3878,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z5273,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2157,(R Z6268 u99 99),Z2157,Z2157⟩,⟨Z2929,(R (R Z7353 u28 28) u31 31),Z2929,Z2929⟩⟩,⟨⟨(R u71 Z322 71),(R Z4508 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1224,Z5501,Z1224,Z1224⟩,⟨Z2323,(R Z6636 u99 99),Z2323,Z2323⟩,⟨(R u62 Z3193 62),(R Z7656 u31 31),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z512,(R Z4993 u100 100),Z512,Z512⟩,⟨(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),(R Z5685 u100 100),(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32)⟩,⟨Z2491,(R Z6843 u28 28),Z2491,Z2491⟩,⟨Z3488,(R (R Z7779 u31 31) u99 99),Z3488,Z3488⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5129 u84 84) u100 100),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u38 Z1925 38),Z5821,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6999 u28 28) u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4094,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,Z5295,Z1077,Z1077⟩,⟨Z2194,(R Z6412 u28 28),Z2194,Z2194⟩,⟨(R u121 Z2957 121),Z7518,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4644,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u90 Z1317 90),(R Z5547 u93 93),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u62 Z2358 62),Z6723,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 Z3304 126),Z7708,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z5021,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u65 Z1703 65),Z5753,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),(R Z6863 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3524,Z7812,Z3524,Z3524⟩⟩,⟨⟨(R (R u80 Z808 80) u96 96),(R Z5157 u84 84),(R (R u80 Z808 80) u96 96),(R (R u80 Z808 80) u96 96)⟩,⟨(R u7 Z1990 7),Z5855,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2813 126),(R Z7118 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3762⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4206 u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1123 u94 94),(R Z5447 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2243,(R Z6488 u52 52),Z2243,Z2243⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7581 u99 99),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4918 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1373,(R Z5568 u93 93),Z1373,Z1373⟩,⟨(R u63 Z2404 63),Z6748,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3341,(R (R Z7738 u28 28) u31 31),Z3341,Z3341⟩⟩,⟨⟨Z620,Z5040,Z620,Z620⟩,⟨(R (R Z1764 u100 100) u102 102),Z5771,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R Z2607 u122 122),Z6885,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3596,(R Z7844 u52 52),Z3596,Z3596⟩⟩,⟨⟨Z864,(R Z5184 u84 84),Z864,Z864⟩,⟨(R u38 Z2044 38),(R Z5996 u31 31),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2864,(R Z7154 u99 99),Z2864,Z2864⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z954,(R Z5248 u100 100),Z954,Z954⟩,⟨(R u121 Z2121 121),Z6184,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2914,(R Z7254 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R Z296 u102 102),(R Z4474 u100 100),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1174 71),Z5482,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u76 Z2281 76),(R (R Z6564 u28 28) u52 52),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3114,Z7619,Z3114,Z3114⟩⟩,⟨⟨(R u90 Z476 90),Z4964,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u62 (R u32 Z1504 32) 62),(R Z5672 u100 100),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R Z2475 u64 64),Z6813,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3424,(R Z7763 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u80 Z682 80),(R Z5095 u84 84),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1871,Z5802,Z1871,Z1871⟩,⟨Z2693,Z6965,Z2693,Z2693⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1041,Z5278,Z1041,Z1041⟩,⟨Z2164,Z6284,Z2164,Z2164⟩,⟨(R u57 Z2936 57),(R (R Z7363 u31 31) u99 99),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4582,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1232 u96 96),(R (R Z5522 u93 93) u100 100),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2332,Z6660,Z2332,Z2332⟩,⟨(R u126 Z3198 126),(R Z7689 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z519,(R Z4997 u100 100),Z519,Z519⟩,⟨(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R Z5690 u100 100),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64)⟩,⟨(R u80 Z2498 80),(R Z6847 u28 28),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3500,(R Z7787 u31 31),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5133 u84 84) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u38 Z1937 38),Z5826,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2758,(R Z7017 u99 99),Z2758,Z2758⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4144 u84 84) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,Z5305,Z1088,Z1088⟩,⟨Z2209,Z6428,Z2209,Z2209⟩,⟨(R u121 Z2961 121),(R Z7526 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4688,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5553 u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6727,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3319,(R (R Z7716 u52 52) u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z5026,(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R u38 Z1723 38),Z5757,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u121 Z2550 121),(R (R Z6867 u52 52) u99 99),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3534,(R Z7819 u99 99),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z821 1),(R Z5163 u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u7 Z1996 7),Z5864,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 Z2827 63),(R (R Z7130 u28 28) u99 99),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3778⟩⟩,⟨⟨⟨Z194,Z4332,Z194,Z194⟩,⟨(R Z1128 u94 94),(R Z5451 u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2248,(R Z6497 u31 31),Z2248,Z2248⟩,⟨(R u57 Z3033 57),(R (R Z7588 u28 28) u31 31),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4925 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1388,(R Z5574 u93 93),Z1388,Z1388⟩,⟨(R u63 Z2413 63),(R Z6757 u99 99),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3355,(R Z7742 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z632,Z5045,Z632,Z632⟩,⟨Z1789,Z5777,Z1789,Z1789⟩,⟨(R Z2612 u122 122),Z6890,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3616⟩,⟨⟨(R Z885 u26 26),(R Z5190 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2076,Z6020,Z2076,Z2076⟩,⟨(R Z2875 u127 127),Z7164,(R Z2875 u127 127),(R Z2875 u127 127)⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3831,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z899 90),Z5219,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z2081 u100 100),Z6056,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7179 u31 31),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4356,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),Z5468,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2259,Z6512,Z2259,Z2259⟩,⟨(R u121 Z3058 121),(R Z7593 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4932,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5581 u93 93),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2440,(R Z6762 u52 52),Z2440,Z2440⟩,⟨Z3382,(R (R Z7749 u28 28) u99 99),Z3382,Z3382⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z5059 u84 84) u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1822,Z5789,Z1822,Z1822⟩,⟨(R Z2637 u52 52),Z6895,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),(R Z5253 u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2131,(R Z6228 u52 52),Z2131,Z2131⟩,⟨Z2922,Z7268,Z2922,Z2922⟩⟩,⟨⟨(R u7 Z314 7),(R Z4490 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u32 Z1193 32),Z5488,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2299,(R Z6584 u31 31),Z2299,Z2299⟩,⟨(R Z3120 u122 122),(R Z7634 u31 31),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4972 u93 93),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u62 Z1520 62),(R Z5677 u100 100),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2482,(R Z6832 u99 99),Z2482,Z2482⟩,⟨Z3441,(R (R Z7768 u28 28) u52 52),Z3441,Z3441⟩⟩,⟨⟨Z696,(R (R Z5108 u84 84) u93 93),Z696,Z696⟩,⟨Z1914,Z5809,Z1914,Z1914⟩,⟨(R (R Z2715 u84 84) u100 100),Z6988,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3903 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1056,Z5286,Z1056,Z1056⟩,⟨Z2180,Z6360,Z2180,Z2180⟩,⟨(R u57 Z2945 57),(R Z7494 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4604,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1251 57),(R (R Z5527 u93 93) u100 100),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2345,(R Z6684 u52 52),Z2345,Z2345⟩,⟨(R u63 Z3228 63),(R (R Z7695 u28 28) u52 52),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z545,Z5013,Z545,Z545⟩,⟨(R u1 Z1674 1),(R Z5696 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2509 57),(R (R Z6854 u31 31) u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3510,(R (R Z7796 u31 31) u52 52),Z3510,Z3510⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5149 u84 84),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R (R u38 Z1949 38) u54 54),Z5833,(R (R u38 Z1949 38) u54 54),(R (R u38 Z1949 38) u54 54)⟩,⟨Z2769,(R Z7086 u31 31),Z2769,Z2769⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4171 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,(R Z5421 u93 93),Z1103,Z1103⟩,⟨(R Z2236 u99 99),Z6452,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7547 u99 99),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4906 u84 84),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1355,(R Z5560 u93 93),Z1355,Z1355⟩,⟨(R u126 Z2384 126),Z6740,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3325,(R Z7728 u52 52),Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z5032,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1736,Z5763,Z1736,Z1736⟩,⟨(R Z2585 u54 54),(R Z6876 u52 52),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3574,(R Z7827 u99 99),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z847 65),(R Z5169 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2018 71),Z5956,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2848,(R Z7141 u31 31),Z2848,Z2848⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3837,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u90 Z910 90),(R Z5226 u93 93),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u57 Z2089 57),(R Z6068 u31 31),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2905,(R Z7238 u28 28),Z2905,Z2905⟩⟩,⟨⟨Z247,(R (R Z4374 u93 93) u100 100),Z247,Z247⟩,⟨(R u71 Z1161 71),Z5473,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2269,(R Z6528 u52 52),Z2269,Z2269⟩,⟨Z3071,(R Z7601 u31 31),Z3071,Z3071⟩⟩,⟨⟨(R Z462 u12 12),(R Z4952 u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1455,(R Z5664 u100 100),Z1455,Z1455⟩,⟨(R Z2451 u127 127),Z6775,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3388,(R (R Z7753 u28 28) u99 99),Z3388,Z3388⟩⟩,⟨⟨Z660,(R Z5066 u84 84),Z660,Z660⟩,⟨Z1829,Z5793,Z1829,Z1829⟩,⟨Z2648,(R Z6899 u52 52),Z2648,Z2648⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z973,Z5268,Z973,Z973⟩,⟨Z2149,(R Z6256 u28 28),Z2149,Z2149⟩,⟨Z2926,Z7283,Z2926,Z2926⟩⟩,⟨⟨(R u71 Z319 71),(R Z4500 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u32 Z1200 32),Z5492,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2316 u61 61),(R (R Z6596 u31 31) u52 52),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7647 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4976 u93 93),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z5682 u100 100),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨Z2488,(R (R Z6839 u28 28) u31 31),Z2488,Z2488⟩,⟨Z3447,(R (R Z7774 u31 31) u52 52),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5112 u84 84) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1921 u102 102),Z5818,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2719,(R Z6995 u28 28),Z2719,Z2719⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4074 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1074 u93 93),Z5290,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R Z2187 u122 122),Z6404,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z2954 121),(R Z7512 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4630,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),(R Z5542 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2351 62),Z6708,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z7704 u31 31),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z576 76),Z5017,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u65 Z1692 65),(R Z5702 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),Z6859,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3519,(R (R Z7801 u52 52) u99 99),Z3519,Z3519⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z5153 u84 84),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u7 Z1984 7),Z5845,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2803 126),Z7099,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3757⟩⟩,⟨⟨⟨Z141,(R Z4180 u84 84),Z141,Z141⟩,⟨Z1115,(R Z5429 u93 93),Z1115,Z1115⟩,⟨(R Z2240 u99 99),Z6472,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u57 Z3020 57),(R Z7562 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4913 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1365 u28 28),(R Z5564 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2396 u102 102),Z6745,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3335,(R (R Z7735 u28 28) u31 31),Z3335,Z3335⟩⟩,⟨⟨Z599,Z5037,Z599,Z599⟩,⟨(R (R Z1760 u100 100) u102 102),Z5768,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2596,Z6880,Z2596,Z2596⟩,⟨Z3591,(R Z7838 u52 52),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z854 65),(R Z5176 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2030,Z5984,Z2030,Z2030⟩,⟨Z2857,Z7149,Z2857,Z2857⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z938,(R Z5231 u93 93),Z938,Z938⟩,⟨(R u121 Z2115 121),Z6100,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2911,(R (R Z7250 u28 28) u99 99),Z2911,Z2911⟩⟩,⟨⟨Z290,(R Z4400 u93 93),Z290,Z290⟩,⟨(R u71 Z1169 71),Z5477,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u76 Z2275 76),(R Z6548 u28 28),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7614 u99 99),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z470 76),Z4960,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5668 u100 100),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2455,(R Z6804 u52 52),Z2455,Z2455⟩,⟨Z3415,(R Z7759 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z678 u16 16),(R Z5071 u84 84),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨(R Z1839 u52 52),Z5798,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2663 u99 99),Z6955,(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z5274,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2159,Z6272,Z2159,Z2159⟩,⟨Z2930,(R Z7357 u28 28),Z2930,Z2930⟩⟩,⟨⟨(R u71 Z324 71),Z4554,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5503,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2325,(R Z6644 u99 99),Z2325,Z2325⟩,⟨(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),(R (R Z7658 u31 31) u52 52),(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4994 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R Z5687 u100 100),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64)⟩,⟨(R u80 Z2493 80),(R Z6844 u28 28),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3489,(R (R (R Z7780 u31 31) u52 52) u99 99),Z3489,Z3489⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5130 u84 84) u100 100),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u38 Z1928 38),Z5823,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7001 u31 31),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4108,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1078,Z5296,Z1078,Z1078⟩,⟨Z2196,(R Z6416 u31 31),Z2196,Z2196⟩,⟨(R u121 Z2958 121),(R Z7520 u52 52),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4650,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u90 Z1322 90),(R Z5548 u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u62 Z2360 62),(R Z6724 u99 99),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R (R Z3315 u96 96) u127 127),(R Z7713 u99 99),(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨(R u76 Z580 76),Z5022,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u65 Z1704 65),Z5754,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2544 121),(R Z6864 u99 99),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3525,(R Z7813 u52 52),Z3525,Z3525⟩⟩,⟨⟨Z811,(R Z5158 u84 84),Z811,Z811⟩,⟨(R u7 Z1992 7),Z5858,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2816 126),Z7120,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3763⟩⟩,⟨⟨⟨Z164,(R Z4208 u100 100),Z164,Z164⟩,⟨(R Z1124 u94 94),(R Z5448 u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2244,Z6492,Z2244,Z2244⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7582,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4919 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1375,(R Z5569 u93 93),Z1375,Z1375⟩,⟨(R u63 Z2407 63),Z6751,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3351,(R (R (R Z7739 u28 28) u31 31) u52 52),Z3351,Z3351⟩⟩,⟨⟨Z621,Z5042,Z621,Z621⟩,⟨Z1773,Z5772,Z1773,Z1773⟩,⟨(R Z2608 u122 122),Z6887,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3613,Z7845,Z3613,Z3613⟩⟩,⟨⟨Z876,(R Z5185 u84 84),Z876,Z876⟩,⟨Z2047,(R Z6004 u99 99),Z2047,Z2047⟩,⟨(R Z2872 u127 127),(R Z7155 u99 99),(R Z2872 u127 127),(R Z2872 u127 127)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z958,(R Z5249 u100 100),Z958,Z958⟩,⟨(R u121 Z2123 121),Z6188,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2916,(R (R Z7255 u28 28) u52 52),Z2916,Z2916⟩⟩,⟨⟨(R Z297 u102 102),(R Z4478 u100 100),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1175 71),Z5483,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u76 Z2284 76),(R Z6568 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3115,Z7623,Z3115,Z3115⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R (R Z4967 u93 93) u100 100),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u62 Z1509 62),(R Z5673 u100 100),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6814,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3425,(R (R Z7764 u28 28) u52 52),Z3425,Z3425⟩⟩,⟨⟨Z683,(R Z5098 u84 84),Z683,Z683⟩,⟨(R u38 Z1873 38),Z5803,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2694,Z6978,Z2694,Z2694⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1044,Z5280,Z1044,Z1044⟩,⟨Z2171,(R Z6288 u52 52),Z2171,Z2171⟩,⟨(R u57 Z2937 57),(R Z7365 u31 31),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4584,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5523 u93 93) u100 100),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2336,Z6664,Z2336,Z2336⟩,⟨(R u126 Z3201 126),(R (R Z7690 u28 28) u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4998 u100 100),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1659,(R Z5691 u100 100),Z1659,Z1659⟩,⟨(R u80 Z2499 80),(R Z6848 u31 31),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3501,(R (R Z7789 u31 31) u52 52),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5134 u84 84) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u38 Z1939 38),Z5828,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2761,(R Z7018 u99 99),Z2761,Z2761⟩,Z3725⟩⟩,⟨⟨⟨Z88,(R Z4154 u84 84),Z88,Z88⟩,⟨Z1090,Z5307,Z1090,Z1090⟩,⟨Z2210,Z6432,Z2210,Z2210⟩,⟨(R u121 Z2962 121),(R (R Z7529 u28 28) u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4698,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5554 u93 93),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u62 Z2367 62),Z6731,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3321,Z7719,Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z5027,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u38 Z1724 38),Z5758,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u121 Z2551 121),Z6869,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3545,(R (R Z7821 u52 52) u99 99),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z823 1),(R Z5165 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1997 7),Z5866,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 Z2830 63),(R Z7132 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4334,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R Z5452 u100 100),Z1129,Z1129⟩,⟨Z2250,(R Z6500 u31 31),Z2250,Z2250⟩,⟨(R u57 Z3034 57),(R Z7589 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4927,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1389,(R Z5575 u93 93),Z1389,Z1389⟩,⟨(R u63 Z2417 63),Z6758,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3357,(R Z7743 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z638,Z5049,Z638,Z638⟩,⟨Z1790,Z5781,Z1790,Z1790⟩,⟨Z2613,(R Z6891 u28 28),Z2613,Z2613⟩,Z3617⟩,⟨⟨Z887,(R Z5208 u93 93),Z887,Z887⟩,⟨(R (R Z2077 u100 100) u102 102),Z6029,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R Z2876 u127 127),(R Z7165 u52 52),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3832,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u90 Z907 90),Z5220,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6057,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7208 u99 99),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4358,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),Z5469,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2264 u12 12),Z6516,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u121 Z3059 121),(R Z7594 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z436,Z4933,Z436,Z436⟩,⟨(R u90 Z1424 90),(R Z5582 u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2448 u127 127),(R Z6770 u31 31),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3384,(R (R Z7750 u28 28) u99 99),Z3384,Z3384⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z5061 u84 84) u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1823,Z5790,Z1823,Z1823⟩,⟨Z2643,Z6896,Z2643,Z2643⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z968 u84 84),(R Z5254 u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2136,Z6244,Z2136,Z2136⟩,⟨Z2923,(R Z7273 u99 99),Z2923,Z2923⟩⟩,⟨⟨(R u7 Z315 7),(R Z4492 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1195,Z5489,Z1195,Z1195⟩,⟨Z2302,(R Z6585 u31 31),Z2302,Z2302⟩,⟨(R Z3121 u122 122),Z7639,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4973 u93 93),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5678 u100 100),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u80 Z2484 80),Z6834,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3443,(R (R Z7769 u31 31) u99 99),Z3443,Z3443⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5109 u84 84) u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1918 u102 102),Z5812,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2716 u84 84) u100 100),Z6991,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4056,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1070 u93 93),Z5287,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z2183 u122 122),(R Z6364 u28 28),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z2946 57),Z7497,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4610,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5528 u93 93) u100 100),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2346,Z6688,Z2346,Z2346⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7696 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z5014,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u1 Z1675 1),(R Z5698 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2512 57),(R Z6856 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3512,(R Z7798 u99 99),Z3512,Z3512⟩⟩,⟨⟨(R u80 Z788 80),(R Z5150 u84 84),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R (R u38 Z1950 38) u54 54),Z5835,(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨Z2770,(R Z7088 u99 99),Z2770,Z2770⟩,Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4174 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,(R Z5423 u93 93),Z1105,Z1105⟩,⟨(R Z2237 u99 99),(R Z6456 u28 28),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7548 u99 99),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4907 u84 84) u93 93),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1361,(R Z5561 u93 93),Z1361,Z1361⟩,⟨(R u126 Z2386 126),(R Z6741 u99 99),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3326,(R Z7732 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z5033,(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1746,Z5764,Z1746,Z1746⟩,⟨(R (R Z2586 u52 52) u54 54),Z6877,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3575,(R (R Z7828 u52 52) u99 99),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z849 65),(R Z5170 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2019 71),Z5964,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2852,(R Z7145 u99 99),Z2852,Z2852⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3839,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z913 u84 84),(R Z5228 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u57 Z2095 57),Z6080,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2908,(R Z7241 u99 99),Z2908,Z2908⟩⟩,⟨⟨(R u38 Z267 38),(R Z4384 u93 93),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u71 Z1163 71),Z5474,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2271,Z6532,Z2271,Z2271⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z7603 u31 31) u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4956,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1464,(R Z5665 u100 100),Z1464,Z1464⟩,⟨(R Z2452 u127 127),(R Z6796 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3390,(R Z7754 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z669,(R Z5068 u84 84),Z669,Z669⟩,⟨Z1831,Z5794,Z1831,Z1831⟩,⟨(R Z2660 u99 99),Z6900,(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z976,Z5269,Z976,Z976⟩,⟨Z2151,(R Z6260 u31 31),Z2151,Z2151⟩,⟨Z2927,(R Z7288 u52 52),Z2927,Z2927⟩⟩,⟨⟨(R u71 Z320 71),(R Z4502 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1205,Z5495,Z1205,Z1205⟩,⟨(R Z2318 u61 61),(R Z6600 u31 31),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u62 Z3189 62),(R Z7648 u28 28),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z493,(R Z4977 u93 93),Z493,Z493⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5683 u100 100),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u80 Z2489 80),(R Z6840 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3452,(R (R Z7777 u31 31) u99 99),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5113 u84 84) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1922 u102 102),Z5819,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2732,(R Z6996 u28 28),Z2732,Z2732⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4081,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1075 u93 93),Z5292,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2188 u122 122),Z6408,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z2955 121),(R Z7513 u31 31),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4632,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),(R Z5544 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2354 62),Z6713,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3301 126),(R Z7705 u99 99),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z5018,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u65 Z1694 65),(R Z5703 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2538 121),Z6860,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3521,Z7804,Z3521,Z3521⟩⟩,⟨⟨(R u80 Z799 80),(R Z5154 u84 84),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u7 Z1986 7),Z5848,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2807 126),(R Z7100 u99 99),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3759⟩⟩,⟨⟨⟨Z160,(R Z4182 u84 84),Z160,Z160⟩,⟨Z1118,(R Z5444 u100 100),Z1118,Z1118⟩,⟨(R Z2241 u99 99),Z6476,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u57 Z3021 57),(R Z7568 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4914 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1369,(R Z5566 u93 93),Z1369,Z1369⟩,⟨Z2401,(R Z6746 u52 52),Z2401,Z2401⟩,⟨Z3337,(R (R Z7736 u28 28) u31 31),Z3337,Z3337⟩⟩,⟨⟨Z609,Z5038,Z609,Z609⟩,⟨(R (R Z1761 u100 100) u102 102),Z5769,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2599,(R Z6881 u52 52),Z2599,Z2599⟩,⟨Z3593,Z7839,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z856 65),(R Z5180 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u38 Z2041 38),Z5988,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2858,(R Z7150 u52 52),Z2858,Z2858⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,(R Z5232 u93 93),Z940,Z940⟩,⟨(R u121 Z2117 121),Z6124,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2912,(R Z7252 u28 28),Z2912,Z2912⟩⟩,⟨⟨Z294,(R Z4408 u93 93),Z294,Z294⟩,⟨(R u71 Z1171 71),Z5479,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u76 Z2278 76),(R Z6552 u28 28),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3102,(R Z7615 u99 99),Z3102,Z3102⟩⟩,⟨⟨(R u90 Z472 90),Z4962,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1472 u61 61),(R Z5669 u100 100),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2456,(R Z6808 u28 28),Z2456,Z2456⟩,⟨Z3417,(R Z7760 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z5090 u84 84) u100 100),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1842 u52 52),Z5799,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R Z2664 u99 99),Z6960,(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3656⟩⟩,⟨⟨⟨Z35,Z3880,Z35,Z35⟩,⟨Z1023,Z5275,Z1023,Z1023⟩,⟨Z2161,Z6273,Z2161,Z2161⟩,⟨(R u57 Z2933 57),(R (R Z7360 u28 28) u52 52),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4558,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1230 u84 84) u96 96),Z5504,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2326,(R Z6652 u99 99),Z2326,Z2326⟩,⟨(R u126 Z3195 126),Z7663,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4995 u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R Z5688 u100 100),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64)⟩,⟨(R u80 Z2495 80),(R Z6845 u28 28),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3495,(R Z7783 u31 31),Z3495,Z3495⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5131 u84 84) u100 100),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u38 Z1931 38),Z5824,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7005 u31 31),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4116,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,Z5299,Z1079,Z1079⟩,⟨Z2198,Z6420,Z2198,Z2198⟩,⟨(R u121 Z2959 121),(R (R Z7522 u28 28) u31 31),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4654,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u90 Z1328 90),(R Z5549 u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6725,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3317,(R Z7714 u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z582 76),Z5023,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1712,Z5755,Z1712,Z1712⟩,⟨(R u121 Z2547 121),(R Z6865 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3528,(R Z7815 u52 52),Z3528,Z3528⟩⟩,⟨⟨(R u1 Z814 1),(R Z5160 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1993 7),Z5860,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2825,(R Z7121 u99 99),Z2825,Z2825⟩,Z3775⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4248,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1126 u94 94),(R Z5449 u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2245,(R Z6493 u28 28),Z2245,Z2245⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7584,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z418 65),Z4922,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,(R Z5570 u93 93),Z1384,Z1384⟩,⟨Z2408,(R Z6754 u28 28),Z2408,Z2408⟩,⟨Z3352,(R (R Z7740 u28 28) u31 31),Z3352,Z3352⟩⟩,⟨⟨Z625,Z5043,Z625,Z625⟩,⟨Z1787,Z5775,Z1787,Z1787⟩,⟨(R Z2610 u122 122),Z6888,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3614,(R Z7849 u52 52),Z3614,Z3614⟩⟩,⟨⟨Z877,(R Z5187 u84 84),Z877,Z877⟩,⟨Z2055,Z6012,Z2055,Z2055⟩,⟨(R Z2873 u127 127),(R (R Z7156 u52 52) u99 99),(R Z2873 u127 127),(R Z2873 u127 127)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z961,(R Z5250 u100 100),Z961,Z961⟩,⟨(R u121 Z2125 121),Z6189,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2917,(R (R Z7258 u31 31) u99 99),Z2917,Z2917⟩⟩,⟨⟨(R Z298 u102 102),(R Z4480 u100 100),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1177,Z5484,Z1177,Z1177⟩,⟨(R u76 Z2287 76),(R Z6572 u31 31),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3117,Z7627,Z3117,Z3117⟩⟩,⟨⟨(R u76 Z479 76),(R Z4969 u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u62 Z1510 62),(R Z5674 u100 100),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z6816 u52 52),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3427,(R Z7765 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u80 Z689 80),(R Z5100 u84 84),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u38 Z1879 38),Z5805,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2697,(R Z6982 u28 28),Z2697,Z2697⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3884,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1046,Z5282,Z1046,Z1046⟩,⟨Z2173,Z6292,Z2173,Z2173⟩,⟨(R u57 Z2939 57),(R Z7366 u31 31),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4590,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z5524 u93 93) u100 100),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2339,(R Z6668 u52 52),Z2339,Z2339⟩,⟨(R u126 Z3202 126),(R Z7692 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4999 u100 100),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u1 Z1663 1),(R Z5693 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u80 Z2500 80),(R (R Z6849 u31 31) u99 99),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3503,(R Z7790 u31 31),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5135 u84 84) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u38 Z1942 38),Z5829,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2764,(R Z7032 u52 52),Z2764,Z2764⟩,Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4158 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1098 u54 54),Z5308,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2213,Z6436,Z2213,Z2213⟩,⟨(R u121 Z2963 121),(R Z7531 u31 31),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4704,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5555 u93 93),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6735,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3322,Z7723,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z586 76),Z5029,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1726,Z5759,Z1726,Z1726⟩,⟨Z2560,Z6870,Z2560,Z2560⟩,⟨Z3547,(R Z7823 u99 99),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z840 65),(R Z5166 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2007 71),Z5869,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 Z2834 63),(R Z7133 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4340,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),Z5465,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2253,Z6504,Z2253,Z2253⟩,⟨(R u121 Z3046 121),(R (R Z7590 u28 28) u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4928,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1390,(R Z5577 u93 93),Z1390,Z1390⟩,⟨Z2423,Z6759,Z2423,Z2423⟩,⟨Z3359,(R Z7744 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R Z646 u93 93),Z5052,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1791,Z5783,Z1791,Z1791⟩,⟨Z2630,(R Z6892 u31 31),Z2630,Z2630⟩,Z3618⟩,⟨⟨(R Z889 u26 26),(R Z5210 u100 100),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6032,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R Z2877 u127 127),Z7167,(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z3828⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35072 ok35072)
