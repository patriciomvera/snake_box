import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s29380 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144024265575612488) (lf 57349) (lf 57349)) (node (lf 11476983971) (lf 981896874993303628) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745223) (lf 6272613642368306118676) (lf 57730333745223) (lf 57730333745223)) (lf 9076870067985174806694)) (node (node (lf 1155211) (lf 8486313007608072929308) (lf 1155211) (lf 1155211)) (node (lf 26941055131685) (lf 1144046255204073558) (lf 26941055131685) (lf 26941055131685)) (node (lf 936861435992506508) (lf 8781505945485701529622) (lf 936861435992506508) (lf 936861435992506508)) (lf 62129789796432)) (node (node (lf 1543675923) (lf 9150666019036560490540) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 7305604282303086018568) (lf 12550824099) (lf 12550824099)) (node (lf 52232775720983) (lf 936849888703545382) (lf 52232775720983) (lf 52232775720983)) (lf 140203706269886)) (node (node (lf 102815008776339) (lf 8633977048683239768122) (lf 102815008776339) (lf 102815008776339)) (node (lf 13356277955) (lf 6272559594774731063308) (lf 13356277955) (lf 13356277955)) (node (lf 139652943790286) (lf 7969930296323065118788) (lf 139652943790286) (lf 139652943790286)) (lf 3342667))) (node (node (node (lf 1204359) (lf 119852807929867) (lf 1204359) (lf 1204359)) (node (lf 12148056197) (lf 9371999943915899535436) (lf 12148056197) (lf 12148056197)) (node (lf 119311039013063) (lf 101165002719252) (lf 119311039013063) (lf 119311039013063)) (lf 61030076801099)) (node (node (lf 7526974222789667537028) (lf 954848888681562140) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433647) (lf 8855491123045232099428) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 972859989864153110) (lf 13893198023) (lf 13893198023)) (lf 64877763379250)) (node (node (lf 3557007381) (lf 9371846808334429126708) (lf 3557007381) (lf 3557007381)) (node (lf 64875347197990) (lf 7453232278088559411208) (lf 64875347197990) (lf 64875347197990)) (node (lf 5973385289) (lf 891813892698193962) (lf 5973385289) (lf 5973385289)) (lf 3244301)) (node (node (lf 17594132365324) (lf 8043699260418551283784) (lf 17594132365324) (lf 17594132365324)) (node (lf 46734412128261) (lf 7453160222693544607756) (lf 46734412128261) (lf 46734412128261)) (node (lf 6913040483) (lf 8781623070961850581072) (lf 6913040483) (lf 6913040483)) (lf 3285391))) (node (node (node (lf 2483134469) (lf 1117012563684425818) (lf 2483134469) (lf 2483134469)) (node (lf 11879637129) (lf 8486529211176512684116) (lf 11879637129) (lf 11879637129)) (node (lf 99740291179273090748661770) (lf 972858890352525332) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 69826572574823)) (node (node (lf 1433739) (lf 9371972895929856196636) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 828739306377019400) (lf 12819226795) (lf 12819226795)) (node (lf 132505178579145) (lf 999900282681540634) (lf 132505178579145) (lf 132505178579145)) (lf 7986798679)) (node (node (lf 954862087519248516) (lf 981883680853770292) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 104466155454634) (lf 1071957875511640072) (lf 104466155454634) (lf 104466155454634)) (node (lf 52232909840411) (lf 7969930285327948841008) (lf 52232909840411) (lf 52232909840411)) (lf 3178789)) (node (node (lf 2080595991) (lf 1026930672914841672) (lf 2080595991) (lf 2080595991)) (node (lf 125908377247941) (lf 7453250294686092181516) (lf 125908377247941) (lf 125908377247941)) (lf 57731139018789) (lf 1116978478823964700))) (node (node (node (lf 581639) (lf 1144040758518464614) (lf 581639) (lf 581639)) (node (lf 90067113590792198824411146) (lf 1053962166686400598) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 828755799991205910) (lf 44535388921869) (lf 44535388921869)) (lf 131407411994799)) (node (node (lf 5435957257) (lf 9371846803936382615596) (lf 5435957257) (lf 5435957257)) (node (lf 11879686289) (lf 5903633718300100444168) (lf 11879686289) (lf 11879686289)) (node (lf 14698569923) (lf 972865487422292000) (lf 14698569923) (lf 14698569923)) (lf 136905708208312)) (node (node (lf 5972860937) (lf 9371972909123995729972) (lf 5972860937) (lf 5972860937)) (node (lf 1144019321196232862) (lf 8781541966586139164680) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1745101) (lf 936859785516154954) (lf 1745101) (lf 1745101)) (lf 3326257)) (node (node (lf 8191210140627843104918) (lf 9371972920119112007752) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 127007083520195) (lf 8191327223218675843084) (lf 127007083520195) (lf 127007083520195)) (lf 57731273252903) (lf 1144013270459334708)))) (node (node (node (node (lf 548869) (lf 116557292945492) (lf 548869) (lf 548869)) (node (lf 29140078338083) (lf 1144026463994560588) (lf 29140078338083) (lf 29140078338083)) (node (lf 57729796874309) (lf 7969714097152671875092) (lf 57729796874309) (lf 57729796874309)) (lf 66528037642343)) (node (node (lf 1155085) (lf 7379535384781250838556) (lf 1155085) (lf 1155085)) (node (lf 26391299309604) (lf 9371972930014716657754) (lf 26391299309604) (lf 26391299309604)) (node (lf 6376005711) (lf 7453376400973216923670) (lf 6376005711) (lf 6376005711)) (lf 132507191877809)) (node (node (lf 10403094675) (lf 8412553066105004310580) (lf 10403094675) (lf 10403094675)) (node (lf 3557179428) (lf 828750301493461000) (lf 3557179428) (lf 3557179428)) (node (lf 4353854988144777773126) (lf 1071957877524906022) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3195139)) (node (node (lf 6862900449933387776138) (lf 9150539925943575281722) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13624729795) (lf 7231790286609372577804) (lf 13624729795) (lf 13624729795)) (node (lf 139652943691934) (lf 7969903275824812474438) (lf 139652943691934) (lf 139652943691934)) (lf 3293521))) (node (node (node (lf 1335435) (lf 126453166162006) (lf 1335435) (lf 1335435)) (node (lf 125905692565637) (lf 1026937269984608340) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455598217) (lf 7453367392674450538516) (lf 114912455598217) (lf 114912455598217)) (lf 58830449360938)) (node (node (lf 253969) (lf 9371900838335818137628) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 9372063007504822370404) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 6272613645666841002010) (lf 16040714439) (lf 16040714439)) (lf 1859795)) (node (node (lf 46732801187861) (lf 8633995059783214399540) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622837) (lf 828755799051681800) (lf 16711622837) (lf 16711622837)) (node (lf 8120901705) (lf 101166479114282) (lf 8120901705) (lf 8120901705)) (lf 3162383)) (node (node (lf 86322065875085) (lf 8855355999663247949896) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681115943860034904068) (lf 6272586616372495335436) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7181459523) (lf 8781650096957661364312) (lf 7181459523) (lf 7181459523)) (lf 3187075))) (node (node (node (lf 10000343173) (lf 1035953267949748324) (lf 10000343173) (lf 10000343173)) (node (lf 12416491657) (lf 9371972926716181774420) (lf 12416491657) (lf 12416491657)) (node (lf 129206375243971) (lf 828750302432985110) (lf 129206375243971) (lf 129206375243971)) (lf 110621361578709332299202606)) (node (node (lf 1695879) (lf 9371981903129110954012) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 7674476113383164837896) (lf 16040583343) (lf 16040583343)) (node (lf 1080978823360118984) (lf 828752502127362080) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 16712130791)) (node (node (lf 86871553228934) (lf 1080962874132316212) (lf 86871553228934) (lf 86871553228934)) (node (lf 855786745484361882) (lf 8781505937789120135176) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 51683154018330) (lf 999903583229689918) (lf 51683154018330) (lf 51683154018330)) (lf 3211559)) (node (node (lf 6375596055) (lf 1117002666804428872) (lf 6375596055) (lf 6375596055)) (node (lf 7822338331541218279556) (lf 7010555458514021908492) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 57181383196708) (lf 1116987274916986924))) (node (node (node (lf 1630343) (lf 1117024657037197319) (lf 1630343) (lf 1630343)) (node (lf 129204361732267) (lf 1053967664244621398) (lf 129204361732267) (lf 129204361732267)) (node (lf 43985633099788) (lf 792716004769005590) (lf 43985633099788) (lf 43985633099788)) (lf 140203773452463)) (node (node (lf 9731940489) (lf 9150539918246993887276) (lf 9731940489) (lf 9731940489)) (node (lf 132503030833297) (lf 828744803935240200) (lf 132503030833297) (lf 132503030833297)) (node (lf 46734814781461) (lf 828759099465662500) (lf 46734814781461) (lf 46734814781461)) (lf 69826438225983)) (node (node (lf 1269787) (lf 9371981916323250487348) (lf 1269787) (lf 1269787)) (node (lf 12416589985) (lf 8191291192222633558024) (lf 12416589985) (lf 12416589985)) (node (lf 1826911) (lf 999913478834339920) (lf 1826911) (lf 1826911)) (lf 3178821)) (node (node (lf 10805813393) (lf 9371981927318366765128) (lf 10805813393) (lf 10805813393)) (node (lf 8486430125394151096454) (lf 828744804740546580) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 131407143526599) (lf 1116994971498381370)))) (node (node (node (node (lf 548899) (lf 981901273039798283) (lf 548899) (lf 548899)) (node (lf 11611185315) (lf 9371927886321861476428) (lf 11611185315) (lf 11611185315)) (node (lf 57729259970569) (lf 7969741118750436147220) (lf 57729259970569) (lf 57729259970569)) (lf 62129454227529)) (node (node (lf 81000834017446539126980612) (lf 8412616103305648078876) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 9150639022727563657306) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 891795196571336726) (lf 7449731147) (lf 7449731147)) (lf 132507124760752)) (node (node (lf 12013723795) (lf 7822320306140008218676) (lf 12013723795) (lf 12013723795)) (node (lf 99517816152213) (lf 720650714149552136) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106603593) (lf 8191291208715307974694) (lf 48934106603593) (lf 48934106603593)) (lf 3326211)) (node (node (lf 18143888236565) (lf 9150566947541339553850) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235375299) (lf 7969660049559096819724) (lf 15235375299) (lf 15235375299)) (node (lf 6376005665) (lf 8191327255104513048646) (lf 6376005665) (lf 6376005665)) (lf 3318163))) (node (node (node (lf 1597603) (lf 136347495612427) (lf 1597603) (lf 1597603)) (node (lf 11745419427) (lf 1117009263874195540) (lf 11745419427) (lf 11745419427)) (node (lf 936859236700815496) (lf 7674737328758622568468) (lf 936859236700815496) (lf 936859236700815496)) (lf 130857656139978)) (node (node (lf 647215) (lf 1080949679992782876) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 9372063008604333998182) (lf 4228243495) (lf 4228243495)) (node (lf 5436448841) (lf 7969714100451206758426) (lf 5436448841) (lf 5436448841)) (lf 2023543)) (node (node (lf 99516339626117) (lf 954862082821095476) (lf 99516339626117) (lf 99516339626117)) (node (lf 32439015923739) (lf 7231916385199915925512) (lf 32439015923739) (lf 32439015923739)) (node (lf 136903762026697) (lf 1071950177185366058) (lf 136903762026697) (lf 136903762026697)) (lf 3293455)) (node (node (lf 10805813389) (lf 8043735289215570313288) (lf 10805813389) (lf 10805813389)) (node (lf 117111747289283) (lf 828750301761896460) (lf 117111747289283) (lf 117111747289283)) (lf 15369789603) (lf 954848888546885643))) (node (node (node (lf 11074117765) (lf 1144039658738401380) (lf 11074117765) (lf 11074117765)) (node (lf 96768164659336) (lf 9371981933915436531796) (lf 96768164659336) (lf 96768164659336)) (node (lf 129207314768067) (lf 828752501456273430) (lf 129207314768067) (lf 129207314768067)) (lf 132507192090831)) (node (node (lf 7600842271574581133446) (lf 9372062967922403770396) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1369155862660497424) (lf 828743704423596040) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1080978823360086160) (lf 936849888300892192) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 66528440295513)) (node (node (lf 2214780949) (lf 8486484157588052852788) (lf 2214780949) (lf 2214780949)) (node (lf 11732696719070832476190) (lf 7969876220142187741192) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 122610245066955) (lf 972885284000301124) (lf 122610245066955) (lf 122610245066955)) (lf 3162411)) (node (node (lf 12819112095) (lf 8634058121173113978952) (lf 12819112095) (lf 12819112095)) (node (lf 8412670172896167501956) (lf 909828289194442764) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 125909249589412) (lf 98965106901044))) (node (node (node (lf 13490004101) (lf 1144050653854679160) (lf 13490004101) (lf 13490004101)) (node (lf 129205167055019) (lf 1053968763756265558) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027432139) (lf 936849887629803542) (lf 14027432139) (lf 14027432139)) (lf 9372026984762365821102)) (node (node (lf 10805715081) (lf 1144008871808516140) (lf 10805715081) (lf 10805715081)) (node (lf 16174686353) (lf 7453160220494521352200) (lf 16174686353) (lf 16174686353)) (node (lf 46734747664404) (lf 101166076461092) (lf 46734747664404) (lf 46734747664404)) (lf 69826371108926)) (node (node (lf 50031738707987) (lf 9150666023434607001652) (lf 50031738707987) (lf 50031738707987)) (node (lf 104465954111648) (lf 8781623031379431981064) (lf 104465954111648) (lf 104465954111648)) (node (lf 6376087583) (lf 1071975470918910040) (lf 6376087583) (lf 6376087583)) (lf 3162439)) (node (node (lf 2885984291) (lf 9150666034429723279432) (lf 2885984291) (lf 2885984291)) (node (lf 1646665) (lf 5903651739295679725588) (lf 1646665) (lf 1646665)) (lf 135805726941351) (lf 109960491614280)))) (node (node (node (node (lf 1204357) (lf 1117009264881107028) (lf 1204357) (lf 1204357)) (node (lf 125906229436579) (lf 8855473095452583051340) (lf 125906229436579) (lf 125906229436579)) (node (lf 57730333745161) (lf 882806691967041556) (lf 57730333745161) (lf 57730333745161)) (lf 13282160193960349040712)) (node (node (lf 95118293049477) (lf 9150485866255372320796) (lf 95118293049477) (lf 95118293049477)) (node (lf 792728653582860428) (lf 9372063002007264231514) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448523) (lf 8191264178321450680342) (lf 14027448523) (lf 14027448523)) (lf 974899)) (node (node (lf 7748434236364146507923) (lf 8486403092794760036404) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517749035156) (lf 828753600028393480) (lf 99517749035156) (lf 99517749035156)) (node (lf 8120901719) (lf 8781650069469870669862) (lf 8120901719) (lf 8120901719)) (lf 3293449)) (node (node (lf 144131132739452940) (lf 9150666026733141884986) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 46734412161093) (lf 5903633720499123699724) (lf 46734412161093) (lf 46734412161093)) (node (lf 6308888608) (lf 7969930299621600002122) (lf 6308888608) (lf 6308888608)) (lf 3309929))) (node (node (node (lf 1409359877) (lf 1035947767908483083) (lf 1409359877) (lf 1409359877)) (node (lf 11879637157) (lf 8634058127770183745620) (lf 11879637157) (lf 11879637157)) (node (lf 1663051) (lf 7674755343157132083220) (lf 1663051) (lf 1663051)) (lf 1071985919098699946)) (node (node (lf 1302673) (lf 9371927859933582409756) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 9372063014101892137072) (lf 11879702695) (lf 11879702695)) (node (lf 101553901283135817486237712) (lf 6493992588950267789338) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 991351)) (node (node (lf 954848892909928580) (lf 8634031088580233429044) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015911276715) (lf 936849886690279432) (lf 105015911276715) (lf 105015911276715)) (node (lf 136354006204616) (lf 999900284157935664) (lf 136354006204616) (lf 136354006204616)) (lf 3244315)) (node (node (lf 2214846491) (lf 8855392028460266979400) (lf 2214846491) (lf 2214846491)) (node (lf 125907840344261) (lf 828752500785184780) (lf 125907840344261) (lf 125907840344261)) (lf 15772442819) (lf 981870486713761803))) (node (node (node (lf 13221798021) (lf 1117019159478976519) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 9372026969911710318676) (lf 1400875) (lf 1400875)) (node (lf 8634058123378647646346) (lf 7969741119849947774998) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 140203907735759)) (node (node (lf 3288473613) (lf 8043681230626878980140) (lf 3288473613) (lf 3288473613)) (node (lf 1450159) (lf 7674512142180183867400) (lf 1450159) (lf 1450159)) (node (lf 6107603027) (lf 1071957877122252832) (lf 6107603027) (lf 6107603027)) (lf 8121024600)) (node (node (lf 5972959255) (lf 9371927873127721943092) (lf 5972959255) (lf 5972959255)) (node (lf 17114325167) (lf 7674737322161552801800) (lf 17114325167) (lf 17114325167)) (node (lf 999919527894007962) (lf 972886383511928902) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211569)) (node (node (lf 14966579355) (lf 8486529204579442917448) (lf 14966579355) (lf 14966579355)) (node (lf 98531217785703672605851654) (lf 7231979437793722482700) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 57731273482279) (lf 1053941278180196404))) (node (node (node (lf 106507) (lf 7379508363183486566428) (lf 106507) (lf 106507)) (node (lf 8633913991695816810634) (lf 1080992560946430038) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027432133) (lf 1071957876451164182) (lf 14027432133) (lf 14027432133)) (lf 62129856913489)) (node (node (lf 14027071633) (lf 9150611975841031946284) (lf 14027071633) (lf 14027071633)) (node (lf 483379) (lf 675614717875765256) (lf 483379) (lf 483379)) (node (lf 119311307415701) (lf 855785095410728998) (lf 119311307415701) (lf 119311307415701)) (lf 140203773386943)) (node (node (lf 102815008792731) (lf 7822320309438543102010) (lf 102815008792731) (lf 102815008792731)) (node (lf 5033730115) (lf 5682263784414951669772) (lf 5033730115) (lf 5033730115)) (node (lf 69825364451415) (lf 972881980096708670) (lf 69825364451415) (lf 69825364451415)) (lf 3342663)) (node (node (lf 11208532131) (lf 8486457149184428113996) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 6493947549655459119124) (lf 40136939708425) (lf 40136939708425)) (lf 1108016365720846502) (lf 1026930675532202056))))) (node (node (node (node (node (lf 90117) (lf 1117004866834595916) (lf 90117) (lf 90117)) (node (lf 12013887651) (lf 1026932871938097228) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 828750302298767380) (lf 48933166964745) (lf 48933166964745)) (lf 62129454243941)) (node (node (lf 1269899) (lf 8855247889082935050268) (lf 1269899) (lf 1269899)) (node (lf 26941055131661) (lf 1144050653250650198) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 7453367393773962166294) (lf 1695823) (lf 1695823)) (lf 62129789796400)) (node (node (lf 1812111379) (lf 9372062976718496792620) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 7969687068957837836296) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 972878685722574886) (lf 48934106488855) (lf 48934106488855)) (lf 1148553160883421374)) (node (node (lf 120407194820755) (lf 8855337977568157040698) (lf 120407194820755) (lf 120407194820755)) (node (lf 13624713411) (lf 6493920523659648335884) (lf 13624713411) (lf 13624713411)) (node (lf 122610177917086) (lf 936856481612562500) (lf 122610177917086) (lf 122610177917086)) (lf 3178833))) (node (node (node (lf 1335431) (lf 119856096297046) (lf 1335431) (lf 1335431)) (node (lf 15369412773) (lf 9150666036628746534988) (lf 15369412773) (lf 15369412773)) (node (lf 114912455614601) (lf 1071957876316946452) (lf 114912455614601) (lf 114912455614601)) (lf 61030076604459)) (node (node (lf 7527046280383705464964) (lf 8486457122796149047324) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 9150639028225121796196) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 999881587628425238) (lf 14966972619) (lf 14966972619)) (lf 2023651)) (node (node (lf 5704491029) (lf 7822338320538517733428) (lf 5704491029) (lf 5704491029)) (node (lf 64875347197974) (lf 7674593206973476683784) (lf 64875347197974) (lf 64875347197974)) (node (lf 8120901717) (lf 936849888971980842) (lf 8120901717) (lf 8120901717)) (lf 3260685)) (node (node (lf 88521223397525) (lf 8412634141893413404744) (lf 88521223397525) (lf 88521223397525)) (node (lf 97926090784102505085681668) (lf 7674521151578461880332) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181475939) (lf 999913473465630800) (lf 7181475939) (lf 7181475939)) (lf 3309935))) (node (node (node (lf 4630618117) (lf 1144034161180262490) (lf 4630618117) (lf 4630618117)) (node (lf 12416508041) (lf 8634103163766457532500) (lf 12416508041) (lf 12416508041)) (node (lf 99740291233317385855918090) (lf 828747003898052630) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 69826438324327)) (node (node (lf 1695883) (lf 8634112140179386712092) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 7231754255613330292744) (lf 16040452267) (lf 16040452267)) (node (lf 114912724066449) (lf 101165405372442) (lf 114912724066449) (lf 114912724066449)) (lf 974951)) (node (node (lf 253975) (lf 1026919677798563892) (lf 253975) (lf 253975)) (node (lf 104466155454618) (lf 7305766411889671651336) (lf 104466155454618) (lf 104466155454618)) (node (lf 50033349713947) (lf 8191327243009885143088) (lf 50033349713947) (lf 50033349713947)) (lf 3195173)) (node (node (lf 4228112411) (lf 1035937872303800392) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311429) (lf 7969759128750899150860) (lf 125907840311429) (lf 125907840311429)) (lf 57181383442500) (lf 1144000076588236828))) (node (node (node (lf 1122439) (lf 1117021359777448042) (lf 1122439) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 1080983764853276758) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 8191120063133374562326) (lf 42336231399437) (lf 42336231399437)) (lf 140203773485263)) (node (node (lf 3288604689) (lf 918828887755554860) (lf 3288604689) (lf 3288604689)) (node (lf 16174686381) (lf 6124994647185017716744) (lf 16174686381) (lf 16174686381)) (node (lf 14698569875) (lf 828753601907441700) (lf 14698569875) (lf 14698569875)) (lf 136905708208312)) (node (node (lf 5972959241) (lf 8634112153373526245428) (lf 5972959241) (lf 5972959241)) (node (lf 12819308721) (lf 7674755336560062316552) (lf 12819308721) (lf 12819308721)) (node (lf 1745053) (lf 999910180299456586) (lf 1745053) (lf 1745053)) (lf 3244351)) (node (node (lf 1318945) (lf 8634112164368642523208) (lf 1318945) (lf 1318945)) (node (lf 127007486189767) (lf 1071933684510949388) (lf 127007486189767) (lf 127007486189767)) (lf 61029808136231) (lf 102263910219834)))) (node (node (node (node (lf 286731) (lf 116554004594699) (lf 286731) (lf 286731)) (node (lf 55528894341157) (lf 8486484170782192386124) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120437257) (lf 8191075026037589147668) (lf 44535120437257) (lf 44535120437257)) (lf 62129454243913)) (node (node (lf 42334217805837) (lf 9150422815860589019164) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741830492172) (lf 9150621008329054142554) (lf 24741830492172) (lf 24741830492172)) (node (lf 7449747535) (lf 7674737329858134196246) (lf 7449747535) (lf 7449747535)) (lf 16175186128)) (node (node (lf 12013707411) (lf 8633913994989921583156) (lf 12013707411) (lf 12013707411)) (node (lf 3557179412) (lf 7231844327605877866504) (lf 3557179412) (lf 3557179412)) (node (lf 4353854988144777773078) (lf 7969876236634862157862) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3227907)) (node (node (lf 8043492070650799079562) (lf 1053944574500323386) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161600707) (lf 7305577262904345001996) (lf 14161600707) (lf 14161600707)) (node (lf 1144036915530023070) (lf 7969930297422576746566) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3342673))) (node (node (node (lf 1597579) (lf 128651921014870) (lf 1597579) (lf 1597579)) (node (lf 125906229436549) (lf 1035944469373567060) (lf 125906229436549) (lf 125906229436549)) (node (lf 119310502109321) (lf 7674728321559367811092) (lf 119310502109321) (lf 119310502109321)) (lf 131407411962059)) (node (node (lf 385035) (lf 981870486714236956) (lf 385035) (lf 385035)) (node (lf 3154468903) (lf 9150639029324633423974) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 6493974574551758274586) (lf 16040845519) (lf 16040845519)) (lf 1859763)) (node (node (lf 46732801122309) (lf 8855355988668131672116) (lf 46732801122309) (lf 46732801122309)) (node (lf 2039993) (lf 7010528434717234380808) (lf 2039993) (lf 2039993)) (node (lf 729161) (lf 7231979454286396899370) (lf 729161) (lf 729161)) (lf 3211535)) (node (node (lf 10537361557) (lf 9150503904843137646664) (lf 10537361557) (lf 10537361557)) (node (lf 112713432342723) (lf 828747003226963980) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504023779) (lf 1071975465952804952) (lf 15504023779) (lf 15504023779)) (lf 3219847))) (node (node (node (lf 11074084997) (lf 1080989263955099748) (lf 11074084997) (lf 11074084997)) (node (lf 12416589961) (lf 8634112170965712289876) (lf 12416589961) (lf 12416589961)) (node (lf 129207314784459) (lf 7305631311597431685142) (lf 129207314784459) (lf 129207314784459)) (lf 110621361574202983892762670)) (node (node (lf 1433759) (lf 9150638988642703196188) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 7969624018563054534664) (lf 1450033) (lf 1450033)) (node (lf 941365585509941392) (lf 828753601639006240) (lf 941365585509941392) (lf 941365585509941392)) (lf 17114783975)) (node (node (lf 86871553228934) (lf 1116991671688151092) (lf 86871553228934) (lf 86871553228934)) (node (lf 1564735) (lf 7305793433487435923464) (lf 1564735) (lf 1564735)) (node (lf 50033282596890) (lf 104465953521726) (lf 50033282596890) (lf 50033282596890)) (lf 3227943)) (node (node (lf 6375858207) (lf 1144024264971305032) (lf 6375858207) (lf 6375858207)) (node (lf 8412634141899923931268) (lf 7969786150348663422988) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 125909316706469) (lf 837768495797583924))) (node (node (node (lf 1122313) (lf 1117024658043895920) (lf 1122313) (lf 1122313)) (node (lf 129204227498147) (lf 1080989262411497558) (lf 129204227498147) (lf 129204227498147)) (node (lf 42336164282380) (lf 882806692101259286) (lf 42336164282380) (lf 42336164282380)) (lf 9372026984762366017742)) (node (node (lf 10805715085) (lf 981879282807259180) (lf 10805715085) (lf 10805715085)) (node (lf 1450129) (lf 7010438362724686807048) (lf 1450129) (lf 1450129)) (node (lf 48933972254741) (lf 7969786163542802956324) (lf 48933972254741) (lf 48933972254741)) (lf 69826908110942)) (node (node (lf 32437673631771) (lf 8855491096656953032756) (lf 32437673631771) (lf 32437673631771)) (node (lf 12752191664) (lf 936823496263729160) (lf 12752191664) (lf 12752191664)) (node (lf 6376087639) (lf 114361558171728) (lf 6376087639) (lf 6376087639)) (lf 3195205)) (node (node (lf 88521290514576) (lf 8855491107652069310536) (lf 88521290514576) (lf 88521290514576)) (node (lf 1035937878814244998) (lf 7010438369321756573716) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 131407143526567) (lf 1144016569262653498)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035944471588290644) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148056227) (lf 8486529206778466173004) (lf 12148056227) (lf 12148056227)) (node (lf 57730333810761) (lf 8191102047635353419796) (lf 57730333810761) (lf 57730333810761)) (lf 66527500738633)) (node (node (lf 95117487743109) (lf 8486403079600620503068) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119232770189) (lf 9371999951612480929882) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 8781541974282720559126) (lf 6375989319) (lf 6375989319)) (lf 16174940336)) (node (node (lf 14161207443) (lf 900818887292551220) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 8191093033839028895752) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426882133) (lf 8191327237512327004198) (lf 66526426882133) (lf 66526426882133)) (lf 3178761)) (node (node (lf 18143888236557) (lf 9150611983537613340730) (lf 18143888236557) (lf 18143888236557)) (node (lf 8338874188302428700867) (lf 8191020978444014092300) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 5973352481) (lf 972886378143219782) (lf 5973352481) (lf 5973352481)) (lf 3342687))) (node (node (node (lf 7158066364012550996100) (lf 136348770959446) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503515811) (lf 1144030862041071700) (lf 15503515811) (lf 15503515811)) (node (lf 972888033719779464) (lf 7969885233938512265236) (lf 972888033719779464) (lf 972888033719779464)) (lf 130857656139946)) (node (node (lf 81605370723245044590002182) (lf 1116978477548617756) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 9150666053121420951658) (lf 7449468967) (lf 7449468967)) (node (lf 62127843418185) (lf 8191075029336124031002) (lf 62127843418185) (lf 62127843418185)) (lf 8523817079)) (node (node (lf 117110136348821) (lf 8043735278220454035508) (lf 117110136348821) (lf 117110136348821)) (node (lf 34088820293674) (lf 882806691161735176) (lf 34088820293674) (lf 34088820293674)) (node (lf 136354006204616) (lf 891813893100847152) (lf 136354006204616) (lf 136354006204616)) (lf 3326223)) (node (node (lf 10537312397) (lf 8412670170690432434248) (lf 10537312397) (lf 10537312397)) (node (lf 125907840311491) (lf 7453205258689818394636) (lf 125907840311491) (lf 125907840311491)) (lf 15772475619) (lf 85770967367708))) (node (node (node (lf 13221601413) (lf 1053968765970890854) (lf 13221601413) (lf 13221601413)) (node (lf 101166211170440) (lf 8855491114249139077204) (lf 101166211170440) (lf 101166211170440)) (node (lf 8043708269824413548682) (lf 828753600967917590) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 132507192090799)) (node (node (lf 1187857) (lf 9150395803058917769260) (lf 1187857) (lf 1187857)) (node (lf 1369155862660481040) (lf 7010429355525432049672) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1080978823225868432) (lf 972878685319921696) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 66528373178456)) (node (node (lf 1543675913) (lf 8634058110177997701172) (lf 1543675913) (lf 1543675913)) (node (lf 12819325103) (lf 882780300735184904) (lf 12819325103) (lf 12819325103)) (node (lf 122610245066907) (lf 107764488405060) (lf 122610245066907) (lf 122610245066907)) (lf 3195179)) (node (node (lf 14966595743) (lf 8855419050058031251528) (lf 14966595743) (lf 14966595743)) (node (lf 1630279) (lf 936849886958714892) (lf 1630279) (lf 1630279)) (lf 125909249589412) (lf 98961818288139))) (node (node (node (lf 13490069641) (lf 1144050654123114616) (lf 13490069641) (lf 13490069641)) (node (lf 129205167022243) (lf 1080990361923141718) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912724082829) (lf 972878684648833046) (lf 114912724082829) (lf 114912724082829)) (lf 9372026984762097385646)) (node (node (lf 11879456905) (lf 8634058105779951190060) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 7674521149379438624776) (lf 1466419) (lf 1466419)) (node (lf 48384216432660) (lf 1071946878650482724) (lf 48384216432660) (lf 48384216432660)) (lf 140204310388959)) (node (node (lf 85231410240267290920763402) (lf 9372026952319524274228) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12349472928) (lf 999873891047030792) (lf 12349472928) (lf 12349472928)) (node (lf 8523604055) (lf 122058139566174) (lf 8523604055) (lf 8523604055)) (lf 3211591)) (node (node (lf 3422855203) (lf 9372026963314640552008) (lf 3422855203) (lf 3422855203)) (node (lf 44535120453701) (lf 6051225691885624573972) (lf 44535120453701) (lf 44535120453701)) (lf 131407143297191) (lf 981894678989979720)))) (node (node (node (node (lf 1335429) (lf 1117009265149542484) (lf 1335429) (lf 1335429)) (node (lf 12148121765) (lf 9150621000632472748108) (lf 12148121765) (lf 12148121765)) (node (lf 114912455614661) (lf 891813891221798932) (lf 114912455614661) (lf 114912455614661)) (lf 13282196226605860044872)) (node (node (lf 112711552835717) (lf 9371846795140289593372) (lf 112711552835717) (lf 112711552835717)) (node (lf 96768634470540) (lf 8855473108646722584676) (lf 96768634470540) (lf 96768634470540)) (node (lf 14027448519) (lf 7969930271034297679894) (lf 14027448519) (lf 14027448519)) (lf 811091)) (node (node (lf 1220629) (lf 8633977045384704884788) (lf 1220629) (lf 1220629)) (node (lf 101167217803412) (lf 7010510420318724866056) (lf 101167217803412) (lf 101167217803412)) (node (lf 729175) (lf 1071947978162110502) (lf 729175) (lf 729175)) (lf 3326217)) (node (node (lf 17594132414484) (lf 9372062984415078187066) (lf 17594132414484) (lf 17594132414484)) (node (lf 55530505183301) (lf 6493929530858903093260) (lf 55530505183301) (lf 55530505183301)) (node (lf 51682952740896) (lf 8191327257303536304202) (lf 51682952740896) (lf 51682952740896)) (lf 3342697))) (node (node (node (lf 2483101701) (lf 1053962168632688730) (lf 2483101701) (lf 2483101701)) (node (lf 12416508069) (lf 8855419056655101018196) (lf 12416508069) (lf 12416508069)) (node (lf 58829174317131) (lf 7969930269934786052116) (lf 58829174317131) (lf 58829174317131)) (lf 1957999)) (node (node (lf 1433745) (lf 8486529180390187106332) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 5460866824533992112136) (lf 12819243183) (lf 12819243183)) (node (lf 114912858317001) (lf 828753601236353050) (lf 114912858317001) (lf 114912858317001)) (lf 8523800679)) (node (node (lf 954862087519248530) (lf 8855392017465150701620) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105015911276699) (lf 972878683709308936) (lf 105015911276699) (lf 105015911276699)) (node (lf 16644776136) (lf 101166881767472) (lf 16644776136) (lf 16644776136)) (lf 3277083)) (node (node (lf 2214846487) (lf 9150539933640156676168) (lf 2214846487) (lf 2214846487)) (node (lf 125908377215173) (lf 7969732107153134878732) (lf 125908377215173) (lf 125908377215173)) (lf 15772442787) (lf 1035913685262712860))) (node (node (node (lf 73735) (lf 1117019160485757030) (lf 73735) (lf 73735)) (node (lf 58827831877675) (lf 9372062998708729348180) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058124478159274122) (lf 8191102048734865047574) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 140203907735727)) (node (node (lf 5435957261) (lf 8412616112101741101100) (lf 5435957261) (lf 5435957261)) (node (lf 16174686383) (lf 7969660047360073564168) (lf 16174686383) (lf 16174686383)) (node (lf 6107619411) (lf 7969876233336327274528) (lf 6107619411) (lf 6107619411)) (lf 136905775325369)) (node (node (lf 5972877321) (lf 8486529193584326639668) (lf 5972877321) (lf 5972877321)) (node (lf 17114325151) (lf 7969885227341442498568) (lf 17114325151) (lf 17114325151)) (node (lf 1794261) (lf 999907981276201030) (lf 1794261) (lf 1794261)) (lf 3244337)) (node (node (lf 12819095703) (lf 8634103157169387765832) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821735768226848774) (lf 7969876222341210996748) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 61029942616135) (lf 1116991671687872519))) (node (node (node (lf 221195) (lf 7822230220953321111580) (lf 221195) (lf 221195)) (node (lf 8633913990596238000266) (lf 1117021358502264918) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724033677) (lf 7305766419586253045782) (lf 114912724033677) (lf 114912724033677)) (lf 62129856913457)) (node (node (lf 14027202705) (lf 8855473077860397006892) (lf 14027202705) (lf 14027202705)) (node (lf 12550840499) (lf 8781325793804024987656) (lf 12550840499) (lf 12550840499)) (node (lf 14295802005) (lf 882806693175001126) (lf 14295802005) (lf 14295802005)) (lf 140204243271902)) (node (node (lf 102814874558611) (lf 900822185827434554) (lf 102814874558611) (lf 102814874558611)) (node (lf 6644342851) (lf 5903624713299868942348) (lf 6644342851) (lf 6644342851)) (node (lf 105785658223678075989245982) (lf 7674737355146901635140) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3195211)) (node (node (lf 11476967587) (lf 8634031101774372962380) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852103) (lf 7305604288900155785236) (lf 48933703852103) (lf 48933703852103)) (lf 1071983720075411622) (lf 1035937874518523976))))) (node (node (node (node (node (lf 155653) (lf 1117004867103031372) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 1035940071327055948) (lf 15235113123) (lf 15235113123)) (node (lf 57729259986953) (lf 7305631310497920057364) (lf 57729259986953) (lf 57729259986953)) (lf 66527500755045)) (node (node (lf 1400971) (lf 9150395794262824747036) (lf 1400971) (lf 1400971)) (node (lf 24741897609229) (lf 8634103167064992415834) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 7674728322658879438870) (lf 5436465227) (lf 5436465227)) (lf 62129789599792)) (node (node (lf 1812127763) (lf 7379535397975390371892) (lf 1812127763) (lf 1812127763)) (node (lf 837768498751226002) (lf 693629116385280008) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 47834326425623) (lf 999900283486847014) (lf 47834326425623) (lf 47834326425623)) (lf 3162371)) (node (node (lf 120409073901723) (lf 9150485882748046737466) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161584323) (lf 828743704692031500) (lf 14161584323) (lf 14161584323)) (node (lf 139652943790238) (lf 972885278631592004) (lf 139652943790238) (lf 139652943790238)) (lf 3211601))) (node (node (node (lf 1597575) (lf 125353386082390) (lf 1597575) (lf 1597575)) (node (lf 15369281669) (lf 9372062994310682837068) (lf 15369281669) (lf 15369281669)) (node (lf 119310502125705) (lf 7969849205141493235732) (lf 119310502125705) (lf 119310502125705)) (lf 60480320979018)) (node (node (lf 7527046286980976582794) (lf 8855392004271011168284) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719399) (lf 9150666049822886068324) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 1071939182069088278) (lf 16040714443) (lf 16040714443)) (lf 2023635)) (node (node (lf 5704687637) (lf 918833285802065972) (lf 5704687637) (lf 5704687637)) (node (lf 1515701) (lf 8191102041038283653128) (lf 1515701) (lf 1515701)) (node (lf 729173) (lf 972878685991010346) (lf 729173) (lf 729173)) (lf 3293453)) (node (node (lf 88521223397517) (lf 8486421118188385828936) (lf 88521223397517) (lf 88521223397517)) (node (lf 97926681079912863791333380) (lf 5903651734897633214476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181492323) (lf 1071971067906293840) (lf 7181492323) (lf 7181492323)) (lf 3342703))) (node (node (node (lf 4630814725) (lf 1144034161448697946) (lf 4630814725) (lf 4630814725)) (node (lf 12416589989) (lf 8855464092651374805076) (lf 12416589989) (lf 12416589989)) (node (lf 99740291233317385788735498) (lf 7969687076654419230742) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 110621361578709332567834670)) (node (node (lf 1302663) (lf 8855473069064303984668) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 7305541231908302716936) (lf 12819226791) (lf 12819226791)) (node (lf 132505178579089) (lf 7969903251635556663322) (lf 132505178579089) (lf 132505178579089)) (lf 974935)) (node (node (lf 712727) (lf 1035926877187522612) (lf 712727) (lf 712727)) (node (lf 104466155389082) (lf 7453340364479616499720) (lf 104466155389082) (lf 104466155389082)) (node (lf 51683154083914) (lf 972874283515314224) (lf 51683154083914) (lf 51683154083914)) (lf 3227941)) (node (node (lf 6375596059) (lf 1053952271081717832) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182341) (lf 8191120057635816423436) (lf 125908377182341) (lf 125908377182341)) (lf 57181383442468) (lf 900814488306286599))) (node (node (node (lf 1237127) (lf 1144042957273284714) (lf 1237127) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 1117012562409111638) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388872717) (lf 828759098526138390) (lf 44535388872717) (lf 44535388872717)) (lf 140203773485231)) (node (node (lf 5436088337) (lf 9150503889449974857772) (lf 5436088337) (lf 5436088337)) (node (lf 11879686289) (lf 6272568599774962565128) (lf 11879686289) (lf 11879686289)) (node (lf 981901281160872082) (lf 828755800930730020) (lf 981901281160872082) (lf 981901281160872082)) (lf 16711876792)) (node (node (lf 48380659286036) (lf 8855473082258443518004) (lf 48380659286036) (lf 48380659286036)) (node (lf 12819308705) (lf 7969903241739952013320) (lf 12819308705) (lf 12819308705)) (node (lf 1679517) (lf 111063023288394) (lf 1679517) (lf 1679517)) (lf 3277119)) (node (node (lf 270365) (lf 8855473093253559795784) (lf 270365) (lf 270365)) (node (lf 127007486173379) (lf 5903633724897170210836) (lf 127007486173379) (lf 127007486173379)) (lf 4353927054535982596166) (lf 1035930178205564986)))) (node (node (node (node (lf 548875) (lf 116557561380948) (lf 548875) (lf 548875)) (node (lf 10773348923200854310916) (lf 8634058123372137234508) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57730333745221) (lf 7969732111551181389844) (lf 57730333745221) (lf 57730333745221)) (lf 66527500755017)) (node (node (lf 80999653353768227677749252) (lf 7822320292945868685340) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26391299260428) (lf 9371981937213971415130) (lf 26391299260428) (lf 26391299260428)) (node (lf 5302214727) (lf 7969885235038023893014) (lf 5302214727) (lf 5302214727)) (lf 16175186096)) (node (node (lf 14161191059) (lf 9150422829054728552500) (lf 14161191059) (lf 14161191059)) (node (lf 29140413874196) (lf 7305631303900850290696) (lf 29140413874196) (lf 29140413874196)) (node (lf 1777753) (lf 8191246172719034187814) (lf 1777753) (lf 1777753)) (lf 3252619)) (node (node (lf 8043618172539877081226) (lf 1080966172667199546) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15235342531) (lf 7453151215494289850380) (lf 15235342531) (lf 15235342531)) (node (lf 6376071249) (lf 8191291226307494019142) (lf 6376071249) (lf 6376071249)) (lf 3211615))) (node (node (node (lf 1335443) (lf 131950455947350) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 1053958868151484500) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119311039013001) (lf 7969876226739257507860) (lf 119311039013001) (lf 119311039013001)) (lf 131407411765419)) (node (node (lf 385031) (lf 1035913683047989276) (lf 385031) (lf 385031)) (node (lf 4228243499) (lf 9150666050922397696102) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 828750302701420570) (lf 1712209) (lf 1712209)) (lf 1728691)) (node (node (lf 99516339626131) (lf 9150503893848021368884) (lf 99516339626131) (lf 99516339626131)) (node (lf 1531963) (lf 7305676339897124077576) (lf 1531963) (lf 1531963)) (node (lf 991321) (lf 7969903260431649685546) (lf 991321) (lf 991321)) (lf 3244303)) (node (node (lf 88521223348365) (lf 9371864833728054919240) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111478853827) (lf 7453178237092054122508) (lf 117111478853827) (lf 117111478853827)) (node (lf 15772459235) (lf 1071978764487688286) (lf 15772459235) (lf 15772459235)) (lf 136348502523915))) (node (node (node (lf 13221568645) (lf 1117018060974129252) (lf 13221568645) (lf 13221568645)) (node (lf 828759099600830600) (lf 8855473099850629562452) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 129206509461699) (lf 7969714098252183502870) (lf 129206509461699) (lf 129206509461699)) (lf 132507192090855)) (node (node (lf 1695903) (lf 9371999917527620468764) (lf 1695903) (lf 1695903)) (node (lf 1369121227842879504) (lf 5534689829625983565832) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 8855378520966094717072) (lf 891813892027105312) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 139654621749478)) (node (node (lf 10134634630) (lf 1144013269855027252) (lf 10134634630) (lf 10134634630)) (node (lf 8523341883) (lf 7453367386077380771848) (lf 8523341883) (lf 8523341883)) (node (lf 14967070923) (lf 909834889216999492) (lf 14967070923) (lf 14967070923)) (lf 3309863)) (node (node (lf 10805829787) (lf 8412697192288196706376) (lf 10805829787) (lf 10805829787)) (node (lf 8412670170696942895236) (lf 882806691430170636) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15369781444) (lf 918833289358835764))) (node (node (node (lf 4899020805) (lf 1117024658312331376) (lf 4899020805) (lf 4899020805)) (node (lf 129205167038635) (lf 1117018059967332438) (lf 129205167038635) (lf 129205167038635)) (node (lf 43985633050636) (lf 891813891356016662) (lf 43985633050636) (lf 43985633050636)) (lf 9372026984762366017710)) (node (node (lf 11879456909) (lf 1080958476085805100) (lf 11879456909) (lf 11879456909)) (node (lf 1974449) (lf 7231799291609604079624) (lf 1974449) (lf 1974449)) (node (lf 48384216547396) (lf 936849888569327652) (lf 48384216547396) (lf 48384216547396)) (lf 69826908110910)) (node (node (lf 50031738724379) (lf 9150639001836842729524) (lf 50031738724379) (lf 50031738724379)) (node (lf 12752191648) (lf 8191327221019652587528) (lf 12752191648) (lf 12752191648)) (node (lf 6376087631) (lf 999917876880851032) (lf 6376087631) (lf 6376087631)) (lf 3227973)) (node (node (lf 1335331) (lf 9150639012831959007304) (lf 1335331) (lf 1335331)) (node (lf 1035941177416278150) (lf 7969669061156398088212) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 127008828350631) (lf 954873081494143048)))) (node (node (node (node (lf 1106053) (lf 1035944469373550603) (lf 1106053) (lf 1106053)) (node (lf 15369281699) (lf 8855464088253328293964) (lf 15369281699) (lf 15369281699)) (node (lf 48933703852041) (lf 7969759133148945661972) (lf 48933703852041) (lf 48933703852041)) (lf 66528037642313)) (node (node (lf 95118293082253) (lf 8633977032190565351452) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390243469) (lf 9150666044325327929434) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 7674755344256643710998) (lf 7449731143) (lf 7449731143)) (lf 974947)) (node (node (lf 12013756563) (lf 8043681235024925491252) (lf 12013756563) (lf 12013756563)) (node (lf 101167217918116) (lf 6272640657369000624136) (lf 101167217918116) (lf 101167217918116)) (node (lf 5973401685) (lf 972868785957175334) (lf 5973401685) (lf 5973401685)) (lf 3211529)) (node (node (lf 15944730714125) (lf 8855473085556978401338) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 666609717644263436) (lf 1613893) (lf 1613893)) (node (lf 6308954192) (lf 999907975907491910) (lf 6308954192) (lf 6308954192)) (lf 3211625))) (node (node (node (lf 1089541) (lf 139647037456470) (lf 1089541) (lf 1089541)) (node (lf 15503581351) (lf 8412697198885266473044) (lf 15503581351) (lf 15503581351)) (node (lf 972891882211819656) (lf 8191246162823429537812) (lf 972891882211819656) (lf 972891882211819656)) (lf 130857655943338)) (node (node (lf 1187979) (lf 1144000075715493916) (lf 1187979) (lf 1187979)) (node (lf 7449600047) (lf 9372026982006338224234) (lf 7449600047) (lf 7449600047)) (node (lf 7583965261) (lf 720660609754202138) (lf 7583965261) (lf 7583965261)) (lf 8121147495)) (node (node (lf 117110136283269) (lf 8412670159695316156468) (lf 117110136283269) (lf 117110136283269)) (node (lf 34088820293658) (lf 891813890416492552) (lf 34088820293658) (lf 34088820293658)) (node (lf 14564360392) (lf 936849889374634032) (lf 14564360392) (lf 14564360392)) (lf 3162395)) (node (node (lf 720662262378037388) (lf 8486457146985404858440) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125908377182403) (lf 7969714092754625363980) (lf 125908377182403) (lf 125908377182403)) (lf 15504007363) (lf 85767678558219))) (node (node (node (lf 11074183301) (lf 1080990363466727526) (lf 11074183301) (lf 11074183301)) (node (lf 101166882275464) (lf 9150639019429028773972) (lf 101166882275464) (lf 101166882275464)) (node (lf 8634004080183119200394) (lf 7010510428015306260502) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 140203907735783)) (node (node (lf 1140957193) (lf 9150422824656682041388) (lf 1140957193) (lf 1140957193)) (node (lf 11879702701) (lf 7231790284410349322248) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 999900283084193824) (lf 1728595) (lf 1728595)) (lf 8121139304)) (node (node (lf 5972877333) (lf 8855419039062914973748) (lf 5972877333) (lf 5972877333)) (node (lf 12819325087) (lf 8781532959386884407304) (lf 12819325087) (lf 12819325087)) (node (lf 122610245001371) (lf 1071964475802632260) (lf 122610245001371) (lf 122610245001371)) (lf 3309867)) (node (node (lf 10671579287) (lf 9150566955237920948296) (lf 10671579287) (lf 10671579287)) (node (lf 56630687899719) (lf 972878683977744396) (lf 56630687899719) (lf 56630687899719)) (lf 15369535652) (lf 981883680853491723))) (node (node (node (lf 900799099506311300) (lf 7379472334386467536924) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 6862972516324592599178) (lf 1117019159478976598) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758980293) (lf 999900282413105174) (lf 13758980293) (lf 13758980293)) (lf 9372022478413690945710)) (node (node (lf 14026940553) (lf 9150566939844758159404) (lf 14026940553) (lf 14026940553)) (node (lf 434227) (lf 7969669054559328321544) (lf 434227) (lf 434227)) (node (lf 14564368581) (lf 828755801064947750) (lf 14564368581) (lf 14564368581)) (lf 140204310388927)) (node (node (lf 85232590831888008332066826) (lf 9372062981116543303732) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 1071931485487693832) (lf 1597507) (lf 1597507)) (node (lf 6376054815) (lf 1071978769453793374) (lf 6376054815) (lf 6376054815)) (lf 3227975)) (node (node (lf 6644080675) (lf 9372062992111659581512) (lf 6644080675) (lf 6644080675)) (node (lf 48933166964805) (lf 6125012668180596998164) (lf 48933166964805) (lf 48933166964805)) (lf 135805189808295) (lf 1026930672914726919)))) (node (node (node (node (lf 1597573) (lf 1144030862645379156) (lf 1597573) (lf 1597573)) (node (lf 11611185285) (lf 9371981929517390020684) (lf 11611185285) (lf 11611185285)) (node (lf 119310502125765) (lf 936849887495585812) (lf 119310502125765) (lf 119310502125765)) (lf 13282196226605860028488)) (node (node (lf 112711552966797) (lf 9150503880653881835548) (lf 112711552966797) (lf 112711552966797)) (node (lf 95119165653132) (lf 9150621013826612281444) (lf 95119165653132) (lf 95119165653132)) (node (lf 14966989007) (lf 936831192845123606) (lf 14966989007) (lf 14966989007)) (lf 811059)) (node (node (lf 46731190509587) (lf 8855337974269622157364) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228276263) (lf 7231871349203642138632) (lf 4228276263) (lf 4228276263)) (node (lf 5973401673) (lf 828759099868315690) (lf 5973401673) (lf 5973401673)) (lf 3178765)) (node (node (lf 17594132414476) (lf 7822338331533634011208) (lf 17594132414476) (lf 17594132414476)) (node (lf 55531042054213) (lf 828744804203675660) (lf 55531042054213) (lf 55531042054213)) (node (lf 5906235424) (lf 8781650089261079969866) (lf 5906235424) (lf 5906235424)) (lf 3162479))) (node (node (node (lf 4630585349) (lf 1117012563415990362) (lf 4630585349) (lf 4630585349)) (node (lf 11208532105) (lf 9150566961834990714964) (lf 11208532105) (lf 11208532105)) (node (lf 58829979623499) (lf 936830093333495828) (lf 58829979623499) (lf 58829979623499)) (lf 62129856929895)) (node (node (lf 1695889) (lf 8855464061865049227292) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 5534653800828964536328) (lf 16040468655) (lf 16040468655)) (node (lf 132505178595533) (lf 6494019610548032061466) (lf 132505178595533) (lf 132505178595533)) (lf 8523800663)) (node (node (lf 954862087049461892) (lf 9150539922645040398388) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015911211163) (lf 999900281473581064) (lf 105015911211163) (lf 105015911211163)) (node (lf 136354006204616) (lf 7231979457584931782704) (lf 136354006204616) (lf 136354006204616)) (lf 3293467)) (node (node (lf 4228128799) (lf 9371900862525073948744) (lf 4228128799) (lf 4228128799)) (node (lf 117111478853765) (lf 828753600296828940) (lf 117111478853765) (lf 117111478853765)) (lf 8634112179769926238370) (lf 1035913683047514123))) (node (node (node (lf 188423) (lf 1117019160754192486) (lf 188423) (lf 188423)) (node (lf 58827831894059) (lf 1026940568519524438) (lf 58827831894059) (lf 58827831894059)) (node (lf 1679437) (lf 747680008495218710) (lf 1679437) (lf 1679437)) (lf 140203773485287)) (node (node (lf 2214731785) (lf 8486403088396713525292) (lf 2214731785) (lf 2214731785)) (node (lf 16174686383) (lf 666607518621007880) (lf 16174686383) (lf 16174686383)) (node (lf 14295916739) (lf 882793494874718240) (lf 14295916739) (lf 14295916739)) (lf 16712122584)) (node (node (lf 2214764553) (lf 8855464075059188760628) (lf 2214764553) (lf 2214764553)) (node (lf 140200551866543) (lf 8191246156226359771144) (lf 140200551866543) (lf 140200551866543)) (node (lf 1794253) (lf 108864000032838) (lf 1794253) (lf 1794253)) (lf 3260721)) (node (node (lf 14966579351) (lf 8855464086054305038408) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768159698950) (lf 7969903243938975268876) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 61029942616103) (lf 1116991672695062580))) (node (node (node (lf 352267) (lf 810733700605444124) (lf 352267) (lf 352267)) (node (lf 8633913991695749628042) (lf 1144042956669141078) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027432077) (lf 7969849206241004863510) (lf 14027432077) (lf 14027432077)) (lf 62129856716849)) (node (node (lf 7674638256168252833928) (lf 9150620983040286703660) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12148170915) (lf 6125012661583527231496) (lf 12148170915) (lf 12148170915)) (node (lf 972894631594852500) (lf 891813892429758502) (lf 972894631594852500) (lf 972894631594852500)) (lf 140204243271870)) (node (node (lf 120407060603027) (lf 8043681238323460374586) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033746499) (lf 6051198665889813790732) (lf 5033746499) (lf 5033746499)) (node (lf 140202699612367) (lf 7969885260326791331908) (lf 140202699612367) (lf 140202699612367)) (lf 3244363)) (node (node (lf 12013838499) (lf 9150539935839179931724) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874311) (lf 6051252713483388846100) (lf 57729796874311) (lf 57729796874311)) (lf 1108012517094375590) (lf 1117002667811340360))))) (node (node (node (node (node (lf 286725) (lf 1144026464598868044) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 1117004865827684428) (lf 1351717) (lf 1351717)) (node (lf 48933703852101) (lf 7453205263087864905748) (lf 48933703852101) (lf 48933703852101)) (lf 57731273498697)) (node (node (lf 1663115) (lf 9371756723147742019612) (lf 1663115) (lf 1663115)) (node (lf 26941055082509) (lf 9150612001129799385178) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 882787997316579350) (lf 5436465223) (lf 5436465223)) (lf 62129386946608)) (node (node (lf 10134659219) (lf 7822257255745224917044) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 6125039683181291503624) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 101166210678822) (lf 52232641372183) (lf 52232641372183)) (lf 3187075)) (node (node (lf 120409073868947) (lf 9150503897146556252218) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235326147) (lf 7010429357724455305228) (lf 15235326147) (lf 15235326147)) (node (lf 1144036915530023070) (lf 1071964470836527172) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3244369))) (node (node (node (lf 1204363) (lf 126452897726550) (lf 1204363) (lf 1204363)) (node (lf 125906229502117) (lf 981901273039814740) (lf 125906229502117) (lf 125906229502117)) (node (lf 119311039013061) (lf 7305793440084505690132) (lf 119311039013061) (lf 119311039013061)) (lf 60480320978986)) (node (node (lf 7527046286980775231620) (lf 9150539909450900865052) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228259887) (lf 9372026978707803340900) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 6125039693076896153626) (lf 14966972615) (lf 14966972615)) (lf 2023603)) (node (node (lf 46731190509573) (lf 8043699249423435006004) (lf 46731190509573) (lf 46731190509573)) (node (lf 16711622837) (lf 8781397851398063046664) (lf 16711622837) (lf 16711622837)) (node (lf 8120901717) (lf 999900283755282474) (lf 8120901717) (lf 8120901717)) (lf 3326221)) (node (node (lf 10805813403) (lf 8633995070778330677320) (lf 10805813403) (lf 10805813403)) (node (lf 97926681115941660810297348) (lf 6051225687487578062860) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6913024035) (lf 999917871512141912) (lf 6913024035) (lf 6913024035)) (lf 3252619))) (node (node (node (lf 9463472261) (lf 1035953267681312868) (lf 9463472261) (lf 9463472261)) (node (lf 11879620745) (lf 9150611997831264501844) (lf 11879620745) (lf 11879620745)) (node (lf 113813212455107) (lf 6493974572352735019030) (lf 113813212455107) (lf 113813212455107)) (lf 110620845065368920025317422)) (node (node (lf 1433735) (lf 9150620974244193681436) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 7453115184498247565320) (lf 16040452263) (lf 16040452263)) (node (lf 132505178546321) (lf 972862188887408666) (lf 132505178546321) (lf 132505178546321)) (lf 17114800375)) (node (node (lf 5838659603) (lf 1053941275965440052) (lf 5838659603) (lf 5838659603)) (node (lf 102816283967642) (lf 7969849198544423469064) (lf 102816283967642) (lf 102816283967642)) (node (lf 51683154083866) (lf 8781623053369664536624) (lf 51683154083866) (lf 51683154083866)) (lf 3162407)) (node (node (lf 4228112407) (lf 1080973869248593992) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172896167502018) (lf 828759097855049740) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 55531914428452) (lf 1116987274648551468))) (node (node (node (lf 1368199) (lf 1144042957541720170) (lf 1368199) (lf 1368199)) (node (lf 102816082665643) (lf 1144034160575987798) (lf 102816082665643) (lf 102816082665643)) (node (lf 43985633099844) (lf 7969786155846221561878) (lf 43985633099844) (lf 43985633099844)) (lf 140203773452495)) (node (node (lf 5436219409) (lf 954857684774584364) (lf 5436219409) (lf 5436219409)) (node (lf 16174686381) (lf 6493929528659879837704) (lf 16174686381) (lf 16174686381)) (node (lf 1744981) (lf 7969759141945038684196) (lf 1744981) (lf 1744981)) (lf 2089087)) (node (node (lf 48380659269640) (lf 9150620987438333214772) (lf 48380659269640) (lf 48380659269640)) (node (lf 12819243169) (lf 7969930263337716285448) (lf 12819243169) (lf 12819243169)) (node (lf 119860996178076) (lf 972891881070067792) (lf 119860996178076) (lf 119860996178076)) (lf 3350935)) (node (node (lf 10805829789) (lf 9150620998433449492552) (lf 10805829789) (lf 10805829789)) (node (lf 927851487757353094) (lf 6051207677487115059220) (lf 927851487757353094) (lf 927851487757353094)) (lf 4353927054535982596134) (lf 1053944576715079738)))) (node (node (node (node (lf 286739) (lf 981901276059746388) (lf 286739) (lf 286739)) (node (lf 10773348927598900822020) (lf 9150566957436944203852) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48933166948361) (lf 828753600833699860) (lf 48933166948361) (lf 48933166948361)) (lf 66528037642341)) (node (node (lf 81000833945388945089052676) (lf 900805693153017884) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 8855491117547673960538) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 8191246163922941165590) (lf 6375989323) (lf 6375989323)) (lf 132507124760752)) (node (node (lf 10403111059) (lf 7527172400960118521908) (lf 10403111059) (lf 10403111059)) (node (lf 3557064724) (lf 7969714090555602108424) (lf 3557064724) (lf 3557064724)) (node (lf 5973401685) (lf 7969903258232626429990) (lf 5973401685) (lf 5973401685)) (lf 3318163)) (node (node (lf 1286173) (lf 1116994970223034426) (lf 1286173) (lf 1286173)) (node (lf 14161633475) (lf 7674512144379207122956) (lf 14161633475) (lf 14161633475)) (node (lf 6376071201) (lf 936857581124190278) (lf 6376071201) (lf 6376071201)) (lf 3244383))) (node (node (node (lf 1597587) (lf 136348502523990) (lf 1597587) (lf 1597587)) (node (lf 10847144907794593103878) (lf 1080980466318360660) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 972891882211819716) (lf 882786897804951572) (lf 972891882211819716) (lf 972891882211819716)) (lf 129207851638955)) (node (node (lf 647199) (lf 1053928081825906716) (lf 647199) (lf 647199)) (node (lf 7449468971) (lf 9372026979807314968678) (lf 7449468971) (lf 7449468971)) (node (lf 62127843434569) (lf 7453205266386399789082) (lf 62127843434569) (lf 62127843434569)) (lf 135255098540210)) (node (node (lf 117110136283283) (lf 9371864822732938641460) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638576050203) (lf 7969759126551875895304) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901705) (lf 8191327239711350259754) (lf 8120901705) (lf 8120901705)) (lf 3260687)) (node (node (lf 10805813397) (lf 954873077937373256) (lf 10805813397) (lf 10805813397)) (node (lf 125907571876035) (lf 6272613637970259607564) (lf 125907571876035) (lf 125907571876035)) (lf 15369789635) (lf 810733698323546123))) (node (node (node (lf 10000375941) (lf 1117018061242564708) (lf 10000375941) (lf 10000375941)) (node (lf 101166882275492) (lf 9150621005030519259220) (lf 101166882275492) (lf 101166882275492)) (node (lf 129207314800843) (lf 720658410730946582) (lf 129207314800843) (lf 129207314800843)) (lf 140203907735787)) (node (node (lf 1695919) (lf 9150666010240467468316) (lf 1695919) (lf 1695919)) (node (lf 11216124826914795126800) (lf 5903624711100845686792) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1080978823360118928) (lf 909828290536620064) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 2039929)) (node (node (lf 10604437638) (lf 8412697181293080428596) (lf 10604437638) (lf 10604437638)) (node (lf 8523341855) (lf 7674728314962298044424) (lf 8523341855) (lf 8523341855)) (node (lf 14698504347) (lf 936856486981271620) (lf 14698504347) (lf 14698504347)) (lf 3326247)) (node (node (lf 10805829783) (lf 8486484168583169130568) (lf 10805829783) (lf 10805829783)) (node (lf 8412670172895966150788) (lf 891813890684928012) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15369781412) (lf 954862082686615563))) (node (node (node (lf 9740205138888510980100) (lf 1144046255808168048) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129204361715875) (lf 1144039658134208598) (lf 129204361715875) (lf 129204361715875)) (node (lf 114912724082885) (lf 909828289865531414) (lf 114912724082885) (lf 114912724082885)) (lf 8855513644349823500462)) (node (node (lf 14026940557) (lf 1116987273641639980) (lf 14026940557) (lf 14026940557)) (node (lf 16174686353) (lf 7305586267904576503816) (lf 16174686353) (lf 16174686353)) (node (lf 48384216547348) (lf 999900283352629284) (lf 48384216547348) (lf 48384216547348)) (lf 69826907979838)) (node (node (lf 50031738740763) (lf 9371999930721760002100) (lf 50031738740763) (lf 50031738740763)) (node (lf 12752126112) (lf 972852293282758664) (lf 12752126112) (lf 12752126112)) (node (lf 8523604059) (lf 118759604682840) (lf 8523604059) (lf 8523604059)) (lf 3342661)) (node (node (lf 2617548835) (lf 9371999941716876279880) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177349128326) (lf 8191029990041315360788) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 135805726941383) (lf 109960223178824)))) (node (node (node (node (lf 1138821) (lf 1053958870097805396) (lf 1138821) (lf 1138821)) (node (lf 125905692565667) (lf 9150611993433217990732) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874249) (lf 7969786154746709934100) (lf 57729796874249) (lf 57729796874249)) (lf 13282196226605860044900)) (node (node (lf 112711552868493) (lf 8855337961075482624028) (lf 112711552868493) (lf 112711552868493)) (node (lf 96768634470564) (lf 9372026973210245202010) (lf 96768634470564) (lf 96768634470564)) (node (lf 7449862223) (lf 7969903249436533407766) (lf 7449862223) (lf 7449862223)) (lf 974931)) (node (node (lf 14161240211) (lf 8412616116499787612212) (lf 14161240211) (lf 14161240211)) (node (lf 101167217918100) (lf 6494001586253917896712) (lf 101167217918100) (lf 101167217918100)) (node (lf 5973401673) (lf 999890383721447462) (lf 5973401673) (lf 5973401673)) (lf 3227913)) (node (node (lf 18143888187405) (lf 9150639005135377612858) (lf 18143888187405) (lf 18143888187405)) (node (lf 46734412128323) (lf 8781316788803793485836) (lf 46734412128323) (lf 46734412128323)) (node (lf 6308954144) (lf 8781650087062056714310) (lf 6308954144) (lf 6308954144)) (lf 3228009))) (node (node (node (lf 872488965) (lf 139647305891926) (lf 872488965) (lf 872488965)) (node (lf 1035923583015338118) (lf 8486484175180238897236) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 972891882211803272) (lf 891794097059708948) (lf 972891882211803272) (lf 972891882211803272)) (lf 129207784521898)) (node (node (lf 1187975) (lf 9150566931048665137180) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 9372063010803357253738) (lf 11879702699) (lf 11879702699)) (node (lf 7583965257) (lf 6272631660065350516762) (lf 7583965257) (lf 7583965257)) (lf 8121147479)) (node (node (lf 810733704834072708) (lf 8486457135990288580660) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 32438948806682) (lf 909828288926007304) (lf 32438948806682) (lf 32438948806682)) (node (lf 16644776148) (lf 972878686393663536) (lf 16644776148) (lf 16644776148)) (lf 3195163)) (node (node (lf 1302559) (lf 8634031099575349706824) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 8191075021639542636556) (lf 117111747322053) (lf 117111747322053)) (lf 15504007331) (lf 85771235803164))) (node (node (node (lf 13221666949) (lf 1080990363735162982) (lf 13221666949) (lf 13221666949)) (node (lf 101166882259080) (lf 9150666041026793046100) (lf 101166882259080) (lf 101166882259080)) (node (lf 8634058124478226456714) (lf 7305658333195195957270) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 132507192058031)) (node (node (lf 2214731789) (lf 900814489246040108) (lf 2214731789) (lf 2214731789)) (node (lf 132503030849709) (lf 7305577260705321746440) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839167571) (lf 101165808025632) (lf 5839167571) (lf 5839167571)) (lf 8121139288)) (node (node (lf 2214780937) (lf 9150566944242804670516) (lf 2214780937) (lf 2214780937)) (node (lf 17114325179) (lf 7453376393276635529224) (lf 17114325179) (lf 17114325179)) (node (lf 120410684874907) (lf 936857586492899398) (lf 120410684874907) (lf 120410684874907)) (lf 3178801)) (node (node (lf 12819095707) (lf 9371927884122838220872) (lf 12819095707) (lf 12819095707)) (node (lf 98530627489893313900199942) (lf 101164465848332) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1892455) (lf 1053941277911760948))) (node (node (node (lf 1138699) (lf 9150359765465805717532) (lf 1138699) (lf 1138699)) (node (lf 8633859947400709554314) (lf 1144040757645852758) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 112713566560397) (lf 101165136936982) (lf 112713566560397) (lf 112713566560397)) (lf 1974385)) (node (node (lf 11879587985) (lf 9371927868729675431980) (lf 11879587985) (lf 11879587985)) (node (lf 3959857203) (lf 8191029983444245594120) (lf 3959857203) (lf 3959857203)) (node (lf 14564368533) (lf 828759099599880230) (lf 14564368533) (lf 14564368533)) (lf 140204310257855)) (node (node (lf 85232590957989897410068490) (lf 7527172404258653405242) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 5534689831825006821388) (lf 4765294659) (lf 4765294659)) (node (lf 8523603999) (lf 130854232637544) (lf 8523603999) (lf 8523603999)) (lf 3293511)) (node (node (lf 2886000675) (lf 8043735291414593568844) (lf 2886000675) (lf 2886000675)) (node (lf 57729259987013) (lf 6272586620770541846548) (lf 57729259987013) (lf 57729259987013)) (lf 1108016365720846534) (lf 1026930672914726923)))) (node (node (node (node (lf 1138823) (lf 119855827861590) (lf 1138823) (lf 1138823)) (node (lf 15369347237) (lf 9150639015030982262860) (lf 15369347237) (lf 15369347237)) (node (lf 110514274869385) (lf 972878684514615316) (lf 110514274869385) (lf 110514274869385)) (lf 1925227)) (node (node (lf 6346382602072256233604) (lf 9371864809538799108124) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 96768634421388) (lf 9371981942711529554020) (lf 96768634421388) (lf 96768634421388)) (node (lf 16040730831) (lf 8191327228716233981974) (lf 16040730831) (lf 16040730831)) (lf 679987)) (node (node (lf 46732801122323) (lf 9150485879449511854132) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228177943) (lf 7305658325498614562824) (lf 4228177943) (lf 4228177943)) (node (lf 8120901719) (lf 7969786166841337839658) (lf 8120901719) (lf 8120901719)) (lf 3195149)) (node (node (lf 15944663597068) (lf 918844280918343752) (lf 15944663597068) (lf 15944663597068)) (node (lf 55531042086981) (lf 7231799293808627335180) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 972891875701358672) (lf 1859683) (lf 1859683)) (lf 3244399))) (node (node (node (lf 1409392645) (lf 1117012562409111563) (lf 1409392645) (lf 1409392645)) (node (lf 12416589991) (lf 9371927890719907987540) (lf 12416589991) (lf 12416589991)) (node (lf 99739700883462732043010058) (lf 8191327227616722354196) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 69826572574827)) (node (node (lf 1302667) (lf 9150611967044938924060) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 6124949611188743929864) (lf 11745452199) (lf 11745452199)) (node (lf 132505178595529) (lf 936849887898239002) (lf 132505178595529) (lf 132505178595529)) (lf 1040503)) (node (node (lf 7822230220957683957892) (lf 9371900851529957670964) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 102816351084699) (lf 101164197412872) (lf 102816351084699) (lf 102816351084699)) (node (lf 1794139) (lf 7969876242132420296752) (lf 1794139) (lf 1794139)) (lf 3326235)) (node (node (lf 6375612447) (lf 981894675970048072) (lf 6375612447) (lf 6375612447)) (node (lf 125907571875973) (lf 828755799320117260) (lf 125907571875973) (lf 125907571875973)) (lf 1876069) (lf 1116978478555529244))) (node (node (node (lf 319495) (lf 1144040758250029158) (lf 319495) (lf 319495)) (node (lf 58827831861283) (lf 1035947767908483158) (lf 58827831861283) (lf 58827831861283)) (node (lf 44535388921925) (lf 8781397859094644441110) (lf 44535388921925) (lf 44535388921925)) (lf 131407411994831)) (node (node (lf 3288473609) (lf 9150485875051465343020) (lf 3288473609) (lf 3288473609)) (node (lf 1450157) (lf 5682272789415183171592) (lf 1450157) (lf 1450157)) (node (lf 14295916691) (lf 7969885240535582031904) (lf 14295916691) (lf 14295916691)) (lf 16712122552)) (node (node (lf 5972959253) (lf 9150611980239078457396) (lf 5972959253) (lf 5972959253)) (node (lf 140200551866527) (lf 891787499989942280) (lf 140200551866527) (lf 140200551866527)) (node (lf 1794205) (lf 1071965575314260038) (lf 1794205) (lf 1794205)) (lf 3309873)) (node (node (lf 14966841503) (lf 9150611991234194735176) (lf 14966841503) (lf 14966841503)) (node (lf 113812943986883) (lf 8191264172823892541452) (lf 113812943986883) (lf 113812943986883)) (lf 65427989127207) (lf 1116991672963498036))) (node (node (node (lf 614411) (lf 8412526031313100505116) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 1117024657037197398) (lf 1417261) (lf 1417261)) (node (lf 13758931085) (lf 855766399552307222) (lf 13758931085) (lf 13758931085)) (lf 62129454063665)) (node (node (lf 1204243) (lf 9150638997438796218412) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 828747002958528520) (lf 12148170899) (lf 12148170899)) (node (lf 52232775721031) (lf 909828290939273254) (lf 52232775721031) (lf 52232775721031)) (lf 140204243140798)) (node (node (lf 120409073885339) (lf 8412616119798322495546) (lf 120409073885339) (lf 120409073885339)) (node (lf 5570650179) (lf 6124985642184786214924) (lf 5570650179) (lf 5570650179)) (node (lf 140202699612319) (lf 891820485338775620) (lf 140202699612319) (lf 140202699612319)) (lf 3260747)) (node (node (lf 15235063971) (lf 9371900864724097204300) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453641) (lf 6125039689778361270292) (lf 44535120453641) (lf 44535120453641)) (lf 1108016365720617126) (lf 1117002668079775816))))))
set_option maxRecDepth 524288 in
private def p29380 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dbe3b3876e8f231e443d1476b8f221e623a1c7ab0ed51c463d5874280271c44009470b8e16004a382c70500253bae160864f06ae09f2269c08509a5383e0428e0e9c0701547014dc981ea3722774c0f91bb5114e0438452814f020405340a38102028a6dec0671b791156043845488b3021c22c423780ce08da13ec08504f909d6042827484ef021413b4279810a09e26e0c0851b8109ee042827a87d301a41f4407580c601d2050c0810141027e040809e814b0204052414b80ca052a0c5c08303150626041818887d701a41f543ed80d20fb26f7c3891bdd37860268de09b67019c6d941ad835a301a773c6c30d413b960e78e4f80ca393a771c5b900653b86083814d80ca053276fc18f03d5301e07581ea829301940a44bb39766064c0c88b8c97672ecc0ca8c069dbb0a9c07182cc829f01940e7814e8ea31d441314edb8d4618da1f7c06907dd3b660e985889daf37e42c44ed58c9e1c023c0c7670f011cd63d487349da700bc1e74ed1810607647604ecf85ee1a820a4c1cf02913b360e780d09cdb0ff473647538ea609926e1c0851b8537360268dcc9d971afc3504e3f858619d2059c0b30cfa38fa2a1c5430d413b2614380d91c8508be02f822e8e5f1cbc0594ec781f63b1624d80d09d87136c6e24ec181f63afe24e80d08e8f1d1c0484ebd85b2034275dc0cf06c13ae615d83609d6f19f425c4eb58ee21c4a759c7370ee53ac607d8eac9d5f1dcc3bdc7ab0ef53ab604282b701a1115e04384568e53016c05987290f521c4c03780070f410ba617480d09d5703dc0f5445b810e116a754c06705720342753c6210d413a9636286a09d333a6422d4ea3806e0242750c0df091a3a4a74fc48500b60df41ff83d89d3b037c24985e11d253a6e3c184b89d33009406847338e6602ca74bc0b30e521ea4389806e9d2b1c5c3c34e93880a1c3602d870c86630cc43504e518e5202ca71fce3f05a1391e176836e8f43391c11747658f421d92384c0130166394438447558f221d52748c10700ca07740a5476d8f4e1db2747c1071cf11de63b387788e8f1d1c059472b8e5602ca746c3af04313a2e38b872084c30cbc1304e8989b615ac2a34e8780fa0982742c78b0ece1c9a392c7550f221c92733c08101da0a547334e8389b2149c27747318e6202ca6fec2f706151d463a88dfd05993a0635e85730ddd39fe0eb83609cfb0be41a68334809f03ac0274e7b893e0342387c0e90e1d39e603281db029139de17b83088ea702cc72887529ceb1ea43a8474b8f4e1d2a38bc7a70e2d39ce06683609ce3178c2838a709cb31d4c72c82ce9cdf01246fa471f8f561c7a720ce41059d399e028809e9cab01f402f81f71cce098c3a487758f561d4a3a6c05f1ccd1d1e39487a90e391c3e0408047013d1c1e3a3874d0e0e1c3c38987771ca91cb639680b28e1b02cc394872d0e0e1c3438987751cab39540374e6d81660f643968e6b8f4e1dd2734c74d0f221dda733c1f7045d39960ed8e6380ca053a730c25b1329397e1be850707b9397606880270295396e04682cd0e3e39663d587589caf021c24c80d08ebf1c3c3af4e5580120f62027c081035a013a39dc7a10e75393672687469ca71ea43a347378f561cda3b8c7a90ee139463d5872a9c9f041c0a44e4d8f521c4a722c0851c89392e387874c9c93168c3124e478e9a02cc38787309c8b0b0413c418d8106043c0c64e43859a39060598e3f8eae1ea4394404f809e027a71ec0bb06c138ee35d86ec9c73088c50a4e378106063271ac6b30da9324e32a86fc98af324c62b85dd192138ce3638e3186561b7a717c5310db938b603984309c5707942cb419b82da066a714c6b30ddd389e26b84ee9c4b1b041ea85089c471afc3774e21895a1a2a70fc4d71c2138760a283229c371b1c37e4e19822e04543574e1781f20dca70ac343068a0c0413b4e1385e20b7406845bd805a00bc2de4e118d8a146c285c1450a15383e160827489a70afc13b44c9899202f426945118a22383626b84ec9c17006401783c89c130d0c1a3808503f60b0413b4e0786ae0d0a702c1eb03a20daa701c311021604da000c4870cfe00026eac3891ba9286604384a10712116a50ac3250629284e5098a150c06183c50d4a159446181450c4a13942e28543048a129c0338045b383fd16b538066fb8b6b08022d626ffc2cf0e8e37f63d487569bf702e405e85828dc737b43714df9817a03340f54df788260fec5af43e780d20f9a6fac06301e201d26f9c2fb062937c606180c9006507fe0fe81ff0d5d37be03484a107cd37b636385809bd7018c07c842d00e937a625580d09bcf12746ec4bef987e2fbc2818c349bb3074c2c14001801200041fe83d71bb212e26f2c6c90dc5378e07881cf03d537860788063085601d26efc3130281377636386e09bb712742684dd98ee21ea43c14dd7857a19ca6eac0870942114a6e9c2230ba937460e981ea9b97021c1c18dca8b0b126c034841b07020fa22c0c585019a16026e4c49b1b91373e031849b08460fa26e6c06301ea10a403a4dcb88de12642294dc98846134210cc22b043200ca6e3c6b90a5a1b5a6e2c43d0a89370e16182789b83080413a4dbf887a152a6dec5f31b6536ee35b851f0dad36e628c8523145d36de35c86d69b6b137426f80329b67080415f82369b6315ac6d7c4db0a89) (ReplayFast.packedGroup 6 0x2ebc0c9819518012ebe8168081010a2e040c88bae9f23148c7c85015887a189270ec5252029304618f8c1099731b1470e4ba78fd22e9c65c87c102da21042ad881b206240ce17c8f4582520c2a65cc32519721f7a65ec5a304b610f43144cb98ac6157c40d8841196f13642928bf3824a13ba5d4c081004e005c0418ba8974f0204013801701062fcc3e083250fbe40cc5fb87c9174e0da45d4cf4503692e9e0438081010a020c5d3820b109e3c74431825b17520a1c65e4ba7810202140418ba7196e0a0c65c5033864a1f7c817c2071ced2fe6040808505352fde040808505392fce8178bf9031e02040138017010a020c19281370fbe04845bc8bf3050a2fda5fcc18f0102009c00b80850106091419281370fbe04845bc8bf905062fda817c7c90102021481787c901020214122829aa0630c943ef502f85be0a62816c081010a020c5d48ca9032e2fda815c34d108940a601b8f69891a3da2812c08501024092813c087010a3cda812c2df0535408e10d829ca0431ae4191501f848e0dca80ec56f0a8d406e01380bf029540662918db6a02f0b2c342501589b213ba809c64f0d1d404602980a2a01f190c71d500d84b60cca101c203040a1aba805c6af040a0d1a804c0fb099d401e03f848f0f39401615881cb0e592da62c7859316d1400e07682910145400607b8fff83a203427fec0f71ff7074c0684d519aa2102c6b34ff989f214d27fbc4a907d93fd615b828f1fe707ec13a4ff1809601d27f7c6130c1e27927f6c6090c1a18144ee4feb89b2151a7f4c5a30b8d3f9e7eb80d101060d1a7f2c46108be2e227f1cb9102b62dda7f0c0f901d62e3a7b2c48707fe3d941ed4fdf8c463962743c2831d0d3f7602a813c9d0f02343928e869fb717cc11b4fd98e761c8c0474e959d2a12e27ebc085058203427eac63314310406080810516f13f4e57d862315e13f4602c80329f9f02f405d86f90ce1025e17280970535098e15181f10502098a7e6c4950bb60f627e5c67d05a13f260ea8fc7821e052a1e8c4a107a13f1619e8e0e9f87189c7e0c34b04b20d027dfc6950dd53ef607680a29f7706bc1b64fb988be16527bcc34b1ef13ede2d085c49f6b135c28784ee9f670b7c1b94fb186561b927d7c21b0629050608481888277050400c813a902b18fc37647bd877217320cec8150f7a01ec03c81e503390f461c483e8878f0f1c00e83d09f5b03bc0514fab87060f227d4c2f506113e9e35585d29f4b15bc2cb4fa385f60d1a7d0c2ed0d193e7e111831a9f3b09b41a34f9b8b5a18c27ccc3bb0b993e5e2d880328a9315bc2a44f958d661b5a7c9c2ed06e53e4627786970dad0ba62d885af00650b5e16b82e89f1f196c0684f8d8252067a7c5c22306293e2613686329f0f16b42e74f8584da0d0241cc64f0d15205603d807f0ac6157c40a8f7510713e0e173868e9f0307ec13b4f7f8d621b5a7bec2df06d53dee25a84689ef3078c1b64f778b4618a27bac4d90a953dce02f87771cd6392c396800b045d3dc604080eb01a13dbe1c0841d07cd3db602980a09ed71c7c3b94f6986fa10147b3c3d91ecb3ad40374f6383a603e475f4f61807a037c208806e9ebf16cc3184f5d808e02827adc2bd0d12127c3374149821e05227acc0bd01763c442d986709eaf19e42ed86469cb30a040f88e589eab1a242684ee38b763b8a7a9c49d0b113d46017810b021a0fbc7a7c5e90bde1aba1c5c38d07161aba3a9c07d055a1d4c39980110ef20f5a3a9c07d055a0cbc3a94f4d85be013a726ce4d045d3d2e23e81b101413d261c283c89e8f126c1f44f458ac604f27a1c6590df53d0626c85449e7f109403a4f3d80ca076c0684f3b8cc61bea79cc5ad0b993cde32786349d9b01947664f358b42171a799c0cf09953cc61aa80d09e5f0aec0ef8ec09bd3077c6f44f2d8272050408583149e5719cc3388f298b6618da793c37707ad3c9632880d09e47129c1f74f21854a177433d86469bd30b246f44f1f894e0fb278ec5ad0c6d3c6e17b83329e33126c7894f1788ca023a78ac2f906693c4e1c083e69bff0a942ee867b1bfe08ba74dc79d1d353c4616486729e1f04b410980329e1b0e041f7475180fa1d42785c6f90b153c2619681729e0f1c5c0374ea38bc23a8c3a64f0586ee0f62781c49b07dd3c061648eff8952034277ec4c10d2539661518e5904c53bee37c85889df300b4088831704593bde077847b01453bd614182a300fa396c00387509de7063c3874ef181f207aa777c0d9050601f40f88750870b0e1c1c286ae9ddb03e42654ec98966119a763c3f10a753a8e73483d88ea30a8c3a84e5b80f2396a750c0791d911d1e03c87468f43017c3d04e9d80fe3a8272fc2a51d391c1e030870684c301f41304e55854e0b42728c48f1cbd000607380009c0b15947024df78ac638126efc0691d8d1eae03c8ea28f530aac72a47a7882a37da3d2c0551bbd01be02d806e82e701ec0b9409180f20242131c07d04c505d603d817482ef01ec0bb43d980c20f62046c0790119110603f844087af01841eb43dd80c20f721edc06107b510fe03f843e888701fc221408f80f2023a3d1c4b508cd099603e8264888b01fc222470b8f4e1c2a3cbc7a70f2d1d163d387448f3b1ea472847058f521c123cdc7a90f391d9e3b387a48f331d9c3cd47938ece1e4a3c5c7670f15)) (q (ReplayFast.packedGroup 6 0x14a428b882ea15b01a4763806316b60fc45b9853aa15707bc8444ec796e63b1a854c4f90a793b1e03183fd07fe0fec7638b6ea1271b2c84950a786fa10fa84cc06900c62cd41fe8b3e9ecf00440038f66a12f01a4032806315f20ff4577509580d2018c58883fd16193dae17a8d2a9b5b16842e14d9585ce0dca688c06500c63652609cf6b011d2dce6d68b730a620cac6d6850d0dbe1ac43649095212e304c84c8813104e343626b850a96e734441958d0d00c61b7c84a909707fe0ff45b94d119a220194718832b212a31d2852c145193d337e034806507fe32340ab8cde9b5b0cac6d650a38a1e14843f750a18a3614ac3f750958192031484a4d0d8656343284fc06900ca018c5b68af70a062d72686cd0d1b59427635d909b8c821baa84cc5e11ae536b606480c500ca36b484d815b213231d284dc0c9018a35b484cc6e1212b1b1c2c44dad8192031403186e10d8e162459e4da3967605645744d0d8192031471985891a1936566c68d9515a201940318d9782a22ba26cac0651b1a018c5844d8d9b1a055c0ae8be89b1b300c0a98c488f7715943dd4d1982a631c2686c32b1a1934460a287ee9a1b344468680c9016e42546b44cd582ae3352688c5351a1b0cac6868531018a38cc0648589182601a403380631a9234646888d8d0d12095268cc0c5019216240328d189a1b031471980c90b120194686832b1a92346682c88269a2f159409c4c1380ce01940318021002a2c9462d81531a0a304c193813c9a1b0324063806900ce175c3398d8d1a2e34342ed8d189b1b36346ca85dd1b2d36362f085e31b59344603480671b4636342f08d10a12f01a46ad50958ac2132a849c06900ce19542ff4fa786ae0dba666cc6d166a055c6664227844e3e9c18a509198e22ce40ab8cd0a11f01a4033908d8b5617f2845c1251f69422615287a08e0f1c1c117508786ee0fd41eb508583de420e159822e9e0f3c1c3c35081808e03a403a507f803a009401580311b6a13f283ec4a907d13a1e2d986388eab197c2d985f68e7b02f405d86f90ce911de23b81038706114a007c103032a05d2002c32f05061cf40b98005001e3a1a39ec73d0e761d543918261000e023283dc54102ed3a1e1518e86a0f301740e48730a0ef0e44357507580ae0f2c1e784f9086941ce089814aa0e31294315839108a941be12c84390c7139760328e5ca0db05b42a3506b81160682834c6c70db9419e32a90658d961bea831c6b50da53c0e2198f03086d41862d185c2a0bf07447eb505da0a21a6c312505b8d3613a42e350578b5617327d5c5cf0b9a01647d55055811611b2829c2ff025e0c62828c56f0a89413631e85a50c49410e04e829a9e530ebc1df80329da700647694edb810e02147944d559aaa2d041fc8d5e9c9b409419b4d3d866e020404290229a47086c14c47e384360c6a19bc3370fc6371c3f44bc98c121b525d5c3bb08652116726806e8fd734a45eb82831a751f8e19b8ba70dbe030c06086c90d8e41343e18ded0fc61f943f588450fce19d43218d74901b15ac82c47c3810e021476d47b782463ed219bcdc70f6e2e9c19b85610ab621043e487c30ac61f023e1c8050102020c045816d17550cde6e387b70f920be45d3881b101a2f2419b8d2310c6096c5df900d10e60d2c695885d0d961bf431d86270b3e168c427886d018602d43e187bd09a11f0e0438081010a12043e183b9096e1ffa695c6c30b4a1a82691c087010a18dc2cf85b30d421b0c42e43379b8e1edc40687c90aba159442087c102da0cdc821886299271b2c6494bd986961bf25e4c4d90aba21025dfc2f910470d34806480d9b8e1edc3e4880d018602d42678bbf10c6096c17c882317921a3416582889793096c5d3868906d60d2c1994bbf900a206c06080bf010e02040158017010a3c74813884f079e0d844398635073e0d343448d2b17b20a0c69e48239b8e201440d87c9018202fc04380810056005c042882310c63c74813884f079e0d844398635073e0d343448bc91a55208e6e387c9174e096c7d08081010a1a244118837850e2efa411c0851a3920365d38dc70f6e1f24406904710d92036402881b010e00ac00b8085096a1f0c4318f1d109e0f3c1cf8d4e8f87096c69147b78f8620dc3db8563101a149482884d90abe208a828c0810106165c0f181b5023613ba3dbc7c30f6e20dc3e18ba720a6030c05f80831046160c82b4837974e41445d387c3106e1b7a631c4b30d012e8e2d086a0906f1b1c411856f106d1f0e5d387c318c6157c8158844973f41545d1845f173d415623084631909318e5d38c6320571b1c36f4c63974e406c06180c1017e0d842c48c629a931b2436f4c63810a020c6608d49065e051463147c3974e030c06080bf0106414c2c190550d8e0d844228cc11a920d34815816d0f8521162b58573108941660a28c74a0af05b46605055974e1b7a829cba720a3413436f504f896a1652826c0c3017e021c04186a50d8e16242ac504b873e170a19bc2f9066d412621e8db0a08f0bb434950458b061c02821cba7018202fc176836b204e0d82820c64d0d1940fe092830aa07b087c14c503b81020214173829aa0730bd481a503785ea0c2a81ac12106152e9e1958dc7174d40c632487910e6140b61058e7697930a141408bc8866f096c19b4c018b4617125d7c085205a) (ReplayFast.packedGroup 6 0x370284bc051045942562f18706a10f12ac16180d0a107129c7b750178d4e0d027f6c70106de18ec80b4f9183c60b2c1b94f678d7a1baa7aec6c91c613b761ab86fc9d8f1aac2fe4e0185f60d0a6c9c2811db9359625282c30c5a19ba383cf670e0d358e25581df1e15349e6b28d770c4634a268cc39f1fd13376308860b0c2a2a7264ec3ff184d27a664889e90c7a27ba648c6410c7e278a645c5ab0bed321e6428e008f4f32145b587a716dd321686190b4989f180c308860f13cd30de4ef8fed13b130c60748f5c985f16dc0194b63868e0d82269c20109a52cc602284090b820e92585c4a30aaa161a087c10f1cf12c1e2dc84490c6119b60fc82368cd719ac067866c95f309b414b4add880e1194021848706ee146c84387730e8614941d14ad58d6a1b523ddc5230a3220222ffc2f50d4114a62f19082880301942ff85290f761004201840519411006032806315ea100457c47bb80ca018c29485ff07e21eec56e8ae115aa2c2a56ec3f1080a01945838ad5189d1eee29485ff0f760fe41ff840515ba01945988479190d2cc60328c9c95bb0fc420283ff00ca032405b84cb19391eee29485ff07e2032405b8025002a2b742658b630f752b76294806500c617fc56e8af308f230ba585d09715e52c1e03283ff080a32723ddc065186e0fe41ff8c848a5314a40a987bb0a5217fc0a883f100c6428c2568ad519ba0fdc585481389b213b23ddcc8b07e230c459885ff0a5232440a984f5004a00541e683c90f76423c36d85388f77019c0318cdd0f7617845918ad5160d1eee40981230f7533760318b6b15aa2c42648c1510a51322e2948151186217fc27a83ff07e2009400a83c9018a02dc2b281eb212930f632685fa986b15540c54c318a52054c294815500c617fc29483f102a22c3c6188b5107e62b545b34c318bfe0fc461a8d92966314a403185ff07e201945988ae907f20ffc6358c351a312cc62948153187a018c294815307e230d484c8b38961b35d46b186231a4d17fe1f885290bfe2c3456a815300d201945984ad58192031405b8ad503d5309e66e840b0822363a5aac2450b9d2c362948b0d023642bc2ff4b319916105c6484b0d8bfe057429445ff80d2018c2948b350bfe2c34031806900ca05445774add8b223b1a56cc2a50e5d2b5e0cb80d7011d2b562b284ca8bff018c034806515de0d945a18067063e2c7a294c3f1019202dc03480630a5217fc56c8c271f22132c56a8c3115ad2b561f880c9016e1344033806500c6124c56e8ad5163a2bb45a990cb0392141c58590b116621a248598b54a163178415280e31ee60f74006801121112b761f880c9016e132c03183f718622b7261ec06900c630f27c8cad9184e01a403190a31f222d2a851cb7516a60fcc5b54f9196b210245af4d1780f20a9406c8732987b42dc59a4c3780ca018c57683f315e52dd61fe8b74985f2bb41fb8af8984f345c1f88c27082230bc2ff8069187a30da68bcc270822102c61780691b1d337e1438090984f30bc56c8069184e337685d8d7a984f01a456c8c2f0bfe309c1f88c3d819202dc2658c3189ee345a617c40507f22b640328c2f1862055c6434c31a196337256cc5ff15b20fc4012801516c713d41e44ad98bfe2d8c66f8c3115b2101423c8c3c95b3018c23c8ad899bf30c403183ff07fa2b72618c06900c6337c7c88c3121622b5a7c8c5ff07e23e42850c6410bc93e4627c90b899bf0fc461ac0c9016e30d25b4c6b70dad17fe2ff83f1019202dc265847916d24284034806315b630cc1fc8c2c96d30fc47c885ff8a5201a42ff90cb1b262da48518cdf1b15428e1f8806900ca428c20784151af6322c27d85011011432e06280b7035e07aa864c401081a2d2a2ffc0690bfe432461984151861432620190c187fe30ea2ffc06900c617fc56b4d9380d2018c86190c09aff364c6be84191afd364e2078d92a18f0fe420284031b092da62b4806900c62c345b48b5aa18b07dc3d050c3880610141ff8d9e8e9b0aac3a650c19c022dbc03480631c020fec5b547598e221d6285fcb5f07ea2d4a85ecb5b16a20fdc5b74b6389f2345a564cb6308c62b2285dc4171afd42e601280151a2e0f2285bcb3f07ee2cca6c9c4111b2542d685a8415082e364a85acd8b0832363a858c417186d17fe56d83fb15b114a61f880c9016e018c76385ff16e642c42948ad915b6132c2b085328a5342c45b985ff07e201a403185290a762d6a859c63b1f412dd61fb8b4e96ab2dd41fb8b548a5317fc29450a98b56173a294c3f10a523e4606480b70996158468bc021002a345a294cec716e6018c7c8852916cd3e460318ec707e22dcc8548b4f07ee2daa2ffc5ff1d8e0fc406480b700d23e4485a8419082242cc6be8c351b1542ce5b990b2a16b0fc45b9852900d22dcc6c990b389ee14f27c8c3f116e60fe420284031f2214ec6c24f91880610142ff8ec707e22dcc06480b7215230d46cf45ff9d8e0fc406480b70bfe0fe42028c3d185e30d623c84ca8bff3b1c1f88b730192031405b8069186230d461b84d1099610642088c33184e3e442ff90930b113e461f886070c1a21341e0853c8bff216c309884707823e4440945fb8bfe1a8c2fd50b196e614a2856c00d07b93b1e8568417082a3b1c1f88b7300d214ec6c950af80d201946258153180942b65b990ad0a53))) (q (q (ReplayFast.packedGroup 6 0x1c143b483a4a4133a24516454b8a8a48242a542098e1608247d451fb8b5647ea91ec56923e548ee80e8f75125e10f44b75239a46638248da801b00620f242e85237a03a3dd4512843d156d48d626c8dbea03b136480e5201844a17522d8c5b10b5e4802919c6ab0b6246d28f6c5e32111139601684e523d948c68ff8340a17742ec296851b146148469089200a45f020c01491b4a35b1acc8d6522d8b5e1732915c4b5096e243a914d1b521da0d1a8ccc6c706ae47cc70d84ab0b0602fc8cc52278ad61652912c4a3094a45ba911c223063148764a3921d23cd48260b49208a443169431e8626a43f15ac4a5521d92a615ac4a3521b8bfa17dc11a8670a43314ac28d8912a42f48544ac856b129948562b9856f1281484e21e9130a423031c13b520f86da09141b7520d899e10c2905c343068a02148ff52098ad2452a903c083010a0d12902c4ab1bb1480e28d8a64a40347fc019817b236947fe1808303006547e61a28343010a1a9c8fc514ba29647ca8fec35706d947ee8e48fa8a33307648cc51f986ae38541a282c30df947de2c191f589561bf28f9c3570dfd47c61c18454a3df10f434d51ed860216c435751eb887a41728f4c56b23cf136c70851e584761b7a8f1c4b50962274a7e1c5730a2e165271dc5a50c863f0c71d51e18ae63d9a8efc5311f61477634b834b0c4e151c8c2c2592309476e0f4836ea3b315e47b351778b9a45dc2ea51d78bfa17e48eac4a907cd466606581df1c291a6e2b7854920a205a434d86970c521bbc12c9198a3a708f42fd51d18af21baa8e7d14f0ba544c626d9130a39b0f0482b51cb8c761a0a8e4c2070ba1471e28791c58ae616528e1c4b5011611a28e0c5ab0ba146fe2b98e2aa2ff1aec320917a95432a84307861513b52a86550861313d5432e865917ea37b068c0c551bb8ade1bba8a6c499229944ae2b7912aa37345ac47a51b78c0a1b4a8dac34706860b0413b51b38a1a1b5a8d8c6a7068546be1238ceea35b1ad435b8a76a3571aac1a0419f8242067a8d4c5b1042a173a8d3c5b1042e173a8d2cdef0bf5468e07190aaa3430cac176824ea1e743cc13b519f927e459c49b519d9b6228c28cdc16923330d2c1a251978a5a3e528cac4db1461464e6d88930a323135c5324f6b8f221dda50ecf6b1439463e1cf839d134d43ce2d890f29c431bac7108594a31b01641e6518b8c86462635d86ea8a430e642908812a30f15ac53744f1873e13c28c2c1690689460e238868aa3031a9c35585f6a2ff0d5c80b517d8ed61dda8bdc5730dd53e5e2869068878717542e783c31f2d45e6176836aa2ef1aac7045175840e0c3a2abc5570d5d45ce1768efca227444c186517189821a2a8b7c6c70df53cd61058f34a2db01440534ecb85ea3b2a8b5c20b1f5145a63538e3088d70e7c7bb846b050a34627c6c16901163e3283bc38f20ed459e2d286430c49459628686e4a2c7082c68c50cfa19e09da8b0c08b0515457e02880a0a2bb1464450515b85ea453a8acc2e3052d418e3029062a2af0b8c89e5155852e0a6c349821d01de0282710c63b1c41454e28690b4a2a31294345514f840e0c228a6c39108a91a3e24c868ea2971a9c7035149895a1a4a858d0b109e1451e26b84f0a28b135c8a1c39f09d945062b98596a27f0e242508454a27b087c14b50d98706436280bd0170dfd44ee17a913989b61a8289bc34103ae062a04dc09b053544d628e89eca26717ec36651318af21512897c60f0c262472896c1e50b3944ae2b98a5ca253183c30889ec8ffb10043fe482b905615cc432486f90de15cc4165127805a38da892c4d70d41130e26180d0a2470494741512185c60a7a88fc02f003a04f2887c4d714c51806365860087230e4488750cf856e433a876c20521d9441e1799106a23b1824831511b8a463e5288cc34b0dd9445e27683950b9944561ca9056a2271a7c277511181f21342887c3830b9944362528670a2172adc87b8a90a21319e42ce50cb86ae432a2ffc5a10bfd441e0b48342a1fb16ac87e51058b42180c2e1510385be434a773c2f51dcd440611b8252a1ff14d437250fd8d9217da87dc63f0c86279287cc14518f1321e2b78573144d1e9e64387a6a1ef136482850f581ce3a6a6a8cd5116751a3e252868e8bcb0f542f250f383f6174a878c2df053d43be0948fb4992332444f550ed83f6173a875c51316d143a6290850f1389439e0949036a1cb04a427750e39d0229b2870c3c30452174a86fc8cf0252295a86ec6411c75436e2878a7aa1b3087c2e950d79132183c44b50d5843e173a869c21f053d434609484f2a19f0b0c34650cd84020afc13e50cb8e021bfc3658d64a18f10842fd50c38d8e1bfa85dc5210a46143c4e450b985c61a4a85bc2e1053d42d627790b18d3e0c2a787c2c30ce1001615380049df308847874107820e3be272dc0d91cb5428635d90a09f97039c7e5500580be40127b2c0e11ec93fe62138ff89eaf12547ab4f5189523d4277ac0d91de932762568c9c99bf010466f4d1780be345a5bac40516e935fe8638d7ea0bb18fc82e507b838a41ea7f7c6051fdd3c5e06d8f16a0030aec8004261855a098272ac0e31ca939460308e509617076458550af83b230d256bc03f15ad428e3018fb69fb70b1c7ed4f9f864a3e7a7a5c0eb1e951eae06a87aaa1330bec1a04dc1857e) (ReplayFast.packedGroup 6 0x23c68ce839711e228c247bcfa9041636ec47348f3a2d624f2478c16902fe3a2451e48e39f6a387453248658a62275a407c6bd227520360438e98872f219408f83970abe238c895880d150a479c534480d823e0e5c406855f10ca238c40786bf0ac644ac478869b23de1bac31085430aca280a478ca5d211628d2407d12b101e253a471ca6f23d22a221cbc39711e2157c2b188e311e649242b78e2306963a247c58169010a385415b836f03c6493c287859691e745ac47948e38b4623dc2b28a0123de1a6c2a1916b11c5280653188eb144e458c5004a638d7a15cc84748f78b4623dc746869b0a8628bc26c8eca91ef168c47b88eb14c6082c7ae90a314bd23de2b991cf12a228ea478c39710ca157c47b91e922d623c247bd16b11ed3a9617a8ea492a30bd43629124900f082c851439790ca201c1cb855f242e159480e905923163d744a850598b4647bc34d85431249407690e8952900f21941cb894d0abe256426d8806901f479c4a1480d90ca047c17d8327101e407418b817f034616041b6834b20b220348958e22901b20345375059951229748959058a11f0cac176836b06961bba80ecfc9029a00b418191b4a017143c8a245438d7a3a0474485430696441a7dfc43d08d53e2e744919b1d013bfe25a859c9c7715bc7df8e3a9d1b15bc2d1863f0de247743754e3b8ade1bc480e862706964612710c125061d2a3e2b7857314c529862d186a09467402c8da4a1d86560db2506c5a30c4d255670d84ab2185130e2518582897712ec261493980d23bfa48dc20b061121968ce817f233120ee17a84db1d4920ae1c583ee902f0e7c830480f85f60c9c48d4807929a485c70841ab8a56146c4d7411f8abe047c0d5919922ed16c606684ca83570bec91481ab244515c61ab909904ee144606782c32089139636586fc86030c9c8154209819a133a08fc56506021b3c08f85110ac61394104881722362192272c56306021b3c08f82fb0a4248bc28882092452008c0128169242242641a584e5101e148c7ca884289cb13944039235103913962b78e288603159418084e50ac6295454890db2215139628884e50ae2254c41d82088ae314442b184e50ae220ac104896f127228344a345718ac613942d88929127225ac25a89470a4a489a180c3010a2215c408f883d041115c62b184e50b6224cc4ac857112aa2504506c50f143915c631f921523910e5e17d8327062a0c5c0d58e08860315942888563072e15c4439887114b60c0491b457189ca158c2b885b1127d15c627284d90b6224bc90b8dc4872f14442b18397023e15c440c82088ae30e5c08f856f0a2213641048dc510050e5e27285630b620e5c2b886a70d561b742e6850d232515c62b892288b630bec519420985f648bc29085b10412173450685ce94670ca47c54a0d82f63a32505c2230ba11446288811f05f638e2493c49908ad246e70483148a4304c411583188a2313942b1856513f614444978927124648ec0b4901c8a23144448d8521127210f4505919e9237248448d843d22ce282c48c4511926624541cc8511128127ee19390fe89cb157c27249f9803600b409e44e5860e45dc71984e50ac60c1c8bb89f9247605a44fd9209147127ee0b489fb1d12407453e49fb952627ec5478a61096a471a4fcc4e50ac60c1c8bb89f9141a48cc718832b1f621a9c70491b5068e1744100842b04a528362b28169141a388421e85491465388651f8a270ae638c48c586c9146d28360b49235211628345334a1d8d7a15cc71049f98ac615948fd830722ee27e44fdc1a706563e4a4fcc1690ac60c1c8bb856509ca27ec92989f91eba49024fdd23523c627ec8e3923513f6283671886a70d9238ec52f49fba48a275a272c563060e45dc719856509ca28844fd8a0d0d7e0bd426c86a10b3e487c80e49f9990e473a272c5652476020c0b4817b13f2415c8548a0b0d9201641d7908f09ca00ca505c6c920ae42a492386de93f349544fc8a1122d2282a4fcc4d913f2287292ac9ff13f227da929ca5923de28ea91cc125216947ee91991fb2471494626c8bf2a49f47a4516524d8a6a41a2925c2f5207d492665b8a2c93f31a6c2b7901d087a462c4fc524780b216ac1e48381047617f2519ce89141248d451952458732144453352438d4e1b7a90fc169243d20ae4158b72a48327fc51f8a5114b210f4826523f872a13b291dd1692451487e91491fb8b9e0bcc8a751f9817a16228e7c63f23931afc375519d86ae47e28bbc55f023d21662518454823f047c42c89570ac624cc875894090b3158c08f8859127a159449684d912da487c6e248598aca047c2b18859203245da8c9c395102545de491843d232521662b19019127115c60b4923a872f248c8f7893e860305a4104d22922ee0c041818f288257196425f868a823f158c2b28dc7023e28f40958563023e2a4451e919105ea13b4695839523f62a2a095c50f14c9047e8ce84d9023e436c2878a07087a37142c6846709d640da08fd19d09b2204c277811f0256472410488e5087a36c4477420989b20e5417a818f065a34ac8e78dbf072e371403d857102e61ce482b88590411473e8e78a1aa393467426c8813072a0bd47d491c90b3e16ac35086c31555442e4098ab7143e442c2b78fb8a33b158c52a89fd087a4672505ce3b1415473e2d591ce874b)) (q (ReplayFast.packedGroup 6 0x14b463d4d138ab6207c06480c50b12019428d90a48f67157c3d94cd5840e0942652cc7519aa2cf2651c4390c6131ee03380651a260c7c64f4c5782da3a2240cc8190a5a3dfa19ac2f70669142626b8508903320643ee87d116e61b1c2b987e09033315c63d87bb905e1eec40c80650042005409e8537028a04945f64c81a4e603240628589105e1eec40c8021002a04f429b8125187d31ee06280b7004200545b986c71f621b6c40f813d1a22317e2af81ea90870fe46c1481f908615cc2b7881e98af100462b8b730d8e477c400c7ef0ae6200262dc563018a02dc0328021002a1efc09b81eb03ca04845f24c57905e051403380651ece1b2c42d8c5b18ae320463d8c5e9903019c03285db0bc6317262bc06900ce019462b4c7b80ca178c2f08ca498ab01a40338065190231542f18c7a98b71b2c42d81450de6316c2b5927698b701a4033806518b6323c2f08ca29ecf20bc034806710e249cc36685fb0c763d9a93bc55b107949d6033806305da0952939c8710ae620ba938c55b0b0549be12c8296a4db193c7cd526b85ce1a32934c0a1053d499e7c4826d235549961dd90568f771eec28788189f970aa47e54cdf81b2337a3a9c1c30ea50b5617282d501a1498e10f90a8a4c3012403a525f8d6e147c369525d8d9619a437e525b9406324a92cc5cd23523ca292bc0f91cf53e3e32c8f8ea4ab1364929c12309dd493e1b59249857a3ff285bc35b06b2034277bc095216d148606580cd0ce104ce77b82230b9e1aac18c81330aca148277bc5651ded42f66bf90bca48f0b6c32b86909e931a9435381189def3bdc10f82e30baa173c14f86ab0d46014c2b18f48a48b03a405152418b5e0ed42e6400581b20012814c0d520510f161e29200a47702fc2c452378be21aba77bcef705da45dc05d80b903d20d841b74ef78ac6047c2d685cf044a17347d58637246e3bdc8018692a46f047c2d68fab1f3619442e685cf044a047c31b83c9004a382c29e921f217648dc8bb8693017203e407a814b189948de12282ef048e3ab40bc81b5039e42ec59dcc73183e054c59d521f80ae04f28f7c1d10369449e019817b241508ae11591ee9b2f33c45eb82851a5136366c68b091b2e2b42692c3d51505347e32686328a4314842d785ce9a3b020c0428346906f347441b8ce499d7449c13a4ce79a4a34dc1418bd49797021c90f4bc383be0d0a5ddcbbb1a3e2f2c1428cea97772eec140828717852eee5dd828319cd14862e785d50d5614841e45235856e0af431952339fea18ca917c2b704e916c605c85b09e2f010c78b522983f609ea913c2fb062d488e0eb8e368af329942bc8a7aa43f0e0c0194c4d989a302456d815717d948762d686330c6e19441c88452989b2c3c57a815d18992c3e0a88153161d336e66d8b5102ba30b290ac2c104f9467e8cf88d2871f0e3c2294a698ade29a2908ce771321385605c8e14a4130b2433a51fb99c22dbc0ab8ca0a337466c481519191ee464451e51778d2645dc3464b47968e30928f7c219232604b418b51e78ae6263a8f1c3812325477608986aea33f243412d896ca3372adc12d899aa3330ff420b8b34a32b04b4019519385fa0bfc019518ba35a1b5a77bc0531ded461605d80bd0ce945de24f84caa2d3127426550ed858e08da63ed0ed04f9210e421856b10692d1e63e8153168d06ae29281aaa2c71b34357513b8216043435750d98b5a4352495c92b09622472798c55f0aca09b42d686370c66129486c845286a70d4c798513582f20d12892c09505ca0a6a88dc015004a018c03483cf086543a689a8a7a8a3b43a428e4a2d94ae145453f48e78a4e147c473451d945a14744db510f9f024262885c8e90a2a23ba883c6c50a15438e302860f12c9436e1c083eaa11f25c4308891e901b1294406505984aa3fc412750198c0e2ab22bcc43d140d142e2bc850a9f7f13648874f8b864a3e4a765c14518e53a9e1e7842e9d4b0e5c18a4e998dae1acc35b8a808a17136c2854a6f873e29ba2f2c63d0bc93a36480820b12e138ee193836c9c2b02f42c54c2f86be05e41a14a6f873a26aa514c39f1451298e1ae865b0df928a61ce89a0940328f447fd08b14c923de26c919491e32a2c301863d11e123ce7ca8dbb14dd238e70983728d3716d4617462182fe0d0a2b8c1690d3e151a2a1c5190a4a24c208fc563023d0e5e10982210065047e6e38571072e047c4718aa9148e2a8c2a182f30d7e157c54384d90d363a9c71d454391c60e5c08f85711552291c55188f3150e1a6c71d86210a8629b2479c17f06860d2c87148e3872e15c42af88e3120623fc47a85a30d36150c47748e38abe0e5c47988e314c615945008fbf11ed238e1cb88f314520bec70a811b11c53856192831694d315cc53248f3872e23a447983970ae2296c5148a3d14aa29a40b4856513fa300621e8548950b1afc8dd4a698ade38041a58e2294530bec0bf8e09142915c6534811f0ae240646dd8a2894d315c41cb811f233a05a40bf8a871d1229b2531d16b12d9280e32a90670d1a3cbc3454a01a372255a47bd16b125923c66008683050228322b8c8f1203223c48ce817f02d20e5c2b888f7140245ac4774a0189ae3a942d18e89152123de4a58e8912ad23c68ce817f02d215c447888f712663a244984571a33a05e40bf835705f642642b881fb1429) (ReplayFast.packedGroup 6 0x2cde9038f7d066d2bfe042808315fe2cb47be8345066d2cb60428083068a2e9a594c14507b92bfe5778b2d2056218c043808516522cdc57f862316812bfe5968087166e020c57f902b109e1be432a886d0c221ffc5628b3d10812d5e04280831f452cb61ab8ba696033944759907a95df1b2c2d992be958b030c05a802b002e156c2ae84cf079e10c23e1c087010a020c5ab8b2d16021f0c7ae884f1db62bbc431862316ba2d8437c929b1082156c2ae8ac510352d0e06180bf0b152bbe0418b01010a2cb400f802b002e2d0c905832f0fd12b1640292f525e51f0e5778ac506561f0a97bc29b04592b160408ac5010e2d5c42786070c061ffc4368b5d204e218c97b8b4b0862118c2608804a5ef0e5497a83b70982206c21a855d0a1a204c42052f58056005c40283cf087a156c4204b5d90e6030c05f858916b94bce1cf8b4a96bb2d742b988328f8740ac36f80c3018200a43e18675046e2c7e5b085dd163d2bbe05f8027029620a40a28aeea5e300c4017830485230a4415d834703ae0342977c5ad005e09b41818f891e3a0d1c252818708a54bb604280871e394bae1368af925d30a7407680a0a5cf129478852e5a5ca24f2871c0f11fe1257681d833692b7438c4ad860912b94b961cf892ca5c71a741844f6d9f06047a23dc47b1ed94b86094892c9827036c40c846118254b7e35c86d4a5bb229c0928884a5b7291c96cca570c06293a526c65b0d192906304860f14812916522860514994b5e4638603119d4b5626386928167039c05952d38d7e0d3437652d18b6618ca967c64f248b1a2c922868ca59b341c63b831f1a954b2e0e68eaaa5930c948bc524f83a607348a54e1b86ae2554861924f1c354b1e1958f7ca49f493c8fe52c58b66197431952c3a27600ca960c35706d52f6631d8bd8a57f19742fb5249895649225e1c1d91785179630585e4a57b016c02e806115dd4a1606f867f25094aee30788baa48b45bc7978e1a808f011c9224fad80a23eb295cc34d05f20cca95bc63f0c4d155e2ab8346a15f09b41a283410d56045485786369a3f16cc68f52b58c9a3d7a959c0850586495a958c2a5255f178493b4e699cd21d3284ac49521294ab606a806ea5570b0c13e52a989360fb2602d0b70dfd170e1cd85c297ff183c8304bfb97f62e2a5facbf516fd2fee602819317f52fd65fa819317fd4a9e42787c904161f7a952c31306e54a8e01b8e5aa5430b243384da39b46058c0ab8c729d8316b4760529fa27604da760d2351d814a761018274967b150459e529b96ba15045ab52998946040a949c387079531161018e0e96074a4c581815718894a5e19386e4a52b106c78c529382c6056456f52918172033426651f1893247c2947c1dd1cc502ce15480b2a51b2e1c5bb928b863e2dfa77ac6231de94a260a88b84a50f01f415182811c854a1615182d0a5071dbc393528191261844462527f809204f293ece63029a02e400c8074a4f712841c483eea4f31774842874f0f32186293bcf7307b249ce00691df80221e828d9c38310b1442e1a990991d5a0daa852c50d1b6d427e24284b8a04301641164fd58652088c7b3d24306293c3e2fd842304a93afe17d86ae9d6f128c22948e791ce442a74bc1d11d1303c40f54d1383a23bc2347c68f0ca218c264fc2df15f1323617690a90d261a342e785d5093e16b433a9185058e0944026842900e932061a2836f039a495a63dcf5d065636cc1274c6781ce12247214c5b85ce0dba62cc059179530962ca86790dd530462f185dd1ab909c61388267023d2fbe0e6818896db039c75b487180b63a5a41ec45f166120d607a806303be3afa40ec38914323f542d983ee903312341be83d6840b09e413a82050c61202621680f522d11f763168f0e8fa303bc24c84730142007422947cb8b5a18ca3ddc64f0d191eb625a85988d67193c31945758aea1acc6e3882e8d6715d43e884010fde1acc298924b10111ace83486b28aeb1acc3e590690a36051435980650f9631cc0338c5900c62bd40348c8d0fba0bd440c8ca10f761bfc64f834b06c615d463390210f5a397a3ddc7dd019203142c1855b1b761eea3eec7cb0d6641a43ee47cb8d8a1acc40c881d16e615a40a287cb028a20645b985690dfe0d2c36282f506451fce2ad87f2903b20743eecdbb0fb91f2e37f91f306961f2c17c8322903b14dc0a28c5b05ea1acc29b8145103203240629021069649c437f47e18ab614da359c7e11b761aca400c20704a51ece2d98f888d671ecc3f088350d6646ca3f0c7e1105e206436f87e1065620ba3f0c8010fba1f842b98b7290031ecc200883d16e615cc40085312116207241ec7b30a1a21c464086bd0ab6142c41e47b3903201940318c7b0f662db45f7851b16752fbe370882e96db0194031852d16751ece63d80c9018a162403480651a2630445f78c1118f603240628589016e01940318b6d103e31340f5818f0f652db60328063193e2db40a98c3e982314b4608851b182220bc5b9881f0ab614944044c119a2631ec06480c50b1201940318e890fa220bc5b9881f0ab620240928bed189a019c092836518223092744c06900ca2fbe2b9909f193e054c5f74d13906a146c1958b6910e131ee40c8c7b106a146c68986dd10e1344e5b4883498f7008400a813d019203142c4855b103e2dcc689882f1c52)))) (q (q (q (ReplayFast.packedGroup 6 0x206e813864f259e45bc2b48b728fd3169480a47e185da095a3e4c1e50335003e6e3800e8f8340ec68e811f0d561f9a00fc3651659003e05f80b5001e007c42087e118be156c40d85250102020c3f481b50f9207943e047e98ab6009c00b855f02711f260408083036a302409187c08b0f2d5c19b401f801e007c69e800f0b0e1f7c3e08cb70ac6206a00fc01f0056005c041920b06960d5c54288728b0f14fc00780c3017e02d40408027002e020c0c781e503d61f24431882910e6161c2b78bb7196606540b6883318151f2600781e5017e02d40c781eb01020214041884f1952215c5ab87e904b6408c3e44857831e009c00b80830fbe04dc0908bf0909f079405f80b5031e07ac427853f0186009c00b854102da1fa45ab87df026e04842c18c0a909f063c0438081004e005c0418caf02da2ecc419c7e916ae04da414c00f25da409c427886d0c06217432e87c2801f003c061802b1eba0fba402c16d1e291f9601b8eb525591f0e04380851d0d003e007878f96ae34f203bcf2b0c69003e03b87df001e40e43e0400f831e003c05f8027029601ac0608081010a00a45a08ba906ca0d9c12a82370bae1e3c6908d33179e0a8c14192a28f1f003c03b808701021e3c637902917391e3e0a288328f1b101461343cb9b9a1a4a007c00f0f1a0f2c3c785ab25da030c06080bf010a020c903835716c61a9c176921a8f1f16ac86a83368797003c3c687c30f1e02140418b41066e20a41e583468f87003c04091028f1f0204881824b010a020c59b882905da0cdc1a58347248621cc42e90dd10d91e3600792ed018202fc04280830fca0d2c3c7878d06ae2d8c3538e3110c621cc807885c8f1b0204869833687970f2c353878c8f1f1f9400792ed0186030405f8085010616ac3c783370f862d8c42486a70f92486c82b811f072a1a4c3e084ad08f241544024853a2b6173a1e5c0c1001e4bb40618675005208dc58f85e1079521262d586c90bfa479485447e581020214903829b066d1e3e04080852079003e06080b5002e00a40078077109e01d43f2885d046e180c4368849167a21b44ae8081002e02140148b5725ee2d5c3ef83f1004e005c127836517521f0409b81210f1d212603b884f0fca217430182ed10d91f9603b87e51092092c59b484980ee1f9404080851092481c14c87e9040e086c73b87de9093481c19b47e5818202fc040808501061f945b183610f3e2d5c1218241047a0a643e492a719ca33a41418bb890530d5c16f83368fcb0d5c72647c386ae0cda3cfc6a71d8d1e3e0408083175e2fd45fd85e10e9a186c3bfc7990e9d01de71980768db70a045c1434996fa17045c44077817e38c40608083010a1a9c5b1834900ee2e9c37240778106030404280bf0d4e2d8c36d8b36801f003c3e1877f00ee0f2c2f0878d9c622172325c34d0ddd0f2e06080c3017e021404183cb0ce619d43f386ab16c62cf21e5c0c1005208dc0438b21010a2b1459385db0c6a214a03bc0c1005208dc04380850dce01dc1e58b1516422b14593848d06fa176c157864b1092214c3cf8f371cd6215c30883d887971b9c05f8087004e02142f088490796052c3c6814515ca2bc457d82ab091a0df4311864b1ed63f323c6c087010a184442b902710a605147e98ae487971784414407780ee178442488290bc203040148237017e021c013808502960f2c0a28ae515e212341be8e6907b10f2e1fb83fd0c22215c8138853028a2bcc7f4868919a901de01380bf018200a411b807702962b8a03bc0c1005208dc0438b2106fa12340408abf01062bf40428b150dce018406180bf00ee04140e083cb164a1be458d82ad065e160c29f81770e7e1cec3c0872f088a036406d861f162e3d6c59143cb81062bf40e0808716420df4246802b002e141c2a0857b0f1e1e34735877b07ae10fc1f883f708ba0f2c58e477f818200a411b80bf004e1dfc363885d029620cc2f085db15c62c9c28386f316491dfe35186a7018200a411b80bf010a020c5b183490efe1f943f3c087010a18da3f2c85310ce1f9c2f0834d16351dfe80d80c1005208dc06180850c3e19d43bf8abd158a1784430834d0fc92b1658a8623164d2af6595862316911dfe0608029046e021c5a28af1063e2c82007c0c1017e02140418aff1682003c3538b62801f2d0457f80c1017e0214041800f0efe17da007caff001e030c0608087010a3caa3bfc6ab16c5003e55e877f001e2d0457f87c3018202fc00b802906c240ec5ab8f5d254e08b4419850716252af65a08aff018202fc043808501062b1455e8558958b2bfc5ae4abd8d5a2d8a007caff018602fc2c4800e8eff2bfc5a1400f810a003c80d8ae4801f406c2eb87c3010e0204015801701062b7c55e8af715e2150424981c506fa2d8415782a315f62b9c562843f0efa1dfc735873b07ba0f6400784ff07e20fdc5668af515da13e41e64ac595ee021c578808315be15040408abd0056005c22e846108c62bcc57686891ca20f2c562884096c3021c578837d01062b7c249854101022af42eb807716c2111421f845d08c6394497a8aec96c307142498b6115e61df43bf8e6b0e760f741ec800f09fe0fdc5668af51ff22bb2728c6c9010e2bc40408abd0056005c22e846315da0f2c71783ce96c3018406d8e6c96bb030c91d4b41965a2cda59ed20712b9) (ReplayFast.packedGroup 6 0xb0c0a48b77039e3b3492b84a5171e2e345a48b8301ce185e33f8aec82932dfc5ca85e1001a2e446f08b8907ee0ddc4048b9309260f643bb8e4b0e9a2e0427f831f170a2e1c124824b03a22df40a48b82801b2dfc5ca84ff001a2e3c00780f100c6185c388c0cb05922e1c18f8b268c2f127c3ac9256801b185c27f8b7f172a003c0788063001a2e2c2548b4117021c4406887599d9a0744946471189fe2dfc5ca82bd1706039c33f878903ee0aac5c48b7d069201141408b3d0eb2083236dd07d0bae1d343a48711170a083412586da89ff13fc30bcde1172201345ca80f100ea373420f8b8f001a2e2a27fcb9516fe2e5c5c48e2909fe2e4420687891a7913fe5cb8e29172a2dfc2ee84ff16fa0d2469e908507e21d3c3cc86170d9e14ea27fcb9501e2012c7f88deb084a2e3c27f8b8a9c532e5433d8b5c9a7b2df41a492789a670fc420883e907022e225a0c4a901e2018c042905f05862e1c7668b2282930b0c04280f100c64acc5c7814901a1162e00785e10bba2e2c7808b9682030afc5c0807d05722e0c1638b9700ba0a8406780cb01ce122c33e87330e561d9c39b86470c92188c37386e9171a2e4c2c5853f0aaa2de4080832f02ed292603e81f7211117c618f8b86859f19f487a426380fa17cc5c58061172a034c05e80b9017602d41318abb01ea03c45fd8b8f16f62e0c243867f05460a045a08e4084c707c410385f317162e542eb80d3017a00ec202806f1ed21c4c38a8719171a39d42f887110ebe2e0c151828104c60834167861f069219fc1c18b8f08de11522f8c0fb171e17c4243848b171617cc5cb45f181ee2dec06980b900fa29241578b970bd617c46728d2182ae2dda672c14b02224772524c05b02ae1e745bb81b9149133560ab879a9953141c3cd4c5f8ee236f46d98b8b0bae0f6c2028b949873077c77d4c2b86c62e12613cb8504762df2605c78916f92fee03180f301a12fd60de82a70f392fc603e82ad0e592f9615282ab17063ac45c04bb79fc2121c242848909162e2c5c68b93172e2c8493d4385870a3f42404c06301e237840e98dd117122edc4048b8b171e0ddc24383f3172a003c27f84ab01a20a8416182c717023a8c5bf48098aca20225dbc4251e3e2ece7ae853a968306dc0dd81b916ee3f1c5bc41bf87fa2e520a4c1ef054a121c07384ab094a2e4c5c6807f02922dec0df8ba92111052603f848700c22d045d98e6b0e5a07240e28b7702922de25d9c37d175f0f645d4c5e117292e9e0e481c514922dda5b0c0f11fc22aec5a0803b168b038403744ff801a2e446f08b8906ee2e5c3b086791706091c30c400d801e03c40318ba7001a00441be8b8d17522d1425284ff0bc22dfc16380d103a62d8227fc0f11682018c24383db0a0613fc5bb8b93039e3f2472e92491bd22de41638b83170e070c5bf80e721112e9e5d38ba9972e1d845ae4ba781e22d042438b4507b20f5c2f0850309fe2dfc5bb8b93058e073c2558e5c968b003c07880630eee392c5a284ab16c316345c94b5d97062d261258b84968b16345c981d301a20a8416182c717022dfc0fb85e1045d2d0e3b08b9496830ffc1fd83f315762e446f08b88967b0a0416746198bb62e241a483f71f9a45f430c4a199bde2e2a41ac07d2189191607382b307fe4252087c46f23e102a60078b94800f02a42ee874d0e9e1d9c003861f0c462e340878a18800f0d2c33d85dd001e0a9479086450916125c5c78b93167a001c0fb8b81058220d455d806f0e321d7c1684b3d8cf61774152822f0e9e1e64714861a801719ec2ee82a5165601f403d800b17022de46ff822f067a0b0413f874f04f21d9c30f864696570a9402f87a10e6239040f681f70f2209fc5c086471f8a383c30f833923692b9e2ee884515cd043e0db80af021e12b459b8fe116f606e40df8b2a966f1284034867b0bba0a947eb8b8103ee1d346ff874f1ca60a043b3871316fa191c30f913f08de2e247b08abb0f1309245c2410f815e2e3c3b08b8b0f122cdc0878b86966f072c0e18b2b972615545bc47898712128433d8dd508b6117430f84b91e421e443c4410f836e043c5bc81c1164f398c5bb410f8aaa2e4c0e4810f16ed2c6e5c785d7054a21143948487091612245c58b9717262c845bd815716ee077458d48458006002c4224b2580fe12143944b218be62dfc0e98b21170e2c6c591c31f16ed2c862538b1f8df23b6258ecdef17192c6e0a5907302223d3a3cdc14b16ed1d867e585db07fa0aa433e84870eb61d5c3b08e6b0f361e2c7e683db1eae19245b6837506fa15cc30f845d171a21645c94b1597060aa407383ff212a2dfc58a8b1784762e1258acb83172a176c1ff867d01ce2df401d806f1eca1c643b58dbb0c352c4e2438495171e2e5c6f486f920e213147ac4b09836e398a524cfc916f10fe61fc8b5107fe36021fcc3f307f22d9a460c8c1149249545444aff8cda095a57eccd31612056c6244afb82b605840b18be495ef3f946154af595ea30e42318b8e95eb119422f8b8c95e703847838aec95e30ddc7e6413f80ae04fa576c45f213d2b9e159872895cb3a1425c4ae3830a380256fc8a3024a2202562c1250246221a55fc20715f1062608a8188957b03d49304867a46a2186329868c90bb013403a485787fe0fcc5a9484f9f560f1a419c4750a9a4a62414c2151f0d)) (q (ReplayFast.packedGroup 6 0xd245c782ab17020a945c182b1170e02b405582a101fe00b4331827704fa0a3c196833d16fa2de40f7907b0e721c2c01d8abb0b221c321a4c2b3172e003424f8be4863b1bec3518630856f1774159822f0e9e1d9c2bb4023805a00343cd85d7004608cc5bf4023863a00a4011800d069201f403f8b81171a0adc250858b97f6034455d837581ee1e421a4c2b3091603840f687a0863b00a401181c90376071c5c98b7b170e129c80042af89160ad439640df854a038c0f7822f0e92392c3a180df1726122483c807f1639037e2548def21060f9c5c68b8906ea20f45ca40c5857a39ea006c0c5157600341f883490bb22e2a062c00d018a2e3c1a48b8b019a1054205858a801b03145c7800d09122e4c06f8b371575037e0628b8f001a12145c683491716037c5c884251bdd037e0628b8f001a12245c981dd16ee074c0ac8b7a801b03145c780e10c9200345bd82af15760c745c381db01be2dda2ecc0cd0172373a06fc5d9018a2e3c07083491716037c5bf81b7017205649448b91084a3fc41258b7d21562e0a18ec2af15760d245c580cd01722d245bb831d084a373e1f3801d00e90c7618e8b9097eb05645c845d981be2dfc03d8b7903aa075c5fa42af801a2dec157807b16f2075469042af818a2e3c070864901be2dfc0db82af0e5100360628b8f01c2192406f8b7f036e00340e681d115762de45c3807b05621ca2070c0e101ca1762386c4ff16f519262eb8349171603145c78649157613fc5bd870d084a164c5c8470d86922e2c06683ec8c93175c1a48b8b036e0334386864907d20f441c08b8d171201fc6e7470d81be0abc5bf46498bae19241a48b8b036e10745c4803d10e201fc3864dcf807a21c269ec3f31e4d0d260628b8f06922ddc0e78b7b03ba1d5e2c88b92863b0c747428b968693037c5bf83490a0e2e4c0ef85f0869303145c7834916f6039424380df16fe017c0db8b49170e075c5bc807b1a7a1d5c3968e6b037e0f6a3abc0df16fe0a945c1834916f6055c3ab4d3d81be2ea45bf4b4981be4a2a1a4c0df1cda2dfa062c349170603143abcb4915750d265ca80c5157613fc5bd80df16fe06dc15280e306920fc42118b8b0bc234f493b4349819a02e426880c5157613fc5bd80e301be2dfc1528b9500be06dc05c86770f122df472e81ef1b9a01d41a485d5003a1fdc751875b0eae1d2c3ce822f1a7a175c6e78b8a9d472dec07180df16fe0a941684e5d8cee031455d8dcd01be2dfc5be81ef018a2aec27f8b7b01c60a945ca80b917120fdc5c58075003a373c2eb822f0e961d6c16840c5972a037c5bf80c501ba2dec0e78e6d16ed031672e80df16fe06dc0628b8b0bc2101493b82af85620abc5c340c581be2dfc75180c5172e0abc5c3831f16ee4754017814c9d4710843244ae785662b9a743c20304f939d62d9862d0bf1397659b8b9309262e2c2478b8d1cea192269ec0df16fe124c5c981dd03be2fd62f88b76966f07740e98b368e1b49ec5c640df836e1c345bd84ff039e07340e981d115763f8c5bc8b93170e031403d8b97170a08fc11d8b9517062df406f82a700762fd41bfc41706fd1c363868e5c97eb2e3c5fa8b8b080a124c4384bf58be61084954470d82ae2ddc5c2823b16fa00ec0ea8b7900f608fc5c181db170e0a9c5ca81dd172603145cb80dd036e033405c8591171e2fd46c98e55170219dc6d98dbd09a2175c5c583f109261c325fac05b036e1d6c3ab8717200e3d840378b8d17120fc423785b08bbf038c06f85d996f613fc55d4441855234f21bfc48910e10c765c88649157606dc06680cb09fe2dec0ac8b77170a0754121824b04922de45bf8b9517062df403d805f056207bc0718bf50f424a1c39587410eae175c2ef85d9063a2e043bd8e550cee19fc301830b0cde3594350820f0c3e2e341bf804508da1102742c1cf16f62e140b18abb03aa2de403d81dd172606dc24b8b950486092c1248b7f17062df42ee91a28c932e447f18163039e2dea062c649018a2e52324c49709222e4c0ee8fe2818b03145bf864916ee055c5bd8e6d83a217c2324c2b3036e073c5bd80dd1cda2b9a062c05b00d606dc32480c516ee07540e78b7916f601ec06e8e298f3a2e143ab8e2889231254245849117162e3c5c68e75884237ba736c3f1080a104420b8b8b17123c645c746498c920744734cb7b02ae39760a48aba8c93052455d864900f62de40e6879182ae2dea324cabb170e0ad40db8157170a2dec11f823b03a62e0c5ca8b7d1726037c33d803b092e1ba483c88710f22101420884170c922e2c5c48b8f0bae1612728cb831c9b08fc5c24e29847e2e0c69ec67b05a10abe0e88d3c818b033405c80c515760abc15a8b81170e417c69ec1db166f34845bd458b97223dbc5c4400780d2003c0688fd705420b1415d8b8116fe2e0c03e81f70b1608bc06f90890e9e001c3b384171e422e3c3118b37171915de1598483094e126c250864917262e3c5c6841701c215dc5924b418be62c9e25483ee901303dc7664759890a0de4220461997120ddc30c46db84822d0c5c144ff801a05261218b84801b2e540788b7f09fe00345c88de102922e2c2128b411bea3fc45c0801d006a2df41a481f70db505260068b9110122e4c6f08b8909fe2dfc5ca800f01e2018c2f083f706ee124c1ec87771cd6392c3c3874d1702) (ReplayFast.packedGroup 6 0x2e0c089852916ed098e06f8b79005e00b403e807f1702098c5c643638c5a4aaa0bbc5e302ed0d262ef811316ee07240058b8b0a0e02ac5d4817684c71294316827d030e116a0bbcf7324e60f7206fc00b1716044c5bb805d015601ec0e080df16fe15ec5c182630bbe175c0bb8b930a0e124c3998779069105de2ec8b87004e15ec010826301be044c0b48f4900162e2c0bb848d171a2c4c2fe417786c62e5c2ec8b870df2009c2bd8b830aee008400685df08e203440898b77038201ec02e80ab01fe1cac39b8361065a05dc29f8e148bb3037c2c5cb7f02262c8a2bdc363172e044c5bb8021004e003415e85d90b1611c61b18b9702262ddc0e0807b00162e2c02e80ab09061294255849f0e662e345c98b8f0ef211c2131c363172e044c5bb81c100f6002c5c5805d01562e0c2ef86490e661de413184a50956127c5c68b93171e11c61be8507037e0f5a131cb830bbe044c5bb81c1015601ec02e86490e661e4c06f8b7f170a0c7c5c3857706c62e5c0b4802f00320084013800d18722e4c13185e900162e2c0898b770a0e070401786e70af614fc2a08b8d08a60d945bd859108e22e3a131c00b1716044c5bb800d06c62e5c5c1857701be2dfc18f8b8718722e4c2838027004203442ef81c1015601ec02e86490e661e4c395873701fe00bc13186e70af614fc2a08b8d0e1718b422d4263801a46141b0862d065a098a324c11316ee037c5bf831f170e15dc1b18b9702d2002c5c5802f00320084013800d0906124c24680d117262e3437c873d0c5a17a61b091ff16c515de1b18b9701be1c445bf436381be2dfc0898b7706c6177c5c18529863e30ac5c3436380162e2c24a80df16fe178c0898b77038201ec02e80ab0e621ccc72587790a52004459440df805a037c1b185df17060f6615c823686c7037c1b1811316ee070403d800b171602ac1ec8b97170a090c5ca8abb0bb63a4a1ecc0df005a43b21b1c00b171600b424a90ed172d0bbe37c8e14828703d41ec40df972a05a40058b8b02262ddc0108027001a037c16381430906121c2bb80d08287044c005816901be0b1c2ec85d702262ddc0e0807b00162e2c0558b8504863a4c55d40df9e9246042fb86a90231002e0898b7700ba02ac38580df00162dfc2f98b97172a050c5bc807b038238a4385800b16fe08d40108027001a034c07080d109362e3a0a1c115022e02b2005c11316ee050c0898b77063e2e1c5c2800b06c62e0a005c00b1576037c38585d7015600bc2ef82ef09520f9c1f888450e510bbe2ef80df02262ddc18f8b870c922e5a005c11316ee1d5c0a4800d0e16037c0898b7709fe2dec0dd8a4905de2e3c07085d7170a092c1248b8316fa2e54855800b00f62e5c5bc85ef0bd23862524c5d7057608d41608b8316fe2e042ef8a488eaf2e1c18f814982922dfa06fcb01157613fc5bd870b0bae044c5bb80190eae056494480751722092c121824901ea12445c18b7f16fa2e3c06f8b969603120c0898b770042009c016800d1fc6055c2488b7b172e3f6c5bf831f170e0b245db80d095cf2e1c7eb8b80907b044c5bb8021004e003441e470b805e1c2c1f7483d9e5e03ec5c38ea925151dce0558db3170201f4438470b82262ddc017802d019e120c253849b095208dc5c98b8f172e2dfc0e480e107d62ddc1f887570e162aea003c007172d1d5e27f842517ea2dea39cc41717291c367268b7e8e172b9c5ca464980162e52003c007172917b65c685d724f517ae22d855d08a917660108027001a034c07080d1093e2e3a1a4d1df07b90ab62ee8b948227003473140ad8bda17d435740ab805a0a8405582ad172e08dc0568b770222044c14740ad804e0a84010800d015a0ab45cb802d015608dc32f80d1172a175c1a48b8b0162176455d8405028a055c1ed8b8516f61de411d871b16c22df22ecc4ff04864a245bd4577971e3f8407a844596f60f660ab8aba869302ac1a482ad172d0d260178b40855b0ab405542ef8042009c07a8ec4815b02ac0568b97055b0aa47284263a0f62e32056c0ab054200b411b80ad09522e2c2528b8d06fa12ac5c9849f171e02ac05880ff005e006401080270bae2e541fe83d90ee61cdc131832d23fe41ec147811716f1098e0568667054200b4006827d17020ab41b08b86815b02ac1508021004e00b400680d1015a09f45c082a317060bbc1318c2685df0bbc33740ad804e0a8401080ab005e006401691ff015a0b5e11b828f8bd648da056c02f004e008400c91ff065a02ac15080ff005a003408984e3022e2ddc22d8b79171a08dc2eb85f317160d0c5808f0b172502ae1508021004e00b40068b7f05660ac415282ab172e2e1c5c18b8106922e3c055900101a22dec056827705ae3f3c3ab40ad96fe0ac45c380ab05662e5c0568c39172502b65bf82ab17020acc5cb862d171a187c1588b87015a0cf45bc832d054a2e0c0068027054202ac5fd8abb004240045bd8349171e02c407f854120f61cfc3c0844508860df47f28b8b1ede058c5c840ad96fe0a945c1800d004e0a8405582b1170e008406882ab170200b41728e0e81572dfc1588b8705420034055836105662e5c2528b8d09522e2c1be84ab172600841a48b8f05562e041588b87016203fc196833d16f241ec39c8e6b037e2eba055c2b3172e12945c684a917160df42558b930042))) (q (q (ReplayFast.packedGroup 6 0xb2c0068b95093e1784202819d1d3a397c5c68b93088a043c5c0874d1ca61c4c7b08fe31712109c23784ca821f4acc6b2862d004a1fec77e88588203008c0548b7f054a052455d85df07fe121c5d487068153008c1658149157602a41638b97021e2e3c0808b151715040608080a90046043c5c782bf17020a842ef814915762e5420b81bf046a2df41e8817c820302a41638b970046043c5c7867d09160afc5c0807d058a2e1c15080c100ce177c0a48abb001600341f881bf16fa07e45a18b8b172a07bc5c984410bae052c5bb81c7020107be0a48abb00b6002c0e5837f0f3a00d43c1822e837f00ec140806f0e321d7c166410f81520afc5c082c7172e008c2ef814915762e5433d8b1716fa3964131861f0c461d6c5c68717021e3d845c4417d83f2008c0a48abb01520afc5c082c7172e033c060806700162e34311817d1ec22e2402c803307020e1c5c58639080a176c11a89e28153019c00681bf171e395c5c680a903de2e2a054c1bf171e019c006849b015107be0df8b8f00ce00340f78b93093a02a605480d083df06fc5c78067172a008c0a48abb001a003c068849f172e176c1548ba71d3906fe0338023059600345ca800f01a207bc2bb8b8b0ec206fc11b41ef82922aec5ca80230bbe002c00682b7171617cc25384a1172e2e4c5c68233029607bc16742b78bae052455d80230cfe177c3b08b97094a197c5c68e9f0eee1d7c94282d3170209fc269426385462cf20f7c1c916ed038601e840b15e5008e5c180231729037666a8b7a80471c34011800f001a17742f08b9717160af449c4023804601940338b770a522dfa011c0e1172e003c006802316fe07bc1ee80d08047098c0708b97001e052455d800d1d52008c5c5823916fa037415b40238572003c005800d1bbe129c1f283e3171e2e4c27f8035004637c227fc14915760ae4007800d1bbe2e3c20b8679168a1c643b5861b0d9e163429d8b9084c7098c38642b782922aec202803b0906002c0068f6900de2e3438984a30ee22e4c65483da84c703845cb81491576003415981ef1d5a2e04131874d1ca61c4c15b8b8b092a15ea15bc149157634cc0a48abb00de00f40898b891fc60e0420e83e883df0acc007814915760034067848309fe15ec5c58ddf094e12845c78b93171a19e420b8b25056e07140e581f716f22e1c5c0833d1fea07bc5be457b880a1c1a27fc14904c5038600781491576003405582bd171e03440708483095212942558b8b171a2e4c74f807f1cd63da401d8b7d04722dfc0a48abb001600348028b8719aa0d9c5bd422f80660e041c48b89171a1024576414996ba1e245ca85e3172e003c031857b171e03d400685d9093603445be8149172a19ec15085df09fe2dec2ee81ef045e37fc3a582810eb62e0472a82c1170d178e5ca800f00c615ec5c780f5001a176424d80d100160b1c1648b7f170e0c7c3cd45d98af62e3c07a8b95001e13fc5bd8063001a2e2c2ec85e3172e127c06882c705860b245bf8b81170e1d343a5875b1b26302a2f1cb8b0af62e3c5ca867b0f12373430c45d981ea2e540078063001a17842ed8b7f172e0b1c73d457b8292002c006879b09fe2dec0068591172615ec03f807b171a2de425185550b0515ee27f8b7b03761e2427f8b7b0b262e442c88b930bbe2e540068b7d03de15ec5c584a7084a49c429a457b890e1784844437d890e0fcc78241bf972e12945c684ab172606fc1be807f00c20384241800b001a08045c082a3174e1cb47358ca907ad15de5c1867f0bbe12a42508b97171a08dc0fc820116fa3f7c5c042cf882e016c03f82a909060b3c4388fe5006a0e046f844419c9a129c5c183ef07022e2401e8389171a11045c8841515e619fc5ca4441a1061ce45c4927b007a2e345ca8e4d170619fc5794349895a177c58d42d78b5a174a131cabb01bb03745bd85df17060da45c242439c6e2de20bec00d00ce1c643af800f01a23aa41638b83172e177c2204143838e2c245bb41179576108406fc00b001a03160a58fe2815703ec062400b805e002c5c580df16f2045408b80ab09061254249848d172e2e4c5c6855508b618ac35786f3161502ae1218b93015603842ef8349171e2e0c067883c8157002c5c5811316ee050c5bf82431726008401380ab0376071c5bd8b8709fe11c455d8b9702fa3d8c5c7864506ce2e0a0bec0cf06b23b62055c14316fe002c5c582d7170e02ac15d82c105922e0c5c08b9700fa07dc8f640ab8156098c0be8b968157050c5bf82d7170e002c5c58ba902862dfc06f8b7902262ddc02e80ab005a20d43d08b8103de0cf47e28b7d1fea09fc7218b8285af044c5bb8143251505f60058b8b02862dfc2f1863b04862e4c06f8b79005e0084013800d00fa01fc0ce8b81171a128c2aa845b01a2385431786008287044c5bb8e690286033c05d82431726037c5bc800d1ba205f42c1414381be2de408b8115005a0b5c0a185771576002c5c58e4d16290b5e16b8b968aef002c36d8b8a88e312ac58f414384862e4c0898b770042009c0068b8f1ec612745bd814301a10d260108027001a034c07080d1093a2e3a121c34916fe044c5bb81c900162e2c28380ab1c9a2e0c5c285df048608ec2388abb16fa00ec037871b0ee621c43bc85d7215911c61218b95080a2aea1eec11316ee0aec2f843498692) (ReplayFast.packedGroup 6 0x19266658c5302ae2c62162c2c5046d191e1938645862a1a9c370462b8322165a2cdc59b0dfd18661ab859b23e5184e25a86868c1b121c25c460180860e8c941808e8be34b8c2e245198a32272a2f6c6110c1e27d22f4c2eb06e5178e28f87ee8bbf157c6b145d9877217522cdc36d06d6492437e458b80d2478a2c4cb4f08c22d322c2cb9f190515ee0448283106d15de1c583e68a9b006c01681388a532b7c0918121126d13fe07580a488b7157422d848089a703c482f44c38d961bfa248c49908a511c612d922088870ca47d744418212062a21fd0a508822a0c220843f09ee110c81c894c88870c9c9218316888315842ad844123d22842220c55b08824294221904910ca2a62221c441087e156c27b85610a1a0fc4221853b20922a3425881e507aa051423b8959092216c49548e6308e2312a248c327062e31c417f814c88ef04840b244719bf23bb2222c38b07d5110e1f88bb28883429421f85610ab614345108a93156e14c44f78a7d096207942b5859a887f23342b0889f0ab622e421e8db111690f7627184e104310f468c986ae86ff18dc14e84a508ed002e0058cdd06ea184c3068a9a86eb337455285bf19ba40621a4c04301ae064c7ec8174865f09b414e42db896a1a02169cf8700b23ce2167c64f0df90b3616d8a4c857f49648d482e91e52480215cc64d0f650ade3298f24855b352c694832f19850aa680688d8854300bc00e813684cb099409181251105099645281211275098e48084b511c908be296822e8487021c2518ffa8467233c0908970845f146c2928a3083ef15ac54041ef8ae6297a0dfca8f152d06760e68e8882fb07642614177967605dc5f4816115d105de0ad815515a10526173836a82870fe42058b5a822f01e415182831c81044e7cd92930c6104066d18afc81bf18ec3e540dd85ea453c7c340c58a3e3e52058c1df0b1102be13686368153112c31b407d81de027a037c1cd19d6489c08491bc807b29a4375403b85923ffa01acc4303262e72011c0491e7d002624480db08c215040ba873f0e761e04391843f0012023a006c1d723dd002e61b8fef189e27c2003c66b0ce6129431b400382262ddc0a48abb0f22000c00380f717060a9c5c382a317020aa45cb82a516fe02c40898b7702922aec0058b8b001a1c4c62f850708e22e4a006c00701ee2e0c0058b8b00060a945bf8b61184d002e00182a317020aa45cb82a51b7a2dfa001c00700062edc0898b7702921112001c00302922aec0898b77170a055c1b28b7a8007044c5bb800702922aec00183751705000e0898b77170e4a2c0898b77170e071c0a48abb00b6001c06980030f3a1c4c01e8b89001a00d401d8b7d03f2001c05d80b7016a052455d800b046e175c0198bcb07022e345c58e9d172900360898b77170e071c0a48abb00b6001c06980030f3a1c4c005800d19aa2dec0118fe080072e1c0898b7700062df418f8b1716fd00f600381491576002c006810f1fc20372001c2cb0292081c1288007007a2dec7f08149157601f45c0800302262ddc0698db30bae056c5ca867f082e01bc38c876b1b6e186a01ec1491576044c690402382922aec00380d30e7201ba003c1011716008c00384a7174e2e4a003c1011716052455d802302262ddc0e38b87015e00340e08b79010601a40e48b931bd2001a011c0c5171e02bc0808b8b004602a45bf82a502922aec2ef80df171200f42058871108a01fc2f640df822e2e0404280af02022e2c034802301522dfc15281491576177c02d800d0702037c396807f171a128406882c3172e050c2eb884507e237ba0a1c0a916fe0ab40ce40df82022e2c06f83e701be03145c780af02022e2c01180a916fe177c25484a1172e2e3433e807f07d6175c0bb8b2b170d045e0628b8f015e04045c5802301522dfc15281491576177c02d807d106a1cb42eb8717021e2e241c080df20fa02cc5cb40df82922aec0628b8f0e2e043c5c481011716107406f410f807a102c5a240c5815e04045c58069004602a45bf82a502922aec2ef805b001a126c0628b95001e03441618b8100fa043c39688350e2e175c7b085851711043e0628101171601a424d800d172a003c06882c902862e1a062c10f02022e2c0be80c5171a2e5c0808b8b09360034034810f037e045c7eb8b810c4602a45bf81f7015e008c152800b0e9a1d243a787750ef61d9c1328647065a19dc266845d088614fc0b78242837f04045c5849b015e01a401180a916fe0a942ef800d037e20d40bb8ae6837f04045c5810f02fb175c95441778152162a08bcb87093600340e581bd17262dec78f8ee919261622087c1011716052408b40c582022e2c93d80a9001a052455d800b021e431c062410f82022862057c1491576044c7f1848302022e2c034800d09222e5c0578b930912123c5c78b8d0842395c1e8865709a102be2488b9702262ddc0808b8b0292420c5c480af171e10842228b211fed02be0a48abb015e04045c5802301522dfc242840b171a0d2493d41018016003408780af02960402087c1491576008c2ef80a916fe0a945d4857b1729040601180a916fe0a940a48abb0bbe2ddc08785d7172a15ec74e8493171a2e4c2228101171e15346f3410f96ee008c0548b7f054a177c0878b97092a05140bb410f96ee04045c7802301522dfc15281491576)) (q (ReplayFast.packedGroup 6 0x32612c80de818f193c7d040b792f6144c4bc408d8d96130c37d834b0c760ccc34e862680d31974832406780820a140f8808d0e4a0982012c01502624652010c589158500560128575064e3d9c012832b002a081c2ba80251a92209c93a8fd5105a428c4124015804a1b9400a802516e615ac29884010fe500562ba8025004200545b980671a2204e4034855f103d01a6815802480cf00945b98573028a0c040128b731a920324063885f24ea3f542f1886f0ce621441b38603160a3152032c50d1f61018e2d285e4804b01940348015016e00942978015016e008428f813d064a019c0318b0e8a5f15941e7451f816e2c4c2ba8f9f0a6e212a034cb1300d2018c2198537016f158c032c57516520bb4034806700ca0c9405b8f9f062e1e7c28f886b105e2134688814510b60d9c5828c7e8a3f2ca419280b70636019c03483170f3e211c68883671601035615980d4816f008400a813909ce0c9405b8b2905be027c034806500c6100428f87c70f7e20bc3fe814518da2ba45ce80370f02022c38a88030e860edc63583770745147e010801502720c946db852f0a1a2ca4176806700ca018c28f8101105a0d9c59088250c1e4b32425c06900c610d421984792235211e11182ed10aa212c42388558c0a183c42a484b85da088c425459983c61662594c5e30ae92c961a5836e8bc7019c031832504a914be29785e296271ff42008b1296473324677859119d92c86034806317552c7e17d8a18963b081c7c34175820a05d258dc53f08a505d629f8174962f14342774b15814606d2589c5e31b6d14561ca85151c19211e304884690b7183c301885a813b027414f4b0f8446094a310c2fb0c412c2e35683169613183c96f4b0586962c06033806525992bfe31e868095fb0eec79c461986ae481c30c4843a16e166a3c9c79316d6210c6c74af393b6403446d4af185821e823c9cc9d0f262d7a573c6a31f31055e66b8c7702ae2cfa56fc6790cfe351a550caa1154644a455940b3891602ca569cad317a6039c5e34ad381b2036c69a4acd85022ee2562c6fb06c12afe03c807f175912562a884a3071d0f6e24a83da957b0e7c2364aa995522a94551905d150d038e1f0918081af035c62380d91731035e07180d7173512362468c89091e323a246c493091a3262271c6af09c3138c2708032957735c433e8d368b0b2e7c2c28ba108ca325201acc49188631bc5ce8c75006a06e40044aad896a1a1431d906922de14342b4904e9537144c88e4a998d6a2f2254bc0af094a3e22549c2cb157d16ee6dc8a2c84d716ec135863294bf09b414d4119830e138c08c461781ce102430b4a4d810a421a19dc1d70676062206ac0d52129292605c80cd09a128862b7856b139528661ab83409423017402f8c5c9407018c02492c293af01341e7496f8d4618ca4b6c003182a0a0c60b467b9b4219ec6a0496b95622ae43018aa892c723f448089538c0623e24a3c6fd24921bfa0c6c18d036924e60da855f244506362af818c8e5303ec26847238e521c8a40cc7891d5e2062174c2e9234e3ca249bc26d0f9524a6296852b139117e635386ab0bf1242e252810291b3145c26d856b1c4922d61ce84ec8b1f13640b68feb09de163c0cd474187723ce2106c7050e8208323a3c0db0e8d227e090888890e31294229486582da39f242bcad302b62faa422c15915990ba617485cc907b2b144548121127d20d63308f5e85d30ba411485d4903b002c6b747fb84220874019413f9c1604fa3a3c461090a1d1a3f7d2dd0246048449e47dda25e423a3ecc2f7207d1f5e6d98237058e1f2a3d0c6a70d5a3a1a088c1111cf11e761a68e228f3729a454c473381f21cca389c6bb0e2510fe2b1843e8f270ff442b479189162db23bbc4a1103914463bb8c928387032c2884005838600123c4c48d214d1c6607d871889a7018c2694783890e34f23c0c03725591de625287dc83ab10b455e418d83aa063223dc0ef08f51d4e03087528eef424c501451186b214423bac52d2405041e00c81068ee705545874767937e15cc4eb475b95fe09520bec55502f91ba602a81370ac63f72201c2c30c5a3e021fcc3f715e10fd60e586e92061050e0a183f908060fec1fa8b4e8287050c3ad840f080e2d623adcd7b082a2d2a0a1c1431af9111635186ab08891d3e2898e0c82c732d4663816316091cf629186d28b4f148c26c88131f721512285c9470a36169c4b789470e9e25ac2b9850b209e24a2285c9470b4e25bc35e855d0a16254a2d3c73d12521d6c2b485a68eb71d3c4b584b50eb6165239ec55d2039169e39e896d0d8e47cc485876721850e962d085a707491dae0a28c9a8ecf251c1a5873e8ebf1904340433f85d607a41b9409b867e026c8ff474f8e9e25bc35f8fa10c7645ec4a3474f8ebe1d3a3b0c2f125a91d7e4a3851b0fb21f5c92d89630d821b5a3adc51b128d1d5e2b9864a8e9f38cc4b6474d886e3c3421a474b83a63b5a3a4c34d1d011cfe17c8cb88e7b36ec4a3473989ae494a399c49f00751cc6091906a8287050c6c5472d85be44f2395c2f720691ca63948aad0c862aca394c63f0c822aaa391cab1157218f455b4719893e3d52389c5a50c86179a146c08b05191c4632e8f5e860b0444182470d843e42a47c38e3f22ad1c1e2d687bd02651b6e978838a8ca7079423bc14508ed) (ReplayFast.packedGroup 6 0x209e30788259b76271a310c3570c4201ba40fd0eb138101be1ab8e01163e0bec19292c123fa3ebc16c806e802b00545264817802a210a271c01509c5138600a84e08c33005430c4813802a251a3fdc0150ff50ba600a82e8900b005470d4733802a1cca2cdc0150b35026e00a809a87bb00541ee4243802a090a34dc0150d350f4600a83d0856f005415b4803802a395a1c2c01507091ff600a8c5881570054055403b802a00ea148c01505211fe600a8ebc8fef005460247f5802a49123f9c0151d811fb600a92b28fbb005491842d5802a0b523e3c015216d1d3e00a92568e7b00548854709802a3e3a36ac01524910afe00a82be8da3005464046b7802a449a34bc015179508ae00a822a86a700541a94629802a464a25dc0150975189600a88e2872f00541cb45f1802a47fa2d4c01524150f0e00a83c28b4f0054794458f802a417a2b6c0151ff9144e00a8fe689ab00547b8446b802a3d8a221c0151df1100600a8f2e874b0054768437b802a384a10cc0150431034600a80d0806700540194331802a36d2194c64f04da02dc37d425f8aea3e220b7c4c9078e031e4f889ab0e4a031a093c6d913910236926808d0aba049c4dd8dbb135d049e0b790bb04be13b434b86d7024d097e392839f1b76267a0b6c25b0c4d049e4d5900b139104764ef8dbb1381031e25a8d80811b38cc04680c7136225e42b2888d18ae26ba063d0bb018e36dc4ea40c7811a097c194840102da031c44887f90d720be43fb87f509b211742c788130d42049c08e837b074a0cc2194cdb71309031e26c8329088641b42b4906320ce031c4f14443818e2252200c56501190cc628889d884fb09f495582c10df90ca6327918304b9097e719825e8553082c2f8425f84c2023412f832913aa0aa44c243298016003c19483310c1e274c20087dd2246274a200c0150d960c942cd834b0aca201444b433186620e3e92589168663005436583250b360be41a5833108022bca198c32505be086c3f6432992fe183c4c1425f811a097c96f89d5055315940b6c89902da3fac2b589c884bf261412f86b712f509864dc89b31376183c36a86b7135d05be4ef816f16d2270212fc5130da50236719808c840b0b04102838f188902de79b82610d650236046899d134213644d18977135602dc32289a7018f168c23540b7903e26aa046c08d016e0cc406386cb0caa324c1a5832904be274417c926b0551097e12f89b71376168c17c86b908861a8212fd0670ad2136412f8dc513d9097e12f906688d70be435c86a084bf15a42d340c78662031c4d889d514521d3c4df40c78662031c12f89b7137626d435a82f914c2110e26d89ae84bf110c4f6825f0c7649ac65e88de8887110c30289e3087a097c31d926b08d62372221c817073e1d3c4e24331939a031c4ed833113b21954649834b05f249ac5794331887a169480a863b0c52096c93588da865316cc95a8dd50bed097e21e8e4884bb0054327868b0f76409c18e86311e5e1a8c167417185c61eea0b7c52713bd02de4bf898512fa25e41cf80b710250236198808d1342267426c9069205614341948bf3121d0236198808d02de26c451490692056143419484f3024a24520b7c08d066205bc417843d1c9218ec368916e82df02342218331136e463c416408d88860cc426a89b313b6273421e84d913ba1fdc3fa8dbf1b8a05bc0b88569209a45bc4ec863b011a189412f825d0b521e8c2b68f7b155a0e8406c870889ab26044bf897912fa260c21e839f0fe6205a198c80308860cc44d889b7136610f426a89b50d96392431d86fb0da315a46d789ae89ab41344dc433188861cf43e384d513a627ac4f885a3087a13641cf84ed20c236fc7bb86d106611356221873d0f8e0e7c26a89d517fe274226ac4430e7a1f1c1cf84d5154210f43f9c7f31c9113561cf906109aa27b23f6c7ed0fc51fce33c84668f8f276c3e389de8fdb095c73783728f8f27744e6843d09b236fc0b4816d1122148c7418eff1ef6046c0f1808903691cf64c0897f13062614307881689ab412c34a86d48887110c26a838f0d5218c431b8663010a1fca26ac64509a9144e289897a8c8b2bbc6ea871089ab002c412800b09aa1f1a1c7c6a5071e125479d44d58886002c26a87fd073e19146d689e48c8b441427689e70a26270a221c73d1eba1cf42218977133a268426c89a3134a16844d490a3040e191448782f70d421b044cf464586520c6c322811b162d110e39e88270fda25e436387f30cc6255491286350696311431a863104b21aac78d84431221209e39e8827073e211c41689d2908f209c1cf884b0e7a20bc413c73d104e27323f9c0150d8e0cac42182eb06e607a42b3473d8e7a1b2c2d9865d0e221abc6ea91808e7b002c412800b0f8e002c1e387f30e7a0e7c423473d93e2279435a873c909744144e74847899212d46c14803935626a44ce89a30c1e1ae440186d2905f0e7c416cf971025209e26c830120d2245c2868bf2904b26ac56a89a4903f268c4d286b5236e200e289899e8ffb26cc3f9c9df13ba276454d89c08f8f26ec56a89b48f7f0e7c882474384da46ac0574725937629bc4ef45e590f2082c44845e38aea1aba2c4c30305f604da2bac0151dc514be32e87b28a3f0054752417d82fa18c2200c65d15de37bc7af42618b723ada06fc51b1251))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc9c59386e4965337e48884b27864e1b7c35389fb164313dc18b49a793a2269a3f1c7e3063527be64889ee962f31e4638867d18c92c561a690dc9627136c7734219876608641e14b0f84b24ae2584d1ad0da52c163358d70960324443494af198822dbc0ae8ce0909b398c7e48ee10172073c58a4181804e0602062c6cf018916be1ab884c876716bc1d94abf80f62afa505c33915e1273e0d784f702750dfe1bf86328da3481c368411781b2045a148c08105211cf65ab873c8af70b2c2bd4009838a00223f9d2ed0fe51f7690387dc80c71b04031422b845629ba4d3cd531aba0fcc6b545238a464572412c3250b56088c5058f9f0fc7015c79647a19dc2053417f8316849b0c943f18135104a0b7c12690cd134d17f61c986a50bf909367d7821b049a420403a8d2301761e824d3c21b139e348a333c667102d243e0f580f101f2243c12a4497a2f20bb424b89a695e7088402b831a942b227c1cb831a91bb08bc36c451f8d96137c1928a15062e1abc11088dc89bf0c9435684df09ba147a56fc927085d2abe16f82568cf72b7c33d48b19f6a22c232fc3250436197c16f8f2d00e2095a553c63f23c118165538605155d0a5614a8fbc95d3398c73281cf06d90e9e1d3860925752b8e1ab84c2874f231430288bc8027004c3b783a691e7183c4794ac5893a127c5624ad5893e19c2564c3bb0ba9108e21191d2958f10d421b83e1079d2b0e61882508b5308bc6db4211803608449344181805e00643ee85a904ce06040684abb897e19643484aada3fa4b049278eaa88b713042ec83b90f7a3bf473385af08b507be2b781ee95371aac17e82ff0b4e173208cc30302312a2617681d784ae095433682c70d19050619d81d702820c5a1dec3bd075a18a2542ca6f0442084c0124a6f862a0c6c0988628804b00943148316892f0bb48bc837303a20d8432b82351e1e491a1fac49707e9298617d8df31f020d02526c0cb04ee28a218cc2fd063128a61aa909893d71a341b586930e660dca4f3c3e30b0527962d8874e903f0b9c40f495592aa0a5a4f1c7c724112786075829a93bb274c8bb49db801e374c7cf8e3913b30ed417e889e93a703bc14d478d8f1a2dd45a5840916b127468cc8b39080a355a4e7d08104ad2736077915e937f461c54449b7887a096c0458bc0936b14841b049b18276000a4d7c0cb06aa443a4d3c361134302ec11a9058933f44ec09c499d8b5642341c091d693033bb4349497f84b21cb236bd1a9044a00ca35ac6d71f2a1ad24bec5370e9925e605d80cf099d25a68048e17099d1ad634c86b5061225a24bbcb270d1525568af829a87670ecc2e644c5a2a212021e1c5d507660f0a0a4d26b21721ccc0a444bd898a12f40684947893a1a2a494d21f24fe10da48ac0b923f1244625f84c701a1243e1478690920b3b4c21848e388021a2a44fc135113d2376097869a91b736ec4a4489f825e00ca334c6690cce034244ac2fb142a0c941108e09244e042409c488d9576359a444c4b520a921d61a987dc904b0bec1928fae8eaf157c4ea4755869a2a1228cc519011a27d44c286bf0eae272235cc55b137517b69648f8b0bcb074471e81ea8a33465c35c808d0a321b5a062c5ed0bca1d5430780c5138d1d562f685e5018a270232fc3250fc517b671a92df0bcb02344f085ed13e5067e32f866101a105be32f875509423d7a046ce33011904761ab82cf23e605bc6ec81d918b6467205bc64f016e0b3a046c11d011a179444483570ac226ac41288df0ac62264045817d233a05a443a819f123d21d646d888882fb193c1678ed50d4e1a8c0be8342904b179408e808d11120d5c1738563104a316c48f924f05ea21d418448898bca2614046855b0ac6275444c8c57139121e662d864f1daa379c7c14875840e301c14f48258ac601ba2f2c6b901be1b5a23bc0eb06dd08168b588d6816f081405b426183ca146c23b411d84c2209408e85e5111221d4446834b218615a443c488d8e7e40e44894889911a047243cc1e50b2e40e490c4875913e24122f2c825023a098443c888d111239dc2f28875258e0d2c39f888e911b1b1c195861890df12d4638482586020476412811d112a21bc584888c90df237446d898510de0d2c19287ff0b360db435386cb062e2724772800b028a31da46ecb090239236e130806e912b098444c88951121227e44f9036912b435c92f888e911b40e448f486f8e7e2722435d2ab05351c0e365865d0e05217e0bc82d4802b07a40f38dd9002a05fc1a2485b973a31441428c609033150440c481386ce204a42ac5750c71117e42a885b08c2117c5e6485b9a9a11945e8402180422b2422f8465158d21565e98d6108c6353a428c2a319e9213619b87c6909719bc38048478dfe481437e48438ad6413a412c82513e120be129824f104f03cc03a42618ac60232093c24f17f6094a046c08d06ae481c093832b1009049e09389bb011a0d5c1308c93136a26cc85d906284c30984093c08d024e0d5c413924f1c8d209e0468127104e0d5c176836f105b07ac07c86928633153418c482785da207e2af8357240e0dbc8ed81e70e1205bc82287010d4612743478f6c824f42ec093416f86ae47dc8f9412782de159409389c90e722262037c357064a01bc96091fd15c63aaa3fcc2eb0ff105be29e816f024f207c4138dbb024d) (ReplayFast.packedGroup 6 0x2b41c943e5842608841118de505d60b6411c82770f1e137c18c8d6f0bf20c5c28f84fb154216d46f7898307ca233406889af0a32104420b424d849a0352412c4c90f4d197e29d82798d9e035413c865e8ecf13441b84719811a037c3358dab0a73212c4f7452b8ab614e429587668a73023406f80390b02369a261c6a7164111162ad856108ae0f9e6fc8372863318a444f41ab961613f206ac32501aa06ac18a831b0d4e1aac024899e83ef09043cf41ab81aa0c940a1c24721c60dca06ac31901aa3e2c96481d11059035618c832504ae130c18c83250f4207dc10382230442084c10d84450e32050c04683e70a7206ac053836b058a268c22f92e701aa209459c8b3516662b74560482596a22b2c2328b66835714e4111821b03ee0c9411082130e32050c046855d035616044ed40d5903a20940ad8c6d173a035463c482597aa356406a8d70903b340c0ad8c528e330f1c1e68383160e00bc2dc8637058620720a1c1f70986111438c8539028511166f78ff7088a18c229cc21306320c9451085388e33130c9548535035642f2261c319064a095c7ae90bb03ee209419282210426086c41a8719018a130a41ac5b3079a0e0c31b802f106a207613a8139244d1c661f382211eba14e40fb85b306320c943d0814304aa17d44cf817687cf0c641928b2906e50c6619281f705be0b641f383190fc60c546f9831b05ae1aac9178f2d003a1c648808f5d0a7242ec85e85188e3337bc8ea863887cf0bb4192822313f614e485d881d13f6088c16c82eb05da0c940fb89a506ce42ec29c81eb0e3237e40e68e010a321e9c1f383811aa126964fd8539064a1e84080471994921c644018f5e8bb7176c2ee85e11abd176e67e85db1a11268e4d489a52146268a11ac19f046a3d7c22680d094433d743c94855899a127c40180c310a927ce7fb863887ff33f41ff8d009307260c7fb49e9800e18ca4edc0391ad926363198635010e15d2193c32706e507de0fb898d13b63e2c1928e6f0635276e4c681f7064a1f8220bcd851b02105c5a849d1864e3d9a4dacd510a3126360fb898d0492438c7c9498d864a263410d89b5252e07dc96482ed0446225412a8d130d2217cc3d385188be717cc7fb49b583ee14e41938d49151126367c581f6829340ec0a44983a3aa17bc1c5451d9a4e357463b8d771ce235ca0fbc32503ee147429a92971ade371c4ed41f79b8e07da3b3cd8516de42f420592a91b3d0f261e484c907021e9a338c02f003a04e2268c0bb019607aa10cc4c909a208622fcc6a70bf21e7c33383e50ce116d62da85fb221a0e4a164c2c9136900e65108766806f00e401b8002919b2cbc5b8862316c9212e4f4884a8f270954162836a8f1b1e343c948c386e617941b5488d9afe42fa431cff100ea04d418d473993a22232027c04f0bd2027a268c0b50186134233ec3c1099119ee33d8dab1a8a19f46cf46e18ac2132213cc32722ca0c9c13c87390dc23774364866b1ae227a446147399eba1ce443148c393e6225c4e381e521f62332431c66b1186218c4f4898313964b4c4bd4983864e1e8463c898d1c7637e43a58982931b02c439f89839aea0fb447dc5071abd218e4f989c70e92260a13cc3270dca0c044318278911b2cfc6b583ff1ab9218e1808f5d0cd6230c19387a11eba223471d8df907da1b7c3538315062e438c27c886291870c9c47d488d9eba0c9c3d0873f07da1b7c3538315062e088427c88631bea407a13ccf5d1faa093413c8a8114e629ac4768643141a403c12c825b069642644c64279849a3d7419388c31c760dac6fc80f705b20fb40f58a6104f2073c44648c3849a3d7419388c311f713dc91348c39c8a1e8439f83ed111916de35585b50b6e227e44f8316911b05146308c6d07aa398447d48639aaa218c31e863f028a29da431cc7718d60fdc63647399faa02320fbc325035643fc0fb84c38e7227220fbc4c310c643fc0fb836d0a6a06ac6fc9111096e359a0fbc1ab0a6a2234669836703ed22361a5888d13161af440a488d83ca23420fbc3731bf24a840fb888c90c743fc4678a7f0f6e295a425d0fb13e5130e0d5853510c6230c521836d1bf203dc0f580cb03a6130c4254a438a6a06ac6ee835b06ce398c6698c73028a262a39cc8990e7226ea4c5c1e51165230e1b98d371bf207dc6b3867f1add218e6ee8b3d14fd1ca612d88e8896312c451141f78e5244441b941bf951e07dc0df473f819e39ca058c1df1d7602c232fc65f15650af615e866e8cbf0c9432f873f1186218a466c57319b21d2c6ba48c394f61e840a288c30e4619ac63c48c394f6232c556899718ae156c54848638cbe218a39fc65f14f6232c3d081450e7e2adc0f28573166d218e53d88cb0f6e295239fc8630d96166c30c834b0e7e265a32fc065064e352432f8b2b1bba1e843358c731ae2230c320814514f9230e0a28a708cbf14c4180865f14f2294c55a88af8ae6387a32fc3271a920c0432f88af118645fc466465f864e352429883011faa38c432f86a7112a0c5418b82070236290c5938e2713162c5453e4a439496428c5214b3b9abe34242f08d76964f1ce45384b058e462c12559cab321d2143494b4ab3964e2cea4edc9ed15662a8430589db104a2aaa59ec7a11d952cee4f68ab3096e44b44654b3798921d2c63a4b2b864e1e847658a78964f)) (q (ReplayFast.packedGroup 6 0xf942b183150d4e1b7c1178537045601c43c78a9b05fa0bfc09a8237063e0b1c4c64135864a37cc1278dc106360c5435386ab05fa1e3c50180c500e61b7c1f09181046a14841648dc706e206b45dd8134846b08d40f3837287cb0c9400382b39be6230a0fbc6bf0079001e192831b062a1a9c35582fd0f1e08ac50180c500e61b7c54d82ff0d5a37cc12082d905be09d40fb80070ac60acc2cd88171d1e103429b822f1ade157c6e383df09060fc491183e507260eac214901114260aac2bc840b081f295c8a28aa48817102c21e88f511e22a1a205ca5515561efc55142ab9a1e34b46628bdd1b12325c6cc82ab0382036c95743e58706111c20b42b3818a001c2b18325062a08ac18d86a70d560bf43c78a0303ee1b7c1598537045e371c582431f845e14dc3358581082208bc29b866b07c90ace0628325062a08ac18d86a70d560bf43c78a0303ee37cc16c82df04ea27a210ccd1519420c7c6bc4127a4f60e0c22684cf085d001e1928df3062a0bf416c82df04ea0c6c35386ab0f1e08ac50180c500e201cc3568f2d077a001c2cd835b102e0f7c206855b072620342054007864a1e3c062822b00e21e8418a831b1e5a0ef416f870f0d4e1aac17e8a0303ee37cc16c827504821b7c54d86ad056615842ad858113d2001c20a841707260f7c6e48127036e08646e3896b0a3a29a45864219942214b4391840f1a3636946c38cf31a622f8c10c8045050a1d1a20bd27b15bd10562c083e50823371c391896b14d236a21f2cdab0db21c8a159c0c5064a0c5435386df0f1e08ac03887a106363cb41de82df0d560bf450181f71be60b6413a807315361ab40118393087227a433582b31b8e1c8c4b583e51c92459c54e440f8a3a392455442b3818a0c9418a822b06361a9c35582fd0f1e280c0fb8df30dbe0b6416f82750a1a27a433586d9056507de1f081f684570c943f0832504ae031419283150f1e0b64207856314de08ac35386df07c2460429b8433086a0eac24f9008881f031419283150d4e1b7c3c784111026078c20787e30a6e08bc21b8413895a1672208c2eb05b20c9418a86a70f1e03141158411102e199c1f1918088230c943d0840f0a6e0402207c32505b208ac18a82fd05fe1aac356878f018a28541de83e1086246041c98ad5093e1124804440d8d561a9c33186fb094618e2205c4a30df50f9687c8a7a8793112478e43b3917e2a1c432899285671c8c6bb422b862a094c17e8236844f1cfc6fc8e3a84330acc1558d3081ab03541f28419081a104c5a74203a17a35fc864888c82870d4c90a413195ea2bdc61440d587ca0354207840716d503565a984151b05031606a8325018a050c18d40d5864a031406a81311cde17a403a40c581aa0314063c5630a69031694b80d50aca031406a85631c1642ec101814d064a2bcc1e48dc70992031a062c0c501aa158c85d8203064a089c3d08587045600bc1d9821907ca371c063c9c907621daa062c0d50aca03542b190bb040613241f280c50992031a1f2c41707ca10242058b6e87cb2d9c2088d9e876327c425a89aa85f71a341b9873306d509e66cd8da90c4634ba101c0d50aca3e2c17681e922ed035619280d4835706ac1018a33145211020d5c2fb236a29342204135920623d488388ee81ab035409a886305d603c41b9413581aa0f940d580d50986174c09a8af304f2414c18a8df306363e1c12b878f05fa162c3148519245e13e416c82eb076213343d342798f1e035409a82130b6e09e457985d303560c642dc8793134217cc27d92268be73fcc31b45b795e6021c1c1831884f308e4109813515e6130c06a878f063200bc1c082790b6e0bec03786cd070916de11184c301aa06ac09a82d905d61e3c1098af306320e041d8802f0a323fd439c84cda522215213cc79f09f60c5a09ac5d3098606ac06a8f3904f20c546f9831b04ae094c3c786ad05fa146409a82d905d60c6411b85b71bde113422484cd0f1909e610982790f2609e412a8213044206ac79c85d3098603544d0878f09be0c642db84391bde11242288aef09921e3406289c913aa44c44fa45b78b660e4c05685f50be60bec94e863884f3084c11081ab1e72130c06a823905b20bac2db80871bde137c18c85b9089a112426680d10f1a023413c808d234a14643bc8a288b6f084c11085d3098606ac06a878f09be0c642dc83930bf216dc91782fb00de458a2fcc5b907263d7c31b898305f648ba2e9c21b155d130e26180d48b6f37bc4f9414982923652261c6df09861b92295cdef1fee3e6a28ecab71196265c4328a9087ff0ffc58c444584ee09ec05d80cb019e1cf2126c51d1a0d06ae06a81ab063613ec0d5831501aa11142b0824d1be60cdc355852b0c8e037c2e98519217a411c2d8849b1de21892295c9d10a75111606a81ab062a0bf418d8135049a37cc19b8319088a13e41c089d90762191c41285188a3f23d446a88ef18ae21da222c1ab0cbe191c06a80df062a158426486ab0ba637cc4da41ab81aa06ac1f2c5611f160bb46fc898084f314643668ebe835703540d5865f04f2037c11186e1001614ac5b7871921b632120d5c0d50cbe379406f82230442084c6e386e103561e3c3d0831907021e9c04689c913ea368c8a041ab81aa093432f8de501be1b841f28213044206ac18882550f1e137c2db8319088a) (ReplayFast.packedGroup 6 0x1bd4707898c849b0db41b58df9048e40243a6850d0da502c6003821b04261e3c03883250c32166c70780b1150a0cfc40b82358cc60506226812c816301c4192878f0b360d6c1ac80070436084c30c8e0f04421e84062830103ee0b241178537016212ec1158317133e16cc13c874c816303140388301059214dc1178235064a1e3c00381f70b36086c3d081ef04f21f1c4b482eb06e6078c05881410df219ea0a0c0c500e20c04192878f000e086c11185370c32166c0a082131c1e088417e84e104990bf60538537045e339c28f40b181622402164c32500e21864003821b018a0c0411a878f0b360d6c1098e0f0442088c103831909be0eb42dc86af0622103427e855b0f8e160c28682eb00d218dc1b9843903c60b1c5368db1150d0b1e2cb8fb714ea15ac545423580e20c0411a88dc84f337e48fd424d80d2156493d84511d4d08d6192878f000e084c11080c50632137c1d685b90d5e0c4427e850d0db108ae35581ab0c5107de039824707ce205a0f7c2ed13d5072630286090c1e2a7a0dfc1ef037d02c65118a570e62233a055c1c9198101c60628325000e084c10d822100e20c5c91385870d4e1b7c055917305da3e4c8bc85ed03ce07a41a58e0f0e7e158c24b80a300762a24348842d045e371c67388ef1d02240a055c0c5064a01c418b86a70dbe0bfc003821b0b0e0884314922704261e840fb8e0f0e7e02c411a8f11049a158c29b822f0456157c0c7898d06e615940d8896908ae02ac33d81be849b07dc1928071244e001c3d085e51186091c6c642358e7e1aac35383e12302486c3cf8661035608f41b085f301720e0c90641f7864a01c43d083170d4e1b7c00381f70ac614dc11a41f7864a01c43d0800703ee08d61b5822b848e05da0fbc32500e2489c00382130436089c13a80c5062e1a9c36f8587044218a435585370ac20ef42ad836b241e0bac1238df9099e10c41c483e10c6e10fc6e3872303ed089e16c87668357112431b4071864a01c47c981af064a01c48bc8f9303a20bb4003821b0b0e0c441108213018a06ac35286a90662267a0d5c1eb09a2243c039875a8157350c6cd8be11b523bd46974071864a01c405581af06e504b62dc8638820f10ac12a407181561e3c00383110426088c110832500e204e40868109020e04b436681ab09c6230c2de83470c5e15643a592a4835716040388107000e0c44055822102720424096822f0a6e0c942d481aa825b001c1098325064e0dac46187931bf2134c1a34107800e08840388139021202ac3c783110446086c19280c51a9214dc08388c31c020b247048109068e0b042d9855d22763b4c096410780e20c946a4822f0a6e160408381ab835a35b2096c1ab00e604b428983e3085d06ae12a85f5086504b6039819f0845041e038800704460c946a4822f0a6e35bc4798e9880e302ac3c780070622084c10d832509be04bc50a807109ee3ec42ad86cd11861abc2dc81aa80e304bc3c7800704260c9450a84f7018a0f841d684df04421584219842f00e608f44bc807081c70e7c52b40ab8f1e001c1888213018a091c16c82eb0472038c0968443020e089c0a580d107be08ac7d88433086a0e1405591328457001c2b1824704460c9429b8d490dbe157c6f6822b035e0932115c007048e0c940d78156844f05e41644107800e038c12383250f42041c0d78100820f038c2af832501c61e840838227064a001c2b185370dbe37b41118d49048e079c1264107864a001c07187a1048e041c113ceb91f75041e19281e702ad038e00382eb048e1e3c111821b064a03140718397020e04340848235044e38041b3835309420f8c2538559058d089e11a80e3064a08ac6a4822707dd08ae0038ff5046a1e3c07183970212043419282230426088418c82eb048e046c10380c50a6e3d44115827924f63c8c2ac427987c615742678ac6845708bc29b877704f24b447818395045509e62c08dc70a3a06b413c42c986aa380211ac0070f1e038c19282230426088418c8247018a08d4219843508f20f3a11ac0070f1e038c1cb8213064a088418c82470446031411a874b0b02483c200855d120908d60038213064a08843c780e3063214dc1cb8109021a086c111810705d6091c11a88951c020d9c1a982c9089e1562164cd49058f055c126c24d194a07be0f78603225626fa0f7c1ef151a15ac53b424d837e329211ac325000e084c110878f01c60c6429b86df0d621a8c0628d490a1a0e5c084810d0436088c0838239048e046c7fa82271bae0b1c21883950c6617ac2ac824d046a078c16482fd118213cc7d28a3485fb180c2798a51190e3092164c1bf0b2d0b1e6eb8ff5047212b431985eb0ab2093411a82b383c6167211ac239048e32942ed81ef14a22a3492a88c8845708ac8c5896b09e64b641d9422b961213cc2e48a4681c7001c123878f06220884062802f0272137c1d6822b1f62038c219422b800e088409ac02f09ee04e2071c3e1071a458a038c02f0d3617ec2da85fd093e11242674007864a03146f9831b062a1e3c35386ab05fa08ac50180071f160bb496481d1049e0b1424b865501c5001e192831b062a1a9c3c7822b018a01cc0038071102e0dcc0d783e680e3001c192831b00e204d40d990f0835b29a43cd856b150504d619282b280e30f942af83251be6001c1278dc1018a))) (q (q (ReplayFast.packedGroup 6 0x130e09088768977079445344b192e2180c4b344a989920f1c29984a880fb014403e44ab8a4a24f2254c07121763604027c04f096227c217fc2ff1561128602a822c863f0adc18f449d8196033433a449b8c9e404c16786fb03be12f224bc17b068d1246745878088eb0cc42f141c5894e12a438040ab838a02ac62141c58382071463a440f881e297a22bd12506a511361cb9266888f1ea495c444188821ada222c43f0119110e18187fa888309cc3ee443f8c9e45c221bc26d1f0a2a5c04b8352886b1934935418b805e062a208c01d082110be04689ac88470d2c8dd43a58b420e921fac57d089e0c721d2c20b0b890d264a189350f6e21fa037c5b900dd06ae2dc81aa85bb2b9c71740158956005215ac2b507e9026e041809a837306e41a4429181da0a4210cc25d0f76193c17382dd05e21a2c401835b0dfa3b5435383a50afe381c10c441984da42bc80b441795f20cbc77b80810132103c1a98a970d5615d40bd8f9c882b09b49758019003a156c20886ab226e3e72208c0af152e114a207c26d0e860d1493384a510bd103697890768817318c76484018c76328a1f3c64307cb16940b643e3803201ca1f0c3bf075e1ada1efc64f0f9505f61ab817c87b30d5c2d691fd16aa0dba1bfc26d06fd0f3e9758053065d0ef621c863b1f350ece28d91be876327f404588e887571f2c7cd8275019e040a104c0b904110e2e32a838a87334bb41cb4329893e1274380427984da09e419443978cca198c068438d84b640345ec8626852b014414a438b8d96419437e85f703be279a1c3c35924b90c6618c89fc870b096421c8f1c864f128c388432590f2193c1ac835b063f24447c1431b91de022c50343198a1e281a18bc12b08b50c56453850f11650c46384837b0d190c0625a851b22590bfe69289f485fb28c452783d5137501c6038872481c7038c51142c98c6e18c43328ff2858f23a44fe808b114d0aae248868a84f31a8c359424d9b86391437e423f8a7a42ec62642358c6618d42dc845284571bcc75b8630844f0adc31942238c9e409c16786fb0d1610043dd4221a45e1eea10dc5a10bcd086632780b7816e1a8c35986310c9e1eec345922f0062124205bc64f016e1bea109c2450f7507de12c9220839327b44d5843d13a904c612c8626804304c401081530b09050611f8e74826b006c056412f873e049a096ca550e522622093c4f320b613b2086c56321fd040605d80bd0ce501ce974829680e301c40398a468163291452b40ad84ae0f64129407387320e7450b407187360e744fe404f896e0ec2012c1c912d5001e027878f00e203141808325000e084c11080ad0d961e840868319004a14dc0398a890f260b6417580b11bf20402086c071060202b4192810d0ac614dc3d086a7062e001c0d78373048e0402086c02f064a01c405686a7062e1b2c00382210f1e0314039813915120eb409a8561086e049c21940b18f8e034415e836d03a61c02056c071064a001c02782130442088c3c780c50602166c1ac835b016200cc18c80250c5214dc0398317133e04342de812d097610d41f180ad0f8e0bac12a412d9da62b1c2198911024f126c4b440b180e20c943c7859b06b60d64003821b009e084c2228b1f04420314180802f0162158c19f8537102e120c1ef8ac5085e0eac1c38697070a4044188893906ce049c1628abb064a01c419f80070436031418085630a6e10bc808822f0f42013c109844504460fc42af81a71ade371c50982ab0af2339c207895311f9049e33385f681630c940038221005e02c409c87a1018a01c418085370f1e01cc0bb40b1864a0314038878f000e013c039859b06b60d6426f83ad01620c5c2b0855b0d5604b409383e70b061bec544866e824f0bac40b83df024d04b61f081278862249c1c940b1818a0eb4188838b09ee10ca037c663089a18c2027c78f00e20c9400382130436013c542833f00de1a9c097831680df18642cd88171c1e08d2027c0070442088c109878f00e20314180832500de049c35386a30d960c5c0278537027200bc03987931e063fd41e784750c6d01ce039824707ce1f1c1b5404f800e086c03883250442049c3538317009e01bc0588223042603143c781ef06020c641d685610d96050437a8e0f025a49ec22687c712d238b20a0ca1306da0dac6fc824712d210c41c4845e824f01c403780070442088c10d8213064a03143c781ef0602166c0fb8e0f024e14dc0a0899f062e10341158969158e1d320a0c59b06b60d642dc85b31e061d6c1e782eb0976205c21a8663094e1bea093c21b04260c94038878f0b36383c1ac82210632137c2dc81ab0d5e10342ad87c70c8a0bac3ad40b1800e086c109878f00e20c9405886a7062e049c542812f8c420cfc7dd86f51c1e05043e34127864a02c403886cb000e086c10987a1060201bc093822f0a6e086437a8e0f12dd049e1268007043601c4192822101621a9c18b806f0236088c10980c50f1e07bc1808319025e156c2b086cb0d460b1c2868279044e0dac13a82eb024e18da163c6cb040e0b2416386f51c1e078c0968373089a0bac3e342c9840e0db40f182c7858e264c45f819b150d093603880b10d620c04126822f0da50866113866d04310936003821b00e20c9411080b10d4e0c5c0378213018a1e3c0f7812f0ac21b2c358824d04f3) (ReplayFast.packedGroup 6 0x386070841b1779038605e845b1a0e420c67d83fb01f63404069846501c233dc07b80f319962c641ee81471a1203f493d882b19fe1bcc57686771bad051e245824481fb33ec07d8d0108ca022422d80b91e9e03f424089151bf640ac29f85531b8e32ec50390730372051c62943dd99961e1438f840707b903f62a88dfa81c3116c8418cfb01f634042328089017a341c1fd82cb0cfe123c2128b1901fa12346ec80e1091633fc684927b0aa23d3a247cf1f0aee035c2f78690891b0fec07d8d0101a6341c3c0867f1d29116e07d8d011a0a164466580f101ee095221bc3fb09221eaa1e8c0b907a110a633f8d06883703b4074825488271c5c3c0440780d602e4727864887f703ec68080bd07e2104c681840707f633ec7898cfc8803303c2008cfe882703ec68080bd0826341c2048f6f19f5104e07d8d0119fa0ff46834401831e064c65d8109186903ee07a80fb04a90f96324815d1d22303a1eecad7181d0f466658b190c9205747278c0e8797087c2ea82df0795035606a8ada879f437c4b843cb88fe0a7a1e4d23512a906ae383921c81370d5c17390b924d6127c1a9920901de297a04bcf8504da499c3a190af03561a9c1a28097094a1fdc6eb809a875f09b49338743215e432c25281011bae25521bfc00712ce0dfc81c88c686ff158c52780072496259a18ac56f21ee1004375409f89820ee422d809f09890c160288d1e85af1af431f91d085a735d447d8c788567155475b42ab89f2487a13ac63b23c109c6258895e848b19e425c42058a7e16020f0ca1b1446427451241df89e6234a0b1c0510b9d04567cd8dd51915044e2d690e104da0f242f88436815316b4798826d05ae0dfc05483ce81af035c089924b1371044e01c82610ac6225a06bc007123900e608a80390226270c0f0897b01ae235c0b189c71f4218ec32783e51389058e01c81631c6627220b1c1131532270a06bc0d703c200e40b189c10fe24b1c1ad835903be09144e382e70fea081438442458226270c0ef89c50b4a058c4e0863d12fe189a102c69318fa274a0ffc1210f9107860ff89c70072044c4e187f1040a20140f042058656035a0ffc03906ae1fc40ff8c5b24d642e492780f90e1107fe0b189c1007207f61ab82ed1f421a4c8d482cd0f7609dc368403982c6270401c915b191900e60fe855f0226270c4e589c7007242720fed039111d078654c89c883bf058c86c89c082c7058c2df8519022616fc04689cb0d7e270c0ef89c70c82428c105832b11ae44647be41df83c2082c0ef41e182c639dc4bd41df91ae060e195814882c708140b189c51b8e2724963834b0226270c2df808d201e272a0b9d15b15f1058e08989c30fe2371c4e48163138e428c103820b193e235a0b1c32b03dd0456003891282273d7406bcdc7139103568608c3280b3148c18a4055a08e021c24c914d0b5a3e1c79c81030706016402a811301aa3ce47c380590b5a035a089c3dd07a1035e08985f101ad044e10a84e281af07f418240d58226453479c842700aa1b747c380d50932040c2d68059010e20a427080d710ce24440f081e30b5a3e6408a415b9fea1a3208ac22f08250156089914d0b5a3e6479c8f8700aa045410a841b187a131c21384990206021c3fe855f02b646c443381631d9a0dbc344923282c73d2436687a50dc9056e0c188671221045611c81f920821f5a089d14d1e72126408185ad0ab6213a06bc6af03fe04543fe40d590663ce202ac0551daa193c2518f390d161a34081857f0fe501561c8845510b2129438040518aca035c20c805500a209d42af80d5048a09c400e804b00b2021408992b51e0614340ad84ad122205e415981b482b725dc218410d8226097206bc0d50b7e0fc40c781fb010a091479c85ad075e169c07f90471f5a131c25f841b084e10a413a832d04e20f840bd89111e7a163c0db800d03be44ec2af811301ae1a247cd40d78cee1eec82086cd0cda1b3c08680d70c3a1e543cc873702e62c0c6538caf174a32ac659848f1a2d035e55f92bd02c605cc39d815b18d2317424680d715b1056e0ac815b16210436086861d23f504363ca873702e62c0c65840d5848a04342b280d5026616b412e85631f5503561228565000e04340fd82070832408400e804b0abe158c08992b504ba0aac29980d51e8e080a155c00721761ad44dd8071024e277a122c11f2451044e31682aa821b043413a811f1e72044c12383ca8227001c0868275023e15942b185ad1f563ce416981130ca2382c90f85350dca213412289810b3509d60fd82751fea2184914410d821a106402a804b0032158c2b285b1029643fc122917701f214d42cd410d8d260914086441983f6001c116440f86ae103c20c45b79f3a1aac057447385ce0a6c8ac8f830c6a11cc4e645b587e618322d4c0e71c823a6c13f845d008d166e6268afb0b361dcc0af8ae08b372bec4228ace8b1737ec8b44587968e215c0b0815515d5161605d8f328b0737ec6ed4529893e19ca249ccfd09263412132c265107a190429445798dd615e22bec2a120fd0f0e4f08954813f027c00c8051078515e655b919b0a422ac22bac5ad13d114862d286268a3f1fbc09d896c8a3b15bc2ca4513801e18fc34182cb17f113ce474812910ed137e1058e20831b393c0c644cf8b7205ec2ba87fb01320cba266c2a51cb5)) (q (ReplayFast.packedGroup 6 0x33fc024c4611031010602080cd01b6063c2af8c1300ce33fc67a83830e1500ee0088c530002001467d8bbd0026332c01d8d03103a055458c8c0f1cde341c1f8841f00920d9c67c404999fa140c007805d01b601e40e3858d1a0a1b5468485db055e39ac1ed403f9a12176c33c82b4807700040098ccb0022314c02b800519f603dc58c8153181e0d9c7dd81ea804f430c29b40118026053c665400199ee001467d80131996015c003801104aa37846819059049e00ec6298155181e00046fb813a8003004c665800519f637846818155181e107c67e8503090e0184683867f000e2ef40c781a31976070408b8cf50ac6447c01f89d708ba0004013403f8b9643540288db90dca28b201dc00519f6095402b905919ee341c33f80131996378468184ad00760eec37286930b7500ee0098ccb039e015c0f58bbd0026332c0028cfb04aa015c82c8d071dca303c01f81cf083e33f42438cf70cfe00440c7802708ba052c2b18ed2804f036c572808e8047340c40e81611dca303a008c05707e24162002c0050812341a002cbbd08ca010c1ca84ad000a0044011803b010e33fc24083790746001c2738027002e1f3409e8125181d00ee1658b1900b6119406d80131996011408787150e2e1c7c78b87ab031e3aac1b381b719f22fc440082888047001458c8bbd0ede03a2008c005163233dc5de841308ca1c843be87870f56337c3c8827f0506338c6848cf503f6100c161827719fe187c3ac4005977a0014025804919c6303c68385c108ca010c00887450eda2cc401d83a88023004c66587211e2e063c0ca819d1975001602b8075177a119402180db1a0e00141238ce30b8200446848679028e1e1c735876d0f2e0fe41d4861d19fa149c2128d028023004c6658d07001e015c03a8005177a091c671802319761704003806b08ca010c25686d51a0a02443a2876d16620ea4008837709ce083c67e8125084a303c7a8892881231c8478b81950b1a059a022c48b0912342436a8d048047004c66581cd1a0e1704232804300463c5c3908eab0e8a1db40d18b310752303c01dc011024a083a011c0131996073402b8ede800b341c0038bbd08ca036c0098ccb00ae33dc127867f000a32ec0e6802309721e1438f8edf1e2d008e0098ccb00ae121c242848919fa33fc68283891c0a0aca002c67f001e119406d80131996015c01186170f2212e467f8d090906122401d8d0519f2090c26882c3031e001467a402388ca010c06d87870f0a1db438f8f170122063c0ca827f0506303c67a813b0832139c2df83a88027015c0708b19017a314c0ac81511a06303c01180f70092075467e8cfb1a020ddc1f9800701ca341c07e8cbb020a004c5de819308ca3c5c07d81b9008a16443938f4119ee1e2c30b4013817a314c0a88c0f01c22c64024805702b2340c07b8cfb03aa34040118cfd06ee0fcc00380e501fa32ec082807b090e06ec02e8013008a041c0848ef2808b02f46298151181e038458c804900ae056468180f719f60754680802319fa0ddc1f9800701ca03f465d810500f6341c02e824719c6011459887690ee21c143c1837d03e607d436085050d41004e683805708ba028c13f8109048e400c0098ce319ea0e7c1d081f1041904266838cf7049e19fc2d4829310a1004e123900319c633d402285c103e2004a083c07b1a0e33dc127867f0b5212e415382a30f0a33e467a873703f60a4c7848e0e81fb042409b813d031e06a42738bbd01f7119430040bd81c22c647708c0f02be340c9478057029a006403a842d017a340207bc42b009a20bc123905881e70ddc3f283d681d31c6c3c040e180d6078c0ae8c0f1dc2192202bc05708b502f62c88d0480af03dc07e80bd1996038405c80e9177a015c0c981971976303c0c480490b11015e02b8cfb01f634040748bbd08ca03cc67b80fd01c202f4665810b07f63c5c38e87270e6a1e2c3c88d09020e044419d82ef18a605d465d410781e602f41b840fd80ae33ec05e83fb01f634040c780f701e603a467b8bbd08ca3c5c393878b0f2234242ef837080af02f407e8b19020e340c07980e106e2044402b8c52821706f40dd8cf90222314a083c0bd1996038435586a7017205646728c5281fb01ac07bc3d1017b038435586a7017a02e40788b1901ee33ec6728c53103a054c76c8c0f09f240ac29b40f7817202ec05e84d5177a03c458c80b50ada33dc07086ab0d4e33946298153181e37ec07b828719c6157c70140f781f63404232843680af038402b80f101fa332a02bc0e1163203dc0a98c0f0216015c27c81e9027103f60a88c0f000e042c15540e181fa2c640708d03103a058460780b91c9d03f60708d0301f6340407885931995038622d80fb1a02034c0708cfd00c2121c07e8bbd020e03cc0788cf719960f7467d846500860f9467c8d070cfe16d43c387851cd61dec38f837d048a176c29f82ee87cb03c466580f319ee01e41fd80fb1a02034c15381bd08523a6a1eec107085603cc67b83fb01f63404683867f0d26035a083c0fd177a03ec68080e119fa121c22d80bd017602d458c83dd199615b467b848d08ba116c07e8bbd01f634042308cff08ca33ec8d980b5017a02ec1ee8ccb0ada0fec25a8ed92026041c06b43dd83c603da122c0d301722b5c0478789080103f622d80e901d603de66583e51631) (ReplayFast.packedGroup 6 0x14bc04b424591ea45ac543418b837e08f4719818b1c66371c4ea418b837e091413883571b8e062c13d82150505062e6e388f5116e062c7c385d9159246745078f8d1479062e1ab8215044a483c92782850316070c13b428595fa16b43de85668507481c1f08f39023d09c61228dc704e209ee5648a0084e3081c9084013842a16b479c82c90772004a122c2451b8e2a1a122cdc7237108f60038e330463371c4ab41bf94ce08c451f8007037e2562118c00712b209842b188b8837f422c53340ab906e15ec1428ce880b714dc02d40439f6608c412282df008631ec14c40438dbe1a8c86a82df1efa3ec457480f1048a010c6a4902b029208747f8823d1bd60fc4212800115a63a5c14d855f034e134c2c081bf090602ac69c92b11ab5091611882711ef9010e1188fb31f6235246f08d531efa0b7c1388bd700860912138c1b11d2d091669d827f17ae09141628201047a0a62122c001054a396c0c78e968463352416f875b0f2608c412a422b8de618c2114c57f0e01089e6b985e11ab5085e46788cb0c7e23420ecd1c106fd01fe1ab840f04da405c9338095068a07641cb405784da16cc02b807f2269083e854837e841b193c03341f5925a221404588d283e7085410f827b062645b408d8207054211646e3830f0a1624b44428957121a26dc46941f189a211aa080c26d0226040203ccdc700f107be93d802283ab3e741368303068a0d7c072419986ae139203fca9700f709b422b407980f201ec41f807f1b6220c203dc007033207547d881ef0a6201ea0f7c07f1b623ec429a856320721ed20ead1e90fa5066641087d52116204413085630f7101ee03d807f1eea36c44054079800e07542af80790f5e422c3da407980f601e40f2812303310756003855b0f9e40e42af87b083a340ec03b41598fde04ec0ac82490b35073e17681cf0d2645e41aa8f9301f207ac3e081ee839f0bb44ae89ea83832aec2d740c19f22184a03bc085010e0304061807683171f740c58344817702ec05c8b00837b18cc4388636837716ac1c541b985d6476a0dbc1e706dd06be1b58e9706e506a60d883728347130c469419f81162f3a0cec6bf0d8a2a0a0cbc353068506560e98e8883271d244844053879a014c14f415997fa30340ac8be68323180c30380d68313001c0a340b1800e010409280b1024206242b183a68313158c0c0d2d7117d02c60588a4125b505d6307837e82cf049485841618a36413a0afc335032237f2080c5ad0c6615d408083c882bb146c2ca415b8152047a0aac56f0de1054e0be811e80674bb4019414b8fce089a09ec0cd0279051e46d8970827f1a8c115413d819e2b1209cd02f1f0d04de09b89b3000e0e3a09bc0c5122e158c81c889080cf019c7c3409ba4c649ac85c91a705ce40ec1e5809b25aa0ba409b90d9003104de8d392630796026c17392d5207642e4935849f0f8e1c3200cc019093e0b9c62d81811e9621aa04dd26b2172127c81d85850b623bb40838c5b1dd6026c1b0411789f604fa04bc097075d04462e1839b0b3e102a087c2df0e5a087c63d406580ca4512048c0f50121042e88c83e0815316b40b1855f035500ce01980a882130fa486d922c820f0b9c4ee90b8820b041494088ba820b181c30588bc82070c6c45940fd91a6049447440fb828a263a07bc563116d03ce81a88b681d30b7c7d340e5872e097a063c5630a62001c07091e90a62031c4a540e192ae036e81c88b6818f14c481c8563116502f61d8808b25c102466e68ff10ba9023e003891e80eb142c321897480d70304061867480cf056c3e5406183f6433a02dc22f183d015e0cf87b2809b1fbc4d84049843e02a2019c5ad015e085c11492ef08a200ca022c031003a08b2020c95b04e100fe04c829a80770cac87f40238002304459d401392160eaa008c543095500166e3837e8003004c665803b1632008c0088bbd00762c640008d010026332c02b800503d637440e78d0518a600fc1f88421084e33f42498cfb0a0e03ca01fc03b1632004c6658057000a07ac0e78c5302a6303c06289ce800b004c66581af0026332c01d8005163100ee0008d010026332c02b803b085a3fc406381eb1492468429d403b800234040098ccb0076303c00381af1de237e409d81d10ac245e44b4403b9a0600046808dcd19f6004c665805702aa13ac62981cf1bc6158c2b2855f034e32ec01d8cff010e200c24c897906f60bea01dcd0300222ef423189f70a5a150418c86e31a0900460098ccb0362004c665805703d6004401d8b1880230004680801319964204618842d000e340c2b0813b1bc6303c0aa8c528003004c66580570002004401f8b1918621c3c16f8e04807f00440098ccb00ae07ac000803b8026332c0e881cf18a6054c1b58f4d181d004600080130362332a002cc0f02a6053c6294001800a33ec008803b019a010458c881d1ede2ef40098ccb0076073465d81d31a0a33f402084ad07fe00446298507009233fc0028cfb163220740a98c0f09f2074467c8001017e0114066805d01b601e4683803f035e33e465d813b0a9a19c470085eb06c6187c3a98cf48083004c665803b03a233e40e98d05039a32ec066801118a60174000800519f62ef406d807900ae3784026824700ea340c683800719c60fc420f81550a0233f401f8c0f008204ec1db855b0206)))) (q (q (q (ReplayFast.packedGroup 6 0x53c0098145162d004e4c7872b1165002e365865d0f8601a419388168007004c2af800300260d94005801f03ce0e5c03740138016000c1958dc706d20d9400f81e3000e07ac6fc924f03a6073476a87010fee1a9400d801312aa35942ac80171166263c0ff8a648037252c0a3892d06022212005c003029e0cac6e38369000e03e4809801b1296051c496851b096a051464d853b0a6e156c005401b80060da407c901301d607a41958dc706fe078c009910321e2081c00b8a7f214629b2009c013002f005c28d82611dfe233a00bc2611139004e459810301ed002e06385368007371c003902b000616b486a8f870016091c87192c100262bf42af87ef00b5002e003902b1b8e000c8d487d71e724bb41bf821904aa0bac1b3814f0016198c1cc86d503ce082401381770e9a045a005c1ef1f35000e6e3902b06fe000c16f8bf91efa0d641ad875b01e21f1c1cb826b046e008c93d82108007371c815837f0432187c003800300164b0469d801700360954023804b17ae08b420c80d903da34a43f587508037081c0fc8dc1212e1fac47c90a31201005e69d8257049e33c40238dc117ae3bbc694400b800640ac6e3800705d60b641b3800b19e24a9c40986a7002e36cc11b8a19003600b411e80a3055a365c46a4017829e4b32005c003000e011411c829517ae002c01480170459002e1b382d905d6371c815837f018640ac6e38d5d0046198c36a8397101235cc0f38c770a0e040a001cdc720560dfc10c8007001602ac1b38003008a08e412380010bc203ec066820907de02c42189075183503ee175800f072e1fe40e285da800702ac1758dc7043240ac4b180030146011c09a4003801e0d9c16c82eb205608645098dc706fe000c6d9800104a6178407d80230e0207142b640fb843240ac0058a13001e371c1cb8d6503ce082422f8181083e067a001c00f10261a8c35383671b8e0dd400381e30dce28641218663072e20240f3885b030202c407d808b0336000c09d855b0031090e38082430c7108f60d38bee8157371c10c902b12c64b0411e8257049e011c6e0883701562b345e3423d843240ac058800722ea0102013c02715fa14ea09fd1f50dfd01be37e8701208a01bc09f4211894e0c72029d18d00a506e61ab86d11f4e054c3f641ab83720e5a0b1c1630355075e17686931f62075c216809083af3ec40eb869308421a3424f929520ae04220ebc8490656075a0f9c68d0dfa238c37d405b8276016a035d2ed00d5076e4aa8211255504f681d90b90b6206ea08ec007023a2512060c0c11dfd047681c924b115a158c51541198656073a086c6a310a5027e17a85a51a56027c26c8990818707141f740b58cb2251c7a140558ab602d411a805500a2030c1dd83c11f42411c17686f50b621d3c1b740b58ab604341ab810d06b601541e08051046a030c1dd80b502320bc434980f509f638c4731853b0b3504660688709027a1a2a086c05507760f0437f858b208d030e041919d12b902d608680b50186156c2d78846821b204c34686930cb6279202ac55b00a903ce3518e3080ab01447d08659046a43cc02a856300ce415c07985af0ec2158482380f50baa1734354810d09fa38c429d410d9c6207cc54440f38ac2019c37f8fa10ac6411c34480f30b15019e35185cc80ab2864353811c80a30144936839107be3ce41e0855b0219014600383df00aa3e1c028813a80ab49b41c8864f24da16b49768f870b9a1a2c11e80670f761b5c237849902320dec0ed8054847b17346e5868a846b032c06783590cb641120eeca390c7e28ea0e1d1151c1906ee85c874f24d502ce10380071f5224f203cc0790165068603c8c66831701e4397417d80f2390a095ca1f11ca096c4c34127a45624aa07bc121031e262c0d040a5a5a20dfa04bce33037d00660df80971b8e00647198a94803306fc6e3800700320234052881b12ae2a1c07b8a3d025610fc507827914ca0e7c47a850f0416049a095c81b000e409c288837f12ae26442d0817d14c903de00c808d1036409c288837f0c9e111441c825d0f7604ac6e58dd5046a36cc0638023049610ca052c1bf1b8e00647198a87014a2a440038561141e03dc346863b12ae0564103820b11ea49bc5064159800e3ea44ab4153a49e3e9a07bc00712ae0b2c17188f504160a3407b40a5947a001c47f8956813f0bdc1c640198316027c81d83250031027e04f895d02561d842d780a506220bb40db40a58ec245cc09585af014a054c37e87f7108e1c240ee815905ba23d445b8a0f0eea022c06381e5176905660a98007013e06ec0ac859f1c62255c1bf8a65132205f68c886c11d9d056609587610b5e211c00385cf040e38c4176853702b20dc20a9c0070d461b1c7cc8a0112ad027e09587610b5e05f40a99207013e159c573811c831738cc4ea40f382561d840798219003216bc2b3836f1f321a8c423401982561d8481d926b2172469c3e3801905d103ce3a08316812f371c04b40e18d4e28640e186cb06ae19bc3808bc32089025e0c581bf047a38cc04b8a9101c2264407986a70d962864138c1f706fd03ce16f8357108e3e9a070ce33047a0bdc07982f70616158c0928a3c812f2104003867721b22a1c03f8991012e283c25a8e77040e43c40448abd147a158c07040978ac228f417b8f450aca22da03fc35700fe) (ReplayFast.packedGroup 6 0x283c00a8a8700f6025c1cf85631479025e00a8a87040e016c03d80ab1322105c04b40ab813202ac00c4099813200545438a950c22027c507839b20c204445484099813e283c00a8a870736081c02d82e3053e02248a4846c812f4184548405b800e255c1228015802a087c04c801500b6026c54a405b80ba0056003895711ea016c4c88015152a021c09c8a9080b7027c03d805b012b000c1ec811e80b701ec08f8015152a06fc04f8a0f012a00e4259809706fe016c3af4097812e0d2c0038957108201ec85482251e7211041da8a00812f005454a81bf013e283c79c83950d7e1e8c1de86ec812b06fc03d809f10820254139809720ae0f841a58e8114c9025e04f8015012a09cc54a81bf108201ec1bf86410d76042c79c40958b5a3c740de83831e71005603d8095023e0054059409591ea210403d8991012a0dfc28890a9037e0c140588a90812b23d44c8807b012a06fc0548096812b01ec2b18a3d11ea001c00a8013012a255a059c5ad02c502c6003895705ee208a055c74914c9029631d86410149027e2b2807a81333e1c548409787ce2a4204ac09f1521023e009861880f7023c6e3807b01b5023e003807b046102369258a2680f7023403d8096811b001c4a09039115501ee2b986e70b0201be0a2832b15d231d202dc60b0c2a0dfa025c60302e900e60258f5d00de031402d803880df00ec025405b8ac6016c48c82611125016e037808d0d7601ec02d85d70096060c96385392231023602d8007124202342af8563003232dc4de408d80b602340038920811b016c81c889a80f7023409b807b00b601bc047842f00963ec428681830656035c0c880c0811f031449085650ac2226c87389bc811b4364037408180ee3cc4080407b80f602340c880d70c821aec037827f0436017c040408d80de436409b407b8096060c037c04b00720314037805b124204648bf80d680df012c08c807b01ae01bc3e2805b11c20644040c6410d761bb434086eb0396086c34182b1034101be0258119009601bc03dc137021a38c2037c1910749016e719804a80af1aec40a404b9b8e031448f80810096035c037808d13ea015c4f691cf0ade1d5a02bc06f026e016c4c2804b01ae031448f87ff00ae45ac46f405784da105c892820700ae428c1bf406f818a247c03780dd13d901be2b2855f1356187c02d89850096035c4ea81c923d627d42b1854b09b226ea02dc04b01ae031448f806f11be016c03d89ed010f39dc1038471041d01ee062891f00de037402dc05b11bd01be062891f009639dc037820713da159487889ab009e02247c3846d0ac601c2037c04b01ae017404689f5154e00e202ed26304e21cb2028c07b0b662a5a025c08f00a2017404689f50d7e012c4ea82f5010e26ec26c86a080a301bc02e813700a2168c2d089ed05720dfa043c563010340e444c406f80ba04dc46f800722d6247a02ec09b00a2012c4ea81fd13ea1afc2b790b30dd5014602888df01361462028c007123e261413f804b0ffe14640288511002a01541bf89ed0026027c4dd4051809601444ea405ba05a04da028c75513e9012e047855f11320bd47a286b8805b09b4025829d14be0b8410e802d0b6e021c0ea402d84da012c14e821d14be0b84041802c8097020404a809903aa00b60bd817901c900a609f82d48037169441d40138036004c7bf401b8052157400d4027840e388200dc6c7003600a4013802d04c2157c453404580063e9a013c0270059005e35186a7002d00de00191fc805b006c17a80290d8e1b2c1bf80130d4628c4503802d072a0e7c536803709d217441039112805b1b1c2af90d1116500a600d86c70d960dfc0099191005200b451882f509da00de5038395073e29b479c8d2b14f500b635886c70d960dfc00d91910bfe1b1c3518027148e02cc2e740298d8e1b2c1bf8029005a00dc2d085a5154500de00d86c723220bd435886a0805b1b1c8c880130d46173c2e6923f016500a636386cb06fe004c3518029005a1ef4299852b006e29fc54a80d707aa1a8c2b58db1087208ac6c84037a1aa0142016c0290d8e00b453f91e9152900b601686c72322004c351843f0c9e02343188439006e22d453640379b6222d4543402d80521b1c365837f1462295c51e843f11b20232014c6c72322006c365837f00261ac4351802905ea00b45d18a46805b28c451e856b0cee1ef429989bb05fa14ac25b8d910b06362a014c6c70036009c2b290e71165009e845801b8d8e004c003894b127a006c4af900b125a15940038885003e15744ab401f8ad63fac3158e2680371b1c003893d1296135c00986a3222d005e7c286f51f1100563278051126e0832009c6c7045d002e29683188007002c2b1924f03d603e48238df90006002c2ad835701c2211a005c00b2296069c927835700161c0480b87ed05862b8c0018df9208e19ba005c5691c66371c1ab80030dce002c08f881f002a1bf4353855f1c0e46440b481a5220612a41f885470031002e0a78dc7045e14dc1ab9207249e0cb400386e71d5606540f581f102761fbc06980eb0b0e2fb460b8adb187601740e382a7006e0d443b187650e2e1d740c58b45095e0b42001c0031eba000c365865d0dfa0d941ab87c3102601a41c3846b202615a40f18dc7000e002c0f48013125a1eb40a34013a026004c81c88ce8027)) (q (ReplayFast.packedGroup 6 0x88401e80b7059d00f6359826f0c9e18c42ae803d0dee125494e403d807a02de2ad8012816b01f402a80eb0c9e02dc02a80eb204e0bb411a849b0ac2004a03ec05502e203aa02ac0070196001430f85a5001a0154121807d0026068407c85691c3e075203ec00700aa02d40ea4055801a01f402a8111016b47a406b4055801a01f402a80f080fb003419b861f0026093408d80f105da001c82382cd016a1d8458081c1045e14dc0db807c816b004c05a82cd208e3e8417680cb000e00e485d853d021201f42b284cb0b62279407780f5031a2eec101823f1c161ba203ec22d00fa11ec2ea411b801a041e0cd908b022103e637d80d58c76189a065c2ed0caa1a3205dc1c90416072a038d15f082901b6184812e80a70c0c24b400d811a003404d853d2176014c0c7856500e20f1c03681b10366420466d406d85ce34fc0e7803904fe44845ed824904762d44685806d0999014e00680c5039e023485d853d00720b9c04d8219027602ec61683c708fe014c1c084792242092406a40bb818a086401c80c7073a40dc0d0408d811a003405d80cb2242420489085630ab640ec17390b924d6094424f87d101de36cc10092b50285032e046800d01760b0412c809b018e07ec85c926b0ac218ec77585b106c209b450680ea817700342b08106811b158c81d8c5b011a13440dd408d98b60034065856102790036003813101d602ec0a58269011a03e421a800505ce00342b1855f036e00541a586c3045e06b2006c13101d610d40a58db3001a448417390b908fa2b0a07cc0cd20760c9432787c70451023681d831e801b081c04d80c722e60034046855b04320c3c0e480f9034102360a5813101d609b4006801523d20232006c13101d610d4002814904261b0c81d82e7029609a4580829304da158c2af81b7001a00541a5811b035a14940d08dfd026d052e05d813101d610d4002903b05ce0a6c14b814b019603340038efd12aa158c2af81a9036206cc0db8015064a0d2c79e82490d86166c28681ada37604bc9288176829702ec09880eb20760adc0a584731f0618d42dc855f0aca12fc22940bba0760b9c05d413185ce3bf493581310c3e42e481d82e7097e131c4f18c5b035a0f0c0ed8267037238fa0d6c1b703621fb414d4131a0760b9c28890b924d63bf43b084bf0cae034409885630abe06dc1a58015035a067410e8dc52376060a098d26b0c760b9c77e809b018e168c098915484bb3f0c01c425b8ab606b206dcdc701b5031e6e380c6813f371c04f40999b8e0262052cdc7014902366e3808c812f371c04b40879b8e021a02ecdc700b904ae6e3812a83eb371c0fa42579b8e479a0d1cdc7034509566e382c6842f371c10b419d9b8e0672129cdc70af1040e6e3810281fb371c07e40bd9b8e02f203acdc700e901366e3804c83bf371c0ef424f9b8e0f3a0f0cdc703c109166e382fe8487371c8cf423d9b8e3a3211ccdc7098508ce6e384a88463371c25d422d9b8e147a115cdc725c9013e6e3804e81c7371c07140719b8e01c210ecdc7232106b66e381ac825b371c096421b9b8e262a10ccdc70fdd08466e38232841f371c391420d9b8e098a104cdc7233507f66e388f683f3371c3ef41f19b8e1f6a0f7cdc710d907b66e3886883d3371c43941e79b8e28c20eecdc714fd07666e3898e83ab371c4a541cd9b8e27f20e5cdc711c907266e3892c838f371c50341c59b8e288a0dfcdc7113906f66e388ce834f371c43b41a59b8e24320d0cdc71279067e6e3861a8337371c47441959b8e24020c8cdc71205062e6e38ab88307371c51241819b8e266a0bdcdc7150505de6e38a5a82eb371c4c341639b8e23520accdc7133104de6e38988825f371c4ba41179b8e222a08acdc711a104466e388ee821b371c469410b9b8e2212082cdc7116504066e388a681f7371c52b40f98a4a04ba07bc607007103c66e382f51236031a075cdc701d6232c00390390a1503ae2af8dc7002a47a453d40899b8e25d4044814681d30b9416a835301cb06141a240e1815e09b42ab40db8a16234c486919f110a24b40fa814722c212d42368207072a11c40ec40d998ae035e2ad801481a7000c07440c781a622fc0638a6c81a7001c81c895e818f001c4af85632116291a061c3570689030626780ae8167041401c40b1873e059a055c55f0029027e81b916b03450266442890d18ae252a04bd1e10766085a046c94b116607fc4c7407b8aba0052037c145140900f632786fa806715740194019934e00e200ac015007a3ec429a83f10032005403d806f05ba159404b80071282005403783f100320b7403d8565011a025e8f080151f6214342b9801503ae025c04c864114763efc70840999c3e28da04bc63b0d7a00540eb86c921fa04541e9850903b901be00383f100321b9c00a8fb10a1a14c40378941242e24cc35f8d0c80df00547d88531012e0fc400c806f144e137c475832b008501be037908b190d01be373858100de005204bc01514ba3ec42988a35000e422c4a740898c7e142a02dc60b007100f62b1807a802b371c00a8a8702b2025c2e0820700b600f454a82e3053e022404f8a0f08da12b485c403d82b2026400c8015150e001c4ab820700b609fc03d80970c061afc0558991082e2a4431f8159013200f400c40ab8d7e0bd41a68321102a111a04bc159013e) (ReplayFast.packedGroup 6 0x108c1a1409b81123faa042c63b0c8210e4042409581561594003802d025e15bc04a81470392413c0038010812b00a4016811f0152031c00381a1015613642b281c9000e0684008914280a31bb40c5403f83fa1512016c0ab007e0144014811f08721aac3188663005a158c009803d0c3215940229009012a092c4be8232812b1594014809480a330bc68e8563002600a408f835703563b7201fc56303fa15142b4801323e500b62b180130052047c9628711087202ac0fe85450ad200b4381833920ed00b601485630156047c38880130aca05bc58d4029807e0d5c2b28029005a00fc00380810136014405a80ef06861a9c37e40b5818e09642d18f77087a020e41d81c680a3026c063802d0b4600a412c80d48053026c063802d0b4600fc1a2834102d203bc353802920861bfc37e85690c764054028402986821a9c1a28179240e00a401f402d807e00b4075403f815600fc04180b504da3e741a286ab06963e2431d8154816b00340758565016a00fc0e2843d0136031c2d180c10d3e414205ac565007e03b407591eb038e47ac33b80b481db00fc041826d068a02941a58154818303b40ee408382ba05a4041803f0a92300421c80c101d505760068565016a071a028c5631fd6073201fc00d0156159401f805101d5014e0bd819d227101460c1843d1b6205ea01fc053007e09b4028834480a703bc2b2818302fe02240ae817a807f02ac0c280eb001a026c2b2818303d2062c0bf802504da014c34086130c760b2c01f825e830b06140c6c565030506162b1817709b202246e2417f896a062a061d0a90009026e04d80ab1e62001c07580810aca498c00285a501862c4c0e34163830a3582061c43d0fd218f406141498b66077406184390c621c4431d91e1031504b630f8243249604b2051c0a7067e028a0a1c11102f62efc0ec40bb840e001c85883952382031c1cf80ba827b0aa40bf404d809a040c845825481eb066c08687d902c500e6610813d1832436c60d814900722b4460e80f510b904f60a1813d183a4aa460d4187800e08620a8cc7102a233420c2cd690a8232fa0b5c965118a07fc4ca40e58ad60572061cdb103b9003e061800f02d6031c00380410ac6012c067c1bd04c20772007c007001e030c002803d025e039404c80cf02e340e408a40e5800e00f4097800d03220e541dd8f35018d003e061817101320f040b5800f01c905fe08681a3206d039600286bb1f420bb431d80e5164a1bb20b8c0c3095a0e541dd817f000a15840638171000e158406385a10ac611b42e381f5041608e481b4171800e16840b8417f81860eec06380050b420e542b1847b05be171c103829e82e302ec2e340f79626035a061c0c31b9a03da061c0c30dc105ae1dd867c81ef0cac54440c3884e3ec204cc00501ee031a044c56f0ad605ea034c1c90552072a031c12f028e18ec0448641000a043c7af405d82a6026406b81c9002e00f40a384b50102069408581f10342004c06186fb0dfe18ec1a582db0d0a0be478a8333054605ac034850b00ba018c0638abd1a32392421d8ea080bb005c01e814700ba0102034c01700d205c2061c03d028e15a40614171802e00f40a386fb0c760b6c86c804082a701ec04cc0810131052e1f8819e80730ff401c4149880a00e20a1c409007104f61fb8038826712dc01c413187aa00e208dc5170071044e29f8458802b156400a410f88960052084c185002903e6228801481df05fc00a40ed8d7a44e2028cedb00a10176087805c81cb16144f2407f807a01fa065c03d191902f613f80bc810302042ae80150196068404081d50022007c07240cb8ac20206069801680e310f406b406383aa068400881c2802f005c0068146802f04bc33b80710112018c96981a50aba005a038c12f00c6032c00b81a5010201c409740cb8aba018a040cb0f0149018e0408015025e032c07580630c8200147af843922620752065c12f002a0b5c0ea40818c76018e00a80ef025d005e2ad801701d6018c063812f0b4606840ea84d70d7a1a8417980b680c7026c0a39263019603b409786770102001407581c903f207549098015043e018c910803904b20afc2af83e281970694065812e81df47640ea40ed801a051c09780ed01d62a9c0ea40ed825e07e408980cb034903a603d8565013103962b2810a81c304bc0758bbf0349034625a81c8819f00f409940cb8e920752061c011209d02fe32e819880e347840ea403384da2be454b841701d21044039401784da005c57c832f17ee03b40198071089a0e5c1ae83f501a101c61af80e48067005c1978bf70abe2be40768071000e09b40198f89152e48d431d80d1030a0d141a5819d0dda01de08a812f21ce05da019c2cb0066031c13686ab0b663e140258291089e472c31a401780ee005c05f87e7015e03842288442817f09b435585b91a3a030a03bc0770cee02fa03bc67700ee09b435585b901870d1c0c387fa817f01dc05784510a9e110c7ce40b7a56e3f0440a40b5838a060c2b991e1154e078431d87b301d502167af800480fb05dc1a6813680ab0e6c01c403d807a411c02a835f017e01f434481f30e021a9c5e1407d82a6015602a80cf0cb6298c1ae801324e21c0202ac055097a0d5c0018fa706520dea02ac083010a030a01ece3300aa03ac03e80b5007a1a8c111403d8d66))) (q (q (ReplayFast.packedGroup 6 0x3dec837828a806f009c18382191bf900ce013830700ed00a63208036804f01040068033005201140c0802724c6001432091e103b1009e06380330052011409b8027016205d2013c0330052011409b82df004e0272022d02f00660b7c014829704b23c6c3ec807c8067011401980eb009205dc5df819a80931f64022403380662c7473b8045808a003401681370302149409982570b2901160168307001a19dc0198045040e3e1c2ec80eb01ea04b40438095026e049405d4045805a0112019c06d006601167108e77026d00ce063820b020d0036019800d008a00b40268049033604dc73b82070416032c0634049809a0494024404d808a00b400381a5006600f40978755015501260038045206e068470e80aa808b001c09d800704320114019803d0a6e08bc024874b187e022403d4045808a061c024c537045e30241188e2704350116019800d09fe078c003803d01da001c019800d009900ce019802d037a03ec3db81dc806706240ac80fb0172159402280330006062c028804902b21d240ee405181f60714063900b03b9011601980fb038a001c0a3804500b6056417b8051018e08f4184405181f607140018033000e051c022805b02b2062c35f834d25720324028405b805a06f402d81dc8067001c07d8033018e038c0b38146806703ac001800700661cb493180ce8067051c07d800303160654040800500ba081c5df8033005a0562040c5a512a2077202ec0fb23820e540ee85bb1c19016e0949146808301040928059845e42d2020c22f0026001c0208219020237f4715923d026d01062b280038082000c11780588007000c02080bf000e020402d832d007a07240d0852500ba042c26b84ef2016077c063809b01b50166020808100b2040405f800300b6002c009904f1dfe15a437f834b02bd016605f80030082016c040800b096a0bdc009850f09ae13b480590e5072a031c02c86fb0dfe3ce431d834b01d6025c80681a68017073400580d51c4d0206003805b018202040e440c180b601041178003017e1f640e68843015502fe02d8041007a001c0a3908b01f502e681981bc812f12d4001804100260cb434282cb234e04e413e902f052d016e003804103ce492c0ea40418082158c082800720720752020c003000e158c02080d9021501062b18041000e146c01e809700b6084204bcdfd0005020628d8003007a001c0a380d11dfe413c0f1856905f232e41a58fec80b7210c06b4045872a0e7c0664041800e0724001872b037d00de027805b0d01000e04b8037000e025c01e80b90006011405f83d9059602040a381c90082184a040c0b9012e000c1ec80c7017e0204016803d000e0304025813c817302e406b80130172025c040803d008a0d5c596919d1dba0bac09f81090cd20af205cc00701a6025c05c802d0215034e06980b90102025c07281a7037e041407380eb017e001440380dd018d039e26d843d0a950396016809681a702e404b803d005a06f2066cf39018d02e6003803d2072075406880e4812f025c8f481d8812f02ac04b40a18c7a48841408684812f001c04b81a48103020407580d302ea02840ec90490155028608b800701420692040c073010205d401e815903b2146c42140a18242001c81b81a48103001c04081a50156025e06b8093822e439c09b4081800e020416f817280ff1714549868680e7409403f405f8ad6047202bc029001a085c02f81148067093c17a830c802b00a401980b9019a0d540848197068a1ab413682df00f601cc1b7801d03a6115400a403380ae025c16f86ab00f600cc2f88029052e0a7c505809303d60dba04bc2df003a015c014807395f201ec14f80730142282c23b4057800e03bc64f8057001a0774014800d012d015e0778c9f01d6015c85480c70b46067405b405fa3c2041202bc0eb001a00a413f800500ae031c02f805b0bb217541df81f700e5017e075863f0d060b2c067829680af00142d2863f0096015c3898aff0d06428402f82a501ce121c1a7817c81df0204014817081d3001c00b40d5839a04a40df405580aa36b2067c259012901d6075810d034a01d40b640c1819e035406080c681ab00b40ac902d03290306016813902b1025604a8004816b0cb407440a9a5724b4c12c80a481373e1c10391c3070a458202cc56900b2165201fc43d025500b6054802d0156158c01f80c102d2026a054c029005a056c036409581d6083c290406d8ac600a400380ab005a047c05480c7007e035403685c704160252036c69d016a01b206ac03f000e159406380d5045503b609781d500224502036c12f041601b2068c0d1028d02a601480ed0aca072c2b1819b023e00b405480c7073e02ac26c88e709d903b607680290aca0832076c029005a0644055856311ce147206ac029060e139c05584d922d6072c07e84f0816b167c34a8314807f02d401f8004816b02d407d802d02ee1aec06a40b58052066c00381a1005a05dc055811f0152031c2b780b50ae2246a01fc029023e16cc0168177015615bc014811f007e10e4318863b239100fe01680ab02ee15bc01f40d5815600b40bb856f21350306014811f0aca02ac01680c102ee03ec0e6856f0d7e1bac3d691bb0c76190405281e3069600141a1836d06de3d7c35381408183025465b80aa816b00a4055802d033605dc48d82f30d32) (ReplayFast.packedGroup 6 0x4493e824724c215842ea80d70992081401c8151024e04840598d730b22335a008c003001e0cac0088e651b1a000c27b8fb08023000c50e800f800638c4353832b1eba158c7d88531018a37e41f6800f1d560d9c96582ed14920d0c00c800309a237e481586730e964b2c06b8eab14920fb441382410ac2007458d802302c604cc0b5400f8006158c2688f5d065606bc3ad400d828a0472005c0030d8a051417a8fb10a1a04940b28f79064500168a98fb08007002c001802f001a00143aa817a800b001401780890022004c007818a802700340178089033a192a006c005005e0224006801102b20764007c13302361652002c011000a003c0178089001a052400a80130f3a05ea009c01100161584002800f005e0034044801302c2052200ac08903b206048f080851b5d003e0058561005e00340088005000e03ac00a801724ca031c2d182f501d6004c007843d20ba014a00ac0eb0112004c21e8daf0285003e0c5880f03b900360128015001e00142d980af08721ecc31d819d001a05ec00d802e801b0034005401581d6001c00780170022007c01081dd05ea005490981c4802b07bc0038015002d008600f800b033a00aa00fc17b030600bc0448ec2801f00b4008800b004a003c075801f0316060c0c8811500e2470a00fc027005a00440128007001e03ac01086a7033a00c401480c70b4602dc0ee81ed032a06f40e2823d0ae6007a018c00b006200ae31f800c80530014932800a804f00940168011000a001c005804f01a24994014400f804a00b4008800b004e003c0278afd0053001c015400f80220094016800b00522bf400780311e720e54019819111120452019c25d020611b2018c18b04ba0772014c027000e00b4015402780220094003802d028e04bc086810b0392026c0144021800e009c0168021005300a4015c09f018d00a60ea83b3021500860038020804f0014008800b0b5647340138029044a085493285cd2482013c1ca899d001e00ac0f483310be21aba015c02d001611b4081846708722a9c07592ed1f360cc42f8828e805342a400240278022001c01681dd028e09840de401b811236ba008c011000e008400582ed04b6067400d401f81161bac3779161051a0d3c311807908d1006e37586ef0c760d2c348836f095a1662009c183038e1d240ba40118ac6002a007c18304ba071a002c00b000a003c0758013007a023400d81910022044200dc027001e009400982ed0016023401e80eb000a001c1e280cb1f42411c8a6924100c23eb40359185093a45dc25f8f530ac621d406b80890036007a013c00f000e002c009808d000a00f407585a5004e00b40788074804f001c0078013007a001401080eb001600f436186430019004e0058013000715840014013801e03ac002800700520094009850d0056009c0e381dd022212d40508fa8804f001c00780250052004c286820f012a00c48f08026806344b48f08209005a0452015c1d5025e03448e240138cd6083c015800b000a1b0c01780890026094c1d6907f005a0a82017c0d7001500ae264804f0a76037c6d040298016096c0038017005205ec0c5851b02e2413c0c64029801e083c8c48004804b1584005400f8016158400180070ac6003c010c171025d003e0078fa10c76002c2b0800500061b0c006c00d01ad003e002800b001e2bf406385a1000e1584010802501ee051a012c025000a1b0c32086eb004a002c0078afd018e15842b98020804b001c007800b15fa15840018029030605fc0c5802502f604bc00280c70b421b0c03f81811d9e136c06b4029801615840018025025e031c15481908043000c00281c703ba05ec25a804b0ebd003e005856100420fac0078003000a14ec06f84c9009e362c122813100520772007c003000e002c04682ed0ac614ec06f86cd00560f142d685cd208e0244347929f001e3bb4578402b800a001c063809900aa01a2010c033003a00bc0158031000a001c00580210ac2000c366847525e200b42be8395076a0eb406380991b590086017800b029a16e426e801d000a14ec2b08afd075a000c06383930d9a168421084250db600b405782a1014e035c0108083039100ce0058005000e11241c180f900061b0c04486cd081a41dc01682f30afa143429d8afd018e168435084db1c560412013c17f0305007e0758bc5007e2f7a00dc103003607d2009c0eb022602241028d9d0dd610f40c140118c864782006c0890dd5002e0058007001a000c05a81a503aa002c003800d002606848f985691c3d00360138007001604bc0ea86bd001a19dc0d08011005a15cc8e3810b0dd6034400f8062804f009c003800b034a043400680e1015204ba013c00b01d2002c00380030aca054a005c027001600dc0494015a29e0052005c041008a03ac005800d033a00cc02b82f5154e144c31f81e70dd604a42b7830d040e0052022c02700160034039826d03a2067401980a523c21bac0f381050ade04a48ba80148017041c005820b018e081c0208027001a3e1c0758049008a2a9c08a40458092002c103820b018e010487780448093002c103820b018e009c0208045020a04a402c4045801a079c0bb917f0185002e0208027001a388408081e702ee45fc55391e1000a03ac31d85b305ea0c340058f5f087236c4087400b804e0c1c00680bd0016)) (q (ReplayFast.packedGroup 5 0x4424611400980060094000800d1f6214340078009145e194c45240098006002c021800d02323ec4286826121a223b41ca84df0011002e00181190002003409288b0801300040068015117a43bc5354005a056000a000c0031c6600240018005002200042b281e31f62143477f8a0880130044000814f000a1594004800d001e002c0a2886f13fd004600180011f62143400f81e30b2d0016001800f0002078c0128fb10a1a001452c9141145d0016001800d024a0012004c001095a078c0018fb10a1a1672000c01b000615941b98d491f6600040238295026a028a000c011036a3ecc0558ae906e60db4012800900060aec6a48017046e000481582051c621a8c0038fb10026007402f8021015a055c25085e10b9a10746664021895a091c591401da35e3292009c00320560814009801d0046017c652842d1ad1007621284212121004e29492e702c50026001836d06e60aec6a48011036a005c11b800120561594055820515d200940c78007001e3ec410380ad084a10b4215927f01fe00246b48d571ad6178402f400980060004815820500124b9c011811d00be0b4c6b9867900250026001902b040a117c01a806f044e16445d88cad0012333a008c37305be000c1b68011067a003c0478d4906e60aec012811f000603cc4f4401186da0dcc15d8003205639fa006c007003a0034007892300420044457892e803b000c71980030042001c0078fb10a1a009400e893f127612d48e2401d803a008401385151e71009e012802b0006001c25a80211f6214348e2900b12c1009608c8002803b000c0108007004a00a401e81d712c20074013811f032500a601480070a160084008802d154e41243db80ab110d00b600880290057001c01088af12e500a60018025000e142c010800f126a075c49d8aa71c6624fa012c003000e142c010800f1f6214340128011127e15cc553893b004e38ac43d811f0e92241a013c02104ea49aa012c00300ca00860018119000e25240018007001a249425a8fb10a1a44b443e832b205625342ca801f8ade02aa006c565001a006c00e83b900290076003800f069100667ae8002802b000c0338e30801b000c00c9173000e003c006894912761edc441400d803a00540018d49000e003c09d800d10fa2204301902b1842221c13291e0801b000c6a48007001e04ec0f28123180630840a78603001a2fa200ec007001e21ec003800f126200441d9893e8037000c00cc00f0075005e003800f13f10056195800280271774842877f0295003e0018fb109ea003a008ce330005003e001832b001e0dcc001800f065640ac7ae85631f6214c406282eb05da) (q (ReplayFast.packedGroup 1 0x143491c800f001200640028001000e22a4451917f1141001e001800f000e00040028025001204ec00c800d1f62143409081e51842300c6fc84d10ce6) (ReplayFast.packedGroup 0 0x60cac001800d1f62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29380 : (runProg 6 (evenMask 217) (s29380,get4 s29380 0) p29380).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h27 h28 h30 h46 h48 h54 h58 h61 h64 h76 h84 h91 h96 h107 h110 h112 h116 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s29380 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4510,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z849 65),(R Z5717 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1826,Z7070,Z1826,Z1826⟩,Z2665⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4947,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,(R Z5815 u107 107),Z1077,Z1077⟩,⟨(R Z1973 u118 118),Z7264,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R u1 Z389 1),Z5310,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),Z6772,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2196,(R Z7592 u28 28),Z2196,Z2196⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z637,Z5528,Z637,Z637⟩,⟨(R u65 Z1689 65),Z6889,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2448 u107 107) u112 112),Z7808,(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4591 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z904 84),Z5749,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1849,(R (R Z7135 u28 28) u116 116),Z1849,Z1849⟩,Z2731⟩,⟨⟨Z295,(R Z5012 u107 107),Z295,Z295⟩,⟨Z1129,Z5857,Z1129,Z1129⟩,⟨(R u71 Z2016 71),(R Z7288 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u12 Z452 12),Z5362,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u155 155),Z6812,(R (R (R u27 Z1363 27) u28 28) u155 155),(R (R (R u27 Z1363 27) u28 28) u155 155)⟩,⟨(R u48 Z2253 48),(R Z7645 u28 28),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3375⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5655,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1730,Z6911,Z1730,Z1730⟩,⟨(R u57 Z2509 57),Z7845,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4644,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1002 84),Z5774,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1894,(R Z7168 u116 116),Z1894,Z1894⟩,Z2830⟩,⟨⟨(R u71 Z325 71),Z5046,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R Z6721 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2068,(R Z7359 u28 28),Z2068,Z2068⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z492 u76 76),(R Z5382 u107 107),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6847 u28 28),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2310,Z7723,Z2310,Z2310⟩,Z3488⟩,⟨⟨(R u7 Z716 7),(R Z5674 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1755,Z6976,Z1755,Z1755⟩,Z2576,Z4116⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4708,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R Z5792 u107 107),Z1044,Z1044⟩,⟨Z1928,(R Z7228 u28 28),Z1928,Z1928⟩,Z2864⟩,⟨⟨(R u7 Z341 7),Z5257,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1220 84),Z6749,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2126 121),(R Z7484 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R u12 Z561 12),Z5407,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R Z1605 u91 91),Z6868,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u126 (R u110 Z2391 110) 126),(R Z7754 u28 28),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3551⟩,⟨⟨Z754,Z5697,Z754,Z754⟩,⟨Z1794,Z7031,Z1794,Z1794⟩,Z2623,Z4310⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4554 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z869,(R Z5724 u107 107),Z869,Z869⟩,⟨Z1830,Z7078,Z1830,Z1830⟩,Z2671⟩,⟨⟨Z247,Z4967,Z247,Z247⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5827,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1986 7),Z7272,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2914⟩,⟨⟨(R u65 Z418 65),Z5334,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6783 u28 28),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2210 u171 171),(R Z7596 u28 28),(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3319⟩,⟨⟨Z646,Z5549,Z646,Z646⟩,⟨(R u65 Z1698 65),Z6893,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2452 u107 107) u112 112),Z7819,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4604 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z909,(R Z5755 u107 107),Z909,Z909⟩,⟨Z1857,Z7146,Z1857,Z1857⟩,(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨⟨(R u7 Z304 7),Z5020,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),Z5862,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),Z7295,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2961 121)⟩,⟨⟨Z459,Z5369,Z459,Z459⟩,⟨(R u84 Z1435 84),(R Z6819 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u48 Z2259 48),(R (R Z7650 u28 28) u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3382⟩,⟨⟨Z683,Z5660,Z683,Z683⟩,⟨Z1738,Z6920,Z1738,Z1738⟩,⟨(R u57 Z2524 57),Z7850,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4676,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1010 84),Z5778,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1903,(R Z7192 u28 28),Z1903,Z1903⟩,Z2850⟩,⟨⟨(R u71 Z329 71),Z5050,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),Z6726,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2077 u112 112),(R Z7401 u28 28),(R Z2077 u112 112),(R Z2077 u112 112)⟩,(R u121 Z3046 121)⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5387 u107 107),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R Z1499 u125 125),Z6855,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7738 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3500⟩,⟨⟨(R u7 Z723 7),(R Z5678 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1760,Z6983,Z1760,Z1760⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),Z4248⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4721,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1053,(R Z5803 u107 107),Z1053,Z1053⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z7246 u116 116),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,Z2869⟩,⟨⟨(R u71 Z361 71),Z5275,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1224,(R Z6754 u28 28),Z1224,Z1224⟩,⟨Z2145,(R Z7512 u28 28),Z2145,Z2145⟩,Z3231⟩,⟨⟨Z599,Z5411,Z599,Z599⟩,⟨(R u96 Z1649 96),Z6875,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2401,(R Z7760 u28 28),Z2401,Z2401⟩,Z3632⟩,⟨⟨(R u96 Z798 96),Z5701,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1814,(R Z7043 u28 28),Z1814,Z1814⟩,Z2651,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4559,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z891 84),Z5731,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1834,Z7103,Z1834,Z1834⟩,Z2678⟩,⟨⟨Z270,Z4996,Z270,Z270⟩,⟨Z1105,Z5833,Z1105,Z1105⟩,⟨(R u7 Z1993 7),(R Z7276 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z2929 u116 116) u128 128)⟩,⟨⟨(R u65 Z427 65),Z5353,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1322,(R Z6791 u116 116),Z1322,Z1322⟩,⟨Z2244,Z7624,Z2244,Z2244⟩,Z3327⟩,⟨⟨Z653,Z5564,Z653,Z653⟩,⟨(R u65 Z1704 65),Z6897,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u48 Z2463 48),Z7827,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4615 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z944 84),(R Z5759 u107 107),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1867 u116 116),Z7153,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u7 Z316 7),(R Z5026 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),Z5868,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u48 Z2041 48),Z7303,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3018⟩,⟨⟨Z483,(R Z5373 u107 107),Z483,Z483⟩,⟨Z1464,Z6831,Z1464,Z1464⟩,⟨Z2282,(R Z7687 u116 116),Z2282,Z2282⟩,Z3388⟩,⟨⟨(R u110 Z693 110),Z5664,(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1743,(R Z6936 u28 28),Z1743,Z1743⟩,(R u121 Z2542 121),Z4083⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4690,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5782,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1914,(R Z7205 u28 28),Z1914,Z1914⟩,Z2854⟩,⟨⟨(R u71 Z333 71),Z5056,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z6738 u28 28),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R Z2081 u112 112),(R Z7448 u28 28),(R Z2081 u112 112),(R Z2081 u112 112)⟩,Z3079⟩,⟨⟨(R u12 Z547 12),Z5392,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1577 u32 32),Z6859,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2332,(R Z7744 u28 28),Z2332,Z2332⟩,Z3517⟩,⟨⟨(R u71 Z739 71),Z5683,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1764,(R Z6995 u28 28),Z1764,Z1764⟩,(R (R Z2610 u116 116) u122 122),(R Z4278 u107 107)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4730,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1064,(R Z5807 u107 107),Z1064,Z1064⟩,⟨(R u110 Z1952 110),(R Z7252 u28 28),(R u110 Z1952 110),(R u110 Z1952 110)⟩,Z2875⟩,⟨⟨(R u71 Z365 71),(R Z5284 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u96 Z1228 96),Z6758,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z7529 u28 28) u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨Z618,Z5415,Z618,Z618⟩,⟨(R (R u96 Z1657 96) u128 128),Z6880,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u48 Z2405 48),(R Z7765 u28 28),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3642⟩,⟨⟨(R u1 Z817 1),Z5705,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1818,Z7053,Z1818,Z1818⟩,Z2657,(R Z4480 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4582,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z899,Z5744,Z899,Z899⟩,⟨Z1838,(R Z7129 u28 28),Z1838,Z1838⟩,(R Z2689 u20 20)⟩,⟨⟨Z290,Z5000,Z290,Z290⟩,⟨(R Z1125 u118 118),Z5837,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2007 71),Z7280,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2941 57)⟩,⟨⟨Z436,Z5358,Z436,Z436⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z6808 u28 28),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u48 Z2248 48),Z7631,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3357⟩,⟨⟨(R (R Z674 u46 46) u142 142),Z5584,(R (R Z674 u46 46) u142 142),(R (R Z674 u46 46) u142 142)⟩,⟨Z1723,Z6902,Z1723,Z1723⟩,⟨(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),Z7833,(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4631,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z997 84),Z5764,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1871,Z7158,Z1871,Z1871⟩,(R Z2771 u125 125)⟩,⟨⟨(R u71 Z320 71),Z5035,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),Z5872,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2053,Z7309,Z2053,Z2053⟩,(R u57 (R u27 Z3022 27) 57)⟩,⟨⟨(R Z488 u76 76),Z5378,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1484,(R Z6843 u28 28),Z1484,Z1484⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7694 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3445⟩,⟨⟨(R u7 Z707 7),Z5669,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1750,(R Z6949 u28 28),Z1750,Z1750⟩,(R u121 Z2550 121),Z4091⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4701,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,Z5787,Z1023,Z1023⟩,⟨Z1922,Z7223,Z1922,Z1922⟩,Z2859⟩,⟨⟨(R u7 Z337 7),Z5250,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u96 (R u84 Z1213 84) 96),Z6743,(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R u57 Z2089 57),(R Z7452 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u12 Z553 12),Z5396,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u96 Z1588 96),Z6864,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2347 u125 125),(R Z7750 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3546⟩,⟨⟨(R u71 Z746 71),Z5693,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1788,Z7001,Z1788,Z1788⟩,Z2617,Z4300⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4940,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1073,(R Z5811 u107 107),Z1073,Z1073⟩,⟨(R u110 Z1961 110),(R Z7256 u28 28),(R u110 Z1961 110),(R u110 Z1961 110)⟩,Z2884⟩,⟨⟨(R u71 Z369 71),Z5301,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z6762 u116 116),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2177,(R Z7588 u28 28),Z2177,Z2177⟩,Z3257⟩,⟨⟨Z628,Z5522,Z628,Z628⟩,⟨(R u1 Z1666 1),Z6885,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2413,(R Z7792 u116 116),Z2413,Z2413⟩,Z3651⟩,⟨⟨(R u65 Z840 65),Z5712,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1822,Z7057,Z1822,Z1822⟩,(R Z2661 u116 116),Z4492⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4546,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R Z5719 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,(R Z7072 u28 28),Z1827,Z1827⟩,Z2667⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4949,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R Z5816 u107 107),Z1079,Z1079⟩,⟨Z1977,Z7266,Z1977,Z1977⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u1 Z392 1),Z5312,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),Z6775,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,(R Z7593 u28 28),Z2198,Z2198⟩,(R Z3263 u125 125)⟩,⟨⟨Z638,Z5529,Z638,Z638⟩,⟨(R u65 Z1692 65),Z6890,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z7810 u116 116),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4592 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z905 84),Z5750,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1851,(R Z7136 u28 28),Z1851,Z1851⟩,Z2735⟩,⟨⟨Z296,Z5016,Z296,Z296⟩,⟨(R u7 Z1132 7),Z5858,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),(R Z7290 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u12 Z453 12),Z5363,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u155 155),Z6813,(R (R (R u27 Z1364 27) u28 28) u155 155),(R (R (R u27 Z1364 27) u28 28) u155 155)⟩,⟨(R u48 Z2254 48),(R Z7647 u28 28),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3376⟩,⟨⟨Z679,Z5657,Z679,Z679⟩,⟨Z1734,Z6912,Z1734,Z1734⟩,⟨(R u57 Z2512 57),(R Z7846 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4646,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1004 84),Z5775,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1895,(R Z7178 u28 28),Z1895,Z1895⟩,Z2836⟩,⟨⟨(R u71 Z326 71),Z5047,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),Z6723,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2069,(R (R Z7360 u28 28) u116 116),Z2069,Z2069⟩,(R u57 (R u27 Z3033 27) 57)⟩,⟨⟨(R u27 (R u12 Z499 12) 27),(R Z5384 u107 107),(R u27 (R u12 Z499 12) 27),(R u27 (R u12 Z499 12) 27)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6849,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2313,Z7727,Z2313,Z2313⟩,Z3489⟩,⟨⟨(R u7 Z719 7),(R Z5675 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1757,Z6978,Z1757,Z1757⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z4120⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4716,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,(R Z5793 u107 107),Z1046,Z1046⟩,⟨Z1931,Z7235,Z1931,Z1931⟩,Z2865⟩,⟨⟨(R u7 Z342 7),(R Z5259 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1221 84),Z6751,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2128 121),(R Z7491 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R u12 Z564 12),Z5408,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u96 Z1637 96),Z6869,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z7756 u28 28),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3609⟩,⟨⟨Z758,Z5698,Z758,Z758⟩,⟨Z1797,(R Z7036 u116 116),Z1797,Z1797⟩,Z2632,(R Z4388 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4555 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z882,Z5727,Z882,Z882⟩,⟨Z1831,Z7079,Z1831,Z1831⟩,Z2672⟩,⟨⟨Z267,Z4977,Z267,Z267⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5830,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1987 7),Z7273,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨⟨(R u65 Z421 65),Z5336,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6785,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2212 u171 171),Z7608,(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3321⟩,⟨⟨Z647,(R Z5555 u107 107),Z647,Z647⟩,⟨(R u65 Z1700 65),Z6894,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2453 u107 107),Z7823,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4606 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z910,(R Z5756 u107 107),Z910,Z910⟩,⟨Z1859,Z7147,Z1859,Z1859⟩,Z2757⟩,⟨⟨(R u7 Z309 7),(R Z5021 u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),Z5864,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),Z7296,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2962 121)⟩,⟨⟨Z460,Z5370,Z460,Z460⟩,⟨(R u96 (R u84 Z1438 84) 96),Z6820,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u48 (R u12 Z2260 12) 48),Z7652,(R u48 (R u12 Z2260 12) 48),(R u48 (R u12 Z2260 12) 48)⟩,Z3384⟩,⟨⟨(R u110 Z685 110),Z5661,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1739,(R Z6922 u28 28),Z1739,Z1739⟩,⟨(R u121 Z2535 121),(R Z7851 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4682,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1013 84),Z5779,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1905,Z7195,Z1905,Z1905⟩,Z2851⟩,⟨⟨(R u71 Z330 71),Z5052,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,Z6727,Z1182,Z1182⟩,⟨(R Z2078 u112 112),(R Z7413 u28 28),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u121 Z3055 121)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5388 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1553,Z6856,Z1553,Z1553⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z7739 u28 28) u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3501⟩,⟨⟨(R u7 Z725 7),(R Z5679 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1761,Z6988,Z1761,Z1761⟩,Z2596,Z4258⟩⟩,⟨⟨⟨Z141,Z4722,Z141,Z141⟩,⟨Z1056,(R Z5804 u107 107),Z1056,Z1056⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7249 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z2872⟩,⟨⟨(R u71 Z362 71),(R Z5277 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u96 (R u84 Z1225 84) 96),Z6755,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2151,Z7518,Z2151,Z2151⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨Z602,Z5412,Z602,Z602⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z6876 u116 116),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u48 Z2402 48),(R (R Z7761 u28 28) u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3633⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z5702,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R Z1815 u107 107),Z7044,(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2652,Z4420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4570,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z892 84),Z5738,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1835,Z7104,Z1835,Z1835⟩,Z2680⟩,⟨⟨Z285,Z4997,Z285,Z285⟩,⟨Z1108,Z5834,Z1108,Z1108⟩,⟨(R u7 Z1995 7),Z7277,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨(R u65 Z428 65),(R Z5354 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1328,Z6803,Z1328,Z1328⟩,⟨Z2245,Z7627,Z2245,Z2245⟩,Z3351⟩,⟨⟨Z654,Z5575,Z654,Z654⟩,⟨Z1706,Z6898,Z1706,Z1706⟩,⟨(R u48 Z2472 48),(R Z7828 u116 116),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4616 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z947 84),(R Z5760 u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1868 u116 116),Z7154,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u7 Z317 7),(R Z5027 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),Z5869,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2042,Z7304,Z2042,Z2042⟩,(R u57 Z3019 57)⟩,⟨⟨Z485,Z5374,Z485,Z485⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6840 u28 28),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2289 u107 107) u112 112),(R Z7690 u28 28),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,Z3390⟩,⟨⟨(R u110 Z696 110),Z5666,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1744,Z6940,Z1744,Z1744⟩,(R u121 Z2544 121),(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4696,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5783,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1919,(R Z7217 u28 28),Z1919,Z1919⟩,Z2855⟩,⟨⟨Z334,Z5206,Z334,Z334⟩,⟨(R (R Z1208 u20 20) u32 32),Z6739,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R Z2082 u112 112),(R Z7449 u28 28),(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u12 Z548 12),Z5393,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u96 Z1581 96),(R Z6861 u116 116),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2334,(R (R Z7746 u28 28) u116 116),Z2334,Z2334⟩,Z3519⟩,⟨⟨(R u71 Z740 71),Z5684,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1765,(R Z6996 u28 28),Z1765,Z1765⟩,(R (R Z2611 u118 118) u122 122),(R Z4279 u107 107)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4732,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1067,(R Z5808 u107 107),Z1067,Z1067⟩,⟨Z1954,(R Z7253 u28 28),Z1954,Z1954⟩,Z2876⟩,⟨⟨(R u71 Z366 71),Z5288,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,Z6759,Z1235,Z1235⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7566 u116 116),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3254⟩,⟨⟨Z620,Z5416,Z620,Z620⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z6881 u116 116),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u48 Z2407 48),(R (R Z7766 u28 28) u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3644⟩,⟨⟨(R u1 Z819 1),Z5706,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1819,Z7054,Z1819,Z1819⟩,Z2658,Z4482⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4584,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z901 84),Z5745,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1845,(R Z7130 u28 28),Z1845,Z1845⟩,(R Z2691 u20 20)⟩,⟨⟨Z292,Z5001,Z292,Z292⟩,⟨(R (R Z1126 u94 94) u118 118),Z5854,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2010 71),Z7283,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2945 57)⟩,⟨⟨Z440,Z5359,Z440,Z440⟩,⟨(R (R Z1340 u94 94) u122 122),Z6809,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u48 (R u12 Z2249 12) 48),(R Z7632 u116 116),(R u48 (R u12 Z2249 12) 48),(R u48 (R u12 Z2249 12) 48)⟩,Z3359⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5586,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1724,Z6906,Z1724,Z1724⟩,⟨(R (R (R u48 Z2479 48) u64 64) u176 176),Z7837,(R (R (R u48 Z2479 48) u64 64) u176 176),(R (R (R u48 Z2479 48) u64 64) u176 176)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4634,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z998 84),Z5765,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1874,Z7163,Z1874,Z1874⟩,Z2825⟩,⟨⟨(R u71 Z321 71),Z5042,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),Z6713,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2057,(R Z7322 u28 28),Z2057,Z2057⟩,(R u57 Z3029 57)⟩,⟨⟨(R Z489 u76 76),Z5379,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1485,(R Z6844 u28 28),Z1485,Z1485⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R Z7695 u28 28) u116 116),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,Z3446⟩,⟨⟨(R u7 Z710 7),Z5670,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1752,Z6955,Z1752,Z1752⟩,(R u121 Z2551 121),Z4102⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4702,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,Z5788,Z1032,Z1032⟩,⟨Z1923,Z7224,Z1923,Z1923⟩,Z2860⟩,⟨⟨(R u7 Z338 7),Z5252,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1215 84),Z6744,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 Z2095 57),Z7464,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3107⟩,⟨⟨(R u12 Z555 12),Z5403,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u96 Z1589 96),Z6865,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u126 (R u110 Z2380 110) 126),(R Z7751 u28 28),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3547⟩,⟨⟨(R u71 Z748 71),Z5694,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1790,Z7012,Z1790,Z1790⟩,Z2619,Z4305⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4942,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1074,(R Z5812 u107 107),Z1074,Z1074⟩,⟨Z1963,Z7258,Z1963,Z1963⟩,Z2885⟩,⟨⟨(R u71 Z370 71),Z5304,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1268 121),Z6763,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u110 Z2180 110),(R Z7589 u28 28),(R u110 Z2180 110),(R u110 Z2180 110)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z631,(R Z5523 u107 107),Z631,Z631⟩,⟨(R u1 Z1669 1),Z6886,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2427,Z7798,Z2427,Z2427⟩,Z3663⟩,⟨⟨(R u65 Z843 65),Z5713,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1823,Z7061,Z1823,Z1823⟩,(R Z2662 u116 116),Z4494⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4548,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R Z5720 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1828,Z7075,Z1828,Z1828⟩,Z2668⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4950,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,Z5824,Z1082,Z1082⟩,⟨(R u7 Z1981 7),Z7267,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u1 Z398 1),Z5328,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1282 u91 91),(R Z6777 u116 116),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2204,(R Z7594 u28 28),Z2204,Z2204⟩,Z3317⟩,⟨⟨Z641,Z5530,Z641,Z641⟩,⟨(R u65 Z1694 65),(R Z6891 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2450 u107 107) u112 112),(R Z7813 u116 116),(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4598 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z906 84),Z5752,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1853,Z7141,Z1853,Z1853⟩,(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨⟨Z297,Z5018,Z297,Z297⟩,⟨(R u7 Z1135 7),Z5860,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),(R Z7292 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u12 Z456 12),(R Z5364 u107 107),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u96 (R u84 Z1431 84) 96),Z6815,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R u48 (R u12 Z2255 12) 48),(R Z7648 u28 28),(R u48 (R u12 Z2255 12) 48),(R u48 (R u12 Z2255 12) 48)⟩,Z3378⟩,⟨⟨Z680,Z5658,Z680,Z680⟩,⟨Z1735,Z6917,Z1735,Z1735⟩,⟨(R u57 Z2518 57),(R Z7848 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4648,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1007 84),Z5776,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1897,Z7184,Z1897,Z1897⟩,Z2847⟩,⟨⟨(R u71 Z327 71),Z5048,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),Z6724,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2072,Z7384,Z2072,Z2072⟩,(R u57 (R u27 Z3034 27) 57)⟩,⟨⟨(R u27 (R u12 Z503 12) 27),(R Z5385 u107 107),(R u27 (R u12 Z503 12) 27),(R u27 (R u12 Z503 12) 27)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6850,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7728 u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3491⟩,⟨⟨(R u7 Z720 7),(R Z5676 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1758,Z6979,Z1758,Z1758⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z4205⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4718,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1049,(R Z5794 u107 107),Z1049,Z1049⟩,⟨Z1937,(R Z7238 u28 28),Z1937,Z1937⟩,Z2866⟩,⟨⟨(R u7 Z343 7),Z5266,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u96 Z1222 96),Z6752,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2131 u107 107),(R Z7502 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u140 140),Z5409,(R (R (R u12 Z569 12) u28 28) u140 140),(R (R (R u12 Z569 12) u28 28) u140 140)⟩,⟨(R u96 Z1638 96),Z6870,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u126 (R u110 Z2394 110) 126),(R (R Z7757 u28 28) u116 116),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3610⟩,⟨⟨(R u48 (R u12 Z771 12) 48),Z5699,(R u48 (R u12 Z771 12) 48),(R u48 (R u12 Z771 12) 48)⟩,⟨Z1803,Z7038,Z1803,Z1803⟩,(R Z2634 u179 179),Z4404⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4556 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z887 u20 20),Z5728,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1832,Z7091,Z1832,Z1832⟩,Z2674⟩,⟨⟨Z268,Z4992,Z268,Z268⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5831,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1990 7),Z7274,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨(R u65 Z422 65),Z5338,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6786,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2242,Z7615,Z2242,Z2242⟩,Z3322⟩,⟨⟨Z651,(R Z5556 u107 107),Z651,Z651⟩,⟨(R u65 Z1701 65),Z6895,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u48 Z2459 48),Z7824,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4610 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z915,(R Z5757 u107 107),Z915,Z915⟩,⟨Z1862,Z7148,Z1862,Z1862⟩,Z2761⟩,⟨⟨(R u7 Z312 7),(R Z5024 u107 107),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1143 7),Z5866,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2030,(R Z7297 u28 28),Z2030,Z2030⟩,(R u121 Z2963 121)⟩,⟨⟨Z472,Z5371,Z472,Z472⟩,⟨Z1447,Z6822,Z1447,Z1447⟩,⟨(R u48 (R u12 Z2261 12) 48),Z7674,(R u48 (R u12 Z2261 12) 48),(R u48 (R u12 Z2261 12) 48)⟩,Z3385⟩,⟨⟨Z689,Z5662,Z689,Z689⟩,⟨Z1740,Z6926,Z1740,Z1740⟩,⟨(R u121 Z2538 121),(R Z7852 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3967⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4686,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1017 84),Z5780,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1909,Z7198,Z1909,Z1909⟩,Z2852⟩,⟨⟨(R u71 Z331 71),Z5053,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1203 u20 20) u32 32),Z6731,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2079,(R Z7446 u28 28),Z2079,Z2079⟩,(R (R Z3069 u91 91) u107 107)⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z5389 u107 107),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u27 Z1566 27),Z6857,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u110 Z2323 110),(R Z7742 u28 28),(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3505⟩,⟨⟨(R u71 Z733 71),Z5681,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1762,(R Z6993 u28 28),Z1762,Z1762⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z4272⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4724,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1058,(R Z5805 u107 107),Z1058,Z1058⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z7250 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,Z2873⟩,⟨⟨(R u71 Z363 71),(R Z5282 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 (R u84 Z1226 84) 96),Z6756,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7526 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨Z609,Z5413,Z609,Z609⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z6878,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u48 Z2403 48),(R Z7763 u28 28),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3635⟩,⟨⟨Z811,Z5703,Z811,Z811⟩,⟨(R Z1816 u107 107),Z7049,(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z2655,Z4476⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4571,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z894 84),Z5740,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1836,Z7114,Z1836,Z1836⟩,Z2683⟩,⟨⟨Z287,Z4998,Z287,Z287⟩,⟨Z1114,Z5835,Z1114,Z1114⟩,⟨(R u7 Z1996 7),Z7278,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u65 Z430 65),Z5355,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1336 u94 94) u122 122),Z6806,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u12 Z2246 12),(R Z7628 u116 116),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3352⟩,⟨⟨Z657,Z5578,Z657,Z657⟩,⟨Z1712,(R Z6899 u116 116),Z1712,Z1712⟩,⟨(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R Z7830 u116 116),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176)⟩,Z3794⟩⟩,⟨⟨⟨Z35,(R Z4618 u107 107),Z35,Z35⟩,⟨(R u84 Z950 84),Z5762,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1869 u116 116),Z7155,(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u71 Z318 71),(R Z5028 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),Z5870,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u48 Z2044 48),(R Z7305 u116 116),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u57 Z3020 57)⟩,⟨⟨Z486,Z5376,Z486,Z486⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6841 u28 28),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R Z7692 u28 28),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,Z3441⟩,⟨⟨(R Z699 u94 94),Z5667,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1746,Z6942,Z1746,Z1746⟩,(R u121 Z2547 121),(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4698,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5784,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1920,Z7218,Z1920,Z1920⟩,Z2856⟩,⟨⟨(R u7 Z335 7),Z5233,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u96 Z1210 96),Z6740,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2083,(R Z7450 u28 28),Z2083,Z2083⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u12 Z550 12),Z5394,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u96 Z1582 96),Z6862,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2336,(R Z7747 u28 28),Z2336,Z2336⟩,Z3524⟩,⟨⟨(R u71 Z742 71),Z5685,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1773,(R Z6997 u28 28),Z1773,Z1773⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z4283⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4925,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1070,(R Z5809 u107 107),Z1070,Z1070⟩,⟨(R u110 Z1955 110),(R Z7254 u28 28),(R u110 Z1955 110),(R u110 Z1955 110)⟩,Z2877⟩,⟨⟨(R u71 Z367 71),Z5290,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z6760,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u110 Z2173 110),(R Z7568 u28 28),(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3255⟩,⟨⟨Z621,Z5417,Z621,Z621⟩,⟨Z1659,(R Z6883 u116 116),Z1659,Z1659⟩,⟨(R u48 Z2408 48),(R Z7767 u28 28),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3645⟩,⟨⟨(R u1 Z821 1),Z5707,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1820,Z7055,Z1820,Z1820⟩,Z2659,Z4489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4586,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z902 84),Z5746,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1846,(R Z7132 u28 28),Z1846,Z1846⟩,(R Z2692 u20 20)⟩,⟨⟨Z293,Z5010,Z293,Z293⟩,⟨(R (R Z1127 u94 94) u118 118),Z5855,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2012 71),(R Z7285 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z2946 57)⟩,⟨⟨Z447,Z5360,Z447,Z447⟩,⟨(R u27 Z1352 27),Z6810,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R u12 Z2251 12),(R Z7633 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3372⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5653,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1726,(R Z6907 u28 28),Z1726,Z1726⟩,⟨(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),Z7841,(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4642,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z999 84),Z5766,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1879,(R Z7165 u116 116),Z1879,Z1879⟩,Z2826⟩,⟨⟨(R u71 Z322 71),Z5044,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),Z6714,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2059,Z7332,Z2059,Z2059⟩,(R u57 Z3030 57)⟩,⟨⟨(R Z490 u76 76),Z5380,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1487,(R Z6845 u28 28),Z1487,Z1487⟩,⟨(R (R Z2294 u76 76) u112 112),Z7697,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3447⟩,⟨⟨(R u7 Z713 7),Z5671,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1753,(R Z6961 u28 28),Z1753,Z1753⟩,Z2556,Z4103⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4704,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1038,(R Z5790 u107 107),Z1038,Z1038⟩,⟨Z1924,(R Z7225 u116 116),Z1924,Z1924⟩,Z2862⟩,⟨⟨(R u7 Z339 7),Z5253,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u96 Z1217 96),(R Z6746 u116 116),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 Z2117 121),(R Z7466 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨(R u12 Z557 12),Z5405,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1594,Z6866,Z1594,Z1594⟩,⟨(R u126 (R u110 Z2382 110) 126),(R (R Z7752 u28 28) u116 116),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3548⟩,⟨⟨(R u71 Z749 71),Z5695,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1791,Z7023,Z1791,Z1791⟩,Z2620,Z4306⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4943 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1075,(R Z5813 u107 107),Z1075,Z1075⟩,⟨(R u110 Z1965 110),Z7261,(R u110 Z1965 110),(R u110 Z1965 110)⟩,Z2888⟩,⟨⟨Z386,Z5305,Z386,Z386⟩,⟨(R u121 Z1270 121),Z6766,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2186 u122 122),(R Z7590 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z632,Z5524,Z632,Z632⟩,⟨(R u1 Z1672 1),Z6887,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2441,Z7799,Z2441,Z2441⟩,Z3665⟩,⟨⟨(R u65 Z845 65),Z5715,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1824,Z7068,Z1824,Z1824⟩,(R Z2663 u116 116),Z4506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4550,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,(R Z5723 u107 107),Z864,Z864⟩,⟨Z1829,Z7076,Z1829,Z1829⟩,Z2669⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4951,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,Z5826,Z1088,Z1088⟩,⟨(R u7 Z1984 7),(R Z7270 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z415 65),Z5330,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,Z6780,Z1288,Z1288⟩,⟨Z2207,(R (R Z7595 u28 28) u116 116),Z2207,Z2207⟩,Z3318⟩,⟨⟨Z644,Z5540,Z644,Z644⟩,⟨(R u65 Z1695 65),Z6892,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2451 u112 112),(R Z7817 u116 116),(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4602 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z908,(R Z5753 u107 107),Z908,Z908⟩,⟨Z1855,Z7145,Z1855,Z1855⟩,(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨⟨Z298,Z5019,Z298,Z298⟩,⟨(R u7 Z1137 7),Z5861,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),Z7294,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2957 121)⟩,⟨⟨Z458,Z5365,Z458,Z458⟩,⟨(R u96 Z1433 96),Z6817,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u12 Z2258 12),(R Z7649 u28 28),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3380⟩,⟨⟨(R u110 Z682 110),Z5659,(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1736,Z6918,Z1736,Z1736⟩,⟨(R u57 Z2522 57),(R Z7849 u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4674,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1008 84),Z5777,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1898,Z7191,Z1898,Z1898⟩,Z2848⟩,⟨⟨(R u71 Z328 71),Z5049,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),Z6725,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2075,(R Z7393 u116 116),Z2075,Z2075⟩,(R u121 Z3045 121)⟩,⟨⟨(R u27 Z509 27),(R Z5386 u107 107),(R u27 Z509 27),(R u27 Z509 27)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6852,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7729,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3498⟩,⟨⟨(R u7 Z722 7),(R Z5677 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1759,(R Z6982 u28 28),Z1759,Z1759⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4246⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4720,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1051,(R Z5795 u107 107),Z1051,Z1051⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7244,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z2868⟩,⟨⟨(R u7 Z344 7),(R Z5268 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 Z1223 96),Z6753,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2136,Z7508,Z2136,Z2136⟩,Z3211⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u140 140),Z5410,(R (R (R u12 Z572 12) u28 28) u140 140),(R (R (R u12 Z572 12) u28 28) u140 140)⟩,⟨(R u96 Z1640 96),Z6874,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R u110 Z2396 110) u112 112),(R Z7759 u28 28),(R (R u110 Z2396 110) u112 112),(R (R u110 Z2396 110) u112 112)⟩,Z3613⟩,⟨⟨(R u96 Z787 96),Z5700,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R Z1813 u107 107),Z7039,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R Z2635 u179 179),Z4408⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4558,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z888 u20 20),Z5730,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1833,(R Z7097 u28 28),Z1833,Z1833⟩,Z2677⟩,⟨⟨Z269,(R Z4993 u107 107),Z269,Z269⟩,⟨Z1103,Z5832,Z1103,Z1103⟩,⟨(R u7 Z1992 7),Z7275,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R u65 Z424 65),Z5352,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6789,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u48 Z2243 48),Z7619,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3326⟩,⟨⟨Z652,(R Z5557 u107 107),Z652,Z652⟩,⟨(R u65 Z1703 65),Z6896,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u48 Z2461 48),(R Z7825 u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4614 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z940 u20 20),(R Z5758 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1865 u116 116),(R Z7150 u116 116),(R Z1865 u116 116),(R Z1865 u116 116)⟩,Z2764⟩,⟨⟨(R u7 Z315 7),(R Z5025 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),Z5867,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2036,Z7301,Z2036,Z2036⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z476,Z5372,Z476,Z476⟩,⟨Z1461,Z6825,Z1461,Z1461⟩,⟨(R u12 Z2262 12),Z7682,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3386⟩,⟨⟨(R u110 Z691 110),(R Z5663 u107 107),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨Z1741,Z6934,Z1741,Z1741⟩,(R u121 Z2541 121),Z4059⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4688,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5781,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1911,(R Z7200 u116 116),Z1911,Z1911⟩,Z2853⟩,⟨⟨(R u71 Z332 71),Z5054,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1205 u20 20),Z6733,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2080 u112 112),(R Z7447 u28 28),(R Z2080 u112 112),(R Z2080 u112 112)⟩,Z3071⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z5391,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u27 Z1572 27),Z6858,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u110 Z2330 110),(R Z7743 u28 28),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3506⟩,⟨⟨(R u71 Z736 71),Z5682,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1763,(R Z6994 u28 28),Z1763,Z1763⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z4275⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4726,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1062,(R Z5806 u107 107),Z1062,Z1062⟩,⟨Z1951,(R Z7251 u28 28),Z1951,Z1951⟩,Z2874⟩,⟨⟨(R u71 Z364 71),(R Z5283 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1227 84),Z6757,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7528 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨Z615,Z5414,Z615,Z615⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z6879 u116 116),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u48 Z2404 48),(R (R Z7764 u28 28) u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3641⟩,⟨⟨(R u1 Z814 1),Z5704,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1817 u107 107),Z7050,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2656,(R Z4478 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4574,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z897,Z5741,Z897,Z897⟩,⟨Z1837,Z7124,Z1837,Z1837⟩,(R Z2688 u20 20)⟩,⟨⟨Z289,Z4999,Z289,Z289⟩,⟨(R (R Z1124 u94 94) u118 118),Z5836,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1997 7),Z7279,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u65 Z431 65),Z5357,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1337 u94 94) u122 122),Z6807,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u48 Z2247 48),(R Z7630 u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3353⟩,⟨⟨Z663,Z5582,Z663,Z663⟩,⟨Z1717,Z6900,Z1717,Z1717⟩,⟨(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),Z7831,(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4620 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z969 u91 91),Z5763,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1870 u116 116),(R Z7156 u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u71 Z319 71),Z5034,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),Z5871,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u48 Z2047 48),Z7308,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z487 u76 76),Z5377,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6842 u28 28),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z7693 u28 28),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,Z3443⟩,⟨⟨Z705,Z5668,Z705,Z705⟩,⟨Z1749,Z6943,Z1749,Z1749⟩,(R u121 Z2548 121),(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4700,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5786,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1921,Z7220,Z1921,Z1921⟩,Z2858⟩,⟨⟨(R u7 Z336 7),(R Z5249 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1212,Z6741,Z1212,Z1212⟩,⟨(R u57 Z2086 57),(R (R Z7451 u28 28) u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u12 Z551 12),Z5395,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u96 Z1583 96),Z6863,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2339,(R Z7749 u28 28),Z2339,Z2339⟩,Z3545⟩,⟨⟨(R u71 Z745 71),Z5686,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1787,(R (R Z6999 u28 28) u116 116),Z1787,Z1787⟩,Z2613,Z4298⟩⟩,⟨⟨⟨Z194,Z4935,Z194,Z194⟩,⟨Z1072,(R Z5810 u107 107),Z1072,Z1072⟩,⟨Z1957,(R (R Z7255 u28 28) u116 116),Z1957,Z1957⟩,Z2878⟩,⟨⟨(R u71 Z368 71),Z5291,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1242 57),Z6761,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u110 Z2175 110),(R Z7578 u28 28),(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3256⟩,⟨⟨Z625,Z5521,Z625,Z625⟩,⟨(R u1 Z1663 1),Z6884,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u48 Z2411 48),(R (R Z7768 u28 28) u116 116),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3649⟩,⟨⟨(R u1 Z823 1),Z5709,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1821,Z7056,Z1821,Z1821⟩,(R Z2660 u116 116),Z4491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4590 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z903 84),Z5748,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1848,(R Z7133 u28 28),Z1848,Z1848⟩,Z2719⟩,⟨⟨Z294,Z5011,Z294,Z294⟩,⟨(R (R Z1128 u94 94) u118 118),Z5856,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u71 Z2013 71),Z7287,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z2947 57)⟩,⟨⟨Z450,Z5361,Z450,Z450⟩,⟨(R u27 Z1358 27),Z6811,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u12 Z2252 12),Z7639,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3373⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5654 u107 107),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1729,Z6909,Z1729,Z1729⟩,⟨Z2507,(R Z7844 u116 116),Z2507,Z2507⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4643,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1001 84),Z5767,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1893,Z7167,Z1893,Z1893⟩,Z2827⟩,⟨⟨(R u71 Z324 71),Z5045,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),Z6718,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2062,(R Z7357 u28 28),Z2062,Z2062⟩,(R u57 (R u27 Z3031 27) 57)⟩,⟨⟨Z491,Z5381,Z491,Z491⟩,⟨Z1490,(R (R Z6846 u28 28) u116 116),Z1490,Z1490⟩,⟨Z2295,Z7708,Z2295,Z2295⟩,Z3449⟩,⟨⟨(R u7 Z714 7),(R Z5672 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1754,(R Z6972 u28 28),Z1754,Z1754⟩,Z2560,Z4114⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4706,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1041,(R Z5791 u107 107),Z1041,Z1041⟩,⟨Z1925,Z7226,Z1925,Z1925⟩,Z2863⟩,⟨⟨(R u7 Z340 7),Z5256,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z6748,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨(R u121 Z2119 121),Z7470,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨(R u12 Z559 12),Z5406,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1595,(R Z6867 u116 116),Z1595,Z1595⟩,⟨(R u126 (R u110 Z2384 110) 126),(R Z7753 u28 28),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3550⟩,⟨⟨(R u71 Z751 71),Z5696,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1792,Z7024,Z1792,Z1792⟩,Z2622,Z4308⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4946,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R Z5814 u107 107),Z1076,Z1076⟩,⟨(R u110 Z1968 110),(R Z7263 u116 116),(R u110 Z1968 110),(R u110 Z1968 110)⟩,Z2897⟩,⟨⟨Z387,Z5308,Z387,Z387⟩,⟨(R u121 Z1271 121),(R Z6769 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2194,(R Z7591 u28 28),Z2194,Z2194⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z635,Z5526,Z635,Z635⟩,⟨(R u1 Z1677 1),Z6888,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2443,(R Z7801 u116 116),Z2443,Z2443⟩,Z3666⟩,⟨⟨(R u65 Z847 65),Z5716,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1825,Z7069,Z1825,Z1825⟩,(R Z2664 u116 116),Z4508⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29380 ok29380)
