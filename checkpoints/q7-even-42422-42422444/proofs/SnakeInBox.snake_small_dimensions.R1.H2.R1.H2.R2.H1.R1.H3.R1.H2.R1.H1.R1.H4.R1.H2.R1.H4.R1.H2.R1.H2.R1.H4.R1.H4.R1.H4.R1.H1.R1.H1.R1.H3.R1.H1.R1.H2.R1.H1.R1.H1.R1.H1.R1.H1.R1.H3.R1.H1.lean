import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s33816 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 102263910252602) (lf 57349) (lf 57349)) (node (lf 11476983971) (lf 9150449851752004452406) (lf 11476983971) (lf 11476983971)) (node (lf 106115624272048) (lf 1130507969470382092) (lf 106115624272048) (lf 106115624272048)) (node (lf 1974501) (lf 1071957877793341482) (lf 1974501) (lf 1974501))) (node (node (lf 106507) (lf 1117019160485757030) (lf 106507) (lf 106507)) (node (lf 90067113590792198824411146) (lf 131953878499386) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13490512009) (lf 134706147213344) (lf 13490512009) (lf 13490512009)) (lf 2023603)) (node (node (lf 1812127763) (lf 8855473066865280729112) (lf 1812127763) (lf 1812127763)) (node (lf 11216124835161333678096) (lf 125358016593996) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6107619411) (lf 134702926594110) (lf 6107619411) (lf 6107619411)) (lf 3178765)) (node (node (lf 50029859659795) (lf 1116987273641639980) (lf 50029859659795) (lf 50029859659795)) (node (lf 106115288719541) (lf 9150666047623862812768) (lf 106115288719541) (lf 106115288719541)) (node (lf 15034212558) (lf 7969759128750899150860) (lf 15034212558) (lf 15034212558)) (lf 3293521))) (node (node (node (lf 1335429) (lf 123158725189728) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 1080963973643943990) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235342531) (lf 1130500273559961622) (lf 15235342531) (lf 15235342531)) (node (lf 58830449360938) (lf 972885284000301124) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 112710479093893) (lf 774702704563159064) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055082509) (lf 9150593972437638709312) (lf 26941055082509) (lf 26941055082509)) (node (lf 927853687049044106) (lf 1103503965503078436) (lf 927853687049044106) (lf 927853687049044106)) (lf 7986798679)) (node (node (lf 10537345157) (lf 864776896402423836) (lf 10537345157) (lf 10537345157)) (node (lf 8855301943827497320592) (lf 9150593983432754987092) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 65427317907527) (lf 1130512370872401982) (lf 65427317907527) (lf 65427317907527)) (lf 3326231)) (node (node (lf 17594132414476) (lf 136350985551916) (lf 17594132414476) (lf 17594132414476)) (node (lf 136902151184537) (lf 16107044970) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101313240) (lf 828752501456273430) (lf 15101313240) (lf 15101313240)) (lf 83571944112152))) (node (node (node (lf 4630585349) (lf 9060434006) (lf 4630585349) (lf 4630585349)) (node (lf 10847144912193109417990) (lf 131953610063926) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 112713432342661) (lf 1130496975293464602) (lf 112713432342661) (lf 112713432342661)) (node (lf 110620845065368920025317422) (lf 8191327250706466537534) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 81605370723245044590002182) (lf 8855301930079440338968) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 13691846732) (lf 1433647) (lf 1433647)) (node (lf 112713499443340) (lf 134701315129382) (lf 112713499443340) (lf 112713499443340)) (lf 16711884985)) (node (node (lf 1237015) (lf 1116978477548781596) (lf 1237015) (lf 1237015)) (node (lf 12550824099) (lf 123152416637014) (lf 12550824099) (lf 12550824099)) (node (lf 12691900407449987498008) (lf 1130534361910591562) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3260711)) (node (node (lf 10671579287) (lf 954862082821095476) (lf 10671579287) (lf 10671579287)) (node (lf 1126004372998013082) (lf 1103478674856214536) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876069) (lf 1071957876719599642) (lf 1876069) (lf 1876069)) (lf 94567328825388))) (node (node (node (lf 581639) (lf 737291) (lf 581639) (lf 581639)) (node (lf 1368201) (lf 12482953274) (lf 1368201) (lf 1368201)) (node (lf 12027736550504384708614) (lf 137999849668640) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16175177905)) (node (node (lf 1187857) (lf 954846691000483864) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 1035953272043389028) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 1130522265135022122) (lf 14966972619) (lf 14966972619)) (lf 3162371)) (node (node (lf 18143619768329) (lf 9150449846254446313516) (lf 18143619768329) (lf 18143619768329)) (node (lf 65425170161687) (lf 15033172058) (lf 65425170161687) (lf 65425170161687)) (node (lf 52232909905995) (lf 855785093397463048) (lf 52232909905995) (lf 52232909905995)) (lf 3277119)) (node (node (lf 87046200935750735069642768) (lf 123157382692916) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105015911309487) (lf 1130525561388253192) (lf 105015911309487) (lf 105015911309487)) (node (lf 16040911047) (lf 972878685588357156) (lf 16040911047) (lf 16040911047)) (lf 1116991672695062580)))) (node (node (node (node (lf 548869) (lf 1116994971498381370) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 1026930678417883190) (lf 1351717) (lf 1351717)) (node (lf 140750441873584) (lf 1103503963892465676) (lf 140750441873584) (lf 140750441873584)) (node (lf 16712081609) (lf 855785096081817648) (lf 16712081609) (lf 16712081609))) (node (node (lf 1155211) (lf 131948912394251) (lf 1155211) (lf 1155211)) (node (lf 102816082665643) (lf 9150503900445091135552) (lf 102816082665643) (lf 102816082665643)) (node (lf 972888033719779464) (lf 1130496975964553252) (lf 972888033719779464) (lf 972888033719779464)) (lf 1859795)) (node (node (lf 1466515) (lf 136349643374616) (lf 1466515) (lf 1466515)) (node (lf 12953460911) (lf 9150666036628746534988) (lf 12953460911) (lf 12953460911)) (node (lf 1744981) (lf 138001998348358) (lf 1744981) (lf 1744981)) (lf 3293453)) (node (node (lf 85232590831888008332066826) (lf 1116987273641672748) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115288719513) (lf 1117018059967381604) (lf 106115288719513) (lf 106115288719513)) (node (lf 123160269275294) (lf 909828289194442764) (lf 123160269275294) (lf 123160269275294)) (lf 3277151))) (node (node (node (lf 1335431) (lf 136352864600075) (lf 1335431) (lf 1335431)) (node (lf 15369347237) (lf 1008906379203444790) (lf 15369347237) (lf 15369347237)) (node (lf 1613893) (lf 1130512368188047382) (lf 1613893) (lf 1613893)) (node (lf 15906676941) (lf 999907981276201030) (lf 15906676941) (lf 15906676941))) (node (node (lf 7526974222789667537028) (lf 7822230218754297856024) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26391299260428) (lf 125357211287616) (lf 26391299260428) (lf 26391299260428)) (node (lf 1679437) (lf 1130496976098770982) (lf 1679437) (lf 1679437)) (lf 16712130743)) (node (node (lf 14295441541) (lf 13423050780) (lf 14295441541) (lf 14295441541)) (node (lf 3557187619) (lf 9150621005030519259220) (lf 3557187619) (lf 3557187619)) (node (lf 1777753) (lf 1130525565012131902) (lf 1777753) (lf 1777753)) (lf 3178785)) (node (node (lf 10537353356) (lf 9150404814656219037748) (lf 10537353356) (lf 10537353356)) (node (lf 34638576115739) (lf 1130480481410842632) (lf 34638576115739) (lf 34638576115739)) (node (lf 1859683) (lf 891813891356016662) (lf 1859683) (lf 1859683)) (lf 83572212711448))) (node (node (node (lf 9463472261) (lf 126452897726550) (lf 9463472261) (lf 9463472261)) (node (lf 15503646887) (lf 864793390150582330) (lf 15503646887) (lf 15503646887)) (node (lf 117111747289221) (lf 1130507970409906202) (lf 117111747289221) (lf 117111747289221)) (node (lf 131957436235982) (lf 8781650089261079969866) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1433745) (lf 954873082366558232) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 1080980472224153684) (lf 7449485359) (lf 7449485359)) (node (lf 1695823) (lf 1103503965637296166) (lf 1695823) (lf 1695823)) (lf 2056429)) (node (node (lf 84022336846697872777953286) (lf 9150395803058917769260) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 434226) (lf 125351439925334) (lf 434226) (lf 434226)) (node (lf 136903762026697) (lf 1130534363252768862) (lf 136903762026697) (lf 136903762026697)) (lf 3195179)) (node (node (lf 14966579351) (lf 116560312827956) (lf 14966579351) (lf 14966579351)) (node (lf 35738356244527) (lf 1103486371437723656) (lf 35738356244527) (lf 35738356244527)) (node (lf 6778552356) (lf 104465953177632) (lf 6778552356) (lf 6778552356)) (lf 1035922481624170540))) (node (node (node (lf 1630343) (lf 15033171975) (lf 1630343) (lf 1630343)) (node (lf 12416491657) (lf 1080966172667232314) (lf 12416491657) (lf 12416491657)) (node (lf 127007083520195) (lf 138000520839200) (lf 127007083520195) (lf 127007083520195)) (lf 974899)) (node (node (lf 5435957261) (lf 1008889885857857560) (lf 5435957261) (lf 5435957261)) (node (lf 16040583343) (lf 136352864600170) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 138001058758704) (lf 16040845519) (lf 16040845519)) (lf 3227907)) (node (node (lf 48380659310614) (lf 1008916279237279788) (lf 48380659310614) (lf 48380659310614)) (node (lf 531454995955236886) (lf 15435874394) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 51683154083914) (lf 1071957875511640072) (lf 51683154083914) (lf 51683154083914)) (lf 3162439)) (node (node (lf 2617548835) (lf 1116991671688314932) (lf 2617548835) (lf 2617548835)) (node (lf 864796144299262110) (lf 1130488178260787212) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 135805726941383) (lf 855785095410728998) (lf 135805726941383) (lf 135805726941383)) (lf 864791188308672523)))) (node (node (node (node (lf 548875) (lf 105559156588551) (lf 548875) (lf 548875)) (node (lf 10773132750418740527108) (lf 918834385313693750) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5033746499) (lf 134700240994326) (lf 5033746499) (lf 5033746499)) (node (lf 1117024664420122824) (lf 8191327243009885143088) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1155085) (lf 16643981319) (lf 1155085) (lf 1155085)) (node (lf 783720904639398026) (lf 9150539929242110165056) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 58829979639883) (lf 138001058660388) (lf 58829979639883) (lf 58829979639883)) (lf 2040053)) (node (node (lf 14161207443) (lf 9150395794262824747036) (lf 14161207443) (lf 14161207443)) (node (lf 11879686289) (lf 1080980466318360660) (lf 11879686289) (lf 11879686289)) (node (lf 14564368595) (lf 16845832272) (lf 14564368595) (lf 14564368595)) (lf 3244303)) (node (node (lf 102814874558611) (lf 123156845821996) (lf 102814874558611) (lf 102814874558611)) (node (lf 136901614297241) (lf 136354743648356) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332690018337) (lf 1071957875780075532) (lf 53332690018337) (lf 53332690018337)) (lf 3244399))) (node (node (node (lf 1597579) (lf 1117004867103031372) (lf 1597579) (lf 1597579)) (node (lf 125906229502117) (lf 8855464076158700388406) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953868503918561476612) (lf 1103503964563554326) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1957999) (lf 118759604551760) (lf 1957999) (lf 1957999))) (node (node (lf 139275) (lf 98966247473176) (lf 139275) (lf 139275)) (node (lf 97318390243469) (lf 1116998268758081600) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 138001058676774) (lf 44535388872717) (lf 44535388872717)) (lf 8121139288)) (node (node (lf 14295670941) (lf 1026906483659063324) (lf 14295670941) (lf 14295670941)) (node (lf 92484965266054652776169490) (lf 9150666041026793046100) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 66526963769431) (lf 1130525565414785092) (lf 66526963769431) (lf 66526963769431)) (lf 3326241)) (node (node (lf 4228128799) (lf 837768493851426868) (lf 4228128799) (lf 4228128799)) (node (lf 34088820293658) (lf 134699301470216) (lf 34088820293658) (lf 34088820293658)) (node (lf 7181492323) (lf 8191210135125922136086) (lf 7181492323) (lf 7181492323)) (lf 10201686040))) (node (node (node (lf 11074117765) (lf 704523) (lf 11074117765) (lf 11074117765)) (node (lf 12416508069) (lf 13423296570) (lf 12416508069) (lf 12416508069)) (node (lf 7822338331541218279556) (lf 137999044706330) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1080995317645164718)) (node (node (lf 1695883) (lf 1035937875659374616) (lf 1695883) (lf 1695883)) (node (lf 4228243495) (lf 125357748158550) (lf 4228243495) (lf 4228243495)) (node (lf 7449747535) (lf 1130500274902138922) (lf 7449747535) (lf 7449747535)) (lf 140754267570412)) (node (node (lf 100615582834835) (lf 8264961094718503436332) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416622757) (lf 15435874390) (lf 12416622757) (lf 12416622757)) (node (lf 123709622395033) (lf 828744803935240200) (lf 123709622395033) (lf 123709622395033)) (lf 3211569)) (node (node (lf 53330676293663) (lf 12080300084) (lf 53330676293663) (lf 53330676293663)) (node (lf 11732417495893935505438) (lf 1130512367248523272) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 61029808365639) (lf 122058139484192) (lf 61029808365639) (lf 61029808365639)) (lf 11543085063))) (node (node (node (lf 1188959098322862084) (lf 1080989262411497483) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1515697) (lf 125356808634426) (lf 1515697) (lf 1515697)) (node (lf 1035937878814244998) (lf 138001997414432) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 64877763379250)) (node (node (lf 3288604689) (lf 10201251864) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446959) (lf 16644636792) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192721) (lf 1130512369932877872) (lf 62128917192721) (lf 62128917192721)) (lf 3318163)) (node (node (lf 101715094462601) (lf 112161729380396) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015642742935) (lf 1117024657037197402) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690034775) (lf 6272568601973985820684) (lf 53332690034775) (lf 53332690034775)) (lf 3293511)) (node (node (lf 3422871587) (lf 7084387493895012302902) (lf 3422871587) (lf 3422871587)) (node (lf 35738356162593) (lf 1130493675819008012) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023753) (lf 101166210482214) (lf 15504023753) (lf 15504023753)) (lf 100064886997046)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12885426187) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185315) (lf 954863183674900534) (lf 11611185315) (lf 11611185315)) (node (lf 14161584323) (lf 1103473178237517846) (lf 14161584323) (lf 14161584323)) (node (lf 58830516477995) (lf 999903583229689918) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 81000834017446539126980612) (lf 9150287705672744402968) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 1008911876090445888) (lf 1417261) (lf 1417261)) (node (lf 99740291233317385855918090) (lf 1130512369127571492) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2023543)) (node (node (lf 14295441555) (lf 100066027552796) (lf 14295441555) (lf 14295441555)) (node (lf 132503030833297) (lf 14227816532) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775721031) (lf 138003608961118) (lf 52232775721031) (lf 52232775721031)) (lf 3162391)) (node (node (lf 837756402512576650) (lf 1116987273641803820) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12416622745) (lf 9150666050922397696102) (lf 12416622745) (lf 12416622745)) (node (lf 53332622901280) (lf 101165136347158) (lf 53332622901280) (lf 53332622901280)) (lf 3187075))) (node (node (node (lf 7158066364012550996100) (lf 116554273030155) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 126456051843126) (lf 1368103) (lf 1368103)) (node (lf 125907840311491) (lf 137999044313114) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129856897103) (lf 1071978769453793374) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 647175) (lf 9150422813661565763608) (lf 647175) (lf 647175)) (node (lf 1062946280693907620) (lf 136352327729216) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 112713566560397) (lf 1130511269750145062) (lf 112713566560397) (lf 112713566560397)) (lf 17249018103)) (node (node (lf 954862087519273106) (lf 123155772080156) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12148170899) (lf 7114276950) (lf 12148170899) (lf 12148170899)) (node (lf 53332287332377) (lf 1130525565549002822) (lf 53332287332377) (lf 53332287332377)) (lf 3309861)) (node (node (lf 6375596059) (lf 109963243077684) (lf 6375596059) (lf 6375596059)) (node (lf 105015911211163) (lf 1103473177297993736) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789603) (lf 828755800259641370) (lf 15369789603) (lf 15369789603)) (lf 1116978478823964700))) (node (node (node (lf 13221798021) (lf 9329000538) (lf 13221798021) (lf 13221798021)) (node (lf 11879637129) (lf 102260621885498) (lf 11879637129) (lf 11879637129)) (node (lf 1630279) (lf 1130534358689366042) (lf 1630279) (lf 1630279)) (lf 7584202832)) (node (node (lf 1433759) (lf 13423018008) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 1638486) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 1130511270018580522) (lf 6375989319) (lf 6375989319)) (lf 17248952545)) (node (node (lf 819738705199775878) (lf 7084387488397454164012) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 34638307680279) (lf 16107044950) (lf 34638307680279) (lf 34638307680279)) (node (lf 1117015867454554264) (lf 6493992579054663139336) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3326257)) (node (node (lf 35736342700049) (lf 1116991671688183860) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115691405487) (lf 137997836746760) (lf 106115691405487) (lf 106115691405487)) (node (lf 61029808136231) (lf 999903577189629984) (lf 61029808136231) (lf 61029808136231)) (lf 98962086723595))) (node (node (node (lf 13490004101) (lf 15301927012) (lf 13490004101) (lf 13490004101)) (node (lf 1400875) (lf 1080966172667363386) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 16844980256) (lf 13490512069) (lf 13490512069)) (lf 2007219)) (node (node (lf 11879456909) (lf 9150593950447406153752) (lf 11879456909) (lf 11879456909)) (node (lf 11215908654132681342992) (lf 1117004865827717196) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396716473473078771728) (lf 1103500667773452336) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3227913)) (node (node (lf 972878684850667656) (lf 9150539918246993887276) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9076653869361651925142) (lf 125359358771296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 105784551419033653416149022) (lf 7969732107153134878732) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3178833)) (node (node (lf 11208532131) (lf 9150422830154240180278) (lf 11208532131) (lf 11208532131)) (node (lf 4362469408) (lf 1103478675124649996) (lf 4362469408) (lf 4362469408)) (node (lf 1974503) (lf 8781505954281794551846) (lf 1974503) (lf 1974503)) (lf 12214255627))))) (node (node (node (node (node (lf 90117) (lf 1035930177937129530) (lf 90117) (lf 90117)) (node (lf 12013887651) (lf 105565330604086) (lf 12013887651) (lf 12013887651)) (node (lf 1153027620231119024) (lf 1130512367516958732) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16711983305) (lf 8781505956480817807402) (lf 16711983305) (lf 16711983305))) (node (node (lf 221195) (lf 15435874315) (lf 221195) (lf 221195)) (node (lf 90068884478223274941366282) (lf 136351925076026) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14564270277) (lf 138004682096672) (lf 14564270277) (lf 14564270277)) (lf 2056419)) (node (node (lf 3422740499) (lf 10201415704) (lf 3422740499) (lf 3422740499)) (node (lf 11216124835161333661712) (lf 9150621000632472748108) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14295916739) (lf 138001461477438) (lf 14295916739) (lf 14295916739)) (lf 3195149)) (node (node (lf 50031738740763) (lf 11543429164) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416639157) (lf 131956428636256) (lf 12416639157) (lf 12416639157)) (node (lf 123160269275294) (lf 8191120057635816423436) (lf 123160269275294) (lf 123160269275294)) (lf 3342673))) (node (node (node (lf 1597573) (lf 126457260073062) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 12214517814) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161633475) (lf 134702523662358) (lf 14161633475) (lf 14161633475)) (node (lf 16175177957) (lf 999906881764573252) (lf 16175177957) (lf 16175177957))) (node (node (lf 112711552835717) (lf 9150359763266782461976) (lf 112711552835717) (lf 112711552835717)) (node (lf 26391299309604) (lf 123158187999296) (lf 26391299309604) (lf 26391299309604)) (node (lf 113263389532298) (lf 1130525563267301412) (lf 113263389532298) (lf 113263389532298)) (lf 7986798647)) (node (node (lf 12147990681) (lf 9150449837458353291292) (lf 12147990681) (lf 12147990681)) (node (lf 1466419) (lf 123159530176596) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 1130514569895690302) (lf 52232641372183) (lf 52232641372183)) (lf 3162395)) (node (node (lf 1946370060) (lf 900819993112264756) (lf 1946370060) (lf 1946370060)) (node (lf 16711622809) (lf 16643981418) (lf 16711622809) (lf 16711622809)) (node (lf 140752589668568) (lf 828753600967917590) (lf 140752589668568) (lf 140752589668568)) (lf 83568923705355))) (node (node (node (lf 2483134469) (lf 6040502283) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 136351656640566) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377215173) (lf 1130500273828397082) (lf 125908377215173) (lf 125908377215173)) (node (lf 13503521126143666798638) (lf 8781623061066245931070) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1187979) (lf 9150449835259330035736) (lf 1187979) (lf 1187979)) (node (lf 3288719403) (lf 116561655021652) (lf 3288719403) (lf 3288719403)) (node (lf 129756131049612) (lf 137999850012710) (lf 129756131049612) (lf 129756131049612)) (lf 9445854497302812229816)) (node (node (lf 47832447000599) (lf 10469851164) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550824083) (lf 1080987063388209238) (lf 12550824083) (lf 12550824083)) (node (lf 123709622493385) (lf 138003608223824) (lf 123709622493385) (lf 123709622493385)) (lf 3309863)) (node (node (lf 12819095707) (lf 8265096207105371308084) (lf 12819095707) (lf 12819095707)) (node (lf 1126002723126591642) (lf 1130500272620437512) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6778798148) (lf 8191327230915257237530) (lf 6778798148) (lf 6778798148)) (lf 94567328858156))) (node (node (node (lf 1122439) (lf 1138778) (lf 1122439) (lf 1122439)) (node (lf 12416589989) (lf 1008908577555562554) (lf 12416589989) (lf 12416589989)) (node (lf 12027736550504854511622) (lf 134701583253536) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1153054011731837104)) (node (node (lf 1140957193) (lf 8855392002071987912728) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 15302459492) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 1130525563669954602) (lf 16040714443) (lf 16040714443)) (lf 3187075)) (node (node (lf 48930482233367) (lf 105564659515436) (lf 48930482233367) (lf 48930482233367)) (node (lf 65424633159703) (lf 15301640282) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909905947) (lf 891813890416492552) (lf 52232909905947) (lf 52232909905947)) (lf 3350935)) (node (node (lf 87046201075363972919820304) (lf 9150611980239078457396) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 105015911309471) (lf 1103512759717183496) (lf 105015911309471) (lf 105015911309471)) (node (lf 16040911015) (lf 8781505953182282924068) (lf 16040911015) (lf 16040911015)) (lf 12080021511)))) (node (node (node (node (lf 286727) (lf 12482723851) (lf 286727) (lf 286727)) (node (lf 29140078338053) (lf 1035937877672640566) (lf 29140078338053) (lf 29140078338053)) (node (lf 1597507) (lf 1130525561656688652) (lf 1597507) (lf 1597507)) (node (lf 2040049) (lf 972878686393663536) (lf 2040049) (lf 2040049))) (node (node (lf 1269899) (lf 136348502524010) (lf 1269899) (lf 1269899)) (node (lf 102815948431523) (lf 112163071557696) (lf 102815948431523) (lf 102815948431523)) (node (lf 1663051) (lf 1103478676735262756) (lf 1663051) (lf 1663051)) (lf 1859763)) (node (node (lf 1728659) (lf 9150359765465805717532) (lf 1728659) (lf 1728659)) (node (lf 16174686383) (lf 136353133035596) (lf 16174686383) (lf 16174686383)) (node (lf 48384216547396) (lf 134703731900490) (lf 48384216547396) (lf 48384216547396)) (lf 3326221)) (node (node (lf 85232590957989897477251082) (lf 11543461932) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 136902151184567) (lf 15301689444) (lf 136902151184567) (lf 136902151184567)) (node (lf 14966964382) (lf 101164465651724) (lf 14966964382) (lf 14966964382)) (lf 3318163))) (node (node (node (lf 1597575) (lf 1638535) (lf 1597575) (lf 1597575)) (node (lf 12148056197) (lf 8855446061760190873654) (lf 12148056197) (lf 12148056197)) (node (lf 55530505150531) (lf 1130514567211335702) (lf 55530505150531) (lf 55530505150531)) (node (lf 15906676909) (lf 1071965575314260038) (lf 15906676909) (lf 15906676909))) (node (node (lf 7527046280383705464964) (lf 810731501582188568) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 1035933474525855808) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921925) (lf 1103478676869480486) (lf 44535388921925) (lf 44535388921925)) (lf 16577781943)) (node (node (lf 14295670937) (lf 8412670146501176623132) (lf 14295670937) (lf 14295670937)) (node (lf 3557187603) (lf 126458065109076) (lf 3557187603) (lf 3557187603)) (node (lf 53332287348821) (lf 1130534361105285182) (lf 53332287348821) (lf 53332287348821)) (lf 3211553)) (node (node (lf 1302559) (lf 100067638165556) (lf 1302559) (lf 1302559)) (node (lf 34638576050203) (lf 1103464381204840456) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913040483) (lf 972878684648833046) (lf 6913040483) (lf 6913040483)) (lf 1116976279532273688))) (node (node (node (lf 1122437) (lf 7114244107) (lf 1122437) (lf 1122437)) (node (lf 127005875298467) (lf 105565599039546) (lf 127005875298467) (lf 127005875298467)) (node (lf 125907840311429) (lf 1130511268944838682) (lf 125907840311429) (lf 125907840311429)) (node (lf 131957436235950) (lf 8781650096957661364312) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1695889) (lf 109961364029464) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 1117009269243183188) (lf 3154468903) (lf 3154468903)) (node (lf 5436465227) (lf 1130525563401519142) (lf 5436465227) (lf 5436465227)) (lf 2105589)) (node (node (lf 84023517438318590189256710) (lf 98967589650476) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557179428) (lf 1117018059967332438) (lf 3557179428) (lf 3557179428)) (node (lf 119311307448473) (lf 6051162634893771505672) (lf 119311307448473) (lf 119311307448473)) (lf 3244331)) (node (node (lf 14966841503) (lf 1026919677798563892) (lf 14966841503) (lf 14966841503)) (node (lf 35738356211759) (lf 1130507969201946632) (lf 35738356211759) (lf 35738356211759)) (node (lf 15369543845) (lf 108863999754272) (lf 15369543845) (lf 15369543845)) (lf 94565113888779))) (node (node (node (lf 1122313) (lf 15033171979) (lf 1122313) (lf 1122313)) (node (lf 1515685) (lf 12482986042) (lf 1515685) (lf 1515685)) (node (lf 127007486189767) (lf 16443179040) (lf 127007486189767) (lf 127007486189767)) (lf 811091)) (node (node (lf 2214731785) (lf 83569997955096) (lf 2214731785) (lf 2214731785)) (node (lf 8781505959783715651750) (lf 1638506) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978770998051014) (lf 1130507971886301232) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3252619)) (node (node (lf 10268893321) (lf 1035937877001551916) (lf 10268893321) (lf 10268893321)) (node (lf 105015777091751) (lf 131948912394330) (lf 105015777091751) (lf 105015777091751)) (node (lf 51683154083866) (lf 8781505937789120135176) (lf 51683154083866) (lf 51683154083866)) (lf 3211591)) (node (node (lf 2885984291) (lf 12080463924) (lf 2885984291) (lf 2885984291)) (node (lf 864796144030826654) (lf 134699569905676) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 131407143297191) (lf 882806693175001126) (lf 131407143297191) (lf 131407143297191)) (lf 109963377696822)))) (node (node (node (node (lf 286739) (lf 1008911876090232843) (lf 286739) (lf 286739)) (node (lf 10773348927599370608674) (lf 112162400469046) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 6644359235) (lf 137998775877654) (lf 6644359235) (lf 6644359235)) (node (lf 61030076801099) (lf 8781650074967428808752) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 42334217805837) (lf 16644104312) (lf 42334217805837) (lf 42334217805837)) (node (lf 837765199746654346) (lf 116561118134336) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 58829979607107) (lf 1103486373316771876) (lf 58829979607107) (lf 58829979607107)) (lf 2007269)) (node (node (lf 12013756563) (lf 98966515908636) (lf 12013756563) (lf 12013756563)) (node (lf 16174686381) (lf 1117009263874195540) (lf 16174686381) (lf 16174686381)) (node (lf 14295916741) (lf 134704671424600) (lf 14295916741) (lf 14295916741)) (lf 3260687)) (node (node (lf 711654513434574986) (lf 9150611975841031946284) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953526453) (lf 1080990361923174502) (lf 12953526453) (lf 12953526453)) (node (lf 53332689952801) (lf 8191327223218675843084) (lf 53332689952801) (lf 53332689952801)) (lf 3285391))) (node (node (node (lf 1335443) (lf 13690830859) (lf 1335443) (lf 1335443)) (node (lf 125905692565637) (lf 9150611981338590085174) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713432342723) (lf 1130525562327777302) (lf 112713432342723) (lf 112713432342723)) (node (lf 62129856929895) (lf 130854232637520) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 253969) (lf 819738700836945944) (lf 253969) (lf 253969)) (node (lf 130304007577741) (lf 12885770304) (lf 130304007577741) (lf 130304007577741)) (node (lf 43985633099844) (lf 1103486373450989606) (lf 43985633099844) (lf 43985633099844)) (lf 991350)) (node (node (lf 14295670917) (lf 85769021243420) (lf 14295670917) (lf 14295670917)) (node (lf 12282405043) (lf 131955623329876) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348761) (lf 1130534361507938372) (lf 53332287348761) (lf 53332287348761)) (lf 3178789)) (node (node (lf 6375612447) (lf 9150422829054728552500) (lf 6375612447) (lf 6375612447)) (node (lf 32438948806682) (lf 137997836353544) (lf 32438948806682) (lf 32438948806682)) (node (lf 6913024035) (lf 8191327228716233981974) (lf 6913024035) (lf 6913024035)) (lf 774704907143184412))) (node (node (node (lf 13221601413) (lf 1138774) (lf 13221601413) (lf 13221601413)) (node (lf 11208532105) (lf 918836584605384762) (lf 11208532105) (lf 11208532105)) (node (lf 8412670170696942895236) (lf 1130522264061280282) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 131407076245678)) (node (node (lf 1302663) (lf 109961364193304) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 13422641238) (lf 7449468967) (lf 7449468967)) (node (lf 5302214727) (lf 134702523826218) (lf 5302214727) (lf 5302214727)) (lf 17249018097)) (node (node (lf 100615985504407) (lf 819749697295401004) (lf 100615985504407) (lf 100615985504407)) (node (lf 1098979476296319140) (lf 136347495776342) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 136904298930329) (lf 8191029983444245594120) (lf 136904298930329) (lf 136904298930329)) (lf 3244337)) (node (node (lf 35736342732825) (lf 1008905279020679220) (lf 35736342732825) (lf 35736342732825)) (node (lf 11732417495893667069982) (lf 1103492968507588616) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 61029808365607) (lf 130854232637472) (lf 61029808365607) (lf 61029808365607)) (lf 11543085067))) (node (node (node (lf 1188963496369373188) (lf 1117018060974129252) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1450121) (lf 1035930175990972474) (lf 1450121) (lf 1450121)) (node (lf 1035941177416278150) (lf 134703730999328) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 2023669)) (node (node (lf 5436088337) (lf 83569997987864) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446957) (lf 112156226535500) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396644407632502292496) (lf 1130514568956166192) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3350935)) (node (node (lf 119309428007063) (lf 954857684774584364) (lf 119309428007063) (lf 119309428007063)) (node (lf 135802505322647) (lf 16107044954) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690001999) (lf 6493929530858903093260) (lf 53332690001999) (lf 53332690001999)) (lf 3342663)) (node (node (lf 6644097059) (lf 837769592289312822) (lf 6644097059) (lf 6644097059)) (node (lf 4362584112) (lf 1103473177566429196) (lf 4362584112) (lf 4362584112)) (node (lf 1892581) (lf 972878685722574886) (lf 1892581) (lf 1892581)) (lf 1035927978913873974)))) (node (node (node (node (lf 1106053) (lf 12886040640) (lf 1106053) (lf 1106053)) (node (lf 12148056227) (lf 116560447045686) (lf 12148056227) (lf 12148056227)) (node (lf 15235326147) (lf 1130494776001740822) (lf 15235326147) (lf 15235326147)) (node (lf 60480320979018) (lf 1071961177267748926) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 81000834017453136398098442) (lf 85772107743256) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055131685) (lf 105560230543424) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291233317385788735498) (lf 1130514568150859812) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 8121147495)) (node (node (lf 12147990675) (lf 7527109337371195686940) (lf 12147990675) (lf 12147990675)) (node (lf 12953460881) (lf 8412724220483030745172) (lf 12953460881) (lf 12953460881)) (node (lf 52232775720983) (lf 134706147819630) (lf 52232775720983) (lf 52232775720983)) (lf 3227927)) (node (node (lf 1286173) (lf 11543593004) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 131956831289446) (lf 16711622837) (lf 16711622837)) (node (lf 53332220182560) (lf 999881586956828694) (lf 53332220182560) (lf 53332220182560)) (lf 3219847))) (node (node (node (lf 1089541) (lf 116555346771979) (lf 1089541) (lf 1089541)) (node (lf 10846928735012479320070) (lf 1116992771199942710) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125908377182403) (lf 1130493676758532122) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129856897071) (lf 8781532989073698357310) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 385055) (lf 102264782405656) (lf 385055) (lf 385055)) (node (lf 1062946280693907596) (lf 1035940077903855692) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130305886871693) (lf 1130512369261789222) (lf 130305886871693) (lf 130305886871693)) (lf 16712130777)) (node (node (lf 954862087250788484) (lf 9150611967044938924060) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12550856883) (lf 136347495645270) (lf 12550856883) (lf 12550856883)) (node (lf 66526426865689) (lf 1130534361642156102) (lf 66526426865689) (lf 66526426865689)) (lf 3162407)) (node (node (lf 4228112407) (lf 109963243241524) (lf 4228112407) (lf 4228112407)) (node (lf 102816351084699) (lf 1130494775062216712) (lf 102816351084699) (lf 102816351084699)) (node (lf 15504007363) (lf 101165405175834) (lf 15504007363) (lf 15504007363)) (lf 10469212171))) (node (node (node (lf 73735) (lf 131950724382810) (lf 73735) (lf 73735)) (node (lf 1450151) (lf 1008908577555529786) (lf 1450151) (lf 1450151)) (node (lf 56630687883331) (lf 134701180551200) (lf 56630687883331) (lf 56630687883331)) (lf 7584202800)) (node (node (lf 1695903) (lf 112160387203096) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 1638490) (lf 12819243183) (lf 12819243183)) (node (lf 7449731143) (lf 1130512369530224682) (lf 7449731143) (lf 7449731143)) (lf 17248952513)) (node (node (lf 819742003801809030) (lf 837764094731173932) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 30239992635415) (lf 16643981398) (lf 30239992635415) (lf 30239992635415)) (node (lf 1117012018828214424) (lf 828752500516749320) (lf 1117012018828214424) (lf 1117012018828214424)) (lf 3277107)) (node (node (lf 53328528744465) (lf 12080332852) (lf 53328528744465) (lf 53328528744465)) (node (lf 106115691405471) (lf 1103500665089097736) (lf 106115691405471) (lf 106115691405471)) (node (lf 531485236082262086) (lf 828753601907441700) (lf 531485236082262086) (lf 531485236082262086)) (lf 1026919677798285323))) (node (node (node (lf 13490069641) (lf 15301640203) (lf 13490069641) (lf 13490069641)) (node (lf 58826892337187) (lf 1116994970223198266) (lf 58826892337187) (lf 58826892337187)) (node (lf 110514274869385) (lf 134704670638112) (lf 110514274869385) (lf 110514274869385)) (lf 2056439)) (node (node (lf 11879456905) (lf 123155503644696) (lf 11879456905) (lf 11879456905)) (node (lf 11216124835161333678124) (lf 13690945612) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1728595) (lf 1130522265537675312) (lf 1728595) (lf 1728595)) (lf 3260681)) (node (node (lf 1269787) (lf 116559775957036) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 126458870415456) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12913153249393756454942) (lf 828753600296828940) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3211601)) (node (node (lf 11476967587) (lf 102266795671606) (lf 11476967587) (lf 11476967587)) (node (lf 106115691389105) (lf 1130500272888872972) (lf 106115691389105) (lf 106115691389105)) (node (lf 2040039) (lf 7969786166841337839658) (lf 2040039) (lf 2040039)) (lf 12214951990))))) (node (node (node (node (node (lf 155653) (lf 102261695397895) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 109963377295414) (lf 15235113123) (lf 15235113123)) (node (lf 140750441922744) (lf 1130514566540247052) (lf 140750441922744) (lf 140750441922744)) (node (lf 2040037) (lf 8191327239711350259754) (lf 2040037) (lf 2040037))) (node (node (lf 352267) (lf 15436177510) (lf 352267) (lf 352267)) (node (lf 90068884532267570048622602) (lf 13423345728) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13490495625) (lf 1103473179177041956) (lf 13490495625) (lf 13490495625)) (lf 2056403)) (node (node (lf 1237139) (lf 9150666008041444212760) (lf 1237139) (lf 1237139)) (node (lf 11879702701) (lf 126457528238156) (lf 11879702701) (lf 11879702701)) (node (lf 14295916691) (lf 134703329247300) (lf 14295916691) (lf 14295916691)) (lf 3244301)) (node (node (lf 50031738707987) (lf 1008900880974168108) (lf 50031738707987) (lf 50031738707987)) (node (lf 136901614297269) (lf 136354475212896) (lf 136901614297269) (lf 136901614297269)) (node (lf 15034212510) (lf 7969786150348663422988) (lf 15034212510) (lf 15034212510)) (lf 3178841))) (node (node (node (lf 1138823) (lf 13422641163) (lf 1138823) (lf 1138823)) (node (lf 12148121765) (lf 1080963973643976758) (lf 12148121765) (lf 12148121765)) (node (lf 15235375299) (lf 138001058545686) (lf 15235375299) (lf 15235375299)) (node (lf 16175177933) (lf 1071964475802632260) (lf 16175177933) (lf 16175177933))) (node (node (lf 112711552966797) (lf 94568200896536) (lf 112711552966797) (lf 112711552966797)) (node (lf 26391299309580) (lf 8486529200181396406336) (lf 26391299309580) (lf 26391299309580)) (node (lf 112163810721930) (lf 1103512761596231716) (lf 112163810721930) (lf 112163810721930)) (lf 7986667575)) (node (node (lf 14295474329) (lf 105563585773596) (lf 14295474329) (lf 14295474329)) (node (lf 3691421747) (lf 125358553464916) (lf 3691421747) (lf 3691421747)) (node (lf 65426780905495) (lf 138001460625470) (lf 65426780905495) (lf 65426780905495)) (lf 3195163)) (node (node (lf 2147721228) (lf 8264961099116549947444) (lf 2147721228) (lf 2147721228)) (node (lf 9150449853405433594008) (lf 136355548954736) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 17181712606) (lf 6494019608349008805910) (lf 17181712606) (lf 17181712606)) (lf 83571944275992))) (node (node (node (lf 4630618117) (lf 123154362794070) (lf 4630618117) (lf 4630618117)) (node (lf 12282290339) (lf 900825491073138746) (lf 12282290339) (lf 12282290339)) (node (lf 117111478853765) (lf 134702523695130) (lf 117111478853765) (lf 117111478853765)) (node (lf 13503521126143398363182) (lf 8781650082664010203198) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1187975) (lf 105563317338136) (lf 1187975) (lf 1187975)) (node (lf 3288719399) (lf 1008922878186094676) (lf 3288719399) (lf 3288719399)) (node (lf 1062962225558880396) (lf 1103500667102363686) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2056379)) (node (node (lf 47832446984211) (lf 131951865233436) (lf 47832446984211) (lf 47832446984211)) (node (lf 1482805) (lf 1117015860944044118) (lf 1482805) (lf 1482805)) (node (lf 136904298930389) (lf 138004682096720) (lf 136904298930389) (lf 136904298930389)) (lf 3326247)) (node (node (lf 14966579355) (lf 8412670159695316156468) (lf 14966579355) (lf 14966579355)) (node (lf 1564735) (lf 134702523547656) (lf 1564735) (lf 1564735)) (node (lf 6778798116) (lf 101166075904032) (lf 6778798116) (lf 6778798116)) (lf 1008900883591462956))) (node (node (node (lf 1237127) (lf 123152416636939) (lf 1237127) (lf 1237127)) (node (lf 11879620745) (lf 1035930175722438714) (lf 11879620745) (lf 11879620745)) (node (lf 98531217821735768159698950) (lf 138000118136864) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 974947)) (node (node (lf 2214731789) (lf 9150539907251877609496) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 1080990367828803686) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 1130534359763107882) (lf 14966972615) (lf 14966972615)) (lf 3195139)) (node (node (lf 48929945346057) (lf 954873083708735532) (lf 48929945346057) (lf 48929945346057)) (node (lf 531458844581576742) (lf 126450951569498) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 52232909840411) (lf 972878683709308936) (lf 52232909840411) (lf 52232909840411)) (lf 3195205)) (node (node (lf 87046201075363972919787536) (lf 125356405981236) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 864796144299327662) (lf 1130534357481406472) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 16577781959) (lf 828755801064947750) (lf 16577781959) (lf 16577781959)) (lf 12080021515)))) (node (node (node (node (lf 155659) (lf 12483387450) (lf 155659) (lf 155659)) (node (lf 55528894341157) (lf 109963377459254) (lf 55528894341157) (lf 55528894341157)) (node (lf 4765294659) (lf 1130534357749841932) (lf 4765294659) (lf 4765294659)) (node (lf 1974473) (lf 1071957878195994672) (lf 1974473) (lf 1974473))) (node (node (lf 1400971) (lf 136348770959466) (lf 1400971) (lf 1400971)) (node (lf 102816082649251) (lf 954868679890862144) (lf 102816082649251) (lf 102816082649251)) (node (lf 50032947060803) (lf 1130500274499485732) (lf 50032947060803) (lf 50032947060803)) (lf 1728691)) (node (node (lf 10403111059) (lf 8412526031313100505116) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607919) (lf 1008922871206690900) (lf 132504104607919) (lf 132504104607919)) (node (lf 5906276434) (lf 138002266783818) (lf 5906276434) (lf 5906276434)) (lf 3162383)) (node (node (lf 85232590957989897410068490) (lf 1008900881645305900) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416639129) (lf 9150666049822886068324) (lf 12416639129) (lf 12416639129)) (node (lf 1843297) (lf 972878683977744396) (lf 1843297) (lf 1843297)) (lf 3342687))) (node (node (node (lf 1204363) (lf 112159514902604) (lf 1204363) (lf 1204363)) (node (lf 15369412773) (lf 9150593966940080570422) (lf 15369412773) (lf 15369412773)) (node (lf 55531042021443) (lf 134700241387542) (lf 55531042021443) (lf 55531042021443)) (node (lf 15906480301) (lf 111063023091786) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046286980976582794) (lf 8412526029114077249560) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390292621) (lf 8855473088855513284672) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921869) (lf 1130500274633703462) (lf 44535388921869) (lf 44535388921869)) (lf 136356019617974)) (node (node (lf 12147990661) (lf 954848890023739420) (lf 12147990661) (lf 12147990661)) (node (lf 3959873587) (lf 1117009263874359380) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882133) (lf 1130512371275055172) (lf 66526426882133) (lf 66526426882133)) (lf 3244321)) (node (node (lf 2214846491) (lf 7084387492795500675124) (lf 2214846491) (lf 2214846491)) (node (lf 32439015923739) (lf 1130485978969063432) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181475939) (lf 999900282413105174) (lf 7181475939) (lf 7181475939)) (lf 1116976279800709144))) (node (node (node (lf 13221568645) (lf 136348502523990) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 109963645730874) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377182341) (lf 1130512368456482842) (lf 125908377182341) (lf 125908377182341)) (lf 1080995317645164718)) (node (node (lf 1302667) (lf 1008916277895102488) (lf 1302667) (lf 1302667)) (node (lf 4228243499) (lf 14228717652) (lf 4228243499) (lf 4228243499)) (node (lf 5436465223) (lf 1103512761730449446) (lf 5436465223) (lf 5436465223)) (lf 2105581)) (node (node (lf 84023517546408279848181766) (lf 900819992575393836) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 434212) (lf 15301640278) (lf 434212) (lf 434212)) (node (lf 136903762026649) (lf 6272523563778688778248) (lf 136903762026649) (lf 136903762026649)) (lf 3309867)) (node (node (lf 999903581552459926) (lf 98963160743988) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 34638576148527) (lf 1103489669972656136) (lf 34638576148527) (lf 34638576148527)) (node (lf 9003074083391570215076) (lf 12348686368) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 94567328989228))) (node (node (node (lf 9739988966106397196292) (lf 15033524320) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1351817) (lf 123157785346106) (lf 1351817) (lf 1351817)) (node (lf 927851487757353094) (lf 16845832224) (lf 927851487757353094) (lf 927851487757353094)) (lf 811059)) (node (node (lf 3288473609) (lf 1080947480969527320) (lf 3288473609) (lf 3288473609)) (node (lf 1450033) (lf 1117024662405972080) (lf 1450033) (lf 1450033)) (node (lf 62128917192783) (lf 1103489672657010736) (lf 62128917192783) (lf 62128917192783)) (lf 3260675)) (node (node (lf 12416393367) (lf 109962706370604) (lf 12416393367) (lf 12416393367)) (node (lf 105015777091735) (lf 136347495776346) (lf 105015777091735) (lf 105015777091735)) (node (lf 50033282596890) (lf 8191327221019652587528) (lf 50033282596890) (lf 50033282596890)) (lf 3227975)) (node (node (lf 3422855203) (lf 131953475846196) (lf 3422855203) (lf 3422855203)) (node (lf 860289795624386718) (lf 137998104789004) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9076870067985174806694) (lf 891813892429758502) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 918834388870463542)))) (node (node (node (node (lf 548883) (lf 105560230330375) (lf 548883) (lf 548883)) (node (lf 10773348923200854310916) (lf 954863182332723254) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13356277955) (lf 1103472078725873686) (lf 13356277955) (lf 13356277955)) (node (lf 61030076801067) (lf 104465953325118) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 80999653353768227677749252) (lf 16643981323) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 837764100167843978) (lf 1116998268757917760) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 99739700883462732043010058) (lf 1130507971080994852) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2007253)) (node (node (lf 14161240211) (lf 819740900128636956) (lf 14161240211) (lf 14161240211)) (node (lf 106114751766673) (lf 14227783764) (lf 106114751766673) (lf 106114751766673)) (node (lf 14564368581) (lf 138003206307928) (lf 14564368581) (lf 14564368581)) (lf 3293455)) (node (node (lf 837756402579759242) (lf 125355869110316) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 106115288703129) (lf 1117019159479009382) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287299617) (lf 8781650055176219508748) (lf 53332287299617) (lf 53332287299617)) (lf 3309935))) (node (node (node (lf 1597587) (lf 116557292945492) (lf 1597587) (lf 1597587)) (node (lf 125906229436549) (lf 125356540198966) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111478853827) (lf 1103512760656707606) (lf 117111478853827) (lf 117111478853827)) (node (lf 62129856929871) (lf 999917876880851032) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 385035) (lf 8855256894083166552088) (lf 385035) (lf 385035)) (node (lf 130303739076749) (lf 9150666030031676768320) (lf 130303739076749) (lf 130303739076749)) (node (lf 43985633099788) (lf 1130507971215212582) (lf 43985633099788) (lf 43985633099788)) (lf 8121139288)) (node (node (lf 810733705035399300) (lf 10469720092) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12550840499) (lf 136353669906516) (lf 12550840499) (lf 12550840499)) (node (lf 66526426882073) (lf 1130514570432561222) (lf 66526426882073) (lf 66526426882073)) (lf 3195173)) (node (node (lf 2080595991) (lf 9150449850652492824628) (lf 2080595991) (lf 2080595991)) (node (lf 105015911276715) (lf 1103472077786349576) (lf 105015911276715) (lf 105015911276715)) (node (lf 15504023779) (lf 999883785980084250) (lf 15504023779) (lf 15504023779)) (lf 819740903416971292))) (node (node (node (lf 1351813) (lf 123151745499147) (lf 1351813) (lf 1351813)) (node (lf 1368229) (lf 112162668904506) (lf 1368229) (lf 1368229)) (node (lf 8412670172895966150788) (lf 1103503964831989786) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1974385)) (node (node (lf 1433735) (lf 1080973871933161496) (lf 1433735) (lf 1433735)) (node (lf 7449600047) (lf 131954818023510) (lf 7449600047) (lf 7449600047)) (node (lf 6375989323) (lf 138001058709546) (lf 6375989323) (lf 6375989323)) (lf 17249018081)) (node (node (lf 6715326495144419672198) (lf 9150404810258172526636) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 868438) (lf 1499191) (lf 1499191)) (node (lf 1117015867454554312) (lf 101164196823048) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3260721)) (node (node (lf 53328528777241) (lf 1026919677798596660) (lf 53328528777241) (lf 53328528777241)) (node (lf 11732412989545260630046) (lf 1130514566271811592) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 65428391780423) (lf 104458973855776) (lf 65428391780423) (lf 65428391780423)) (lf 11543863340))) (node (node (node (lf 1188963496839159814) (lf 1117018061242564708) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1515657) (lf 8855473085556978401338) (lf 1515657) (lf 1515657)) (node (lf 1035941177349128326) (lf 138002265882656) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2056437)) (node (node (lf 5436219409) (lf 10201284632) (lf 5436219409) (lf 5436219409)) (node (lf 62125695672337) (lf 13690912844) (lf 62125695672337) (lf 62125695672337)) (node (lf 12396716465226540220432) (lf 134701986218032) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3178761)) (node (node (lf 14563877001) (lf 8265096202707324796972) (lf 14563877001) (lf 14563877001)) (node (lf 7010591510958326464662) (lf 16643981402) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690001951) (lf 6272586616372495335436) (lf 53332690001951) (lf 53332690001951)) (lf 3162443)) (node (node (lf 3422904355) (lf 8264979114614571089974) (lf 3422904355) (lf 3422904355)) (node (lf 4362584096) (lf 1130494775330652172) (lf 4362584096) (lf 4362584096)) (node (lf 16712081639) (lf 999900283486847014) (lf 16712081639) (lf 16712081639)) (lf 100064887128118)))) (node (node (node (node (lf 1138821) (lf 13422878806) (lf 1138821) (lf 1138821)) (node (lf 15369281699) (lf 100061598629942) (lf 15369281699) (lf 15369281699)) (node (lf 13624729795) (lf 1130496975025029142) (lf 13624729795) (lf 13624729795)) (node (lf 60480320978986) (lf 909834889216999492) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 112710479126669) (lf 900814493674995736) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055131661) (lf 1080969471202115648) (lf 26941055131661) (lf 26941055131661)) (node (lf 113813212455107) (lf 134701180911652) (lf 113813212455107) (lf 113813212455107)) (lf 8121147479)) (node (node (lf 14295474323) (lf 837755298638151708) (lf 14295474323) (lf 14295474323)) (node (lf 16174817457) (lf 1008922871877861460) (lf 16174817457) (lf 16174817457)) (node (lf 48934106488855) (lf 138004682702958) (lf 48934106488855) (lf 48934106488855)) (lf 3277079)) (node (node (lf 18143888236557) (lf 9150666019036560490540) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526425) (lf 136354877866086) (lf 12953526425) (lf 12953526425)) (node (lf 141302345490649) (lf 6272631657866327261206) (lf 141302345490649) (lf 141302345490649)) (lf 774702708119928856))) (node (node (node (lf 872488965) (lf 1117009264881107028) (lf 872488965) (lf 872488965)) (node (lf 10847144907794593103878) (lf 12214681654) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111747322053) (lf 1103473178505953306) (lf 117111747322053) (lf 117111747322053)) (node (lf 61030076833871) (lf 972881979022901310) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 647199) (lf 7822284261949826400280) (lf 647199) (lf 647199)) (node (lf 1062944631225090188) (lf 112163608674380) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886822541) (lf 1103492970520854566) (lf 130305886822541) (lf 130305886822541)) (lf 17249018073)) (node (node (lf 954862087519223940) (lf 8855473069064303984668) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12282388643) (lf 737366) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769369) (lf 138002265931850) (lf 66526963769369) (lf 66526963769369)) (lf 3211559)) (node (node (lf 6375596055) (lf 13423247412) (lf 6375596055) (lf 6375596055)) (node (lf 1126004372998078634) (lf 1103475376321282056) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15504007331) (lf 972878684917268506) (lf 15504007331) (lf 15504007331)) (lf 819749699509993516))) (node (node (node (lf 188423) (lf 136348770959450) (lf 188423) (lf 188423)) (node (lf 12416508041) (lf 1026922976333447226) (lf 12416508041) (lf 12416508041)) (node (lf 12027664488512300269574) (lf 137999715434528) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 7583957040)) (node (node (lf 1695919) (lf 954846689658306584) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 1117015866312949856) (lf 16040468655) (lf 16040468655)) (node (lf 7449862223) (lf 1130514568553513002) (lf 7449862223) (lf 7449862223)) (lf 17248821441)) (node (node (lf 819742003734659206) (lf 9150422824656682041388) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638307581975) (lf 1035951066443415642) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454455960) (lf 828753600028393480) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3211583)) (node (node (lf 53330676293657) (lf 1008905279691817012) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691372719) (lf 1130522262853320712) (lf 106115691372719) (lf 106115691372719)) (node (lf 531485236082262054) (lf 7969759141945038684196) (lf 531485236082262054) (lf 531485236082262054)) (lf 98963160465419))) (node (node (node (lf 13490135177) (lf 126450951569415) (lf 13490135177) (lf 13490135177)) (node (lf 58827831877675) (lf 12483117114) (lf 58827831877675) (lf 58827831877675)) (node (lf 14564270279) (lf 134705073340448) (lf 14564270279) (lf 14564270279)) (lf 2023651)) (node (node (lf 96766755176584) (lf 125354526933016) (lf 96766755176584) (lf 96766755176584)) (node (lf 11216124826914795126800) (lf 123158993305676) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5839167571) (lf 1130525564072607792) (lf 5839167571) (lf 5839167571)) (lf 3293449)) (node (node (lf 50029725442067) (lf 94564040491052) (lf 50029725442067) (lf 50029725442067)) (node (lf 9076653869361651826838) (lf 1117015860944126048) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12913153249393488019486) (lf 828755799320117260) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3244369)) (node (node (lf 12013838499) (lf 900825490804703286) (lf 12013838499) (lf 12013838499)) (node (lf 141300197744825) (lf 134702523580428) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892553) (lf 101166478917674) (lf 1892553) (lf 1892553)) (lf 918836587893719098))))) (node (node (node (node (node (lf 286725) (lf 102263910383674) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 109963377328182) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 140750441922736) (lf 137998105182220) (lf 140750441922736) (lf 140750441922736)) (node (lf 1876169) (lf 8781650071668893925418) (lf 1876169) (lf 1876169))) (node (node (lf 614411) (lf 131948912394247) (lf 614411) (lf 614411)) (node (lf 90068884532267569981440010) (lf 8265060184905422045248) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14564270217) (lf 1130494776941264932) (lf 14564270217) (lf 14564270217)) (lf 2056371)) (node (node (lf 1269907) (lf 131951596797976) (lf 1269907) (lf 1269907)) (node (lf 132503030849709) (lf 13691076684) (lf 132503030849709) (lf 132503030849709)) (node (lf 116562394103954) (lf 134703463465030) (lf 116562394103954) (lf 116562394103954)) (lf 3260685)) (node (node (lf 85231410240267290920763402) (lf 94565114265644) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526455) (lf 126459138850916) (lf 12953526455) (lf 12953526455)) (node (lf 123160269275294) (lf 882806691430170636) (lf 123160269275294) (lf 123160269275294)) (lf 3277145))) (node (node (node (lf 1204359) (lf 136352864723064) (lf 1204359) (lf 1204359)) (node (lf 11611185285) (lf 12214550582) (lf 11611185285) (lf 11611185285)) (node (lf 8338874188302428700867) (lf 1130507970141470742) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177901) (lf 972886383511928902) (lf 16175177901) (lf 16175177901))) (node (node (lf 6346382602072256233604) (lf 900818891721572376) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 24741830492172) (lf 9150611986836148224064) (lf 24741830492172) (lf 24741830492172)) (node (lf 113263322349706) (lf 1130534359360454692) (lf 113263322349706) (lf 113263322349706)) (lf 16712130791)) (node (node (lf 12147957893) (lf 109961632628764) (lf 12147957893) (lf 12147957893)) (node (lf 3959857203) (lf 8855473099850629562452) (lf 3959857203) (lf 3959857203)) (node (lf 4353854988144777773078) (lf 1130522266477199422) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3244315)) (node (node (lf 10537361549) (lf 819754095341912116) (lf 10537361549) (lf 10537361549)) (node (lf 1531963) (lf 1103458883646619656) (lf 1531963) (lf 1531963)) (node (lf 17181712600) (lf 855785094336987158) (lf 17181712600) (lf 17181712600)) (lf 83569997447179))) (node (node (node (lf 4630814725) (lf 123151745466379) (lf 4630814725) (lf 4630814725)) (node (lf 12282355879) (lf 864793389076840506) (lf 12282355879) (lf 12282355879)) (node (lf 125908377247941) (lf 138001058578458) (lf 125908377247941) (lf 125908377247941)) (node (lf 13503516619794991923246) (lf 8191327257303536304202) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302673) (lf 918844285347528728) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 116561655185492) (lf 4228259887) (lf 4228259887)) (node (lf 129756131000460) (lf 1130522264866586662) (lf 129756131000460) (lf 129756131000460)) (lf 2105595)) (node (node (lf 47832447049751) (lf 136349911810076) (lf 47832447049751) (lf 47832447049751)) (node (lf 3557179428) (lf 15033172054) (lf 3557179428) (lf 3557179428)) (node (lf 123709622493337) (lf 1103503968992739416) (lf 123709622493337) (lf 123709622493337)) (lf 3162411)) (node (node (lf 12819095703) (lf 954862084163272756) (lf 12819095703) (lf 12819095703)) (node (lf 35738356244535) (lf 138001058430984) (lf 35738356244535) (lf 35738356244535)) (node (lf 55531914428452) (lf 101166210138144) (lf 55531914428452) (lf 55531914428452)) (lf 1008900883859898412))) (node (node (node (lf 1368199) (lf 1117015861950873696) (lf 1368199) (lf 1368199)) (node (lf 1450149) (lf 102261695660090) (lf 1450149) (lf 1450149)) (node (lf 113812943986883) (lf 134701985955872) (lf 113812943986883) (lf 113812943986883)) (lf 974931)) (node (node (lf 3288473613) (lf 116558433779736) (lf 3288473613) (lf 3288473613)) (node (lf 16040452263) (lf 15436677222) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 134702523875376) (lf 16040714439) (lf 16040714439)) (lf 3219847)) (node (node (lf 48930482233353) (lf 109962706206764) (lf 48930482233353) (lf 48930482233353)) (node (lf 531458844581576726) (lf 1080990361923141722) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 50033349713947) (lf 999900281473581064) (lf 50033349713947) (lf 50033349713947)) (lf 3342661)) (node (node (lf 1335331) (lf 126455917625396) (lf 1335331) (lf 1335331)) (node (lf 864796144299327646) (lf 1130485979237498892) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 131407143526599) (lf 828759099599880230) (lf 131407143526599) (lf 131407143526599)) (lf 837769595577647158)))) (node (node (node (node (lf 286731) (lf 109964048203787) (lf 286731) (lf 286731)) (node (lf 55528357404677) (lf 13423263798) (lf 55528357404677) (lf 55528357404677)) (node (lf 5033730115) (lf 1130488178931875862) (lf 5033730115) (lf 5033730115)) (node (lf 2040009) (lf 8781505959779352690736) (lf 2040009) (lf 2040009))) (node (node (lf 1663115) (lf 16107044875) (lf 1663115) (lf 1663115)) (node (lf 6862972516324592599178) (lf 954868681233039424) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 58829979623499) (lf 134702523777060) (lf 58829979623499) (lf 58829979623499)) (lf 9224480056518695862450)) (node (node (lf 12013723795) (lf 810733701947621404) (lf 12013723795) (lf 12013723795)) (node (lf 12953460909) (lf 116555346788436) (lf 12953460909) (lf 12953460909)) (node (lf 5704925252) (lf 16443179088) (lf 5704925252) (lf 5704925252)) (lf 3211535)) (node (node (lf 102815008792731) (lf 9150593961442522431532) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622839) (lf 131956697071716) (lf 16711622839) (lf 16711622839)) (node (lf 53332690018385) (lf 999900281742016524) (lf 53332690018385) (lf 53332690018385)) (lf 3211631))) (node (node (node (lf 1335435) (lf 112157300195339) (lf 1335435) (lf 1335435)) (node (lf 15369281669) (lf 123157516910646) (lf 15369281669) (lf 15369281669)) (node (lf 55531042086981) (lf 137998776270870) (lf 55531042086981) (lf 55531042086981)) (node (lf 1080994217999302828) (lf 972888582535184458) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7527046286980775231620) (lf 9150395792063801491480) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 95119232770189) (lf 126456722931776) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 134702523793446) (lf 42336231399437) (lf 42336231399437)) (lf 2039929)) (node (node (lf 14295474309) (lf 1116978477548617756) (lf 14295474309) (lf 14295474309)) (node (lf 3691405347) (lf 14227947604) (lf 3691405347) (lf 3691405347)) (node (lf 48934106603545) (lf 138001863278660) (lf 48934106603545) (lf 48934106603545)) (lf 3277089)) (node (node (lf 2214846487) (lf 8412553066105004310580) (lf 2214846487) (lf 2214846487)) (node (lf 34088820293674) (lf 1130488177992351752) (lf 34088820293674) (lf 34088820293674)) (node (lf 6778806339) (lf 1071957876451164182) (lf 6778806339) (lf 6778806339)) (lf 10201653272))) (node (node (node (lf 1155205) (lf 1106006) (lf 1155205) (lf 1155205)) (node (lf 11879637157) (lf 109963645763642) (lf 11879637157) (lf 11879637157)) (node (lf 8412670172896167502018) (lf 1130514567479771162) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 131957436039342)) (node (node (lf 1433739) (lf 1026930676404617240) (lf 1433739) (lf 1433739)) (node (lf 7449468971) (lf 123158724870230) (lf 7449468971) (lf 7449468971)) (node (lf 6376005711) (lf 1130534359494672422) (lf 6376005711) (lf 6376005711)) (lf 2007277)) (node (node (lf 84023517546408279781031942) (lf 819749696221659180) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148170917) (lf 126450951569494) (lf 12148170917) (lf 12148170917)) (node (lf 136904298930377) (lf 6493884492663606050824) (lf 136904298930377) (lf 136904298930377)) (lf 3178801)) (node (node (lf 35736342749213) (lf 1116991671688151092) (lf 35736342749213) (lf 35736342749213)) (node (lf 96111964126363120197550110) (lf 1103490769484300296) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1892455) (lf 118759604551712) (lf 1892455) (lf 1892455)) (lf 1116987274916986924))) (node (node (node (lf 9739988966106397196292) (lf 125351439925259) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589961) (lf 9150611983537613340730) (lf 12416589961) (lf 12416589961)) (node (lf 8486430125394151096454) (lf 138001460477984) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 679987)) (node (node (lf 5435957257) (lf 1116976278525362200) (lf 5435957257) (lf 5435957257)) (node (lf 35737416622125) (lf 16107765872) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192781) (lf 1103490772168654896) (lf 62128917192781) (lf 62128917192781)) (lf 3285391)) (node (node (lf 14563877015) (lf 13423181868) (lf 14563877015) (lf 14563877015)) (node (lf 105015642841239) (lf 868442) (lf 105015642841239) (lf 105015642841239)) (node (lf 1826911) (lf 6051207673089068548108) (lf 1826911) (lf 1826911)) (lf 3260743)) (node (node (lf 2886000675) (lf 136351522422836) (lf 2886000675) (lf 2886000675)) (node (lf 1581121) (lf 1103472078054785036) (lf 1581121) (lf 1581121)) (node (lf 16711999717) (lf 909828290939273254) (lf 16711999717) (lf 16711999717)) (lf 100064618528822)))) (node (node (node (node (lf 548899) (lf 12886007872) (lf 548899) (lf 548899)) (node (lf 10773348927599370608644) (lf 8265096208204882935862) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 13624713411) (lf 1130493676490096662) (lf 13624713411) (lf 13624713411)) (node (lf 61030076604459) (lf 972881985465417790) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000833945388945089052676) (lf 16644137080) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 837765199679471754) (lf 12885606464) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 99740291179273090748661770) (lf 1103489671851704356) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2007221)) (node (node (lf 12147957907) (lf 819740901202378780) (lf 12147957907) (lf 12147957907)) (node (lf 132504104607917) (lf 116555346821204) (lf 132504104607917) (lf 132504104607917)) (node (lf 1098997070630109380) (lf 134705074077790) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3326223)) (node (node (lf 837755303000948874) (lf 126455380754476) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 136902151184565) (lf 15435907174) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332622901328) (lf 828747003898052630) (lf 53332622901328) (lf 53332622901328)) (lf 3252619))) (node (node (node (lf 1597603) (lf 116554004594699) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 1035927976967716918) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747289283) (lf 1130534358420930582) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129856929839) (lf 1071975470918910040) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 253959) (lf 100065759117336) (lf 253959) (lf 253959)) (node (lf 792728653582860428) (lf 131954281152576) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 42336164282380) (lf 1103489671985922086) (lf 42336164282380) (lf 42336164282380)) (lf 991320)) (node (node (lf 954848893111255172) (lf 9150593952646429409308) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12148170915) (lf 123151745499222) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769429) (lf 138001997496390) (lf 66526963769429) (lf 66526963769429)) (lf 3227941)) (node (node (lf 4228112411) (lf 105565196386356) (lf 4228112411) (lf 4228112411)) (node (lf 105015911276699) (lf 1130493675550572552) (lf 105015911276699) (lf 105015911276699)) (node (lf 15369789635) (lf 828753601236353050) (lf 15369789635) (lf 15369789635)) (lf 954848888546885643))) (node (node (node (lf 1613957) (lf 7114276871) (lf 1613957) (lf 1613957)) (node (lf 12416589991) (lf 116560715481146) (lf 12416589991) (lf 12416589991)) (node (lf 8412670172896167501956) (lf 1130525562596212762) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 62129856716849)) (node (node (lf 1695879) (lf 1117002668952191000) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 136352864600150) (lf 11879702699) (lf 11879702699)) (node (lf 7449731147) (lf 1130507971483648042) (lf 7449731147) (lf 7449731147)) (lf 17249018049)) (node (node (lf 711652314142883974) (lf 100067101294636) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638307680295) (lf 1117024657037197398) (lf 34638307680295) (lf 34638307680295)) (node (lf 1008925627771322520) (lf 6272631650169745866760) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3309873)) (node (node (lf 53330676293661) (lf 98963160776756) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691405495) (lf 134699301863432) (lf 106115691405495) (lf 106115691405495)) (node (lf 65428391780391) (lf 972881979022753824) (lf 65428391780391) (lf 65428391780391)) (lf 109963243479092))) (node (node (node (lf 9731907717) (lf 15301640199) (lf 9731907717) (lf 9731907717)) (node (lf 828759099600830600) (lf 126456320278586) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 119310502125765) (lf 16442327072) (lf 119310502125765) (lf 119310502125765)) (lf 2007251)) (node (node (lf 9731940489) (lf 1008889886529028120) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446929) (lf 1008918473160212556) (lf 62126769446929) (lf 62126769446929)) (node (lf 101553901350691461298487312) (lf 138000521101360) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3211529)) (node (node (lf 14564139161) (lf 954857686116761644) (lf 14564139161) (lf 14564139161)) (node (lf 9076653869361651925158) (lf 9150612004428334268512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909938767) (lf 765688905285763084) (lf 52232909938767) (lf 52232909938767)) (lf 3195211)) (node (node (lf 6644129827) (lf 837769593363054646) (lf 6644129827) (lf 6644129827)) (node (lf 35738289045536) (lf 1130496974353940492) (lf 35738289045536) (lf 35738289045536)) (node (lf 16175128777) (lf 1071957877524906022) (lf 16175128777) (lf 16175128777)) (lf 1116992772206690358)))) (node (node (node (node (lf 1204357) (lf 13422477323) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 1008906378532274230) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161600707) (lf 1103478675795738646) (lf 14161600707) (lf 14161600707)) (node (lf 60480320782378) (lf 107764488208452) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 112711552868493) (lf 7822194189957278826520) (lf 112711552868493) (lf 112711552868493)) (node (lf 24741897609229) (lf 12885639232) (lf 24741897609229) (lf 24741897609229)) (node (lf 927853687049044106) (lf 137999715794980) (lf 927853687049044106) (lf 927853687049044106)) (lf 8121147447)) (node (node (lf 14295670931) (lf 102265050841116) (lf 14295670931) (lf 14295670931)) (node (lf 132504104607889) (lf 8855446078252865290324) (lf 132504104607889) (lf 132504104607889)) (node (lf 47834326425623) (lf 1130511271360757822) (lf 47834326425623) (lf 47834326425623)) (lf 3293463)) (node (node (lf 2147721242) (lf 131952938975276) (lf 2147721242) (lf 2147721242)) (node (lf 16711688377) (lf 1117024657037197418) (lf 16711688377) (lf 16711688377)) (node (lf 140752589668568) (lf 6493992586751244533782) (lf 140752589668568) (lf 140752589668568)) (lf 954846692946640920))) (node (node (node (lf 2483101701) (lf 14228185172) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912192639614982) (lf 9150666024534118629430) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125907840344261) (lf 1130494776270176282) (lf 125907840344261) (lf 125907840344261)) (node (lf 61030076833839) (lf 999903577189777470) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 647215) (lf 864774697110732824) (lf 647215) (lf 647215)) (node (lf 1062946280693858444) (lf 1117004871196672076) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 129756131049668) (lf 1130514568285077542) (lf 129756131049668) (lf 129756131049668)) (lf 141303956054201)) (node (node (lf 954862087519273092) (lf 126454307012636) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12282388627) (lf 1026943867054456918) (lf 12282388627) (lf 12282388627)) (node (lf 12691792317210438565912) (lf 1130525565817438282) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3227943)) (node (node (lf 6375858207) (lf 112162266251316) (lf 6375858207) (lf 6375858207)) (node (lf 1126004372998078618) (lf 1130496974085505032) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1035953273856082082) (lf 999900282681540634) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 109962706640940))) (node (node (node (lf 319495) (lf 1106010) (lf 319495) (lf 319495)) (node (lf 1515687) (lf 1116994970223034426) (lf 1515687) (lf 1515687)) (node (lf 12027736546106338197510) (lf 134701314785312) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16175194289)) (node (node (lf 7600842271574581133446) (lf 8265096191712208519192) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 15034024032) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 138000118448170) (lf 13893198023) (lf 13893198023)) (lf 1157561459784024256)) (node (node (lf 1253401) (lf 102266124582956) (lf 1253401) (lf 1253401)) (node (lf 65425170161703) (lf 123152416637018) (lf 65425170161703) (lf 65425170161703)) (node (lf 9150593986187708924056) (lf 6494019600652427411464) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3244351)) (node (node (lf 87045020344130017658339344) (lf 9150593965840568942644) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115691372703) (lf 1103503963624030216) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007367) (lf 7969786163542802956324) (lf 15504007367) (lf 15504007367)) (lf 1080962874132037643))) (node (node (node (lf 7379382255801213173892) (lf 126450951569419) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 58827831894059) (lf 9150666026733141884986) (lf 58827831894059) (lf 58827831894059)) (node (lf 119310502125705) (lf 138003608223776) (lf 119310502125705) (lf 119310502125705)) (lf 2023635)) (node (node (lf 1204243) (lf 1035911484293300248) (lf 1204243) (lf 1204243)) (node (lf 91882494649641645491191824) (lf 9150611993433217990732) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6107603027) (lf 1130534360165761072) (lf 6107603027) (lf 6107603027)) (lf 3326217)) (node (node (lf 50031738724379) (lf 1026915279752052780) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653868811560468630) (lf 15033253984) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12913148743045081579550) (lf 7453250294686092181516) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3260753)) (node (node (lf 15235063971) (lf 864791191127326774) (lf 15235063971) (lf 15235063971)) (node (lf 141300197744817) (lf 138001058463756) (lf 141300197744817) (lf 141300197744817)) (node (lf 16175112393) (lf 972878685991010346) (lf 16175112393) (lf 16175112393)) (lf 102260621656075))))))
set_option maxRecDepth 524288 in
private def p33816 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x333c76a8f1d9db60fbc1aa83e49d633b640d58f13018a0abc6728085056233fc16181cb1a923b140e38c3700ba320c07880c10e1a1b8c3a7829905f21b141f78eb107c93b6678980c505621b1c3628ed905ca3b7e1f683e906d6102276ccc831e2603141588cff1e3a2f941578ce5199e017c161808505321b1476f8ed907ca0fbc78fcecd1a891bbe377873a9def06d40a44ed99e2603141588cff055e33940f782c306aa3bdc76c4f1d84d2347278dc2f91d0a08ea78cc7990e753c5e36386c51ddf0fb477783e89e273c4c0668f169e2730340628f111906039404086c91e26339415e8f170396071c0e18d49186e31640ce8f1b02c23c6278dc05d1d8a3b7c77e80c10596093c6674f17818a3c4416d86c51e2d3c661328be49e2f3bd41f44f158f361c92789cc0d018a3c4464180e51dbe0b6c04082990d8a0aac14b8ca7006600dc0218eff18b2067404a87010dc61c8c78983e901b6072c0e384a71a9230dc6a081010aca0622789c0c51dea3c4636486c505760afc04682e11e193c2e06286c90d8a030c06380c907d20c5478582bb1e1f0afc786c1fb052d3c2e06286c5018e03241f4831519fe0fbc75f80cb01860a64363809f01ee128c6a28c8308122f946a08edf06d6016c0438ccf058a3b32784c4a91d1212e469d8d331a8a10347808d491e0f13842c54f058f321da2780c4cd00c206e4060870d0e221b8c37587790eda13cc2b8845c818b031468e4efd820201747804ef99d9e1ca2764c6c5032b022c0ca4ec19d9206740448c0c87cf1a1c33d806500ce0dec76040c59dd6339436283e7004a009c03180c501a6035475c8be507d231641fd8c831d923bf467f43e79dd633943628c8307ce33fc1fd83e506aa0db41b58c37199e01740f782cb04c609bc11d8ca717ca1cec01f80eb02c23bce37186f500d90f9e7758ce507ce0a6c653829d181a014404482c31df21b146418edf04d22f9477e819b014e031c75f819506aa0db41b58c59186e333c08081ef1de53bf602d80f11dbe0b0c0428efd0396071c0e18d49186e316476281611e0704040608f018e1a1c3c38886e30dce1bac39487250e3607840c4857102953bf636283ed07d20db41b583ef186e333c0b08efc9dff070c75c4ef987ce3bac67286c50192033c06c82e505b6333c67f829b053a329c6068051014e066c77c83e507de320c77f826917c93bfe77e815f02c230dc08281549dfb03c476f805f03be1cb477dc6eb0df201d277cceeb19ca0f9c16d8cff0536329c1728ccf03de0b041aa836d186e09a45f28c831def017c11d873b0dc61bd40768edf1de60584002806c9de7017c0b0814904763bb638e8ebb8f261d023eac14900da1f4638c86ef8f321bd21f3c98b1dc23bac67280850d8a1f443ea895f133609fc77683e707de3bcc06480dd05b633fc3778c8287cf1b141f283e70d8a3bac6728eed07d20b941f28ee10d0e19ec61b837b1d760e3c1c689a11cbe2292776c1cb038e070c6a48c3718b215946a08e891dda34ea779cef31deb0fec68e4ef387de3bac67286c512be266c13f87d11dc2021467f8ef3039635246418ec501e23b52779c6c51de31b1c1f68eef870e1022776c52313053bae3628ee3811a3b8a774c0dd0b153aee77480ff02023aea73cc08f1cf13ba602e86c507ca0fa41aa82c105ca053c667871f03de08ec37887429dcf16b430d4ee58e86030437887149daf1b1476b4ee385c20a4a770cc831dbf06ac36281ad035e316461b8edd81163b5a05bc0bb016e3b6e0f7823a9db30f9c61b4ed7821a066276ac2f91da70304768c74f1d9f1e643864ecd81ea0be43a786e30e1a030426584cd1d851bbe36280f105f21d3c3aa86e30dde1c3439780c11d8a35242c3858d03c6066c764819518b13b2e13384089d93066c0ce8c0d1d8f013c0534ec589b21354761cd3b1d123502760c6c501a603541f64ebf8d8a031c06483ec9d7b10241f44ebb98b23ae63628eb78116066275ac4e50b153ace34d86b29d630dac68e43e786da34721f2c3e701b20f92757c6c505d2194c06d83e89d5b1a5421e85169d570c6c2044ea983aa1662753c69b0d613a960bf819e8d6b14c435a4ea389fa1432750c5331d393a7e35486910dae0e2c3614e9d83ba16620fec1fd00713a6e0ee83f49d33075c1fa4e978d8a0efc1e0834105210c3618f830d01bd16fe01980350b7d149e35285330286149a74ac2e1051d3a4e16f82909d2318a422384be9d1f007c01a84509d1b0efc1e18e8b811a07ec1708290893f107424f4e89811e137c20e84a69d0f1a5c1c983529d0b1cec741c7990e9d0f0e36283c29d03031c06585829cff01a42364e7d8ede17963c9871c8bbf177c2f2868e83ff0cd41a941fd83fa07fc3474e7b80d2137c2364e7989c2129a73bc4e901bd39d608281369ce71b1453e4e7189e639be3b48e6d8f321de2735c2dd0ca1127e04784df093d16165ea856517c1160636e86d0846b161406d8580844708d411180389cd31a7c29e86b49ccf123c2b446778d0a19dc732c62d0da1398e346867f0382070c1bc4e61891e15b272fc69d0a6a1ad25a1c11503252c7e72f8b1f0a5a2d0a72fc5310a6e2c4272ec69f0d69396e28185050071396635a8e578cd20d1a72ac6350c6e0302729c32d078e0eba728c20105be0932727c5710a0215a2726c2f30545) (ReplayFast.packedGroup 6 0x3db407880e717d9240600581c71dbe02e406289011ef23c0c7b64f2d89ae136c69a47178ee61bce06086f30e2d1bc639d87430dc61bc437a87711e593de60058f771ed619ec34185ed038e3b7c0628f7901713df63758f7b8e2203027bcc6c90d8e198c7b84f778112071c36282e105260fb4157836d04ed3dc678182c90d8a3ce46208cdb19be2efc26d865716ce29d40c18f3b81821c3438886e30dd61bd43b68f2d9e7601c2480c089001619ec34185ed038e3b7c06280b90d921b1c03e8f2d1eda198c7b889009eeb1e5c3b64f7385c23352593c2af0525240603e89010d0a19d413a8485090e183c28b8b99164e14ec68a4f71838e0194362865719be0b8414b803302ad3dbe3a1878b0ee13db60428f6b0cf61a0c2f682c90d921b1c3318f691eda3d8439d873f0dc61bac3a787111726195c69b8c511a86136c0dc80c097271b145c98a7504fa0bf27b6c08505921b146618c3f1996134432b81b9172629d4060827d0e2a1d5c17e4f6b80be018465d4f69810a0b243628f6909a2195c5c98b6714ea09f417e874f0dc61c3439d80c11ec2060c61f4f69998634dc7b084db1ed13cb679680b89ed31d0c378877108be10447838d3c9ecf08f47b2c1e7052d3d860f7823c9ebf03cc6344f5786aa056a05cc0b91eae2f0c7adc0eb18d13d5e13a8ce89e271b1c36286870cf60dec777c40907c93b5e208852308c902e60628f29001632b416980b90356071c0e18c4301063c4a05cc0b90112002c65680c51eb63bbc6688f5f01ba3d8476b8f569ec307bc169805f1dbe310c7b0823d0bb233c47448cf30c2e162c67e8f638aca2dba7b0cedf18863ca4169805f0e7e1bac38880c10372162c67e4f5f801632b406280b91dde33440f780891eb63ca4169805f0d8a1a1c341867b07d20fb41c3835507ce3c8c1bd823b01be3b7c39f8c430dd61c4406081b919fa139427085ed19e233cc2ec861714e6060c5b24eef8d8e1b141708eee9ebb176422f4f5b8d8a020c0428c4319a23ae41708f5980660a5a7abcf2905a63c4e674826b04ea3c4a7a9c05f0d8a08ec76d81e719a20b8414b4ed781123b5a05cc0c51e52002c65682d300be1b147888bfb1dd6020466880b91ea63d647ab80c107da033c76bcc69035a06bc6218ed718413d660f7808105a6017c38787110dce1bac3a4873f047a17646788e8919e6185c141829f191a09ac6744f539ea62fea05cc00b195a3c447758cd103de2fec0628f2905a6017c1aa823b0e7e1bac38880b91eaf02040d58f56817332b47888eeb19a207bc169805f06aa08ec39f86eb0e222fec0408f2901723d5e0608f5381ca31a2794c4d709b63bc66798e8919e102e605c8edf188606b46344edf81163b5a05ccc21035e31a2005c6c505ca002c0d58ef107d1002e0628f531dbe0b9436386c5001610241f283e906aa0dc40e581c319d2021461282611e51002e16780851e223bac17286c504a20dac12e83e507da0fbc0e581c701723c4c0058bed17ce2fc47988ba89e2731a46468bc31e623082005c085053a039c00540b98172135c26e84db1e263d567448d389ea73b7c7888eeb1e493d4638d81489e9f03fc0808eff18813d366268e89189d3d2e036800502910bfe17f80c09e93025417c87030f361d427a3cf4101813d163cb871a9e87148c6124f418e363cfe3cb87109e532f1c02e82c901da31b46238f2902c2040438985e502913b7e12a8ede85ff1c5417f87578de21d5a79ec1b5037230ca79dc00908bd002e16482f91daa1d3c005805d00c21b8c60e8c290e8e3a24141861718553ce6041808518813c0e07a80ed17b13b7e17286c70d8a3c0c76f4f37988206d460e4f3599220a6c66a4f278f321c62781c6c905ca022475882b9018a031c0d581cb038e070c7928085059e3c9c6468c171876317465180f109ba3ccc7818161192209745db4f338112066c7634f27818a0b940448eb11e4a0b3c04281c7039606ac7938c69184233f426e8f311e662f0a781c05d1e053cce12e8ce89e63017401f80eb02c23cbe0368ecf81823b3c37a4f27818a0b940448eb11e4a071c0e581ab0536097c7938f2d81e203d463c4f2b8a46053a793c2cf010a3c9c3a786e30e1a3ca66128d1900ba13740604f27859e0bf432b8d109e4b097c66a4f238d8e1b140638ebc9e270b3c0428cf3193631d469f829b01e2137476a4eb18d8a3c92062c6c90d8a031478980891d623b841728f2305723c9610082969e473b8477a8d1c9e43173c2324ef58d8a0fec1b583e49dc33b8477a4f0b86aa0fbc78d4ef59d62329c66781e900be3c4c0448f0b018a1b147908cff05b60ab4672808505963c8c77a83ed07d20d541fd823b0e7e1e5c1f3871101be13240604ef5818a3c4c1568ce50596021402f86c50396352476280c10e221bac39f8edb06aa3bd2791c0c51e4233fc64186c501d62f9479181c71e4a3bd677a83e49e4b1a1c33d826f06f53c8e16d86c5061e0fa2790ceb1194e333c0f48f130112031414c86c90d8a0bb415c82e1052e00cc77f8c5901063c8476c80f119053c8636282e11e26022414b80291e16132476280df0396352276cc2c500be1b140608ed50e220fbc37583e50e7e0d5411d4eb19e26031414c86c5055e0ac46728cff010a0b0c76c81ab0396071c6a48c3719063b1402e80f101821c44375873f1d62)) (q (ReplayFast.packedGroup 6 0x3bfc1c380f1035e313c1f6808303963b6426e8d3e96cf191c1ad8d0d00160d6c06280b9196219ec3418e890bda0b2468485d9172e261a373ce891a6d0d6e042864705ea031405c82c900160d6c65f8c1b18c23a2442b84db19750d6e05c82751e0609ac042864705ea031416486e70536305c64d8f1d1d1206bc64c84db06b5191e05c8f811f120314788861716ce3e0432384d7010e02e4164835b035e1b9c14d8f1d84d63172373c1ef00be1b1414187470e921b8c373874f0e7a3c7417c4f8b8d8a0e741c683e486b707bc02f82c90d8a3b64060829b0e221bac39f8edb06aa0d6c1f28393068e27aa788cb671f02031426b808701720b247888eeb18ca3e2c13a8bbe9f1706bc798826b19113c467c086c91e2209ac15c4f119e22022414c8b671f02191c06284d7010e02e436282e1052e00cc0f38eff1f0a3b647c4c0f101da09d45d94f85835e06d461c4b679f02191c06284d7010e0bd405c86c516ce307404682e105260a5c14c803303ce304c77f80f1181e06b476c4b678d9209e430b826b182e0ae45b34f8180160bd47894b9b85362fc2323c00b1962031400580b905ea191c65486170d9209ac15c8c8716cf0a6c4cd4857835e09d41358bbb1e62321a323cc1b09ae021c16486c5011a0b8414982970066086477f8c87187e06d47898c611e6209d45dd42f580162d9c17a42fb997e176469a42f585ea071c76f80c501720b2400586c90d8e3ce45cd88571ec60bec65f8e891ed632ec26d8f850c8e18cc3318f809f0f1e6c3814f818d8a2dcc540827d03063b4e76982fc8c8f002c05c8f85018a191c7c04f8581ea330a7c0c0c500163a2465d84db1ed602e416486c90d8e3e0417e874f0dc63e1c3318b6a9f030a6c643826b1961191e32b8cc285f7031400581c71dbe0bd442b8f6317363ce405c82fb1d12191c53cc29b193609ac68642fb818a17640f7805f01720b243628a791f020a0c3a387490dc61b9c3a7873d1db60d541f283ef05f6195c69b4f81818a176431e863301721b2436386c50cc634dc5b98a8101ea060c76c4a79818a176405c82c90d921b1c362829b193209b43318d371e06134432b8a7904fa2a0253cc1ef00be1b145b58a791f02060c37180c10e9e1c4418086eb07de1cfc1f28f8386aa3b6a7b1cc3f189e17647448c4c90af2e6c0e38edf1e7202e400580c50d921b1c30b8f63187e215c14d8c3b04d63e0c3318ba09f071b1c17984091565215e0e38edf03de017c16486c505061d1c3a486e30dce1d3c39e8edb06aa0f941f782f901da266c42b8bae9ec703145cd81c705ea002c7c286171ec6332c75a8cbb0baa174430b8f829f0f1c343a38283050a07ac0c18c87018209b40768bba9f0b03145cd861705ea175c2e98f8396de159c33883ad1ce53e0638687470182060c1434ebf9a6e3ad46a14b9b838e3b7c79c82f5018a02e4164800b0d8a32a4620805f0bb2336c7448eb51d7e337467184d703721594060870d0e1e1c4437186e70dd61d3c3bb873f173608ec1aa83e507de0c0479fc63316dd2e6e2ec8cdb1d12337426b86c90d8e005c24d86330cc62dca480c051014d0bd60e38edf018a02e4164800b12023a2475a82f516ce32a46718c4119ba13740438ebf00be071c75a8ce30d8a06e45cd80c11daa1c441f786eb07ca1cfc1aa82409737071c75a8ce30aca06e4043805f1736030475fc0f519bd2e6e14c808700be1b1438787110dce1bac39287770e7e090411e83550026005c75f83ed03121254067819b0952024c0568bf696cf1b1404682e105262d9c42bc1c70d921b1c362826d04ea0ae41708ebc85eb071c4808eb51dbe031405c82c900160bd43238617130e30fc42b8cca930f021402f81ef1ec20a0c39e887d8f361d2242bc0c5001602e448081c705ea191c30b84d704f2021416486c90372159442b8987057209ac136887d01821c443758cb10e7e3d8243ec0ed178d191e04281c71d6a3a2476f8c4f197e34fc0dc81ef09ba2e6c76c42f5810a3ad47448edf05920a6c43e865705e60bd43238c4f197e34fc0dc805f1ec2137477248879e7e1cfa323c6171a86191c02f8f8310ad191e26b86171a861b1c32386eb0e7e3d8461f8c870aca09ac2048a9a8c8f1e44323487d9d6a3b7c1648f8109ae185c32087910dd61cfc43e8ccb00be3d8243ec8870bf221f47c28b64910f221c5b58f859ec23e0e2b28c3e9f03021475a8e891dbe0b246278cbf1a7e017c7b084dd03721cfc375871101822e6e0788c749203002c341867b0bda24045cd8b97927a09f45cb4b9b9202002c7b5867b0d0617b40e38edf018a02e416486c90d8e2e6c61f8f610e761b8c3a7866318a203d432b8b9297371b2448082791f020ae4042800b0cf61a0c2f680c501721b1c3318b9b0cae24f46618d3703de136c1368f031db2060c5b44f81801619ec34185ed132d3dfe0d6819d0182025c7bbc70d0f321c027b6c05301552d9e362808d05c20a4c7bb8f109203071c36386c512020b841f483ed06da102253ac0890092029a49ec6c514ed24060628901001619ec34185ed01721b24363866319be195c5724901801619ec34185ed038e3b7c06280b90d921b1c36289011e223bac7b68c410cc6337c32b8b6714ea05fc0d4893c9ef300f43788071047a1bd400b86e30ed2117a7b6c1c71dbe240400580c50172) (ReplayFast.packedGroup 6 0x16c071809500de3f3637187049f9704040a44fc987560a027e3c5010ae215aa7e2c6c503863f0e16d83e89f8302141404fb18d8a3ec27dfc71501823ef626784d509b21b9c63a4fbb80b603ac0d781df02923ee67a2872c9f6b041c75c49018f061d8c385474d8e9a1e2c38442b1811203e415889008de71bcc3c14fb184020b7c14b4f958f261c4a758c4ff173714ec28649878d8a0fec1f247cd98923b7c61346759dbe311a1b1c3270691091e36286751f2a0d8c3e68b9b1dbe091c6758c2700ba31bc0d78fb901b2036c0e28d29130e335c14b8eb1006e07ec65a84a7192a0b14691808709aa3ec24c3c0f1010a0b0c7da8d2b0c9e194c32a85cf1da6261c26c8cb50bd634827dac4dd1f693ee63e686c51f6f041c0cc4fb58586021407880c10e1e340c3cd874904be0a0c0f78cb49f67097c6814fb19e623ebe681827517953e9e1288d029e9f0a5c66b42479dbe1b1c7a78247080e3eaa123c7cd0d0e19ec364837f06f2091c75882510572266a7a7c7cd0d0e19ec364899b1d060dfc1bc82471d623d3a741c3ef1f4e39ca3a3c7471d060be27d5c6c51f553eb619383b297370d8c7ca86c7080e2e6a7d5cfa714911f36364808d01120aec3e64fa986ba28f25cdcb9b18713e6e02f86c51db608ec7b28c4097373e54621836318920fc455943639f2a0d8c5cd8c429e9f094415c43639f121a1c33d8edf1f36070c1b18f4f06f53e5633a8f949f4b0fec6234f959f2a3e24343867b0d8a266c18783e507d2071c138825b06f53e5673986870cf63e94624899b061e3e9c1388f949f4f28f41e38ab29f4b09c476f8fa5061e266a7d2cab30d0e19ec1bc8e731a060f1c51e46758cea39ca7d1c24f06ed3e8632a864a9f3f340c1288257192a0a6c6754f9d8dce348a757c08b0d8a3aba7cdc6c51f123e360e183ec9d5f0a54149803301b23ae233ac675078a3e341d9832d1f363b7c7574f9b85321b1c36486c51882023414982d705c6310c62c8c510cc63e6632b8ba09f2b096c1bb4f8d9f1a3e547cbc26b188d3e5661d829b18863e4e1388c469f1b0f147c683c715663e4c3638271080d3e4e36384049f1b3b7c1e28eaf8d0e19ec51e837904be0dfa33ac6750d0e19ec1d8832d064e28f44f5838306a63abc7898edf06f13abe343867b0d8a31247c48f8d07d2071c1bd8eaf049e002a76fc1c11dbd3e3e04586c51f1d3e4604586c5007a30047c7c107034e065a7c6cc47070e0e4c4d34f8985d23dce16d80b89ddf310430b8c4e9d7b13fc33845858b0a2eba5cdcb9b05da1b1c3628eef17363dcc17680b905d21a1c33d86c70d8a0dec0e38ebc9f0b17843294f8185860b146544f7385da3d3e05c86c708123aba795c05d19c6336c7a781bd1e553cde20880189d5f1b141f282491d5d0d6e26c84d506b53c7636281c706da0fb2789c1071dfd3b1e06380cd1d8d2e6e5cd82e906c63c4606d8ed98ca617e432743638d8a0d8a5cbc065038e2e5a17fc64b0ca6195426482fe97370bb405c4b9786da05525c9cf85181e06b46094b67835631940d681af18823b7c60e485790ae2e6c5fb4b4f82c201b2572ccdd1d12336a555c08d05c21b1414982970532079c76c4a378182241e4438eda90ff1e5c39f485785420a7464446eb8e5a1b8e3cb86f88c8f05840ef446589ae136c1adccbf1d1232ea17ac05d01823d040a740b986b6002c3238cbf018a02e417a8f1308ca32a40428e891976136c60d82c910ae31821adc2f500160d6c789464181ea03021adc26b06b5119604786c505c20a5c01b84a701b60d8e1f4838707d90d6e02f835b0c8e0bd406280b9059209d41b18e891856326c5ea81e901da00fc232864105fa18cc371464180be1d4c37586f910fd119614c829b1dd633721b1c27500be0bd406280b90592002c36486c70d0619ec2f684650c8232645db8f0309b617643318c9f0cae2b94378860f04822e641b186b28dc708f439d86e30dea21fe036816118e9190606280b905ea11947c5835b0d921b1c32085d90c662f44331887f120d190605c8f0303d2002c33d86830bda017c06282c9047a1cec37186f50c822f4401f806d10ff05846384791882e131a320c0c509b61cec371874f0de2031405c82c90d921b1c3318bd90cae0bf45c982991dd62efa232c05f0592305c5d68c2903d203b426d85d90de208f21adc00b0cf602e432386c508ca0f9434382f506f60d6c06286c5146e190466e8cbf011a0b84149829707d20a640f38c750356072c0e180f11a7e313c26e80831db1190602e86c507ca0d5406282c90d0619ec0478e890bda2d3c06e82e1094e32a466d803509b6176477f8aab10fe090479b873f0dd61c443c880c105ee19025a7ce89011e1b141f480db0396129c01b8297169e32a251bc6c51856307404782e1052e0fa401b80db094d119632382f500161b145b38465185630740478a3688cb2d9c32382f50172002c06286c50d0619ec5cb808f1d1217b42328ca9146f0b8414b80371e26129c1c388ff81b60fb2232c6870cf611941bd8f731e211196744808f00ba0b247c583871e22037417084a719b6319401a840b09b6176407881af1dfe28dc47f814308ca1db479c8f7c9e233a2404786c507da036c0e584a7006e0a5c5a7ccdb19c617642918b4e972f1b1466e8cbf011a0b841498297053200cc0f38f1318ea))) (q (q (ReplayFast.packedGroup 6 0x164c2918b469de73efc7eb8c6502c203ac7794a5b9f7e070c0d580cd00b61b147988a5b02c231b46379017059a00f408380c1032e1c340cd87990e02025414e900894b73cc40a28fbf038606ac02d8a5b000a3e440a482cd1e8d400616682c319d5296e0fc8fbf02f6091c0e281c30356036c06c805b0d8e1b147988ef301820b34167827f18de34ac32985eb0b4a349469085930a46296a779c05b1de53cc6075846181de31e20fccfd7028a3efc0e281c30356016c6948c7f19c603ac04282cd03f2030438687110f321e5c394871b20020fc468c825719f907e60e2901f1a7e3a2469c84cd1a8505167df80b5038a070c0d580db01b2034c066805b06aa07e46658d2918fe3f5c075816119c6346404282cd04a2328c01f81eb1e6201b437a87990ed21b8480f8d3f1d12129c69c80370816093400c85cf028a118280fc0db01b2134c26b8d391a92404e2f5865283f33efc05a81c30356036c06c80cd00b61b140fc8fdb196a31840b0835b200a3cbc6548eaf052e0a640198037032e129c0cd8cbf010e404c3cd8703012a2fd47f28cad07e20b1c76a50138e1e1cac06083cb03bd3cbe05a900506b63efc6308161038632d47ed81ab00b602141668f2ea00b00f47c78bf483f307e45a7c4dd0fd23b120fccfbf0386016c0fc87690f321bd4802803f20262d3c6375013a00a00fc0fc87690f321bd47eb8fbf00b6404c6328b4f81d62d3a80ec2d519c9404e0fc876d0f2e1c440d5805b00d602141669013018203ac781900984ae31a2802c1f90eda1e5c38881c30356016c80e8251200a325462e8085059a402280ec1f90eda1e5c3888fd7038606ac66a8255010a3254809c05b059a31b4804c0eb01813c861f8830083f33efc0fc8f2104aa036c066805b19363a242538c990816148c22e50059fae33541288c889e433efc02d81c306aa07e47908fd7200a3c92790c0db01b2034c0668d231d12129c69080370816148c790824ca00b02147df81ab059a3cc412f8c6c83f33f5c7df817b048e070c0d5808703f2185c66b8c6505aa33541288f31191107e61aa8fbf00b640140fc85cf1dae40242f58c9904a23422804cca704a234720fcc0db01b2034c126865303f2329a802c0871fae3efc0e181ab01b603648048653010e3f5c02d85cf1dae17ac6908c71200a336a804cd2b19063394802c2cd1e613efe05a817b048e07140e18edf0356016c60d8c13184e30cc7eb80eb1ffa307404282cd01821c443cb876d1f7e0d548028c2b0c2e1fa461b500581b6036406980cd00b63a242538c29006e102c12685cf08bd3efe76f81c518663ff40e18c27016a306c7eb8c1d059a304c07581ab00b6021406087130f261d841e983f1184a095c61047f98b2613e23f4c0db01b2178e2f18652816b07140e18edf0356036402d80b50ff2304c6138c3301d60b447fe87e9200a030438887970e7e3d9606c80cd0d8a3b6c11d8f6518391fa676f81c30ff2309c1688c1301d602d4343867b04720dfc0bd824700b61b1c2038c2107e21fa480447f980d61fe47df80eb1e0631a27dfc0b5038a06ac02d901305a21f540b08c7f1f1e2fb4040901b0e861e2c7df501b81b203343628edb047640667b28c648fab016c7a5878b0e8608ec00980070fa91fe605a81c503560364066805b0d8a404c16890190ff231fc0b08f4b0f161d0c76d823b1eca338a7a5c05b0dfa1c7c7a5501981d6038c80bcf8f17d91fe680982d1016a06ac06d80d900b61fe43c987130e8208ec120800f0b9e0304329901589ba3b123fcd01305a202d476f81c30d0e19ec11c837f02f6091c0d580db01b2016c80a814d0ff2405c189864f1482320c3198e55110f221c12050178d8a27ec757895704fa319280ac0b51dbe070c343867b04720dfc5135013816a3b7c0e186870cf608e41bf81c500b63e446378d2901d6058403686fb0f26053451350118cbe320a807cc751d1231c20a6c72f0e3a06ac066805b0d8a05840a4814d01fe15c40cb819b03c14036389900b8f261d82803cc651fa63172800c1ab019a016c36281610292077c07f9000816b02d48034ef981823be40f2500782f6091c0e18edf00b61b1c6098c2701d60b4480384071ff20fc440c90099dbe304c0e18c2707e207146198ffd03561b1476a82991d5e307413e8a4aa00f3b7c0e28c331ffa070c61382d1182603ac0d580db01b2033402d86c5200a030438687990e023e3c5f3803d020e065c0cd80970952128c61584ad185d3bce779870ca00b02140408c1d20073f945f34ffd89aa13646158e89185102d60e180d9019a016c362835d1f2231bc075816100da1bd437b87990f361c343818ffd016a0b141658ceb19ae3abc7f282970532300401980952003066c0cb4fff89aa03027fec1c318de03ac0e28d290356016c7c78c01010203047fdc4d5099e13647ce4ff999d60d746104ff78d8a3e3616d8f8c9feb3d143934ff39d062922786c6c5191a33440468f0c9fe30db44c34fef99c63fb60828fea9fd33fa462c4fd383f63f4a7f5c0650392055a7f4c3ab19c93f9e0828b968ee71d8c3b94fe581121b1415682929fc713242328ccf1fc30b747efc65f0c9d3f767bb80c09cdb030427c8e6d0e193f6e0758c609fb333441d58cea9faf02347d84fd5833606741588bfe9fa71b1404682ab05293f4637581de9f9f) (ReplayFast.packedGroup 6 0x4046298c7509aa020c0d5863898a706ac06d80d9019a1b1474484a718e200dc2918297029e319438e82cb1d763b6a4d6c1df028a050405a86870cf60f141ae837f144e3a0c0fc8c388e9709c468c41f986ba0b440fc471983de0eac14c828083f3020c38c8c7118f206ac02d80ef099a07e238cc0830356016c7448c75092218e663c80ef03f3030438887970e7e406a0efc14518c105363628a27078e29aa0a2c14503f205340ef863906aa261c6584639828a07e40a681cb199602d461f816101d606ac02d8fcb0e321e6439481e50b26330a0efc1f9039605140a680db01b202e4329864f19961b1c2f085f71986169465d85930a462b3a0a6cf4b0e96072c0b080eb0356016c0f281df0336053438c871d0f321e4c37a874f0e261d04036803b0006001c01e863919fa164c67b46398356036c06380d9019a0b1417c8301018208f414c86550c72029c3278c0c829b06ac075816103be066c0f28cc70d8e1b140a6835507ca1d2c20481cb016a016c4d68c911df61d4a4d6cc3b18ae16444d68c53029603fc02a835102ee04d2663c6c70d8a05341aa83e50e9610240b080eb016a06ac06c80cd00b61cac37a86f90f321e5c38c872d0ea607940ef8c9118860b1417c829905360a4c6204c918336072c0d58101033a052c4d68cfd18160b1417c82991d8d26b62b88f8b11e91d2e0a683550396058407581ab130e34643a58c910e561be43cb872d03ca164c688474b816a311c041816101d606ac02d8fd31faa335477e82cb0182133c26a84d90dce3432395c05b1e5d07e60a2816101d602d40d5805b03f21cac7a3874b189233ac0808fcb1f761c640cd819d0f32300437a806f056200fc64a474b835607e4395816101d60b443ea472b83f2050405a81cd028a058407581ab01b2016c61f8cb502023f2c3958fbb0e362fd40cd87970ebe3b1c6638ca9059a0f361d583ce83f3050405a81cd028a058407580d900b607e461f8cb501060d643958bf5079a066c7638299198e32a416683ab135a0ac4643803f03d60a043a587970df201ba4d6c0b5187e32d465483ab19621b1c36486c5080e0ae41a883491359331e14c805b1fca0abc6568c87058e00fc17c806d0dc61d4a1e6c72b17ea02d461f814502c203ac0d580d9019a1b140ef846d0e5e0f341d5879319521d541498fe505320be4656472b816a30fc041814502c203ac0d580d9019a1b140ce81df08da1cbc1d5879319521c1c1498299007a0252236c10101061cac0c341f982c203ac0d5805b0d8e0d7468181f90336331c0ef84070e5a1e5c37c806f007e098c64a41f9816a0d7462480831e9e03ac0a081ab018e033402d8d2508da00ec01e803f0082300464a8d1f014e02a4158829909723fe469182c509963b520a2c16101d6050405a81ab018e033402d86c507de05141aa83e503f20d746248083198e3d3c692846d007600f401f80411802325468f80a9056212e47fc8d23058a132c767807488db02d46248101010605040e6816101d6036c06980cd00b61b1c03786f50f321b8400c840b094e08d469185a7081e104468f8d2108ee11b27a7c0d9019a1b140f381ef1e9d331e0b080eb0356066c66381e11e971cb43cb86f91971331e05a86c506aa0f940a08727039932e60b08a5781d6247e02d80748e571c943cd872b03c21c9e2c6823483f30fbc362814506aa0f940b080eb016a06ac02d8c3f196a020c08083c7196222ec0fc819b030e04940bb87270e4a295c66387970f361c6c395814b0a5607820fcc6c70d8a247c0eb8a6d02ee169a0a2c16101d602d40d5805b028a053461f80831f961c6438e87990f261bd438981f9018232e46438f2f807e01b265cc0eb018e033402d806d007600f45fa82b1014e32b41578f80879300f465c41f986b6332c0e58cb507e23f8c656414d82c203ac05a81ab1e8e053462183c918763f4c0fc8c408793058407580b50356036c06c805b03d21f547a582d30f1631643a18f2e829b06ac7a3814d02c203ac02d8fcb0e321e6437a83c917f600f40364f4782c203ac16287d48793016c0b081ab1f961c743c987410e321e6437a80eb01b603641e487d500da0b4c003803f0bd63cbe11f8ef38b9e194a65cc19d012917ae6728fd3194d0f260b081ab01d607e616587d4828b051405a81a9029b016c0b081ab029a3f2c38c87990dea1c743c9874102c203ac0d580db01b2016c3ea806d058a0b2c1698007007e3c3411f8fe50b9e194c672414d82c203ac05a81ab01b21f5416282cb18863f946204145816a06a40cd816101d605040d580db019a016c61f808302023f2c38c871d0e361e643c987970dea1c4c39381870312051465f84a3097232e4020806e828b020c0d586870cf6159466581cb06fe32d474183c90922030205ac1ab01b6036406686870cf61b1476f81c3038a02d47df814503f20dfc7ed8cb5199631848028f2f19523abc14b8299006600dc0cb84a7033632fc04385eb07e2289c656814d1fca1e4c5fa8707012917ae0b090051fb6077c39787930e0e3e3c04a8bf483f33efc0e28fd703f2296c5a785ea94b71b1c042808718ca2b9429185a519be164c42345eb83f23f5c0a28fbf038a070c0d5805b14b6335c63280eb02c217ac06087111de61e5c0028f508bd73f5c63280db01b21b1c16a8ce50ca617ac2d28cdf19b6)) (q (ReplayFast.packedGroup 6 0x135c26d87099eaa34fa373c4dd19c607bc05a8c57010606ac06d80cd00b6030438787110f361e5c3a4876d050e185c69f8e89094e34e42058f5c89bb02d462b80830356036c06c80cd00b61b1414b803703f6129c6518d3f007e135c77e43c99e6207e40e381ab00b61b1c26e83c9080e1b9c797808301821c443cb876d0e123aec6308cb5197e3d2c6564f5187e22a7a75dcebb0d8e071c20380d9019a1b140f381e91e9e0a5c7868c6519ba3d2e1f88565153d3aee26e81ab00b6020c06087110f2e1cfc36381c7080e18e411d85d906aa3d447a58ebb18ea15940a64f518b9e036c06c80d3019a1b146908cd7052e00dc23a4f4b9d760fc47a5814c9d77020c26e8a9f1d763d2e2b28cf29e5f1b1c0fc81c7080e137405a81ab01b203343628c3f189230e46218c4107e20a5c40c81e71d751b9e36381f9038e0f2420384dd016a06ac04286e7187e312461c8c4303de0fc475d43c989ba3cc405a81ab01b6033402d83c9048e3cbc79c8c411dde030430b8e89094e1c447b18c4d08161e5c3b6845e9e5f02d40d580d900b63f945f48081007a3bf60608efb8e1a1e6437a80708793137479881f90356036406980cd00b61b1404180c10e1a1c443cc87970dea1cfc37383c918c2319480382970e5600cc80d815f06aa05621e4c4dd1e6206ac02d808301821c443cb876d0dce1c2438987930f121c343cc86f50e02036406686c51df6159466e82931fca0a641e48c049df73cc40d5857b0b26337c05a80d91fca3f4c0d4893503aa06743958bf08e13036c06c80cd00b61b1424584a7006e102c14b8ca91eba2b92373c4dd1e6206ac02d808301821c4c3c9876103f2071c341867b0e123a242f686e69dcb17647b046e7819a036c0fc81c709ba06ac02d808301821c4c3c987610e12129c2058e890e221e5c3b686e718c23d7463846e783be07e436385a5019a036c0e384dd0356016c04180c10e261e4c3b08709094612a438687990ef21b1477283ab14ee29b42c986e70bb2330a772cd250b2613ca384c1ab1caa1c246914e558d8a0eac53583d514fa15942b18615197e1d7e1af871f86ae19c21e8c6c507a231ba1e9c61714cd0f4663a83ab0c2e159453341f983be051405a81ab01b2033402d86c5181e306c619808307a23ff41e98c1d052e00dc0fc8c3705a61c7c31c80ed01c6400c610471f81b6034c2e785d908ea30a20fcc145016a303c0ef8c33019a036c36280d907a6307460d82931ffa0f4404181ab00b6194c32785cf03f218e41628313184118e6772823c87a705140ef8c331ffa306c1e880b5181e020c0d580db01b2016c1658639186e194c2e7823d0e861e2c38a83d28c73051460d82cb03be30cc7fe80b5181e18e461587098aca18f630b8b6e8c7302d460780830356036c066805b1d12129c614840b0bb2117c3b687970e220f4e06081f981d6304a0efc1450392072c6138c1303be30941f882711841077e0a281c918360f4405a8c0f0106072c61382d1182603ac343867b06fe06ac06d80d900b6077c11e85cf07a6194c6108c370bb230a47448c2b09ae0304386870f0f321e6c380874903f230741d58617050d0f4e1e880b5181e020c60980eb184e06ac02d86c705da101c7d58c53186e18f475d43d181b2033436281e703de0a5c60e41df80b605140e481cb184e02d46078c1b182603ac0ef808305a21a1c33d837f0356036c06c86c70e861cec3c587990e2a1d3c1e88ff9080e0c047d586551caa193c61b43d18392051405a8c0f1836072c61382d103561d0c3c5873f0f2e1d7c38481f9183a0eac1e841f9816a07246078083182603ac06c80cd0d8a0a4c7f2829907922f9a0efc08305a206ac06d80d9019a1b147b287430e7e1e2c3cb87150ebe03041e783ab183a0a5c01b84a71856132c61741458356036402d86870cf605040a281df0e3e18e41e282d106ba0dfc1e98efb01c607e480d8bed0e7e3f943cb8c650ebe0f3277dc1ab06ba0b441e9808301b6036402d81f920361d0c3c58715018227fc64190110c9d27fe26b84db201d07e61ae83d3078a1b1c2038a9f03f227fa767d00d018126b64d6824087a70b4405a81ab01b203347cd873f0f2e1d7c1e946398c7205146374ec781b603647ef4ebb85a6016c07680c10e1a1c443cc87970e9e1cfc180823d0c662aca629c2c501b60364329864f0b9e195411e89ad9d0a0c0231cc0d9028a314c63f871f03be02d406d8c390c7226b416282cb05a631a46328c831dd60c5c32749ad81b60364066805b0d8a31b41fd8c6901da26b464186530c9e173c32a83010ea61e5c39f823d1ec24062648c29718c926b631880b88e3f051405a89ad18a61c7c61c4c53839631ba38fc0d9028205144d68c7f07de077c06d80cd0d0e19ec362863906fe1c7c64882c505960b4c6298ff899233d3c08080830356036c06c805b1a4a03bc26780c10e1a1c3c38887990f361e5c37a86e50e4a1ddc39f823d0b9e194c69585d91a423a2469185650312066c6488cc7801201c2648c0c7019a016c00c8495007600f425480a918011c7e7a781010356016c648823b0e861e2c38f814f0a4634847448d230aca289a648c0db01b2033436282c505960b4c6758c5399ae34ac62982928c73077c0a280db01b21b141f283550c720b1416582d318d231946418eeb18a70c4c327463980b6) (q (ReplayFast.packedGroup 6 0x1b141d590090052009401580d501ae0a5c768431f830a060c18f89271a520ba4791cf1d1a3128de6a1808309963c8c67182cb146d3c8e6a184cb01061b14046829315560c3c67e492781061b141d58ce3011a3ec41719019052e332c69f81e703f60b44651803f1a86016c07784cb0c7203042e7870f0ca61e6c27386e51e6e34e218fc6c500ca40244938f9f05d202d41f48f1d0aca403c04784e301be193c18f8f22924f15940329009203a403c04784e30946129c254840b124e0b0417490071a49249e3648565201e023c27184a3094e105c263840b0952019405a864f01be194c07c809d0bee249c6928f1d1e45249e0bf900704fe249a807cd2305d2403a80ec065016a1b2480e808f09c6128c80c84a719ae105c1748f1d098e037c07c8f22a03b337469182e1201f3c7468650098aca060c04186c5075640247ce808d1f620b8c14b81e7201e4066362808d05c60a5c01b84e3094d403e02d8d351a7a32fc27380ef099e0b44329900d8b9e18e2804c3ab0306401626c8565010602d436486c52006023c27184a3094e12a401b840b082e131c802900719be0b8c14b500781063c060778f00a00b1b1416082c701be0a5c07c8cd0a007016c3628c7519ba03ac0468fb105c60a5c65f81fb05a23ff664d8efb818200fc77d4fefa02634da7f1c3ab14d53f6e6a48523186d3f562918b3c816b3cc405a4fcf9dea33527dfcfd719a93ef61d586c50c2e29f27ddcc330aca30aa7d3cfa7059a0b3c69090131a553e9e7eb8cd719b6404c79746e98f2e1ba27c8cf2f1f213e7e6908d291d1215946914f9d95ca15946714f9199ae0b3c6954f25894e3c9420b8d1e8aff1b1453583ab183a338c291857e9f1712a42514f65895213ca290c05b02c2052a0a2c5210ce102d60a2825b01693d5602d803b00e13d3e3628a6b14c215947a6c52318553cee1238eef18b13cce30b849a926b159449a4f2f859a4072796c0c11e4b1c343cc86f500b63c7e02080709da3129c66e4e6d8b2639b262ec72709f11fa677a8d1889271b8c3be4361859a0eac00a8017031a124c14340b5816a051412f8ce8816b05143f480b484a3016c79d41df8756292a05ac0b5028a077c0058fd718de319461c83ab03be05147eb86c90d8a31b41288c5d05720a6c4af435986c20d64338446d9d1234fa0fcc52305e9077e0a280db01b2077c327800b03f20fc47d941f983be051406d80d90c9e002c363840703f211b47eb835b016a3ce40d5805b1e3e02d40a28fd71e7206ac02d8ed50c6a2aca236c2f315660bcc3628a4b028a3f5c13e8f2483f31b1c0a280db01b2077c327800b080e07e42368ab69d8305847dd446d9fae0fc47cf8cd683f305147eb80db01b2077c327800b06b61b1c2038ab707e234ac0fc84d109ae136c7ce41f9816a05147eb8f390356016c76941df828a3f5c36386c903f2077c005840706b611b412a82b8969f05847e549599e5a34ec2698d4088db05147eb846d02be05845a78ec11da20a6c4ac4ec19fde30725a7cd290392309a236c655016a05147eb8f39169e11b401e8ec1053a3b44624819d1f9d3b461f889629d8302d404881a9028a3f5c6208cd7191306741f88924969f016c01f806d0df21e5c3a982fd1e420a6c66b446d828a3f5c05a81ab018e2d3c0e48ec1182e325461d8bf11e6632241d5846c9d8309540a24c538e1a03024acc14512b207245a7cca304a234624acc161182e09446124461800e01c21e4c3f1075625620fcc145169e195405a81451fae3ce40d5805b03be002c1ad80c103f21c343cc874f1e423e9a1add001058e335a0fcc0c11da61c343cc874f1e42335c14d8c9483bf1fa40a2c0b50356036c06c805b03be07e40e383c90c9e19547608145187e318465a8ccb06b6020c07580c10e1a1e643a784611e4232b2230cec70791051606c83c903be033402d86c5028a118463f80eb1d8e33f41f88c5303ce07bc14b8ce288c33b0406d80d90792194c2e780b50356033402d86c508c230e407586f31da20a5c01b81e7094e18e40438c4e9da33ce46208c9183de18e2379c4d509b23d32230cec101b603641e486530b9e06ac02d80830de632442308fbd0c71324606c80cd0d8a079c0f78c908de703ac04181451d82036c06c83c90c9e19540d5805b1d8e3cbc37980c107e23b441804f2f81b6036432980cd0d8a135426c8ec507e2314c0f381ef052e2b92762c5e119e11bce05a83c91e9e020c31880db01b2193c7978ec10356016c3798ec49e9f3b1c6214f2fa02231a2762c0db01b20f2432786551d8e1fe467b47cd8756298a0a2cec101b603641e486530b9e07e40e381df028a06ac02d87cd18de3d3c694808301d63fec31c4ec181b603641e4864f03f2071c06686c51d820b4416282cb19ae3aec6754ec181b603641e4864f03f2071c06686c5196a0b341638ca9195a3aee1898292879307e40e383c909bb137416982d51969137666782d11a550f2679881f9038e077c05a81ab01b2033402d86c50792333c62c8c831a563524762808301821c343cc86f509ba339414b81fb194e1b9e01f807089bb02d462c80830356016c76280c10e1e1e6c3a4872501b6031c06683ab03de0a0414c8ec1030e062c00a85651a823a242518d3b09523c046a243c99e6207e40e381df016a0f246658d2918ae137467183ab0dce) (ReplayFast.packedGroup 6 0x129c254840b169d395638d80b50d8a0fb41aa8f2b183a3c7466a44138302023c05690150372020c02d841301ba0b0425384171caa3f5c16c8cd919a201040768efc9cab0604047841301ba129c01b82c10d8a395416b82951e5e3d3e0768f5a9e5f02b433d81811d121a0c2f6808f094e105c25190150372020c02d80c10e1a1e6437a893f1e3d3cb62b88a60927f1b1c36486c5098e198c052893f02fe29f453b863315013c7e02d8f1f1a6539560c0808f08260374253840b094612a41608f9d169f401c66f4413815a25142098fd71f3a158c7eb8cdf19ca1b1c36486c5169e096c3318e5519a12d3e7eb9015010606e402d8f2f01821c443cb876d19ca0ea40a285d18ba217562ea8670928b03b407180ef19be33dc7f28c06882702b41e284dd0cf6060474486830bda023c80a81b90106016c36386c90d8a030438687990e022d3c2098293052e0a6401b84a5095225140bf8a7d14ee18cc54086631fca3c24791c03d01312516254829900b6030438687990e0219ec34185ed0d8e1b2404d8f091fca0294331893f928a250c319893e9e132fd46018e6f8bb20942209c0ad202a020c0dc83c509ba016c06087110f2e1db433d81811d121a0c2f685630d8a3e7465485d914ee0ea40a2c05b08c2118c2098144969f023c04180b50d8a33941498297053200dc0fd84a5194e12a4784803f0132303230ac0c10e221e5c39f8639048207cc1af8670830302b42b28563202a06e4041805b1a7a03bc30a82c101821c4c3c98761169e33740c08f891a4506062b28d3d1a821b1c36486c50756060416c8e6e830315940c08d40969f405404181b91a7a03bc02d82c101821c543c58795019e350436386c90d8a0b847d882d71a4632fc3318cf30cae2a0432283a914db175c2e986708c2b159469e80ef015a35042b190150372020c05a805b0d8a34c466e82cf01821c3c38887130f361e5c3c987490e361cfc3b0861514da348c1f6835506e23eec5a78c7494db0eac5364e6f8cc633cc72ac657150129b669e86c70d8a169463a875f8b2629b230ac2cf016a1b1465f86151a460fb41aa81848c2b32fc0f782cf0372020c1d5828707aa18543af4d3180b61b140468fb1052e32fc0fd82d31ff9061602d8eda830306e41678e54815b02b40c0808f1d12138c25184a71a7212a420584171a6201046a1808300b603bc266818505820ba469481b71df9061626680ef0c9e194c32a85cf09ea39bc2304181815a34fc2b381850106016c6a180ef0996060416082e705d20b8c6658d2919c607bc0db80c10e1e1c443cd87970e921cfc1438edb0c321d7a0c0c1811db13c061808e851db534be265805b0822117a230c05b08bd06060568d3f1a86034406584e71a7210446978d290302338c2308f231e793b4676d873b0de21c763cc85cf0e9e3c0432544618d8a02d41f483ed015a34fc20884cb01de0614041805b0e3a117c2e7864b0caa11841618cfd146f0fec68c446189960304386870f0f321e6c3bc874908c11c761aa8d3f099603bc041805b0eda1dbc3cb87930e221c7406082cb19960dc463f8b4f1f75060605a86c507da0d541f48d4301de020c02d8fb1052e332c0f381fb194600fc03886f50f321b8400c8181146d34be05684e71a72104406580d1099603bc0c2808300b606dc18f8ce3059a0304386870f0e221e643cd87970ef21d243b6845f0b9e192c32a846189ea12a424784ab095a0a146988c0b07cf0a647b6431f80b61b147d88297199607ec1688efb194502b605682e9058203740678565063e3e7c6918d250946129c254840b200d0c7e05682e705ba0b0406e80cf0ac615940dc81850106016c18f83e71d12128c25384a90816105c23085cf0c9219547688cf71a6e34bc07684d91e593b460dc808300b603bc26780c10e1a1e64493c77909e911860dc808308c233dc69b80ed09b20942230c1b90106016c07784cf200e324465d43e780b634f465f80ef099e07bc06086390e1e1c443cd87970e921cfc143823b0b621d7a18fc0ad05c603542b281b9124d02b60568ed8861b0c341fd83e6815b0614056856509ce138c69a900f1e9d02b6804831f059a40742b281b9030a020c02d8fbb1a7a040407784cf01821c3438787110f321e6c3cb86f50ef21c943a4876d0e7e061c056864f0ca619542e7901f1a6a404c65f835d03de090a056cd3d01de03440658461015a0a0218fc5650372020c18f8ed1011e138c01584a687930a741e4501d80ca061476882cd201215940dc808300b634f407784cf01821c3438887990f2e1de43b6873f203a193c32986550b9e407c69a90131ec232fa80fc4cf01de016c27c857108c5407604185651a7a03bc0dc805b099e0304387879b0e921c9438687990dea019405a80d10196118414080ad030e03fc002900580de3cde0af815688c3016c23040ad83361b2414c8f37014e02b402984be9e6f1b2436284c3180a024c52a4ed18aca06e4041831f2032249e8028ae4863f34f42679002830b060c0bf8185063e3b4479b82e9124e34a279bcc33016a1b144938d2907da0fa41aa83ef1d8231fa780c65506013b4676880831e6e023c27184a3094e12a4205901d05820ba46928f011f3d407679b900989c63b6279bced10aca0c7c0c2817f016a1b147dd8d2305d20fb41f4835507de3b0463a4ed18aca))))) (q (q (q (ReplayFast.packedGroup 6 0x34d2536c0ad036e020c5f8856714d92fc605a8eb5197529b616a805b018202d4774808d016a1b1414982970532079c0fd8eb50e221e5c39f870d0f321ccc16a805b193200fc108823d04760c9453646e785aa06dc185c08300b6030405a830b1dd2023438687990dea016c362829703f61b9c643430b811a016c05a86c50bb2162c06e829703ce18e20c0c08d0106016c06080ad016a1b1416b8fd30bae0a4c14b829903ce060475a8d350e1e1e6c372870d0f321c04041805b1932300c01f830a8303020c02d80c10e1e1e6c372870d0f321c045f8803f1caa32fc5fa84110301395602d87e897e31c3c3cd86e50e1a1e64380808300b6326c5f88411007a06060c08094964f0b5404181b700b6030438887970eda02d466e8ca915023ad466d4a818bb234bc66f4a37815a094405a8a3714c33ad44ac4a3799ca02347d883c509ba06dc041805b01821c343cc86f5128b023405a805b0d8a01c401e803f0b16303465380dd164d17ae38887970e7e1c343cc86f519ca02347d88ccf078a137405a805b0d8a17ac16b81e90e560a5c11d815f005200cc1aa835d02aa30da3eac35d0fa924fe49f8d35099634da49fc4d3099a34f2401c2c705a232b23a5c2e31f090d7e02d86c51976336c04682e31ecd094605a814589d2162a056c0ad028a0d7c7448d3904a21d2c2468d29075218566a48615059e136c041805b03de1fa62ec8638891b1d2c04181b7075635242468cfd1a861d7e36386c90d8a195c3318a80891b3a246a48d3909b60b3c02d80c10e1a1e6437a87110f2e1db439f825b1a920b3c69c84db016a016c341867b0d8a332c2f681ef0bb2090c401845f06aa0d740048c3300de057c0ad4251815a05146a4835f1d1234e426d808f0106338c7d88ccb05a617643af848d1a5206dc128475f828a338c076894505ae33f2128ce8904a234e21afc14506be1d2e076874b19f91c7e2f686438bb229ca2ebc2d71fc90d7e0a28d3f06be175c694461599961fa400545d7815a051405c85d3816a1b1416d8a3707d1123604180b500b61b140468fb105c2332c14b83ed05a6079c1aa823b0e861e2c38a80c1075306b463f435f815a05146a4835f1fae3ef4671435f828a332c0568d4909ae020c0db805b05aa030438987930ec2159c1d483d51ce60d7c1ab86130ce10ea604181b705aa0ea4536861488271a9433843ad811a0b5406087110f2e1cfc3628ed305320a540f386390476175c2e9871e86173c8c04a848d030305f400c41459e62104c0568181028a0c2c69582cf202a06e4041805b01821c3438887150f321e5c3c587790eda1e541d6800b19d63e7c69285d18cae174432143ad815a405404181b9082606040a2830b1a560b3c02d80c10e221e5c3b6870d0f321de41d68e551d121b1c3628a7d0ebe1746047805b0ac618cc5304563811e016c49f43ad810606e4167856302fe0eb42e88e559a4a2d3e77a8d108ba30b6402d80c10e1a1e643948e89016a2d3c2e8825094c313e427a85710952117420584a4861706e404183ab061603b4077825b19ed0c2e166901500b6030438687110f321e5c3bc876d04b60c2c530825f1a2129863628a7d1d12023c80a805b0d8e1b243318a810c66195c678893f88c2118c20585711eca1292185c25f1a3905162098181015a0514185893f01da03bc69282db19ed24fe056818108260514185808f01ba129c20582c1202a06e4041805b01821c443cb876d1ee602b4695805b1f3e3d7465a430b9d1209e41e283ab05d619ec34185ed0d8a24fc53b8a7d0c660c2c54041459e62104c0568a6103023a240a28e55202a020c0dc8d2b059e016c06087110f2e1cfc77280b91969395605c8d20828b02b480a80830372104c5308d2b059e016c06087110f2e1cfc38687990ef219ec0c08e890d0617b436386c51caa051453b8a7d0c663ff43afcc710b4a1d7a7fec5d90ff231820a2c08303720b3c02d80c10ac605fc1d681451ed93df669083e907f6342272ace551a6d051638687990e5202d40a28b4f969e164c6384f6d816a1b14784ccb51e120fa20a2c7110f2e1db42ec81449eb70d541f64e55859e02d402d86c5198634940f785d907da0d541214b4f8d8a34841f483ef03c631c2530c0ad0cf6060474486830bda104c0dc80830d8a0eac1668a6114ee2d3c0778e54969f1b1453e867b1d121a0c2f68a770c662a0436386c90cc6405402d80c10e1a1e643bc8b4e9e5f105c796c0f9098d2d3e362867b1d121a0c2f68a77202a3cb42ec8b4f19853cb61388d08969f1b1453e86331e5a13e2530ca6101de3512530cccf03de0b34047901500b60304386870f0f321e6c37a8749050224fc67f8f1f053a105c60684b9094924fe1388d1c882702d43628413127e3f5c7ce8cd705ca0fb41f4835506e20fbc60e8c650202148c760817f14c124fe05684131a5640540dc8083169e24fc16082e105ae3e7c65a8ceb0bb203b4128493f969e02b42098d2b030202d43628945127e137416482d307d232b4784c3fb196124fe04786c5052e00dc25284a905260a6433d8e890d0617b480a81b90106016c060870d0f321c047918f0909723f9449f4e559986176469b4d2b818a34aa5a7c41303023a2405690150372020c02d8ce51952335c1698b4f128a3df472a4b4f815a339465482d31f3a060404780dd0946) (ReplayFast.packedGroup 6 0x11ac5b486330c1a2dca5aec70f0f361ddc39281b70992032c06880ad01063b0c2f58495075612a425584ad031634cc606819b00a602a23e6c70d0f321bd40fb471981ba034405686830cf61b1469d85ed14d62dbc5b483ab0c66336c75d8b7286c306dc26480dd01a2020c36284e309ce34d465d82d101821c3438787990f361c0439287490eee15fc24a800906c2336c2eb829318060a6404c457f85a2032c0688083095212ac2568d2d1806175c0298cdb0e3202aa17dc0ad0d0619ec22c857f1fc217b417d8cb51e5a34aa17dc57f1fc21374266808300b606dc17d80c088b73ccc2568ca90bae2fd217dc05b099a11647f087110f2e1db46a0870f0f361ddc392870d0f321de437a81b70cf61a0c2f680ad0f9a0bec04784a3094e12a420584f51e7e118217dc6c70b4a133422c80ad0106116c23082fb0bb2126c6658c610c661fe23e6c6c70b4a02b43628d49190617ac2c987cc88b702b4041805b00120054208845b00de062463a81d516b9350622c845d08c6102c20881f505f635022bfc459015a1a0c33d857f1a5232d40dc8f231a563d062f68f2d8bb22da2791c0dd099a02b4041805b09c6348c2088f230cbe34ba791c76b0eda1e6c3cb87770e22125406084ad05962bde60085d719ad15fe26684590106016c0db8af709ba13ac0608f230afe035c05a86870cf604140ae815702da0dda2bfc083036e016c06087130f261e2406e80d1015a1b142bf8fdb063e0a5c29181e71caa306a791c7110f2e1db4387879b0e4a1c343cc87790dea06dc06884cd015a020c02d845d08c6102c0048015094a01bc0c6818909520eac27985eb03aa17646304f1780b61c3c388879b0f2e1c943b68ee908b92bde27181b7099a02b4041805b0d8e1b242d28f1701820b341689003199632a463085d70b26130c5fa84ad15ed3c5e27180dd099a1c3c388879b0f2e1c943b68ee908c2197e2e7865f0c953c2606b86870cf604140ae815702e60dda774c1b7015a020c00a8411031a0eac80140ad9e6202b2762cd2b16cf0ba405a8f16935b03047a0814a830302d402d86c505d20fa41f6864f0ca60fbc1aa86550b9e178476289ad197502b605680b50302162a593c17b0d8a06b45c98c6f127b0dc41f641f5811e129a0c0c1f5015a139427481811a4202e405a80dd0d8a07d405684e51efa06060fa80ad09d2060469280b9016a037436281f5030234943afc3e907f634420c0c1f5015a13a469584e10d8e1b240c0875f0cc624f40058d2319d6185c7cc493d815a13a436386c90ebe198c0fa8d2b03020b3c27084e50992020c0bd805b0d0619ec36285ed164e185c49e80c1030629f2593c0b500b633cc17d8f68927b1c443cb876d0e1a1e643bc8d2f0bb22c9c656475f84b607d4056818109c2037405a86c50ebe24f469183e907f6343249ec0ad09d219ec27286830bda07d469580dd016a1b1430b8a730bb23c223afc1f5015a13a46958181059e138426480dd010602d402d86c50306030438887970eda1cfc7b681ef0bb234bc1218f5b1a45060605684e903ea06043af8fd70016335a3afc0ad09d21b1c36481810cc607d469584e5099205ec341867b0bda1c0c1858183127a17643af8cac861729541854a818cae3b4a52ac2c905a632b2381c05b00d6334465485d91ee106060fa81811fae3f3c66b418183ea02b42748d2b09c21394264808300b61a0c33d85ed0e063ba452a81810bae32a41698a8116ce1c5a0c0c181035a2fb252ac6c9012212b42618a549dd30bec49e4a558d8a2952381c1f5015a132406e8083016a1b140c1817f1dd21c0c0c085d719ae0fa41fd8cd4830307d405684e91a5613842648bf703022fd2774c1f5015a13a469584e10992337465f818185a60602381c03d095a025c381879b0ef61c9a772c35d13ef185c4fb4cc789ca34da0facf3103e9326603382d901bd1c7e69e8d450c2e1c7a603cc070bae337a38fc4590d0619ec362871f198507d605680b51e0e07d25f8c08f094e105c01584a30d920b6479680de83eb02b405a81f50992162a173c2e720251b9e1f88a48850b01d437581e483eb1b9c05680b503ea0a147de8bf099230b647ef4a7980b640322eac4e509d234ea0fac6e7050a3ef40fa8631075634f412d875f19e507de02d8cc683eb0a1422c86e7059a020c0db805b01821c3c3cd874903ea32fc17d8c9083eb18c433d84590d0617b41d582cd01061b142b38617050e29cc0fb81f50ba90a160568a79050a350462ec4e90bc70b9c2f14a7998ba1b9c1668083036e016c060870f0f361d241d58c99197e33cc0f78a790501317637382cd010606dc02d80c10e1a1e643bc80ad016a3b9416c82851a8213a432785870caa34f42c684f8850b1b9c1668083036e016c060870f0f361d2438687990ef21bd41d580ad016a1b1462e87270952123c2568f55100e0a142c58299019613a40558c0c9dcb02b464c8d411ce713a47f04c998dce0b3404181b700b60304387879b0e921c343cc8779075602b462e80b50e4e123c143858b03de13a46674c5d816a162c51bc4e91a891c9e39384f28dcf02b451b86e694c3133466f4a37816a3c1a373c0ad016a09445308a3705aa06dc056808300b6030438687990ef21b9c7eb825b19be3344593c65718b929b605a858a8dcf28dc05680b5164e1b9c5368bf19d6a)) (q (ReplayFast.packedGroup 6 0xc362c5876a818b11b469882fb016a0b6436283ed06e20d541f48ef5078a03147eb80ad184a34ac688864f061a0c5c42c827d0f8511b606282fb016a123423685e30c7a34a475a8d208c7b3f5c05680b50b160f4e3628d3919c6352474483ab07a634fa236c08300b6031417d82d9091a3e9c0608fd7015a11b4416863c891b031417d8fd7015a020c05a805b14ca32447c880c10e1e1e6c3bb848d19ae34ac6a08bf11a451236387879b0eee0bec7eb80b50b1602b40418d4919c612346a08d3e9923324417d4a65818a0bec7eb80ad0106016c2368f9101821c3c3cd8777105a335c6958d411a46023c792482d8e261e4c3c482fb1fae02b45324615895a20b2236c2fb05b23f7c062c2fb05b23f5c05a86c508da0f141f68ef5164e0d541b88615166e0314612c08300b6335416780c10e221e5c38d8c251f9605846364b3789ce342230ac46d05f602d416c86c507da0dc41f483ef078a2c9c77a8fd7015a020c02d8b37018a331c30a84e11a620b3c060870d0e1e1e643cd87290eee08d42c68d4118ea30ac0b081e49a8310447994d3388ba0054208814f185534c617d8ef51f7d185630a8ce2998f02b47a18b3c966f11b417d8ef509d2346423682fb016a0b6436283ed06e213a41e28b271fae02b4041805b166e331c0608d1104fe2dba688c6c514d5331e271846d05f602d416c86c507da0dc41e28b2700b61c443cb871b198e31d461581610202148c0a54cc78e221e5c3b6870f0f361ddc38687990dea11b417d80b505b21b141f6837107d2032c06880ad0106016c2088d2f08ba12542e78523095212b43258f5517ce0c5c0554b378d8e16946328c1d0b26148c59b463d99ae34846958e890c7a348a5ffcfd714cb1b14535857b0756164c6324935831a001403848879a423f8c66d476b836e06e4694446d88da0bec7eb8cd51a061d7e05687338d8a3f8a236c25705f50d8638887970eda1c3c3cd87251a5e11847748d2285f702d417d8361099211b47f080c5202a174e26d8ebe88db1324266858b16b90d862e9836105f602d42c5846c86c30d842e9c2fb0d8a0b6c05a875e86c30d8417d86c505b602d41f483fb08da3ad4684446d8e661b1c2d2846d0ba51cce05a82db0d8a0fa41fd8c6c88db02b4235c59316c10d8617d80b505b61b141f483fb06c206b4636436186c20bec06286c505b602d41f483fb196202d417d82db0d8a0fb41aa808300b60b4c2ec83a886c302d417d82db0d8a0fa41fd83611a210ea644380c086c30bec27483a909ce1b1416d80b507d20fec1b08d08875306e41d4436185f61b1416d80b507d20fec65884e905f61b1416d80b507d20fec68c82fb09c61b1416d80b507d20fec04183610596197c68684111a5e1b1416d80b507d20fec05680830ed61e6c3bb8495095a33542eb8bfe86c302d416d86c507da0d5402d80c10e1a1c443cc87970ef21db439f836108c2005c12143618c620b6c2e7864b202219543fc42fb85f6349405680b506c213242c584c908d640546a484db09ae11b4699446b89923f821b0c36105f629b405686830cf613942748a37198e3d04661436185f6330c0db808300b60bec1b08fe109ba030405686c508d635147f18e8908b206dc0418d430e662b9416b8d308e6701a405680b510c61ccc06f82d719bd1cce0bd80f9180e31e40d485eb833a24d2235c0ad016a1a0c33d85ed1a663cb42354361836e0bec056808300b61b1406880dd06c21374060870d0f321c0437a873314d60eac66f8c071fa60a5c149803d193e008401981e705321cac108809502be0d140cd813488d702b43628fe30bd50d8606e81b705f6020c02d84e309ce34f46618d3708220b4406087110f2e1db432f845e85f70bec1b084c914d90d861b08cb505f602d42c580ad0106139427484e11a4234ac69185d9082234bc235876b0f9b1e6c3bb436186c2132426684d109963f84761436185f602d41b0858a8e4f023416b80de8aff023c251445b80b635021b0c1b705f602b4041805b09ca13a427084dd01821c3438787990f361de43bb8361197632fc667841108b61c9a1b0c083036e016c060870f0f361ddc3a4870d0f321bd433d84e90d0613942f684e101ae02b41b08d350afe07de0fb849486c3020c0db805b01821c3c3cd87250e1a1e6437a80ad016a1b141b083ab031a299407f8005020217640378f37186d0d8604181b700b6030473785ea85f702b4041805b05f60d845ae87cd1a5234840dc8e891a463f8426e8d2b01821c3438787990f361bd43bb81f708d52d7626784cb0e111f361b082fb015a02d47f084dd1a66020c0db805b018202b436287cd1fc63a2403487130f261e24387879b0eee06dc0568083016a17ac5ae857b15b6163c75d82d71a62300c24a84ef16e53aee5728ce1092a11dc2558cd89a671a0c33d86c51a7617b45b48a6b16de217c31983ab16e6336c16b8c029a5b016c060870d0f321bd403880070c71300e362808d05261c6618c80de86c30bec056808300b6034406e84c906c234a469081b91d12139c69184dd1a560304386870f0f321e6c380877708d6002438c863d19ad1c6636285d70526300414c84ad013111ae799849519ae12b42eb8c0086c3132417d80ad0106016c0db836109ba0304235871896bb34fc67184950bae12b4605446b815a1f345ae8b6f15b6) (ReplayFast.packedGroup 6 0x1d600580ad0d8a01d47eb85e309ce221a03ac00b00ea02d40c2830d001601d40c280ad0106016c13f8d21196a3a243a582c51a46335c06081ef0e1e29e43cd86530c921c943bb80cf019219547698299053a0a6c6008c9500a202ac05384a90336126413e818a84ff02b43628fe30106016c0058075058e030438887970e7e061418f82e30e96194c2e7835e830b02b4041805b0d8a034406e84e909ce1dac65d8d2105a2030438687110f321e5c3a7873f030a173c32586551da60c0414c814d05260d5476d8cda830b32ec02d8f6106bd01d606280ad0d8a33c4273874b0919002e06280ad0d0619ec36386c908b209fc331807500163b842f682ff1e5a32b203ac185016a0c3413f80751fae3e4405680c50d8e1b2433186f9030a020c02d80c10e1a1c3c3cc879b0ef21ddc1b08d2b19ae195c6a0885b09ea3e2c691436184fe01d47eb8f910106016c060870f0f361c9438687990dea02b406286c70d92198c37c830b86160eac3814075818a1b1c364827f0cc60614056808300b6137403a80c1036e34ac17f8cea80eb137436386c90cc602d438687110f321e5c37a876d0e7e116c2c5836105fe3f6c03280b500b6333c7ed807100ea001c0af8f5704750d8622c867b0d0617b46568f2d19fd09fe0c280ad04fe0ba432786530bee2b6a13fc1850bc602d41868185018a020c05a805b04fe4004060870d0e1e1c443cc879b0f2e1bd4392876d0e7e1c0c1d58cb51a5a3b6c03880750b9e0d54004815f0ca6117406a814302b6309a13fc0c504fe0d8440182c519690d8613f81850106016c060831f20320b8c7798360863f020c02d80c10e221e5c39f870f0f361c9438687990e9e1bd40568ca919ae34b403885cf000a001c324818d047619541e3830084ff03146758cd1203221620c2c0c5015a1b1c36481851fae09fc00586630df20c7c0db876b1a56335c27086570ed3348c30b8b6a863f02b406281851fae09fc00586c70d92198c37c8f910106016c060870d0e1e1e643cd86f50e4a0c7c38183ab0e3b0bfc6954703815a020c02d89348df31b14246cfd914d50c7e36386c90cc63344185cce505ff195c5b9427f830a037405a86c509d209fc3b5893d1e7909fe27184e9030a3f5c06e80c5015a02d402d86c506160fa41f683ef06aa0dac1b8831f05fe0b0c2468b3904fe296217fc0c50106016c06087110f2e1db438d8d33091a346417f8f4c891b33f42918c20863f11646718cdd183a104479585230e421dcc22e430b89c613a406580dd01a20314056808300b60c7c80080c10e1a1c3c1b087990f36173c37a87790e4a192c7aa865509f213d4254830b1a7e34a425683ab1816062c0cd80a8861702b42c7875f1a4e348c255830b1a3d0c7e27184e9030a3f5c06280ad0106016c66b8ce319a23374163841101821c3c78b879b0a321ddc670849509563364185c48315b5061606280ad0d8e1b240c28663063e0c2c0db8d2b16e6195c675805b195a12342ec86f0861703140c280b9018a061418f830b04f2031418f80ad0df21ccc65a46f98106016c060870f0f361c9438687990dea02b40bd8d2d00e217640028d2b1fd2063218fc4dd14aa3b82185c6c9018a037406886c502f6061437c8293052e07ec15f803708b2020c02d80c10e1a1e6437a8779063e1c0c275830b12891c0e25284a9097213d432b8f1e8df3116433d86830bda1b1c36486630e06339218fccad1e1a33fc0f48e54830b037406280b500b61b142748185017606e43b58ccb19fa0fa41f683ef06aa0c0c7688ce28607037406886c5052e0a4c0f382991e35061627480dd018a020c05a805b0d8a0c7c1f68355030a332c67e82c50182241c38e4185818a0c0c13c818509373e041f3c2cb1959061618180b501ba1b1418f83ed06aa0fa41f784e3018a020c02d80c10e221e5c3b6873f07ce0bfc0c28cbe85ff020c02d80c10e221e5c3b6870f0f361ddc05684111a5e126c2e782ff04fa34421f3c0dd00b633cc208845d19d2148c78e8c2086071b1406e80b5063e0fa41f784e301a20314041805b07ce0a5c149803303f60a6438e8a4f058a32fc643803f00e21bd437c87990f2e1da43a98d2f0606173c7d04a4f81ba035c06280b500b633cc7868411007e01c437a87990ed211742918519184233ec0b781568e3b037406886c5016a0fa41f783e705260a6402d80c10e221e5c39f8ed5091b02d406e86c507da0d540688f5319590f9e02d8cd119520b140608d2d0e3a1c3218fc4e901ba034405680830d8a0f9c6658d2905a20c7c6968ce30b9e0eac325860d149d0f9e27180dd01a20314041805b0d8a0f9c246829703f6216465a8ceb192a0b1477d48598c620314056808300b6200c80180c108221c3c1b0879b0eee126c416c5b10c390f9e27180cb01ba0344062808300b64004060870d06c21e642e787790c96195427a875f0952348c67584ad09563b4c60083e71a3d123627180c5010602d402d8cd119ae0b1c0608f170a46146460e82fb9e123382062c0b505f63f5c16c80c50992123442c8fef14ca34ac26b882c94cb405405680b507a63ad469b4859891a1324269882d97e234f2246c4c9099a13442658ec305ce2fc469a40c5818a0bec5a7848c8c7b13a46a1448d818a349405686c51fc6031417d846d9fae337a062c2fb05b202d406281b7164d))) (q (q (ReplayFast.packedGroup 6 0x3ed41b046f98606002c18584dd016a3ed4077845912b2002c62c8c3f189e176406a45d580163cea2e9cc1d1d8231921b0c00b18a10d7e005835f01a202d436285d286bf096c005836106be0c2c18184dd0df10d7e06e80d10016091c05a85d51d6a13841af86171a691be606880b50d8a3edc07784c901ba0344005824700b61b146268c591d123bbc6278fd30bae0a4c0438c3b17d20a64060803f095a3ddc04c436186060d842b1c6c501a2126605a8fb688db185c60e445b99ca1764654436184b6002c62c82d508b203bc26482470d0619ec2f68c3f0bb2116c77784e106c22da222dc00b00b6175c7bc8be886c3002c62c8c3f0bb2116433d86830bda0b5407784c900b60c2c2758c571106030438687110f321e5c3bc876d0ac50c0e00580b50d8a0f4c1818fe0863f1b240458089011e2fa42618615189d0c0e18f800b06c20c0c628863d1dbe3f54617436189ce034424c4303801613a4271831f0606313c69f8edf1faa30aa181c0d1016a1b147db83611fae002c274830b0992032c0688f3105ba3104166830301aa12a425584ad0b9e312c5f4864b00a60c4c0554361801613a418584e30992034479882dd016a1b1422d8cbf06c2313c69f82d1010a11b222dc00b09d20c2c26480d105ba02d436286f9033200cc14b845b059a1c0e1688ca888b73cc416e845a8df3002c274830b09923cc416e8c3f05a2116e32f80d4863f002c05a86c5063e0f4e22d8c48863f3cc47f0800b09d20c2c27384e3099203441e982cd05ba02d43628499063e174e7db8c508933002c05a86c5091b3edc626431f801602d4362831f1f6e313a236cedf033230ac07f81f986ba07e21e9c00b016a1b141e98fd71882116e0458fb687cf3c1437a43d39fc2116c16e800b01a2138c27484e707a60d7c1b0830b05a20f9a22dc0e301de301a1f3c08709920b74005805b01821c443cb876d063e314431e865f1dbe3b5c617435f801602d43628c4d06be336a1e9c00b016a1b1461f835f19510d8600580b50d8a313c66e835f9eb2066218fc00b048e123c181430b837606fc6198edf18ad0c0e043805b01aa03042e7870d0c961e6432a892681ab016c04387171a5d031665a8d2b0d0619ec2f68d210bb22d92005cf31018a002c06a80b883ef016c78040d581aa002c26482e91db105361f88a468017035426480b500163fec2c58d2880171d7c00540ad829a2a7a005c0d50016031405680b503ee405412885d30d8e34ac2038f51190509fe1c6837684a33ca467f41f781aa06045308ae509aa09446714181899240643a5893e81ab031406a81810171061602d8302830303540628b6681ab002c692875f001611b400580d50ebe349206ac00b1a4a002c661830b04fe020c02d81f709ba03040c080ad0d8a0d84046818506be035406e85cf063e0f4c5b7863316e63b4c306829908de00dc14a43d38e1a1e643a78b6f0c663c84638431f8302020c02d80c10e1a1e6437a831f1d850d860c080c5015a1b1c2038f5118c90d7e04680c10e1a1e643a786c5075218e41aa81e7029a0a5414c82f8830b02340c086c503090c3614a82991da50c2e056800b03ee0c2a0c2c297030a0a4a185c67b0d0611642f68cc31e5a351213fc1b7035a31ba0fbc1f7018a40040c0800b015a1a1c33d86c70d8a330c69281ef036e0eac185829b193e09ac1bb8403029a291a0fbc18100161b146618cdf1a4a0b4404682e3052e0a4c0db818583ce0a6418541818016031467b400b8016133426884cb16ba0944761407587560d744f9400b818a01d405c80c50d8e1b2403a8663015a060417f8075030a3f5c7c8808300b602b400580c50d8e1b24331818106be06dc060870f0f361c9438687990dea05ec0fb4185830a02d418680750302031436386c90cc602b438e80750302031436386c90cc602b417f827f011a01d426e808300b6030438687990dea002c0c08ec3199e0c7e038808300b60304387879b0eee1c94056803b00120014003803d092a06241858c0d0952066c14c80ae84ff01d426e827f030106160c080c50d8e1b2403a8663001602b40c28fd71f220d7c0db831e86bf34ac6908cd70cae3a243b4431f8106016c06087130f261e247eb80c50d8e1b2403a8663001602b418f84e517fe0f4a18fc6c51a76336c32b83ab14d106160c080c50d8e1b2403a8663001602b40c284e50ed602b40058075018a1b1c36486630302061474484dd01ba0344041805b0d8a0c7c6958d230cae2dac769861705320a4c66b431f815a01d406286c70d92198c06e80d10d8a09fc14b829303ce0a6418582ff199d0c2e041805b01821c443cb873f015a3b5411d8355029909fe041805b01821c3c3cd87250e1a1e6437a80c50d8e1b2403a8663015a0c2a0fbcfe90e05061617f8d3a8303031436386c900ea198c00580ad19d633c467f86f91d1233cc0c28a6d19fa06040db808300b60b5406087150f161e5438987930f121c3c3cd87770e1a1e6437a80ad0af6191427781f6830b03140468fb1195a0b540db80ad0106016c36280dd052e079c31c818196de18cc5b94075801602d4362807505d20fb40c085e306d62cda0c0c0c5030a09fc0c08f81058a1d2c65d427f816a1b1417483ed06aa020c02d84e909ce32ec69c82c503722aac060890719b5061667884e70e960b9c0c083e719a1) (ReplayFast.packedGroup 6 0x1a1c33d837f00161b145dd8bad1796161403a40b385ba1a1c33d837f00161b245df8cd719ba32a460e806301f60d7405984e701be02243fa87f1030b130c24787ec816730747398cdb19c6148c2b28a1c801f02cc00781851e75066618480de830b09cc00586830cf61b145dd8bcb17aa2f941d5861714ce161475a85ed0c862f42007c013030a314461c80f3001e3f820c2cfe10166004c274800f030a07dc0cc8c7f01e618f20fbcd3d01e631d20ccc3ab031b159468841859a4a03cc63740b580162ecc0798bd88167002c5df826f19a9004e00982cd059632d2009c70319ad003e2738f6b09d2132479c800b0182003c05a801301662ebc1378c46816713a400580b3016f09cc5e540b386aa002c056858504de34342b28d18802713242738f6b01821c443cb873f01a20b740098f9b187d004e26484e71ed6030438887970e7e13a4343867b00260ddc76d8cb5197e332c2b280ac802713242738f6b01821c443cb873f0e1e1e6c39284e9001602cc1d5801304de08ec5dd4013802607bc0c68cbf0aca332a05ac6c704e21012059c00b04de2f2a007c7130f261e242648cdd1882336c66f8ce318ca15942c985790a320bea005c6c5016a003c181800b05ca0fb41b88fb51725002e00780b50d8a02dc047800b033200d425380dd09c20fa41f683ef06aa0c32005c0b7011e0bfc18180b30176003c00580b50d8a30fc62181f718820b841f483ed052e0fbc1aa8037030a129a0fbc2ff0016310c61f80b7001e02e418180b30176003c05a86c505d2138c1f483ed0c9e0fbc1aa865503ed02de05b82ff001e02e400780b50d8a0ba41f483ed07de0d540a2830d8d8a022c05a819901fe3b240cd8edf06060c3476081bd18fd0c3660981b3186502de17f8303016602ec007800b016a016c3628c3f188602dc0468eeb05c20a5c14c83e907da079c78540b78016313c18180b30176003c05a86c50baa310417483e907da0fbc1aa81f7016e19543a1864f0c961e2c27385cf0ee231446978c4c8607126405a800f061a126418182ff001e002c61f8c43058a0c4405c43038932003c18180b5061b1b1417283ed06d6002c6234303801e1a1c33d8303061a3b7c7a783d39f8a3fdc1fd837a861b03ac0058c388607003c05a86870cf61b1418182c107d20fb41f78355061a022c76f8ec903320dec0cd803301fe0fec14b849b0ba50c36362800f016a0b041f4800b187e0b147d28c428607126417f800f078a002c6218c4f187e0c0c26b8ec48607002c6278087001e02d402d86c501822aac38885d518821e5c174873f1f060fb217fc00f001602d4343867b0d8a0b6c1f483ed07f619d41bd400f801602d436283d30606002c05a830d001e019c7eb835b091a11b4744808f0916002c05a805b0d8e1b2436284a31d863bc46268ae501da06640428035094e129426484e10952030469b86630e121c3432b82ff0f322d643bc857109ed128e04780b50d8a15847db800b016a016c6218c0f1e72316407684db01821c3438887150f321e5c3c587790eda1e5425181f508161174291858b18ad158600580b500b63b7c6218f3918b203b426d80c10e1a1c4438a87990f2e1e2c37a87790eda1e5425181f5006a105c62580412009128e0058c5909b6310c07686c70d921384628866318ae174417f448d89c6178a007c30d001602d4007846d9e0e0c2a007c30d1d12023c00580b50d8a1234181830d011e02d4362800f033200d42b184a686af148c511400f90060c44245800b00b631646218c3f1ec6136c0768d2d0de2003c11e43119d12002c05a805b09c640640fa8035082e3ae46258c43189a3ce402080ed00e21bd43cc870d01821334628430d862211b4181831106ae137424c800b016a31642ea8c43189e313461f808709ae0c3475a830a861b03b4046800b048e016c36280c10e1a1c443cc87970dea1cfc2518c0f06ba0ea411d863303ce0c32251c0ed020a01a4046800b00b6128c395806d187600ec02081fb0072105462544a3816a01a479b435786220d5c236cfd7093217521b0c46d186d0d7e6798cd10c2e33fa1abc3030622137424c845912b2002c62c8c4f187e0d5c0d88c3886af1764043800b188603b402d863903d23e5c61d43118622178c181831106be1264401800b016a313c61f858b001631343a58c4103de091c30c8087188603b402d86c50616315c3798639018229e438886490f2e195439f8ed31db609f4351835714d61584338435f89320c440058c4f0bc60c0c0058c43016a162c0058c3f1db20b8c62081ef09a6021c16380ed048e016c362830b018218e438685cf0f3219243a787790caa0bf4628827d09ea123c5354311860602d436280d11f6e0c421add00106b63342188c00b09d20c2c79884e70992037402d8c43189e314462b8c4d058e021c06a80c10b9e1c3432587990caa1de43fc8c388607002c05a86c507a60c0c05a86c906be0c447eb8fb50baa023c25184a71e5e3262188c35f001602d436283610622023c74484a7189a00d40cc431186c20c0c1af80b51f6a0c4224cc6c501161262188c00b016a1b1462685d500d2023416b82930622037a1b0c35f016a162c33d83030d0611642f684dd06be002c05a805b06160d84245808f094e00d42058eb918b23d8c26d845f11061db43cb87111e6203021b0c0b50df2)) (q (ReplayFast.packedGroup 6 0x3142b384d700be06dc0418d430cae0eb211ecf4b1a9107de0058bb30b0a3d420c0c6c7080e200c0db808300162f0c6568c6904a233fc02f80c519fa06042c541d980be08f20c0c05f18d2023436280dd09ca0a5c67b8cf103ce03cc3f44171811a1b243628f0f0525031640181b701061a1c33d8565018a02b454f837f02e223d40ee81d90af603047ca8788828b1b1c00784070026200c0db80830d920bac0c08145031a018c0fb808901ee037c27286631ed60c2c1d5830d063e1c3c3cd8749050207bc7de8cce85030a04143829b0c2e09b4653430b99ca319466f83f10607195c55b41f7801e004c363840703021b2436282bb035207dc1b5800f00261b1c2038181035207dc0a2858b03de017c1d58803036e020c272830b0f361c3c181830d8e3e34da185c3ab01061d247de8281053a30320fbcc6519122fda0c6c00b0d8a2f945df8bb30c2e0eac3734145801e1b1c20381f9031a0534401830d02890606362835f1fb229f2009c0130d8a0b8c04682930532003c40181b7010607dc65f8cf318ea017c1f880f103023b520fbc00f00260b8c78886c9011a0b8c3628293052e07ec15f81e700520a6440181b70106002c0c081f709d2037c07b83c9178507de3638407100606dc0418371079203dc06f84e70b4a3dac1858cc318c207dc665430b810606dc401830b0e221e5c39f870d0f321d3c11e85cf0c9619541888c7f01e23c821e4c00b17762ecc781805f07e23b521b8c6c718d233f42b285a508d633da009c01301b6036476c436b98c20f245fa41f98d8e003c20381f88027003c009835799ba0eac67986c7080e31d41f886c51495063636486c5057606a40c683ab06ae0dac2b28c7f0792302a1b5c6c5148e256c1f8829d17d90d5e3628c6917f633f40ce8565123906366688bf718ca338c0ce83f10aca24820a6c00b0d8a2efc5e18bb30b0a0eac0a64145875606346654013802632a41d5800f195a1b1c362840718c20fc45238565028a332a18fc4cb0c810c462b28275018b1a1c33d86c706ee100c0564013801e004c40186c7080e03140a2830d81ee017c0db808303f20eac0f7830b0e1e1e6c392874905020a6453a82fb0336062c0c381011f750c2e1818cf718f2350c0788ffe8607132c06080f51ebd0bee031810502d6055a0fcc6c70b4a33446328ce319be07de1f885650b262a62062c6c7001e101c36484c30352051436482bb0d8e1b142d280c5075607e42b2891d14a6298c523895b0126075c5f640c58d8e16946688bf718ca338c66f84ad07e2164c543401380162efc1d5814503ed003e362800f019a03640d580131892313c61f808700be0b447638f3b18b23f4c2eb829309ae30ec5f482990086031403a80e5187103162568c5080270314009800b17aa09bc686401385f61374343867b06060dfc0098fd30bae06a4139808300162eec5d68be517662edc5d4805f06ba135c021819d01ca245c7bf848f1229004e343867b06060dfc17d80128607003c0e4827305ff002c2c28be117661ccc5df85d7035217ac5d442fb9d8e003a17ac5510b4d07e63628c0b18fe350c0ce84ad123507de36385a500161b142c28be117b22ecc2c98a62818b002c05b401384e6004a059c3ab13ed004e0058bbf075602ca007cf93001602dc04180130d8a003c04682d705260a642eb8fd3036e09cc0058bd500162f9426b8bbb00be03120c2c5011ccd060e27e867080271b14007808d05ae0a5c2eb800b0d0e19ec36484c3030a13a4273801318ae31346248c4f175e30fc6288be9030612b41bf8c0f06ba148c5084013801e061427384e90d92175c26186c5011a0b5c14b82790016004c5e58d231a4a2bdc6948d21030612b42b28c270a462bca0c2c6c5011a0b5c14b80291806193a009c0830026003c04682d70d8a0a4c14c82970bae3f4c7b58e73127e06140c181f7197e30ac69a8d3d180a34fc168835d0202148c07482f483ef39cc33d868706fe3dac04185d70d8a023416b829703ce0a4c14c8fd303ee04040fc8565061e02b20fccd431a72328c6058411008612b4074809900321ba438241f78d92130c7dd8c2f17ce12b457d4185801603145ea4183806600a4343867b04de0ddc0ae40c580162eec5ec8bb717520b4402184ad01d201d67ee8098801f1a0c33d86c5001e004c79d81b70ed6348c65a8cd71a563ad430b85ed1a4203142ec818314e5004e0098c491ce60c2a009ce730ed5003e005800f00263cec03a80b70d0e19ec1bf86c50756061465f8c2b06ba27ea0c2c6870cf60dfc1d582730167002c3628bbb175a3b945f2407580263cec343867b001e0dfc66b8ca9183a0d7403a84591d6a3e7451340758d0619ec66d85ed08b628e2009c6870cf6003c1bf800b0d920b7400982471892313c5d78c3f181e314403180fb06ba01d427380df0112061418f4075987e303c1ae8e73189a0d5c62b4013801e02cc009806908b2139c75a82dd0d0e19ec1bf86c900ea03ec06f8089098607dc6918f9f1a4a185460041f78d8a0eac3f38801100e1ff47dd848f06ba32fa009c6870cf60dfc0098f391ce601d40fb826f1a0507de7398fe1075613247b586c70b4a34447dd82fb020232fc69a8d3f03ee07e217dc4c90d8a15947dd8ccb18fe18f4080835d01e627d4060870f0e221e6c3cb87250e36061c0ea814880eb) (q (ReplayFast.packedGroup 6 0x25a04dc0810135116e27784b287f71e5c39b43d38f32314a1b0c79906c10f463cc8774879f1d8c3c643cd8ec61e0a1e4c7630ecd0f063c5873886631e4c19843bf8f261e221dec7930f0d0eb63c9872e86d71e6c1b543798f361d921b8c79b0e690cc63ad833080331bb400c436b8dca00621b0c6e1003101b6075805b00d90d7e1d581b7059a0f3a1adc10100ba3bda1acc08d1d250d5e0468e94815f022405740ab811202aa1a9c08f09410c7e04784a4849b019c1264297811a0a5a147c08d051d0a460468290852b023414a43118d8a0efa186c06908dd0556032815482bb01940ae407f80c601fa054c0890151029e04480a682af01940ab430b8d261732181c6950a2d0bfe34b835285d71a4436142e78d8a0f0216ec6c507790b660458b428327022c0c941978116065a149c06908e10a1e034847280eb122c03a428582da3f9a0ffc69703fd0a0620e8e7a84df019c728426980162f8212ec00b17b909660058bd484af002c5e8425380162efa128c00b1759091e3a38282847b059c0f041f982be0632036cfd100d907de2ca8284831b04140acc06502b1060636f86d082b701940ad41718c5a0ae20a2c2c701e20fc417c40c58c5a12fa060c1b700be0d747e540b78aee3b3c1ea40ad80d211d203ac00f0d0e19ec03a8edf07a501d60078075130e063203ac273028a09bc1aa8075001e1b1416d83fb07d2072c17683c5001616141f98a9a80eb01d400786c505b60fec1f481cb1fe22e4c04380ad1fa6175c775829904de002c5d78bb30b0a2edc5d4810100860674072809503121c0405ac7990e4502b600786c505b60fec1f480cd1fe22e4c137800b17762efc1658617016a2f9203ac00f1fe2002c1378bac801f030468680c11a06003c05b80c1028a021c0bd86870cf63b7c1bc82470d8e100c056849100ea3f5c129835b018a0d6c6748c6d0376017407883f11e6a3b52062c0871dbe304c61081f907e2031203ac00f018202dc0a2826d00e9053604080e70542010c04a40c1801e02dc060800b17aa097465f8269193607a469188031dbe30ac02e835d04761cec3cc874f0d0e19ec1bf8cf302f6091c36386c5080e31d407883f113e20be413e82991d5e3372060c27503ed01d636384071dbe0534343867b06fe021c0bd8247100602b4248848f03f206ec7da80d900ea31a4630835d20361d0c3c587150182039c80b40758376200c76f814d1f1e06040b8807507e2215c76a407597f63234668829f008601d20fccedf1826308460b81b101e20fc476a829905363abc60e41f7810e05ec1238edf00161b1c5e58bc3175a0b1c02e81bb080e3c0c5d981f707e23abc14c8ed509223d42062cfd700c2205461480c506c107de0058bc317660fc40058bbf17861b247c78ba905760a744b140b7801602dc12b8259178d077e01a8454831b09cc0a2c00b178d02de00580b7001e3b7c343867b06fe09cc0a2414d80ba017c60d414582f6091c76f808b00162eec5ea8bb3175a017c168808703620d7405a8be509ae185c5df8eaf1fa6175c14c8bb7175203940218075091e289a05ac08700be002c36282dd17b202d426580c10e221e5c39f81450486079c0f78297177d051616e865e801f002c0078145175e09746234145828a3ecc00741458d8e0514203800f1fae1b140a68cf318ea33741f881de830303c40728bfa829b003c0a286c7080e09847eb800b1786053462e818c828b003c00581f7001e002c0c08145001e09647eb800b17ca3ef45df4145801e0b640a284e91fbd0516007800b028a07de12c8bca828b003c0058145030309645ea4145801e096417f40c589ce0b9a007c00f188e002c13a8bae801f003c0058fae81670b8c329401389ca17b2007c013001e200c343867b0d8e101c0a280b3197e33cc63a805f07e203c40c08d3f03920dfc11e8c2a8167051406c80cd0d8e003c203801300161b14062856f039202cc149817103ee2ecc13a8c6c83ef0a64343867b06fe02b42b38803036e020c0fb83f101e23eac24882510c2607e460d83591405094666781f980be3b520fbc6870cf60dfc05685670d8a32b47fc8a031d06399c4fd80ad02fe24640528a1281671a1c33d837f0d8e101c40186c503ee07e46308c651906304c1ae80b283f302b40db808307e203c47d5849106c2017406087130f261d840fc8617195208f61ae8a0283f306dc6678ce506ba0f320fbc6c506be3f647f940c58d8e003c2038013001607e40fb8bc3195a31a41288cfd00be03120fcc6c7001e101c00981f9029a0eac140823d19060f4463f423d87e208f2140c6c5148e29242b286171a9108f6362835f04a233f440280c4828b1b1c00784070026200c0db8083028a32fc6798c7500be0fc40788357030234fc2c584c90501060663a81b701061b1480a80c1153e292c386817f0f321ca40f185931a790516363800f080e004c40181b7010605140c081f7047a3184641858b00be27fc04686c501ba0a4c63c829901ea2a0211ec80307e208f466786c70d92198c1818cc2847b03c41f881b7010608f426b858b0503017c04686c501ba0a4c14c8ed4847b0fc40db80830b16017c04686c501ba28dc14982991d9907de363800f080e004c0fb828107e208f466784651996159440880c485030c4463f423d8d8e101c11e8f5101e2017c26b86c7080e) (ReplayFast.packedGroup 6 0x1f5615080948f370bcc1fc41bb83761f52128c6250f35002e2b780d701a60194031802b004e09440fa8eb90a46002c4204be186ba11b25eec2a101312f6636c85a497ab07a411d4bd184fa394a5e5c1ef09412f1e106834c8ac700f42b1475186e21d4203ac07504b107ce334834883e307cc0f886708937020c24d47d585a21f525e1c6db15312efe3168bbb814a131a02ec1b500b92ede27f850a976708342e4491d923a01ba39dc017000e1cea5d7c3250ff52eb6307882a8e6f103439b4ba986f210c25c9cd6502c635425b5c1611ba12d9e034806500c636a46b181611b9508c631582310fd31fa417f4b6580ce0194199837a96bb1bec3b7845d001201ba24cc49903b12d3e19d8310968707a459bc2d303b12c9e181813a8ba313cc2e8877c95ef012407b807e95e7139c1864ae5882e0d4a0a7c1b50202053a55bc4250d1d090e165824295570e1c2024a9b8126069254cc6c50da12a1e354838f05d52a06336834a94f316b42e14a758b8a29ce33286b294db06a402780aa94d716ac2e14a698d9a131a30dc6330b62186a532c62d014a0aea0efc01f03bd298e6f28def0c2e37da436c79d011202341878863844a0ada3f8c6d70a9a0baa3cec79d10191ed62b887f08f3b1e743da88968ff71a8c2d886708dcb06b437247f590c615c443647f1828636b23e1c4ef0b2d1f0629985988f6b1b5c3fd80cf019a0fb4202479d8ff61e744ff8a5b0f821ed23b6c69d0ed91f063f8817f011a022c6dc827d0fe91efe03e81788f7b10bc2e147b3891e393a3cec7bd0ff627ec3df87c301161e744ff87b302fe1f046cb47bf8d3e1ac4294817900fa1efa3e0c1430f8129862a1830294b71a7c3594a55864a0d223fdc9ff0ff5294e04780890985293e29b87889497123c30d4a4989fa14bc2864a47891e188240dc4ff0a7214323fdc02d003a0e741c9813487631fec1e3881a865b0cb41d84a378b5a171250ec69f06cd284634b86d0876305fc1d849ff8112022c0d449fb805a03340ae49f78a6e39724fac53713e713fc28647178e2e11721d7c27d075d081610182050d1d27c6347820507850d8602f81e906c10176080805c935b021c26a83d2930f07a4108495b809e03e415680aa92b300d448d8e5b026d251627f856a8b8f16b42e3493f85e60fca39ac73508b924f601e84ad012d24d62b28464924f015409d4187836a04040c34921811a0b8406f411382263ada48ec36b0ded017602e89ac923716ec48cc6ab0d1d245e32b8300922b0704086815c8ff3137c3fc49078d520e141754887856603e4055485b87ae0cec16e485985b60fb242bc4fd0a56143240ac5ab0ce120462d585c4900b0c3c2044803844a0bfa09fc6d70da104e609f801f0271200617083ea8ffb0e8417547f9883a0c323f6c6d30da1115e0408085054f0834153444f889e008c22b47e98d160c2a3f3c33507851f4618e84008f371b6436847998db2169a3cbc44706151e56296850c8f27020c04387488f2319bc1d9478d8db60c74204478b8db61b423c4c50d0cce1ac23c3c1dd0b351e0e21485c28eef16e42db80388e330c1c38c47758ce61b423b8c2f305491db629686b08ed71a7435847698d2a1b423b3c1fb05211d7e04380810ebd1d9604380850e951d8e34c86b08ec30c3c201475f89de12d23adc083010206860eb81a08e9716b4310474989fe15b226bc08709ae0f4a3a3c41508ee39fa3a1c05301510f561d583d48e7f15fc3c881f48e77117c39cc3e700e11cde020845f0e6b0f9c0374733809202a2397c62d09891cae06580c90c9d1c962a885a08e47071c0ab45e9807e01c22f3c0350212042c05685e70bd21a3a210c421083e1a3a060c35d01823bb411d435fa0160d7a38fc6ef04751c7619982fe88ff11fc03f471b899e0f4a38ac03d096201bc389cfcd012d1c461e684f88e1f0fa4386c3eb0e130cec1e1470387b6037a361c1cb0d851be609b813f02120bfa379c59509e51bc6206845c8ddb04140ae46e9806a39fa373c41908a51b9601e819d00d9175e27485d68dc30dcc1b7868e8d870ba473b467589ca0a1a32fc91f092613ca321c1c7096519062ca863d923e1bac0f0463989ca39fa30ac4b1012d184e2ca81e0856b0ad436845eb8b22146c0f08fb90295178e01982368baf0ba432845d58396160a2e9c4150159174637180708b9b1a5c34883a48b0b103422f457b838e056a2bcc2e907d115de3bc84f289471b8c48f441b882a114a123c29d058602142518007048d106620d84190d1d159e0dc83d28ac701bc3e8835a8ac30ba41f54521864a0d1a28bc2c509bb039c02182a1094512ce082815686fb05841ad437586ea1a041be44a7853212a405544a59ede117a0fbc05b03ed091e1618246894702047a444a180be18e21d4c05f0751126e0728f7e81ab134c06a449980c21bc224bc0851f91125607784f2891b133c3fc44758ade296a239c2c71e4111c63628e8c88df06bc290446d835e3d1a230c4cd08c1002e005858480e3016c038407380b601ca037c05b00dd061e04181868477017c11d409981020262141c08505050626041818888bf018422f409581020252235c087092d1176030845c88c70184231418b8106062a11fc05f047d090e02f82428483017c120414f80ba053a0a5c05d0295052602e814888cb021c24a40978102)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa2c015808f16ba396c5394a7d98561dac6124a73967229f46008b5d0d2a1b1436886df14e61682600cb5d0d8a00ac13c8c1b0d2a1b4436c8c011887122c3a58c4196f22d347278b6298370a2c0478447020e273601c84251399300634a86d10db226ba5ddcc4116dd2d7600f80230326036c0fa4b3987722ce40fa80350046105c181813502ee131c156840094fb29f40fa8b3981b62c6e083819294fb008c20b8a7c962f0e1c1ba4a738a8e29ca53ec3030a9a29ce083813494cf14c472e49d7855e0ab413b48839d5a152c09a42df85be029444189b1138a275675b81a8938b00cc01a829701ba07d24d8c0d901b627124d7cb6f0916310a4a1c035004604ea444c60b1721220e16f8883076609e42458c008cdf19bc2b648839106122c5b78c4116fe1adc29485a0805700ac444488387661b1444186c5091631045bf8ba310831a444204883962e2db434886d10daa2d7c441852b167124362958b4a889705ec3a443b385160ecc0528bbb0872112c444c0d703e9112e0478439089600e40c881a8876709e42458c1a85bf09e424583b318020b7c1d98889128609e44868a7c91130b7c44483b2921f14a4286490d82fe3eb2444c36314cd0ece16f83b30c02122c5ae43b384f2122c444890f0e960ecc4d789d502fe2432487c9b113ae243c0bf8748938b0a5c01b81f485bf271413c848b05be2cd45978a730c410b7e16f89c504f2122c6008b1a8f2b14b456942df89160b7c3ca8b5d93d627b45ae85f1137931260e0810d0325311e31085a90cd619b41a5850f041210a418549a79cba269a3cac9c504f2122c3ca8b1b165d30a6271864e984f07cc35949c5985218144e24c079c9e2d624e2c6d50dae09e42458c47098e02446248c07184e2712624cab312862dfc0d2c1d70349311e2458429189227143a58c4716c53126597842916de311e27f850e98872dfc620ce4f16a930be27f8be498531a4454c4b1d965e215c5aa49178a72245a16fc2df126524ae18986628f1714c456142df89c6127406b83130d8a1fb43c5828b011e122c33186d905be131c05180390c020d0c048827912560c441e28a8f0f2b1d2c3ca8b24951f2c6c547492b84f205ec495479596c62d3427f879496372dbc27f8c2885bf12e416f82bf00b230ba4e6c30b055e131a499c1f5126300d4011813c925b275c4ee8e4f13991fb634887ec925724b43a58aa912622c6c0d0892a9263068c3a48930925b2acc499892d03422c72499c1a30e9224ca3c5c2890db60c5c61f81f50056105c62084c7062e30fc362808f013e037c3c583db0cf20c42620c3b9080d30fe2718be88ddb1bb40bc413f8d2204fa61dc63316551ad634e86b48f2b1e545c84c3983f60c2a61bc6b118671a744e84c2f8c1a114a615c74b172130a65aa87951745309e42b8c258e962d32220c441098d2a3e58e892d1d322a3a4fbcb9116f227dc51a4c2197462dfc4fb8a3c983727ac3a589e4982f112c609c23306152f765ee868e981f0c5c5f44c0d8896131a605c2090699301e3a58b7898031884336834897bb16a43104b5d8c36279a4e2c74b16490b7e2e582be833f075c0cf420184020b7c14b49878a6e14ac56b49178a56232a46ec53111b921be437858f0b2a31f2444c9c50e96271a441c50d10f719bc1a443b38c4219b42d683b3135d21c672e89aa90df31ec2c98d4690cb14dc4f745d181de1742425c53d0d6d20ee0e4815c8bd706cc2f5464181de19020fbc0ef03ed20be0778b5c905303d448b423d81d608f21eac2cd07a9030616880c08bcf139c2f3424781ce091a06ac0ef01a920960218bdc903f00fc4c3461581d2185238ac0e90e29125e1668496891b03cc246447381e211ca232c4cb08c91fc60e28b968ecb07140c9456187421fc212bc1cb0ac1065e0418087189e3a24626808518823f5c61f901918b21a0c33d876480d31b140cb8035032a036c0fa81c3001d002e069806300d2095c06b800b0b1609a23eec33505b904560e281148fb7071416c47cb809e02a225ac051046d12662ec849888af020c0428fac854b0a943ed8081010a115c44484b50c460a9c43744578fb60a9422b8087010a17e444187a78b6218823b2c5d90bda220a22bc4570eca12a43178087010a18842d887dc8ecb18ac313876510e112d644486270f950a963ed82a508ae1b343af8865096a169a30fc20d14e912d615284b5107620942a887a71492212a25ac5290a861514414876b103d0a9622b82a50eca1f4c315887a854b021c042861f010e020404282a50cae12d222bc4570c5220ca22bc87b08ae3004316882e98070cec1bb4c018eca1f2a417c765105d1f7e2a282ea8fbb17cc44147db98021f7c31187dd0eca1f6a600c7dd1802220c3b285f30fb530063ee80870c352ffe19a83108e77138c171864c89331cec24c424383de090a5fdc05502792fd621785c696532b9c3198aea96072ca42178b02822b045475b473381ee1cca5f8c1c503292fb62de803897d31b6c3314465881e12ac2324af38bc22bca1acc20106b12f9e1028296972f13842c3464b821a2e5a324c64901ba192a590c52f0a6614d4590404d809a121403f4be5864a19c259bc5d9166d210636a86d08fab1cf411d47058e02025a26ec1bd0a46052a1fdc2a103d20b1426e87d507de1c141fd887f130e08ec1a283550749) (ReplayFast.packedGroup 6 0x303a00cc01905be2cd21d9c3eb05b90b7e00c82de874f140458942df8bf23acc595427b9cba08344a9401980321b342d2827a859f10bc5db427b84f60b7c00c827b0c4a189c311848b059e15fc2fa80db01ba122c1d3859f09fe10b45f4860912de12dc5098baf16090e9e1d98b7884f70064312862304f6006431386230c4a0e9a2f8c5ad17ca25421d3c48b0afe037418f803705220e9c42d89f70b3e19144fa85f08c8b264425b8afc8b3f262c25b8afa8033182c00c42df8c122baa15ac42f157900665ec8019056a180416f450b8b7230e216fcb8b13d6266c5d1864516fd09ee5b7827b17150ad6300801917160b7c5b7827b97462dfc58384ff0a6e142a00cc60b0c02006415a8b5d0db2167c29485f904f60cc45c842b580321b643c4892b09c61cfc05282b48f131b642bf83130f1110b621682790e9205ec38782e68f1f05ec13c83c284f7122c3c786b10cca1a6c34f862104f628e23c7cea716d1006630080188bef092449640198032122c2fb878f184e2e444d08c2b041a09e42908749148605ec384478f96c22dd45b1898b0c8b14dc1068e588bef27944ed89ef0e962d0413dc279067609ea1d3c57f01ba0c7c01b829101b6023c24583a70e9205ec3878e968be32e444d084b716150e9e57d8b63096e262a167cbbb1295006600c82cf05bf0ad416f82aa859f122c2bf84c9059e2e44585874b04f2220a167c655074e0b3c5bc8afd16c213fc285844b8a5a2d1a167c3b3053214dc3a58ee7059e3a9c322878f10fa3f040f58e5887672d8c58084ff1cce15c45a640198032244c4f289db13de278427f85370a1626fc1d982ab8626299200cc601003105f606e80370521006600c817d13d62e2c5e3899a82fb18040cd82b500322dbc5c58b0709fe10bc28740198c020aac0cd817d056a00644448a37041a25bc30489a0866328a44d042ab984e00620bec57f063e03742718037006a05f41488b4b01b603740cd85a882fb0c7c20b8425006a15fc27180db01ba00640cd848b181e16a413c874b02fa0cc43c482ab061630ac2fa86090f4e2b82216c74b0f4e2e1a198c48b0da6311c615417d8916066c2bf84e3181e0c7c01a80db01ba16a413c8417084a05f436c878905560c2c3a587a7170e17dc571417d84f2122c62386af04f21d2c2f840199672122c00c83ef17ea16b43a58b3f04f205f213dc44b078505f64ed89ab09fe1d2434f867102f60c8c1e1401983360e9c2458bf518020ad400c85f7137900664a5874b04f602142d689db0fc6279c27f87490d3629f4338817d146e29e4198820f085a0062600c19b091615fc18f80dd01b600d43a582790b53064c2d44bf58c0227922d4c5a905cd2fa619d885b07ae1aa41c5835906ed2f76354838b06ed2eee4df84b713c92dde355837a96bf14b45674b5d8c1a26f25a5c31d17d12d064f0853710e12cfe3a5827910b626da59cc60b13dd2ade124827e951f08341a34a7d8d461aca028c051015d29ce4bd8b251453083451b44b7885e1d2c25b829f17e928762118ab6939b0834290493386760f5c188492d8d56300a486c2ed057123de52a8a2c8343075c1e182dd02f60f140d083f701220bb415d488397ea0c4c10482b890971b6454c478989c6198a38cc87b0a1d17c613c87190be224345bb47198f122ddc42b8b4a8e1b13f4285c42f0a1517fe362833b123517c629b852d16821d2c59f42b58c020ad22d4c1930e190ad65ec82b4893b0c942808670856b0ad406d8932862b2a7c7278a96856b1b143f682df056a0c5417383c306760fac18382b9041212745978a37164912766108a3713ed0c5636287ed05be0ad40c9834305ba0f1416f8a8f06260ae4104860d146e2b8a15ac6c50db60c5c15c82bb187e0ad40fa8679006a0f0c16e81c303250a2618982ba8303032c0fa409f813e00ac479828b027e14545df413f811e396c181841701fb047401c409f8516023c01588f31cb61a5436286d104f2122c04f8447060604fc07e8a690a8e0abc3cb85a90c422e8c5aa8e5f120503f604f813f093a03f40c0413f8516023c01588f31cb6111c425830281fb1b1409f8a73013e0a2c047802b11e6396c22383030a520a2434a85ff01fa0c5453985f1013d17fe362813f09162e145ad8e4f16e917c6362813f0d2a0a2c047802b11e6396c13c848b110617c41a1831107ae1ab45ee41cd8d3e288a07ec55d039a04641da8039084a03f224ec28b011e00ac4798e5b088e0c0c36287ed0bfe157408c89cc813f1b1413c848b013e127442085a10a5229f224ec09f04f2310a0c0c6950d8a060204fc6c5013e21042d085290d6e2e8a04fc09f0d2a1b143688b390dbe0c5659c871914e60a2c047802b11e6396c24588f715d507360478311068600e424e816f02ee0734200831501bd23de2a5888306860c441e283d7125a2e8c5dd88f7168228a4192814314392ce638c884b8d2a1b1435ec6bd0da11c66145808f005623cc72d8ead15d5027e145808f005623cc72d86950d8a1b4436c86c50fda29cc145884b17460a2c36288f30fda00ac047860d0aba027c08c8038813f14a414486c50d2a023c212849d02de05d404f81cd076a03f63b1868e813f037c38c809f01f923ce22480a3098d212e015808f09163ab41818449082e00e408c8ba310962dfc7278ad290972d7c42588f294e7)) (q (ReplayFast.packedGroup 6 0x2442e3842909810a9e24889da84170a9c00c820b02f62d347e38b62854f0a9c105817b07f2048c24d89db1f8e274224dc4911f8e28a45aa449194522dba153c20b02f61b1428383f907960a9a1fcc9831f8e262a1e5c3cb0f36077447a8fc711e10f2e5b98fc716b10a9e54f8fc7152d082e35c82a70032048c362850709521a4455489e5171e2e2c4ca8877169a2d8c2b885010ad615a4248820b136e28d2105c2f30d4a2f94290893f07f2186410583cb09361dc235cc2a702461ae436285070d22265c4dbc33b0d52049453e4997932e2954520895705e6267e10682a9012206a24cbca03153e2a5c55e8ab28d7716b433846b993a2165e092885713910a9e153833506460d2445889d10a6615d44db8e9d11610a9e1538311078a006450642a78fc61b1428382a703521a444f88033004211c42cb8a67164e12f435c8a988b2f1b1428382a70d221aec4f845078c4a1fb2153c2350fc600dc01985070262144430785fb0b2e0f0c13c81a901220a9c4cb899b133e18cc30e45978c92165c2ba89eb1c96279c4f64a0d95523a6c47e49e78c66279a4f8c6c513e21f8a30ec5ad0c3926ee305862e92db28344b689cd13752af62d68ab7864a14042094a7d8d8a1f8c1e1803314f92a0621080ac94fb00dc283820494cf0e6c0ff49af866a0e5c4d749f7835227d6027813a9357274445889ab0aea149a4efcac30a6623224eccacf0a5e23324e5c48b097d26be23882fe930f14042b8852692a720040638a6c90030f0c4008310925b18cc3c448ad95fa22b45b040198c0a0062495c6cd081124661f58e9691e713841a940198c0e0062457c1dd07f1006600c8af0915b13fc730401980321e2c35b48898d2616d448c48838c520284606402b819a00aa012c08b004a0b9a425c06302f11e9e1b382dc8cbb19744c3857311ca2c84589478b8cba261c3c58b348cbb2b145af8b848c471ac4304c69f0d3628e2301c15706e917fe2dc821d061517be28085268b0f04942c389df139e14cc45745998b6218cc30e4597914e14cc4dc40198c0a00622bac9db0ae2274200cc131024a00644f785750b0f161c4f04263880a098c20345878a7a14c445545758d6e27ba173c31105ce02341b345738a7a14c4465445b919a14d45674443888638fc2ca8dd8888716442c78dd486d3375c71e85931c810d9e1a08343007107c635881db8d3a1a7c50f40198bfe188c00c844315b607c4221844708521b14578858703b615c42808e67158107c62218aea83b7116c2238af48033188c36280190b322bec5ba8587167a2dcc277812511ea14cc5b78b3d10c2166c2cb85730aea07740ed8a9f17d2289c19286a502860d9c1b4887b05a207c43fd84a08b33166409285ef0a520c0c27d860916b6180c56c46098ae214cc73388da8bdf2d5429989028b331e9c30485990cba2bd42478b5b16b2186c2f78b508cbb15c472785011f8e123c0bd89331426049429388da8b33166457a8a97130619745ac45998ae2393c2cc848f1516077409288da8c132e8458384ef0c111e9e362858716162e8c2478e4f16b5006600c8e9088b7123c22d8aee8c8b14c456c46238d6e14c429e812511e1182632285968bff2dfc5b080190d8a0a345c2858717063a4457e848f0c36220a2c3c6230fd910b63558ab6851b16a45a3417d89f60c0a00cc08f003213843f88587005703640e58e9680330d140be89af0032122c1468019135e05f4015848b085a393c5ba8a67144d10b652a8a2288470a6c32d402b891600ac146c5ef051a186c5b48e4f16a10a366038b72805700ac34986c509161b7c3688629063e108c20b85ff0c122e9430d8b9c82fb00644d787a70056122c0be85ef1706186c5bd417d970a296c517402b90b600ac2bf817d063d00ae2238629005624cc42d8191085a0a3442547a78c0a1e9a441c5ef16f51e9e34986c50dbe1b44314831f0846105c3048b848beb0bcc2fa478f878a2d3a3c4c2f30cb5197617984ef0cb91e0e10688108c8b15c45aa45a98d3a1aca16fc04f014d00665ec8019135d0a263138a98827f273451d409f8a622b4a00cc60b17b21e0c4f78783003215fc271848b0512027c16f8601027e09e4615413f8c4e0c4c06d80dd057604fc0d3870e827f0aec0d382e6813f00642bf84e305120b7c18f803501b603743c1848b0b5209e461580190afe138c14482df01b60c7c01a80dd0c4e105c212848b06160824540864480331e0c00c89df13b2122c72789ce8033027c1448625003223cc015813f177d0a263c182888e971e3c3a54289851218041a5cb9106630cc41a5866f841a2682198c32514850a26245833b0c022e443a5827913420f0c106817b069619bc5ba41a58d5616f4347409f80321e9c31287830f120cc404f8289098e02444a38b85034a2ae23c1c78316b9212e047812f0072105c0d384c68fc70f0c18882e105211e9e34a862517851e0e3c18019063e105c21186088f071e9c00c85ad09161d2c13c87e30f0618223f1c48b09f61a341e1817b0ada0aae3f186b2827f04fc14582aa8fc71a7459e47a780321e24312869510951e26245860118811cfe34d869d16a104fe28a813e8c8b16a413c86208c130c0c29481f28beb075c1fc42898c4a12e414441f383e61ac22cfc8ad1cbe272a285c209146d00663058018885b142c14842df8c4e) (ReplayFast.packedGroup 6 0x1ae417f41838416060c19d83350661060e0c1860f06760cd44b6418380320cec19a8323041e060c30782cf0e0a104a0c1c5ad13b60e9c248897d0306253a248c20d0a42281a209c4ff0b5a259c2cb894c859f13fc2d689b90826268a107c3350ad625ea105c20f09222cd410582cf161512764d08ab9127e2e92248c0190d8a26ec420420f841e0d0a015c18f00550d0e5ad8ea316690aa61cb840484f71f343bd420f80320aa400c820f074e1b14283834304f61a9c577896f013e2b9a13dc01904f62b6452488d88687006453983431391083e107801905530e9c575420f841e27cc362850716660aa4353897b013e2caa154c69114fa05ec4bd8a93162a14042b682a9041208344e4839b05fd0e9e36a854f0b4d0d0e36a83971d960bfa146c0cb0b1509ee36a85530ff9083e58c850d09fa2cf2105c20f167507c624882dc827f13fc1d3409f8c660e8200cc09f00322de409f809f00321ad45a6413f8032027c1058b90813f04fc1918335013e07c44ee8a8f131907c604f813f06860d04346827b03e214a4181812f08520a342e387c50f8e00e421a8968851b161c13d41f1851a027c09f833b03e109ee13d850b013e04fc19d8bc712ea25444c2869f09fe17c213dc50b0b5a027c09f833b066a0c8c4d289c30d3e3af44e9409f827e0d0c1a0868d041612742f7827b0a520c0c092812f0bc6027c29e84350f4a1ea41b345e3911a222c01c843515d109ee09f849d0bc61d2c19d832304f60d1a3a5c5e3093a082c5e389988bc7127409f83350416178c4f445ef893a04fc19d83350a1617bc29b89c7143227344bb45ef827e0cec285849d1cba28f22f1c33b134d171e10685c6893b1274146813f06760c8c2f18a8f0bde14c429e87c08bc712742c3c28d027e0cec19a820b0b0e21c224ec49d051a04fc19d8a290e1a17ba24ec28d027e0cec19a820b0f66178a146c20b051a16b409f833b0e9625544c086a5093a26223a5c28d027e1c161918a8e851b04fc19a874a827f1c1409f828c8b7716ec5f64705841604fc5c241a5834a00e20bec42902f9158629a88fa827f04fc3da853d0a621c142b08bc70f83049445047b58d6e04fa382c7b50e0a082c2c3813f0f6a1c1410587b28f6b04fc3828c368f6714c443289c08e1b14c429b8972827f1c3410587b3027e24cc0bd87b486630cc44f747b384161c3428587b302f6082c3dacfc716b51ece1888ab9078a1e6e74d8125121104fe10587050e1a1d2c09f85ad146e08344aa8ab7130104fe09f89988e97082c4f7470d84162dd2382c1310ac11ae610d822b0071186651e89cd13d517be72e89568ac3142c52785608bc721c472e8bc712ad15864bd85611392083472c859b8a622c522b0cb190ac205ec7e38b148ac311c42b08123143639a4473456b94522722285c20b00322e4410589a104162e8c105850b0a4f28a44f7450b84162e14285820b0a4d15861c181fe8a4f2dd4091881b1211142e1058b3489af240427944b787a21c02248c2790c390e8651b865b0536187218ac5ad0b2d0a8e29d852d11d1083e3868af88417083c105801916f1083e1058b7f0416083c5f483150416048c0988b4711f62924591420f84160a8c107833b16c22d1c57e8501091e0e82107c20b041e0c52151c20b041e0c5419d86c50a0e2a8c5b08991168e0a8c28083a18e9615b218ac991145e27344f042a393c22e0c10682a8841f04c419a820f070a142c17f420f84160cd410782a302f6254a151c8ad1645083e105899104161b142838aa3062a1f7413c84a90b5a066c15186210c3a2e0c3cd86371c9a1dc40d88869041e039426b8704862b1b1428383c5054724fc5c1420b84162fa400c82a3062a2d345b18b8b13ca28d42808571064a1fec5c385270d4e23f442b856116490a8e151820b17d20e84092849116de2d5451e8987120512462d68491096e14042cb8a2912ad12de4c189cd144512464c589cd144d0e865f48b1d0dae16b425b84910ad60e8420482ed0b3625140bd8857133e260a2cdcb15156e286a2b5c56b09fe206c47888b70b2f0c94209456b962a286c2f788e6896f16b424885711452260a248cb3d144e2c640c1c3250d4a060a1fcc66108110a8e1058be9054627444ed85010b2e26aa151c13105462cf442b8b18862b082c5f4801902460e5c18a823516c62d3451a87b511f90c5648a815900660d0c3f142a780aa178a151c20b024626bc0bd81311f8e2c5440d88f08417006410582a316c62c045c587b316990a8e10582a3054e0c5424883f9096e182c5d044b7891e393c51489d08923124434889bf0ad62bd44b8820d1f8e14840bd89b714250a9e10582a7062a048c2b584b712061ecc47844b783ba12dc2b887c0896f2d544c1848f096e04c458a456b95ea236c2b88ea0862b0a8c18a449b82ae0f2e12a837a862b182c5b942a7854e082c5458ab3091e0c52153c2a30c162a72151c20b07961244153856b05e6126c2cd89eb16aa08347e382a30a4205ec13c87091479166e179848f1c9e12dc58a8125115e23c224dc9bf15ea08347e38e4d0a4205ec13c870914250a9e1e582a713150f2e10584910246082c24d83cb0ad725c41fcc99b0f66260a1e5c655079605ec1fc8bfe89372cf447a8afb03ba14cc277859a89232a2c54b8a9f0f662aca1fcc3c5127d0aa624582f30552))) (q (q (ReplayFast.packedGroup 6 0x7823f3c08d01161f9a501cd4d1aae0a846af47f98ff2130a4f4c6270fd91136315844d1825279e15e80f90151279611282b886570cac1a449df8492184215dc6790d9e0234044888b05761e724eec0ef01da33d24edcf050f0922ae29d88aa93a7096c20149c783d2076616281d89387133427949bb84d62f124dcc3e700e526de49284be935f12e422a48fb849a09da2f2c0ef0bc914be29788fa921b0f1c72983f304f224324d5c10d06fd239e17688e68f4b0ddc1bd81c70f4a055a4d3c28b0785269602780ae917b111c1814877838a21da3d3c1b5035a06e46cd432986520d223a8c0ed058607ac01f829b05f21d4410841e38b26078a014c037005e00a401087a68093012445e464f80ae0c0a2d7c4e90c9d10ae150801700121cf47c38371104a08542d7842b0b85268e1c1871c933f0b4412045ef8cfe17ba24cc4db0931266e071807085c70b8c14b464f85d2193a3aac3ad0ea9265e5c9816702c236aa4cac03302692646080814a831304040c4498d840a0a3a4c5c4e115c926160d7816100d925f614e82c305f125ee1638ef890d3147429f44d38822134c22f470b807a01ba309c69f0d3a2812123c617048d0f261e4870a88871b542d3436981e6184a158c44306d10ab615882ad040d043608688689273012c09d492589be1074056489b91362a8c46281d51249226e44d893903a623ea44dc1dd03ae226a393c62705710f661ec87dd0e4e100a4bbc4cb09e9016602c82368cdf045c01c46658d6219942e2456b8cde15aa44fc697113d25d672d830292e708b44b8c3810e39239e2d688e70b8925b602d8efc8eb303d417e84f5079a1d624b4c4cd0a3a1bc24acc4d30822117211ec591036608f24a9cdf306ba385a4a8c0ed00e1253e440881110e525162fe87f29233213c48c88f512371dac4274919904214c447a456381c6158a48bcdad16d6359a252c4db03d21292481c17f1f8d23d65d68892908b0e740bc482190422112475c2091021219e345867d06f5208641088670d3a208435988669043183c41048e78c3a082413c82b890530b2441443d5836e0f52397c0a50e5d238e36e85a491b718b460b47978c521e5a412c0e710491f0636287c0905f1aa436a839111b51cd601b895887f7038c1fd44a58bb2129459b45e5808201ba237c161105e17942378015000a1cd2470c04b00fd236e2a982ea917f015c22843f785e60fda28bce0b1bc2363428b8df2898b022404784c48e1f148c713415182a20dea012c08b011a0334067870f004922f607b80aa915f16e410e8245067a081a456c58b0b45229e2968ad89143015c09d47b58f6a2ae2183c2bd057e0c1c14b489f8666246a445c08b011a0f0a3e2c08f0f8921de0e5831090e321c46fd8d85053e377a438c87105360a846c048719af20a746ee42d785ae0a3a434c1c102ad1856022861490cb07ec14a481b838204340aa47fb83863ada3e3c27d1f59002e00581a901161f040838f1300ae003c3e2c41700710b8617082968f8300dc0198eb71dfe036c0fa800e8e470dec3918376851b031c146465385d2194a186c4e506191d2e3a589a080bb148c02e47b595060f1c52146038246180a236cdab1aca382c6f9846d1b9d088e08d82228ae71aac320868e88b715cc22d47a586f60446088868e8e972e8c13e8a828e0b046c01c4703866e0ce401c4641867a0cfc01c450b82ce1902283c5070a1517c605284c28bdf1a341bb45c7878e22ea2cbc91713bd14be47a857111e1149e08381a88a1b1cfc35943d987b21c0a198c3311599142e2e38a908a0f1e9429687a50a7622fa198cad90a5e2362015c1830a5214340c18529003200ac1d38aeb030614a40158019074e04c42f8896e8057060c19880190b2e141c4cd874b17461c1428582f50e4a1b34015858b09c217bc25f450783060cc42cb85070a4e25ec29689828a4f149c2968bc713a1149e2d48b148a0f060c1988527134214a428345278662060c3a585268e0b1c14296853b11d5149e29385978246165c3d4c7a90a5a14ec47847b38a6a238a3d4c8e70a6a2c523d2ca8d0a6a22f23a5c1830a52141c1984619966224142978b568b8f2a5429788c28b2f14a400c859702462cd4484852f16b5165e36a89068663060c29480190b2e0e9c4b781830662165c09880190a520e9c092874a8b2f0cc42e38597133616b44bd894b12ae262c34f8c2e8b2f171c19881830c32165c2f8ca291379165e2f8801905ea1b34392802b13fe162c06e84e10b2e24623cac795159a14ec46547958a5a2b323a5c74b0a6a234c51488a68e9728144e689b88cdf19bc296853b114119be4b98535113d17c62f8866e8e0b2c3c29a88e08cdf16a452d8a148be314b429d88eb145222aa285c795158d0cc62e38331030614a428545ef88522ecc4f5450b80321b1428588408bc71a3418145d19596235c2978ad88b8f060c29483350032169c2d086cd005620042c584e10b2f069c26145878ece1f722b5c979130214bc451450d803213fe36e85a6874f10f475685030b4e1b3425f8e790b41060e35b83a7030613fa285c6cd0b4d141e00c86d5150d060e00c86d50306169a27fc9ef092319bc1a64183830600642a283a7174600642a285271341104e25585d0874f04c40c142db8dba0f5c55542cf87261e32107c2db07d5060e35b81828417) (ReplayFast.packedGroup 6 0x20fc0b288178a8624623f7c9531b55035e06b883f0fde3ac442f47ef975a035c41e8a4910991d8e29d85351069035e4158bad102e035c069806500c605945b38543104207746cc8763109a148c2c489168ec7019403181650a521fbc3b18b648d4f1a9c175498d8d1e0eec4c647ef8d621a7434f87ee969f0e747554b4b81ba0fb22bac57513c1240636584088ebb105423d80cb1cfd15de7318b1a8a73164c2bb43d59ba2363c0ce8dbe854703343f383e8839b1a740e64099899612b42798901013106de29c82a280bb020c02e418b836e0f541d5875d1e2a062a3d3c141035e1e9c0de8db486d306bc1b44b1f89a2195c27c452b97f628f41854283963e2e045ab852b166107be0f782cb05051ece29687b2952b138c1a945678106159a2bbc4cb01e62a542bb4b438ae22b624e4c9d10a5a27225a0c04b167f09b437c4b3d94b6242259dc60f0ab12ce673e827a965702141618f7a88b7116c56e853311ad002671b8de11c62389c0048df2964f1bc402089b8964b116c56b4b21838a138475c803503e92c764ed85ec9633141409a4b138a0a2c4a58bc8bd0d121e5a2dac2b70122068a113c5b51579086610c822700711d5607882f90eaa079258ace151c12195c70d4b13814604d2168c25b04020ada166c2d1059a3792587c6810cf21a1c3468be6821f043c53b476b8ed607343584a9d8d4a290a502c119025200e2250c1ad094125f6020823c88c7136423140e781ce25f2323c1af0c8d03b6076891e80171b14005402b8b8200aa0c1c5c103050e9e2a183a68ffb1b5c3fe499b899a1bc223fc17508fd1c2e071870a8e4f0c5c3934031807a266a012c031004926460e08edc8e6b00c439a405d89b20172183c627060d1e562a384fe83ef059c0fb4025803a00922e8c7950ba1135614084c283fb01540fe44a181ca281213dc1b5132108e626a84ab0b26119413d8494830f00d40ac4049955e169a004c04900123632024c1e9166e3c6437a804309ee3594215801184e6382a004c1e9166e1d143b985d90b0a388443f875305a6082411c80111c5e12e40048e0b04ee03d432b8a9d009100460f48b370e8a1dcc2ec85851c42014c008887f0ea60f3416984db082234bc5898d651c1603dc07a8829030e12840e88dce8023004425240098bb22d0c78c86f51626002427b8b0e962717645a187450ee61184587c2731ac924860e189208bd7058c2f54b0d825e04742dd443f887e12fa4bcc6d712f1272e4e58568960f0bc431d865a8d832bec00c424b8d823732103c24b040d2c160ab882f02b92c0614080c495fb092458b47fd8d4e1ff257dc62d15312be67008d91053a3832569cb9d174a18cc5d14a0d941a358239ecdd31b5e05846b4442b83d2017c150804301021cf4215837106d60cac1084ac5824e19ba4ecc6dd1421165e2cb89d915892b3e28a8ad294972b3c5258d7082d3050c0b44af59b8e368c0b08d5c95e709dc172c2e504990fae0e183ea870b0e1438e4979872e259617f868105d51ef62d587bc8e1b1c3429b89650a5626024b2c60f12dd1c364b2860f0e1a25e2574c9810c1e259a1e4c04508620f2404b446f899a11ba570c1af03c10aa636b82a895a7015c4a18452959f02445258d9d054236924edc4211cfd1b9e02b86e6924f0d44493459189b2164428c845d13b614fa375c3c7150908f611e86eb151d29f61688a7c926b135449a489f809e06a2329c27d0b3102ce059865305b90696199889f03492b1e2fd855c94f300dc14a4a358c4e28d2477c2251345239631682be87030ccc4b883811f46100a32cc6591dce12ac53c48df806a008c09a4539964214e429d853d161914e65908b45164214e458948dd8ae22d62151c2a311f2239429588ee8547237415188de91bb14dc46e49d38dba10123e8c7d10c21265e36b89d317b9129e16584a682cb265c0b24ac38d8a3e241f44abd8c560c2a55bc6db14212ace3168018955f1b3425f45f18c5a17c20dfc4cf037e0f4a23fc04b08fd1c6e079871a954718b4263457d8b2615f254fc04109ed2a7614c82fc952f07a401f84f7042a0f061e086fc8ddf00fc3774585899a1612326c5e10c9928e620a8a38952b06cc4d64a71836629c2548c4d105aa3dea547c0eb151b059c0374a8b8e8a3c643b986f508be00240394a87879a13ca231c52308c529f6077896c94ef071c0ae4a73881e11aa088c10f02211bbe377807094e3133c7364a6783620b1c1e94a538bc2249211dc23b0dde247a27bc0ef00e1129e0428bca84833a14120418781ea134432b84f7094e0bf20a7c14f1fea061a51cc47915e528d63128a6c92c70bfc02a813692bf2abc53b83c71471255e51a8aa9078e29c2462c96312ae0f1c4af45c7916e171c46241659b9e35540b28d98949f327464b84b117dd191e07586469497292c14f829b1ae5292e6b7829d1b3d2906027813c935f014c3498695135d28f602b813c935f105c4d74977895625da060c1e9018128be00a845c8f8f0f0c0e182dc8b6316c4525417f82fe1f1a511c6291445201e13e808f0112023404580931afe35d4247817f100d289e2a187989447111c2624a1984fa1872509c089011a1b3415e43e7807a0f9c4cd486d8fce21b2506cdc902c2369a503c62914a51c26046808b0e11280e5018a071a960a6c6a74a07853a0a7c6ac4a05833a)) (q (ReplayFast.packedGroup 6 0xf2e1cb897106661aa437381050795170e14685a08a5b229429a8982888f2d3429a88fc863301f422343078b7615ca054c31901520c1a223c4890c5a17f44db439994b614b435b42bd811a022415e4251873209443438802862718a45118447117a17fc45442518d2e189c3b182250626200c1288127057e0c64054417d8b5a170c0be867086830d0414583c30f8e2c6a3d5cbbf0f5617c218cc62701920c6458782b88f2f054431145b98f2e288c2dc4117866a045a38dc0f5163d1bce34e8a9c8933133c24c46d981e61b620f1c0f303c511be075846e80cf070c033410f86de043a1c5c38b132d193601f8a7c87f700f41fd44e789ce1932373c33312c50f663f383d881e303c4533457d83661c6a24cc1b30af90b4e16984988db3133437941e38366078a111c22312890a2636c82888aef099c3cf4201909a08021d9c7c707650b46027804b05a209da100c30f072604cc2bb8201125627922bcc2bf0af20af235cc7050eda15e618282968aef200c112827715ee01fc43180c9161d115602b845482a3054447781cc82a317cc0a8441f91da29821d7c6970dcd05462fe88b30d560ccc124838306ee0f144b5815112e217dc09582090dd60eba0a8c3330d560e0c124837706f6071c0a881ff1f8605ac13b415187061aac124833306ee0544151c0cf054505461c1821b06661aac124837706f6071c5618151024e048c0d286b90b7615dc20f87e30af217b24b5c8b306661aac1c1895384920ddc321837a916717f430943af8cca1ac4334869d14ba25fc1d78b488d3f14a42d381b68ccf1ac4333869f116e2e6c50d470390be07fa337c3990e0619ba29ec3930d1a1414281820a83b71adc359869d0d3e076c29e88b291db10d444941cd839a1aca337c66f0066082a422c17912a629da08bc399022d1ece1cc87eb0dda071c42245378f662c4429d88ec8a5b14dc2968a168a6f14dc2988a1492a704140bc459b887a131a296c52d143d112e2cd8537089525460e18194929f111421a870280c7251410d8062928b0bfc096870287d70cd40ff894507d611c24a2c33503fe1d9c16e492181b20a443eec3db0fb9247603e8558923710ec48cc3371125161e06c83db0b0d243e0bb840491eb109c32048eb81b2009a10ec5050439239e11689a2845f0c3c3cf421d845e087401c45b98b6e16e4449456382ca14bc6c98d6d1b66158c6e1438987120f7c0a9837491cb14bc71a459b8b362c8a1f1c43501f9007e00f80aa87c312cc1bd40df87c20f8c06f473580461cd2449c133112522ae4548303086e2082454c5031041027604e80de914f229c45485351381229e29688aa8ac315845a3853d11e1158629885609127047c01c41a58d5609241c681510d2e049c0d24151867e05422fbc3d7070e17da440c10506f521e635c897090e70cd4743885f845611c40838136909f0e743cf484d866a0e4c4014849814a06a241fc61315e11bae4538acc878f0f1c37589fc907b0f945078e170dd70f1c3758a44878f29441e38a0e906b081414a482b939a25aa0b4c1d50a6605a2309c6130d65208e4118827904e12b42558d86904f38742588d889047362c71684af1c3d07f6344868d1639066618d81988037006c0fe421980360862410c01b1409207600d8b0c902f006c49047f780362b122ddc01b0b75069600d81a48ae7006c2b9477780361dda0ccc01b03311f1600d897487b3006c1ec466f803619ba3d5c01b0f89088e00d822281fb006c07e470380361c0a320c01b0c811ae600d86b886cf006c1b342e780360b9a39ac01b0e691b0e00d86c281bf006c06f4039803600e23d0c01b1cb51d8e19a8399100500ae57d802a8e9b1a5c73247058c5a029415e44fd91ce196a24bc78b0d61045e08b820b8036082a22dc45b1649044602080eb1239035e00d8089148200e472d80d3886e0c0a033c3b903290196021829f03d602543a6849680c7006c0968704804f04440ab401b9056183c033827100ce034c00d826700ca018c6d08d5b02c2371200dc0270035034e3fb876309fa1564104801b01ae019c0ff897101a621644e947638036009c031806502c9009e41587f709fa1eac3d087628037006c27e87f7004e04ea3fbc82b01ae205c27f89188fe7099c4b847e1881a10c2252c40d094913f627e87e1107e14a448d44fd8fee20f442684fd121e1fca3fbc7f3102e209a3f9c06501ae018c42247eb872a274a3f0c39d01ad1d8e3b186b08f431a645b287a08faf1cfc35847a18d3e1a6c4a240678fae1e843f080d700ce018c3f5838704ee181c1048a7510f11fae2fe87f28fc3296c3ebc7a101ae1f5c3f087eb070e29543fb47eb80ce018c13b86070bfa08244a747d78c0e17f4439888101ae0e4c033806311d609da3d0c8271232035c36e86b70a52169a3cfc6dd081110fe314843e8ec71d8c3d0852d0f3d1ebe78c86f512a116a6266845c81af035c3eb88230b521eba3ebc0d70c1e17f42d488808f5f17ec2fe88268b53035c2d488490bfa207206bceb31126183c75980d7104e0e6c1c787eb14aa1f5a3b6c0a511c9035e06b87af0eda23d4427882110be1ad441a485f90560194031854b02f1213e415806500c615440bc47f39d661fca3b6cbad11261db4427484b8366078241fc0651095035e013801b02be035c41f8509027520fe415806500c6) (q (ReplayFast.packedGroup 6 0x8942a4844f0d5a0d3c34b820500ba08d435684090d4e1b1c3478425155e1924569886500a2384c703829d1b29113e1d085290c450fe61fc89a088072c245c68b990f7a2cc21fcc9470ffa2a6c58543ed885e2cc21edc26700110e060c783db17fd0026011860d001101765c28b750ae22d6a004c023070204c41c9860f036e156402e85fd04c21204004438180460e4c17f897110da017403c868d0df2253c243830280bb008c306802307260bfc4b88337070209dc2fe805c8703008c1c9860f12e20e04098818d0ab206dc0b283d9846a2392004c64900110e06011860f07010e862fe80228703008c4b885fd074204cc0db82ed07010e861c982ff12e221b401186f9129e181c18785fd03fe1a3418185290c461a9c3118ba517462b4c1cbc3a117210e063338ad30cb62ccc4f98b70865b2f9c15b42e5865a28ea167c377025b093c200405d85ca1002011c39300460174091812d00fe0324063831b080209b4118c97103fe0fb2011c05d004608c41678123072e04c42ab8577072e274c3cf89ff0dae25c44a281ff05fe1a34343868b10823e340d484bd097617ec33a85a4859f08c41cb82cf0f3e1fcc02e812d04620b3c1cb8577072e274c3cf81ff05fe1a1c42088871f1a06a2167c05d0246008c09885568463008c02e81230262156a011c0230f2e25e2011c02300ba0e4c11882cf0b9610e4503894484bb06340b2423180ba048c1c984ff08b6008c11181310b9608c44648ea3119508c6011805d0262048c4b88e8f02b20592111c131089d008e16788e7059e01741c9823107f2088c2db80230d9a08b4185402380ba04c427f878b04ba0b3c1c082cf00ba0e4c11883f90446008c01b813109fe1e2c2e0822d0be61fa420183d9110e096c6b28e311bc237fc6c68df3053e2a5a1c0c62914210b3e02e8123059e18441c983e1107d082e5768abf09de2b7202ec39300b9081610586c50d2e08144f887dd1635082e19a87e312422c6a057c8d5118e13bc466405d80ba04ac05785870186047c1c08037066e082a1c0c05d025602bc2c380c70636030c20080c911260e041f6826d03fd0e0602e812b015e161c18d8409018614f4215876b0aba0c0c21d86c7059e1a5c19987350c210aa649983d7040304341ba40af80ba080405786dd055225c417f83f90d0e0cdc4ec8893070210dc48d86090c5d0e0605782a905fe1a1c4ec879d04ee19841848381185202bc10082a900ba04cc17f879d04ee0e04140868713b2198436e83cb0d1a0c0c2a2868b0d0217b430885b906622b047128d91096238ca1c0c79d055209dc18480af00ba0bfc34389d90cc21b74100813307961a344b883f9066e224c0ff82950d16109c2738aeb09820e044138ac08f3b02bc373c6dd04b610222f1c67f0d0a1a2412a87a487c309241f043f98fce1e721ecc291052a032406c80dd07b10aa62bb80af85520bfc34380af156e1b6c1fc40af80ba0aa417f8337026608044b881ff0f3a224c14a8687025606342f18515123610dc4bc862f015e116c50886e70d4e21c41ff825b0fde059445b46a7931225744c789811206242a2f1c2a9105e178c02e42a9859e1a9c15487b2813f027c46946a782a220bc3538af0840301740958200905f0174095855d05530aa402e46a78dae1a9a3d9c22d0c21184e30988d68f2f099c3b543c18782207a3b5c3970c2d182618e85f908050176167805c892f376c6bd829f1bc90d7670c8dad06ba37d202ec05d15d50e564228404865b250453d832d16d9017602e86af072a1744373815112e6188a1cac76b072a017435787970e3a05441398609109e125a3cbc26d0ed701741ca882f0e3a1dac3d985290f2d1dae1ca871d0d5e1e2c3b5482f845a0174373c6af02a21842338c6ab04fd0f8619986ab06ee0f7c19986ab07c119be56d8b4315bd027e04f88d488072bcc20146178dae10222c3c13300fd10ae36e8eaa87973aac05343819c6638b430b8dfc85d707a421581d8855304ac1cb86d7055214a437382ea86632ca457742a9879617ec324812b07020cc45778b2915b20e5c0c68daf0552218c4548e39050e148c71543cb872e04ac2a28d150ce10cc60958201072e0cd40ff84710b0e2c6a125c24b17050b46345842680bb0174198866f0bf620bc1cb83cb031a19245948daf16520e5c30282d110e6027c44e814315a2293450c8966913b25341d08a08813f234444e809f119d20be46a8ad514922b22337c66f15ad1ff64848b8503aa251a337cea3159513c647c82cb828628b202ec05d15e20e543cf86dd105e154c4b282650f6501765788adf072a1b5c02e89790ffa19245778b291c6e049c1ca8b4f044a099c053870d080e3a2c57c405d8dae0e5402e8ecb12e1017649485fb00b9092e46e8b7280bb2b7c36b839500ba3b2c0ff405d8dae2bbc48788a9050e0e544a888a50c921b5c0af812710da20145a7866f1dc6029c01b803504960b9453b84f1165236bc6fb8dc11c56380471c82cb00b922a606e88fe914b1b5c487886383962d2c2ea424b849636ec0ce8d8a90b30bfc02a8e74909b2cb47518b528dcf19ec33845e38bc60bfa1c0c6a9066625c436b839707020f7c12a83e08ceb19d421342d1861e213411282d10df119c61cb86d705d619fc4bc8e9f060628442e5886d0402086c44984370c5d17fe42c81cb0b49) (ReplayFast.packedGroup 6 0x45c12585fb0c0a01cc20b81310916002412883e506622b345718ee7056a38ea128c009078d08161028ae2849701cc08b883f001207343da813107ca17f456981230ab206dc721421193fe018a0c9c0c90196194208bc0730246045c2fe860d0c91045e0398117026200242cb883c822f01cc0988b3b0aad01de5998c3b165d01ce03987e700ee045c01a8763066a00240c9409d959a0274335850f15c620442178aba813b1714571407380120f94039860b0c1e0274054c649078e0ce204ec5fb00e702a404e807704a20274112829900120f9403b815f068a20fc03e81cd0f6a17f403941eb93ce0ae2054c0a90c1a20fa054c09d0152200c34380090dbe1d32093c5550f1608d402e8e40815301dc04e822510060cdc14c800907ca049c0af8345039a02a43da883f00fa092c039cad30c92378c6b5803f00e61bdc1b88211103e07ac6fc826f1c05093e0e68ad313422e943c48ab8813f2b4c04f424b8bfa20fa04ec09d0c160274307860515c60274004860f0bf619241f283c70662092c1048204849734ac34b82ff12de378c3468681106a2bbc2118e02846319bc1988e44840b28dc5754187972217244088b02813b00240c3822d041207343da809d05c9061e41f860d107e00241f281cd0f6a0bfc19b82950bfa2b4c324809f8e96380a03cc7cf04fa202203bc09f00ee0cd40ff880310bd01de03b860f061201dc04f860f040a089437c80790012061a102c0770c1a002404f8205041208b411881cd068615ac283893f0c3108c64ab87b50f521992115c64904950816184800900ee027c37c8079030f0f940c6825d141903460ea81d31541033e3d0841e813f033c03b809f0456086c307826d0a8606340b280d10f4207343d640d18a86107c06680d10b161682067c0770c1a027c13680cf013e0894004834f023e061c0c9c19301b20faa0c3c11f07ca056411a8165049d033e03b8549013e089411680770bfa07345d18ad3174a0e5c4d0409f80ee0bfc3468337013e033c0c3841f019a034450988ac83b7121418141d791f2075c46140cf85fe0cdc34680770012061c530841f0186033c51385fd090a08c20c3c077013e183c00481ff07ca063411a81870562076c11a8b4500ba13c46d8418783b61ed204fc0770a92063400481ff07ca07343da8487030d01de04f832d11c2170c19688e100ee081459f43398662386a196c09f107e110c1ab833503fe08ac04f883f0a8a04dc083880308e10c260e68908850f17440e687b51c2d09760e687b4849b1ed4125cad31c35081604f8545107d061e5068908813f002404f80c30fce0a8c47089fb0f6228341d8880c813f027c4018687044a1a3419a8681065a002419c81590611027e04f8187066a1c0a0c3c09f030e2d0400483e5031a05942e385971136375a0c3c557013f027c0aac60b107d027e004809f066a0fac08f80d90325027e04f826d0012027c10d8309030e224a04fc00907ca0bfc0aa8205013e097447080fb018e032c3958589078e092a102c68d12360c0a04fc2050bf6027a102c5c7039a228c44c890511f2230c0eb83f682ab0bfc19b811f112614541ab88e1018e055457b86870d2e1a343408835001203ec19b868b158e0f9439580cb019209347408287084e122c12583e5118a257c1028a4b15f2125c3198fa884972c541258e1886af00240c6830987ca0c22196c69711c22bdc07d80c906590c261e38a0d11b10b3e0b28612849f171c297889b1bb1064e0c98800848f206c2bd831084630c8447d420584960d745158a251c9e2882056ca3710222e52028c0ad091100260118393001201f402885510fd61e7c0bc8309038e099c118405180461834011860f00a2017411a839307421924096cad31c710146004812b02a21cfc028409d946e2e42028c44b0d6100261c980090dba0144204408f837a36fa028c26700120e4c4d181ff0dba274c2ff879e8013008c306805100120e4c096811b011e0f5c1c08401049e180a047c02300a2183c0968131036e15641c983e10012089410d83d906ae192404e819b07de022404780d10baa099c12387f510a502760048051025a046c098839307c2008c3078559036e0f641ef822507ba08b443c809d040a008c096839300a20f843078131036e1f5a04ec433059e2494233809d09810f661c983d8859f09b424440b98c92099c05c420588062b4c4d08397109904b60048051025a0e4c1a788590046183c0db855907c208d4102837b0d3219243588424840b0954004412d840a01441eb8009072604b4154420587260144004834f00461a5c16782050bc63ab2102c023059e183c08f839300a20f84004822b045a086c102867f07b60c0c2148435007222142b08a6b10e90f6e028811f0012089410286990046183c1ed442580ba2b4c725420587260812167c11f072601441f08009044a086c01185290a920b3c34c823507b20d5c32486b115a601743a58e06840b081400443db8d620fe21ecc26708010b3e004839300a208161a782cf07be126a028c0230c1a0e4c0c680510262002401182050c1e06dc1ec42479c22391c6c98e4b048e3812102c05102622cec011405180a208141c981b70ab200240c683d987b209b40b242058c1e008a028c86d0012086c011853d112610d418183a110da002410d83931126008c21a853d07b6))))) (q (q (q (ReplayFast.packedGroup 6 0x55a08bc33b07ae0e2a050c05d170a251c4848b5b0a663aa203ac187061e0c6c536401f8dba045c35485fb0d221e7c4e98eab04de0c3c12d8273033202e400f80a111c6138427280750b02095425e829110ce23d41bd42918d222c142df86e0822f0f5c3b08116850f1b743c6879f09fe274c13785430332238c2d784e50c221aac124881d0bd909f62a28e9e84df0f7c20242558d521a44128c6890d1a1e92126c33f020a0932127cb0b085e2cd2126c24916ed091e5bb81050e4501460658050848319242754029851600a2118c6870cf23992116c24105f108ae019833d048a1c8a112c3e30f89087e58c8eac8437150c004843d1d5a2a8c18c8b12842f124c48f4207814211020dcc47d0bd9023e0dc808f1b2d06e60da81b91b59081633d87748403112c35b41f3820a27da00fca6d003e3ada0eec009184e30cc359411b9056282a049c1dd0bfa024c08d86b683bb1adc0ee85311d662d420eec0931d662dea0a8c6b513a1024e0e6809312e21e5461389c90d6d024e04981cd12e2047c2cf844703e5024e10081cd023e1abc04982050bfa1432049c1dd039a25c40a880930c3e14b40f94093870e150c4d2894b1162274404985351b1905460a886b6840b0e1c36e830f0ec210ac1eb820513be09da102c30f0e6601fc15b802105c108062fc82010f2a0812100c5f90c1a1cfc0a886b083bb002461388a70d6d033e2de80ce81a7140c069411180b6044206bc04f01ad075e757898c834b03cc5384187820e1fea0c1c42f1599024e4898093137d05c619d89ab06210266074809882a32b6429a88d88247150c2d3411f8be6143208dc64515bd007e00f80b8822f0cec1eb885b06b20802067c33d040d02e629389d4815b1b741ce855100fa0e5204ec2c707e21d52039c4830aa9018e3f1807305b100ae17f821f112500260158009066a018c47783830d5609245bb89a3020a086c391812302e1002608b802b00121a5c04e806306661aac1248b770ce2054c1518ac307d2069406e82e90305027608b802b00c60ccc3558952805702741cd802b00c60ccc3548123070a046c0ee402b80c6033c0568225013a1aa4307860b06660e6c302802b00121a5c38e837b06ee086c0b782a301721fdc1d78907143a2aba056c063019e02b404e40cf813a1aa4199839b023e04ac3918255070902b6354839b044a033a04ec15103ae082411680ad172100ae10b809d022e0544015833311ce048c4d1811b0412061c35481dc844b09544d142178262027608b809d03fe086c19a880302e1033e015833310b20dea04ec0cf0c1e085c067860503ae082404e4217822e00ac06786a90666047c095872304aa075a067c0cf03ae08b40a88224819f054408b802b11de085c095813303ae086c067815115e108961048186819f033c1fc422387da2c2210bc88d0f7220243e78831100e2172108c03f09ed08061008310840b183439f86eb0d6107f611a856283bb0954391415182a214320ebc9a300c5060e2fe81fc822f0e0c03140d181a2045c0ee893680c7018c0e6802b0736183457841718fc601cc58d411791860344491407381b20a443e3406380560e6c0e68ba5001200ac1cd81cd022e01cc11680630c56060a08bc1d7039a00ac1cd811715a62e745d18789134205c413c859883af00240e6802b07362ae208bc5f300e700ac1cd81cd174a01cc00481cd00560e6c56981d707ca1ed43248117044a378c14c8345040a09c412f82751c1e37e46b582f7007e0f040384205873600241a28ab1154e187413882751c1e1d446b54117839a045a0ebc00900560e6c039824f02e209e40e68ad3174618745c84171844a0cd400483b3078603241828171056e069c3e5418395062ae44868a42822f1ed424e40738bfa01ca054c5370c31027e5ad89090286290a03bc1d7113101ce015839b107d018e0e689a1039a2e8c5418ab917a2290a015c073013e00ac091860b02621e64306855a805701cc34b811701521b143f3833503fe018c401802b0c1e1ab450e841908e2069c260807301520cd440181ff08e2069c08b8123045a00ac30781cd12121b1434b87e700c61ab420c8a1d048e09b40b285290306208c57f402b822e02a419a81ff00e6048c1238009013e08b440181310d8a1a5c23883eb031e032406e88e10c221b54420858b0c5e168c015852911fa192439e807713e62d8a054c009039a02a430787b507ca045c11540a980120f9408b80a882ab121c2d3411780e617ec08b813103fe048c0c685fd04da156c167411780e6048c08b4127839a290a08bc0730bfa17ec004813107ca156c143409f80e6027c19a88030031027e0398211013e18340aa409f844608140398037022e085c53c8127001207341f282310c1e027a118c1270446045c00483e5046a08c2111c009039a1ed430783c6842f089435c4127801201cc0e685fb0f6a0f942fe85fb0262049a102c073040a04c408b800907ca085c111860f08fa07343da8ad31c86048c0db424b8c0a2b8a111c009040a045c10b83c707ca0ce210bc4690495081600481cd022e0f94102860f0bfa0932102c11700e6092c1288605044601cc08b824b04a2181410b826f05fe0824102426f8d1a0b42128c009039a0f943da8ad30262048c2af865d1c85092e2fd883e842f092c30782508427084c003821684a3) (ReplayFast.packedGroup 6 0x35746f8819304220abc2e581f2842335741088dda832737c426780e10dea1bfc78283cd1a5e13e404cc5cf0caa064a001c0f91bce37c426780e100061bd437f8f05079a0264279871b081612a454a8df6800737c426780e10196000c27984a90afd02ce5728dea813337c407c8de70e3637dc26780e109f2195407b8d5d08c2173c0c940039b8e03dc6ae80611be2133c070877d0ef23dd400180f91bce03dc6ae8df101960b241618df71bca02641a9803708160b8c23085cf0165026607b8d5d1be212e415040679bea02640338e891bdd03b60ce8db680cf37c426780c7053a1df43bd86e30f9a3e1c0338de701f203ec1168d7a80cf37c416382c31bd237940768d7b00ce37ac018875d1ab9019e23286150aca066c0338db681db03dc6ae80ed02be190c57a42a1953e37aa14ecdf101c213cc25684ab1af637ac07c8de705920a7204ccdf11bea02646bd80f701f235746f382cf0e360a846fb8def1472047c6f542cf9aba016c6e38df1099e03843bc80038006159c0af8af5057304346db400380b61df43bc86e30afa000c03742a19be21c6c5298df6813302646e3429d947237da04cc0811be237d426780c9057215f402d80011aba03ec6f382cf1bde026414c82a1053a376c3b38de4859f016c6ae807b05010ae66f880e101961bd43bc84f3096212b46f58def0e8e0a046f9847b1aba00f454642b79be2032c25484ad15ca37ba15ac19b033a2c6c6db42918eca36da137c16f096508c60af8fed15e908b66ae82298e1608160af84b315e9044e0ad8af4801718ac34980a50226399433b8231040a1a0c005822904dd044e14882b70d8e2124083808b0d260ad411684390e5e28741dd89b102250ad642481070116220c3bb82b4856f0a44424808b020e19f446d8229056b2af421c803905163adc4d885f085531b144d88eb8852b0fcc1768c0b0ed90a461148704850f0e1c402426f8d260c2c364868e84db103c2578935096e025a010c5151141005e0108994800f136c2ec8a8b166e005c00389b908bd09860758fd114ad095631f846a84a3073451f424d8d661a7456c42439cae1aca120c38f04a905c6216817084671acc34d8ae6845b08cc1108038845705842f241fd858a2f520fac1cd00b907ce0fd8009046d076e31984fc832b083400489a882cb12c47388584829f1bac578411f899612ac24a40b9876e044a050cf271e0a148c26c8a2f09b9023e57b8527127101d646f81350c822202009c10502c9004600886070022047c1438011870e004430780130dba023c05082a9027201d43c6879f056e09bc75584b3017227d4471833f049a1b0c1bd869904e61ac40ca89088143004c1c386e6811f004c00886dd0245004e008860f070e0d54009808f036e156449c8139020a041c0cd8dab1b7a08d471a857506c61204387814e811f0e1c00880130d2a023c0c38093890e076a047c261002700442fe80110c1e0e1c1f7835503fa004c0db85591aca04e40cd807507be12cc6e782b51b5501d609c8375021a07ca009c013002207f41c38695030e0aa4047860f07be028408e83ff0ed2066418e82351d6e01d40d48ead097611f4120408f870e0c6c18e830f0c1e0dd408684b3020a036c0e48e6b012604bc0d480ab1d5a14a423e808f1ace37446fa8e391c5203ac169409381b6183c46f82df022e04d42228055012607d426041fd84b6004a08bc387003d004e008860f070e004c1ef84b3022d0656569873c822f143408b41878cfe0942096c50d15a5045e11a805d122e2422050c1dd0141023e35b805c803f192411a805d0259004e1c384008023045c1c3801f0d56004436e824907be061c0cc808f10ce16942748012811f045c1ef84b2803f004400f808e830f0e1c3cf408f870e023c3cf411780221b7455540e79bda13646fa408f863a1842008c01f070e0fbc2ae845b0022066c04783df07ae039c30885cf0d560924115811715ee12cc5bb833f127204bc03f831b04da145a08bc3871b9e061c6f98d65022e03ac18782d7033237fc26484a6830f06bc0d68dab021a36f208bc355096611b2073c3870f19023e1c3808e8023007c22d855d070e0fbc1aa811715ee36340ca83dd07ae373c07281870b9e1aac124822b1be6004414c830f1c160b141164011870e0fbc1aa828f1bfe090c43f875301ce00420cac38708b61574047c08f0fa1045e00f845b0aba0e1c08b81878f1a184208bc08f07be0e1c2fb8355049a12cc0ca8135009e07f2047c387049237cc355822b0bee173c1f783551c2e2bf4200899f021a0c3c16b87411b7a0d7c6ff401f870e023c00f82550271023e35485fb0d220a441ef82cf0572061c1c386a906f63a7c36b8eab11c2066c08b83ef046a044c0478acf0cde359c7118dd1122e0a5215cc3870dae20141c382cf0d520a441ef86910bf6061c1bd833f0646045c0ca823507de0ae418d827305be04d401d82d1069215d2168c08f1ace37441ea891700d90b3e12d82b9870e185a148c387052101e603c888c856f14a427f81b6819f0a2c06742b59d8200144c242b1860610ec410427d8d1211343d042558d52095200fc4ff04fa007c2ad42878c0a2bc213ec27d050d0a8e5d1874b105a2e7214ac04100d908760698b17043a22f2148c6d7080907560ea8ea4848f1aac12342558daa1f7a0c3c0270b7e)) (q (ReplayFast.packedGroup 6 0x37b4244809d00eb147403a816b1b45018600184811aba179437f83cd00c2047c6f78925093e17842548df709a2125204ec021016e37ac6f98df10a12000c04e8ded0902357405585e4813b02dc6f580211be637c42848003133602743b740b7804237cc6f885090006000421e8435090a11e46ae8ded015e35ec3e58dc7024a165403a88e8815f000c38586ff079a02bc28c8df51b8e1b6425688f31bdd02be001870b01571bec04ec3bd00c214fa03ac5190a3a37d47f68da280c316546e340219be2142428a85111bd6008403084a900ea000c02085e50dee0de43f0809588fa37b2010c0950952008204acdf10a2a37ac2848003013a05d404a409d9be214546f585090006000447080959aba01042f286f706f21f842188ded081e01961408dee80c30184001854b11e1018628a8deb1be21424001802108fa37b42068065012a357402080610bc90256288809280cb14546f5847d1bda152c2888001096212ac6bd87cb1b8e066c0d38db700ca01d60498d5c80cb06b407980030bca1bd437d80b5075a07842c98df51fda368c28f85690311008628a8deb1be214240018001004237b423f82811aba37bc02085e50956103c03040218a2a37ac6f8850900021034010812502de05d43e58da31b8e35746bd8041045612c4030cba90ded008600180011962231c2ae80af096235ec02789e90155000e0018dc68037177c149400382be00040018d5d0036368c0b18df30096121c03f401b820a057c0018d5d00960004004893900fe190c0ac85ef0125000e0af806b15ea04141188df50006006c0ac8157021a091c06d8db70ba624946f58def0aca08e46f8401b800601ac0b38df304622bd408280eb02be37b400d8db700ca008401385090a2a37ac2068009026a013c6bd819d0792014e2588df0804f002409c40218012071c1888105004237ac0ac835513ee36dc0738df5035214240cd81c71bd203646f681b301d6016c035805300c2009c02081c701b603ac03a86f700e101d601b8de906f21f84254835312b637bc6f384011e95014e6f6804101d6014a032c06b0409014e39c86f0803701ac0298af4800701ac0b38df3046237d457a810501d6057c6578cb10d1a1a0434580031af600f404e835506de0cec19e83331bd200846f5801b1bda039c47582b91bea06cc075819d02f637a401e8df500b601d403280619bca0b34030406581020a3c17182991bee025416a8fdc803704146578cb102ae04340668db7033a09b46f7841d124a0a0400d81b91bb60b8c0328de4813b01ac0fc8af48137002409d40759b6e37a403a8deb00ae145409d834f066a376c0328b0f1bc901d620683e708b9000e035823115ea03ac02d815f000606340e08db70106071c6f480d9009e02246fa81b3020a0d5419d833d0666190409a840b0336009c6f282cd0756018452c85651bde10746f680e70e2d01861d58083016e062a013c9d7051d000e3458681004d000606180c700061a040008d7b01ee01840cd809b02be044c199804f00e9026e0008d7b01ee357402d80f91bce0a346fa8dc7036637c42c984cf0006038406380c91bca026c14c8a57013a1bd437d86ff1bd20eb41e680b903ca12346db82f10acd032602d81b3099e2cac3718a56813700046bd80f71aba016c07c8de7051a37d46e381b31be2164c26780030d161a0434680e1019232bc101828f03ae0ed46db8de901060fc44bd4061800201846bd4001851a37d46e38df10b26133c0708081037e13cc3bd87790efe3e1c1d681f303c6025c0008043007a15f46ed8d5d04ca379c177809a83e7371c06382b4837f37c425882b71bd5064e25884d70c2901866f8828d1bea133c00180e101ee03e46ae8de71b8e016c2c98193021e37a420083f1058e078c3948061037e159c4098db70e4a04320c9cdf1051a37d46e3859301ee03846d18af515c21cb43718164804f32bc658815f004e2bd20b2ca571ab903ee004813c81db11e473f40d5899637ba065c2fb1b45000e14680028167262c6f740998e161bdc1bc86f51e0a00f4258899b1d461f82033c58d1d0101861e283f101e210044074003800637c46fa85931b8d000e6fa80671bda000c6bd8dc7010201846f884cf01c2032c04c857d0ef202ca04cc0991be2133c06a8d5d01f6379c16382c31bd237940b2877d0ef63dd43e68f8701da37bc20884ad12b224d42918db71b460ee44c840ed9be203840648193104a376c0fd876705c60a641dc80ed0135064e25484b1152a105c6f541659be2038406580b281ab37c426780e1019603543be80b389e612a425684b1016637ba06ac06b018e07ca04cc0611be2133c0708df70132379c07d8dc71aba03546f78411095a13cc29c877d0ef6064c3e6825481ab37dc04c8de701f635746e380611be2031c06a8165091a1df40f9c6e30451059604c8de701f635746f884cf01c2032c31d81651bd6064c3be84f309522b920c9c0c71eea1b8c231870b1b46057c25940d59b8e02046f880c70afa1bd41164099810201846f882c90cae06946e3405382be0432001c0671bda01846fa8df101f2379c6e380031bde021c0298df70592195c0d240539bde03dc6ae8df11bea02640298dea8133133c020841280a737bc0438dc7036603e46f380f71aba01846f880531bca0b0c06a80990349014e0298def01ee) (q (ReplayFast.packedGroup 6 0x3bc04c80ef003637cc26680050b1a01142798d7b095202ba019cded003637cc03a848515b100b602b801b1be6000420a802d1aba11ec03f816b1b46018456c402d9be200cc6bd802d082a01242568def09be03b2024c0030e161bfc1e686fb075a038c01080050b1a13cc2678df50eca014c6db4033800637c40198d5d01de085c02240338042105402b802d0112006c0028caf196211ec05585a10886144c18685bb0ae620fa016c41500ae006c6f98021000a16340018001006600b407f8105020e368c6db81b5009235ec3e58df100ca01840a58721079a01146ae807f1156168422985f3061901160108df100021f2c002858d01de0112032c00308f63574077806c8093105423c81051b46041c6db81b501fe006c6f980050b1a000c030814b1e8a1cb4029401b8122006c04580491bd6015c28a8415083622fc31484d4809337c404580910002001401080491aba01342658064803737c4002800100421f2c16f80910036150c28a8b008037001400080210f960b7c04880491aba32c400d8deb018a01342678df50b3a0a043a685510271006e010809108ee006c05540918002001401080491aba16346f6808b1be21334077804d1bd6145404884a909e6026604c877c812301346f580ef004200142c6800300021d0c45f8d7b082e1c2c6f786ff095a2a1a045c0050a8600842a88026809b0084002858d000602e42f284930929012606181750a86009a010c0050b1a000c000819b004235ec0d38dc71b6e06b40268deb1be203cc0f0872d0dc617946ae80491be6121c0614049800a00846bd8049000601346f58df11b8e069c6db81ad0b1a066c07981e10e5a1b8c2f28d5d0e620f347ba808b1bda01d44cd408b8116127c27984ab1bdd022e265849f1bdd0126001804d1be200846bd8dc7034e36dc0d680050b1a066c07981e10e620f34254808b1be6012436c8e891bd9022e001804d1bd637c40108d7b1b8e069c6db81ad000a16340cd80f303c21cb437185e51aba1cc41e6800108fe270c6f6404d804235ec6e381a71b6e06b40cd80050b1a000c6f880f303c21cb437181651be2022c6f684cd1b8e00142c68003033603cc000804d1be6168405e8da302d63fb2045c0211af6013c0028001082a022c6ae804d08f6168403f830d024a17cc20d408b804235ec6e381a71b6e06b4002858d0006066c6f880f30c79011625484b901aa13ca010c005033616340228deb011635746e38df101c6000c38580210df637d41d6884a8117371c6f88005008a37ac0458001009a37cc048819b0b1a000c2d081a9038a02746f684cd019602f60d78ae10a3a0054394409d80ae11ec04e812500fd0116022808b81ca371a022c19b000a163400080451be6022c23f8df11bda13340c9408b8336000c6ae87151be101162148caf196214a40648da3008a022c6ae809502d606340c38302811736dc002858d00061c2c37d83ad00a712846e340458192368c0cd808b1bda103402980450006031c1e48d5d0a120252045cdc7011603246d18105008a066c002858d000600046578cb1017a12a404b8707075a07840d981b11bea37a427289150c86043c1b980df02422a042108115060d02f66e3808b008a066c002858d0006000402980970e021c1c1e883ad03c202f40d981b11bea37a4272849f102e1b0c6f78a6314e503260cd80c90e0e18546f840c9833600142c68003075a2b846e340c78e16038c38940b7820a002452040b3895a35ea002c005046a37d200acf051e4e117400a814a813703cc00180010f9601b625484b91bde132c32f402181e6000c01e870b0dee3e1c04b893d095202ca002c06d1be637c401080c7033600146d180951aba371c0d9850a800b031c0cd8df100da37cc00181bd0a36026c6ae80d91e4e052c6e380050479026e063819b1be2026c6f580b7000611ec6f680c91b8d036600180ef0dea247a063c06d016e008406387bf004d031e04d8deb00420414055409b80da37cc6f88021000608d46fa858f099e371c04d8da3012a35742f2897d0dfe066c1e680b90929026e267858f0a3612640798003077e0f3c3bf873109e6031c5704095820a012c0b5809a80db02dc0368094818f066c05c406d816e120c03640999aba000c251406d80da05bc6d18dc71be205d46ae846f0a4637d426680f30a52000c0008deb0082179420687370dea1bdc3718f27013235ec0638db7034e1fc416f80c50f95031e2378525035e016c079808302020df41b5832f0b661774548836480db37c405b806d018d033659c899a819303cc2c980a10e522b82036c06d019102e600084a9096202d63e58d7a80db000c0668deb0bca1bfc1e686fb075a1bd405a8f2700d6371c0798021000232c40cd87151af6069c6db8083035a07842c98df51fda15646d180b904f6062403689771c9d033624180b68193008401340c7890e3572061c17511c101b60798003000232bc6588d5d00b601042f2806d0dea1bec1f783ad03c213b41e982c105e2379c19082b30d7902e651a87ec816f08d43378df4809b05d4026401b8216042420a8caf1962006a055c0091479027602b841b0116041c3bb841508a218a404e81a70be61fe204ec057083610542288629001214aa030c51b0c7237d2010c0211be637c40308dc70b2a2b7a030c0211be637c405b8deb00c2) (ReplayFast.packedGroup 6 0x311468080c1184502e603e815f038e02e205bc0b71a2d02be0bc8061038e054c05b80bc80c30bb437680af06aa0f146358001178a323c68980eb00c202ec68780c787e607da062c6cb05e902be339867906ee1bb2014c69104e217f4139850d1212031434a8697015e07040828028818b12cc05740c381361bd205ec6790d22340468b887704b902e60e581c30d2e2f146358c231a2e31146878a570b261bd44f08f2714aa0d6a032c39d061e0fbc0af86cb033206ac20285d5038602dc63e8bdf18aa0984372819b00ca302205bc69103e902be0578c22816b05840ad8c22816719245698d1a81631a5410040af978a0584635406183d21c7c2f4405397722f3c2ec8be2809b00240084023816a2b9c0308aeb009a008c029860b03b62bba026c04d15c602dc00489bc804700244de8061015e18b402986c913d202c45778023150a2b0456f84ef15b202cc46c85330f0d02ce5778053074617ec3248b291c6502c6029862d01662b0412080b08167295450740b1959a060c38c40238d9a008c029839f1009008e059802313d602c402985fb009a2b8c08d804d15c602de3c1896e816b17ec02940b380a6008c366839f009a2b8c4de8a29100a25ba058c6cd050e014c1258023137a02be5758a2912dd02ae145822103d5029e537820d1365021613e8221019d003604287d4800b003400240a1801a044204ec00d0c99026e006857c813300340d2408f801a25b2043c00d06c10216006836a810700341e94081801a3dea037c00d075101a613e82b080af0aac5ba860f15b500b636584070b9900a64fb8138802b249c1a882a6801b0034359869d10a1003600a8029005a20643ad886b068a22540068069013900a600687ba802b00243f2400f8a860892006c895005a005400688190fa60204042860b0ee2223a006c083001e01bc0478029172e0032014c18f10910036037884900de1a44360800f033602c40068081010a00a41dc8a651b06083c0438d7d0c961afc6bb8d710bd63602014c029032201bc5df80570f55023e55984c2810f020404283911af901be36289e900dd020e4308083010e02142b687911015003e00786d3014a01be43588330ebe223a007c691001e02643684015811e01bc007c087010202143628197001e2fdc0508c04801f065c3e086c5014a026c00a8297001e03742bf409b832e3b7c0438085183a337423a8b2119c5023e36a8087010a01bc0cb8eaf19ba2c842d2406f80120272016c09b112a01bc2a785530a8a008c016808f010e021404e86c5032e094c12c80a1938a0aa2016c09b112a0284037854f0aa600b2034c069032d00b601687930f45028604d889500de1514041808103461eda04ec2a51081026e04d8895001202740438e4f10a1027642187d9014202743d18a4910721b5c36282a50ed1027604e88608143115c3ff409d80de153404180870e92393c41b409b90aa211c2808083010e15b204cc0090549025630f800902a22782048c8f713c1022e30e8ba2807300e41b389a680ef034403b407f8de62d6a03ac8b106c622ea037c00900de183c4de406f9d3e29543078a0e80db00241d2406b94460872032c04f0795018e346806280c301345714055807e1ebc0fe404d8c0a0132029c24d15e1013657885f30465012e1c38760809310f42a1812314d2170c16f4045933218cc4ce403594be22e40a189f880670b2c5a2402b80562552016ca4915b100ae0ca8a32804f131c0538181097d00860bd878e8037013c08381a7026900561dc82e0800b11cc078874e80071794249811e8003001400d802d1bda00046d185a103923ad2000cdf100063574000802d1bda00546f58caf1962013426885e71bed000e000801b002a042c1818021004e01f40168ded000a006c2d084e50dd100060a0802d1bda005400d8021000a32bc65880351b6e00046ae804b001204d409e83030cfe1a342d084e500fa276a000cdc7002a37ac00d8df3004200142c68003000201ac01981790df60eb42508d7b0112013c16f87cb026e04d40698919005500d601a801b0b42001201ac141002a006c01087db17e20c0c01a8179009603ea01ac139026e01540ff403380822a3a016c015003637cc01080050b1a000c01685090606042c0198da30a3a21a43c28f27014209ec1488df480670014016801500360c0c08585091bd610346f980210b1a000c0008c491b8e36dc2c88df51fd605ac6ae804101d601bc37b86fb06f20eb43f084a1095202d2016c021005a35ec01980b71b4500ce0108005003637cc00a8deb0006147456c8df1019a009c6db81070eca1c92016cdf1003637cc00a8deb004200142c684cd017203a402684f31aba1df404a8f7512d2368a00acdf1005a37b400d8df30042000c00084cd006601143be87790dc600d46f780491af61c2c6ae80951b46371c28e81af0029012625c87ca808b00b46f6803300a6006c6f984cd000a163400180611aba03bc022804909e635ec6f784a90e161bec1de81dd0a8214644798df480c300b46f6803300a6006c6f98021004e371c36c84a900fa22fa029c021001224c2024c0050b1a03bc02280b309e500d600d8df3004200142c680031eea1b8c4ac80751aba1c2c6e3809b1af500ce00d80210002014c01a841701a637bc3a18d7b095a01240198d5c80a714246f680331aba)))) (q (q (ReplayFast.packedGroup 6 0x16c2d58a6b0bb610a422c84cd133612240418173028e304200ac01304d6004c0178003000a2774011803100c21a4434a86970bfa00b462f8015190a01c409c86f50dee066c7938f87029a2fcc4fa801b020a30f460c837d02c22cf2016c6950d2e04e4162803b0cae000c4ee80230ce619e436586910d2a1b3c34b803d18b632940208407005a324c1bf81b107e204140fb89f5027622841038a4f00863a9c544404198b6016c14285d7182a32840618cb8807b066c162805b00061a4434b85e900aa0fec37a86fb0dfa0d541d6875700da00b41f7828505f20a6c01e864719022fac631873b0bae31cc63e89ad00361e9a01ecc11186a026c2eb8c308077000c34886950d2e330463b8c9d027200fc02a819b06aa01b401683ef050a2614616401380261bf43ab86f500c200c4002802f000609dc01185fd1a1e195c68d8001058a277402d86930ce619e434b803d18d60be404d82991a2e0a9c2eb8d0106ee20ec5f08c22802701840188005005e000c13b80230bfa010468789dd0d2a1a5c038891f153e00ec6828483002604ea020c00313ba057c48f89010dfa1d5c104800313ba0104348869700020b1417c804300a63acc4da40538d261a441218bc7154d010e3498691173a29d4552404180b600f617882f30dfa1d5c37a8d0f18d6195c04d81451a36345c2eb8d00805f000c00289dd004600c403086930d221a5c4f6803d04ee08242fe8001058a00bc34b80031202343c02d82c518d6026468b89ed0082010c1f88d01039602d429088b480831a4434a8ab515262304556853b1d4d00f6348869713da000c00289dd0062018401e82c500820fbc1c3830104a21d4c37185e90a4101060188061000a00f402085cd00870d5402a8697069a27b2020c003000a27740188061007a0b140af891f0dfa1d5c17e838d00821a4434b89ed0d2628fc30f8a3080831a5c4f68003000a27740188061007a0b140af891f0dfa1d5c17e8693008208345c740418d2e14844f6403d800627746608c5f0086014c020803d002a32dc5f9815f02ee26bc48f8cc5197a1bfc2ca84cb0e21014e03886f50dfa1bfc7938757079a11cc2468cb31992014c1c68257199a0b24268871b1052074404740538d2e27b42e6835506da30640d781610292040c1a4404398be000c36583ef070e0e7420382bb002a01c437e86ff0eae0f341808829091a02fc6668cc909f2019c36140158d261a5434b803b008200f401f8cb717e6321409d81390036005442481de805f057c48f86fd0eae0bf414c850d171a01640f389cd04750016002804300461b2c348869505ea2f140bb828317b50016021802f179a00c40308bb9058a017c5eb86950d2e250c0298bdf000a2f8c2688065095212ac4798bd2800b010c34a8691000a01e40548bda800b2f5c0308bb900be00c4162804300a62f7c0118bcf0bfa13342eb8bc9000a2ec203cc47d004501965e28043006201845dc82c517ae03d434986950eb213d414c877d0f02005443f8757176a0c040fe83ef06aa1732029c0991761010e011803117ae17f432b864917c500be4dd802309062f6c01786cb0d221a5434f402f80c2008c0018479005e014c5dc8bcf0bb22f5c266848317b609dc2fe8bb5006203d434986950d9e01e424589af0e76105c50182bf174e2ef402180650ef61c3404684f280cb07a443e837100ca07ba03ccbd7099a00c40308bb9058a017c07a8bd30822021c2d48f7502da01e4040408797b61b2c28e851917562f7c0e484e90b4e160a017c02300c211e45e78bb9176a07a401881d905d61d145d38773005d00c60018cf51782277401886fb075a1bdc7c386f51e32018465586910046022404e819b19ce028448480af191600fc0f48087016213fc2e683551d6608fa043c0030d2a1a5c241847d19da33bc30a840d17f2021c07f89f4815f000c1358ce68143000c0bb816d19f2307c1b48c66813b000c67a8bc100c232ac4ee80890d2a1a5c09c800319ea2774673817702da33e460f8c67037606bc06340978d2a0e62044c0310dee3e1c0af80030d261a5434b89430272066c0448bf9007a185404b8ced011b12a422a408982be1a5434b800313ea04146338161183d00c600186930d2a1a5c54f8ced0bd200c448f8c8b17f2057c6738015128604e4052845480f32eac0d78bb080e701840018bd7198233d464e89dd0dde271a030c25f00c2077403940078d261a4434b8007154d01663488693171a1a54367869700b212d468284c7044501ce34880b280cb3b9c10a40618bfa008a017c9af09a62f4a014cca51926175c650401d8d4a2602003c20d1369000e01186cf0006001c13382bc800f09c4001808d0cf2222c044801d005e1a4c3488697046e334c5fe8c8f0bfa01e414f8eb30f91000e12d809d0052057c36586910d2a17f405082710c1a10140628061072a0194039847d178a31ac0008d051a0e343c0038d1b0bae138c68b8d0b0b26000a030c029014209c4133809d071202e403040a180fa00a204ec26704b600a403e827102be1a4434a80c5015e01cc23e80b7017202846358001178a323c6808d071a1e06c4266809c814331ac0008bc5191e34146838d0f03d2103425284cd164e028468d80ff04ae057468b8523184502e6339867904de0dea05bc6730cf202e413f815f016e07240e28001191e) (ReplayFast.packedGroup 6 0xf1414a401b80ae00e4028807300c6006c16e83230676017435d802e803702040098057004a01cc0318279005e16b400d803680a3014c16e827900e6018c007805700a200bc0bd8e610b5a188424585f10081014e02b8051066a009c00783bb0646015c0bd802f068e39841048705008100e6280803c806f291c020400f8102004c0128849113e003c01c811d00a5003e01b80811092004c0128053001e008a029c07300c6002401380530e3200d2040c057010201040178071030a00f2040c84902f6015c01d8fc7007901ce02b8601005e002c2f9807300b1012e03b86dd0102012c1eb8066810301dc03c407f80da009a03ecbc7005900ae03b802b070e01e6093800900ee295401340678012019a015c79f001201dc0138077061e01e452a8363069a17cc031802b178e17dc019407980f201ee303802280f301dc187800900b2009c0318783005901de307802280eb2f1c0134073825a16c4020404d870e01343c686491a3901c601d8571007901b652a81268043067c0108e9880d30024013405b891e0102003c78d000e0c5c36d86270cc618c413c860100b6018a033c03f06c6009a032c62b0a8e0c4c034864f0155018e0ee8b9080c30774053405f83ba242202ec1dd00fd016e0ee808a80570774015405983ba2e7202ac1dd0545014e0ee824e80a3077409f404f83ba225a024c1dd112101160ee8ab8808707745d2404183ba2c2a01fc1dd150500f60ee8b5a807707745c2403583ba2cd2019c1dd12b900c60ee8946805f07745d1402d83ba2682013c1dd13dd007e0ee820b1c65006e1458bbf086e006a009c22f073e1b7414381cd0026015c471856f17462c2c0e6818516b5007600886108037112407e4017851622ba00ac70906761b1404288888007000c14440118c1e00440e680090022015c00b801f004e00c447b801b00ae005c00f801d12120054727848b087d006e02b8017003e009c00e89090062004421e834b0c5a131c02e801b014614a410f401d804e007c00b80570022152c095802d0c5218b40ee802f00620d345e38033003a00aa019c34d178e00ac4cc832502f900be5c489e3127629bc0bf8992805b00b4017403193c224444d98903139d00be21e84bf0916152c18184fb00ae15a402e8027803e086c024401f802e0044092818d003e150c27f813100da0f9412e8dc91b4e385c0b18074803f181c00881cd087a04944848131002207d411a818d002e015c5df80271b3636b413a8d5302ce007a013c909006a00cc1b189a9130e273a00fc6b7003d005e00b83a7004e005c1d38ab30b35009e0528018802f10f400b854300922984069862d15460d04282802701ad005e0ee805d005e242400d8529002d006e5c28ea9128d005e00d802f087a18b418180630012005a017c011003618a421e854b02560c0c27d8b9113de2d6c5d183151485006e11a8057002210f4016805d003600bc03680771ba1006e004801a804f04cc26288930682009a00dc003005a017401888df153210f401d83fd0036131a01dc011031a017411a809f1b5900c621e8057005f152c18184fb139500b600881cc803f27bc2488b90802b24bc0ea8a5e8023077421e8015098a004403e838d0a960494094811911560c0c069802d098e1904122868905be0ab410c8276802310f400a84c50c1e0e9c008860d003d00460048387002208d402e8d18803f0e9c30786df046a017400a87690d0a024c134401583ba17f431686cd02461894314860f00122e7400a801f006200f401d8019005e2e7c5be85f5128100be3148625125a00ba01ec03d13d6194c4f6403d807a1e0c5c4403d8ca628a45c6403b8c4a29ec4968a7e80632a9c5588a291369007e30783870d9a048c312801e802b17f431686cd024618943078015022e258200ac62d0c1e1b34091898f002a3a643cd890a802b18b430785fd173a189402289990c52264c1e28015067607c200ac62d0c1e17f45ce8ae90d4218a44c98009129225741938014805f2e3451489ec805b10f403d85fd00a1006e027801b05cd004e00186dd0c5a004c73280a510921f0478982630af100a612486ab067605c2007c12f001d005643d88148027000c57d400784d61c9a001c00704ea000a003c0030d221a540038023123a000c03e8d130d221a540db40078046000c36581548007008c3068002800b18340114003800a000c4ee801502be247c37e875700260e741c6802f004600c403080c50bfa00a401d802d0cae1a4434a8697000e0be416282c7199a32cc1cc809102ee175c43740078d26001c04a8aa8805b01840118013002a0e341ce80c5005200ec001803d000a27740af891f0dfa1d5c0188cc100e60b1402a82f90d461acc00340298046000c030803d0bfa005400289dd02be247c37b83710dea00bc02d803105e600a40168cc100aa295440f402d806200bc0118015018a004c1c68005000627740af891f0d22016c37a81cd05e21a5c016809109da0744041402d8d22008c0018061007a17f400a8013071a00c4017800513ba057c48f86f706e2016c37a8029007e01040e68b9d18be00b402a404185e6084c10a81ed069100a61788c5b193a0fc432b809b005100f6135801280771a4434b8097136a1484500402d8046005401780310d46018462f82c50cae001400189dd02be247c37a8f050026)) (q (ReplayFast.packedGroup 4 0x152000c00100221574009400b8056002c0388056801704b400a805f00560004027803d0076010c0268533002e1f0c020800b0039005e01e803b006205a40934015805e04b400b801500c6010c32c8040802b005c015812d0c920e7400a40178002004401140158c0e007a009c001002201ac308400d8026237a002c02f063e01c411a805b1c910006034803d006a000442b803a800300040258001000a0b6c1a2834d06c600cc0068022800b000401a803d1492017c05680148003019c00480050002005c031807d004d005e01a8607002b00f40a78ea2801f0d8c034400d8c0e0182001c0010006002401d807f008a003c0108030800301e419d800d001e018c0228031008600bc1aa8009004e005413c861d0b3204b431a8637049200a41e283f307ea0bdc0e981cf00de000402f4015801e011401883c305ba05ec1e283f305da0d3410485b480030e34000400d80d20034284860100290036300802f00da00d4021835506920d3438c832b065219b43348209008e10a4113804500920164096861b0bba2c1c207800c802b00d40048027008600bc0078031008a013c315834500fe0cec00b801504fa01642cc827905ba06841e2803b07ea01940e9805e80270064007c02f0012009c0408013008a003c02b803d0a0205ec73080410036) (q (ReplayFast.packedGroup 1 0x8c2fe8000800b018c016800900e900060008007005a00143008000800b002403180590f06009a000c00900560054000800b0c9204b402b8005001a) (ReplayFast.packedGroup 0 0x1dc03d8005001e0004001803e8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33816 : (runProg 6 (evenMask 217) (s33816,get4 s33816 0) p33816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h54 h58 h61 h63 h64 h74 h80 h84 h94 h104 h107 h109 h110 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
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
  have good : Claims4 f s33816 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4392 u109 109),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z849 65),Z5441,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1653 u80 80) u94 94),Z6068,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7651 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4702,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,(R (R Z5585 u63 63) u127 127),Z1044,Z1044⟩,⟨(R u116 Z1854 116),(R Z6346 u80 80),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u1 Z398 1),Z4895,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1207 u20 20),(R (R Z5742 u63 63) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2095 57),(R Z6534 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3372⟩,⟨⟨Z612,(R Z5283 u107 107),Z612,Z612⟩,⟨Z1421,Z5850,Z1421,Z1421⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6978,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4486 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,(R Z5478 u107 107),Z897,Z897⟩,⟨(R u65 Z1701 65),Z6192,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7744 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z291,(R Z4775 u107 107),Z291,Z291⟩,⟨Z1088,Z5636,Z1088,Z1088⟩,⟨(R Z1920 u117 117),Z6390,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u74 Z477 74),(R Z4983 u109 109),(R u74 Z477 74),(R u74 Z477 74)⟩,⟨Z1232,Z5772,Z1232,Z1232⟩,⟨Z2206,Z6576,Z2206,Z2206⟩,Z3430⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z5312 u63 63) u127 127),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1439,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1439,Z1439⟩,⟨(R (R (R Z2502 u80 80) u104 104) u110 110),(R Z7205 u28 28),(R (R (R Z2502 u80 80) u104 104) u110 110),(R (R (R Z2502 u80 80) u104 104) u110 110)⟩,(R Z4014 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4590 u107 107) u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z942 u20 20),(R (R Z5507 u63 63) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1751,Z6248,Z1751,Z1751⟩,⟨Z2848,Z7791,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z317 7),Z4835,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,(R (R (R Z5662 u36 36) u63 63) u127 127),Z1129,Z1129⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6430 u104 104),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R u116 Z3117 116)⟩,⟨⟨Z493,(R Z5052 u117 117),Z493,Z493⟩,⟨(R u121 Z1279 121),(R (R Z5798 u107 107) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2267 u36 36),Z6672,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3503⟩,⟨⟨(R u71 Z742 71),(R Z5373 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1497 u94 94),Z5986,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2560,(R Z7361 u28 28),Z2560,Z2560⟩,(R Z4220 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4647 u63 63) u109 109) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1789 u36 36),(R Z6300 u80 80),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u116 Z2917 116)⟩,⟨⟨Z334,(R Z4864 u117 117),Z334,Z334⟩,⟨(R u71 Z1169 71),(R Z5693 u36 36),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2018 71),Z6480,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3317⟩,⟨⟨Z551,Z5245,Z551,Z551⟩,⟨Z1360,(R (R (R Z5822 u63 63) u109 109) u127 127),Z1360,Z1360⟩,⟨Z2306,(R Z6839 u28 28),Z2306,Z2306⟩,Z3610⟩,⟨⟨Z780,(R (R Z5402 u63 63) u127 127),Z780,Z780⟩,⟨Z1590,Z6020,Z1590,Z1590⟩,⟨(R u116 Z2645 116),(R Z7527 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4416,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,(R Z5448 u36 36),Z864,Z864⟩,⟨(R (R Z1658 u80 80) u94 94),Z6090,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u116 Z2709 116),(R Z7688 u28 28),(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4711 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1051,Z5606,Z1051,Z1051⟩,⟨(R Z1866 u104 104),Z6356,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z4903 u63 63) u127 127),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u84 Z1213 84),Z5750,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2136,(R Z6544 u28 28),Z2136,Z2136⟩,Z3378⟩,⟨⟨Z621,(R Z5290 u109 109),Z621,Z621⟩,⟨Z1426,(R Z5858 u117 117),Z1426,Z1426⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6995 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4507 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z903 84),(R Z5490 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1712,Z6208,Z1712,Z1712⟩,⟨(R u126 Z2815 126),(R Z7751 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z295,Z4789,Z295,Z295⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5642 u63 63) u127 127),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1924,Z6404,Z1924,Z1924⟩,(R u121 Z3048 121)⟩,⟨⟨(R u74 Z481 74),(R (R (R Z5001 u36 36) u63 63) u127 127),(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R u57 Z1244 57),Z5781,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2242,Z6592,Z2242,Z2242⟩,Z3469⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5325,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1459,Z5956,Z1459,Z1459⟩,⟨Z2507,(R Z7250 u28 28),Z2507,Z2507⟩,(R Z4036 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4602 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z952 84),(R Z5517 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1756,Z6260,Z1756,Z1756⟩,⟨(R (R Z2872 u117 117) u127 127),Z7841,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4839 u36 36),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R Z5669 u36 36),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1977,Z6438,Z1977,Z1977⟩,(R u126 Z3197 126)⟩,⟨⟨Z514,Z5206,Z514,Z514⟩,⟨(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R Z5803 u107 107) u117 117),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2282,Z6708,Z2282,Z2282⟩,Z3519⟩,⟨⟨(R u71 Z749 71),(R (R Z5381 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1555,Z5994,Z1555,Z1555⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R Z7444 u28 28) u80 80),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,Z4236⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4669 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1010 84),(R Z5563 u109 109),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1794,(R Z6308 u80 80),Z1794,Z1794⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z338 7),(R Z4869 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),(R (R Z5703 u36 36) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),(R Z6496 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3321⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u140 140),(R Z5251 u36 36),(R (R (R Z569 u10 10) u28 28) u140 140),(R (R (R Z569 u10 10) u28 28) u140 140)⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R (R Z5831 u63 63) u109 109) u127 127),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6847 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3642⟩,⟨⟨(R u1 Z814 1),(R Z5413 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1603 u127 127),Z6040,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2656,(R Z7588 u28 28),Z2656,Z2656⟩,Z4319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4437 u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z885 u20 20),(R Z5455 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u1 Z1672 1),(R Z6174 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2713 116),Z7727,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨Z247,(R (R Z4729 u63 63) u127 127),Z247,Z247⟩,⟨(R Z1072 u117 117),Z5615,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1885,(R Z6364 u28 28),Z1885,Z1885⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u65 Z428 65),Z4950,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1220 84),(R Z5758 u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u74 Z2166 74),(R (R Z6552 u28 28) u104 104),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3385⟩,⟨⟨Z631,(R (R Z5297 u63 63) u127 127),Z631,Z631⟩,⟨Z1430,(R (R Z5862 u63 63) u127 127),Z1430,Z1430⟩,⟨Z2461,(R Z7000 u28 28),Z2461,Z2461⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4548,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z908,Z5496,Z908,Z908⟩,⟨(R Z1734 u36 36),Z6222,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2825,(R (R Z7759 u28 28) u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4798 u63 63) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1114,(R Z5648 u117 117),Z1114,Z1114⟩,⟨Z1937,(R Z6412 u28 28),Z1937,Z1937⟩,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u74 Z485 74),(R Z5030 u109 109),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨Z1256,Z5786,Z1256,Z1256⟩,⟨Z2248,Z6620,Z2248,Z2248⟩,Z3475⟩,⟨⟨(R u7 Z713 7),(R Z5336 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5970 u80 80),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2518 57),Z7262,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R Z4048 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z998 84),(R (R (R Z5531 u36 36) u63 63) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1760,(R Z6276 u104 104),Z1760,Z1760⟩,(R Z2876 u127 127)⟩,⟨⟨(R u71 Z326 71),(R Z4844 u36 36),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R (R Z5674 u36 36) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1987 7),Z6452,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨Z522,Z5215,Z522,Z522⟩,⟨(R u74 Z1328 74),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2286,(R Z6754 u28 28),Z2286,Z2286⟩,Z3546⟩,⟨⟨Z768,(R (R (R Z5389 u63 63) u107 107) u127 127),Z768,Z768⟩,⟨(R Z1577 u63 63),Z6004,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2625,(R (R Z7450 u28 28) u80 80),Z2625,Z2625⟩,(R (R Z4249 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4683,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5576 u63 63) u127 127),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z1815 u107 107),(R Z6324 u80 80),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4875 u63 63) u107 107) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1191,(R (R (R Z5707 u36 36) u63 63) u127 127),Z1191,Z1191⟩,⟨Z2050,Z6508,Z2050,Z2050⟩,Z3326⟩,⟨⟨Z580,(R (R Z5267 u63 63) u127 127),Z580,Z580⟩,⟨Z1384,(R Z5835 u109 109),Z1384,Z1384⟩,⟨Z2402,Z6905,Z2402,Z2402⟩,Z3649⟩,⟨⟨(R u1 Z825 1),Z5418,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1614,Z6048,Z1614,Z1614⟩,⟨(R u116 Z2695 116),(R (R Z7592 u28 28) u104 104),(R u116 Z2695 116),(R u116 Z2695 116)⟩,(R Z4340 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4467 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z891 84),(R Z5469 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1694 65),Z6182,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2738,(R Z7738 u28 28),Z2738,Z2738⟩⟩,⟨⟨Z270,Z4749,Z270,Z270⟩,⟨Z1076,(R Z5625 u109 109),Z1076,Z1076⟩,⟨Z1895,Z6376,Z1895,Z1895⟩,Z3018⟩,⟨⟨(R u74 Z470 74),(R (R Z4965 u63 63) u127 127),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨Z1224,(R (R (R Z5767 u63 63) u109 109) u127 127),Z1224,Z1224⟩,⟨Z2194,(R Z6560 u28 28),Z2194,Z2194⟩,Z3422⟩,⟨⟨(R Z651 u109 109),(R Z5308 u117 117),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u84 Z1434 84),Z5866,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z7192 u28 28) u80 80),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4559 u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,(R (R Z5502 u63 63) u127 127),Z917,Z917⟩,⟨Z1744,(R Z6236 u80 80),Z1744,Z1744⟩,⟨Z2831,(R Z7767 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u7 Z313 7),Z4824,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R Z1124 u94 94),(R (R Z5652 u63 63) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1957,Z6420,Z1957,Z1957⟩,(R u116 Z3102 116)⟩,⟨⟨(R u74 Z489 74),(R (R Z5041 u63 63) u127 127),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u121 Z1271 121),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2255,Z6644,Z2255,Z2255⟩,Z3495⟩,⟨⟨(R u7 Z720 7),(R (R Z5354 u36 36) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1487,Z5978,Z1487,Z1487⟩,⟨(R u121 Z2542 121),(R Z7333 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4636 u109 109) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1002 84),(R (R Z5551 u107 107) u109 109),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1765,Z6292,Z1765,Z1765⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4848 u36 36) u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),(R (R (R (R Z5679 u36 36) u63 63) u107 107) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1995 7),Z6464,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3304 126)⟩,⟨⟨(R Z543 u107 107),Z5222,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1353,(R (R (R Z5815 u63 63) u107 107) u127 127),Z1353,Z1353⟩,⟨(R Z2291 u107 107),Z6795,(R Z2291 u107 107),(R Z2291 u107 107)⟩,Z3551⟩,⟨⟨Z775,(R Z5395 u109 109),Z775,Z775⟩,⟨Z1581,(R Z6012 u104 104),Z1581,Z1581⟩,⟨Z2632,(R Z7458 u80 80),Z2632,Z2632⟩,(R Z4283 u109 109)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4690 u63 63) u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1023,(R Z5581 u117 117),Z1023,Z1023⟩,⟨(R u116 Z1847 116),(R (R Z6332 u80 80) u104 104),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z363 71),Z4887,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1203 u20 20),(R Z5730 u109 109),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2055 u36 36),Z6518,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3353⟩,⟨⟨(R Z597 u80 80),Z5275,(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1390,(R (R Z5842 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2423,Z6955,Z2423,Z2423⟩,Z3689⟩,⟨⟨(R u65 Z840 65),Z5429,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6058,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7604,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,(R (R Z4367 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4402,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R (R Z5442 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1654 u94 94),Z6076,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u116 Z2706 116),Z7659,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4707 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,(R (R Z5586 u63 63) u127 127),Z1046,Z1046⟩,⟨(R u116 Z1858 116),(R Z6348 u80 80),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4900 u63 63) u117 117) u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1208 u20 20),Z5745,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u121 Z2117 121),(R Z6536 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3373⟩,⟨⟨Z615,(R (R (R Z5284 u63 63) u107 107) u127 127),Z615,Z615⟩,⟨(R u84 Z1422 84),(R (R Z5851 u63 63) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2449 u107 107) u109 109),Z6979,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4494 u36 36),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z899,(R (R (R Z5480 u63 63) u107 107) u127 127),Z899,Z899⟩,⟨(R u65 Z1703 65),(R Z6194 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2809 126),(R Z7745 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z292,Z4782,Z292,Z292⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5637 u63 63) u127 127),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6392,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u74 Z478 74),Z4989,(R u74 Z478 74),(R u74 Z478 74)⟩,⟨Z1235,(R (R Z5773 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2207,Z6580,Z2207,Z2207⟩,Z3441⟩,⟨⟨(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),(R Z5315 u36 36),(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1440 84),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z7217 u28 28),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,(R Z4019 u109 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4591 u107 107) u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z943,(R (R Z5508 u63 63) u127 127),Z943,Z943⟩,⟨Z1752,Z6252,Z1752,Z1752⟩,⟨(R Z2849 u63 63),Z7793,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z318 71),Z4836,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),(R (R Z5663 u36 36) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6432 u104 104),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,Z3120⟩,⟨⟨Z503,(R (R (R Z5053 u63 63) u117 117) u127 127),Z503,Z503⟩,⟨(R u121 Z1280 121),(R Z5799 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2279,(R Z6680 u104 104),Z2279,Z2279⟩,Z3505⟩,⟨⟨(R u71 Z745 71),Z5375,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1498 u94 94),Z5988,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z7392,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4224 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4648 u63 63) u109 109) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1007 84),(R Z5559 u109 109),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1790 u36 36),(R Z6302 u80 80),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R Z2928 u104 104)⟩,⟨⟨(R u7 Z335 7),Z4865,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5697 u36 36) u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2019 71),Z6484,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3318⟩,⟨⟨Z553,(R (R Z5246 u63 63) u127 127),Z553,Z553⟩,⟨Z1361,(R (R (R Z5827 u63 63) u109 109) u127 127),Z1361,Z1361⟩,⟨Z2308,(R Z6841 u28 28),Z2308,Z2308⟩,Z3613⟩,⟨⟨Z782,Z5406,Z782,Z782⟩,⟨Z1591,Z6026,Z1591,Z1591⟩,⟨(R u116 Z2646 116),Z7538,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R (R Z4309 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4419 u63 63) u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z881,(R Z5449 u36 36),Z881,Z881⟩,⟨Z1659,Z6092,Z1659,Z1659⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7693 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4714 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1054,(R (R Z5607 u63 63) u127 127),Z1054,Z1054⟩,⟨Z1871,Z6358,Z1871,Z1871⟩,(R u121 Z2962 121)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4935,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u84 Z1215 84),(R (R Z5752 u63 63) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6546 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3380⟩,⟨⟨Z623,(R (R (R Z5291 u63 63) u109 109) u127 127),Z623,Z623⟩,⟨Z1427,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1427,Z1427⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R Z6996 u28 28) u104 104),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4510 u36 36) u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z904 84),Z5491,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1718,Z6212,Z1718,Z1718⟩,⟨(R u126 Z2816 126),(R Z7753 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z296,(R Z4790 u107 107),Z296,Z296⟩,⟨Z1103,(R Z5643 u117 117),Z1103,Z1103⟩,⟨Z1925,Z6406,Z1925,Z1925⟩,(R u121 Z3059 121)⟩,⟨⟨(R u74 Z482 74),Z5015,(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R u57 Z1245 57),(R (R Z5782 u63 63) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2243,Z6600,Z2243,Z2243⟩,Z3470⟩,⟨⟨Z705,(R (R Z5326 u63 63) u127 127),Z705,Z705⟩,⟨Z1461,Z5962,Z1461,Z1461⟩,⟨(R u57 Z2509 57),(R Z7253 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4042⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4607 u107 107) u117 117),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z958,(R (R Z5520 u63 63) u127 127),Z958,Z958⟩,⟨Z1757,Z6264,Z1757,Z1757⟩,⟨(R (R Z2873 u117 117) u127 127),Z7850,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4840 u36 36) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R Z5670 u36 36),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1981 7),Z6440,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3200 126)⟩,⟨⟨Z515,(R (R Z5207 u63 63) u127 127),Z515,Z515⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R Z5805 u107 107),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩,⟨Z2283,Z6717,Z2283,Z2283⟩,Z3521⟩,⟨⟨(R u71 Z751 71),(R Z5384 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1558,Z5996,Z1558,Z1558⟩,⟨(R u116 Z2602 116),(R (R Z7446 u28 28) u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨Z141,(R (R Z4671 u63 63) u127 127),Z141,Z141⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1797,(R (R Z6310 u28 28) u80 80),Z1797,Z1797⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z339 7),(R (R Z4872 u107 107) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1177,(R (R (R (R Z5704 u36 36) u63 63) u117 117) u127 127),Z1177,Z1177⟩,⟨(R Z2024 u104 104),Z6500,(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3322⟩,⟨⟨(R u74 Z574 74),(R Z5253 u36 36),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨Z1372,(R (R Z5832 u109 109) u117 117),Z1372,Z1372⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6855,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3644⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1604 u127 127),(R Z6042 u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2658,(R Z7589 u28 28),Z2658,Z2658⟩,(R Z4322 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4443,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z886 u20 20),(R (R Z5463 u63 63) u127 127),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u1 Z1675 1),(R Z6176 u80 80),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2731,Z7731,Z2731,Z2731⟩⟩,⟨⟨Z267,(R (R Z4730 u63 63) u127 127),Z267,Z267⟩,⟨(R Z1073 u117 117),(R (R Z5616 u63 63) u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1888,Z6366,Z1888,Z1888⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u65 Z430 65),(R (R Z4951 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1221 84),(R Z5759 u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u74 Z2171 74),(R Z6554 u28 28),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3386⟩,⟨⟨(R Z647 u109 109),Z5301,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u84 Z1431 84),(R Z5863 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2463,Z7031,Z2463,Z2463⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4551 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z909,Z5497,Z909,Z909⟩,⟨Z1739,Z6224,Z1739,Z1739⟩,⟨Z2826,(R (R Z7762 u28 28) u104 104),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z304 7),(R Z4804 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1118,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1118,Z1118⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6414,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u74 Z486 74),(R (R Z5032 u109 109) u117 117),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u121 Z1265 121),(R (R Z5787 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2249,Z6628,Z2249,Z2249⟩,Z3488⟩,⟨⟨(R u7 Z714 7),Z5338,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5972 u80 80),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2522 57),Z7287,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4620 u63 63) u107 107) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z999 84),(R Z5534 u109 109),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1762,Z6280,Z1762,Z1762⟩,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨(R u71 Z327 71),(R (R Z4845 u36 36) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5676 u36 36) u107 107) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1990 7),(R Z6454 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3301 126)⟩,⟨⟨Z525,(R Z5218 u117 117),Z525,Z525⟩,⟨(R Z1336 u94 94),(R (R Z5812 u107 107) u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2287,Z6761,Z2287,Z2287⟩,Z3547⟩,⟨⟨Z770,(R Z5390 u109 109),Z770,Z770⟩,⟨(R Z1578 u63 63),Z6006,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2626,(R (R Z7452 u28 28) u80 80),Z2626,Z2626⟩,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4686,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5577 u117 117),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1816 u107 107),(R Z6326 u80 80),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z343 7),(R (R Z4879 u109 109) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1197,(R (R Z5717 u107 107) u109 109),Z1197,Z1197⟩,⟨(R Z2052 u36 36),Z6512,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3328⟩,⟨⟨Z582,(R Z5268 u107 107),Z582,Z582⟩,⟨Z1386,(R (R (R Z5836 u63 63) u109 109) u127 127),Z1386,Z1386⟩,⟨Z2406,Z6906,Z2406,Z2406⟩,Z3651⟩,⟨⟨(R u1 Z827 1),(R Z5423 u109 109),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6050,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7593 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4468 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z892 84),(R (R Z5472 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1695 65),Z6184,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7740 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z271,(R (R Z4750 u63 63) u127 127),Z271,Z271⟩,⟨Z1077,(R (R Z5628 u109 109) u117 117),Z1077,Z1077⟩,⟨Z1897,Z6380,Z1897,Z1897⟩,(R u57 Z3020 57)⟩,⟨⟨(R u74 Z472 74),Z4968,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u84 Z1225 84),Z5768,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2196,(R Z6566 u28 28),Z2196,Z2196⟩,Z3425⟩,⟨⟨Z652,(R (R (R Z5309 u63 63) u117 117) u127 127),Z652,Z652⟩,⟨(R u84 Z1435 84),(R (R Z5867 u63 63) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z7199 u80 80),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z3868⟩⟩,⟨⟨⟨Z35,(R Z4575 u117 117),Z35,Z35⟩,⟨(R Z938 u20 20),(R Z5504 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1746,Z6240,Z1746,Z1746⟩,⟨Z2832,Z7775,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4825 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1126 u94 94),(R Z5658 u36 36),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1960,Z6424,Z1960,Z1960⟩,(R u116 Z3105 116)⟩,⟨⟨(R u74 Z490 74),Z5045,(R u74 Z490 74),(R u74 Z490 74)⟩,⟨(R u121 Z1274 121),(R (R Z5794 u107 107) u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2258,Z6652,Z2258,Z2258⟩,Z3498⟩,⟨⟨(R u7 Z722 7),(R (R Z5359 u36 36) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1490,Z5980,Z1490,Z1490⟩,⟨(R u121 Z2547 121),(R (R Z7357 u28 28) u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4640 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5552 u107 107),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1779,(R Z6294 u80 80),Z1779,Z1779⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z331 71),(R (R Z4858 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),(R (R (R (R Z5686 u36 36) u63 63) u109 109) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1996 7),Z6468,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3305 126)⟩,⟨⟨(R Z544 u107 107),(R Z5227 u109 109),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1355,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1355,Z1355⟩,⟨(R Z2292 u107 107),(R Z6796 u28 28),(R Z2292 u107 107),(R Z2292 u107 107)⟩,Z3559⟩,⟨⟨Z776,(R (R (R Z5396 u63 63) u109 109) u127 127),Z776,Z776⟩,⟨Z1582,Z6014,Z1582,Z1582⟩,⟨(R (R Z2634 u52 52) u179 179),(R Z7491 u28 28),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,Z4291⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4691 u63 63) u127 127),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1030,(R Z5582 u117 117),Z1030,Z1030⟩,⟨Z1848,(R Z6334 u80 80),Z1848,Z1848⟩,(R u121 Z2954 121)⟩,⟨⟨(R u71 Z366 71),(R (R Z4888 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1204 u20 20),(R (R (R Z5731 u63 63) u109 109) u127 127),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2083,Z6520,Z2083,Z2083⟩,Z3355⟩,⟨⟨Z599,(R (R Z5276 u63 63) u127 127),Z599,Z599⟩,⟨Z1391,(R (R Z5846 u63 63) u127 127),Z1391,Z1391⟩,⟨(R Z2425 u63 63),(R Z6961 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3690⟩,⟨⟨(R u65 Z843 65),(R (R Z5430 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1637,Z6060,Z1637,Z1637⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7639,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,(R (R Z4368 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4405 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R (R Z5445 u36 36) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1655 u80 80) u94 94),Z6080,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7682,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4708 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1047,(R (R (R Z5597 u36 36) u63 63) u127 127),Z1047,Z1047⟩,⟨(R u116 Z1860 116),Z6350,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u121 Z2959 121)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4901,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u84 Z1209 84),(R (R Z5746 u63 63) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2119 121),(R Z6538 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3375⟩,⟨⟨Z618,(R Z5285 u109 109),Z618,Z618⟩,⟨Z1424,(R (R Z5852 u63 63) u127 127),Z1424,Z1424⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6988,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4499 u36 36) u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z901 84),(R Z5485 u109 109),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1704 65),(R Z6196 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2812 126),(R Z7747 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z293,(R (R Z4783 u63 63) u127 127),Z293,Z293⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5638,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1922 u109 109) u117 117),Z6398,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u74 Z479 74),(R (R Z4990 u63 63) u127 127),(R u74 Z479 74),(R u74 Z479 74)⟩,⟨(R u57 Z1239 57),(R (R Z5778 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2209,(R Z6584 u104 104),Z2209,Z2209⟩,Z3443⟩,⟨⟨(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),Z5320,(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142)⟩,⟨Z1443,(R (R Z5872 u63 63) u127 127),Z1443,Z1443⟩,⟨(R (R (R Z2504 u80 80) u104 104) u110 110),Z7227,(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R (R Z2504 u80 80) u104 104) u110 110)⟩,(R Z4034 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4594 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z945 84),(R Z5509 u36 36),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1753,(R Z6254 u28 28),Z1753,Z1753⟩,⟨(R Z2850 u63 63),Z7795,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4837 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),(R Z5665 u36 36),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1975 u110 110),Z6434,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z509,(R (R Z5055 u63 63) u127 127),Z509,Z509⟩,⟨Z1288,(R Z5800 u107 107),Z1288,Z1288⟩,⟨Z2280,(R Z6688 u104 104),Z2280,Z2280⟩,Z3506⟩,⟨⟨(R u71 Z746 71),Z5376,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1553,(R Z5990 u28 28),Z1553,Z1553⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R Z7401 u28 28) u80 80),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,Z4226⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4659 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1008 84),(R Z5561 u109 109),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1791,(R Z6304 u80 80),Z1791,Z1791⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z336 7),Z4866,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R Z5699 u36 36),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2021 71),Z6492,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3319⟩,⟨⟨Z555,(R Z5248 u36 36),Z555,Z555⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R Z5828 u109 109) u117 117),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2310,(R Z6844 u28 28),Z2310,Z2310⟩,Z3633⟩,⟨⟨Z783,(R (R Z5407 u63 63) u127 127),Z783,Z783⟩,⟨(R Z1601 u127 127),Z6028,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u116 Z2647 116),(R Z7568 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R (R Z4311 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4420 u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z882,(R (R Z5450 u36 36) u117 117),Z882,Z882⟩,⟨(R u1 Z1663 1),Z6100,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z7696 u28 28),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4716 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1060,(R Z5608 u107 107),Z1060,Z1060⟩,⟨Z1876,Z6360,Z1876,Z1876⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z424 65),Z4946,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1217,(R Z5754 u107 107),Z1217,Z1217⟩,⟨(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R Z6548 u28 28),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170)⟩,Z3382⟩,⟨⟨Z625,(R Z5294 u117 117),Z625,Z625⟩,⟨(R u84 Z1428 84),Z5860,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2454,(R Z6997 u28 28),Z2454,Z2454⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4524 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z905 84),Z5492,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1720,(R Z6214 u104 104),Z1720,Z1720⟩,⟨(R u126 Z2818 126),(R (R Z7754 u28 28) u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z297,Z4793,Z297,Z297⟩,⟨Z1105,Z5644,Z1105,Z1105⟩,⟨Z1928,Z6408,Z1928,Z1928⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R u74 Z483 74),(R Z5017 u117 117),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R u57 Z1248 57),(R Z5784 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2245,Z6604,Z2245,Z2245⟩,Z3471⟩,⟨⟨(R u7 Z707 7),Z5327,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1464,Z5964,Z1464,Z1464⟩,⟨(R u57 Z2512 57),(R Z7254 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4614 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z969,(R (R Z5523 u36 36) u107 107),Z969,Z969⟩,⟨Z1758,Z6268,Z1758,Z1758⟩,(R Z2874 u117 117)⟩,⟨⟨(R u71 Z324 71),(R Z4842 u36 36),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5671 u36 36) u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1984 7),Z6446,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3201 126)⟩,⟨⟨Z518,(R Z5210 u36 36),Z518,Z518⟩,⟨(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R Z5806 u63 63) u107 107) u127 127),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2284,Z6719,Z2284,Z2284⟩,Z3524⟩,⟨⟨(R Z754 u80 80),(R (R Z5386 u107 107) u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1564,Z5998,Z1564,Z1564⟩,⟨Z2611,(R (R (R Z7448 u28 28) u80 80) u104 104),Z2611,Z2611⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4672 u63 63) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5571 u63 63) u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z1813 u107 107),(R (R Z6312 u28 28) u80 80),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z340 7),(R Z4873 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1182,(R Z5705 u36 36),Z1182,Z1182⟩,⟨Z2038,Z6502,Z2038,Z2038⟩,Z3323⟩,⟨⟨(R u74 Z575 74),(R (R Z5254 u36 36) u117 117),(R u74 Z575 74),(R u74 Z575 74)⟩,⟨Z1373,(R (R Z5833 u109 109) u117 117),Z1373,Z1373⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6878,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3645⟩,⟨⟨(R u1 Z819 1),(R (R Z5416 u63 63) u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1605 u127 127),(R Z6044 u80 80),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2665,(R Z7590 u28 28),Z2665,Z2665⟩,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4453 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z887 u20 20),(R Z5464 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1689 65),Z6178,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2732,(R (R Z7736 u28 28) u104 104),Z2732,Z2732⟩⟩,⟨⟨Z268,(R (R Z4731 u63 63) u127 127),Z268,Z268⟩,⟨(R Z1074 u117 117),(R Z5623 u107 107),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1893,Z6368,Z1893,Z1893⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u65 Z431 65),(R Z4958 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1222,(R (R (R Z5760 u63 63) u107 107) u127 127),Z1222,Z1222⟩,⟨(R u74 Z2177 74),(R Z6556 u28 28),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3388⟩,⟨⟨(R Z649 u109 109),(R (R Z5302 u63 63) u127 127),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1432,(R Z5864 u117 117),Z1432,Z1432⟩,⟨Z2472,Z7035,Z2472,Z2472⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4554 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z910,(R (R Z5498 u63 63) u127 127),Z910,Z910⟩,⟨Z1740,Z6230,Z1740,Z1740⟩,⟨Z2828,(R Z7763 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z309 7),Z4810,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1121,Z5650,Z1121,Z1121⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6416,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u74 Z487 74),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R u121 Z1268 121),(R (R Z5788 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2252,Z6632,Z2252,Z2252⟩,Z3489⟩,⟨⟨(R u7 Z716 7),Z5350,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1484,Z5974,Z1484,Z1484⟩,⟨(R u121 Z2535 121),(R Z7304 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4064⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4623 u109 109),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5541 u63 63) u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1763,Z6282,Z1763,Z1763⟩,Z2878⟩,⟨⟨(R u71 Z328 71),(R Z4846 u36 36),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),(R (R Z5677 u36 36) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1992 7),(R Z6456 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3302 126)⟩,⟨⟨Z540,Z5220,Z540,Z540⟩,⟨Z1341,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z1341,Z1341⟩,⟨(R Z2289 u107 107),(R (R Z6783 u28 28) u80 80),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3548⟩,⟨⟨Z771,(R Z5391 u109 109),Z771,Z771⟩,⟨(R Z1579 u63 63),Z6008,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2630,(R (R Z7456 u80 80) u104 104),Z2630,Z2630⟩,(R (R Z4252 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4688,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5578,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1817 u107 107),(R Z6328 u80 80),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u121 Z2950 121)⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4882 u63 63) u109 109) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1198,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1198,Z1198⟩,⟨(R Z2053 u36 36),(R Z6514 u104 104),(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3351⟩,⟨⟨(R u74 Z587 74),Z5270,(R u74 Z587 74),(R u74 Z587 74)⟩,⟨Z1388,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1388,Z1388⟩,⟨Z2408,Z6920,Z2408,Z2408⟩,Z3661⟩,⟨⟨(R u1 Z828 1),Z5424,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6052,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2697 116),(R Z7594 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩,(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4478 u36 36) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z894 84),(R (R Z5473 u107 107) u109 109),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1698 65),Z6188,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7742 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z288,(R Z4772 u36 36),Z288,Z288⟩,⟨Z1079,(R Z5629 u109 109),Z1079,Z1079⟩,⟨Z1898,(R Z6382 u104 104),Z1898,Z1898⟩,(R u57 Z3021 57)⟩,⟨⟨(R u74 Z473 74),(R Z4971 u109 109),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u84 Z1226 84),(R Z5770 u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2198,(R Z6568 u28 28),Z2198,Z2198⟩,Z3427⟩,⟨⟨Z654,Z5310,Z654,Z654⟩,⟨(R u84 Z1437 84),(R (R Z5868 u63 63) u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2486,Z7203,Z2486,Z2486⟩,Z3984⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4582,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z940 u20 20),(R (R (R Z5505 u63 63) u117 117) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1749,Z6242,Z1749,Z1749⟩,⟨Z2837,(R Z7787 u104 104),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z315 7),Z4828,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1127 u94 94),(R (R Z5659 u36 36) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1969,Z6426,Z1969,Z1969⟩,(R u116 Z3114 116)⟩,⟨⟨(R u74 Z491 74),Z5048,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u121 Z1276 121),(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2261,(R Z6656 u104 104),Z2261,Z2261⟩,Z3500⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5362 u36 36) u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1495 u94 94),Z5982,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u121 Z2548 121),(R Z7358 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4196⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4644 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1004 84),(R Z5553 u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1787 u36 36),(R Z6296 u80 80),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z332 71),(R Z4859 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),(R Z5691 u36 36),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1997 7),Z6472,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z545 u107 107),Z5233,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1358,(R Z5818 u109 109),Z1358,Z1358⟩,⟨(R Z2293 u107 107),(R Z6808 u28 28),(R Z2293 u107 107),(R Z2293 u107 107)⟩,Z3608⟩,⟨⟨Z777,(R Z5399 u117 117),Z777,Z777⟩,⟨Z1584,Z6016,Z1584,Z1584⟩,⟨(R (R Z2635 u52 52) u179 179),Z7508,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,(R Z4299 u117 117)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4693 u117 117),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1032,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1032,Z1032⟩,⟨(R u116 Z1852 116),(R Z6338 u80 80),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u121 Z2955 121)⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4893 u63 63) u127 127),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1205 u20 20),(R (R Z5737 u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2086 57),Z6524,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3357⟩,⟨⟨Z606,(R (R Z5277 u107 107) u109 109),Z606,Z606⟩,⟨Z1392,(R Z5848 u117 117),Z1392,Z1392⟩,⟨(R Z2426 u63 63),(R Z6972 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3691⟩,⟨⟨(R u65 Z845 65),(R Z5431 u36 36),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1639,(R Z6062 u28 28),Z1639,Z1639⟩,⟨(R u116 (R u84 Z2702 84) 116),(R (R Z7647 u28 28) u104 104),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,Z4380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4408 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,(R (R Z5446 u36 36) u109 109),Z859,Z859⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z6084 u104 104),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z7686,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4709 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1049,Z5601,Z1049,Z1049⟩,⟨(R u116 Z1864 116),Z6352,(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z4902 u63 63) u127 127),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1212,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1212,Z1212⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z6542 u28 28),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,Z3376⟩,⟨⟨Z620,(R (R Z5288 u109 109) u117 117),Z620,Z620⟩,⟨(R u84 Z1425 84),(R (R Z5856 u63 63) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6993 u28 28),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4506 u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z902 84),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1706,Z6200,Z1706,Z1706⟩,⟨(R u126 Z2813 126),(R Z7750 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z294,(R Z4787 u36 36),Z294,Z294⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5641,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6400,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u74 Z480 74),(R (R Z4998 u36 36) u117 117),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R u57 Z1242 57),Z5780,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2212 u171 171),Z6588,(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3445⟩,⟨⟨(R u74 Z683 74),(R Z5323 u117 117),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1447,Z5954,Z1447,Z1447⟩,⟨(R (R (R Z2506 u80 80) u104 104) u110 110),(R Z7248 u28 28),(R (R (R Z2506 u80 80) u104 104) u110 110),(R (R (R Z2506 u80 80) u104 104) u110 110)⟩,(R Z4035 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4595 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z948 84),(R Z5513 u109 109),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1755,(R Z6256 u28 28),Z1755,Z1755⟩,⟨(R Z2851 u63 63),Z7837,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4838 u36 36),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),(R (R Z5668 u36 36) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1976 u104 104) u110 110),Z6436,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,(R u126 Z3195 126)⟩,⟨⟨Z512,(R (R Z5056 u63 63) u127 127),Z512,Z512⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R Z5801 u63 63) u107 107) u127 127),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2281,Z6690,Z2281,Z2281⟩,Z3517⟩,⟨⟨(R u71 Z748 71),(R Z5378 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1554,(R Z5992 u28 28),Z1554,Z1554⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z7413 u28 28) u80 80),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4228⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4666,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5562 u109 109) u117 117),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1792,(R Z6306 u80 80),Z1792,Z1792⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z337 7),(R (R Z4867 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5701 u36 36) u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2022 71),(R Z6494 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3320⟩,⟨⟨Z564,(R (R Z5249 u36 36) u107 107),Z564,Z564⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5829 u109 109),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2313,(R Z6845 u28 28),Z2313,Z2313⟩,Z3641⟩,⟨⟨Z811,(R (R Z5411 u63 63) u127 127),Z811,Z811⟩,⟨(R Z1602 u127 127),Z6036,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2651,(R Z7578 u28 28),Z2651,Z2651⟩,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4423 u36 36),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z883,(R (R (R Z5453 u36 36) u63 63) u127 127),Z883,Z883⟩,⟨(R u1 Z1666 1),Z6172,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z7704,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4727 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1070,(R Z5613 u117 117),Z1070,Z1070⟩,⟨Z1879,(R Z6362 u28 28),Z1879,Z1879⟩,(R u121 Z2964 121)⟩,⟨⟨(R u65 Z427 65),(R Z4948 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1219 84),(R (R Z5757 u107 107) u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),(R (R Z6550 u28 28) u104 104),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170)⟩,Z3384⟩,⟨⟨Z628,Z5296,Z628,Z628⟩,⟨(R u84 Z1429 84),(R (R Z5861 u63 63) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2459,(R Z6998 u28 28),Z2459,Z2459⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4539 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z906 84),(R (R Z5493 u63 63) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1729,(R Z6216 u104 104),Z1729,Z1729⟩,⟨(R Z2821 u117 117),(R Z7755 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z298,Z4797,Z298,Z298⟩,⟨Z1108,(R (R Z5646 u63 63) u127 127),Z1108,Z1108⟩,⟨Z1931,(R Z6410 u28 28),Z1931,Z1931⟩,Z3071⟩,⟨⟨(R u74 Z484 74),(R Z5027 u107 107),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u57 Z1250 57),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2246,(R Z6612 u104 104),Z2246,Z2246⟩,Z3472⟩,⟨⟨(R u7 Z710 7),Z5334,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5968,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2515 57),(R Z7256 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R (R Z4046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u84 Z997 84),(R (R Z5524 u36 36) u109 109),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1759,Z6272,Z1759,Z1759⟩,(R (R Z2875 u117 117) u127 127)⟩,⟨⟨(R u71 Z325 71),(R Z4843 u36 36),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),(R (R Z5673 u36 36) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1986 7),Z6448,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3204 126)⟩,⟨⟨Z519,(R Z5214 u109 109),Z519,Z519⟩,⟨(R u74 Z1322 74),(R (R Z5807 u107 107) u117 117),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2285,Z6720,Z2285,Z2285⟩,Z3545⟩,⟨⟨Z761,(R Z5388 u107 107),Z761,Z761⟩,⟨Z1574,Z6002,Z1574,Z1574⟩,⟨Z2613,(R (R Z7449 u28 28) u80 80),Z2613,Z2613⟩,Z4248⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4679 u117 117),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z1013 84),Z5575,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1814,(R Z6316 u80 80),Z1814,Z1814⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z341 7),(R Z4874 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1184,(R (R (R Z5706 u36 36) u63 63) u127 127),Z1184,Z1184⟩,⟨Z2044,Z6506,Z2044,Z2044⟩,Z3324⟩,⟨⟨(R u74 Z576 74),(R (R (R Z5257 u36 36) u63 63) u127 127),(R u74 Z576 74),(R u74 Z576 74)⟩,⟨Z1379,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z1379,Z1379⟩,⟨Z2401,Z6903,Z2401,Z2401⟩,Z3647⟩,⟨⟨(R u1 Z823 1),(R (R Z5417 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1606,Z6046,Z1606,Z1606⟩,⟨(R u116 Z2694 116),(R Z7591 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z4334 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4466 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z890 u20 20),Z5466,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u65 Z1692 65),Z6180,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2735,(R Z7737 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z269,(R (R Z4732 u63 63) u127 127),Z269,Z269⟩,⟨(R Z1075 u117 117),(R (R (R Z5624 u63 63) u107 107) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1894,Z6370,Z1894,Z1894⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u74 Z469 74),(R Z4962 u117 117),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨Z1223,(R (R Z5764 u109 109) u117 117),Z1223,Z1223⟩,⟨(R Z2183 u110 110),(R Z6558 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3390⟩,⟨⟨(R Z650 u109 109),(R (R Z5306 u63 63) u127 127),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1433,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1433,Z1433⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7178 u28 28),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4555 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z915,(R Z5499 u117 117),Z915,Z915⟩,⟨Z1743,Z6232,Z1743,Z1743⟩,⟨Z2829,(R Z7765 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4812 u63 63) u127 127),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R Z1123 u94 94),(R (R Z5651 u63 63) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6418,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u74 Z488 74),Z5040,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u121 Z1270 121),(R (R Z5789 u107 107) u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2254,(R Z6636 u104 104),Z2254,Z2254⟩,Z3491⟩,⟨⟨(R u7 Z719 7),(R (R Z5351 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1485,Z5976,Z1485,Z1485⟩,⟨(R u121 Z2541 121),(R Z7322 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4083⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4633 u109 109) u117 117),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u84 Z1001 84),(R (R Z5550 u63 63) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1764,Z6284,Z1764,Z1764⟩,Z2888⟩,⟨⟨(R u71 Z329 71),(R Z4847 u36 36),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),(R (R Z5678 u36 36) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1993 7),Z6460,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z541 u107 107),(R (R Z5221 u63 63) u127 127),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1352,(R Z5814 u107 107),Z1352,Z1352⟩,⟨(R Z2290 u107 107),Z6794,(R Z2290 u107 107),(R Z2290 u107 107)⟩,Z3550⟩,⟨⟨Z774,(R (R Z5393 u109 109) u117 117),Z774,Z774⟩,⟨Z1580,(R Z6010 u104 104),Z1580,Z1580⟩,⟨Z2631,(R Z7457 u80 80),Z2631,Z2631⟩,(R Z4266 u36 36)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4689 u63 63) u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1017 84),(R (R Z5580 u63 63) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1846,(R (R Z6330 u80 80) u104 104),Z1846,Z1846⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z361 71),(R Z4885 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1202,(R Z5725 u109 109),Z1202,Z1202⟩,⟨Z2054,(R Z6516 u104 104),Z2054,Z2054⟩,Z3352⟩,⟨⟨(R u74 Z588 74),(R Z5273 u117 117),(R u74 Z588 74),(R u74 Z588 74)⟩,⟨Z1389,Z5841,Z1389,Z1389⟩,⟨Z2412,(R Z6934 u80 80),Z2412,Z2412⟩,Z3663⟩,⟨⟨(R u1 Z830 1),(R Z5427 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6056,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2698 116),(R Z7596 u28 28),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4479 u36 36) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z895,(R Z5474 u107 107),Z895,Z895⟩,⟨(R u65 Z1700 65),Z6190,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z7743 u28 28) u104 104),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z289,Z4774,Z289,Z289⟩,⟨Z1082,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1082,Z1082⟩,⟨(R Z1919 u109 109),(R Z6384 u104 104),(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u74 Z476 74),(R (R Z4978 u63 63) u127 127),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1228,Z5771,Z1228,Z1228⟩,⟨Z2204,Z6572,Z2204,Z2204⟩,Z3428⟩,⟨⟨(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R (R Z5311 u63 63) u127 127),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1438 84),(R Z5869 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2501 u104 104) u110 110),Z7204,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z4010⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4586 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z941 u20 20),Z5506,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1750,Z6244,Z1750,Z1750⟩,⟨Z2838,(R Z7788 u104 104),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z316 7),(R Z4829 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1128 u94 94),(R Z5661 u36 36),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6428,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,Z3116⟩,⟨⟨(R u74 Z492 74),(R (R Z5050 u63 63) u127 127),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u121 Z1277 121),(R Z5796 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2264 u36 36),Z6664,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3501⟩,⟨⟨(R u7 Z725 7),(R (R Z5372 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1496 u94 94),Z5984,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2556 u117 117),(R Z7359 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z4208 u36 36)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4646 u63 63) u109 109) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5557 u107 107),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1788 u36 36),(R Z6298 u80 80),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u116 Z2911 116)⟩,⟨⟨(R u71 Z333 71),Z4861,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5692 u36 36) u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2016 71),(R Z6476 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z3315 u127 127)⟩,⟨⟨Z546,(R (R Z5234 u63 63) u127 127),Z546,Z546⟩,⟨Z1359,(R (R Z5819 u109 109) u117 117),Z1359,Z1359⟩,⟨Z2294,Z6818,Z2294,Z2294⟩,Z3609⟩,⟨⟨Z779,Z5401,Z779,Z779⟩,⟨Z1585,Z6018,Z1585,Z1585⟩,⟨(R u116 Z2642 116),Z7518,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z4303⟩⟩,⟨⟨⟨Z189,(R Z4695 u117 117),Z189,Z189⟩,⟨Z1038,Z5584,Z1038,Z1038⟩,⟨Z1853,(R Z6340 u80 80),Z1853,Z1853⟩,(R u121 Z2956 121)⟩,⟨⟨Z387,(R Z4894 u117 117),Z387,Z387⟩,⟨Z1206,Z5741,Z1206,Z1206⟩,⟨(R u57 Z2089 57),Z6532,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3359⟩,⟨⟨Z609,(R Z5279 u107 107),Z609,Z609⟩,⟨Z1393,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1393,Z1393⟩,⟨(R Z2427 u63 63),Z6976,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3692⟩,⟨⟨(R u65 Z847 65),(R Z5439 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1641,(R Z6064 u28 28),Z1641,Z1641⟩,⟨(R u116 Z2704 116),(R Z7648 u28 28),(R u116 Z2704 116),(R u116 Z2704 116)⟩,(R Z4391 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33816 ok33816)
